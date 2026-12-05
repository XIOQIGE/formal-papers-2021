module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Small-Intersection Set Families for Ruzsa-Szemerédi Graphs

Combinatorial packing lemma underlying the Goel–Kapralov–Khanna / Konrad–Naidu
Ruzsa-Szemerédi graph construction in Section 3.2.1 (`thm:RSgraphdense+perfect`,
main.tex:343) of Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms
for Maximum Bipartite Matching* (`arXiv:2107.07841`).

## Main results

- `exists_small_intersection_family`: For `K ≥ 10` and `ℓ ≥ 1`, constructs via greedy
  maximal packing a family `𝒯` of `ℓ`-subsets of `Fin (6 K ℓ)` with pairwise intersections
  at most `(5 / (12 K)) ℓ` and size at least `exp (ℓ / (30 K)) / ℓ`.
-/

public section

namespace Papers.arxiv_2107_07841

private theorem descFactorial_add_eq (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_sub]
    ring

private theorem choose_le_exp_pow {b k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose b k : ℝ) ≤ (Real.exp 1 * (b : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hfact_pos : (0 : ℝ) < Nat.factorial k := by positivity
  have hdesc : (Nat.choose b k : ℝ) * (Nat.factorial k : ℝ) ≤ (b : ℝ) ^ k := by
    have hnat : Nat.choose b k * Nat.factorial k ≤ b ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow b k
    exact_mod_cast hnat
  have hexp : ((k : ℝ) ^ k) / (Nat.factorial k : ℝ) ≤ (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  calc (Nat.choose b k : ℝ) * (k : ℝ) ^ k
      = ((Nat.choose b k : ℝ) * (Nat.factorial k : ℝ)) *
          ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by field_simp [hfact_pos.ne']
    _ ≤ (b : ℝ) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul hdesc hexp (by positivity) (by positivity)
    _ = (Real.exp 1) ^ k * (b : ℝ) ^ k := mul_comm _ _

private theorem choose_ratio_le {m b k : ℕ} (hbm : 2 * b ≤ m) (hkb : k ≤ b) :
    (Nat.choose (m - b) (b - k) : ℝ) / (Nat.choose m b : ℝ) ≤
      ((b : ℝ) / (m : ℝ)) ^ k * Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ)) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hprod : ∀ r ≤ b,
      (Nat.choose (m - b) r : ℝ) / (Nat.choose m b : ℝ) ≤
        ((b : ℝ) / (m : ℝ)) ^ (b - r) * (1 - (r : ℝ) / (m : ℝ)) ^ r := by
    intro r hr
    let k' := b - r
    have hk'_add : k' + r = b := by omega
    have hfact : (Nat.choose (m - b) r : ℝ) / (Nat.choose m b : ℝ) =
        ((Nat.descFactorial b k' : ℝ) / (Nat.descFactorial m k' : ℝ)) *
          ((Nat.descFactorial (m - b) r : ℝ) / (Nat.descFactorial (m - k') r : ℝ)) := by
      have h1 : (Nat.choose (m - b) r : ℝ) * (Nat.factorial r : ℝ) =
          (Nat.descFactorial (m - b) r : ℝ) := by
        exact_mod_cast
          (by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose _ _).symm)
      have h2 : (Nat.choose m b : ℝ) * (Nat.factorial b : ℝ) =
          (Nat.descFactorial m b : ℝ) := by
        exact_mod_cast
          (by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose _ _).symm)
      have h3 : (Nat.descFactorial m b : ℝ) =
          (Nat.descFactorial m k' : ℝ) * (Nat.descFactorial (m - k') r : ℝ) := by
        have := descFactorial_add_eq m k' r
        rw [hk'_add] at this
        exact_mod_cast this
      have h4 : (Nat.factorial b : ℝ) =
          (Nat.descFactorial b k' : ℝ) * (Nat.factorial r : ℝ) := by
        have := descFactorial_add_eq b k' r
        rw [hk'_add, show b - k' = r by omega, Nat.descFactorial_self,
          Nat.descFactorial_self] at this
        exact_mod_cast this
      have hcm_pos : (0 : ℝ) < Nat.choose m b := by
        exact_mod_cast Nat.choose_pos (by omega : b ≤ m)
      have hfr_pos : (0 : ℝ) < Nat.factorial r := by positivity
      have hdm1_pos : (0 : ℝ) < Nat.descFactorial m k' := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
      have hdm2_pos : (0 : ℝ) < Nat.descFactorial (m - k') r := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
      have hdb_pos : (0 : ℝ) < Nat.descFactorial b k' := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
      rw [div_eq_iff hcm_pos.ne']
      have h5 : (Nat.choose (m - b) r : ℝ) =
          (Nat.descFactorial (m - b) r : ℝ) / (Nat.factorial r : ℝ) := by
        rw [eq_div_iff hfr_pos.ne']; exact h1
      have h6 : (Nat.choose m b : ℝ) =
          ((Nat.descFactorial m k' : ℝ) * (Nat.descFactorial (m - k') r : ℝ)) /
            ((Nat.descFactorial b k' : ℝ) * (Nat.factorial r : ℝ)) := by
        rw [eq_div_iff (mul_ne_zero hdb_pos.ne' hfr_pos.ne'), ← h4, ← h3]
        exact h2
      rw [h5, h6]
      field_simp [hfr_pos.ne', hdm1_pos.ne', hdm2_pos.ne', hdb_pos.ne']
    rw [hfact]
    have hpart1 : ∀ n ≤ k',
        (Nat.descFactorial b n : ℝ) / (Nat.descFactorial m n : ℝ) ≤ ((b : ℝ) / (m : ℝ)) ^ n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, Nat.cast_mul, Nat.cast_mul]
        have hstep : ((b - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
          have hmn : (0 : ℝ) < ((m - n : ℕ) : ℝ) := by
            have : 0 < m - n := by omega
            exact_mod_cast this
          rw [div_le_div_iff₀ hmn hm_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hbmR : (b : ℝ) ≤ m := by exact_mod_cast (by omega : b ≤ m)
          nlinarith
        have hmul : (((b - n : ℕ) : ℝ) * (Nat.descFactorial b n : ℝ)) /
            (((m - n : ℕ) : ℝ) * (Nat.descFactorial m n : ℝ)) =
            ((Nat.descFactorial b n : ℝ) / (Nat.descFactorial m n : ℝ)) *
              (((b - n : ℕ) : ℝ) / ((m - n : ℕ) : ℝ)) := by ring
        rw [hmul]
        exact mul_le_mul (ihn (by omega)) hstep (by positivity) (by positivity)
    have hpart2 : ∀ n ≤ r,
        (Nat.descFactorial (m - b) n : ℝ) / (Nat.descFactorial (m - k') n : ℝ) ≤
          (1 - (r : ℝ) / (m : ℝ)) ^ n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, Nat.cast_mul, Nat.cast_mul]
        have hden_pos : (0 : ℝ) < ((m - k' - n : ℕ) : ℝ) := by
          have : 0 < m - k' - n := by omega
          exact_mod_cast this
        have hstep : ((m - b - n : ℕ) : ℝ) / ((m - k' - n : ℕ) : ℝ) ≤
            1 - (r : ℝ) / (m : ℝ) := by
          have hnum : ((m - b - n : ℕ) : ℝ) = ((m - k' - n : ℕ) : ℝ) - (r : ℝ) := by
            have hadd : m - b - n + r = m - k' - n := by omega
            have hcast : ((m - b - n : ℕ) : ℝ) + (r : ℝ) = ((m - k' - n : ℕ) : ℝ) := by
              exact_mod_cast hadd
            linarith
          rw [hnum, sub_div, div_self hden_pos.ne']
          have hle_m : ((m - k' - n : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (by omega : m - k' - n ≤ m)
          have hdiv_ge : (r : ℝ) / (m : ℝ) ≤ (r : ℝ) / ((m - k' - n : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hle_m
          linarith
        have hmul : (((m - b - n : ℕ) : ℝ) * (Nat.descFactorial (m - b) n : ℝ)) /
            (((m - k' - n : ℕ) : ℝ) * (Nat.descFactorial (m - k') n : ℝ)) =
            ((Nat.descFactorial (m - b) n : ℝ) / (Nat.descFactorial (m - k') n : ℝ)) *
              (((m - b - n : ℕ) : ℝ) / ((m - k' - n : ℕ) : ℝ)) := by ring
        rw [hmul]
        have hnonneg2 : 0 ≤ (1 - (r : ℝ) / (m : ℝ)) ^ n := by
          refine pow_nonneg ?_ n
          have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r ≤ m)
          rw [sub_nonneg, div_le_one hm_pos]
          exact this
        exact mul_le_mul (ihn (by omega)) hstep (by positivity) hnonneg2
    exact mul_le_mul (hpart1 k' le_rfl) (hpart2 r le_rfl) (by positivity) (by positivity)
  have hp := hprod (b - k) (Nat.sub_le b k)
  rw [show b - (b - k) = k by omega] at hp
  refine hp.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp1 : 1 - ((b - k : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (-(((b - k : ℕ) : ℝ) / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(((b - k : ℕ) : ℝ) / (m : ℝ)))
    linarith
  have hnn : 0 ≤ 1 - ((b - k : ℕ) : ℝ) / (m : ℝ) := by
    have : ((b - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : b - k ≤ m)
    rw [sub_nonneg, div_le_one hm_pos]
    exact this
  calc (1 - ((b - k : ℕ) : ℝ) / (m : ℝ)) ^ (b - k)
      ≤ (Real.exp (-(((b - k : ℕ) : ℝ) / (m : ℝ)))) ^ (b - k) :=
        pow_le_pow_left₀ hnn hexp1 (b - k)
    _ = Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- Existence of an exponentially large family `𝒯` of `ℓ`-subsets of `Fin (6 K ℓ)` with
pairwise intersections at most `(5 / (12 K)) ℓ` (main.tex:343). -/
theorem exists_small_intersection_family {K ℓ : ℕ} (hK : 10 ≤ K) (hℓ : 1 ≤ ℓ) :
    ∃ 𝒯 : Finset (Finset (Fin (6 * K * ℓ))),
      (∀ I ∈ 𝒯, I.card = ℓ) ∧
      (∀ I ∈ 𝒯, ∀ J ∈ 𝒯, I ≠ J → ((I ∩ J).card : ℝ) ≤ (5 / (12 * (K : ℝ))) * (ℓ : ℝ)) ∧
      Real.exp ((ℓ : ℝ) / (30 * (K : ℝ))) / (ℓ : ℝ) ≤ (𝒯.card : ℝ) := by
  classical
  let m := 6 * K * ℓ
  let b := ℓ
  have hbm_all : 2 * b ≤ m := by dsimp only [m, b]; nlinarith
  have hbm_le : b ≤ m := by omega
  let univB := (Finset.univ : Finset (Fin m)).powersetCard b
  let isGoodFamily : Finset (Finset (Fin m)) → Prop := fun 𝒯 =>
    𝒯 ⊆ univB ∧
      ∀ I ∈ 𝒯, ∀ J ∈ 𝒯, I ≠ J → ((I ∩ J).card : ℝ) ≤ (5 / (12 * (K : ℝ))) * (b : ℝ)
  let cands := univB.powerset.filter isGoodFamily
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _,
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
  obtain ⟨𝒯, h𝒯mem, h𝒯max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  have h𝒯good : isGoodFamily 𝒯 := (Finset.mem_filter.mp h𝒯mem).2
  have h𝒯cards : ∀ I ∈ 𝒯, I.card = b := fun I hI => (Finset.mem_powersetCard.mp (h𝒯good.1 hI)).2
  refine ⟨𝒯, h𝒯cards, h𝒯good.2, ?_⟩
  let badBall : Finset (Fin m) → Finset (Finset (Fin m)) := fun I =>
    univB.filter fun J => (5 / (12 * (K : ℝ))) * (b : ℝ) < ((I ∩ J).card : ℝ)
  have hcover : univB ⊆ 𝒯.biUnion badBall := by
    intro J hJ
    by_cases hJmem : J ∈ 𝒯
    · refine Finset.mem_biUnion.mpr ⟨J, hJmem, Finset.mem_filter.mpr ⟨hJ, ?_⟩⟩
      rw [Finset.inter_self, (Finset.mem_powersetCard.mp hJ).2]
      have hK10 : (10 : ℝ) ≤ K := by exact_mod_cast hK
      have hbpos : (0 : ℝ) < b := by positivity
      have hlt : 5 / (12 * (K : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    · by_contra hnot
      simp only [Finset.mem_biUnion, badBall, Finset.mem_filter, not_exists, not_and,
        not_lt] at hnot
      have hnew_good : isGoodFamily (insert J 𝒯) := by
        refine ⟨Finset.insert_subset hJ h𝒯good.1, ?_⟩
        intro I₁ h₁ I₂ h₂ hne
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact False.elim (hne rfl)
        · rw [Finset.inter_comm]; exact hnot I₂ h₂' hJ
        · exact hnot I₁ h₁' hJ
        · exact h𝒯good.2 I₁ h₁' I₂ h₂' hne
      have hnew_cand : insert J 𝒯 ∈ cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hnew_good.1, hnew_good⟩
      have hle := h𝒯max (insert J 𝒯) hnew_cand
      rw [Finset.card_insert_of_notMem hJmem] at hle
      omega
  let S : Finset ℕ :=
    (Finset.Icc 1 b).filter (fun k : ℕ => (5 / (12 * (K : ℝ))) * (b : ℝ) < (k : ℝ))
  have hball_bound : ∀ I ∈ univB,
      ((badBall I).card : ℝ) ≤
        (b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ) := by
    intro I hI
    have hIcard : I.card = b := (Finset.mem_powersetCard.mp hI).2
    have hK10 : (10 : ℝ) ≤ K := by exact_mod_cast hK
    have hbpos : (0 : ℝ) < b := by positivity
    have hcm_pos : (0 : ℝ) < Nat.choose m b := by exact_mod_cast Nat.choose_pos hbm_le
    have hpart : (badBall I).card =
        ∑ k ∈ S, (univB.filter fun J => (I ∩ J).card = k).card := by
      have hdisj : Set.PairwiseDisjoint (S : Set ℕ)
          (fun k => univB.filter fun J => (I ∩ J).card = k) := by
        intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun J h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext J
      simp only [badBall, S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro ⟨hJu, hlt⟩
        have hpos : 1 ≤ (I ∩ J).card := by
          have : (0 : ℝ) < ((I ∩ J).card : ℝ) := lt_of_le_of_lt (by positivity) hlt
          have : 0 < (I ∩ J).card := by exact_mod_cast this
          omega
        have hle : (I ∩ J).card ≤ b := by
          calc (I ∩ J).card ≤ I.card := Finset.card_le_card Finset.inter_subset_left
            _ = b := hIcard
        exact ⟨(I ∩ J).card, ⟨⟨hpos, hle⟩, hlt⟩, hJu, rfl⟩
      · rintro ⟨k, ⟨_, hlt⟩, hJu, rfl⟩
        exact ⟨hJu, hlt⟩
    have hslice : ∀ k ≤ b,
        (univB.filter fun J => (I ∩ J).card = k).card =
          Nat.choose b k * Nat.choose (m - b) (b - k) := by
      intro k hk
      have hcompl_card : (Finset.univ \ I).card = m - b := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
          hIcard]
      have hrhs : Nat.choose b k * Nat.choose (m - b) (b - k) =
          (I.powersetCard k ×ˢ (Finset.univ \ I).powersetCard (b - k)).card := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          hIcard, hcompl_card]
      rw [hrhs]
      refine Finset.card_bij (fun J _ => (I ∩ J, J \ I)) ?_ ?_ ?_
      · intro J hJ
        simp only [univB, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product] at hJ ⊢
        refine ⟨⟨Finset.inter_subset_left, hJ.2⟩,
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ J) (Finset.Subset.rfl), ?_⟩⟩
        have hsum := Finset.card_inter_add_card_sdiff J I
        rw [Finset.inter_comm] at hsum
        omega
      · intro J₁ _ J₂ _ hEq
        have h1 : I ∩ J₁ = I ∩ J₂ := congrArg Prod.fst hEq
        have h2 : J₁ \ I = J₂ \ I := congrArg Prod.snd hEq
        calc J₁ = (J₁ \ I) ∪ (J₁ ∩ I) := (Finset.sdiff_union_inter J₁ I).symm
          _ = (J₁ \ I) ∪ (I ∩ J₁) := by rw [Finset.inter_comm]
          _ = (J₂ \ I) ∪ (I ∩ J₂) := by rw [h1, h2]
          _ = (J₂ \ I) ∪ (J₂ ∩ I) := by rw [Finset.inter_comm]
          _ = J₂ := Finset.sdiff_union_inter J₂ I
      · rintro ⟨S₁, S₂⟩ hS
        simp only [Finset.mem_product, Finset.mem_powersetCard] at hS
        have hdisjS : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hS.2.1 hx2)).2 (hS.1.1 hx1)
        refine ⟨S₁ ∪ S₂, ?_, ?_⟩
        · simp only [univB, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjS, hS.1.2, hS.2.2]; omega
          · have hIS : I ∩ (S₁ ∪ S₂) = S₁ := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hxI, hx1 | hx2⟩
                · exact hx1
                · exact False.elim ((Finset.mem_sdiff.mp (hS.2.1 hx2)).2 hxI)
              · intro hx1; exact ⟨hS.1.1 hx1, Or.inl hx1⟩
            rw [hIS, hS.1.2]
        · ext x
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxI, hx1 | hx2⟩
              · exact hx1
              · exact False.elim ((Finset.mem_sdiff.mp (hS.2.1 hx2)).2 hxI)
            · intro hx1; exact ⟨hS.1.1 hx1, Or.inl hx1⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hx1 | hx2, hxI⟩
              · exact False.elim (hxI (hS.1.1 hx1))
              · exact hx2
            · intro hx2; exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hS.2.1 hx2)).2⟩
    have hterm : ∀ k ∈ S,
        ((Nat.choose b k * Nat.choose (m - b) (b - k) : ℕ) : ℝ) ≤
          Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ) := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkb⟩, hk_gt⟩ := hk
      have hk_pos : (0 : ℝ) < k := by positivity
      rw [← div_le_iff₀ hcm_pos]
      have hdiv : ((Nat.choose b k * Nat.choose (m - b) (b - k) : ℕ) : ℝ) /
            (Nat.choose m b : ℝ) =
          (Nat.choose b k : ℝ) *
            ((Nat.choose (m - b) (b - k) : ℝ) / (Nat.choose m b : ℝ)) := by
        push_cast; ring
      rw [hdiv]
      have h1 := choose_le_exp_pow (b := b) hk1
      have h2 := choose_ratio_le hbm_all hkb
      have hprod_le : (Nat.choose b k : ℝ) *
            ((Nat.choose (m - b) (b - k) : ℝ) / (Nat.choose m b : ℝ)) ≤
          ((Real.exp 1 * (b : ℝ) / (k : ℝ)) * ((b : ℝ) / (m : ℝ))) ^ k *
            Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ)) := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity)
        simpa [mul_pow, mul_assoc] using this
      refine hprod_le.trans ?_
      have hα : (b : ℝ) / (m : ℝ) = 1 / (6 * (K : ℝ)) := by
        have hm_eq : (m : ℝ) = 6 * (K : ℝ) * (b : ℝ) := by simp only [m, b]; push_cast; ring
        rw [hm_eq]
        field_simp [hbpos.ne', (show (0 : ℝ) < K by positivity).ne']
      have hbase_eq : (Real.exp 1 * (b : ℝ) / (k : ℝ)) * ((b : ℝ) / (m : ℝ)) =
          (Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ)) := by
        rw [hα]; ring
      rw [hbase_eq]
      have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      by_cases hk_big : (b : ℝ) / (2 * (K : ℝ)) ≤ (k : ℝ)
      · have hbase_le : (Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ)) ≤ Real.exp (-1 / 11) := by
          have h1 : (Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ)) ≤ Real.exp 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
            have : (b : ℝ) ≤ 2 * (K : ℝ) * (k : ℝ) := by
              linarith [(div_le_iff₀ (by positivity)).mp hk_big]
            nlinarith [Real.exp_pos 1]
          have h2 : Real.exp 1 / 3 ≤ Real.exp (-1 / 11) := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm,
              ← div_le_iff₀ (Real.exp_pos _)]
            have hinv : Real.exp 1 / Real.exp (-1 / 11) = Real.exp 1 * Real.exp (1 / 11) := by
              rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf
            rw [hinv]
            have hexp11 : Real.exp (1 / 11 : ℝ) ≤ 1.1 := by
              have h := Real.add_one_le_exp (-1 / 11 : ℝ)
              have hinv' : Real.exp (1 / 11 : ℝ) = (Real.exp (-1 / 11 : ℝ))⁻¹ := by
                rw [← Real.exp_neg]; ring_nf
              rw [hinv']
              have hpos : (0 : ℝ) < 10 / 11 := by norm_num
              have hle : (10 / 11 : ℝ) ≤ Real.exp (-1 / 11 : ℝ) := by linarith
              calc (Real.exp (-1 / 11 : ℝ))⁻¹ ≤ (10 / 11 : ℝ)⁻¹ := inv_anti₀ hpos hle
                _ = 1.1 := by norm_num
            nlinarith [Real.exp_pos (1 / 11 : ℝ)]
          exact h1.trans h2
        have hexp2 : Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        calc ((Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ))) ^ k *
              Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ))
            ≤ (Real.exp (-1 / 11)) ^ k * 1 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hbase_le k) hexp2 (by positivity)
                (by positivity)
          _ = Real.exp (-(k : ℝ) / 11) := by
              rw [mul_one, ← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) := by
              refine Real.exp_le_exp.mpr ?_
              have hKpos : (0 : ℝ) < K := by positivity
              have : (b : ℝ) / (30 * (K : ℝ)) ≤ (k : ℝ) / 11 := by
                have h1 : (b : ℝ) / (2 * (K : ℝ)) / 11 ≤ (k : ℝ) / 11 :=
                  div_le_div_of_nonneg_right hk_big (by norm_num)
                have h2 : (b : ℝ) / (30 * (K : ℝ)) ≤ (b : ℝ) / (2 * (K : ℝ)) / 11 := by
                  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
                exact h2.trans h1
              linarith
      · push Not at hk_big
        have hbase_le : (Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ)) ≤ Real.exp (1 / 10) := by
          have h1 : (Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ)) ≤ 2 * Real.exp 1 / 5 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
            have : 5 * (b : ℝ) < 12 * (K : ℝ) * (k : ℝ) := by
              have h := (div_mul_eq_mul_div 5 (12 * (K : ℝ)) (b : ℝ)) ▸ hk_gt
              linarith [(div_lt_iff₀ (by positivity)).mp h]
            nlinarith [Real.exp_pos 1]
          have h2 : 2 * Real.exp 1 / 5 ≤ Real.exp (1 / 10 : ℝ) := by
            have := Real.add_one_le_exp (1 / 10 : ℝ)
            linarith
          exact h1.trans h2
        have hpow_le : ((Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ))) ^ k ≤
            Real.exp ((b : ℝ) / (20 * (K : ℝ))) := by
          calc ((Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ))) ^ k
              ≤ (Real.exp (1 / 10 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
            _ = Real.exp ((k : ℝ) / 10) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp ((b : ℝ) / (20 * (K : ℝ))) := by
                refine Real.exp_le_exp.mpr ?_
                have : (k : ℝ) / 10 ≤ (b : ℝ) / (2 * (K : ℝ)) / 10 :=
                  div_le_div_of_nonneg_right hk_big.le (by norm_num)
                linarith [show (b : ℝ) / (2 * (K : ℝ)) / 10 = (b : ℝ) / (20 * (K : ℝ)) by ring]
        have hsec_le : Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ)) ≤
            Real.exp (-((b : ℝ) / (10 * (K : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          have hbk : (19 / 20 : ℝ) * (b : ℝ) ≤ ((b - k : ℕ) : ℝ) := by
            rw [Nat.cast_sub hkb]
            have : (b : ℝ) / (2 * (K : ℝ)) ≤ (b : ℝ) / 20 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)]
              nlinarith
            linarith
          have hsq : (19 / 20 : ℝ) ^ 2 * (b : ℝ) ^ 2 ≤ ((b - k : ℕ) : ℝ) ^ 2 := by
            have : ((19 / 20 : ℝ) * (b : ℝ)) ^ 2 ≤ ((b - k : ℕ) : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hbk 2
            linarith
          have hm_eq : (m : ℝ) = 6 * (K : ℝ) * (b : ℝ) := by simp only [m, b]; push_cast; ring
          rw [hm_eq, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc ((Real.exp 1 * (b : ℝ)) / (6 * (K : ℝ) * (k : ℝ))) ^ k *
              Real.exp (-(((b - k : ℕ) : ℝ) ^ 2) / (m : ℝ))
            ≤ Real.exp ((b : ℝ) / (20 * (K : ℝ))) * Real.exp (-((b : ℝ) / (10 * (K : ℝ)))) :=
              mul_le_mul hpow_le hsec_le (by positivity) (by positivity)
          _ = Real.exp (-((b : ℝ) / (20 * (K : ℝ)))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) := by
              refine Real.exp_le_exp.mpr ?_
              have : (b : ℝ) / (30 * (K : ℝ)) ≤ (b : ℝ) / (20 * (K : ℝ)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              linarith
    rw [hpart, Nat.cast_sum]
    calc (∑ k ∈ S, ((univB.filter fun J => (I ∩ J).card = k).card : ℝ))
        ≤ ∑ _k ∈ S, Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkb : k ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          rw [hslice k hkb]
          exact hterm k hk
      _ = (S.card : ℝ) * (Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b : ℝ) * (Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : S.card ≤ (Finset.Icc 1 b).card := Finset.card_filter_le _ _
          have hicc : (Finset.Icc 1 b).card = b := by simp
          exact_mod_cast (hle.trans_eq hicc)
      _ = (b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ) := by ring
  have hcov_card : (Nat.choose m b : ℝ) ≤
      (𝒯.card : ℝ) * ((b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ)) := by
    have h1 : univB.card ≤ ∑ I ∈ 𝒯, (badBall I).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 : univB.card = Nat.choose m b := by
      simp [univB, Finset.card_powersetCard]
    rw [h2] at h1
    calc (Nat.choose m b : ℝ)
        ≤ ∑ I ∈ 𝒯, ((badBall I).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _I ∈ 𝒯, ((b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) * (Nat.choose m b : ℝ)) :=
          Finset.sum_le_sum fun I hI => hball_bound I (h𝒯good.1 hI)
      _ = (𝒯.card : ℝ) * ((b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) *
            (Nat.choose m b : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcm_pos : (0 : ℝ) < Nat.choose m b := by exact_mod_cast Nat.choose_pos hbm_le
  have hcancel : 1 ≤ (𝒯.card : ℝ) * ((b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ))))) := by
    have : (Nat.choose m b : ℝ) * 1 ≤
        (Nat.choose m b : ℝ) *
          ((𝒯.card : ℝ) * ((b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))))) := by
      linarith
    exact le_of_mul_le_mul_left this hcm_pos
  have hbpos : (0 : ℝ) < b := by positivity
  rw [div_le_iff₀ hbpos]
  have hmul := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos ((b : ℝ) / (30 * (K : ℝ)))).le
  have hinv : Real.exp ((b : ℝ) / (30 * (K : ℝ))) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp ((b : ℝ) / (30 * (K : ℝ)))
      = Real.exp ((b : ℝ) / (30 * (K : ℝ))) * 1 := (mul_one _).symm
    _ ≤ Real.exp ((b : ℝ) / (30 * (K : ℝ))) *
          ((𝒯.card : ℝ) * ((b : ℝ) * Real.exp (-((b : ℝ) / (30 * (K : ℝ)))))) := hmul
    _ = (𝒯.card : ℝ) * (b : ℝ) *
          (Real.exp ((b : ℝ) / (30 * (K : ℝ))) * Real.exp (-((b : ℝ) / (30 * (K : ℝ))))) := by ring
    _ = (𝒯.card : ℝ) * (b : ℝ) := by rw [hinv, mul_one]

end Papers.arxiv_2107_07841
