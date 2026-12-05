module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "On the equality of
   Dedekind sums", arXiv:2102.06374v2, https://arxiv.org/abs/2102.06374. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06374.PrimeFamilies

import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.NormNum.Prime

/-!
# Three-Prime Suitable Sets and Equal-Value Count Multiplicities

This module formalizes the $r = 3$ suitable-set counts, square-free equal-value parity,
positivity and $r = 3$ parity-bound range $\{2, 4, 6, 8\}$ for $N(c, b)$, unconditional existence
of $2^k$ equal-value multiplicities for all $1 \le k \le r$, and three-prime $2$-power multiplicity
witnesses from Sections 1 and 3 of Kurt Girstmair's *On the equality of Dedekind sums*
(`arXiv:2102.06374`), under standard Lean axioms:

- `corollary1_r3_twenty_four_suitable_sets` and `corollary1_r3_unordered_twenty_four`: for three
  distinct primes $p_0, p_1, p_2 \equiv \pm 1 \pmod 5$, the $8$ arguments with
  $S(c, b) = 3 / b - 3$ form $48$ ordered ($24$ unordered) suitable sets $\{c, d\}$ for
  $b = p_0 p_1 p_2$.
- `corollary1_r3_twenty_four_witness`: intended-domain witness instantiating
  `corollary1_r3_unordered_twenty_four` at $p = [11, 19, 29]$ ($b = 6061$).
- `equalValueCount_eq_one_or_even`: for any square-free modulus $b$, the equal-value count
  $N(c, b)$ equals $1$ or is even.
- `equalValueCount_pos_of_isCoprime`: for any modulus $b > 1$ and integer $c$ coprime to $b$,
  $N(c, b) \ge 1$.
- `equalValueCount_r3_gt_one_mem`: for a square-free modulus $b$ with three distinct prime
  factors, any value $N(c, b) > 1$ lies in $\{2, 4, 6, 8\}$.
- `theorem3_equalValueCount_exists`: for every $1 \le k \le r$, there exist a square-free
  modulus $b$ with $\omega(b) = r$ distinct prime factors and an integer $c$ coprime to $b$
  such that $N(c, b) = 2^k$.
- `equalValueCount_r3_two_four_eight_witnesses`: explicit square-free three-prime moduli
  realizing $N(c, b) \in \{2, 4, 8\}$ via Theorem 3.

## Source correspondence

- `main.tex` (Sections 1 and 3):
  - $r = 3$ remark giving $24$ suitable sets (lines 301–303):
    `corollary1_r3_twenty_four_suitable_sets`, `corollary1_r3_unordered_twenty_four`.
  - Square-free parity remark and $r = 3$ parity-bound range $\{2, 4, 6, 8\}$ (lines 520–523):
    `equalValueCount_eq_one_or_even`, `equalValueCount_pos_of_isCoprime`,
    `equalValueCount_r3_gt_one_mem`.
  - General and three-prime $2$-power values $N(c, b) = 2^k$ (lines 310–311, 520–522):
    `theorem3_equalValueCount_exists`, `equalValueCount_r3_two_four_eight_witnesses`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06374

open Finset
open scoped Function

private lemma squarefree_and_card_primeFactors_three (p : Fin 3 → ℕ)
    (hp_prime : ∀ i : Fin 3, (p i).Prime) (hp_inj : Function.Injective p) :
    Squarefree (∏ i : Fin 3, p i) ∧ (∏ i : Fin 3, p i).primeFactors.card = 3 := by
  rw [Fin.prod_univ_three]
  have h01 : Nat.Coprime (p 0) (p 1) :=
    (Nat.coprime_primes (hp_prime 0) (hp_prime 1)).mpr (hp_inj.ne (by decide))
  have h02 : Nat.Coprime (p 0) (p 2) :=
    (Nat.coprime_primes (hp_prime 0) (hp_prime 2)).mpr (hp_inj.ne (by decide))
  have h12 : Nat.Coprime (p 1) (p 2) :=
    (Nat.coprime_primes (hp_prime 1) (hp_prime 2)).mpr (hp_inj.ne (by decide))
  refine ⟨(Nat.squarefree_mul (h02.mul_left h12)).mpr
    ⟨(Nat.squarefree_mul h01).mpr ⟨(hp_prime 0).squarefree, (hp_prime 1).squarefree⟩,
      (hp_prime 2).squarefree⟩, ?_⟩
  rw [Nat.Coprime.primeFactors_mul (h02.mul_left h12),
    Nat.Coprime.primeFactors_mul h01,
    (hp_prime 0).primeFactors, (hp_prime 1).primeFactors, (hp_prime 2).primeFactors]
  have hne01 : p 0 ≠ p 1 := hp_inj.ne (by decide)
  have hne02 : p 0 ≠ p 2 := hp_inj.ne (by decide)
  have hne12 : p 1 ≠ p 2 := hp_inj.ne (by decide)
  rw [Finset.union_singleton, Finset.union_singleton,
    Finset.card_insert_of_notMem (by simp [hne12.symm, hne02.symm]),
    Finset.card_insert_of_notMem (by simp [hne01.symm]),
    Finset.card_singleton]

section SuitableSetsR3

attribute [local instance] Classical.propDecidable

/-- For three distinct primes $p_0, p_1, p_2 \equiv \pm 1 \pmod 5$ with $b = p_0 p_1 p_2$, the
$8$ arguments $c \in \{1, \dots, b - 1\}$ with $S(c, b) = 3 / b - 3$ form $48$ ordered suitable
pairs $(c, d)$ (corresponding to $24$ unordered suitable sets $\{c, d\}$). -/
theorem corollary1_r3_twenty_four_suitable_sets (p : Fin 3 → ℕ)
    (hp_prime : ∀ i : Fin 3, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_mod5 : ∀ i : Fin 3, (p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) :
    let b := ∏ i : Fin 3, p i
    let S₀ := (Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
      Nat.Coprime c b ∧ normalizedDedekindSum (c : ℤ) b = 3 / (b : ℝ) - 3
    ((S₀ ×ˢ S₀).filter fun q : ℕ × ℕ ↦ IsSuitablePair b (q.1 : ℤ) (q.2 : ℤ)).card = 48 := by
  dsimp only
  set b : ℕ := ∏ i : Fin 3, p i
  set S₀ : Finset ℕ := (Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
    Nat.Coprime c b ∧ normalizedDedekindSum (c : ℤ) b = 3 / (b : ℝ) - 3
  have hcard : S₀.card = 8 := by
    simpa [S₀, b] using corollary1 (r := 3) (by decide) p hp_prime hp_inj hp_mod5
  have hb_pos : 0 < b := Finset.prod_pos fun i _ ↦ (hp_prime i).pos
  have hb_ge11 : 11 ≤ b := by
    have h11 : 11 ≤ p 0 := eleven_le_of_prime_mod5 (hp_prime 0) (hp_mod5 0)
    exact h11.trans (Nat.le_of_dvd hb_pos (Finset.dvd_prod_of_mem p (Finset.mem_univ 0)))
  have hval_ne : (3 : ℝ) / (b : ℝ) - 3 ≠ 0 := by
    have h := theorem3_value_ne_zero (r := 3) (k := 3) (by decide) le_rfl p hp_prime
      (fun i _ ↦ hp_mod5 i)
    have ht1 : (∏ i : Fin 3, if 3 ≤ (i : ℕ) then p i else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [Nat.not_le_of_lt i.isLt]
    have h12 : ((1 : ℝ) ^ 2 + 2) = 3 := by norm_num
    dsimp only at h
    rwa [ht1, Nat.cast_one, h12] at h
  have hb_sqf : Squarefree b := (squarefree_and_card_primeFactors_three p hp_prime hp_inj).1
  have hS₀_fib : ∀ c ∈ S₀,
      (S₀.filter fun d : ℕ ↦ IsSuitablePair b (c : ℤ) (d : ℤ)).card = 6 := by
    intro c hc
    have hc_mem := mem_filter.mp hc
    have hc_icc := mem_Icc.mp hc_mem.1
    have hc_cop : Nat.Coprime c b := hc_mem.2.1
    have hc_S : normalizedDedekindSum (c : ℤ) b = 3 / (b : ℝ) - 3 := hc_mem.2.2
    let cStar : ℕ := ((c : ZMod b)⁻¹).val
    have hunit_c : IsUnit (c : ZMod b) := (ZMod.isUnit_iff_coprime c b).mpr hc_cop
    have hmul_zmod : (c : ZMod b) * (cStar : ZMod b) = 1 := by
      have : NeZero b := ⟨hb_pos.ne'⟩
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit_c]
    have hcStar_lt : cStar < b := by
      have : NeZero b := ⟨hb_pos.ne'⟩
      exact ZMod.val_lt _
    have hcStar_inv : (c : ℤ) * (cStar : ℤ) ≡ 1 [ZMOD (b : ℤ)] := by
      have h0 : (((c : ℤ) * (cStar : ℤ) - 1 : ℤ) : ZMod b) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hmul_zmod
      exact ((ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp h0 |> Int.modEq_iff_dvd.mpr).symm
    have hcStar_pos : 1 ≤ cStar := by
      by_contra h0
      have hz : cStar = 0 := by omega
      rw [hz, Nat.cast_zero, mul_zero] at hcStar_inv
      obtain ⟨q, hq⟩ := hcStar_inv.dvd
      have : (b : ℤ) ∣ 1 := ⟨q, by linear_combination hq⟩
      have := Int.le_of_dvd zero_lt_one this
      omega
    have hcStar_cop : Nat.Coprime cStar b := by
      have hunit_star : IsUnit (cStar : ZMod b) :=
        isUnit_iff_exists_inv.mpr ⟨(c : ZMod b), by rwa [mul_comm]⟩
      exact (ZMod.isUnit_iff_coprime cStar b).mp hunit_star
    have hcStar_S : normalizedDedekindSum (cStar : ℤ) b = 3 / (b : ℝ) - 3 := by
      rw [← normalizedDedekindSum_eq_of_mul_modEq_one hcStar_inv, hc_S]
    have hcStar_mem : cStar ∈ S₀ :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hcStar_pos, Nat.le_pred_of_lt hcStar_lt⟩, hcStar_cop, hcStar_S⟩
    have hc_ne_star : c ≠ cStar := by
      intro heq
      have hsq : (c : ℤ) ^ 2 ≡ 1 [ZMOD (b : ℤ)] := by
        rw [sq]
        nth_rw 2 [heq]
        exact hcStar_inv
      have hS_sub : S₀ ⊆ {c} := fun e he ↦ by
        rw [mem_singleton]
        have hS_eq : ∀ d ∈ S₀, d ∈ (Finset.Icc 1 (b - 1)).filter (fun d : ℕ ↦
            Nat.Coprime d b ∧
              normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum (c : ℤ) b) :=
          fun d hd ↦ by
            have hdm := mem_filter.mp hd
            exact mem_filter.mpr ⟨hdm.1, hdm.2.1, hdm.2.2.trans hc_S.symm⟩
        exact eq_of_mem_equalValue_of_sq_modEq_one hb_sqf (hS_eq c hc) (hS_eq e he) hsq
      have hle1 : S₀.card ≤ 1 := (Finset.card_le_card hS_sub).trans (by simp)
      omega
    have hfilt_sdiff : (S₀.filter fun d : ℕ ↦ IsSuitablePair b (c : ℤ) (d : ℤ)) =
        S₀ \ {c, cStar} := by
      ext d
      simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hd, hsuit⟩
        refine ⟨hd, ?_⟩
        rintro (rfl | rfl)
        · exact hsuit.not_modEq rfl
        · exact hsuit.not_mul_modEq_one hcStar_inv
      · rintro ⟨hd, hdne⟩
        have hdm := mem_filter.mp hd
        have hd_icc := mem_Icc.mp hdm.1
        have hnot_eq : ¬ (c : ℤ) ≡ (d : ℤ) [ZMOD (b : ℤ)] := by
          intro hmod
          obtain ⟨m, hm⟩ := hmod.dvd
          have hc1 : (1 : ℤ) ≤ (c : ℤ) := by omega
          have hc2 : (c : ℤ) ≤ (b : ℤ) - 1 := by omega
          have hd1 : (1 : ℤ) ≤ (d : ℤ) := by omega
          have hd2 : (d : ℤ) ≤ (b : ℤ) - 1 := by omega
          have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb_pos
          have hm0 : m = 0 := by nlinarith
          rw [hm0, mul_zero, sub_eq_zero] at hm
          exact hdne (Or.inl (Int.ofNat.inj hm))
        have hnot_inv : ¬ (c : ℤ) * (d : ℤ) ≡ 1 [ZMOD (b : ℤ)] := by
          intro hmod
          have : NeZero b := ⟨hb_pos.ne'⟩
          have h0 : (((c : ℤ) * (d : ℤ) - 1 : ℤ) : ZMod b) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mpr hmod.symm.dvd
          push_cast at h0
          have hmul1 : (c : ZMod b) * (d : ZMod b) = 1 := sub_eq_zero.mp h0
          have hd_zmod : (d : ZMod b) = (c : ZMod b)⁻¹ := by
            calc (d : ZMod b) = 1 * (d : ZMod b) := (one_mul _).symm
              _ = ((c : ZMod b)⁻¹ * (c : ZMod b)) * (d : ZMod b) := by
                  rw [ZMod.inv_mul_of_unit _ hunit_c]
              _ = (c : ZMod b)⁻¹ * ((c : ZMod b) * (d : ZMod b)) := by ring
              _ = (c : ZMod b)⁻¹ := by rw [hmul1, mul_one]
          have hd_lt : d < b := by omega
          have hdeq : d = cStar := by
            rw [← ZMod.val_natCast_of_lt hd_lt, hd_zmod]
          exact hdne (Or.inr hdeq)
        refine ⟨hd, hb_pos, Nat.Coprime.isCoprime hc_cop, Nat.Coprime.isCoprime hdm.2.1,
          hnot_eq, hnot_inv, hc_S.trans hdm.2.2.symm, by rw [hc_S]; exact hval_ne⟩
    rw [hfilt_sdiff]
    have hsub : ({c, cStar} : Finset ℕ) ⊆ S₀ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact hc
      · rw [mem_singleton.mp hx1]; exact hcStar_mem
    rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hc_ne_star]
  have hprod_eq :
      ((S₀ ×ˢ S₀).filter fun q : ℕ × ℕ ↦ IsSuitablePair b (q.1 : ℤ) (q.2 : ℤ)).card =
        ∑ c ∈ S₀, (S₀.filter fun d : ℕ ↦ IsSuitablePair b (c : ℤ) (d : ℤ)).card := by
    have hbi : ((S₀ ×ˢ S₀).filter fun q : ℕ × ℕ ↦ IsSuitablePair b (q.1 : ℤ) (q.2 : ℤ)) =
        S₀.biUnion fun c ↦ (S₀.filter fun d : ℕ ↦ IsSuitablePair b (c : ℤ) (d : ℤ)).map
          ⟨fun d ↦ (c, d), fun d₁ d₂ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨c, d⟩
      simp only [mem_filter, mem_product, mem_biUnion, mem_map]
      constructor
      · rintro ⟨⟨hc, hd⟩, hsuit⟩
        exact ⟨c, hc, d, ⟨hd, hsuit⟩, rfl⟩
      · rintro ⟨c', hc', d', ⟨hd', hsuit⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨⟨hc', hd'⟩, hsuit⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ by simp
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [mem_map] at h1 h2
      rcases h1 with ⟨d₁, _, hd1⟩
      rcases h2 with ⟨d₂, _, hd2⟩
      exact hne ((Prod.ext_iff.mp (hd1.trans hd2.symm)).1)
  rw [hprod_eq, Finset.sum_congr rfl hS₀_fib, Finset.sum_const, hcard]
  norm_num

/-- Unordered version of the $r = 3$ count: there are $24$ two-element suitable sets
$\{c, d\} \subseteq S_0$ for $b = p_0 p_1 p_2$. -/
theorem corollary1_r3_unordered_twenty_four (p : Fin 3 → ℕ)
    (hp_prime : ∀ i : Fin 3, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_mod5 : ∀ i : Fin 3, (p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) :
    let b := ∏ i : Fin 3, p i
    let S₀ := (Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
      Nat.Coprime c b ∧ normalizedDedekindSum (c : ℤ) b = 3 / (b : ℝ) - 3
    ((S₀.powersetCard 2).filter fun s : Finset ℕ ↦
      ∃ c ∈ s, ∃ d ∈ s, c < d ∧ IsSuitablePair b (c : ℤ) (d : ℤ)).card = 24 := by
  dsimp only
  set b : ℕ := ∏ i : Fin 3, p i
  set S₀ : Finset ℕ := (Finset.Icc 1 (b - 1)).filter fun c : ℕ ↦
    Nat.Coprime c b ∧ normalizedDedekindSum (c : ℤ) b = 3 / (b : ℝ) - 3
  have h48 := corollary1_r3_twenty_four_suitable_sets p hp_prime hp_inj hp_mod5
  dsimp only at h48
  let P := (S₀ ×ˢ S₀).filter fun q : ℕ × ℕ ↦ IsSuitablePair b (q.1 : ℤ) (q.2 : ℤ)
  let P_lt := P.filter fun q : ℕ × ℕ ↦ q.1 < q.2
  let P_gt := P.filter fun q : ℕ × ℕ ↦ q.2 < q.1
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hlt := (mem_filter.mp h1).2
    have hgt := (mem_filter.mp h2).2
    omega
  have hunion : P_lt ∪ P_gt = P := by
    ext ⟨c, d⟩
    simp only [P_lt, P_gt, P, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : c ≠ d := by
        rintro rfl
        exact h.2.not_modEq rfl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, hgt⟩
  have hswap : P_lt.card = P_gt.card := by
    refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
    · intro ⟨c, d⟩ hq
      have hqm := mem_filter.mp hq
      have hPm := mem_filter.mp (show (c, d) ∈ P from hqm.1)
      have hS := mem_product.mp hPm.1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS.2, hS.1⟩, hPm.2.symm⟩, hqm.2⟩
    · intro ⟨c₁, d₁⟩ _ ⟨c₂, d₂⟩ _ heq
      obtain ⟨hd, hc⟩ := Prod.ext_iff.mp heq
      exact Prod.ext hc hd
    · intro ⟨c, d⟩ hq
      have hqm := mem_filter.mp hq
      have hPm := mem_filter.mp (show (c, d) ∈ P from hqm.1)
      have hS := mem_product.mp hPm.1
      exact ⟨(d, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS.2, hS.1⟩,
        hPm.2.symm⟩, hqm.2⟩, rfl⟩
  have h24 : P_lt.card = 24 := by
    have hsum : P_lt.card + P_gt.card = 48 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact h48
    omega
  rw [← h24]
  refine (Finset.card_bij (fun (q : ℕ × ℕ) _ ↦ ({q.1, q.2} : Finset ℕ)) ?_ ?_ ?_).symm
  · intro ⟨c, d⟩ hq
    have hqm := mem_filter.mp hq
    have hPm := mem_filter.mp (show (c, d) ∈ P from hqm.1)
    have hS := mem_product.mp hPm.1
    have hcd : c ≠ d := hqm.2.ne
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, Finset.card_pair hcd⟩,
      c, mem_insert_self c {d}, d, mem_insert_of_mem (mem_singleton_self d), hqm.2, hPm.2⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx1
    · exact hS.1
    · rw [mem_singleton.mp hx1]; exact hS.2
  · intro ⟨c₁, d₁⟩ hq₁ ⟨c₂, d₂⟩ hq₂ heq
    have h1 := (mem_filter.mp hq₁).2
    have h2 := (mem_filter.mp hq₂).2
    have hmem1 : c₁ ∈ ({c₂, d₂} : Finset ℕ) := heq ▸ mem_insert_self c₁ {d₁}
    have hmem2 : d₁ ∈ ({c₂, d₂} : Finset ℕ) := heq ▸ mem_insert_of_mem (mem_singleton_self d₁)
    have hmem3 : c₂ ∈ ({c₁, d₁} : Finset ℕ) := heq.symm ▸ mem_insert_self c₂ {d₂}
    have hmem4 : d₂ ∈ ({c₁, d₁} : Finset ℕ) :=
      heq.symm ▸ mem_insert_of_mem (mem_singleton_self d₂)
    simp only [mem_insert, mem_singleton] at hmem1 hmem2 hmem3 hmem4
    exact Prod.ext (by omega) (by omega)
  · intro s hs
    have hsm := mem_filter.mp hs
    have hps := mem_powersetCard.mp hsm.1
    rcases hsm.2 with ⟨c, hcs, d, hds, hlt, hsuit⟩
    exact ⟨(c, d), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hps.1 hcs, hps.1 hds⟩,
      hsuit⟩, hlt⟩, by
      ext x
      constructor
      · intro hx
        rcases mem_insert.mp hx with rfl | hx1
        · exact hcs
        · rw [mem_singleton.mp hx1]; exact hds
      · intro hx
        by_contra hnot
        have hsub : ({c, d, x} : Finset ℕ) ⊆ s := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy1
          · exact hcs
          · rcases mem_insert.mp hy1 with rfl | hy2
            · exact hds
            · rw [mem_singleton.mp hy2]; exact hx
        have hxc : x ≠ c := fun h ↦ hnot (by simp [h])
        have hxd : x ≠ d := fun h ↦ hnot (by simp [h])
        have hcd : c ≠ d := hlt.ne
        have h3 : ({c, d, x} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hcd, hxc.symm]), Finset.card_pair hxd.symm]
        have hle := Finset.card_le_card hsub
        rw [h3, hps.2] at hle
        omega⟩

/-- Non-vacuity witness instantiating `corollary1_r3_unordered_twenty_four` at
$p = [11, 19, 29]$ ($b = 6061$): the $8$ arguments $c \in \{1, \dots, 6060\}$ with
$S(c, 6061) = 3 / 6061 - 3$ form $24$ two-element suitable sets. -/
theorem corollary1_r3_twenty_four_witness :
    let p : Fin 3 → ℕ := ![11, 19, 29]
    (∀ i : Fin 3, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i : Fin 3, (p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) ∧
      let S₀ := (Finset.Icc 1 6060).filter fun c : ℕ ↦
        Nat.Coprime c 6061 ∧ normalizedDedekindSum (c : ℤ) 6061 = 3 / (6061 : ℝ) - 3
      ((S₀.powersetCard 2).filter fun s : Finset ℕ ↦
        ∃ c ∈ s, ∃ d ∈ s, c < d ∧ IsSuitablePair 6061 (c : ℤ) (d : ℤ)).card = 24 := by
  let p : Fin 3 → ℕ := ![11, 19, 29]
  have hp_prime := corollary1_r3_11_19_29_witness.1
  have hp_inj := corollary1_r3_11_19_29_witness.2.1
  have hp_mod5 := corollary1_r3_11_19_29_witness.2.2.1
  have h24 := corollary1_r3_unordered_twenty_four p hp_prime hp_inj hp_mod5
  have hb_eq : (∏ i : Fin 3, p i) = 6061 := by decide
  dsimp only at h24 ⊢
  rw [hb_eq] at h24
  exact ⟨hp_prime, hp_inj, hp_mod5, h24⟩

end SuitableSetsR3

section EqualValueMultiplicities

/-- For any square-free modulus $b$ and integer $c$, the equal-value count $N(c, b)$ is either $1$
or even. -/
theorem equalValueCount_eq_one_or_even {b : ℕ} (hb : Squarefree b) (c : ℤ) :
    equalValueCount c b = 1 ∨ Even (equalValueCount c b) := by
  rw [equalValueCount_def]
  set S : Finset ℕ := (Finset.Icc 1 (b - 1)).filter fun d : ℕ ↦
    Nat.Coprime d b ∧ normalizedDedekindSum (d : ℤ) b = normalizedDedekindSum c b
  by_cases hfix : ∃ d₀ ∈ S, (d₀ : ℤ) ^ 2 ≡ 1 [ZMOD (b : ℤ)]
  · rcases hfix with ⟨d₀, hd₀, hsq⟩
    left
    have hsub : S ⊆ {d₀} := fun e he ↦ by
      rw [mem_singleton]
      exact eq_of_mem_equalValue_of_sq_modEq_one hb hd₀ he hsq
    have hsup : {d₀} ⊆ S := Finset.singleton_subset_iff.mpr hd₀
    rw [Finset.Subset.antisymm hsub hsup, Finset.card_singleton]
  · right
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
    have : NeZero b := ⟨hb_pos.ne'⟩
    let g : ℕ → ℕ := fun d ↦ ((d : ZMod b)⁻¹).val
    refine even_card_of_fixedPointFree_invol S g ?_ ?_ ?_
    · intro d hd
      have hdm := mem_filter.mp hd
      have hunit : IsUnit (d : ZMod b) := (ZMod.isUnit_iff_coprime d b).mpr hdm.2.1
      have hmul : (d : ZMod b) * (g d : ZMod b) = 1 := by
        dsimp only [g]
        rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit]
      have hinv : (d : ℤ) * (g d : ℤ) ≡ 1 [ZMOD (b : ℤ)] := by
        have h0 : (((d : ℤ) * (g d : ℤ) - 1 : ℤ) : ZMod b) = 0 := by
          push_cast; exact sub_eq_zero.mpr hmul
        exact ((ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp h0 |> Int.modEq_iff_dvd.mpr).symm
      have hg_lt : g d < b := ZMod.val_lt _
      have hg_pos : 1 ≤ g d := by
        by_contra h0
        have hz : g d = 0 := by omega
        rw [hz, Nat.cast_zero, mul_zero] at hinv
        obtain ⟨q, hq⟩ := hinv.dvd
        have hdvd1 : (b : ℤ) ∣ 1 := ⟨q, by linear_combination hq⟩
        have hb1 : b = 1 := by
          have := Int.le_of_dvd zero_lt_one hdvd1
          omega
        have hd_icc := mem_Icc.mp hdm.1
        omega
      have hg_cop : Nat.Coprime (g d) b := by
        have hunit_g : IsUnit (g d : ZMod b) :=
          isUnit_iff_exists_inv.mpr ⟨(d : ZMod b), by rwa [mul_comm]⟩
        exact (ZMod.isUnit_iff_coprime (g d) b).mp hunit_g
      have hg_S : normalizedDedekindSum (g d : ℤ) b = normalizedDedekindSum c b := by
        rw [← normalizedDedekindSum_eq_of_mul_modEq_one hinv, hdm.2.2]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hg_pos, Nat.le_pred_of_lt hg_lt⟩, hg_cop, hg_S⟩
    · intro d hd
      have hdm := mem_filter.mp hd
      have hd_icc := mem_Icc.mp hdm.1
      have hd_lt : d < b := by
        have hb1 : 1 < b := by omega
        omega
      have hunit : IsUnit (d : ZMod b) := (ZMod.isUnit_iff_coprime d b).mpr hdm.2.1
      have hmul : (g d : ZMod b) * (d : ZMod b) = 1 := by
        dsimp only [g]
        rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hunit]
      have hg_unit : IsUnit (g d : ZMod b) :=
        isUnit_iff_exists_inv.mpr ⟨(d : ZMod b), hmul⟩
      have hinv_g : (g d : ZMod b)⁻¹ = (d : ZMod b) := by
        calc (g d : ZMod b)⁻¹ = (g d : ZMod b)⁻¹ * 1 := (mul_one _).symm
          _ = (g d : ZMod b)⁻¹ * ((g d : ZMod b) * (d : ZMod b)) := by rw [hmul]
          _ = ((g d : ZMod b)⁻¹ * (g d : ZMod b)) * (d : ZMod b) := by ring
          _ = (d : ZMod b) := by rw [ZMod.inv_mul_of_unit _ hg_unit, one_mul]
      dsimp only [g]
      rw [hinv_g, ZMod.val_natCast_of_lt hd_lt]
    · intro d hd hgd
      apply hfix
      refine ⟨d, hd, ?_⟩
      have hdm := mem_filter.mp hd
      have hunit : IsUnit (d : ZMod b) := (ZMod.isUnit_iff_coprime d b).mpr hdm.2.1
      have hmul : (d : ZMod b) * (g d : ZMod b) = 1 := by
        dsimp only [g]
        rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit]
      rw [hgd] at hmul
      have h0 : (((d : ℤ) ^ 2 - 1 : ℤ) : ZMod b) = 0 := by
        push_cast; rw [sq]; exact sub_eq_zero.mpr hmul
      exact ((ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp h0 |> Int.modEq_iff_dvd.mpr).symm

/-- For any modulus $b > 1$ and integer $c$ coprime to $b$, $N(c, b) \ge 1$. -/
theorem equalValueCount_pos_of_isCoprime {b : ℕ} (hb : 1 < b) {c : ℤ}
    (hc : IsCoprime c (b : ℤ)) : 0 < equalValueCount c b := by
  rw [equalValueCount_def, Finset.card_pos]
  let c₀ : ℕ := (c % (b : ℤ)).toNat
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr (by omega)
  have hc₀_nonneg : 0 ≤ c % (b : ℤ) := Int.emod_nonneg c hbZ.ne'
  have hc₀_eq : (c₀ : ℤ) = c % (b : ℤ) := Int.toNat_of_nonneg hc₀_nonneg
  have hc₀_lt : c₀ < b := by
    have hlt := Int.emod_lt_of_pos c hbZ
    omega
  have hc₀_cop : Nat.Coprime c₀ b := by
    obtain ⟨u, v, huv⟩ := hc
    have hdiv := Int.mul_ediv_add_emod c (b : ℤ)
    have hcopZ : IsCoprime (c₀ : ℤ) (b : ℤ) :=
      ⟨u, v + u * (c / (b : ℤ)), by linear_combination huv + u * hdiv + u * hc₀_eq⟩
    simpa using Int.isCoprime_iff_nat_coprime.mp hcopZ
  have hc₀_pos : 1 ≤ c₀ := by
    by_contra h0
    have hz : c₀ = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hc₀_cop
    omega
  have hc₀_S : normalizedDedekindSum (c₀ : ℤ) b = normalizedDedekindSum c b := by
    apply normalizedDedekindSum_congr
    rw [hc₀_eq]
    exact Int.mod_modEq c (b : ℤ)
  exact ⟨c₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨hc₀_pos, Nat.le_pred_of_lt hc₀_lt⟩,
    hc₀_cop, hc₀_S⟩⟩

/-- For a square-free modulus $b = p_1 p_2 p_3$ with three distinct prime factors, any value
$N(c, b) > 1$ lies in $\{2, 4, 6, 8\}$. -/
theorem equalValueCount_r3_gt_one_mem {b : ℕ} (hb : Squarefree b)
    (hb3 : b.primeFactors.card = 3) (c : ℤ) (hgt : 1 < equalValueCount c b) :
    equalValueCount c b ∈ ({2, 4, 6, 8} : Finset ℕ) := by
  have hle : equalValueCount c b ≤ 8 := by
    have h := equalValueCount_le_two_pow hb c
    rw [hb3] at h
    norm_num at h
    exact h
  have heven : Even (equalValueCount c b) := by
    rcases equalValueCount_eq_one_or_even hb c with h1 | he
    · omega
    · exact he
  rcases heven with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by omega
  have hm4 : m ≤ 4 := by omega
  interval_cases m <;> simp [hm]

private lemma squarefree_finset_prod_of_prime {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    Squarefree (∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun q hq ↦ ?_,
      (hs a (mem_insert_self a s)).squarefree, ih fun q hq ↦ hs q (mem_insert_of_mem hq)⟩
    exact (Nat.coprime_primes (hs a (mem_insert_self a s))
      (hs q (mem_insert_of_mem hq))).mpr (fun heq ↦ ha (heq ▸ hq))

private lemma squarefree_and_card_primeFactors {r : ℕ} (p : Fin r → ℕ)
    (hp_prime : ∀ i : Fin r, (p i).Prime) (hp_inj : Function.Injective p) :
    Squarefree (∏ i : Fin r, p i) ∧ (∏ i : Fin r, p i).primeFactors.card = r := by
  have himg : ∏ i : Fin r, p i = ∏ q ∈ Finset.univ.image p, q := by
    simpa using (Finset.prod_image (f := id) (g := p) fun i _ j _ h ↦ hp_inj h).symm
  have hs_prime : ∀ q ∈ Finset.univ.image p, q.Prime := by
    intro q hq
    rcases mem_image.mp hq with ⟨i, _, rfl⟩
    exact hp_prime i
  rw [himg]
  refine ⟨squarefree_finset_prod_of_prime hs_prime, ?_⟩
  rw [Nat.primeFactors_prod hs_prime, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]

private lemma exists_prime_seq_modEq_one (m start : ℕ) (hm : m ≠ 0) :
    ∃ f : ℕ → ℕ, (∀ n, (f n).Prime) ∧ (∀ n, f n ≡ 1 [MOD m]) ∧
      StrictMono f ∧ start < f 0 := by
  classical
  let step : ℕ → { q : ℕ // q.Prime ∧ q ≡ 1 [MOD m] } :=
    Nat.rec
      (let h := Nat.exists_prime_gt_modEq_one start hm
       ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩)
      (fun _ prev ↦
       let h := Nat.exists_prime_gt_modEq_one prev.1 hm
       ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩)
  refine ⟨fun n ↦ (step n).1, fun n ↦ (step n).2.1, fun n ↦ (step n).2.2,
    strictMono_nat_of_lt_succ fun n ↦ ?_, ?_⟩
  · exact (Nat.exists_prime_gt_modEq_one (step n).1 hm).choose_spec.2.1
  · exact (Nat.exists_prime_gt_modEq_one start hm).choose_spec.2.1

/-- For every $1 \le k \le r$, there exist a square-free modulus $b$ with $\omega(b) = r$
distinct prime factors and an integer $c$ coprime to $b$ such that $N(c, b) = 2^k$. -/
theorem theorem3_equalValueCount_exists {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    ∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = r ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 2 ^ k := by
  obtain ⟨f, hf_prime, hf_mod, hf_strict, _⟩ := exists_prime_seq_modEq_one 5 0 (by decide)
  let b₀ : ℕ := ∏ j ∈ Finset.range k, f j
  have hb₀_pos : 0 < b₀ := Finset.prod_pos fun j _ ↦ (hf_prime j).pos
  obtain ⟨g, hg_prime, hg_mod, hg_strict, hg0⟩ :=
    exists_prime_seq_modEq_one b₀ (f (k - 1)) hb₀_pos.ne'
  let p : Fin r → ℕ := fun i ↦ if (i : ℕ) < k then f (i : ℕ) else g ((i : ℕ) - k)
  have hp_prime : ∀ i : Fin r, (p i).Prime := by
    intro i
    dsimp only [p]
    split_ifs
    · exact hf_prime _
    · exact hg_prime _
  have hp_strict : StrictMono p := by
    intro i j hij
    have hijN : (i : ℕ) < (j : ℕ) := hij
    dsimp only [p]
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · simp only [hi, hj, ↓reduceIte]
      exact hf_strict hijN
    · simp only [hi, hj, ↓reduceIte]
      have hik : (i : ℕ) ≤ k - 1 := by omega
      have hfi : f (i : ℕ) ≤ f (k - 1) := hf_strict.monotone hik
      have hgj : g 0 ≤ g ((j : ℕ) - k) := hg_strict.monotone (Nat.zero_le _)
      omega
    · omega
    · simp only [hi, hj, ↓reduceIte]
      exact hg_strict (by omega)
  have hp_inj : Function.Injective p := hp_strict.injective
  have hb := squarefree_and_card_primeFactors p hp_prime hp_inj
  have hp_mod5 : ∀ i : Fin r, (i : ℕ) < k →
      ((p i : ℤ) ≡ 1 [ZMOD 5] ∨ (p i : ℤ) ≡ -1 [ZMOD 5]) := by
    intro i hi
    left
    dsimp only [p]
    simp only [hi, ↓reduceIte]
    exact Int.natCast_modEq_iff.mpr (hf_mod (i : ℕ))
  have hb₀_eq : (∏ j : Fin r, if (j : ℕ) < k then p j else 1) = b₀ := by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun (j : Fin r) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hmk : m < k := mem_range.mp hm
      exact ⟨⟨m, hmk.trans_le hkr⟩, mem_filter.mpr ⟨mem_univ _, hmk⟩, rfl⟩
    · intro j hj
      have hjlt : (j : ℕ) < k := (mem_filter.mp hj).2
      dsimp only [p]
      simp only [hjlt, ↓reduceIte]
  have hp_modb0 : ∀ i : Fin r, k ≤ (i : ℕ) →
      (p i : ℤ) ≡ 1 [ZMOD ((∏ j : Fin r, if (j : ℕ) < k then p j else 1 : ℕ) : ℤ)] := by
    intro i hi
    rw [hb₀_eq]
    have hni : ¬ (i : ℕ) < k := by omega
    dsimp only [p]
    simp only [hni, ↓reduceIte]
    exact Int.natCast_modEq_iff.mpr (hg_mod ((i : ℕ) - k))
  obtain ⟨c, _, hc_cop, hc_eq⟩ := theorem3_equalValueCount hk1 hkr p hp_prime hp_inj
    hp_mod5 hp_modb0
  exact ⟨∏ i : Fin r, p i, (c : ℤ), hb.1, hb.2, hc_cop.isCoprime, hc_eq⟩

private lemma equalValueCount_r3_two_witness :
    ∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = 3 ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 2 := by
  let p : Fin 3 → ℕ := ![11, 23, 67]
  have hp_prime : ∀ i : Fin 3, (p i).Prime := by
    intro i
    fin_cases i
    · norm_num [p]
    · norm_num [p]
    · norm_num [p]
  have hp_inj : Function.Injective p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hb := squarefree_and_card_primeFactors_three p hp_prime hp_inj
  have hb0 : (∏ j : Fin 3, if (j : ℕ) < 1 then p j else 1) = 11 := by
    rw [Fin.prod_univ_three]; simp [p]
  obtain ⟨c, _, hc_cop, hc_eq⟩ := theorem3_equalValueCount (r := 3) (k := 1)
    (by decide) (by decide) p hp_prime hp_inj
    (fun i hi ↦ by
      fin_cases i
      · left; decide
      · exact absurd hi (by decide)
      · exact absurd hi (by decide))
    (fun i hi ↦ by
      rw [hb0]
      fin_cases i
      · exact absurd hi (by decide)
      · decide
      · decide)
  exact ⟨∏ i : Fin 3, p i, (c : ℤ), hb.1, hb.2, hc_cop.isCoprime, hc_eq⟩

private lemma equalValueCount_r3_four_witness :
    ∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = 3 ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 4 := by
  let p : Fin 3 → ℕ := ![11, 19, 419]
  have hp_prime : ∀ i : Fin 3, (p i).Prime := by
    intro i
    fin_cases i
    · norm_num [p]
    · norm_num [p]
    · norm_num [p]
  have hp_inj : Function.Injective p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hb := squarefree_and_card_primeFactors_three p hp_prime hp_inj
  have hb0 : (∏ j : Fin 3, if (j : ℕ) < 2 then p j else 1) = 209 := by
    rw [Fin.prod_univ_three]; simp [p]
  obtain ⟨c, _, hc_cop, hc_eq⟩ := theorem3_equalValueCount (r := 3) (k := 2)
    (by decide) (by decide) p hp_prime hp_inj
    (fun i hi ↦ by
      fin_cases i
      · left; decide
      · right; decide
      · exact absurd hi (by decide))
    (fun i hi ↦ by
      rw [hb0]
      fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · decide)
  exact ⟨∏ i : Fin 3, p i, (c : ℤ), hb.1, hb.2, hc_cop.isCoprime, hc_eq⟩

private lemma equalValueCount_r3_eight_witness :
    ∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = 3 ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 8 := by
  let p : Fin 3 → ℕ := ![11, 19, 29]
  have hp_prime := corollary1_r3_11_19_29_witness.1
  have hp_inj := corollary1_r3_11_19_29_witness.2.1
  have hp_mod5 := corollary1_r3_11_19_29_witness.2.2.1
  have hb := squarefree_and_card_primeFactors_three p hp_prime hp_inj
  obtain ⟨c, _, hc_cop, hc_eq⟩ := theorem3_equalValueCount (r := 3) (k := 3)
    (by decide) le_rfl p hp_prime hp_inj
    (fun i _ ↦ hp_mod5 i)
    (fun i hi ↦ absurd hi (Nat.not_le_of_lt i.isLt))
  exact ⟨∏ i : Fin 3, p i, (c : ℤ), hb.1, hb.2, hc_cop.isCoprime, hc_eq⟩

/-- For $r = 3$ distinct prime factors, each $2$-power $2^k \in \{2, 4, 8\}$ ($1 \le k \le 3$) is
realized as $N(c, b)$ for a square-free three-prime modulus $b$ and coprime $c$. -/
theorem equalValueCount_r3_two_four_eight_witnesses :
    (∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = 3 ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 2) ∧
    (∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = 3 ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 4) ∧
    (∃ b : ℕ, ∃ c : ℤ, Squarefree b ∧ b.primeFactors.card = 3 ∧
      IsCoprime c (b : ℤ) ∧ equalValueCount c b = 8) :=
  ⟨equalValueCount_r3_two_witness, equalValueCount_r3_four_witness,
    equalValueCount_r3_eight_witness⟩

end EqualValueMultiplicities

end Papers.arxiv_2102_06374

