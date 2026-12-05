module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.DegreeFormulas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Degrees of the Perpendicularity Graph $(\Delta_i, \perp)$

This module formalizes Section 3.1 of Antonio Pasini, *"Computations regarding certain graphs
associated to finite polar spaces"*, `arXiv:2105.12616v1`:

1. **Section 3.1.1 (Computing $\kappa_i$)**: `natCard_perp_rank_fiber` counts perpendicular
   $i$-subspaces meeting a fixed $I \in \Delta_i$ in rank `rk` via double counting against maximal
   singular subspaces, and `perpGraph_isRegularOfDegree` deduces that
   `perpGraph P L i` is regular of degree `kappaFormula n s t i`.
2. **Section 3.1.2 (Comparing $\kappa_i$ with $\kappa_j$)**: `kappaFormula_succ_lt` (Lemma
   `\ref{kappa com 1}`, proved cleanly via a shifted term pairing $rk \mapsto rk + 2$ avoiding the
   paper's false intermediate inequality `\eqref{kappa com 2}`), `kappaFormula_lt_of_le_sub`
   (Proposition `\ref{kappa com 4}`), `kappaTerm_le_succ_of_lt_third` and `kappaFormula_lt_succ`
   (`\eqref{kappa com 6}` and Lemma `\ref{kappa com 5}`), `remark_kappa_com_5_small_n` (Remark on
   small $n$), `kappaFormula_four_order` and `kappaFormula_three_order` (Lemma `\ref{kappa com 7}`),
   and `kappaFormula_lt_of_le_ceil` (Proposition `\ref{kappa com 8}`).
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace PolarSpace.SingularSubspace

section DoubleCountingHelpers

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    {d : ℕ} (h : ∀ a, Nat.card (β a) = d) :
    Nat.card (Sigma β) = d * Nat.card α := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun a _ ↦ h a), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private lemma natCard_double_count {A B : Type*} [Finite A] [Finite B] (R : A → B → Prop)
    {dA dB : ℕ} (hA : ∀ a : A, Nat.card {b : B // R a b} = dA)
    (hB : ∀ b : B, Nat.card {a : A // R a b} = dB) :
    Nat.card A * dA = Nat.card B * dB := by
  let eA : (Σ a : A, {b : B // R a b}) ≃ {p : A × B // R p.1 p.2} :=
    { toFun := fun ⟨a, b⟩ ↦ ⟨(a, b.1), b.2⟩, invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eB : (Σ b : B, {a : A // R a b}) ≃ {p : A × B // R p.1 p.2} :=
    { toFun := fun ⟨b, a⟩ ↦ ⟨(a.1, b), a.2⟩, invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨b, ⟨a, h⟩⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hL : Nat.card {p : A × B // R p.1 p.2} = dA * Nat.card A := by
    rw [← Nat.card_congr eA, natCard_sigma_const hA]
  have hR : Nat.card {p : A × B // R p.1 p.2} = dB * Nat.card B := by
    rw [← Nat.card_congr eB, natCard_sigma_const hB]
  nlinarith

end DoubleCountingHelpers

section ComputingKappa

/-- Number of rank-`(i + 1)` singular subspaces `I'` perpendicular to `I : RankSubspace P L i`
with `(I.1 ⊓ I'.1).rank = rk`, in a finite polar space of rank `n` and order `(s, ..., s, t)`. -/
theorem natCard_perp_rank_fiber {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i rk : ℕ} (hi : i + 1 < n)
    (hrk2 : rk ≤ i) (I : RankSubspace P L i) :
    Nat.card { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = rk } =
      kappaTerm n s t i rk := by
  have := finite_singularSubspace (P := P) (L := L)
  let KS := { K : SingularSubspace P L // K ≤ I.1 ∧ K.rank = rk }
  have hfiber : ∀ K : KS,
      Nat.card { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ I.1 ⊓ I'.1 = K.1 } =
        kappaFactorF n s t i rk *
          (qBinom s (n - 1 - i) (i + 1 - rk) * s ^ ((i + 1 - rk) ^ 2)) := by
    intro K
    let A := { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ I.1 ⊓ I'.1 = K.1 }
    let B := { M : SingularSubspace P L // I.1 ≤ M ∧ IsMax M }
    let R : A → B → Prop := fun I' M ↦ I'.1.1 ≤ M.1
    have hA : ∀ I' : A, Nat.card { M : B // R I' M } =
        ∏ u ∈ Finset.range (n - (2 * i + 2 - rk)), (s ^ u * t + 1) := fun I' ↦ by
      let e : { M : B // R I' M } ≃
          { M : SingularSubspace P L // I.1 ≤ M ∧ I'.1.1 ≤ M ∧ IsMax M } :=
        { toFun := fun M ↦ ⟨M.1.1, M.1.2.1, M.2, M.1.2.2⟩
          invFun := fun M ↦ ⟨⟨M.1, M.2.1, M.2.2.2⟩, M.2.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hgr := rank_supOfIsPerp_add_rank_inf_eq I'.2.1
      change (supOfIsPerp I'.2.1).rank + (I.1 ⊓ I'.1.1).rank = I.1.rank + I'.1.1.rank at hgr
      have hinf_rk : (I.1 ⊓ I'.1.1).rank = rk := by rw [I'.2.2, K.2.2]
      rw [hinf_rk, I.2, I'.1.2] at hgr
      have hrk_sup : (supOfIsPerp I'.2.1).rank = 2 * i + 2 - rk := by omega
      rw [Nat.card_congr e, natCard_isMax_containing_supOfIsPerp I'.2.1, hrk_sup]
    have hB : ∀ M : B, Nat.card { I' : A // R I' M } =
        qBinom s (n - 1 - i) (i + 1 - rk) * s ^ ((i + 1 - rk) ^ 2) := fun M ↦ by
      let e : { I' : A // R I' M } ≃
          { J : SingularSubspace P L // J ≤ M.1 ∧ J.rank = I.1.rank ∧ I.1 ⊓ J = K.1 } :=
        { toFun := fun I' ↦ ⟨I'.1.1.1, I'.2, by rw [I'.1.1.2, I.2], I'.1.2.2⟩
          invFun := fun J ↦ ⟨⟨⟨J.1, by rw [J.2.2.1, I.2]⟩,
            M.1.self_isPerp.mono M.2.1 J.2.1, J.2.2.2⟩, J.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, natCard_subspaces_inter_eq_in_singular K.2.1 M.2.1,
        isMax_iff_rank_eq.mp M.2.2, I.2, K.2.2, show n - (i + 1) = n - 1 - i by omega]
    have hdc := natCard_double_count R hA hB
    have hB_card : Nat.card B = ∏ u ∈ Finset.range (n - 1 - i), (s ^ u * t + 1) := by
      rw [natCard_le_and_isMax (by rw [I.2]; omega), I.2, show n - (i + 1) = n - 1 - i by omega]
    rw [hB_card, ← prod_D_mul_kappaFactorF hrk2 hi] at hdc
    have hpos : 0 < ∏ u ∈ Finset.range (n - (2 * i + 2 - rk)), (s ^ u * t + 1) :=
      Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    exact Nat.mul_left_cancel hpos (by linear_combination hdc)
  let proj : { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = rk } → KS :=
    fun I' ↦ ⟨I.1 ⊓ I'.1.1, inf_le_left, I'.2.2⟩
  let fib (K : KS) :
      { I' : { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = rk } //
          proj I' = K } ≃
        { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ I.1 ⊓ I'.1 = K.1 } :=
    { toFun := fun I' ↦ ⟨I'.1.1, I'.1.2.1, congrArg Subtype.val I'.2⟩
      invFun := fun I' ↦ ⟨⟨I'.1, I'.2.1, by rw [I'.2.2, K.2.2]⟩, Subtype.ext I'.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eSig := (Equiv.sigmaFiberEquiv proj).symm.trans (Equiv.sigmaCongrRight fib)
  have hKS_card : Nat.card KS = qBinom s (i + 1) rk := by
    rw [natCard_singularSubspace_le_rank I.1 rk, I.2]
  rw [Nat.card_congr eSig, natCard_sigma_const hfiber, hKS_card, kappaTerm_def, kappaFactorG_def]
  ring

/-- The perpendicularity graph `(perpGraph P L i)` is regular of degree `kappaFormula n s t i`
for every `i < n` (`\eqref{kappa 1}`). -/
theorem perpGraph_isRegularOfDegree {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsFinitePolarSpace P L n s t] {i : ℕ} (hi : i < n)
    [(perpGraph P L i).LocallyFinite] :
    (perpGraph P L i).IsRegularOfDegree (kappaFormula n s t i) := by
  intro I
  have hn : 2 ≤ n := two_le_rank (P := P) (L := L)
  rcases Nat.lt_or_ge (i + 1) n with hlt | hge
  · have := finite_singularSubspace (P := P) (L := L)
    let S := Finset.Icc (rkMin n i) i
    let proj : ((perpGraph P L i).neighborSet I) → S := fun I' ↦ by
      have hadj : (perpGraph P L i).Adj I I'.1 := I'.2
      rw [perpGraph_adj_iff] at hadj
      have hle_i : (I.1 ⊓ I'.1.1).rank ≤ i := by
        have hle := rank_mono (inf_le_left : I.1 ⊓ I'.1.1 ≤ I.1)
        rw [I.2] at hle
        by_contra hgt
        have hrk : (I.1 ⊓ I'.1.1).rank = i + 1 := by omega
        have h1 : I.1 ⊓ I'.1.1 = I.1 := eq_of_le_of_rank_eq inf_le_left (by rw [hrk, I.2])
        have h2 : I.1 ⊓ I'.1.1 = I'.1.1 := eq_of_le_of_rank_eq inf_le_right (by rw [hrk, I'.1.2])
        exact hadj.1 (Subtype.ext (h1.symm.trans h2))
      have hge_min : rkMin n i ≤ (I.1 ⊓ I'.1.1).rank := by
        have hgr := rank_supOfIsPerp_add_rank_inf_eq hadj.2
        have hsup := rank_le (supOfIsPerp hadj.2)
        rw [I.2, I'.1.2] at hgr; rw [rkMin_def]; omega
      exact ⟨(I.1 ⊓ I'.1.1).rank, Finset.mem_Icc.mpr ⟨hge_min, hle_i⟩⟩
    let fib (rk : S) :
        { I' : ((perpGraph P L i).neighborSet I) // proj I' = rk } ≃
          { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = rk.1 } :=
      { toFun := fun I' ↦ ⟨I'.1.1, (perpGraph_adj_iff.mp I'.1.2).2, congrArg Subtype.val I'.2⟩
        invFun := fun I' ↦
          have hne : I ≠ I'.1 := fun heq ↦ by
            have hmem := Finset.mem_Icc.mp rk.2
            have hrk : (I.1 ⊓ I'.1.1).rank = i + 1 := by rw [← heq, inf_idem, I.2]
            omega
          ⟨⟨I'.1, perpGraph_adj_iff.mpr ⟨hne, I'.2.1⟩⟩, Subtype.ext I'.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eSig := (Equiv.sigmaFiberEquiv proj).symm.trans (Equiv.sigmaCongrRight fib)
    have hdeg : (perpGraph P L i).degree I =
        Nat.card ((perpGraph P L i).neighborSet I) := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
    rw [hdeg, Nat.card_congr eSig, Nat.card_sigma, kappaFormula_def]
    have hsum : (∑ rk : S,
        Nat.card { I' : RankSubspace P L i // I.1.IsPerp I'.1 ∧ (I.1 ⊓ I'.1).rank = rk.1 }) =
        ∑ rk : S, kappaTerm n s t i rk.1 :=
      Finset.sum_congr rfl fun rk _ ↦
        have hrk := Finset.mem_Icc.mp rk.2
        natCard_perp_rank_fiber hlt hrk.2 I
    rw [hsum, Finset.sum_coe_sort S (kappaTerm n s t i)]
  · have heq : i = n - 1 := by omega
    subst heq
    have hbot : perpGraph P L (n - 1) = ⊥ := perpGraph_rank_sub_one_eq_bot (by omega)
    have hdeg : (perpGraph P L (n - 1)).degree I = 0 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, hbot]
      simp
    rw [hdeg, kappaFormula_top hn]

end ComputingKappa

section GaussianBinomialStep

private lemma qBinom_succ_left_mul_pow_sub_one (q m d : ℕ) :
    qBinom q (m + 1) d * (q ^ (m + 1 - d) - 1) = qBinom q m d * (q ^ (m + 1) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases d with _ | k
    · simp
    · rcases lt_trichotomy m k with hlt | rfl | hgt
      · rw [qBinom_eq_zero_of_lt 0 (by omega : m + 1 < k + 1),
          qBinom_eq_zero_of_lt 0 (by omega : m < k + 1), zero_mul, zero_mul]
      · rw [Nat.sub_self, pow_zero, Nat.sub_self, mul_zero,
          qBinom_eq_zero_of_lt 0 (Nat.lt_succ_self m), zero_mul]
      · rw [Nat.zero_pow (by omega : 0 < m + 1 - (k + 1)),
          Nat.zero_pow (by omega : 0 < m + 1)]
        simp
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    rcases d with _ | k
    · simp
    · rcases lt_trichotomy m k with hlt | rfl | hgt
      · rw [qBinom_eq_zero_of_lt q (by omega : m + 1 < k + 1),
          qBinom_eq_zero_of_lt q (by omega : m < k + 1), zero_mul, zero_mul]
      · rw [Nat.sub_self, pow_zero, Nat.sub_self, mul_zero,
          qBinom_eq_zero_of_lt q (Nat.lt_succ_self m), zero_mul]
      · have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, qBinom_succ_succ_dual, add_mul, mul_assoc (q ^ (m - k)),
          ← qBinom_mul_pow_sub_one q m k]
        have hadd_alg : q ^ (m - k) * (q ^ (k + 1) - 1) + (q ^ (m - k) - 1) =
            q ^ (m + 1) - 1 := by
          zify [Nat.one_le_pow (k + 1) q hq1, Nat.one_le_pow (m - k) q hq1,
            Nat.one_le_pow (m + 1) q hq1]
          rw [mul_sub, mul_one, ← pow_add, show m - k + (k + 1) = m + 1 by omega]; ring
        calc
          q ^ (m - k) * (qBinom q m (k + 1) * (q ^ (k + 1) - 1)) +
              qBinom q m (k + 1) * (q ^ (m - k) - 1)
              = qBinom q m (k + 1) *
                  (q ^ (m - k) * (q ^ (k + 1) - 1) + (q ^ (m - k) - 1)) := by ring
          _ = qBinom q m (k + 1) * (q ^ (m + 1) - 1) := by rw [hadd_alg]

private lemma pow_sub_one_ge_sq_mul_pow {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    (s ^ 2 - 1) * s ^ m ≤ s ^ (m + 2) - 1 := by
  have hm1 : (1 : ℤ) ≤ (s : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m s (by omega)
  zify [show 1 ≤ s ^ 2 by nlinarith, Nat.one_le_pow m s (by omega),
    Nat.one_le_pow (m + 2) s (by omega)]
  rw [pow_add]; linarith

private lemma pow_le_pow_sub_one {s : ℕ} (hs : 2 ≤ s) (m : ℕ) :
    s ^ m ≤ s ^ (m + 1) - 1 := by
  have hm1 : (1 : ℤ) ≤ (s : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m s (by omega)
  zify [Nat.one_le_pow (m + 1) s (by omega)]
  rw [pow_succ]; nlinarith

end GaussianBinomialStep

section ComparingUpperRange

private lemma kappaTerm_shift_lt {n s t i rk : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hni : n ≤ 2 * i + 2) (hi2 : i + 2 < n) (hrk1 : rkMin n i ≤ rk) (hrk2 : rk + 1 ≤ i) :
    kappaTerm n s t (i + 1) (rk + 2) < kappaTerm n s t i rk := by
  rw [rkMin_def] at hrk1
  set e := i - rk
  have he1 : 1 ≤ e := by omega
  have hF : kappaFactorF n s t i rk =
      kappaFactorF n s t (i + 1) (rk + 2) * (s ^ (n - 2 - i) * t + 1) := by
    rw [kappaFactorF_def, kappaFactorF_def,
      show n - (2 * (i + 1) + 2 - (rk + 2)) = n - (2 * i + 2 - rk) by omega,
      show n - 1 - (i + 1) = n - 2 - i by omega, show n - 1 - i = (n - 2 - i) + 1 by omega]
    exact Finset.prod_Ico_succ_top (by omega) (fun u ↦ s ^ u * t + 1)
  have hG1 : qBinom s (i + 1) rk = qBinom s (i + 1) (e + 1) := by
    rw [← qBinom_symm s (by omega : rk ≤ i + 1), show i + 1 - rk = e + 1 by omega]
  have hG2 : qBinom s (i + 2) (rk + 2) = qBinom s (i + 2) e := by
    rw [← qBinom_symm s (by omega : rk + 2 ≤ i + 2), show i + 2 - (rk + 2) = e by omega]
  have hqA1 : qBinom s (i + 2) e * (s ^ (rk + 2) - 1) =
      qBinom s (i + 1) e * (s ^ (i + 2) - 1) := by
    rw [show rk + 2 = i + 2 - e by omega]; exact qBinom_succ_left_mul_pow_sub_one s (i + 1) e
  have hqA2 : qBinom s (i + 1) (e + 1) * (s ^ (e + 1) - 1) =
      qBinom s (i + 1) e * (s ^ (rk + 1) - 1) := by
    rw [show rk + 1 = i + 1 - e by omega]; exact qBinom_mul_pow_sub_one s (i + 1) e
  have hqB : qBinom s (n - 1 - i) (e + 1) * (s ^ (e + 1) - 1) =
      qBinom s (n - 2 - i) e * (s ^ (n - 1 - i) - 1) := by
    rw [qBinom_mul_pow_sub_one]
    have h0 := qBinom_succ_left_mul_pow_sub_one s (n - 2 - i) e
    rwa [show n - 2 - i + 1 = n - 1 - i by omega] at h0
  let C := kappaFactorF n s t (i + 1) (rk + 2) * s ^ (e ^ 2) *
    qBinom s (i + 1) e * qBinom s (n - 2 - i) e
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (kappaFactorF_pos n s t (i + 1) (rk + 2))
      (pow_pos (by omega) _)) (Nat.qBinom_pos s (by omega))) (Nat.qBinom_pos s (by omega))
  have hLHS : kappaTerm n s t (i + 1) (rk + 2) *
        ((s ^ (rk + 2) - 1) * (s ^ (e + 1) - 1) ^ 2) =
      C * ((s ^ (i + 2) - 1) * (s ^ (e + 1) - 1) ^ 2) := by
    rw [kappaTerm_def, kappaFactorG_def, show i + 1 + 1 - (rk + 2) = e by omega, hG2,
      show n - 1 - (i + 1) = n - 2 - i by omega]
    calc _ = kappaFactorF n s t (i + 1) (rk + 2) * s ^ (e ^ 2) *
              (qBinom s (i + 2) e * (s ^ (rk + 2) - 1)) * qBinom s (n - 2 - i) e *
              (s ^ (e + 1) - 1) ^ 2 := by ring
      _ = _ := by rw [hqA1]; dsimp only [C]; ring
  have hpow_e : s ^ ((e + 1) ^ 2) = s ^ (e ^ 2) * s ^ (2 * e + 1) := by
    rw [show (e + 1) ^ 2 = e ^ 2 + (2 * e + 1) by ring, pow_add]
  have hRHS : kappaTerm n s t i rk * ((s ^ (rk + 2) - 1) * (s ^ (e + 1) - 1) ^ 2) =
      C * ((s ^ (n - 2 - i) * t + 1) * s ^ (2 * e + 1) *
        (s ^ (rk + 1) - 1) * (s ^ (n - 1 - i) - 1) * (s ^ (rk + 2) - 1)) := by
    rw [kappaTerm_def, hF, kappaFactorG_def, show i + 1 - rk = e + 1 by omega, hG1, hpow_e]
    calc _ = kappaFactorF n s t (i + 1) (rk + 2) * s ^ (e ^ 2) *
              (qBinom s (i + 1) (e + 1) * (s ^ (e + 1) - 1)) *
              (qBinom s (n - 1 - i) (e + 1) * (s ^ (e + 1) - 1)) *
              ((s ^ (n - 2 - i) * t + 1) * s ^ (2 * e + 1) * (s ^ (rk + 2) - 1)) := by ring
      _ = _ := by rw [hqA2, hqB]; dsimp only [C]; ring
  have hcmp : (s ^ (i + 2) - 1) * (s ^ (e + 1) - 1) ^ 2 <
      (s ^ (n - 2 - i) * t + 1) * s ^ (2 * e + 1) *
        (s ^ (rk + 1) - 1) * (s ^ (n - 1 - i) - 1) * (s ^ (rk + 2) - 1) := by
    rcases Nat.lt_or_ge i 2 with hi1 | hi2_ge
    · have hi1 : i = 1 := by omega
      have hrk0 : rk = 0 := by omega
      have hn4 : n = 4 := by omega
      subst hi1 hrk0 hn4
      have hs3_lt : s ^ 3 - 1 < (s * t + 1) * s ^ 3 * (s - 1) := by
        have h1 : s ^ 3 - 1 < s ^ 3 := Nat.sub_lt (pow_pos (by omega) 3) Nat.one_pos
        have h2 : 1 ≤ (s * t + 1) * (s - 1) := Nat.mul_pos (Nat.succ_pos _) (by omega)
        calc s ^ 3 - 1 < s ^ 3 := h1
          _ ≤ (s * t + 1) * (s - 1) * s ^ 3 := Nat.le_mul_of_pos_left _ h2
          _ = (s * t + 1) * s ^ 3 * (s - 1) := by ring
      have hpos : 0 < (s ^ 2 - 1) ^ 2 :=
        pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (by omega))) 2
      simpa [e] using lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hs3_lt hpos) (by ring :
        (s * t + 1) * s ^ 3 * (s - 1) * (s ^ 2 - 1) ^ 2 =
          (s * t + 1) * s ^ 3 * (s - 1) * (s ^ 2 - 1) * (s ^ 2 - 1))
    · have h1 : s ^ (i + 2) - 1 < s ^ (i + 2) := Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos
      have h2 : (s ^ (e + 1) - 1) ^ 2 < s ^ (2 * e + 2) := by
        have hlt1 : s ^ (e + 1) - 1 < s ^ (e + 1) := Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos
        calc (s ^ (e + 1) - 1) ^ 2 < (s ^ (e + 1)) ^ 2 := Nat.pow_lt_pow_left hlt1 (by omega)
          _ = s ^ (2 * e + 2) := by rw [← pow_mul, show (e + 1) * 2 = 2 * e + 2 by ring]
      have hexp_mul : s ^ (i + 2) * s ^ (2 * e + 2) = s ^ (2 * e + 1) * s ^ (i + 3) := by
        rw [← pow_add, show i + 2 + (2 * e + 2) = (2 * e + 1) + (i + 3) by omega, pow_add]
      have hL : (s ^ (i + 2) - 1) * (s ^ (e + 1) - 1) ^ 2 < s ^ (2 * e + 1) * s ^ (i + 3) :=
        lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hexp_mul
      have hexp : i + 3 ≤ 2 * n - 2 * i + 2 * rk - 3 := by omega
      have ha : s ^ (n - 2 - i) ≤ s ^ (n - 2 - i) * t + 1 :=
        le_trans (Nat.le_mul_of_pos_right _ ht) (Nat.le_succ _)
      have hc : s ^ (n - 2 - i) ≤ s ^ (n - 1 - i) - 1 := by
        rw [show n - 1 - i = (n - 2 - i) + 1 by omega]
        exact pow_le_pow_sub_one hs (n - 2 - i)
      have hR : s ^ (2 * e + 1) * s ^ (i + 3) ≤
          (s ^ (n - 2 - i) * t + 1) * s ^ (2 * e + 1) *
            (s ^ (rk + 1) - 1) * (s ^ (n - 1 - i) - 1) * (s ^ (rk + 2) - 1) := by
        calc
          s ^ (2 * e + 1) * s ^ (i + 3)
              ≤ s ^ (2 * e + 1) * s ^ (2 * n - 2 * i + 2 * rk - 3) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
          _ = s ^ (n - 2 - i) * s ^ (2 * e + 1) * s ^ rk * s ^ (n - 2 - i) * s ^ (rk + 1) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
                show 2 * e + 1 + (2 * n - 2 * i + 2 * rk - 3) =
                  (n - 2 - i) + (2 * e + 1) + rk + (n - 2 - i) + (rk + 1) by omega]
          _ ≤ (s ^ (n - 2 - i) * t + 1) * s ^ (2 * e + 1) *
                (s ^ (rk + 1) - 1) * (s ^ (n - 1 - i) - 1) * (s ^ (rk + 2) - 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha)
                (pow_le_pow_sub_one hs rk)) hc) (pow_le_pow_sub_one hs (rk + 1))
      exact lt_of_lt_of_le hL hR
  apply Nat.lt_of_mul_lt_mul_right (a := (s ^ (rk + 2) - 1) * (s ^ (e + 1) - 1) ^ 2)
  rw [hLHS, hRHS]
  exact Nat.mul_lt_mul_of_pos_left hcmp hC_pos

/-- Lemma `\ref{kappa com 1}`: for $(n - 2)/2 \le i < n - 1$, $\kappa_{i+1} < \kappa_i$. -/
theorem kappaFormula_succ_lt {n s t i : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hni : n ≤ 2 * i + 2) (hi : i + 1 < n) :
    kappaFormula n s t (i + 1) < kappaFormula n s t i := by
  rcases eq_or_lt_of_le (show i + 2 ≤ n by omega) with htop | hi2
  · rw [show i + 1 = n - 1 by omega, kappaFormula_top (by omega)]
    exact kappaFormula_pos hs hi
  · have hi1 : 1 ≤ i := by omega
    rw [kappaFormula_def, kappaFormula_def]
    have hsplit : Finset.Icc (rkMin n i) i = insert i (Finset.Icc (rkMin n i) (i - 1)) := by
      ext rk; simp only [Finset.mem_Icc, Finset.mem_insert, rkMin_def]; omega
    have hnot : i ∉ Finset.Icc (rkMin n i) (i - 1) := by simp only [Finset.mem_Icc]; omega
    have hsum_i : (∑ rk ∈ Finset.Icc (rkMin n i) i, kappaTerm n s t i rk) =
        kappaTerm n s t i i +
          ∑ rk ∈ Finset.Icc (rkMin n i) (i - 1), kappaTerm n s t i rk := by
      rw [hsplit, Finset.sum_insert hnot]
    have hsum_succ : (∑ rk ∈ Finset.Icc (rkMin n (i + 1)) (i + 1),
          kappaTerm n s t (i + 1) rk) =
        ∑ rk ∈ Finset.Icc (rkMin n i) (i - 1), kappaTerm n s t (i + 1) (rk + 2) := by
      symm
      refine Finset.sum_bij (fun rk _ ↦ rk + 2) ?_ ?_ ?_ ?_
      · intro rk hrk; simp only [Finset.mem_Icc, rkMin_def] at hrk ⊢; omega
      · intro a _ b _ hab; omega
      · intro rk' hrk'
        simp only [Finset.mem_Icc, rkMin_def] at hrk'
        exact ⟨rk' - 2, Finset.mem_Icc.mpr (by rw [rkMin_def]; omega), by omega⟩
      · intro _ _; rfl
    have hle : ∑ rk ∈ Finset.Icc (rkMin n i) (i - 1), kappaTerm n s t (i + 1) (rk + 2) ≤
        ∑ rk ∈ Finset.Icc (rkMin n i) (i - 1), kappaTerm n s t i rk :=
      Finset.sum_le_sum fun rk hrk ↦ by
        have hmem := Finset.mem_Icc.mp hrk
        exact le_of_lt (kappaTerm_shift_lt hs ht hni hi2 hmem.1 (by omega))
    have hpos : 0 < kappaTerm n s t i i := kappaTerm_pos hs (rkMin_le_i hi) le_rfl hi
    rw [hsum_i, hsum_succ]
    omega

/-- Proposition `\ref{kappa com 4}`: for $(n - 2)/2 \le i < j \le n - 1$, $\kappa_j < \kappa_i$. -/
theorem kappaFormula_lt_of_le_sub {n s t i j : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hni : n ≤ 2 * i + 2) (hij : i < j) (hj : j < n) :
    kappaFormula n s t j < kappaFormula n s t i := by
  induction j, (by omega : i + 1 ≤ j) using Nat.le_induction with
  | base => exact kappaFormula_succ_lt hs ht hni (by omega)
  | succ k hk ih =>
    have hlt := ih (by omega) (by omega)
    have hstep := kappaFormula_succ_lt (t := t) hs ht (by omega : n ≤ 2 * k + 2) (by omega)
    exact lt_trans hstep hlt

end ComparingUpperRange

section ComparingLowerRange

private lemma four_mul_lt_sq_sub_one_sq {s : ℕ} (hs : 2 ≤ s) :
    4 * s < (s ^ 2 - 1) ^ 2 := by
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast hs
  zify [show 1 ≤ s ^ 2 by nlinarith]
  have hdiff : ((s : ℤ) ^ 2 - 1) ^ 2 - 4 * s =
      ((s : ℤ) - 2) * ((s : ℤ) ^ 3 + 2 * (s : ℤ) ^ 2 + 2 * s) + 1 := by ring
  have hnonneg : (0 : ℤ) ≤ ((s : ℤ) - 2) * ((s : ℤ) ^ 3 + 2 * (s : ℤ) ^ 2 + 2 * s) := by
    positivity
  linarith

private lemma kappaTerm_step_arith_core {n s t i rk d a₁ b₁ : ℕ} (hn : 5 ≤ n) (hs : 2 ≤ s)
    (hord : HasClassicalOrderRatio s t) (hlt : 6 * i + 10 < 2 * n + logHalfIndex s t)
    (hrk : rk ≤ i) (hd : d = i + 1 - rk) (ha₁ : a₁ = n - (2 * i + 4 - rk))
    (hb₁ : b₁ = n - 2 - i) (h3in : 3 * i + 4 ≤ n) :
    (s ^ b₁ * t + 1) * (s ^ (d + 1) - 1) ^ 2 * (s ^ (n - 1 - i) - 1) <
      (s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * s ^ (2 * d + 1) *
        (s ^ (i + 2) - 1) * (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1) := by
  subst hd ha₁ hb₁
  set d := i + 1 - rk
  set a₁ := n - (2 * i + 4 - rk)
  set b₁ := n - 2 - i
  have ht : 1 ≤ t := one_le_of_hasClassicalOrderRatio hs hord
  have he_le : logHalfIndex s t ≤ 4 := logHalfIndex_le_four s t
  have hpart1 : (s ^ (d + 1) - 1) ^ 2 * s ^ (i + 1) < s ^ (2 * d + 1) * (s ^ (i + 2) - 1) := by
    have h1 : s ^ rk * (s ^ (d + 1) - 1) ≤ s ^ (i + 2) - 1 := by
      zify [Nat.one_le_pow (d + 1) s (by omega), Nat.one_le_pow (i + 2) s (by omega)]
      rw [mul_sub, mul_one, ← pow_add, show rk + (d + 1) = i + 2 by omega]
      linarith [show (1 : ℤ) ≤ (s : ℤ) ^ rk by exact_mod_cast Nat.one_le_pow rk s (by omega)]
    have h2 : s ^ (d + 1) - 1 < s ^ (d + 1) := Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos
    have hpos1 : 0 < s ^ (i + 1) * (s ^ (d + 1) - 1) :=
      Nat.mul_pos (pow_pos (by omega) _)
        (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (Nat.succ_ne_zero d)))
    calc
      (s ^ (d + 1) - 1) ^ 2 * s ^ (i + 1)
          = (s ^ (i + 1) * (s ^ (d + 1) - 1)) * (s ^ (d + 1) - 1) := by ring
      _ < (s ^ (i + 1) * (s ^ (d + 1) - 1)) * s ^ (d + 1) := Nat.mul_lt_mul_of_pos_left h2 hpos1
      _ = s ^ (2 * d + 1) * (s ^ rk * (s ^ (d + 1) - 1)) := by
          have hexp : s ^ (i + 1) * s ^ (d + 1) = s ^ (2 * d + 1) * s ^ rk := by
            rw [← pow_add, show i + 1 + (d + 1) = 2 * d + 1 + rk by omega, pow_add]
          calc s ^ (i + 1) * (s ^ (d + 1) - 1) * s ^ (d + 1)
              = (s ^ (i + 1) * s ^ (d + 1)) * (s ^ (d + 1) - 1) := by ring
            _ = s ^ (2 * d + 1) * (s ^ rk * (s ^ (d + 1) - 1)) := by rw [hexp]; ring
      _ ≤ s ^ (2 * d + 1) * (s ^ (i + 2) - 1) := Nat.mul_le_mul_left _ h1
  let L := (s ^ b₁ * t + 1) * (s ^ (n - 1 - i) - 1)
  let R := s ^ (i + 1) * (s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) *
    (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1)
  have hL_ub : L < 2 * s ^ (2 * n - 2 * i - 3) * t := by
    have h1 : s ^ b₁ * t + 1 ≤ 2 * (s ^ b₁ * t) := by
      have : 1 ≤ s ^ b₁ * t := Nat.mul_pos (pow_pos (by omega) _) ht
      omega
    have h2 : s ^ (n - 1 - i) - 1 < s ^ (b₁ + 1) := by
      rw [show b₁ + 1 = n - 1 - i by omega]
      exact Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos
    calc L < (2 * (s ^ b₁ * t)) * s ^ (b₁ + 1) := Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)
      _ = 2 * (s ^ (b₁ + 1) * s ^ b₁) * t := by ring
      _ = 2 * s ^ (2 * n - 2 * i - 3) * t := by
          rw [← pow_add, show b₁ + 1 + b₁ = 2 * n - 2 * i - 3 by omega]
  have hL_sq : L ^ 2 < 4 * s ^ (4 * n - 4 * i - 6 + logHalfIndex s t) := calc
    L ^ 2 < (2 * s ^ (2 * n - 2 * i - 3) * t) ^ 2 := Nat.pow_lt_pow_left hL_ub (by omega)
    _ = 4 * ((s ^ (2 * n - 2 * i - 3)) ^ 2 * t ^ 2) := by ring
    _ = 4 * s ^ (4 * n - 4 * i - 6 + logHalfIndex s t) := by
        rw [pow_logHalfIndex_eq hs hord, ← pow_mul, ← pow_add,
          show (2 * n - 2 * i - 3) * 2 + logHalfIndex s t =
            4 * n - 4 * i - 6 + logHalfIndex s t by omega]
  have hR_lb : (s ^ 2 - 1) * s ^ (4 * n - 7 * i + 4 * rk - 14 + logHalfIndex s t) ≤ R := by
    have hexp : i + 1 + a₁ + (a₁ + 1) + a₁ + a₁ + logHalfIndex s t =
        4 * n - 7 * i + 4 * rk - 14 + logHalfIndex s t := by omega
    calc
      (s ^ 2 - 1) * s ^ (4 * n - 7 * i + 4 * rk - 14 + logHalfIndex s t)
          = (s ^ 2 - 1) * (s ^ (i + 1 + a₁ + (a₁ + 1) + a₁ + a₁) * s ^ logHalfIndex s t) := by
            rw [← pow_add, hexp]
      _ = s ^ (i + 1) * (s ^ a₁ * t) * (s ^ (a₁ + 1) * t) * s ^ a₁ * ((s ^ 2 - 1) * s ^ a₁) := by
            rw [← pow_logHalfIndex_eq hs hord, pow_add, pow_add, pow_add, pow_add, pow_add]; ring
      _ ≤ R := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (Nat.le_succ _)) (Nat.le_succ _)) (pow_le_pow_sub_one hs a₁))
            (pow_sub_one_ge_sq_mul_pow hs a₁)
  have hR_sq : (s ^ 2 - 1) ^ 2 * s ^ (8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t) ≤
      R ^ 2 := calc
    (s ^ 2 - 1) ^ 2 * s ^ (8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t)
        = ((s ^ 2 - 1) * s ^ (4 * n - 7 * i + 4 * rk - 14 + logHalfIndex s t)) ^ 2 := by
          rw [mul_pow, ← pow_mul, show (4 * n - 7 * i + 4 * rk - 14 + logHalfIndex s t) * 2 =
            8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t by omega]
    _ ≤ R ^ 2 := Nat.pow_le_pow_left hR_lb 2
  have hE : 4 * n - 4 * i - 6 + logHalfIndex s t ≤
      8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t + 1 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rcases Nat.eq_or_lt_of_le hn with rfl | hn6 <;> omega
    · have : 6 * i + 8 ≤ 2 * n := by omega
      omega
  have hpart2 : L < R := by
    have hsq_lt : L ^ 2 < R ^ 2 := calc
      L ^ 2 < 4 * s ^ (4 * n - 4 * i - 6 + logHalfIndex s t) := hL_sq
      _ ≤ 4 * s ^ (8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t + 1) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hE)
      _ = (4 * s) * s ^ (8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t) := by
          rw [pow_succ']; ring
      _ < (s ^ 2 - 1) ^ 2 * s ^ (8 * n - 14 * i + 8 * rk - 28 + 2 * logHalfIndex s t) :=
          Nat.mul_lt_mul_of_pos_right (four_mul_lt_sq_sub_one_sq hs) (pow_pos (by omega) _)
      _ ≤ R ^ 2 := hR_sq
    by_contra hge
    have hsq_ge : R ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (not_lt.mp hge) 2
    omega
  calc
    (s ^ b₁ * t + 1) * (s ^ (d + 1) - 1) ^ 2 * (s ^ (n - 1 - i) - 1)
        = L * (s ^ (d + 1) - 1) ^ 2 := by dsimp only [L]; ring
    _ < R * (s ^ (d + 1) - 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hpart2
          (pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (Nat.succ_ne_zero d))) 2)
    _ = ((s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1)) *
          ((s ^ (d + 1) - 1) ^ 2 * s ^ (i + 1)) := by dsimp only [R]; ring
    _ < ((s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1)) *
          (s ^ (2 * d + 1) * (s ^ (i + 2) - 1)) :=
        Nat.mul_lt_mul_of_pos_left hpart1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.succ_pos _) (Nat.succ_pos _))
          (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (Nat.succ_ne_zero a₁))))
          (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < s) (Nat.succ_ne_zero (a₁ + 1)))))
    _ = (s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * s ^ (2 * d + 1) *
          (s ^ (i + 2) - 1) * (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1) := by ring

/-- Termwise inequality `\eqref{kappa com 6}` under the cleared condition
`6 * i + 10 < 2 * n + logHalfIndex s t` for `5 ≤ n`. -/
theorem kappaTerm_le_succ_of_lt_third {n s t i rk : ℕ} (hn : 5 ≤ n) (hs : 2 ≤ s)
    (hord : HasClassicalOrderRatio s t) (hlt : 6 * i + 10 < 2 * n + logHalfIndex s t)
    (hrk : rk ≤ i) :
    kappaTerm n s t i rk ≤ kappaTerm n s t (i + 1) rk := by
  have he_le : logHalfIndex s t ≤ 4 := logHalfIndex_le_four s t
  have h3in : 3 * i + 4 ≤ n := by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · omega
    · have : 6 * i + 7 ≤ 2 * n := by omega
      omega
  set d := i + 1 - rk
  set a₁ := n - (2 * i + 4 - rk)
  set b₁ := n - 2 - i
  have ha₁_eq : a₁ + 2 = n - 1 - i - d := by omega
  have ha₁_eq1 : a₁ + 1 = n - 2 - i - d := by omega
  have ha₀_le : n - (2 * i + 2 - rk) ≤ b₁ := by omega
  let PF := ∏ u ∈ Finset.Ico (n - (2 * i + 2 - rk)) b₁, (s ^ u * t + 1)
  have hFi : kappaFactorF n s t i rk = PF * (s ^ b₁ * t + 1) := by
    rw [kappaFactorF_def, show n - 1 - i = b₁ + 1 by omega]
    exact Finset.prod_Ico_succ_top ha₀_le (fun u ↦ s ^ u * t + 1)
  have hFi1 : kappaFactorF n s t (i + 1) rk =
      (s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * PF := by
    rw [kappaFactorF_def, show n - (2 * (i + 1) + 2 - rk) = a₁ by omega,
      show n - 1 - (i + 1) = b₁ by omega]
    have h1 : Finset.Ico a₁ b₁ = insert a₁ (Finset.Ico (a₁ + 1) b₁) :=
      (Finset.insert_Ico_succ_left_eq_Ico (by omega : a₁ < b₁)).symm
    have h2 : Finset.Ico (a₁ + 1) b₁ = insert (a₁ + 1) (Finset.Ico (a₁ + 2) b₁) :=
      (Finset.insert_Ico_succ_left_eq_Ico (by omega : a₁ + 1 < b₁)).symm
    rw [h1, Finset.prod_insert (by simp), h2, Finset.prod_insert (by simp),
      show a₁ + 2 = n - (2 * i + 2 - rk) by omega]
    ring
  have hq1 : qBinom s (i + 2) rk * (s ^ (d + 1) - 1) =
      qBinom s (i + 1) rk * (s ^ (i + 2) - 1) := by
    rw [show d + 1 = i + 2 - rk by omega]; exact qBinom_succ_left_mul_pow_sub_one s (i + 1) rk
  have hq2 : qBinom s (n - 2 - i) (d + 1) * (s ^ (d + 1) - 1) =
      qBinom s (n - 2 - i) d * (s ^ (a₁ + 1) - 1) := by
    rw [ha₁_eq1]; exact qBinom_mul_pow_sub_one s (n - 2 - i) d
  have hq3 : qBinom s (n - 1 - i) d * (s ^ (a₁ + 2) - 1) =
      qBinom s (n - 2 - i) d * (s ^ (n - 1 - i) - 1) := by
    rw [ha₁_eq]
    have h0 := qBinom_succ_left_mul_pow_sub_one s (n - 2 - i) d
    rwa [show n - 2 - i + 1 = n - 1 - i by omega] at h0
  let C := PF * s ^ (d ^ 2) * qBinom s (i + 1) rk * qBinom s (n - 2 - i) d
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)
      (pow_pos (by omega) _)) (Nat.qBinom_pos s (by omega))) (Nat.qBinom_pos s (by omega))
  have hLHS : kappaTerm n s t i rk * ((s ^ (d + 1) - 1) ^ 2 * (s ^ (a₁ + 2) - 1)) =
      C * ((s ^ b₁ * t + 1) * (s ^ (d + 1) - 1) ^ 2 * (s ^ (n - 1 - i) - 1)) := by
    rw [kappaTerm_def, hFi, kappaFactorG_def, show i + 1 - rk = d by omega]
    calc
      PF * (s ^ b₁ * t + 1) *
          (s ^ (d ^ 2) * qBinom s (i + 1) rk * qBinom s (n - 1 - i) d) *
          ((s ^ (d + 1) - 1) ^ 2 * (s ^ (a₁ + 2) - 1))
          = PF * s ^ (d ^ 2) * qBinom s (i + 1) rk *
              (qBinom s (n - 1 - i) d * (s ^ (a₁ + 2) - 1)) *
              ((s ^ b₁ * t + 1) * (s ^ (d + 1) - 1) ^ 2) := by ring
      _ = C * ((s ^ b₁ * t + 1) * (s ^ (d + 1) - 1) ^ 2 * (s ^ (n - 1 - i) - 1)) := by
          rw [hq3]; dsimp only [C]; ring
  have hpow_d : s ^ ((d + 1) ^ 2) = s ^ (d ^ 2) * s ^ (2 * d + 1) := by
    rw [show (d + 1) ^ 2 = d ^ 2 + (2 * d + 1) by ring, pow_add]
  have hRHS : kappaTerm n s t (i + 1) rk * ((s ^ (d + 1) - 1) ^ 2 * (s ^ (a₁ + 2) - 1)) =
      C * ((s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * s ^ (2 * d + 1) *
        (s ^ (i + 2) - 1) * (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1)) := by
    rw [kappaTerm_def, hFi1, kappaFactorG_def, show i + 1 + 1 - rk = d + 1 by omega,
      show n - 1 - (i + 1) = n - 2 - i by omega, hpow_d]
    calc
      (s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * PF *
          (s ^ (d ^ 2) * s ^ (2 * d + 1) * qBinom s (i + 2) rk * qBinom s (n - 2 - i) (d + 1)) *
          ((s ^ (d + 1) - 1) ^ 2 * (s ^ (a₁ + 2) - 1))
          = PF * s ^ (d ^ 2) * (qBinom s (i + 2) rk * (s ^ (d + 1) - 1)) *
              (qBinom s (n - 2 - i) (d + 1) * (s ^ (d + 1) - 1)) *
              ((s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * s ^ (2 * d + 1) *
                (s ^ (a₁ + 2) - 1)) := by ring
      _ = C * ((s ^ a₁ * t + 1) * (s ^ (a₁ + 1) * t + 1) * s ^ (2 * d + 1) *
            (s ^ (i + 2) - 1) * (s ^ (a₁ + 1) - 1) * (s ^ (a₁ + 2) - 1)) := by
          rw [hq1, hq2]; dsimp only [C]; ring
  have hcmp := kappaTerm_step_arith_core hn hs hord hlt hrk rfl rfl rfl h3in
  apply le_of_lt
  apply Nat.lt_of_mul_lt_mul_right (a := (s ^ (d + 1) - 1) ^ 2 * (s ^ (a₁ + 2) - 1))
  rw [hLHS, hRHS]
  exact Nat.mul_lt_mul_of_pos_left hcmp hC_pos

/-- Lemma `\ref{kappa com 5}`: if `5 ≤ n` and `i < (n - 5 + log_s t) / 3`, then
$\kappa_i < \kappa_{i+1}$. -/
theorem kappaFormula_lt_succ {n s t i : ℕ} (hn : 5 ≤ n) (hs : 2 ≤ s)
    (hord : HasClassicalOrderRatio s t)
    (hlt : (i : ℝ) < ((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3) :
    kappaFormula n s t i < kappaFormula n s t (i + 1) := by
  rw [logb_eq_logHalfIndex_div_two hs hord] at hlt
  have hreal : ((6 * i + 10 : ℕ) : ℝ) < ((2 * n + logHalfIndex s t : ℕ) : ℝ) := by
    push_cast; linarith
  have hlt_int : 6 * i + 10 < 2 * n + logHalfIndex s t := by exact_mod_cast hreal
  have he_le : logHalfIndex s t ≤ 4 := logHalfIndex_le_four s t
  have h2in : 2 * i + 4 ≤ n := by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · omega
    · have : 6 * i + 8 ≤ 2 * n := by omega
      omega
  have hrk0 : rkMin n i = 0 := by rw [rkMin_def]; omega
  have hrk1 : rkMin n (i + 1) = 0 := by rw [rkMin_def]; omega
  rw [kappaFormula_def, kappaFormula_def, hrk0, hrk1]
  have hsplit : Finset.Icc 0 (i + 1) = insert (i + 1) (Finset.Icc 0 i) := by
    ext rk; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hle : ∑ rk ∈ Finset.Icc 0 i, kappaTerm n s t i rk ≤
      ∑ rk ∈ Finset.Icc 0 i, kappaTerm n s t (i + 1) rk :=
    Finset.sum_le_sum fun rk hrk ↦
      kappaTerm_le_succ_of_lt_third hn hs hord hlt_int (Finset.mem_Icc.mp hrk).2
  have hpos : 0 < kappaTerm n s t (i + 1) (i + 1) :=
    kappaTerm_pos hs (by rw [rkMin_def]; omega) le_rfl (by omega)
  omega

/-- Remark (Section 3.1.2): small-`n` specializations of the condition
`i < (n - 5 + log_s t) / 3` (forcing `i = 0`, or empty when `n = 4` with `t < s` or `n = 3`). -/
theorem remark_kappa_com_5_small_n {n s t : ℕ} (hs : 2 ≤ s)
    (hord : HasClassicalOrderRatio s t) :
    (∀ i : ℕ, (i : ℝ) < ((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3 →
      (n = 5 ∨ (n = 6 ∧ t ≤ s ^ 2) ∨ (n = 7 ∧ t ≤ s) ∨ (n = 4 ∧ s ≤ t)) → i = 0) ∧
      (((n = 4 ∧ t < s) ∨ n = 3) →
        ((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3 ≤ 0 ∧
          ∀ i : ℕ, ¬ ((i : ℝ) < ((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3)) := by
  have hlog := logb_eq_logHalfIndex_div_two hs hord
  have he_le := logHalfIndex_le_four s t
  rw [hlog]
  refine ⟨fun i hi hcases ↦ ?_, fun hvac ↦ ?_⟩
  · have hreal : ((6 * i + 10 : ℕ) : ℝ) < ((2 * n + logHalfIndex s t : ℕ) : ℝ) := by
      push_cast; linarith
    have hint : 6 * i + 10 < 2 * n + logHalfIndex s t := by exact_mod_cast hreal
    rcases hcases with rfl | ⟨rfl, _⟩ | ⟨rfl, hts⟩ | ⟨rfl, _⟩
    · omega
    · omega
    · have := (t_le_s_iff_logHalfIndex hs hord).mp hts
      omega
    · omega
  · have hnonpos : ((n : ℝ) - 5 + (logHalfIndex s t : ℝ) / 2) / 3 ≤ 0 := by
      rcases hvac with ⟨rfl, hts⟩ | rfl
      · have : logHalfIndex s t ≤ 2 := (t_le_s_iff_logHalfIndex hs hord).mp (le_of_lt hts)
        have hne2 : logHalfIndex s t ≠ 2 := fun h2 ↦
          ne_of_lt hts ((logHalfIndex_eq_two_iff hs hord).mp h2)
        have hle1 : ((logHalfIndex s t : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : logHalfIndex s t ≤ 1)
        linarith
      · have hle4 : ((logHalfIndex s t : ℕ) : ℝ) ≤ 4 := by exact_mod_cast he_le
        linarith
    refine ⟨hnonpos, fun i hi ↦ ?_⟩
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith

end ComparingLowerRange

section SmallRanksAndMainProp

/-- Lemma `\ref{kappa com 7}` (`n = 4`): $\kappa_0 < \kappa_1 > \kappa_2 > \kappa_3$. -/
theorem kappaFormula_four_order {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    kappaFormula 4 s t 0 < kappaFormula 4 s t 1 ∧
      kappaFormula 4 s t 2 < kappaFormula 4 s t 1 ∧
      kappaFormula 4 s t 3 < kappaFormula 4 s t 2 := by
  have h21 : kappaFormula 4 s t 2 < kappaFormula 4 s t 1 :=
    kappaFormula_succ_lt hs ht (by omega) (by omega)
  have h32 : kappaFormula 4 s t 3 < kappaFormula 4 s t 2 :=
    kappaFormula_succ_lt hs ht (by omega) (by omega)
  have hq21 : qBinom s 2 1 = s + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hq31 : qBinom s 3 1 = s ^ 2 + s + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have h0 : kappaFormula 4 s t 0 = (s ^ 2 * t + 1) * s * (s ^ 2 + s + 1) := by
    rw [kappaFormula_def, rkMin_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Finset.Icc_self,
      Finset.sum_singleton, kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
    rw [show Finset.Ico 2 3 = {2} by decide, Finset.prod_singleton, qBinom_zero_right, hq31]
    ring
  have h1 : kappaFormula 4 s t 1 =
      (t + 1) * (s * t + 1) * s ^ 4 + (s * t + 1) * s * (s + 1) ^ 2 := by
    rw [kappaFormula_def, rkMin_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, kappaTerm_def, kappaFactorF_def,
      kappaFactorG_def]
    rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by omega),
      show Finset.Ico 0 2 = {0, 1} by decide, Finset.prod_pair (by omega),
      show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
      qBinom_zero_right, qBinom_self, hq21]
    simp only [pow_zero, one_mul, pow_one]
    ring
  have h01 : kappaFormula 4 s t 0 < kappaFormula 4 s t 1 := by
    rw [h0, h1]
    have hdiff : (t + 1) * (s * t + 1) * s ^ 4 + (s * t + 1) * s * (s + 1) ^ 2 =
        (s ^ 2 * t + 1) * s * (s ^ 2 + s + 1) +
          s * (s ^ 4 * t ^ 2 + s ^ 3 * t + s ^ 2 * t + s * t + s ^ 3 + s) := by ring
    rw [hdiff]
    have hpos : 0 < s * (s ^ 4 * t ^ 2 + s ^ 3 * t + s ^ 2 * t + s * t + s ^ 3 + s) := by
      positivity
    omega
  exact ⟨h01, h21, h32⟩

/-- Lemma `\ref{kappa com 7}` (`n = 3`): $\kappa_0 > \kappa_1 > \kappa_2$. -/
theorem kappaFormula_three_order {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    kappaFormula 3 s t 1 < kappaFormula 3 s t 0 ∧
      kappaFormula 3 s t 2 < kappaFormula 3 s t 1 := by
  have h21 : kappaFormula 3 s t 2 < kappaFormula 3 s t 1 :=
    kappaFormula_succ_lt hs ht (by omega) (by omega)
  have hq21 : qBinom s 2 1 = s + 1 := by
    rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; ring
  have h0 : kappaFormula 3 s t 0 = (s * t + 1) * s * (s + 1) := by
    rw [kappaFormula_def, rkMin_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Finset.Icc_self,
      Finset.sum_singleton, kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton, qBinom_zero_right, hq21]
    ring
  have h1 : kappaFormula 3 s t 1 = (t + 1) * s * (s + 1) := by
    rw [kappaFormula_def, rkMin_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Finset.Icc_self,
      Finset.sum_singleton, kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
    rw [show Finset.Ico 0 1 = {0} by decide, Finset.prod_singleton, qBinom_self, hq21]
    simp only [pow_zero, one_mul]
    ring
  have h10 : kappaFormula 3 s t 1 < kappaFormula 3 s t 0 := by
    rw [h0, h1]
    have hlt : t + 1 < s * t + 1 := by nlinarith
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlt (by omega)) (by omega)
  exact ⟨h10, h21⟩

/-- Proposition `\ref{kappa com 8}`: if `3 ≤ n` and
$i < j \le \lceil (n - 5 + \log_s t) / 3 \rceil$, then $\kappa_i < \kappa_j$. -/
theorem kappaFormula_lt_of_le_ceil {n s t i j : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (hord : HasClassicalOrderRatio s t)
    (hij : i < j)
    (hj : (j : ℤ) ≤ Int.ceil (((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3)) :
    kappaFormula n s t i < kappaFormula n s t j := by
  have hlog := logb_eq_logHalfIndex_div_two hs hord
  have he_le := logHalfIndex_le_four s t
  have hceil_pos : (0 : ℤ) < Int.ceil (((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3) := by
    omega
  have hgt_zero : (0 : ℝ) < ((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3 := by
    exact_mod_cast Int.lt_ceil.mp hceil_pos
  rw [hlog] at hgt_zero
  have hn2_gt : 10 < 2 * n + logHalfIndex s t := by
    have hreal : ((10 : ℕ) : ℝ) < ((2 * n + logHalfIndex s t : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have hn4 : 4 ≤ n := by omega
  rcases eq_or_lt_of_le hn4 with rfl | hn5
  · have hle1 : (((4 : ℕ) : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3 ≤ 1 := by
      rw [hlog]
      have hreal : ((logHalfIndex s t : ℕ) : ℝ) ≤ 4 := by exact_mod_cast he_le
      linarith
    have hceil1 : Int.ceil ((((4 : ℕ) : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3) ≤ 1 :=
      Int.ceil_le.mpr (by simpa using hle1)
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    exact (kappaFormula_four_order hs (one_le_of_hasClassicalOrderRatio hs hord)).1
  · induction j, (by omega : i + 1 ≤ j) using Nat.le_induction with
    | base =>
      have hk_ceil : (i : ℤ) < Int.ceil (((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3) := by
        omega
      exact kappaFormula_lt_succ hn5 hs hord (Int.lt_ceil.mp hk_ceil)
    | succ k hk ih =>
      have hlt_k : kappaFormula n s t i < kappaFormula n s t k := ih (by omega) (by omega)
      have hk_ceil : (k : ℤ) < Int.ceil (((n : ℝ) - 5 + Real.logb (s : ℝ) (t : ℝ)) / 3) := by
        omega
      have hstep := kappaFormula_lt_succ hn5 hs hord (Int.lt_ceil.mp hk_ceil)
      exact lt_trans hlt_k hstep

end SmallRanksAndMainProp

end Papers.arxiv_2105_12616
