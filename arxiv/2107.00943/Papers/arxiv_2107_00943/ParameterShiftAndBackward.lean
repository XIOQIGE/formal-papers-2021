module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.MacdonaldOrthoBasic

import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Parameter Shifts $\nu \mapsto \nu + 1$ and Backward-Difference Orthogonality

Formalization of Section 3 (`lines 620–736`, Eqs. `(3.13)`–`(3.36)`) of Semyon Yakubovich,
*Discrete orthogonal polynomials associated with Macdonald function*
(`main.tex`, `arXiv:2107.00943`), establishing:

1. **Parameter-shift $\nu \mapsto \nu + 1$ recurrences `(3.13)`–`(3.32)`**:
   quasi-orthogonality `(3.13)`–`(3.14)`, two-term shift expansion `(3.15)` with connection
   coefficients `paramShiftGammaDiag` `(3.20)` and `paramShiftGammaSub` `(3.16)`, series `(3.17)`,
   difference identity `(3.18)`, closed forms `(3.19)`–`(3.24)`, and algebraic/rational identities
   `(3.25)`–`(3.32)`.
2. **Backward-difference orthogonality `(3.33)`–`(3.36)`**:
   vanishing of backward-difference moments `(3.34)`–`(3.35)` and expanded three-term
   Macdonald-kernel orthogonality `(3.36)`.

## Formalization notes

None.
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial

namespace Papers.arxiv_2107_00943

/-! ### Parameter-shift $\nu \mapsto \nu + 1$ recurrences `(3.13)`–`(3.32)` -/

private lemma leadCoeff_ne_zero {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) : macdonaldLeadCoeff ν t lam n ≠ 0 :=
  (macdonaldLeadCoeff_pos hν ht hlam0 hlam1 n).ne'

private lemma summable_macdonald_poly_congr {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (P : ℝ[X]) {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, P.eval (k : ℝ) * macdonaldWeight ν t lam k = f k) : Summable f :=
  (summable_eval_mul_weight (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) P).congr
    hf

/-- Eq. `(3.14)`: quasi-orthogonality of $P_n^\nu(k + 1)$ against $\omega_k^{\nu + 1} (-k)_j$. -/
theorem tsum_eval_macdonaldOrthoPoly_succ_mul_macdonaldWeight_succ_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ}
    (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
      macdonaldWeight (ν + 1) t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have h113 := tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero hadm
    (n := n) (j := j + 1) (by omega)
  simp_rw [← macdonaldOrthoPoly_def] at h113
  have hsum : Summable (fun k : ℕ ↦ (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      macdonaldWeight ν t lam k * (ascPochhammer ℝ (j + 1)).eval (-(k : ℝ))) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1
      (macdonaldOrthoPoly ν t lam n * (ascPochhammer ℝ (j + 1)).comp (-X))
      fun k ↦ by simp only [eval_mul, eval_comp, eval_neg, eval_X]; ring
  rw [hsum.tsum_eq_zero_add] at h113
  have hzero_term : (macdonaldOrthoPoly ν t lam n).eval ((0 : ℕ) : ℝ) *
      macdonaldWeight ν t lam 0 * (ascPochhammer ℝ (j + 1)).eval (-((0 : ℕ) : ℝ)) = 0 := by
    simp [ascPochhammer_succ_left]
  rw [hzero_term, zero_add] at h113
  have hshift : (fun k : ℕ ↦ (macdonaldOrthoPoly ν t lam n).eval ((k + 1 : ℕ) : ℝ) *
        macdonaldWeight ν t lam (k + 1) *
        (ascPochhammer ℝ (j + 1)).eval (-((k + 1 : ℕ) : ℝ))) =
      fun k : ℕ ↦ (-lam) * ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        macdonaldWeight (ν + 1) t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ))) := by
    ext k
    have hpoch : (ascPochhammer ℝ (j + 1)).eval (-((k + 1 : ℕ) : ℝ)) =
        -((k : ℝ) + 1) * (ascPochhammer ℝ j).eval (-(k : ℝ)) := by
      rw [ascPochhammer_succ_left]
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, Nat.cast_add, Nat.cast_one]
      rw [show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring]
    have hw := mul_macdonaldWeight_succ ν t lam k; rw [hpoch]; push_cast
    linear_combination -(macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
      (ascPochhammer ℝ j).eval (-(k : ℝ)) * hw
  rw [hshift, tsum_mul_left] at h113
  exact (mul_eq_zero.mp h113).resolve_left (neg_ne_zero.mpr hlam0.ne')
/-- Eq. `(3.13)`: forward-difference orthogonality (`2 ≤ n`, `j ≤ n - 2`). -/
theorem tsum_forwardDiff_macdonaldOrthoPoly_mul_kernel_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ}
    (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
          macdonaldKernel ((k : ℝ) + 1 + ν + 1) t -
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldKernel ((k : ℝ) + ν + 1) t) *
        (lam ^ k * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k.factorial : ℝ)) = 0 := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have hs1 : Summable (fun k : ℕ ↦ (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
      macdonaldWeight (ν + 1) t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ))) :=
    summable_macdonald_poly_congr (by linarith : -1 < ν + 1) ht hlam0 hlam1
      ((macdonaldOrthoPoly ν t lam n).comp (X + 1) * (ascPochhammer ℝ j).comp (-X))
      fun k ↦ by simp only [eval_mul, eval_comp, eval_add, eval_one, eval_neg, eval_X]; ring
  have hs2 : Summable (fun k : ℕ ↦ (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      macdonaldWeight ν t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ))) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1
      (macdonaldOrthoPoly ν t lam n * (ascPochhammer ℝ j).comp (-X))
      fun k ↦ by simp only [eval_mul, eval_comp, eval_neg, eval_X]; ring
  have h113 := tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero hadm
    (n := n) (j := j) (by omega)
  simp_rw [← macdonaldOrthoPoly_def] at h113
  rw [show (fun k : ℕ ↦ ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
          macdonaldKernel ((k : ℝ) + 1 + ν + 1) t -
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldKernel ((k : ℝ) + ν + 1) t) *
        (lam ^ k * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k.factorial : ℝ))) =
      fun k : ℕ ↦ ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
          macdonaldWeight (ν + 1) t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ))) -
        ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldWeight ν t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ))) by
      ext k; rw [macdonaldWeight_def, macdonaldWeight_def]
      rw [show (k : ℝ) + (ν + 1) + 1 = (k : ℝ) + 1 + ν + 1 by ring]; ring,
    hs1.tsum_sub hs2,
    tsum_eval_macdonaldOrthoPoly_succ_mul_macdonaldWeight_succ_eq_zero hν ht hlam0 hlam1 hn hj,
    h113, sub_zero]
/-- Diagonal parameter-shift connection coefficient $\gamma_{n,n}^\nu = a_n^\nu / a_n^{\nu+1}$. -/
@[expose] noncomputable def paramShiftGammaDiag (ν t lam : ℝ) (n : ℕ) : ℝ :=
  macdonaldLeadCoeff ν t lam n / macdonaldLeadCoeff (ν + 1) t lam n
/-- Equation `(3.20)`: definition unfolding of `paramShiftGammaDiag`. -/
theorem paramShiftGammaDiag_def (ν t lam : ℝ) (n : ℕ) :
    paramShiftGammaDiag ν t lam n =
      macdonaldLeadCoeff ν t lam n / macdonaldLeadCoeff (ν + 1) t lam n := rfl
private lemma paramShiftGammaDiag_ne_zero {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) : paramShiftGammaDiag ν t lam n ≠ 0 :=
  div_ne_zero (leadCoeff_ne_zero hν ht hlam0 hlam1 n)
    (leadCoeff_ne_zero (by linarith) ht hlam0 hlam1 n)
/-- Subdiagonal parameter-shift connection coefficient $\gamma_{n,n-1}^\nu$. -/
@[expose] noncomputable def paramShiftGammaSub (ν t lam : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
    (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).eval (k : ℝ) * macdonaldWeight (ν + 1) t lam k
/-- Equation `(3.16)`: definition unfolding of `paramShiftGammaSub`. -/
theorem paramShiftGammaSub_def (ν t lam : ℝ) (n : ℕ) :
    paramShiftGammaSub ν t lam n = ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).eval (k : ℝ) *
        macdonaldWeight (ν + 1) t lam k := rfl
private lemma coeff_comp_X_add_C_top {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree = n) (c : ℝ) :
    (P.comp (X + C c)).coeff n = P.coeff n := by
  conv_lhs => rw [P.as_sum_range' (n + 1) (by omega), Polynomial.sum_comp]
  rw [← lcoeff_apply, map_sum]; simp only [lcoeff_apply, monomial_comp, coeff_C_mul]
  rw [Finset.sum_eq_single n]
  · have hmon : ((X + C c) ^ n).Monic := (monic_X_add_C c).pow n
    have hdeg' : ((X + C c) ^ n).natDegree = n := by simp
    conv_lhs => arg 2; arg 2; rw [← hdeg']
    rw [hmon.coeff_natDegree, mul_one]
  · intro i hi hine
    have hin_lt : i < n :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hine
    rw [coeff_eq_zero_of_natDegree_lt (natDegree_pow_le.trans_lt (by simp; omega)), mul_zero]
  · intro hn_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn_not
private lemma coeff_comp_X_add_C_sub_one {P : ℝ[X]} {m : ℕ} (hdeg : P.natDegree = m + 1) (c : ℝ) :
    (P.comp (X + C c)).coeff m = ((m + 1 : ℕ) : ℝ) * c * P.coeff (m + 1) + P.coeff m := by
  conv_lhs => rw [P.as_sum_range' (m + 2) (by omega), Polynomial.sum_comp]
  rw [← lcoeff_apply, map_sum]; simp only [lcoeff_apply, monomial_comp, coeff_C_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range m, P.coeff i * ((X + C c) ^ i).coeff m = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    rw [coeff_eq_zero_of_natDegree_lt (natDegree_pow_le.trans_lt (by simp; omega)), mul_zero]
  have hm_coeff : ((X + C c) ^ m).coeff m = 1 := by
    have hmon : ((X + C c) ^ m).Monic := (monic_X_add_C c).pow m
    have hdeg' : ((X + C c) ^ m).natDegree = m := by simp
    conv_lhs => arg 2; rw [← hdeg']
    exact hmon.coeff_natDegree
  have hm1_coeff : ((X + C c) ^ (m + 1)).coeff m = ((m + 1 : ℕ) : ℝ) * c := by
    rw [add_pow, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_mul_natCast, ← C_pow, mul_comm (X ^ _), coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp [Nat.choose_succ_self_right, mul_comm]
    · intro i _ him; simp [him.symm]
    · intro hm_not; exact absurd (Finset.mem_range.mpr (by omega)) hm_not
  rw [hlow, hm_coeff, hm1_coeff]; push_cast; ring
private lemma comp_add_one_eq_paramShift {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    (macdonaldOrthoPoly ν t lam n).comp (X + 1) =
      C (paramShiftGammaDiag ν t lam n) * macdonaldOrthoPoly (ν + 1) t lam n +
        C (paramShiftGammaSub ν t lam n) * macdonaldOrthoPoly (ν + 1) t lam (n - 1) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hadm1 := isAdmissibleDiscreteWeight_macdonaldWeight hν1 ht hlam0 hlam1
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam n).comp (X + 1)
  have hexp := eq_sum_discreteOrthoPoly_of_natDegree_le hadm1 (natDegree_comp_le.trans (by
    rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n]; simp) : Q.natDegree ≤ n)
  rw [Finset.sum_range_succ] at hexp
  have h_sub1 : ∑ j ∈ Finset.range n, C (discreteInner (macdonaldWeight (ν + 1) t lam) Q
        (discreteOrthoPoly (macdonaldWeight (ν + 1) t lam) j)) *
        discreteOrthoPoly (macdonaldWeight (ν + 1) t lam) j =
      C (paramShiftGammaSub ν t lam n) * macdonaldOrthoPoly (ν + 1) t lam (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range (n - 1), C (discreteInner (macdonaldWeight (ν + 1) t lam) Q
          (discreteOrthoPoly (macdonaldWeight (ν + 1) t lam) j)) *
          discreteOrthoPoly (macdonaldWeight (ν + 1) t lam) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h_orth := (discreteInner_eq_zero_of_natDegree_lt_iff_ascPochhammer hadm1 Q (n - 1)).mpr
        (fun r hr ↦ by
          rw [← tsum_eval_macdonaldOrthoPoly_succ_mul_macdonaldWeight_succ_eq_zero
            hν ht hlam0 hlam1 (by omega : 2 ≤ n) (by omega : r ≤ n - 2)]
          exact tsum_congr fun k ↦ by
            dsimp only [Q]; simp only [eval_comp, eval_add, eval_one, eval_X])
      rw [h_orth _ (by rw [natDegree_discreteOrthoPoly hadm1 j]; exact Finset.mem_range.mp hj),
        map_zero, zero_mul]
    rw [hlow, zero_add, ← macdonaldOrthoPoly_def]
    congr 2; dsimp only [Q, paramShiftGammaSub, macdonaldOrthoPoly_def, discreteInner_def]
    exact tsum_congr fun k ↦ by simp only [eval_comp, eval_add, eval_one, eval_X]
  rw [h_sub1] at hexp
  have hc_diag : discreteInner (macdonaldWeight (ν + 1) t lam) Q
      (discreteOrthoPoly (macdonaldWeight (ν + 1) t lam) n) =
      paramShiftGammaDiag ν t lam n := by
    have hcoeff := congrArg (fun R : ℝ[X] ↦ R.coeff n) hexp
    simp only [coeff_add, coeff_C_mul] at hcoeff
    have hQ_cn : Q.coeff n = macdonaldLeadCoeff ν t lam n := by
      dsimp only [Q]; rw [← C_1, macdonaldLeadCoeff_def, discreteLeadCoeff_def,
        ← macdonaldOrthoPoly_def]
      exact coeff_comp_X_add_C_top (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n) 1
    have hPsub_cn : (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_macdonaldOrthoPoly hν1 ht hlam0 hlam1 (n - 1)]; omega)
    have ha1_cn : (discreteOrthoPoly (macdonaldWeight (ν + 1) t lam) n).coeff n =
        macdonaldLeadCoeff (ν + 1) t lam n := by rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def]
    rw [hQ_cn, ha1_cn, hPsub_cn, mul_zero, zero_add] at hcoeff
    rw [paramShiftGammaDiag_def, eq_div_iff (leadCoeff_ne_zero hν1 ht hlam0 hlam1 n)]
    exact hcoeff.symm
  dsimp only [Q] at hc_diag; rw [hc_diag, ← macdonaldOrthoPoly_def] at hexp
  exact hexp.trans (add_comm _ _)
private lemma discreteInner_orthoPoly_eq_div_of_natDegree_le {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) :
    discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) Q =
      Q.coeff n / macdonaldLeadCoeff ν t lam n := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have ha_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 n
  let D : ℝ[X] := Q - C (Q.coeff n / macdonaldLeadCoeff ν t lam n) * macdonaldOrthoPoly ν t lam n
  have hD_orth : discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) D = 0 := by
    rw [macdonaldOrthoPoly_def]; by_cases hD0 : D = 0
    · simp [hD0]
    · refine discreteInner_discreteOrthoPoly_of_natDegree_lt hadm ?_
      by_contra hge; push Not at hge; refine absurd (leadingCoeff_eq_zero.mp ?_) hD0
      change D.coeff D.natDegree = 0; dsimp only [D]; simp only [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, macdonaldOrthoPoly_def, ← discreteLeadCoeff_def, ← macdonaldLeadCoeff_def,
          div_mul_cancel₀ _ ha_ne, sub_self]
      · have hD_deg : D.natDegree ≤ n := (natDegree_sub_le _ _).trans
            (max_le hQ ((natDegree_C_mul_le _ _).trans
              (by rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n])))
        omega
  dsimp only [D] at hD_orth
  rw [discreteInner_sub_right hadm, discreteInner_C_mul_right, macdonaldOrthoPoly_def,
    discreteInner_discreteOrthoPoly_self hadm n, ← macdonaldOrthoPoly_def, mul_one,
    sub_eq_zero] at hD_orth
  exact hD_orth

/-- Eq. `(3.17)`: `γ_{n,n}^ν = ∑' k, P_n^ν(k + 1) P_n^{ν+1}(k) ω_k^{ν+1}`. -/
theorem paramShiftGammaDiag_eq_tsum_weight {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    paramShiftGammaDiag ν t lam n = ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam n).eval (k : ℝ) *
        macdonaldWeight (ν + 1) t lam k := by
  have hν1 : -1 < ν + 1 := by linarith
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam n).comp (X + 1)
  have hQ_cn : Q.coeff n = macdonaldLeadCoeff ν t lam n := by
    dsimp only [Q]; rw [← C_1, macdonaldLeadCoeff_def, discreteLeadCoeff_def,
      ← macdonaldOrthoPoly_def]
    exact coeff_comp_X_add_C_top (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n) 1
  have hinner := discreteInner_orthoPoly_eq_div_of_natDegree_le hν1 ht hlam0 hlam1
    (natDegree_comp_le.trans (by rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n]; simp) :
      Q.natDegree ≤ n)
  rw [hQ_cn, ← paramShiftGammaDiag_def] at hinner
  rw [← hinner]; dsimp only [Q, discreteInner_def]
  exact tsum_congr fun k ↦ by simp only [eval_comp, eval_add, eval_one, eval_X]; ring
/-- Eq. `(3.15)`: two-term shift expansion `P_n^ν(x + 1) = γ_{n,n}^ν P_n^{ν+1}(x) + ...`. -/
theorem eval_macdonaldOrthoPoly_add_one_eq_paramShift {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 1) =
      paramShiftGammaDiag ν t lam n * (macdonaldOrthoPoly (ν + 1) t lam n).eval x +
        paramShiftGammaSub ν t lam n * (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).eval x := by
  have hev := congrArg (Polynomial.eval x) (comp_add_one_eq_paramShift hν ht hlam0 hlam1 hn)
  simpa only [eval_comp, eval_add, eval_one, eval_X, eval_mul, eval_C] using hev
/-- Eq. `(3.18)`: forward-to-backward shift difference identity for `1 ≤ n`. -/
theorem forwardDiff_eval_macdonaldOrthoPoly_eq_paramShift_backwardDiff {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 1) - (macdonaldOrthoPoly ν t lam n).eval x =
      paramShiftGammaDiag ν t lam n * ((macdonaldOrthoPoly (ν + 1) t lam n).eval x -
            (macdonaldOrthoPoly (ν + 1) t lam n).eval (x - 1)) +
        paramShiftGammaSub ν t lam n * ((macdonaldOrthoPoly (ν + 1) t lam (n - 1)).eval x -
            (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).eval (x - 1)) := by
  have h1 := eval_macdonaldOrthoPoly_add_one_eq_paramShift hν ht hlam0 hlam1 hn x
  have h2 := eval_macdonaldOrthoPoly_add_one_eq_paramShift hν ht hlam0 hlam1 hn (x - 1)
  rw [sub_add_cancel] at h2; linear_combination h1 - h2
/-- Eq. `(3.19)`: closed-form formula for $\gamma_{n,n-1}^\nu$ via `a_n, b_n` (`1 ≤ n`). -/
theorem paramShiftGammaSub_eq_leadCoeff_div {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    paramShiftGammaSub ν t lam n =
      (macdonaldLeadCoeff ν t lam n / macdonaldLeadCoeff (ν + 1) t lam (n - 1)) *
        ((n : ℝ) + macdonaldSubleadCoeff ν t lam n / macdonaldLeadCoeff ν t lam n -
          macdonaldSubleadCoeff (ν + 1) t lam n / macdonaldLeadCoeff (ν + 1) t lam n) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hc := congrArg (fun R : ℝ[X] ↦ R.coeff (n - 1))
    (comp_add_one_eq_paramShift hν ht hlam0 hlam1 hn)
  simp only [coeff_add, coeff_C_mul] at hc
  have hLHS : ((macdonaldOrthoPoly ν t lam n).comp (X + 1)).coeff (n - 1) =
      (n : ℝ) * macdonaldLeadCoeff ν t lam n + macdonaldSubleadCoeff ν t lam n := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simp only [Nat.add_sub_cancel]
    rw [← C_1, coeff_comp_X_add_C_sub_one
        (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 (m + 1)) 1,
      show (macdonaldOrthoPoly ν t lam (m + 1)).coeff (m + 1) =
        macdonaldLeadCoeff ν t lam (m + 1) by
          rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, ← macdonaldOrthoPoly_def],
      show (macdonaldOrthoPoly ν t lam (m + 1)).coeff m = macdonaldSubleadCoeff ν t lam (m + 1) by
          rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, ← macdonaldOrthoPoly_def]]
    ring
  rw [hLHS, show (macdonaldOrthoPoly (ν + 1) t lam n).coeff (n - 1) =
      macdonaldSubleadCoeff (ν + 1) t lam n by
        rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_def, ite_eq_right (Nat.ne_of_gt hn),
          ← macdonaldOrthoPoly_def],
    show (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).coeff (n - 1) =
      macdonaldLeadCoeff (ν + 1) t lam (n - 1) by
        rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, ← macdonaldOrthoPoly_def],
    paramShiftGammaDiag_def] at hc
  field_simp [leadCoeff_ne_zero hν ht hlam0 hlam1 n, leadCoeff_ne_zero hν1 ht hlam0 hlam1 n,
    leadCoeff_ne_zero hν1 ht hlam0 hlam1 (n - 1)] at hc ⊢; linarith
/-- Eq. `(3.21)`: $\gamma_{n,n-1}^\nu$ via $\gamma_{n,n}^\nu / A_n^{\nu+1}$ (`1 ≤ n`). -/
theorem paramShiftGammaSub_eq_paramShiftGammaDiag_div_recA {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    paramShiftGammaSub ν t lam n =
      (paramShiftGammaDiag ν t lam n / macdonaldRecA (ν + 1) t lam n) *
        ((n : ℝ) + macdonaldSubleadCoeff ν t lam n / macdonaldLeadCoeff ν t lam n -
          macdonaldSubleadCoeff (ν + 1) t lam n / macdonaldLeadCoeff (ν + 1) t lam n) := by
  have hν1 : -1 < ν + 1 := by linarith
  rw [paramShiftGammaSub_eq_leadCoeff_div hν ht hlam0 hlam1 hn, paramShiftGammaDiag_def,
    macdonaldRecA_def, discreteRecA_def, ite_eq_right (Nat.ne_of_gt hn),
    ← macdonaldLeadCoeff_def, ← macdonaldLeadCoeff_def]
  field_simp [leadCoeff_ne_zero hν1 ht hlam0 hlam1 n, leadCoeff_ne_zero hν1 ht hlam0 hlam1 (n - 1)]
private lemma tsum_mul_macdonaldWeight_succ_reindex {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n m : ℕ) :
    lam * ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam m).eval (k : ℝ) *
        macdonaldWeight (ν + 1) t lam k =
      discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
        (X * (macdonaldOrthoPoly (ν + 1) t lam m).comp (X - 1)) := by
  rw [← tsum_mul_left]
  have hrew : (fun k : ℕ ↦ lam * ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam m).eval (k : ℝ) *
        macdonaldWeight (ν + 1) t lam k)) =
      fun k : ℕ ↦ ((k : ℝ) + 1) * (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam m).eval (k : ℝ) *
        macdonaldWeight ν t lam (k + 1) := by
    ext k; have hw := mul_macdonaldWeight_succ ν t lam k; linear_combination
      (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam m).eval (k : ℝ) * hw.symm
  rw [hrew]
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
    (macdonaldOrthoPoly (ν + 1) t lam m).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k
  have hf_sum : Summable f := summable_macdonald_poly_congr hν ht hlam0 hlam1
      (macdonaldOrthoPoly ν t lam n * (X * (macdonaldOrthoPoly (ν + 1) t lam m).comp (X - 1)))
      fun k ↦ by dsimp only [f]; simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]; ring
  have htsum_f : ∑' k : ℕ, f k =
      ∑' k : ℕ, ((k : ℝ) + 1) * (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly (ν + 1) t lam m).eval (k : ℝ) *
        macdonaldWeight ν t lam (k + 1) := by
    rw [hf_sum.tsum_eq_zero_add, show f 0 = 0 by dsimp only [f]; simp, zero_add]
    exact tsum_congr fun k ↦ by dsimp only [f]; push_cast; rw [add_sub_cancel_right]
  rw [← htsum_f]; dsimp only [f, discreteInner_def]
  exact tsum_congr fun k ↦ by simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]; ring
/-- Eq. `(3.22)`: three equivalent ratio representations of $\gamma_{n,n-1}^\nu$ for `1 ≤ n`. -/
theorem paramShiftGammaSub_eq_one_div_lam_mul {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    paramShiftGammaSub ν t lam n =
        (1 / lam) * (macdonaldLeadCoeff (ν + 1) t lam (n - 1) / macdonaldLeadCoeff ν t lam n) ∧
      paramShiftGammaSub ν t lam n =
        (1 / lam) * (macdonaldRecA ν t lam n / paramShiftGammaDiag ν t lam (n - 1)) ∧
      paramShiftGammaSub ν t lam n =
        (1 / lam) * (macdonaldRecA (ν + 1) t lam n / paramShiftGammaDiag ν t lam n) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hfirst : paramShiftGammaSub ν t lam n =
      (1 / lam) * (macdonaldLeadCoeff (ν + 1) t lam (n - 1) / macdonaldLeadCoeff ν t lam n) := by
    have hmul := tsum_mul_macdonaldWeight_succ_reindex hν ht hlam0 hlam1 n (n - 1)
    rw [← paramShiftGammaSub_def] at hmul
    let Q : ℝ[X] := X * (macdonaldOrthoPoly (ν + 1) t lam (n - 1)).comp (X - 1)
    have hQ_deg : Q.natDegree ≤ n := natDegree_mul_le.trans (by
      have hd : ((macdonaldOrthoPoly (ν + 1) t lam (n - 1)).comp (X - 1)).natDegree ≤ n - 1 :=
        natDegree_comp_le.trans (by
          rw [natDegree_macdonaldOrthoPoly hν1 ht hlam0 hlam1 (n - 1), ← C_1, natDegree_X_sub_C,
            mul_one])
      simp only [natDegree_X]; omega)
    have hQ_cn : Q.coeff n = macdonaldLeadCoeff (ν + 1) t lam (n - 1) := by
      dsimp only [Q]; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      simp only [Nat.add_sub_cancel, coeff_X_mul]; rw [sub_eq_add_neg, ← C_1, ← map_neg]
      rw [coeff_comp_X_add_C_top (natDegree_macdonaldOrthoPoly hν1 ht hlam0 hlam1 m) (-1),
        macdonaldLeadCoeff_def, discreteLeadCoeff_def, ← macdonaldOrthoPoly_def]
    rw [discreteInner_orthoPoly_eq_div_of_natDegree_le hν ht hlam0 hlam1 hQ_deg, hQ_cn] at hmul
    have hmul' := congrArg ((1 / lam) * ·) hmul
    field_simp [hlam0.ne'] at hmul' ⊢; linarith
  have ha_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 n
  refine ⟨hfirst, ?_, ?_⟩
  · rw [hfirst, macdonaldRecA_def, discreteRecA_def, ite_eq_right (Nat.ne_of_gt hn),
      (macdonaldLeadCoeff_def ν t lam (n - 1)).symm, (macdonaldLeadCoeff_def ν t lam n).symm,
      paramShiftGammaDiag_def]
    field_simp [hlam0.ne', ha_ne, leadCoeff_ne_zero hν ht hlam0 hlam1 (n - 1),
      leadCoeff_ne_zero hν1 ht hlam0 hlam1 (n - 1)]
  · rw [hfirst, macdonaldRecA_def, discreteRecA_def, ite_eq_right (Nat.ne_of_gt hn),
      (macdonaldLeadCoeff_def (ν + 1) t lam (n - 1)).symm,
      (macdonaldLeadCoeff_def (ν + 1) t lam n).symm, paramShiftGammaDiag_def]
    field_simp [hlam0.ne', ha_ne, leadCoeff_ne_zero hν1 ht hlam0 hlam1 n]
/-- Eq. `(3.23)`: squared ratio relation `(a_{n-1}^{ν+1} / a_n^ν)^2 = ...` (`1 ≤ n`). -/
theorem leadCoeff_shift_div_sq_eq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    (macdonaldLeadCoeff (ν + 1) t lam (n - 1) / macdonaldLeadCoeff ν t lam n) ^ 2 =
        (macdonaldRecA (ν + 1) t lam n / paramShiftGammaDiag ν t lam n) ^ 2 ∧
      (macdonaldRecA (ν + 1) t lam n / paramShiftGammaDiag ν t lam n) ^ 2 =
        lam * ((n : ℝ) + macdonaldSubleadCoeff ν t lam n / macdonaldLeadCoeff ν t lam n -
          macdonaldSubleadCoeff (ν + 1) t lam n / macdonaldLeadCoeff (ν + 1) t lam n) := by
  have hν1 : -1 < ν + 1 := by linarith
  obtain ⟨h322a, _, h322c⟩ := paramShiftGammaSub_eq_one_div_lam_mul hν ht hlam0 hlam1 hn
  have hratio : macdonaldLeadCoeff (ν + 1) t lam (n - 1) / macdonaldLeadCoeff ν t lam n =
      macdonaldRecA (ν + 1) t lam n / paramShiftGammaDiag ν t lam n := by
    have hmul := congrArg (lam * ·) (h322a.symm.trans h322c)
    field_simp [hlam0.ne'] at hmul; exact hmul
  refine ⟨by rw [hratio], ?_⟩
  rw [← hratio]
  have h_eq := h322a.symm.trans (paramShiftGammaSub_eq_leadCoeff_div hν ht hlam0 hlam1 hn)
  field_simp [hlam0.ne', leadCoeff_ne_zero hν ht hlam0 hlam1 n,
    leadCoeff_ne_zero hν1 ht hlam0 hlam1 (n - 1)] at h_eq ⊢; linarith
/-- Eq. `(3.24)`: `(γ_{n,n}^ν)^2 = (1 / λ) (b_n^{ν+1} / a_n^{ν+1} - b_{n+1}^ν / a_{n+1}^ν - n)`. -/
theorem paramShiftGammaDiag_sq_eq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    paramShiftGammaDiag ν t lam n ^ 2 =
      (1 / lam) * (macdonaldSubleadCoeff (ν + 1) t lam n / macdonaldLeadCoeff (ν + 1) t lam n -
        macdonaldSubleadCoeff ν t lam (n + 1) / macdonaldLeadCoeff ν t lam (n + 1) - (n : ℝ)) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have hmul := tsum_mul_macdonaldWeight_succ_reindex hν ht hlam0 hlam1 n n
  rw [← paramShiftGammaDiag_eq_tsum_weight hν ht hlam0 hlam1 n] at hmul
  let Q : ℝ[X] := X * (macdonaldOrthoPoly (ν + 1) t lam n).comp (X - 1)
  have hQ_deg : Q.natDegree ≤ n + 1 := natDegree_mul_le.trans (by
    have hd : ((macdonaldOrthoPoly (ν + 1) t lam n).comp (X - 1)).natDegree ≤ n :=
      natDegree_comp_le.trans (by
        rw [natDegree_macdonaldOrthoPoly hν1 ht hlam0 hlam1 n, ← C_1, natDegree_X_sub_C, mul_one])
    simp only [natDegree_X]; omega)
  have hQ_cn1 : Q.coeff (n + 1) = macdonaldLeadCoeff (ν + 1) t lam n := by
    dsimp only [Q]; rw [coeff_X_mul, sub_eq_add_neg, ← C_1, ← map_neg]
    rw [coeff_comp_X_add_C_top (natDegree_macdonaldOrthoPoly hν1 ht hlam0 hlam1 n) (-1),
      macdonaldLeadCoeff_def, discreteLeadCoeff_def, ← macdonaldOrthoPoly_def]
  have hQ_cn : Q.coeff n =
      macdonaldSubleadCoeff (ν + 1) t lam n - (n : ℝ) * macdonaldLeadCoeff (ν + 1) t lam n := by
    cases n with
    | zero =>
      dsimp only [Q]; rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_zero]
      simp only [Nat.cast_zero, zero_mul, sub_zero, coeff_X_mul_zero]
    | succ m =>
      dsimp only [Q]; rw [coeff_X_mul, sub_eq_add_neg, ← C_1, ← map_neg]
      rw [coeff_comp_X_add_C_sub_one
        (natDegree_macdonaldOrthoPoly hν1 ht hlam0 hlam1 (m + 1)) (-1),
        show (macdonaldOrthoPoly (ν + 1) t lam (m + 1)).coeff (m + 1) =
          macdonaldLeadCoeff (ν + 1) t lam (m + 1) by
            rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, ← macdonaldOrthoPoly_def],
        show (macdonaldOrthoPoly (ν + 1) t lam (m + 1)).coeff m =
          macdonaldSubleadCoeff (ν + 1) t lam (m + 1) by
            rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, ← macdonaldOrthoPoly_def]]
      ring
  let D : ℝ[X] := Q - C (Q.coeff (n + 1)) * X ^ (n + 1) - C (Q.coeff n) * X ^ n
  have horth_D : discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) D = 0 := by
    rw [macdonaldOrthoPoly_def]
    by_cases hD0 : D = 0
    · simp [hD0]
    · refine discreteInner_discreteOrthoPoly_of_natDegree_lt hadm ?_
      by_contra hge; push Not at hge
      have hc : ∀ r ≥ n, D.coeff r = 0 := fun r hr ↦ by
        dsimp only [D]; simp only [coeff_sub, coeff_C_mul, coeff_X_pow]
        rcases (by omega : r = n ∨ r = n + 1 ∨ n + 1 < r) with rfl | rfl | hgt
        · simp
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hgt),
            ite_eq_right hgt.ne', ite_eq_right (by omega : r ≠ n), mul_zero, mul_zero,
            sub_zero, sub_zero]
      exact leadingCoeff_ne_zero.mpr hD0 (hc D.natDegree hge)
  dsimp only [D] at horth_D
  rw [discreteInner_sub_right hadm, discreteInner_sub_right hadm,
    discreteInner_C_mul_right, discreteInner_C_mul_right] at horth_D
  rw [show discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) Q =
      Q.coeff (n + 1) * discreteInner (macdonaldWeight ν t lam)
        (macdonaldOrthoPoly ν t lam n) (X ^ (n + 1)) +
      Q.coeff n * discreteInner (macdonaldWeight ν t lam)
        (macdonaldOrthoPoly ν t lam n) (X ^ n) by linarith,
    show discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) (X ^ n) =
      1 / macdonaldLeadCoeff ν t lam n by
        rw [← tsum_eval_macdonaldOrthoPoly_mul_pow_self hν ht hlam0 hlam1 n, discreteInner_def]
        exact tsum_congr fun k ↦ by simp,
    show discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) (X ^ (n + 1)) =
      -macdonaldSubleadCoeff ν t lam (n + 1) /
        (macdonaldLeadCoeff ν t lam (n + 1) * macdonaldLeadCoeff ν t lam n) by
        rw [← tsum_eval_macdonaldOrthoPoly_mul_pow_succ hν ht hlam0 hlam1 n, discreteInner_def]
        exact tsum_congr fun k ↦ by simp,
    hQ_cn1, hQ_cn, paramShiftGammaDiag_def] at hmul
  rw [paramShiftGammaDiag_def]
  field_simp [hlam0.ne', leadCoeff_ne_zero hν ht hlam0 hlam1 n,
    leadCoeff_ne_zero hν ht hlam0 hlam1 (n + 1), leadCoeff_ne_zero hν1 ht hlam0 hlam1 n] at hmul ⊢
  linarith
/-- Equation `(3.25)`: `λ (γ_{n,n}^ν)^2 + (1 / λ) (A_n^{ν+1} / γ_{n,n}^ν)^2 = B_n^ν` for `1 ≤ n`. -/
theorem lam_mul_paramShiftGammaDiag_sq_add_recA_shift_sq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    lam * paramShiftGammaDiag ν t lam n ^ 2 +
      (1 / lam) * (macdonaldRecA (ν + 1) t lam n / paramShiftGammaDiag ν t lam n) ^ 2 =
      macdonaldRecB ν t lam n := by
  obtain ⟨_, h323⟩ := leadCoeff_shift_div_sq_eq hν ht hlam0 hlam1 hn
  rw [paramShiftGammaDiag_sq_eq hν ht hlam0 hlam1 n, h323, macdonaldRecB_def, discreteRecB_def,
    ← macdonaldSubleadCoeff_def, ← macdonaldLeadCoeff_def, ← macdonaldSubleadCoeff_def,
    ← macdonaldLeadCoeff_def]
  field_simp [hlam0.ne']; ring
/-- Eq. `(3.26)`: `λ (γ_{n,n}^ν)^2 + (1 / λ) (A_{n+1}^{ν+1} / γ_{n+1,n+1}^ν)^2 = 1 + B_n^{ν+1}`. -/
theorem lam_mul_paramShiftGammaDiag_sq_add_recA_shift_succ_sq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    lam * paramShiftGammaDiag ν t lam n ^ 2 + (1 / lam) *
        (macdonaldRecA (ν + 1) t lam (n + 1) / paramShiftGammaDiag ν t lam (n + 1)) ^ 2 =
      1 + macdonaldRecB (ν + 1) t lam n := by
  obtain ⟨_, h323⟩ := leadCoeff_shift_div_sq_eq hν ht hlam0 hlam1 (by omega : 1 ≤ n + 1)
  rw [paramShiftGammaDiag_sq_eq hν ht hlam0 hlam1 n, h323, macdonaldRecB_def, discreteRecB_def,
    ← macdonaldSubleadCoeff_def, ← macdonaldLeadCoeff_def, ← macdonaldSubleadCoeff_def,
    ← macdonaldLeadCoeff_def]
  push_cast; field_simp [hlam0.ne']; ring
/-- Eq. `(3.27)`: `λ (γ_{n,n}^ν)^2 + (1 / λ) (A_{n+1}^ν / γ_{n,n}^ν)^2 = 1 + B_n^{ν+1}`. -/
theorem lam_mul_paramShiftGammaDiag_sq_add_recA_succ_sq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    lam * paramShiftGammaDiag ν t lam n ^ 2 +
      (1 / lam) * (macdonaldRecA ν t lam (n + 1) / paramShiftGammaDiag ν t lam n) ^ 2 =
      1 + macdonaldRecB (ν + 1) t lam n := by
  have h326 := lam_mul_paramShiftGammaDiag_sq_add_recA_shift_succ_sq hν ht hlam0 hlam1 n
  obtain ⟨_, h322b, h322c⟩ :=
    paramShiftGammaSub_eq_one_div_lam_mul hν ht hlam0 hlam1 (by omega : 1 ≤ n + 1)
  simp only [Nat.add_sub_cancel] at h322b
  have hratio : macdonaldRecA (ν + 1) t lam (n + 1) / paramShiftGammaDiag ν t lam (n + 1) =
      macdonaldRecA ν t lam (n + 1) / paramShiftGammaDiag ν t lam n := by
    have hmul := congrArg (lam * ·) (h322c.symm.trans h322b)
    field_simp [hlam0.ne'] at hmul; exact hmul
  rwa [hratio] at h326
/-- Equation `(3.28)`: `(γ_{n,n-1}^ν)^2 + (γ_{n,n}^ν)^2 = B_n^ν / λ` for `1 ≤ n`. -/
theorem paramShiftGammaSub_sq_add_paramShiftGammaDiag_sq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    paramShiftGammaSub ν t lam n ^ 2 + paramShiftGammaDiag ν t lam n ^ 2 =
      macdonaldRecB ν t lam n / lam := by
  obtain ⟨_, _, h322c⟩ := paramShiftGammaSub_eq_one_div_lam_mul hν ht hlam0 hlam1 hn
  have h325 := lam_mul_paramShiftGammaDiag_sq_add_recA_shift_sq hν ht hlam0 hlam1 hn
  rw [h322c]; field_simp [hlam0.ne', paramShiftGammaDiag_ne_zero hν ht hlam0 hlam1 n] at h325 ⊢
  linarith
/-- Equation `(3.29)`: `(γ_{n+1,n}^ν)^2 + (γ_{n,n}^ν)^2 = (1 / λ) (1 + B_n^{ν+1})`. -/
theorem paramShiftGammaSub_succ_sq_add_paramShiftGammaDiag_sq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    paramShiftGammaSub ν t lam (n + 1) ^ 2 + paramShiftGammaDiag ν t lam n ^ 2 =
      (1 / lam) * (1 + macdonaldRecB (ν + 1) t lam n) := by
  obtain ⟨_, h322b, _⟩ :=
    paramShiftGammaSub_eq_one_div_lam_mul hν ht hlam0 hlam1 (by omega : 1 ≤ n + 1)
  simp only [Nat.add_sub_cancel] at h322b
  have h327 := lam_mul_paramShiftGammaDiag_sq_add_recA_succ_sq hν ht hlam0 hlam1 n
  rw [h322b]; field_simp [hlam0.ne', paramShiftGammaDiag_ne_zero hν ht hlam0 hlam1 n] at h327 ⊢
  linarith
/-- Eq. `(3.30)`: `(γ_{n,n}^ν)^2` via `B_n^ν - B_n^{ν+1} - 1` (`1 ≤ n`). -/
theorem paramShiftGammaDiag_sq_eq_div_recB_sub {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n)
    (hden : macdonaldRecB ν t lam n - macdonaldRecB (ν + 1) t lam n - 1 ≠ 0) :
    paramShiftGammaDiag ν t lam n ^ 2 = (1 / lam) *
        ((macdonaldRecA (ν + 1) t lam n ^ 2 - macdonaldRecA ν t lam (n + 1) ^ 2) /
          (macdonaldRecB ν t lam n - macdonaldRecB (ν + 1) t lam n - 1)) := by
  have hdiff := congrArg₂ (· - ·)
    (lam_mul_paramShiftGammaDiag_sq_add_recA_shift_sq hν ht hlam0 hlam1 hn)
    (lam_mul_paramShiftGammaDiag_sq_add_recA_succ_sq hν ht hlam0 hlam1 n)
  field_simp [hlam0.ne', paramShiftGammaDiag_ne_zero hν ht hlam0 hlam1 n, hden] at hdiff ⊢
  linarith
private lemma recB_eq_paramShift_u {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    let u := lam * paramShiftGammaDiag ν t lam n ^ 2
    macdonaldRecB ν t lam n = u + macdonaldRecA (ν + 1) t lam n ^ 2 * u⁻¹ ∧
      macdonaldRecB (ν + 1) t lam n = u + macdonaldRecA ν t lam (n + 1) ^ 2 * u⁻¹ - 1 := by
  have hγ_ne := paramShiftGammaDiag_ne_zero hν ht hlam0 hlam1 n
  have h325 := lam_mul_paramShiftGammaDiag_sq_add_recA_shift_sq hν ht hlam0 hlam1 hn
  have h327 := lam_mul_paramShiftGammaDiag_sq_add_recA_succ_sq hν ht hlam0 hlam1 n
  dsimp only; refine ⟨?_, ?_⟩
  · field_simp [hlam0.ne', hγ_ne] at h325 ⊢; linarith
  · field_simp [hlam0.ne', hγ_ne] at h327 ⊢; linarith
/-- Eq. `(3.31)`: `(γ_{n,n}^ν)^2` via `(A_{n+1}^ν)^2 - (A_n^{ν+1})^2` (`1 ≤ n`). -/
theorem paramShiftGammaDiag_sq_eq_div_recA_sq_sub {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n)
    (hden : macdonaldRecA ν t lam (n + 1) ^ 2 - macdonaldRecA (ν + 1) t lam n ^ 2 ≠ 0) :
    paramShiftGammaDiag ν t lam n ^ 2 = (1 / lam) *
        ((macdonaldRecA ν t lam (n + 1) ^ 2 * macdonaldRecB ν t lam n -
            macdonaldRecA (ν + 1) t lam n ^ 2 * (macdonaldRecB (ν + 1) t lam n + 1)) /
          (macdonaldRecA ν t lam (n + 1) ^ 2 - macdonaldRecA (ν + 1) t lam n ^ 2)) := by
  have hγ_ne := paramShiftGammaDiag_ne_zero hν ht hlam0 hlam1 n
  obtain ⟨hB₀, hB₁⟩ := recB_eq_paramShift_u hν ht hlam0 hlam1 hn
  rw [hB₀, hB₁]; field_simp [hlam0.ne', hγ_ne, hden]; ring
/-- Eq. `(3.32)`: polynomial compatibility between `(A_n, B_n)` at `ν` and `ν + 1` (`1 ≤ n`). -/
theorem recA_recB_paramShift_poly_rel {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    (macdonaldRecA (ν + 1) t lam n ^ 2 - macdonaldRecA ν t lam (n + 1) ^ 2) ^ 2 +
      (macdonaldRecA ν t lam (n + 1) ^ 2 * macdonaldRecB ν t lam n -
        macdonaldRecA (ν + 1) t lam n ^ 2 * (macdonaldRecB (ν + 1) t lam n + 1)) *
      (macdonaldRecB ν t lam n - macdonaldRecB (ν + 1) t lam n - 1) = 0 := by
  have hu_ne : lam * paramShiftGammaDiag ν t lam n ^ 2 ≠ 0 :=
    mul_ne_zero hlam0.ne' (pow_ne_zero 2 (paramShiftGammaDiag_ne_zero hν ht hlam0 hlam1 n))
  obtain ⟨hB₀, hB₁⟩ := recB_eq_paramShift_u hν ht hlam0 hlam1 hn
  rw [hB₀, hB₁]
  set a := macdonaldRecA (ν + 1) t lam n ^ 2; set b := macdonaldRecA ν t lam (n + 1) ^ 2
  linear_combination -(a - b) ^ 2 * mul_inv_cancel₀ hu_ne

/-! ### Backward-difference orthogonality `(3.33)`–`(3.36)` -/
private lemma forwardDiff_ascPochhammer_neg (j k : ℕ) :
    (ascPochhammer ℝ j).eval (-((k + 1 : ℕ) : ℝ)) - (ascPochhammer ℝ j).eval (-(k : ℝ)) =
      -(j : ℝ) * (ascPochhammer ℝ (j - 1)).eval (-(k : ℝ)) := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have hL : (ascPochhammer ℝ (r + 1)).eval (-((k + 1 : ℕ) : ℝ)) =
        -((k : ℝ) + 1) * (ascPochhammer ℝ r).eval (-(k : ℝ)) := by
      rw [ascPochhammer_succ_left]
      simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, Nat.cast_add, Nat.cast_one]
      rw [show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring]
    have hR : (ascPochhammer ℝ (r + 1)).eval (-(k : ℝ)) =
        (ascPochhammer ℝ r).eval (-(k : ℝ)) * (-(k : ℝ) + (r : ℝ)) := by
      rw [ascPochhammer_succ_right]; simp
    rw [hL, hR]; push_cast; ring
private noncomputable def weightBwdDiff (ν t lam : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then (macdonaldOrthoPoly ν t lam n).eval 0 * macdonaldWeight ν t lam 0
  else (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k -
    (macdonaldOrthoPoly ν t lam n).eval ((k - 1 : ℕ) : ℝ) * macdonaldWeight ν t lam (k - 1)
/-- Eqs. `(3.34)`–`(3.35)`: `∑' k, ∇_k [P_n^ν(k) ω_k^ν] (-k)_j = 0` for `j ≤ n`. -/
theorem tsum_backwardDiff_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j ≤ n) :
    ∑' k : ℕ, (if k = 0 then
          (macdonaldOrthoPoly ν t lam n).eval 0 * macdonaldWeight ν t lam 0
        else (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k -
            (macdonaldOrthoPoly ν t lam n).eval ((k - 1 : ℕ) : ℝ) *
              macdonaldWeight ν t lam (k - 1)) *
        (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let g : ℕ → ℝ := fun k ↦ (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k
  let a : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ j).eval (-(k : ℝ))
  have hs0 : Summable (fun k : ℕ ↦ g k * a k) := summable_macdonald_poly_congr hν ht hlam0 hlam1
      (macdonaldOrthoPoly ν t lam n * (ascPochhammer ℝ j).comp (-X))
      fun k ↦ by dsimp only [g, a]; simp only [eval_mul, eval_comp, eval_neg, eval_X]; ring
  have hs1 : Summable (fun k : ℕ ↦ g k * a (k + 1)) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1
      (macdonaldOrthoPoly ν t lam n * (ascPochhammer ℝ j).comp (-(X + 1)))
      fun k ↦ by
        dsimp only [g, a]
        simp only [eval_mul, eval_comp, eval_neg, eval_add, eval_one, eval_X, Nat.cast_add,
          Nat.cast_one]; ring
  let f : ℕ → ℝ := fun k ↦ (if k = 0 then g 0 else g k - g (k - 1)) * a k
  have hf_succ : (fun k : ℕ ↦ f (k + 1)) =
      fun k : ℕ ↦ g (k + 1) * a (k + 1) - g k * a (k + 1) := by
    ext k; dsimp only [f]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hf_sum : Summable f := by
    rw [← summable_nat_add_iff 1, hf_succ]; exact ((summable_nat_add_iff 1).mpr hs0).sub hs1
  have hsbp : ∑' k : ℕ, f k = -∑' k : ℕ, g k * (a (k + 1) - a k) := by
    rw [hf_sum.tsum_eq_zero_add, hf_succ, ((summable_nat_add_iff 1).mpr hs0).tsum_sub hs1]
    have hf0 : f 0 = g 0 * a 0 := by dsimp only [f]; simp
    rw [hf0, ← add_sub_assoc, ← hs0.tsum_eq_zero_add, ← neg_sub (∑' k, g k * a (k + 1)),
      ← hs1.tsum_sub hs0]
    congr 1; exact tsum_congr fun k ↦ by ring
  rw [show (∑' k : ℕ, (if k = 0 then
          (macdonaldOrthoPoly ν t lam n).eval 0 * macdonaldWeight ν t lam 0
        else (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k -
          (macdonaldOrthoPoly ν t lam n).eval ((k - 1 : ℕ) : ℝ) *
            macdonaldWeight ν t lam (k - 1)) *
      (ascPochhammer ℝ j).eval (-(k : ℝ))) = ∑' k : ℕ, f k from
    tsum_congr fun k ↦ by dsimp only [f, g, a]; simp, hsbp]
  have hdiff : (fun k : ℕ ↦ g k * (a (k + 1) - a k)) = fun k : ℕ ↦ -(j : ℝ) *
      ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k *
        (ascPochhammer ℝ (j - 1)).eval (-(k : ℝ))) := by
    ext k; dsimp only [g, a]; rw [forwardDiff_ascPochhammer_neg j k]; ring
  rw [hdiff, tsum_mul_left]
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]; simp_rw [macdonaldOrthoPoly_def]
    rw [tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero hadm
      (n := n) (j := r) (by omega), mul_zero, neg_zero]
/-- Equation `(3.34)`: backward-difference orthogonality for `j < n`. -/
theorem tsum_backwardDiff_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_zero_of_lt {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (if k = 0 then (macdonaldOrthoPoly ν t lam n).eval 0 * macdonaldWeight ν t lam 0
        else (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k -
          (macdonaldOrthoPoly ν t lam n).eval ((k - 1 : ℕ) : ℝ) *
            macdonaldWeight ν t lam (k - 1)) *
        (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 :=
  tsum_backwardDiff_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_zero hν ht hlam0 hlam1 hj.le
private noncomputable def kernelThreeTerm (ν t lam : ℝ) (n k : ℕ) : ℝ :=
  (lam * ((k : ℝ) + ν) * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) -
      (k : ℝ) * (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) - 1)) *
      macdonaldKernel ((k : ℝ) + ν) t +
    lam * t * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldKernel ((k : ℝ) + ν - 1) t
private lemma backwardDiff_macdonaldWeight_eq_threeTerm {ν t lam : ℝ} (ht : 0 < t)
    (hlam0 : 0 < lam) (n k : ℕ) :
    weightBwdDiff ν t lam n k =
      (1 / lam) * (kernelThreeTerm ν t lam n k * (lam ^ k / (k.factorial : ℝ))) := by
  dsimp only [weightBwdDiff, kernelThreeTerm]
  cases k with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, zero_add, zero_mul, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, macdonaldWeight_def]
    rw [macdonaldKernel_add_one ν ht]; field_simp [hlam0.ne']
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, macdonaldWeight_def]
    have hrec := macdonaldKernel_add_one (((m + 1 : ℕ) : ℝ) + ν) ht
    rw [show ((m + 1 : ℕ) : ℝ) + ν + 1 = (((m + 1 : ℕ) : ℝ) + ν) + 1 by ring, hrec,
      show (m : ℝ) + ν + 1 = ((m + 1 : ℕ) : ℝ) + ν by push_cast; ring,
      show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring, Nat.factorial_succ, pow_succ]
    push_cast; have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hlam0.ne', hm1, Nat.cast_ne_zero.mpr m.factorial_ne_zero]; ring
/-- Eq. `(3.36)` (rising-Pochhammer form): three-term Macdonald-kernel orthogonality (`j ≤ n`). -/
theorem tsum_macdonaldKernel_threeTerm_mul_ascPochhammer_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j ≤ n) :
    ∑' k : ℕ, ((lam * ((k : ℝ) + ν) * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) -
          (k : ℝ) * (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) - 1)) *
          macdonaldKernel ((k : ℝ) + ν) t +
        lam * t * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν - 1) t) *
        (lam ^ k * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k.factorial : ℝ)) = 0 := by
  have h335 := tsum_backwardDiff_eval_mul_macdonaldWeight_mul_ascPochhammer_eq_zero
    hν ht.le hlam0 hlam1 hj
  change ∑' k : ℕ, weightBwdDiff ν t lam n k * (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 at h335
  change ∑' k : ℕ, kernelThreeTerm ν t lam n k *
    (lam ^ k * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k.factorial : ℝ)) = 0
  rw [show (fun k : ℕ ↦ weightBwdDiff ν t lam n k * (ascPochhammer ℝ j).eval (-(k : ℝ))) =
      fun k : ℕ ↦ (1 / lam) * (kernelThreeTerm ν t lam n k *
        (lam ^ k * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k.factorial : ℝ))) by
    ext k; rw [backwardDiff_macdonaldWeight_eq_threeTerm ht hlam0 n k]; ring, tsum_mul_left] at h335
  exact (mul_eq_zero.mp h335).resolve_left (one_div_ne_zero hlam0.ne')
/-- Eq. `(3.36)` (`λ^k / (k - j)!` form): three-term Macdonald-kernel orthogonality (`j ≤ n`). -/
theorem tsum_macdonaldKernel_threeTerm_div_factorial_eq_zero {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j ≤ n) :
    ∑' k : ℕ, ((lam * ((k : ℝ) + ν) * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) -
          (k : ℝ) * (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) - 1)) *
          macdonaldKernel ((k : ℝ) + ν) t +
        lam * t * (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν - 1) t) *
        (if j ≤ k then lam ^ k / ((k - j).factorial : ℝ) else 0) = 0 := by
  have hmul := congrArg ((-1 : ℝ) ^ j * ·)
    (tsum_macdonaldKernel_threeTerm_mul_ascPochhammer_eq_zero hν ht hlam0 hlam1 hj)
  rw [mul_zero, ← tsum_mul_left] at hmul
  change ∑' k : ℕ, (-1 : ℝ) ^ j * (kernelThreeTerm ν t lam n k *
      (lam ^ k * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k.factorial : ℝ))) = 0 at hmul
  change ∑' k : ℕ, kernelThreeTerm ν t lam n k *
    (if j ≤ k then lam ^ k / ((k - j).factorial : ℝ) else 0) = 0
  refine (tsum_congr fun k ↦ ?_).trans hmul
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) j,
    descPochhammer_eval_eq_descFactorial ℝ k j]
  split_ifs with hjk
  · have hdesc : (k.descFactorial j : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose]
                         linarith [Nat.choose_mul_factorial_mul_factorial hjk] :
        k.descFactorial j * (k - j).factorial = k.factorial)
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hfrac : (k.descFactorial j : ℝ) / (k.factorial : ℝ) = 1 / ((k - j).factorial : ℝ) := by
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero), one_mul]; exact hdesc
    calc kernelThreeTerm ν t lam n k * (lam ^ k / ((k - j).factorial : ℝ))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
            (kernelThreeTerm ν t lam n k * lam ^ k *
              ((k.descFactorial j : ℝ) / (k.factorial : ℝ))) := by rw [hsign, hfrac]; ring
      _ = (-1 : ℝ) ^ j * (kernelThreeTerm ν t lam n k *
            (lam ^ k * ((-1 : ℝ) ^ j * (k.descFactorial j : ℝ)) / (k.factorial : ℝ))) := by ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hjk)]
    simp only [Nat.cast_zero, mul_zero, zero_div]

end Papers.arxiv_2107_00943

end
