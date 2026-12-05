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

public import Papers.arxiv_2107_00943.ForwardShiftStructural

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Shifted Squared-Norm Identities, Two-Step Expansion, and Theorem 3

Formalization of Section 2 Part B (`lines 423–538`) of Semyon Yakubovich, *Discrete orthogonal
polynomials associated with Macdonald function* (`main.tex`,
`arXiv:2107.00943`), establishing the shifted squared-norm identities `(2.30)`–`(2.32)`, the
two-step forward-shift expansion `(2.33)`–`(2.42)` of $P_n^\nu(x + 2; t, \lambda)$, **Theorem 3**
`(2.43)`, and explicit counterexamples documenting and repairing five algebraic slips in the
preprint.

## Main declarations

- **Shifted squared-norm identities (`(2.30)`–`(2.32)`)**:
  `tsum_sq_eval_macdonaldOrthoPoly_add_one_eq_deriv_recB`,
  `tsum_sq_eval_macdonaldOrthoPoly_add_one`,
  `tsum_sq_eval_macdonaldOrthoPoly_add_one_eq_one_add_sum_sq`,
  `sum_sq_forwardShiftCoeff`.
- **Two-step expansion & Theorem 3 (`(2.33)`–`(2.43)`)**:
  `twoStepShiftCoeff`, `eval_macdonaldOrthoPoly_add_two_eq_sum`, `twoStepShiftCoeff_self`,
  `twoStepShiftCoeff_eq_zero_of_lt`, `twoStepShiftCoeff_sub_one_eq`,
  `twoStepShiftCoeff_eq_pearson_deriv`, `twoStepShiftCoeff_eq_tsum_deriv`,
  `twoStepShiftCoeff_sub_three`, `twoStepShiftCoeff_sub_two`,
  `twoStepShiftCoeff_sub_one_series`, `eval_macdonaldOrthoPoly_add_two_poleFree`,
  `eval_macdonaldOrthoPoly_add_two`.
- **Source discrepancy counterexamples** (in `ForwardShiftErrata.lean`):
  `erratum_eq_2_30_counterexample`, `erratum_eq_2_32_counterexample`,
  `erratum_eq_2_38_counterexample_of_le`, `erratum_eq_2_38_counterexample`,
  `erratum_eq_2_41_counterexample`, `erratum_thm3_bracket_counterexample`,
  `erratum_thm3_counterexample`, `erratum_eq_2_43_counterexample`.

## Source correspondence

`main.tex` (`arXiv:2107.00943`):
- Section 2 (`lines 423–446`): Eqs. `(2.30)`–`(2.32)`.
- Section 2 (`lines 449–538`): Eqs. `(2.33)`–`(2.42)` and **Theorem 3** `(2.43)`.

## Formalization notes

Five algebraic/typographical discrepancies appear in Section 2 Part B (`lines 436–537`) of
`arXiv:2107.00943`:
1. **`Eq. (2.30)` (`line 436`)**: Substituting $B_n = b_n/a_n - b_{n+1}/a_{n+1}$ into
   $-\partial_t B_n + 2(\partial_t b_n / a_n - b_{n+1} \partial_t a_n / (a_n a_{n+1}))$ yields
   $+\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$, whereas the preprint prints a minus sign
   $-\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$. Disproved in
   `erratum_eq_2_30_counterexample` and repaired in `tsum_sq_eval_macdonaldOrthoPoly_add_one`.
2. **`Eq. (2.32)` (`line 444`)**: Inherits the `(2.30)` sign slip on
   $(2 B_n / a_n) \partial_t a_n$; disproved in `erratum_eq_2_32_counterexample` and repaired in
   `sum_sq_forwardShiftCoeff`.
3. **`Eq. (2.38)` (`line 484`)**: Expanding $k(k-1)(k+\nu) P_{n-2}(k-2)$ gives the $k^{n+1}$
   coefficient $(\nu - 2n + 3) a_{n-2} + b_{n-2}$, whereas the preprint prints
   $(\nu + 2n - 5) a_{n-2} + b_{n-2}$ (which agrees only at $n = 2$). Disproved in
   `erratum_eq_2_38_counterexample_of_le` / `erratum_eq_2_38_counterexample` and repaired in
   `twoStepShiftCoeff_sub_two`.
4. **`Eq. (2.41)` (`line 504`)**: Expanding $k(k-1)(k+\nu) P_{n-1}(k-2)$ gives the $k^n$
   coefficient $(2(n-1)^2 - \nu(2n-1)) a_{n-1} + (\nu - 2n + 3) b_{n-1} + c_{n-1}$ (entering
   $d_{n,n-1}$ with a minus sign), whereas the preprint prints
   $[(\nu + 2(n-1)) a_{n-1} - (\nu - 1 + 2(n-2)^2) b_{n-1} - c_{n-1}]$. Disproved at
   $\nu = 0, n = 2$ in `erratum_eq_2_41_counterexample` and repaired in
   `twoStepShiftCoeff_sub_one_series`.
5. **Theorem 3 (`Eq. (2.43)`, `lines 530–537`)**: Carries the $(\nu + 2n - 5)$ slip from
   `(2.38)` into the $P_{n-2}(x)$ term and misprints $P_{n-1}(k; t, \lambda)$ in place of
   $P_{n-1}(x; t, \lambda)$ inside the Christoffel–Darboux bracket on `line 537`. Disproved in
   `erratum_thm3_counterexample` / `erratum_eq_2_43_counterexample` (and on the bracket at
   $n = 3, k = 2$ in `erratum_thm3_bracket_counterexample`) and repaired in
   `eval_macdonaldOrthoPoly_add_two`.
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2107_00943

/-! ### Shifted squared-norm identities `(2.30)`–`(2.32)` -/

/-- Intermediate shifted squared-norm formula (`main.tex` line 431). -/
theorem tsum_sq_eval_macdonaldOrthoPoly_add_one_eq_deriv_recB {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1)) ^ 2 *
      macdonaldWeight ν t lam k =
      -(1 / lam) * deriv (fun s ↦ macdonaldRecB ν s lam n) t +
        (2 / lam) * ((1 / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldSubleadCoeff ν s lam n) t -
          (macdonaldSubleadCoeff ν t lam (n + 1) /
            (macdonaldLeadCoeff ν t lam n * macdonaldLeadCoeff ν t lam (n + 1))) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  let R : ℝ → ℝ[X] := fun s ↦ X * (macdonaldOrthoPoly ν s lam n) ^ 2
  let R' : ℝ[X] := C (2 : ℝ) * X * macdonaldOrthoPoly ν t lam n * timeDerivPoly ν t lam n
  have hR_deg : ∀ s : ℝ, (R s).natDegree ≤ 2 * n + 1 := fun s ↦
    natDegree_mul_le.trans (by
      rw [natDegree_X, macdonaldOrthoPoly_def]
      have h2 := natDegree_pow_le (p := discreteOrthoPoly (macdonaldWeight ν s lam) n) (n := 2)
      have h3 := natDegree_discreteOrthoPoly_le (macdonaldWeight ν s lam) n
      omega)
  have hR_cd : ∀ i ≤ 2 * n + 1, ContDiffAt ℝ 1 (fun s ↦ (R s).coeff i) t := fun i _ ↦
    contDiffAt_coeff_mul_time (fun _ ↦ contDiffAt_const) (fun m ↦ by
      simpa only [sq] using contDiffAt_coeff_mul_time
        (contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n)
        (contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n) m) i
  have hR_deriv : ∀ k : ℕ, deriv (fun s ↦ (R s).eval (k : ℝ)) t = R'.eval (k : ℝ) := fun k ↦ by
    have hd := hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)
    have hd2 : HasDerivAt (fun s ↦ (R s).eval (k : ℝ)) _ t :=
      ((hd.mul hd).const_mul (k : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [R, sq])
    rw [hd2.deriv, ← hd.deriv]
    simp only [R', eval_mul, eval_C, eval_X, eval_timeDerivPoly hν ht hlam0 hlam1]; ring
  have hderiv := deriv_tsum_eval_mul_macdonaldWeight hν ht hlam0 hlam1 R' hR_deg hR_cd hR_deriv
  have hev_B : (fun s ↦ ∑' k : ℕ, (R s).eval (k : ℝ) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
      fun s ↦ macdonaldRecB ν s lam n := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hws := isAdmissibleDiscreteWeight_macdonaldWeight hν hs.le hlam0 hlam1
    rw [macdonaldRecB_def, ← tsum_mul_sq_eval_discreteOrthoPoly hws n]
    exact tsum_congr fun k ↦ by simp [R, macdonaldOrthoPoly_def, sq]
  rw [hev_B.deriv_eq] at hderiv
  have hR'_sum : ∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k =
      2 * ((1 / macdonaldLeadCoeff ν t lam n) *
        deriv (fun s ↦ macdonaldSubleadCoeff ν s lam n) t -
        (macdonaldSubleadCoeff ν t lam (n + 1) /
          (macdonaldLeadCoeff ν t lam n * macdonaldLeadCoeff ν t lam (n + 1))) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) := by
    have heq : (∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k) =
        2 * discreteInner (macdonaldWeight ν t lam)
          (X * macdonaldOrthoPoly ν t lam n) (timeDerivPoly ν t lam n) := by
      rw [discreteInner_def, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by simp only [R', eval_mul, eval_C, eval_X]; ring
    rw [heq, macdonaldOrthoPoly_def, X_mul_discreteOrthoPoly hw n,
      discreteInner_add_left hw, discreteInner_add_left hw,
      discreteInner_C_mul_left, discreteInner_C_mul_left, discreteInner_C_mul_left,
      discreteInner_discreteOrthoPoly_of_natDegree_lt hw
        ((natDegree_timeDerivPoly_le ν t lam n).trans_lt (Nat.lt_succ_self n)),
      mul_zero, zero_add, ← macdonaldOrthoPoly_def,
      discreteInner_timeDerivPoly_self hν ht.le hlam0 hlam1 n]
    have hpred : macdonaldRecA ν t lam n *
        discreteInner (macdonaldWeight ν t lam)
          (macdonaldOrthoPoly ν t lam (n - 1)) (timeDerivPoly ν t lam n) =
        (1 / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldSubleadCoeff ν s lam n) t -
        (macdonaldSubleadCoeff ν t lam n / (macdonaldLeadCoeff ν t lam n) ^ 2) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by
      cases n with
      | zero => simp [macdonaldRecA_def, discreteRecA_zero, macdonaldSubleadCoeff_def]
      | succ m =>
        have hsub1 : (timeDerivPoly ν t lam (m + 1)).coeff m =
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (m + 1)) t := by
          simpa using coeff_timeDerivPoly_sub_one ν t lam (by omega : 0 < m + 1)
        rw [Nat.add_sub_cancel,
          discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two
            hν ht.le hlam0 hlam1 m ((natDegree_timeDerivPoly_le ν t lam (m + 1)).trans (by omega)),
          hsub1,
          coeff_timeDerivPoly_self,
          coeff_eq_zero_of_natDegree_lt ((natDegree_timeDerivPoly_le ν t lam (m + 1)).trans_lt
            (by omega)),
          macdonaldRecA_def, discreteRecA_succ]
        simp only [macdonaldLeadCoeff_def]
        have ha0 := (discreteLeadCoeff_pos hw m).ne'
        have ha1 := (discreteLeadCoeff_pos hw (m + 1)).ne'
        field_simp [ha0, ha1]; ring
    rw [← macdonaldRecA_def, ← macdonaldRecB_def, ← macdonaldOrthoPoly_def, hpred]
    simp only [macdonaldRecB_def, discreteRecB_def, macdonaldLeadCoeff_def,
      macdonaldSubleadCoeff_def]
    have ha0 := (discreteLeadCoeff_pos hw n).ne'
    have ha1 := (discreteLeadCoeff_pos hw (n + 1)).ne'
    field_simp [ha0, ha1]; ring
  have hshift : ∑' k : ℕ, (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t =
      -lam * ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1)) ^ 2 *
        macdonaldWeight ν t lam k := by
    have hsumm_w : Summable (fun k : ℕ ↦
        (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) := by
      rw [← summable_nat_add_iff 1]
      refine ((summable_eval_mul_eval_mul_weight hw
          ((macdonaldOrthoPoly ν t lam n).comp (X + 1))
          ((macdonaldOrthoPoly ν t lam n).comp (X + 1))).mul_left (-lam)).congr fun r ↦ ?_
      rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
      simp only [R, eval_mul, eval_X, eval_pow, eval_comp, eval_add, eval_one]; push_cast
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr1]
    rw [hsumm_w.tsum_eq_zero_add]
    simp only [R, eval_mul, eval_X, Nat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
    simp only [eval_pow]; push_cast
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hr1]
  rw [hshift, hR'_sum] at hderiv
  field_simp [hlam0.ne'] at hderiv ⊢
  linarith

/-- Repaired shifted squared-norm identity `Eq. (2.30)` (correcting the printed sign on
`2 B_n / a_n`). -/
theorem tsum_sq_eval_macdonaldOrthoPoly_add_one {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1)) ^ 2 *
      macdonaldWeight ν t lam k =
      (1 / lam) *
        (deriv (fun s ↦
          macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n +
            macdonaldSubleadCoeff ν s lam (n + 1) / macdonaldLeadCoeff ν s lam (n + 1)) t +
        (2 * macdonaldRecB ν t lam n / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) := by
  rw [tsum_sq_eval_macdonaldOrthoPoly_add_one_eq_deriv_recB hν ht hlam0 hlam1 n]
  have hd_q : ∀ m : ℕ, deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m /
      macdonaldLeadCoeff ν s lam m) t =
      (deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t * macdonaldLeadCoeff ν t lam m -
        macdonaldSubleadCoeff ν t lam m * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t) /
          macdonaldLeadCoeff ν t lam m ^ 2 := fun m ↦
    ((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt.div
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt
      (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 m).ne').deriv
  have hd_B : deriv (fun s ↦ macdonaldRecB ν s lam n) t =
      deriv (fun s ↦ macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n) t -
      deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
        macdonaldLeadCoeff ν s lam (n + 1)) t := by
    have heq : (fun s ↦ macdonaldRecB ν s lam n) =
        fun s ↦ macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n -
          macdonaldSubleadCoeff ν s lam (n + 1) / macdonaldLeadCoeff ν s lam (n + 1) := by
      ext s; simp only [macdonaldRecB_def, discreteRecB_def, macdonaldSubleadCoeff_def,
        macdonaldLeadCoeff_def]
    rw [heq]
    exact (((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 n).div
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 n)
      (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne').hasDerivAt.sub
      ((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 (n + 1)).div
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (n + 1))
      (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (n + 1)).ne').hasDerivAt).deriv
  have hd_sum : deriv (fun s ↦
      macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n +
        macdonaldSubleadCoeff ν s lam (n + 1) / macdonaldLeadCoeff ν s lam (n + 1)) t =
      deriv (fun s ↦ macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n) t +
      deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
        macdonaldLeadCoeff ν s lam (n + 1)) t :=
    (((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 n).div
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 n)
      (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne').hasDerivAt.add
      ((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 (n + 1)).div
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (n + 1))
      (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (n + 1)).ne').hasDerivAt).deriv
  rw [hd_B, hd_sum, hd_q n, hd_q (n + 1)]
  simp only [macdonaldRecB_def, discreteRecB_def, macdonaldSubleadCoeff_def,
    macdonaldLeadCoeff_def]
  have ha0 := (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne'
  have ha1 := (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (n + 1)).ne'
  rw [macdonaldLeadCoeff_def] at ha0
  rw [macdonaldLeadCoeff_def] at ha1
  field_simp [hlam0.ne', ha0, ha1]; ring

/-- Parseval decomposition `Eq. (2.31)` for `2 ≤ n`. -/
theorem tsum_sq_eval_macdonaldOrthoPoly_add_one_eq_one_add_sum_sq {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1)) ^ 2 *
      macdonaldWeight ν t lam k =
      1 + (n : ℝ) ^ 2 / macdonaldRecA ν t lam n ^ 2 +
        ∑ j ∈ Finset.range (n - 1), (forwardShiftCoeff ν t lam n j) ^ 2 := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam n).comp (X + 1)
  have hQ : Q.natDegree ≤ n := by
    dsimp only [Q]; rw [← C_1]
    exact (natDegree_comp_X_add_C_le _ 1).trans_eq
      (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n)
  have hp := discreteInner_self_eq_sum_sq_of_natDegree_le hw hQ
  have hLHS : discreteInner (macdonaldWeight ν t lam) Q Q =
      ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1)) ^ 2 *
        macdonaldWeight ν t lam k := by
    rw [discreteInner_def]; exact tsum_congr fun k ↦ by simp [Q, eval_comp, sq]
  have hn_split : n + 1 = (n - 1) + 1 + 1 := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hLHS, hn_split, Finset.sum_range_succ, Finset.sum_range_succ, hn1] at hp
  have hc_self : discreteInner (macdonaldWeight ν t lam) Q
      (discreteOrthoPoly (macdonaldWeight ν t lam) n) = 1 := by
    dsimp only [Q]
    rw [← macdonaldOrthoPoly_def, ← forwardShiftCoeff_eq_discreteInner]
    exact forwardShiftCoeff_self hν ht hlam0 hlam1 n
  have hc_sub : discreteInner (macdonaldWeight ν t lam) Q
      (discreteOrthoPoly (macdonaldWeight ν t lam) (n - 1)) =
      (n : ℝ) / macdonaldRecA ν t lam n := by
    dsimp only [Q]
    rw [← macdonaldOrthoPoly_def, ← forwardShiftCoeff_eq_discreteInner]
    exact forwardShiftCoeff_sub_one hν ht hlam0 hlam1 (by omega : 1 ≤ n)
  have hlow : ∑ j ∈ Finset.range (n - 1),
      (discreteInner (macdonaldWeight ν t lam) Q
        (discreteOrthoPoly (macdonaldWeight ν t lam) j)) ^ 2 =
      ∑ j ∈ Finset.range (n - 1), (forwardShiftCoeff ν t lam n j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← macdonaldOrthoPoly_def, ← forwardShiftCoeff_eq_discreteInner]
  rw [hc_self, hc_sub, hlow] at hp
  rw [hp]; ring

/-- Repaired sum-of-squares formula `Eq. (2.32)` for `c_{n,j}` (`2 ≤ n`). -/
theorem sum_sq_forwardShiftCoeff {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), (forwardShiftCoeff ν t lam n j) ^ 2 =
      (1 / lam) *
        (deriv (fun s ↦
          macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n +
            macdonaldSubleadCoeff ν s lam (n + 1) / macdonaldLeadCoeff ν s lam (n + 1)) t +
        (2 * macdonaldRecB ν t lam n / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) -
      1 - (n : ℝ) ^ 2 / macdonaldRecA ν t lam n ^ 2 := by
  have h1 := tsum_sq_eval_macdonaldOrthoPoly_add_one hν ht hlam0 hlam1 n
  have h2 := tsum_sq_eval_macdonaldOrthoPoly_add_one_eq_one_add_sum_sq hν ht.le hlam0 hlam1 hn
  linarith

/-! ### Two-step forward-shift expansion `(2.33)`–`(2.42)` and Theorem 3 `(2.43)` -/

/-- Two-step forward-shift expansion coefficient $d_{n,j}(t, \lambda) =
\sum_{k=0}^\infty P_n(k + 2; t, \lambda) P_j(k; t, \lambda) \omega_k(t, \lambda)$ (`Eq. (2.34)`). -/
@[expose] noncomputable def twoStepShiftCoeff (ν t lam : ℝ) (n j : ℕ) : ℝ :=
  ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 2) *
    (macdonaldOrthoPoly ν t lam j).eval (k : ℝ) * macdonaldWeight ν t lam k

theorem twoStepShiftCoeff_def (ν t lam : ℝ) (n j : ℕ) :
    twoStepShiftCoeff ν t lam n j =
      ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 2) *
        (macdonaldOrthoPoly ν t lam j).eval (k : ℝ) * macdonaldWeight ν t lam k := rfl

private lemma twoStepShiftCoeff_eq_discreteInner (ν t lam : ℝ) (n j : ℕ) :
    twoStepShiftCoeff ν t lam n j =
      discreteInner (macdonaldWeight ν t lam)
        ((macdonaldOrthoPoly ν t lam n).comp (X + C 2)) (macdonaldOrthoPoly ν t lam j) := by
  rw [twoStepShiftCoeff_def, discreteInner_def]
  exact tsum_congr fun k ↦ by simp [eval_comp]

/-- Two-step forward-shift expansion `Eq. (2.33)`:
`P_n(x + 2; t, λ) = ∑ j ∈ Finset.range (n + 1), d_{n,j} P_j(x; t, λ)`. -/
theorem eval_macdonaldOrthoPoly_add_two_eq_sum {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 2) =
      ∑ j ∈ Finset.range (n + 1),
        twoStepShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam n).comp (X + C 2)
  have hQ : Q.natDegree ≤ n :=
    (natDegree_comp_X_add_C_le _ 2).trans_eq (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n)
  have hexp := congrArg (Polynomial.eval x) (eq_sum_discreteOrthoPoly_of_natDegree_le hw hQ)
  have hLHS : Q.eval x = (macdonaldOrthoPoly ν t lam n).eval (x + 2) := by simp [Q, eval_comp]
  rw [hLHS, eval_finset_sum] at hexp
  rw [hexp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Q]
  rw [eval_mul, eval_C, twoStepShiftCoeff_eq_discreteInner]
  simp only [macdonaldOrthoPoly_def]

/-- Diagonal two-step forward-shift coefficient `d_{n,n} = 1` (`Eq. (2.33)`). -/
theorem twoStepShiftCoeff_self {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    twoStepShiftCoeff ν t lam n n = 1 := by
  rw [twoStepShiftCoeff_eq_discreteInner]
  exact discreteInner_macdonaldOrthoPoly_comp_X_add_C_self hν ht hlam0 hlam1 2 n

/-- Vanishing of superdiagonal two-step coefficients `d_{n,j} = 0` for `n < j`. -/
theorem twoStepShiftCoeff_eq_zero_of_lt {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hnj : n < j) :
    twoStepShiftCoeff ν t lam n j = 0 := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  rw [twoStepShiftCoeff_eq_discreteInner, discreteInner_comm, macdonaldOrthoPoly_def]
  refine discreteInner_discreteOrthoPoly_of_natDegree_lt hw ?_
  exact (natDegree_comp_X_add_C_le _ 2).trans_lt
    ((natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n).trans_lt hnj)

/-- Closed-form subdiagonal two-step coefficient `d_{n, n - 1} = 2n / A_n` (`1 ≤ n`). -/
theorem twoStepShiftCoeff_sub_one_eq {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    twoStepShiftCoeff ν t lam n (n - 1) = 2 * (n : ℝ) / macdonaldRecA ν t lam n := by
  rw [twoStepShiftCoeff_eq_discreteInner]
  have h := discreteInner_macdonaldOrthoPoly_comp_X_add_C_sub_one hν ht hlam0 hlam1 2 hn
  rw [h]; ring

/-! #### Private polynomial helpers for `x(x - 1)(x + ν) P(x - 2)` -/

private noncomputable def pearsonTwoStepPoly (ν : ℝ) : ℝ[X] :=
  X ^ 3 + C (ν - 1) * X ^ 2 - C ν * X

private lemma eval_pearsonTwoStepPoly (ν x : ℝ) :
    (pearsonTwoStepPoly ν).eval x = x * (x - 1) * (x + ν) := by
  simp only [pearsonTwoStepPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma natDegree_pearsonTwoStepPoly_le (ν : ℝ) :
    (pearsonTwoStepPoly ν).natDegree ≤ 3 := by
  dsimp only [pearsonTwoStepPoly]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_X_pow_le 3)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_le).trans (by omega))

private lemma coeff_pearsonTwoStepPoly_zero (ν : ℝ) :
    (pearsonTwoStepPoly ν).coeff 0 = 0 := by
  simp [pearsonTwoStepPoly]

private lemma coeff_pearsonTwoStepPoly_one (ν : ℝ) :
    (pearsonTwoStepPoly ν).coeff 1 = -ν := by
  simp [pearsonTwoStepPoly, sub_mul, coeff_X_pow]

private lemma coeff_pearsonTwoStepPoly_two (ν : ℝ) :
    (pearsonTwoStepPoly ν).coeff 2 = ν - 1 := by
  simp [pearsonTwoStepPoly, sub_mul, coeff_X_pow]

private lemma coeff_pearsonTwoStepPoly_three (ν : ℝ) :
    (pearsonTwoStepPoly ν).coeff 3 = 1 := by
  simp [pearsonTwoStepPoly, sub_mul, coeff_X_pow]

private noncomputable def coeffOrZero (P : ℝ[X]) (m k : ℕ) : ℝ :=
  if m < k then 0 else P.coeff (m - k)

private lemma coeff_pearsonTwoStepPoly_mul_of_natDegree_le {ν : ℝ} {R : ℝ[X]} {m : ℕ}
    (hR : R.natDegree ≤ m) :
    (pearsonTwoStepPoly ν * R).coeff (m + 3) = R.coeff m ∧
    (pearsonTwoStepPoly ν * R).coeff (m + 2) =
      coeffOrZero R m 1 + (ν - 1) * R.coeff m ∧
    (pearsonTwoStepPoly ν * R).coeff (m + 1) =
      coeffOrZero R m 2 + (ν - 1) * coeffOrZero R m 1 - ν * R.coeff m := by
  have h0 := coeff_pearsonTwoStepPoly_zero ν
  have h1 := coeff_pearsonTwoStepPoly_one ν
  have h2 := coeff_pearsonTwoStepPoly_two ν
  have h3 := coeff_pearsonTwoStepPoly_three ν
  have hhi : ∀ k : ℕ, 4 ≤ k → (pearsonTwoStepPoly ν).coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_natDegree_lt ((natDegree_pearsonTwoStepPoly_le ν).trans_lt (by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : (m + 3).succ = 4 + m := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range m,
        (pearsonTwoStepPoly ν).coeff (4 + x) * R.coeff (m + 3 - (4 + x)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [hhi (4 + x) (by omega), zero_mul]
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
    have hm1 : R.coeff (m + 3 - 0) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hm2 : R.coeff (m + 3 - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hm3 : R.coeff (m + 3 - 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hm4 : m + 3 - 3 = m := by omega
    rw [hm1, hm2, hm3, hm4]; ring
  · cases m with
    | zero =>
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, h0, h1, h2]
      have hm1 : R.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hm2 : R.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hm1, hm2]; simp [coeffOrZero]
    | succ r =>
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsplit : (r + 1 + 2).succ = 4 + r := by omega
      rw [hsplit, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range r,
          (pearsonTwoStepPoly ν).coeff (4 + x) * R.coeff (r + 1 + 2 - (4 + x)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hhi (4 + x) (by omega), zero_mul]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
      have hm1 : R.coeff (r + 1 + 2 - 0) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hm2 : R.coeff (r + 1 + 2 - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hm3 : r + 1 + 2 - 2 = r + 1 := by omega
      have hm4 : r + 1 + 2 - 3 = r := by omega
      rw [hm1, hm2, hm3, hm4]; simp [coeffOrZero]; ring
  · cases m with
    | zero =>
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1]
      have hm1 : R.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hm1]; simp [coeffOrZero]
    | succ r =>
      cases r with
      | zero =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, h0, h1, h2]
        have hm1 : R.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hm1]; simp [coeffOrZero]; ring
      | succ s =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hsplit : (s + 1 + 1 + 1).succ = 4 + s := by omega
        rw [hsplit, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range s,
            (pearsonTwoStepPoly ν).coeff (4 + x) * R.coeff (s + 1 + 1 + 1 - (4 + x)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hhi (4 + x) (by omega), zero_mul]
        rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
        have hm1 : R.coeff (s + 1 + 1 + 1 - 0) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hm2 : s + 1 + 1 + 1 - 1 = s + 2 := by omega
        have hm3 : s + 1 + 1 + 1 - 2 = s + 1 := by omega
        have hm4 : s + 1 + 1 + 1 - 3 = s := by omega
        have h1_eq : coeffOrZero R (s + 1 + 1) 1 = R.coeff (s + 1) := by simp [coeffOrZero]
        have h2_eq : coeffOrZero R (s + 1 + 1) 2 = R.coeff s := by simp [coeffOrZero]
        rw [hm1, hm2, hm3, hm4, h1_eq, h2_eq]; ring

private lemma coeff_pearsonTwoStepPoly_mul_comp_sub_two {ν : ℝ} {P : ℝ[X]} {m : ℕ}
    (hP : P.natDegree ≤ m) :
    (pearsonTwoStepPoly ν * P.comp (X - C 2)).coeff (m + 3) = P.coeff m ∧
    (pearsonTwoStepPoly ν * P.comp (X - C 2)).coeff (m + 2) =
      (ν - 2 * (m : ℝ) - 1) * P.coeff m + coeffOrZero P m 1 ∧
    (pearsonTwoStepPoly ν * P.comp (X - C 2)).coeff (m + 1) =
      (2 * (m : ℝ) ^ 2 - ν * (2 * (m : ℝ) + 1)) * P.coeff m +
        (ν - 2 * (m : ℝ) + 1) * coeffOrZero P m 1 + coeffOrZero P m 2 := by
  let R : ℝ[X] := P.comp (X - C 2)
  have hR : R.natDegree ≤ m := by
    dsimp only [R]; rw [sub_eq_add_neg, ← C_neg]
    exact (natDegree_comp_X_add_C_le P (-2)).trans hP
  obtain ⟨hc3, hc2, hc1⟩ := coeff_pearsonTwoStepPoly_mul_of_natDegree_le (ν := ν) hR
  have hRm : R.coeff m = P.coeff m := by
    dsimp only [R]; rw [sub_eq_add_neg, ← C_neg]; exact coeff_comp_X_add_C_self hP (-2)
  have hRm1 : coeffOrZero R m 1 = coeffOrZero P m 1 - 2 * (m : ℝ) * P.coeff m := by
    cases m with
    | zero => simp [coeffOrZero]
    | succ r =>
      have h1 : coeffOrZero R (r + 1) 1 = R.coeff r := by simp [coeffOrZero]
      have h2 : coeffOrZero P (r + 1) 1 = P.coeff r := by simp [coeffOrZero]
      rw [h1, h2]; dsimp only [R]; rw [sub_eq_add_neg, ← C_neg, coeff_comp_X_add_C_sub_one hP (-2)]
      push_cast; ring
  have hRm2 : coeffOrZero R m 2 =
      coeffOrZero P m 2 - 2 * ((m : ℝ) - 1) * coeffOrZero P m 1 +
        2 * (m : ℝ) * ((m : ℝ) - 1) * P.coeff m := by
    cases m with
    | zero => simp [coeffOrZero]
    | succ r =>
      cases r with
      | zero => simp [coeffOrZero]
      | succ s =>
        have h1 : coeffOrZero R (s + 1 + 1) 2 = R.coeff s := by simp [coeffOrZero]
        have h2 : coeffOrZero P (s + 1 + 1) 2 = P.coeff s := by simp [coeffOrZero]
        have h3 : coeffOrZero P (s + 1 + 1) 1 = P.coeff (s + 1) := by simp [coeffOrZero]
        rw [h1, h2, h3]; dsimp only [R]
        rw [sub_eq_add_neg, ← C_neg, coeff_comp_X_add_C_sub_two hP (-2)]
        push_cast; ring
  refine ⟨hc3.trans hRm, ?_, ?_⟩
  · rw [hc2, hRm1, hRm]; ring
  · rw [hc1, hRm2, hRm1, hRm]; ring

private lemma natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le {ν : ℝ} {P : ℝ[X]} {m : ℕ}
    (hP : P.natDegree ≤ m) :
    (pearsonTwoStepPoly ν * P.comp (X - C 2)).natDegree ≤ m + 3 := by
  rw [sub_eq_add_neg, ← C_neg]
  calc (pearsonTwoStepPoly ν * P.comp (X + C (-2))).natDegree
      ≤ (pearsonTwoStepPoly ν).natDegree + (P.comp (X + C (-2))).natDegree := natDegree_mul_le
    _ ≤ 3 + m := add_le_add (natDegree_pearsonTwoStepPoly_le ν)
        ((natDegree_comp_X_add_C_le _ (-2)).trans hP)
    _ = m + 3 := by omega

private lemma tsum_pearsonTwoStepPoly_mul_eval_eq_discreteInner (ν t lam : ℝ) (n m : ℕ) :
    (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
      (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) =
    discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
      (pearsonTwoStepPoly ν * (macdonaldOrthoPoly ν t lam m).comp (X - C 2)) := by
  rw [discreteInner_def]
  exact tsum_congr fun k ↦ by
    simp only [eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_X, eval_C]; ring

private lemma tsum_pearsonTwoStepPoly_mul_deriv_eq_discreteInner {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n m : ℕ) :
    (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2)) t *
      macdonaldWeight ν t lam k) =
    discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
      (pearsonTwoStepPoly ν * (timeDerivPoly ν t lam m).comp (X - C 2)) := by
  rw [discreteInner_def]
  exact tsum_congr fun k ↦ by
    simp only [eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_X, eval_C,
      eval_timeDerivPoly hν ht hlam0 hlam1]
    ring

private lemma coeff_pearsonTwoStepPoly_mul_macdonaldOrthoPoly_comp_sub_two
    {ν s lam : ℝ} (hν : -1 < ν) (hs : 0 ≤ s) (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : ℕ) :
    (pearsonTwoStepPoly ν * (macdonaldOrthoPoly ν s lam m).comp (X - C 2)).coeff (m + 3) =
      macdonaldLeadCoeff ν s lam m ∧
    (pearsonTwoStepPoly ν * (macdonaldOrthoPoly ν s lam m).comp (X - C 2)).coeff (m + 2) =
      (ν - 2 * (m : ℝ) - 1) * macdonaldLeadCoeff ν s lam m + macdonaldSubleadCoeff ν s lam m ∧
    (pearsonTwoStepPoly ν * (macdonaldOrthoPoly ν s lam m).comp (X - C 2)).coeff (m + 1) =
      (2 * (m : ℝ) ^ 2 - ν * (2 * (m : ℝ) + 1)) * macdonaldLeadCoeff ν s lam m +
        (ν - 2 * (m : ℝ) + 1) * macdonaldSubleadCoeff ν s lam m +
        macdonaldSubsubleadCoeff ν s lam m := by
  have hP_deg : (macdonaldOrthoPoly ν s lam m).natDegree ≤ m :=
    (natDegree_macdonaldOrthoPoly hν hs hlam0 hlam1 m).le
  obtain ⟨hc3, hc2, hc1⟩ := coeff_pearsonTwoStepPoly_mul_comp_sub_two (ν := ν) hP_deg
  have hm_lead : (macdonaldOrthoPoly ν s lam m).coeff m = macdonaldLeadCoeff ν s lam m := by
    rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
  have hm_sub : coeffOrZero (macdonaldOrthoPoly ν s lam m) m 1 =
      macdonaldSubleadCoeff ν s lam m := by
    cases m with
    | zero => simp [coeffOrZero, macdonaldSubleadCoeff_def]
    | succ r =>
      have h1 : coeffOrZero (macdonaldOrthoPoly ν s lam (r + 1)) (r + 1) 1 =
          (macdonaldOrthoPoly ν s lam (r + 1)).coeff r := by simp [coeffOrZero]
      rw [h1, macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, macdonaldOrthoPoly_def]
  have hm_subsub : coeffOrZero (macdonaldOrthoPoly ν s lam m) m 2 =
      macdonaldSubsubleadCoeff ν s lam m := by
    cases m with
    | zero => simp [coeffOrZero, macdonaldSubsubleadCoeff_def]
    | succ r =>
      cases r with
      | zero => simp [coeffOrZero, macdonaldSubsubleadCoeff_def]
      | succ u =>
        have h2 : coeffOrZero (macdonaldOrthoPoly ν s lam (u + 1 + 1)) (u + 1 + 1) 2 =
            (macdonaldOrthoPoly ν s lam (u + 1 + 1)).coeff u := by simp [coeffOrZero]
        rw [h2, macdonaldSubsubleadCoeff_def, discreteSubsubleadCoeff_add_two,
          macdonaldOrthoPoly_def]
  rw [hm_lead] at hc3
  rw [hm_lead, hm_sub] at hc2
  rw [hm_lead, hm_sub, hm_subsub] at hc1
  exact ⟨hc3, hc2, hc1⟩

/-- Pearson-and-time-derivative decomposition `Eq. (2.35)` for `twoStepShiftCoeff ν t lam n j`. -/
theorem twoStepShiftCoeff_eq_pearson_deriv {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n j : ℕ) :
    twoStepShiftCoeff ν t lam n j =
      (1 / (t * lam ^ 2)) * ∑' k : ℕ,
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k +
      (1 / (t * lam ^ 2)) * deriv (fun s ↦ ∑' k : ℕ,
        (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k) t -
      (1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k -
      (1 / (t * lam ^ 2)) * ∑' k : ℕ,
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2)) t *
          macdonaldWeight ν t lam k := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  let R : ℝ → ℝ[X] := fun s ↦
    macdonaldOrthoPoly ν s lam n * pearsonTwoStepPoly ν *
      (macdonaldOrthoPoly ν s lam j).comp (X - C 2)
  let R' : ℝ[X] :=
    timeDerivPoly ν t lam n * pearsonTwoStepPoly ν * (macdonaldOrthoPoly ν t lam j).comp (X - C 2) +
    macdonaldOrthoPoly ν t lam n * pearsonTwoStepPoly ν * (timeDerivPoly ν t lam j).comp (X - C 2)
  have hR_deg : ∀ s : ℝ, (R s).natDegree ≤ n + 3 + j := fun s ↦ by
    calc (R s).natDegree
        ≤ (macdonaldOrthoPoly ν s lam n * pearsonTwoStepPoly ν).natDegree +
            ((macdonaldOrthoPoly ν s lam j).comp (X - C 2)).natDegree := natDegree_mul_le
      _ ≤ ((macdonaldOrthoPoly ν s lam n).natDegree + (pearsonTwoStepPoly ν).natDegree) +
            (macdonaldOrthoPoly ν s lam j).natDegree := by
          refine add_le_add natDegree_mul_le ?_
          rw [sub_eq_add_neg, ← C_neg]; exact natDegree_comp_X_add_C_le _ (-2)
      _ ≤ (n + 3) + j := by
          rw [macdonaldOrthoPoly_def, macdonaldOrthoPoly_def]
          exact add_le_add
            (add_le_add (natDegree_discreteOrthoPoly_le _ n) (natDegree_pearsonTwoStepPoly_le ν))
            (natDegree_discreteOrthoPoly_le _ j)
  have hR_cd : ∀ i ≤ n + 3 + j, ContDiffAt ℝ 1 (fun s ↦ (R s).coeff i) t := fun i _ ↦
    contDiffAt_coeff_mul_time (fun m ↦ contDiffAt_coeff_mul_time
      (fun r ↦ contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n r)
      (fun _ ↦ contDiffAt_const) m) (fun r ↦ by
        rw [sub_eq_add_neg, ← C_neg]
        exact contDiffAt_coeff_comp_X_add_C_time
          (Eventually.of_forall fun s ↦ by
            rw [macdonaldOrthoPoly_def]; exact natDegree_discreteOrthoPoly_le _ j)
          (fun l _ ↦ contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 j l) (-2) r) i
  have hR_deriv : ∀ k : ℕ, deriv (fun s ↦ (R s).eval (k : ℝ)) t = R'.eval (k : ℝ) := fun k ↦ by
    have hd1 := (hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)).mul_const
      ((pearsonTwoStepPoly ν).eval (k : ℝ))
    have hd2 := hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 j ((k : ℝ) - 2)
    have hd12 : HasDerivAt (fun s ↦ (R s).eval (k : ℝ)) _ t :=
      (hd1.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [R, Pi.mul_apply, eval_mul, eval_comp, eval_sub, eval_X, eval_C])
    rw [hd12.deriv,
      ← (hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)).deriv,
      ← (hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 j ((k : ℝ) - 2)).deriv]
    simp only [R', eval_add, eval_mul, eval_comp, eval_sub, eval_X, eval_C,
      eval_timeDerivPoly hν ht hlam0 hlam1]
  have hderiv := deriv_tsum_eval_mul_macdonaldWeight hν ht hlam0 hlam1 R' hR_deg hR_cd hR_deriv
  have htsum_R : (fun s ↦ ∑' k : ℕ, (R s).eval (k : ℝ) * macdonaldWeight ν s lam k) =
      fun s ↦ ∑' k : ℕ, (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k :=
    funext fun s ↦ tsum_congr fun k ↦ by
      simp only [R, eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_X, eval_C]
  rw [htsum_R] at hderiv
  have h1 : Summable (fun k : ℕ ↦
      (timeDerivPoly ν t lam n * pearsonTwoStepPoly ν *
        ((macdonaldOrthoPoly ν t lam j).comp (X - C 2))).eval (k : ℝ) *
        macdonaldWeight ν t lam k) := summable_eval_mul_weight hw _
  have h2 : Summable (fun k : ℕ ↦
      (macdonaldOrthoPoly ν t lam n * pearsonTwoStepPoly ν *
        ((timeDerivPoly ν t lam j).comp (X - C 2))).eval (k : ℝ) *
        macdonaldWeight ν t lam k) := summable_eval_mul_weight hw _
  have hterm_R' : ∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k =
      (∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) +
      (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2)) t *
        macdonaldWeight ν t lam k) := by
    have heq : (fun k : ℕ ↦ R'.eval (k : ℝ) * macdonaldWeight ν t lam k) =
        fun k : ℕ ↦
          ((timeDerivPoly ν t lam n * pearsonTwoStepPoly ν *
              ((macdonaldOrthoPoly ν t lam j).comp (X - C 2))).eval (k : ℝ) *
            macdonaldWeight ν t lam k) +
          ((macdonaldOrthoPoly ν t lam n * pearsonTwoStepPoly ν *
              ((timeDerivPoly ν t lam j).comp (X - C 2))).eval (k : ℝ) *
            macdonaldWeight ν t lam k) :=
      funext fun k ↦ by simp only [R', eval_add]; ring
    rw [heq, h1.tsum_add h2]
    congr 1 <;> exact tsum_congr fun k ↦ by
      simp only [eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_X, eval_C,
        eval_timeDerivPoly hν ht hlam0 hlam1]
  have hsumm_w : Summable (fun k : ℕ ↦
      (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_eval_mul_weight hw
        (((macdonaldOrthoPoly ν t lam n).comp (X + 1)) * (X * (X + 1 + C ν)) *
          ((macdonaldOrthoPoly ν t lam j).comp (X - 1)))).norm.mul_left lam).of_norm_bounded
      fun r ↦ ?_
    rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
    have hR_val : (R t).eval ((r + 1 : ℕ) : ℝ) = ((r : ℝ) + 1) *
        (((macdonaldOrthoPoly ν t lam n).comp (X + 1)) * (X * (X + 1 + C ν)) *
          ((macdonaldOrthoPoly ν t lam j).comp (X - 1))).eval (r : ℝ) := by
      simp only [R, eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_add,
        eval_one, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
      rw [show (r : ℝ) + 1 - 2 = (r : ℝ) - 1 by ring]; ring
    have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
    have hprod : (R t).eval ((r + 1 : ℕ) : ℝ) *
        (-(lam / ((r + 1 : ℕ) : ℝ)) * macdonaldWeight ν t lam r) =
        -lam * ((((macdonaldOrthoPoly ν t lam n).comp (X + 1)) * (X * (X + 1 + C ν)) *
          ((macdonaldOrthoPoly ν t lam j).comp (X - 1))).eval (r : ℝ) *
          macdonaldWeight ν t lam r) := by
      rw [hR_val, Nat.cast_add, Nat.cast_one]
      field_simp [hr1_ne]
    have hr_sub : r.succ - 1 = r := rfl
    rw [Nat.succ_eq_add_one, hr_sub, hprod, norm_mul, norm_neg, Real.norm_of_nonneg hlam0.le]
  have hsumm_q : Summable (fun k : ℕ ↦
      (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) *
        (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) := by
    refine (summable_eval_mul_weight hw
      (macdonaldOrthoPoly ν t lam n * (X * (X - 1)) *
        ((macdonaldOrthoPoly ν t lam j).comp (X - C 2)))).congr fun k ↦ ?_
    simp only [eval_mul, eval_X, eval_sub, eval_one, eval_comp, eval_C]
  have hcomb : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) *
        (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) +
      (∑' k : ℕ, (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) =
      (t * lam ^ 2) * twoStepShiftCoeff ν t lam n j := by
    rw [← hsumm_q.tsum_add hsumm_w, (hsumm_q.add hsumm_w).tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr (hsumm_q.add hsumm_w)).tsum_eq_zero_add,
      twoStepShiftCoeff_def, ← tsum_mul_left]
    have h0 : (macdonaldOrthoPoly ν t lam n).eval (0 : ℝ) * ((0 : ℝ) * ((0 : ℝ) - 1)) *
        (macdonaldOrthoPoly ν t lam j).eval ((0 : ℝ) - 2) * macdonaldWeight ν t lam 0 +
        (R t).eval (0 : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam 0) t = 0 := by
      simp [R, eval_pearsonTwoStepPoly]
    have h1_term : (macdonaldOrthoPoly ν t lam n).eval ((1 : ℕ) : ℝ) *
        (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1)) *
        (macdonaldOrthoPoly ν t lam j).eval (((1 : ℕ) : ℝ) - 2) * macdonaldWeight ν t lam 1 +
        (R t).eval ((1 : ℕ) : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam 1) t = 0 := by
      simp [R, eval_pearsonTwoStepPoly]
    rw [Nat.cast_zero, h0, h1_term, zero_add, zero_add]
    refine tsum_congr fun r ↦ ?_
    rw [deriv_macdonaldWeight_time ν lam ht (by omega : 1 ≤ r + 1 + 1)]
    have hp := macdonaldWeight_pearson ν lam ht (by omega : 2 ≤ r + 1 + 1)
    have hsub1 : r + 1 + 1 - 1 = r + 1 := rfl
    have hsub2 : r + 1 + 1 - 2 = r := rfl
    rw [hsub1, hsub2] at hp
    push_cast at hp
    simp only [R, eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_X, eval_C]
    push_cast
    have hr2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
    have heval_eq : ((r : ℝ) + 1 + 1 - 2) = (r : ℝ) := by ring
    rw [heval_eq]
    have hp' : ((r : ℝ) + 2) * ((r : ℝ) + 1) * macdonaldWeight ν t lam (r + 1 + 1) -
        ((r : ℝ) + 1) * ((r : ℝ) + 2 + ν) * lam * macdonaldWeight ν t lam (r + 1) -
        t * lam ^ 2 * macdonaldWeight ν t lam r = 0 := by
      convert hp using 1; ring
    field_simp [hr2]
    rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring]
    linear_combination (macdonaldOrthoPoly ν t lam n).eval ((r : ℝ) + 2) *
      (macdonaldOrthoPoly ν t lam j).eval (r : ℝ) * hp'
  rw [hderiv, hterm_R']
  have ht_ne : t ≠ 0 := ht.ne'
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  calc twoStepShiftCoeff ν t lam n j
      = ((t * lam ^ 2) * twoStepShiftCoeff ν t lam n j) / (t * lam ^ 2) := by
          field_simp [ht_ne, hlam_ne]
    _ = ((∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) +
          ∑' k : ℕ, (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) /
          (t * lam ^ 2) := by rw [hcomb]
    _ = _ := by field_simp [ht_ne, hlam_ne]; ring

/-- Lower-diagonal two-step formula `Eq. (2.36)` for `twoStepShiftCoeff ν t lam n j` when
`j + 3 < n`. -/
theorem twoStepShiftCoeff_eq_tsum_deriv {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j + 3 < n) :
    twoStepShiftCoeff ν t lam n j =
      -(1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k := by
  rw [twoStepShiftCoeff_eq_pearson_deriv hν ht hlam0 hlam1 n j]
  have hwt := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  have h1 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) *
      (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k = 0 := by
    have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1)) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) =
        discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
          (X * (X - 1) * (macdonaldOrthoPoly ν t lam j).comp (X - C 2)) := by
      rw [discreteInner_def]
      exact tsum_congr fun k ↦ by
        simp only [eval_mul, eval_X, eval_sub, eval_one, eval_comp, eval_C]; ring
    rw [heq, macdonaldOrthoPoly_def]
    refine discreteInner_discreteOrthoPoly_of_natDegree_lt hwt ?_
    have hdeg_j : ((macdonaldOrthoPoly ν t lam j).comp (X - C 2)).natDegree ≤ j := by
      rw [sub_eq_add_neg, ← C_neg, macdonaldOrthoPoly_def]
      exact (natDegree_comp_X_add_C_le _ (-2)).trans (natDegree_discreteOrthoPoly_le _ j)
    calc (X * (X - 1) * (macdonaldOrthoPoly ν t lam j).comp (X - C 2)).natDegree
        ≤ (X * (X - 1) : ℝ[X]).natDegree +
            ((macdonaldOrthoPoly ν t lam j).comp (X - C 2)).natDegree := natDegree_mul_le
      _ ≤ ((X : ℝ[X]).natDegree + (X - 1 : ℝ[X]).natDegree) + j :=
          add_le_add natDegree_mul_le hdeg_j
      _ ≤ (1 + 1) + j := by
          rw [natDegree_X, sub_eq_add_neg, ← C_1, ← C_neg, natDegree_X_add_C]
      _ < n := by omega
  have h2 : deriv (fun s ↦ ∑' k : ℕ,
      (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k) t = 0 := by
    have hev : (fun s ↦ ∑' k : ℕ,
        (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      have hws := isAdmissibleDiscreteWeight_macdonaldWeight hν hs.le hlam0 hlam1
      rw [tsum_pearsonTwoStepPoly_mul_eval_eq_discreteInner, macdonaldOrthoPoly_def]
      exact discreteInner_discreteOrthoPoly_of_natDegree_lt hws
        ((natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le
          (natDegree_macdonaldOrthoPoly hν hs.le hlam0 hlam1 j).le).trans_lt (by omega))
    rw [hev.deriv_eq, deriv_const]
  have h3 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 2)) t *
      macdonaldWeight ν t lam k = 0 := by
    rw [tsum_pearsonTwoStepPoly_mul_deriv_eq_discreteInner hν ht hlam0 hlam1,
      macdonaldOrthoPoly_def]
    exact discreteInner_discreteOrthoPoly_of_natDegree_lt hwt
      ((natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le
        (natDegree_timeDerivPoly_le ν t lam j)).trans_lt (by omega))
  rw [h1, h2, h3]; ring

/-- Third-subdiagonal two-step coefficient `Eq. (2.37)` (`3 ≤ n`). -/
theorem twoStepShiftCoeff_sub_three {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 3 ≤ n) :
    twoStepShiftCoeff ν t lam n (n - 3) =
      -(1 / (t * lam ^ 2)) *
        ((macdonaldLeadCoeff ν t lam (n - 3) / (macdonaldLeadCoeff ν t lam n) ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t +
          ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
            (macdonaldOrthoPoly ν t lam (n - 3)).eval ((k : ℝ) - 2) *
            macdonaldWeight ν t lam k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel, twoStepShiftCoeff_eq_pearson_deriv hν ht hlam0 hlam1 (m + 3) m]
  have hwt := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  have h1 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 3)).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1)) *
      (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k = 0 := by
    have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 3)).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1)) *
          (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) =
        discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam (m + 3))
          (X * (X - 1) * (macdonaldOrthoPoly ν t lam m).comp (X - C 2)) := by
      rw [discreteInner_def]
      exact tsum_congr fun k ↦ by
        simp only [eval_mul, eval_X, eval_sub, eval_one, eval_comp, eval_C]; ring
    rw [heq, macdonaldOrthoPoly_def]
    refine discreteInner_discreteOrthoPoly_of_natDegree_lt hwt ?_
    have hdeg_m : ((macdonaldOrthoPoly ν t lam m).comp (X - C 2)).natDegree ≤ m := by
      rw [sub_eq_add_neg, ← C_neg, macdonaldOrthoPoly_def]
      exact (natDegree_comp_X_add_C_le _ (-2)).trans (natDegree_discreteOrthoPoly_le _ m)
    calc (X * (X - 1) * (macdonaldOrthoPoly ν t lam m).comp (X - C 2)).natDegree
        ≤ (X * (X - 1) : ℝ[X]).natDegree +
            ((macdonaldOrthoPoly ν t lam m).comp (X - C 2)).natDegree := natDegree_mul_le
      _ ≤ ((X : ℝ[X]).natDegree + (X - 1 : ℝ[X]).natDegree) + m :=
          add_le_add natDegree_mul_le hdeg_m
      _ ≤ (1 + 1) + m := by
          rw [natDegree_X, sub_eq_add_neg, ← C_1, ← C_neg, natDegree_X_add_C]
      _ < m + 3 := by omega
  have hev : (fun s ↦ ∑' k : ℕ,
      (macdonaldOrthoPoly ν s lam (m + 3)).eval (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
      fun s ↦ macdonaldLeadCoeff ν s lam m / macdonaldLeadCoeff ν s lam (m + 3) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hQ_deg := natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le (ν := ν)
      (natDegree_macdonaldOrthoPoly hν hs.le hlam0 hlam1 m).le
    obtain ⟨hc3, _, _⟩ :=
      coeff_pearsonTwoStepPoly_mul_macdonaldOrthoPoly_comp_sub_two hν hs.le hlam0 hlam1 m
    have hc4 : (pearsonTwoStepPoly ν *
        (macdonaldOrthoPoly ν s lam m).comp (X - C 2)).coeff (m + 4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hc5 : (pearsonTwoStepPoly ν *
        (macdonaldOrthoPoly ν s lam m).comp (X - C 2)).coeff (m + 5) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [tsum_pearsonTwoStepPoly_mul_eval_eq_discreteInner,
      discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν hs.le hlam0 hlam1 (m + 3)
        (hQ_deg.trans (by omega)), hc3, hc4, hc5]
    ring
  have hda_m := (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt
  have hda_n := (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 3)).hasDerivAt
  have ha_n_ne := (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 3)).ne'
  have hd_quot := ((hda_m.div hda_n ha_n_ne).congr_of_eventuallyEq hev).deriv
  have h3 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 3)).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2)) t *
      macdonaldWeight ν t lam k =
      (1 / macdonaldLeadCoeff ν t lam (m + 3)) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t := by
    have hT_deg := natDegree_timeDerivPoly_le ν t lam m
    have hQ_deg := natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le (ν := ν) hT_deg
    rw [tsum_pearsonTwoStepPoly_mul_deriv_eq_discreteInner hν ht hlam0 hlam1,
      discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht.le hlam0 hlam1 (m + 3)
        (hQ_deg.trans (by omega))]
    obtain ⟨hc3, _, _⟩ := coeff_pearsonTwoStepPoly_mul_comp_sub_two (ν := ν) hT_deg
    have hc4 : (pearsonTwoStepPoly ν *
        (timeDerivPoly ν t lam m).comp (X - C 2)).coeff (m + 4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hc5 : (pearsonTwoStepPoly ν *
        (timeDerivPoly ν t lam m).comp (X - C 2)).coeff (m + 5) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc3, hc4, hc5, coeff_timeDerivPoly_self]; ring
  rw [h1, hd_quot, h3]
  field_simp [ht.ne', hlam0.ne', ha_n_ne]; ring

/-- Repaired second-subdiagonal two-step coefficient `Eq. (2.38)` (`2 ≤ n`, correcting
`ν + 2n - 5` to `ν - 2n + 3`). -/
theorem twoStepShiftCoeff_sub_two {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) :
    twoStepShiftCoeff ν t lam n (n - 2) =
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
          ((ν - 2 * (n : ℝ) + 3) * macdonaldLeadCoeff ν t lam (n - 2) +
            macdonaldSubleadCoeff ν t lam (n - 2)) *
            (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
          macdonaldLeadCoeff ν t lam (n - 2) *
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
              (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t -
          ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) *
            macdonaldWeight ν t lam k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, twoStepShiftCoeff_eq_pearson_deriv hν ht hlam0 hlam1 (m + 2) m]
  have hwt := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  have h1 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 2)).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1)) *
      (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k =
      macdonaldLeadCoeff ν t lam m / macdonaldLeadCoeff ν t lam (m + 2) := by
    let Q : ℝ[X] := X * (X - 1) * (macdonaldOrthoPoly ν t lam m).comp (X - C 2)
    have hP_deg : (macdonaldOrthoPoly ν t lam m).natDegree ≤ m := by
      rw [macdonaldOrthoPoly_def]; exact natDegree_discreteOrthoPoly_le _ m
    have hQ_deg : Q.natDegree ≤ m + 2 := by
      calc Q.natDegree
          ≤ (X * (X - 1) : ℝ[X]).natDegree +
              ((macdonaldOrthoPoly ν t lam m).comp (X - C 2)).natDegree := natDegree_mul_le
        _ ≤ ((X : ℝ[X]).natDegree + (X - 1 : ℝ[X]).natDegree) + m := by
            refine add_le_add natDegree_mul_le ?_
            rw [sub_eq_add_neg, ← C_neg]
            exact (natDegree_comp_X_add_C_le _ (-2)).trans hP_deg
        _ ≤ (1 + 1) + m := by
            rw [natDegree_X, sub_eq_add_neg, ← C_1, ← C_neg, natDegree_X_add_C]
        _ = m + 2 := by omega
    have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 2)).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1)) *
          (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) =
        discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam (m + 2)) Q := by
      rw [discreteInner_def]
      exact tsum_congr fun k ↦ by
        simp only [Q, eval_mul, eval_X, eval_sub, eval_one, eval_comp, eval_C]; ring
    rw [heq, discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht.le hlam0 hlam1 (m + 2)
      (hQ_deg.trans (by omega))]
    have hc2 : Q.coeff (m + 2) = macdonaldLeadCoeff ν t lam m := by
      have hX2 : (X * (X - 1) : ℝ[X]) = X ^ 2 - X := by ring
      dsimp only [Q]; rw [hX2, sub_mul, coeff_sub, coeff_X_pow_mul, coeff_X_mul]
      have h0 : ((macdonaldOrthoPoly ν t lam m).comp (X - C 2)).coeff (m + 1) = 0 := by
        refine coeff_eq_zero_of_natDegree_lt ?_
        rw [sub_eq_add_neg, ← C_neg]
        exact (natDegree_comp_X_add_C_le _ (-2)).trans_lt (by omega)
      rw [h0, sub_zero, sub_eq_add_neg, ← C_neg, coeff_comp_X_add_C_self hP_deg (-2),
        macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
    have hc3 : Q.coeff (m + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hc4 : Q.coeff (m + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc2, hc3, hc4]; ring
  let F : ℝ → ℝ := fun s ↦
    macdonaldSubleadCoeff ν s lam (m + 3) /
      (macdonaldLeadCoeff ν s lam (m + 3) * macdonaldLeadCoeff ν s lam (m + 2))
  let H : ℝ → ℝ := fun s ↦
    (ν - 2 * (m : ℝ) - 1) * macdonaldLeadCoeff ν s lam m + macdonaldSubleadCoeff ν s lam m
  have hev : (fun s ↦ ∑' k : ℕ,
      (macdonaldOrthoPoly ν s lam (m + 2)).eval (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
      fun s ↦ H s / macdonaldLeadCoeff ν s lam (m + 2) - F s * macdonaldLeadCoeff ν s lam m := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hQ_deg := natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le (ν := ν)
      (natDegree_macdonaldOrthoPoly hν hs.le hlam0 hlam1 m).le
    obtain ⟨hc3, hc2, _⟩ :=
      coeff_pearsonTwoStepPoly_mul_macdonaldOrthoPoly_comp_sub_two hν hs.le hlam0 hlam1 m
    have hc4 : (pearsonTwoStepPoly ν *
        (macdonaldOrthoPoly ν s lam m).comp (X - C 2)).coeff (m + 4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [tsum_pearsonTwoStepPoly_mul_eval_eq_discreteInner,
      discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν hs.le hlam0 hlam1 (m + 2)
        (hQ_deg.trans (by omega)), hc2, hc3, hc4]
    dsimp only [F, H]; ring
  have hH_diff : HasDerivAt H
      ((ν - 2 * (m : ℝ) - 1) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t +
        deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t) t :=
    (((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt.const_mul
      (ν - 2 * (m : ℝ) - 1)).add
      (differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt)
  have hF_diff : DifferentiableAt ℝ F t :=
    (differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 (m + 3)).div
      ((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 3)).mul
        (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 2)))
      (mul_ne_zero (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 3)).ne'
        (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 2)).ne')
  have ha_n_ne := (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 2)).ne'
  have hd_raw := ((hH_diff.div
    (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 2)).hasDerivAt ha_n_ne).sub
    (hF_diff.hasDerivAt.mul
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt))
  have hd_total := (hd_raw.congr_of_eventuallyEq hev).deriv
  have h3 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 2)).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2)) t *
      macdonaldWeight ν t lam k =
      ((ν - 2 * (m : ℝ) - 1) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t +
          deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t) /
        macdonaldLeadCoeff ν t lam (m + 2) -
      F t * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t := by
    have hT_deg := natDegree_timeDerivPoly_le ν t lam m
    have hQ_deg := natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le (ν := ν) hT_deg
    rw [tsum_pearsonTwoStepPoly_mul_deriv_eq_discreteInner hν ht hlam0 hlam1,
      discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht.le hlam0 hlam1 (m + 2)
        (hQ_deg.trans (by omega))]
    obtain ⟨hc3, hc2, _⟩ := coeff_pearsonTwoStepPoly_mul_comp_sub_two (ν := ν) hT_deg
    have hc4 : (pearsonTwoStepPoly ν *
        (timeDerivPoly ν t lam m).comp (X - C 2)).coeff (m + 4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc2, hc3, hc4, coeff_timeDerivPoly_self]
    have hT_sub : coeffOrZero (timeDerivPoly ν t lam m) m 1 =
        deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t := by
      cases m with
      | zero => simp [coeffOrZero, macdonaldSubleadCoeff_def]
      | succ r => simpa [coeffOrZero] using coeff_timeDerivPoly_sub_one ν t lam (Nat.succ_pos r)
    rw [hT_sub]
    dsimp only [F]; ring
  rw [h1, hd_total, h3]
  dsimp only [F, H]
  push_cast
  field_simp [ht.ne', hlam0.ne', ha_n_ne]; ring

/-- Repaired first-subdiagonal series identity `Eq. (2.41)` (`1 ≤ n`, correcting the
`(1 / a_n^2) ∂_t a_n` polynomial multiplier). -/
theorem twoStepShiftCoeff_sub_one_series {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    twoStepShiftCoeff ν t lam n (n - 1) =
      (1 / (t * lam ^ 2)) *
        (macdonaldRecA ν t lam n *
            (macdonaldRecB ν t lam n + macdonaldRecB ν t lam (n - 1) + 1 - 2 * (n : ℝ)) +
          macdonaldLeadCoeff ν t lam (n - 1) *
            deriv (fun s ↦
              macdonaldSubleadCoeff ν s lam (n + 2) * macdonaldSubleadCoeff ν s lam (n + 1) /
                (macdonaldLeadCoeff ν s lam (n + 2) * macdonaldLeadCoeff ν s lam (n + 1) *
                  macdonaldLeadCoeff ν s lam n) -
              macdonaldSubsubleadCoeff ν s lam (n + 2) /
                (macdonaldLeadCoeff ν s lam (n + 2) * macdonaldLeadCoeff ν s lam n)) t -
          (macdonaldSubleadCoeff ν t lam (n - 1) +
              (ν + 1 - 2 * (n : ℝ)) * macdonaldLeadCoeff ν t lam (n - 1)) *
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
              (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t -
          ((2 * ((n : ℝ) - 1) ^ 2 - ν * (2 * (n : ℝ) - 1)) *
              macdonaldLeadCoeff ν t lam (n - 1) +
            (ν - 2 * (n : ℝ) + 3) * macdonaldSubleadCoeff ν t lam (n - 1) +
            macdonaldSubsubleadCoeff ν t lam (n - 1)) *
            (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
          ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2) *
            macdonaldWeight ν t lam k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, twoStepShiftCoeff_eq_pearson_deriv hν ht hlam0 hlam1 (m + 1) m]
  have hwt := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  have h1 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 1)).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1)) *
      (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k =
      macdonaldRecA ν t lam (m + 1) *
        (macdonaldRecB ν t lam (m + 1) + macdonaldRecB ν t lam m + 1 - 2 * ((m + 1 : ℕ) : ℝ)) := by
    let Q : ℝ[X] := X * (X - 1) * (macdonaldOrthoPoly ν t lam m).comp (X - C 2)
    have hP_deg : (macdonaldOrthoPoly ν t lam m).natDegree ≤ m := by
      rw [macdonaldOrthoPoly_def]; exact natDegree_discreteOrthoPoly_le _ m
    have hQ_deg : Q.natDegree ≤ m + 2 := by
      calc Q.natDegree
          ≤ (X * (X - 1) : ℝ[X]).natDegree +
              ((macdonaldOrthoPoly ν t lam m).comp (X - C 2)).natDegree := natDegree_mul_le
        _ ≤ ((X : ℝ[X]).natDegree + (X - 1 : ℝ[X]).natDegree) + m := by
            refine add_le_add natDegree_mul_le ?_
            rw [sub_eq_add_neg, ← C_neg]
            exact (natDegree_comp_X_add_C_le _ (-2)).trans hP_deg
        _ ≤ (1 + 1) + m := by
            rw [natDegree_X, sub_eq_add_neg, ← C_1, ← C_neg, natDegree_X_add_C]
        _ = m + 2 := by omega
    have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 1)).eval (k : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1)) *
          (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) =
        discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam (m + 1)) Q := by
      rw [discreteInner_def]
      exact tsum_congr fun k ↦ by
        simp only [Q, eval_mul, eval_X, eval_sub, eval_one, eval_comp, eval_C]; ring
    rw [heq, discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht.le hlam0 hlam1 (m + 1)
      (hQ_deg.trans (by omega))]
    have hX2 : (X * (X - 1) : ℝ[X]) = X ^ 2 - X := by ring
    have hc2 : Q.coeff (m + 2) = macdonaldLeadCoeff ν t lam m := by
      dsimp only [Q]; rw [hX2, sub_mul, coeff_sub, coeff_X_pow_mul, coeff_X_mul]
      have h0 : ((macdonaldOrthoPoly ν t lam m).comp (X - C 2)).coeff (m + 1) = 0 := by
        refine coeff_eq_zero_of_natDegree_lt ?_
        rw [sub_eq_add_neg, ← C_neg]
        exact (natDegree_comp_X_add_C_le _ (-2)).trans_lt (by omega)
      rw [h0, sub_zero, sub_eq_add_neg, ← C_neg, coeff_comp_X_add_C_self hP_deg (-2),
        macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
    have hc1 : Q.coeff (m + 1) =
        macdonaldSubleadCoeff ν t lam m - (2 * (m : ℝ) + 1) * macdonaldLeadCoeff ν t lam m := by
      dsimp only [Q]; rw [hX2, sub_mul, coeff_sub, coeff_X_mul]
      have hXC : (X - C 2 : ℝ[X]) = X + C (-2) := by rw [sub_eq_add_neg, ← C_neg]
      cases m with
      | zero =>
        have hX2_0 :
            (X ^ 2 * ((macdonaldOrthoPoly ν t lam 0).comp (X - C 2))).coeff (0 + 1) = 0 := by
          rw [sq, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
        rw [hX2_0, hXC, coeff_comp_X_add_C_self hP_deg (-2),
          macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldSubleadCoeff_def,
          discreteSubleadCoeff_zero, macdonaldOrthoPoly_def]
        simp
      | succ r =>
        have hr2 : r + 1 + 1 = r + 2 := rfl
        rw [hr2, hXC, coeff_X_pow_mul,
          coeff_comp_X_add_C_self hP_deg (-2),
          coeff_comp_X_add_C_sub_one hP_deg (-2), macdonaldLeadCoeff_def, discreteLeadCoeff_def,
          macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, macdonaldOrthoPoly_def]
        push_cast; ring
    have hc3 : Q.coeff (m + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc1, hc2, hc3, macdonaldRecA_def, discreteRecA_succ, macdonaldRecB_def, discreteRecB_def,
      macdonaldRecB_def, discreteRecB_def]
    simp only [macdonaldLeadCoeff_def, macdonaldSubleadCoeff_def]
    have ha0 := (discreteLeadCoeff_pos hwt m).ne'
    have ha1 := (discreteLeadCoeff_pos hwt (m + 1)).ne'
    have ha2 := (discreteLeadCoeff_pos hwt (m + 2)).ne'
    push_cast
    field_simp [ha0, ha1, ha2]; ring
  let F2 : ℝ → ℝ := fun s ↦
    macdonaldSubleadCoeff ν s lam (m + 3) * macdonaldSubleadCoeff ν s lam (m + 2) /
      (macdonaldLeadCoeff ν s lam (m + 3) * macdonaldLeadCoeff ν s lam (m + 2) *
        macdonaldLeadCoeff ν s lam (m + 1)) -
    macdonaldSubsubleadCoeff ν s lam (m + 3) /
      (macdonaldLeadCoeff ν s lam (m + 3) * macdonaldLeadCoeff ν s lam (m + 1))
  let F1 : ℝ → ℝ := fun s ↦
    macdonaldSubleadCoeff ν s lam (m + 2) /
      (macdonaldLeadCoeff ν s lam (m + 2) * macdonaldLeadCoeff ν s lam (m + 1))
  let H1 : ℝ → ℝ := fun s ↦
    (ν - 2 * (m : ℝ) - 1) * macdonaldLeadCoeff ν s lam m + macdonaldSubleadCoeff ν s lam m
  let H0 : ℝ → ℝ := fun s ↦
    (2 * (m : ℝ) ^ 2 - ν * (2 * (m : ℝ) + 1)) * macdonaldLeadCoeff ν s lam m +
      (ν - 2 * (m : ℝ) + 1) * macdonaldSubleadCoeff ν s lam m +
      macdonaldSubsubleadCoeff ν s lam m
  have hev : (fun s ↦ ∑' k : ℕ,
      (macdonaldOrthoPoly ν s lam (m + 1)).eval (k : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
      fun s ↦ H0 s / macdonaldLeadCoeff ν s lam (m + 1) -
        F1 s * H1 s + F2 s * macdonaldLeadCoeff ν s lam m := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have hQ_deg := natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le (ν := ν)
      (natDegree_macdonaldOrthoPoly hν hs.le hlam0 hlam1 m).le
    obtain ⟨hc3, hc2, hc1⟩ :=
      coeff_pearsonTwoStepPoly_mul_macdonaldOrthoPoly_comp_sub_two hν hs.le hlam0 hlam1 m
    rw [tsum_pearsonTwoStepPoly_mul_eval_eq_discreteInner,
      discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν hs.le hlam0 hlam1 (m + 1)
        (hQ_deg.trans (by omega)), hc1, hc2, hc3]
  have hH0_diff : HasDerivAt H0
      ((2 * (m : ℝ) ^ 2 - ν * (2 * (m : ℝ) + 1)) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t +
        (ν - 2 * (m : ℝ) + 1) * deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t +
        deriv (fun s ↦ macdonaldSubsubleadCoeff ν s lam m) t) t :=
    ((((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt.const_mul
      (2 * (m : ℝ) ^ 2 - ν * (2 * (m : ℝ) + 1))).add
      ((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt.const_mul
        (ν - 2 * (m : ℝ) + 1))).add
      (differentiableAt_macdonaldSubsubleadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt)
  have hH1_diff : HasDerivAt H1
      ((ν - 2 * (m : ℝ) - 1) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t +
        deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t) t :=
    (((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt.const_mul
      (ν - 2 * (m : ℝ) - 1)).add
      (differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt)
  have ha1_pos := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 1)
  have ha2_pos := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 2)
  have ha3_pos := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 3)
  have hF1_diff : DifferentiableAt ℝ F1 t :=
    (differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 (m + 2)).div
      ((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 2)).mul
        (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 1)))
      (mul_ne_zero ha2_pos.ne' ha1_pos.ne')
  have hF2_diff : DifferentiableAt ℝ F2 t :=
    (((differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 (m + 3)).mul
      (differentiableAt_macdonaldSubleadCoeff_time hν ht hlam0 hlam1 (m + 2))).div
      (((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 3)).mul
        (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 2))).mul
        (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 1)))
      (mul_ne_zero (mul_ne_zero ha3_pos.ne' ha2_pos.ne') ha1_pos.ne')).sub
    ((differentiableAt_macdonaldSubsubleadCoeff_time hν ht hlam0 hlam1 (m + 3)).div
      ((differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 3)).mul
        (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 1)))
      (mul_ne_zero ha3_pos.ne' ha1_pos.ne'))
  have hd_raw := (((hH0_diff.div
    (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 1)).hasDerivAt
    ha1_pos.ne').sub
    (hF1_diff.hasDerivAt.mul hH1_diff)).add
    (hF2_diff.hasDerivAt.mul
      (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt))
  have hd_total := (hd_raw.congr_of_eventuallyEq hev).deriv
  have h3 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 1)).eval (k : ℝ) *
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 2)) t *
      macdonaldWeight ν t lam k =
      ((2 * (m : ℝ) ^ 2 - ν * (2 * (m : ℝ) + 1)) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t +
        (ν - 2 * (m : ℝ) + 1) * deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t +
        deriv (fun s ↦ macdonaldSubsubleadCoeff ν s lam m) t) /
        macdonaldLeadCoeff ν t lam (m + 1) -
      F1 t * ((ν - 2 * (m : ℝ) - 1) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t +
        deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t) +
      F2 t * deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t := by
    have hT_deg := natDegree_timeDerivPoly_le ν t lam m
    have hQ_deg := natDegree_pearsonTwoStepPoly_mul_comp_sub_two_le (ν := ν) hT_deg
    rw [tsum_pearsonTwoStepPoly_mul_deriv_eq_discreteInner hν ht hlam0 hlam1,
      discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht.le hlam0 hlam1 (m + 1)
        (hQ_deg.trans (by omega))]
    obtain ⟨hc3, hc2, hc1⟩ := coeff_pearsonTwoStepPoly_mul_comp_sub_two (ν := ν) hT_deg
    rw [hc1, hc2, hc3, coeff_timeDerivPoly_self]
    have hT_sub : coeffOrZero (timeDerivPoly ν t lam m) m 1 =
        deriv (fun s ↦ macdonaldSubleadCoeff ν s lam m) t := by
      cases m with
      | zero => simp [coeffOrZero, macdonaldSubleadCoeff_def]
      | succ r => simpa [coeffOrZero] using coeff_timeDerivPoly_sub_one ν t lam (Nat.succ_pos r)
    have hT_subsub : coeffOrZero (timeDerivPoly ν t lam m) m 2 =
        deriv (fun s ↦ macdonaldSubsubleadCoeff ν s lam m) t := by
      cases m with
      | zero => simp [coeffOrZero, macdonaldSubsubleadCoeff_def]
      | succ r =>
        cases r with
        | zero => simp [coeffOrZero, macdonaldSubsubleadCoeff_def]
        | succ u =>
          have hsub : u + 1 + 1 - 2 = u := by omega
          dsimp only [coeffOrZero]; rw [hsub]
          exact coeff_timeDerivPoly_sub_two ν t lam (by omega)
    rw [hT_sub, hT_subsub]
  rw [h1, hd_total, h3]
  dsimp only [F2, F1, H1, H0]
  have hm2 : m + 1 + 1 = m + 2 := rfl
  have hm3 : m + 1 + 2 = m + 3 := rfl
  rw [hm2, hm3]
  push_cast
  field_simp [ht.ne', hlam0.ne', ha1_pos.ne', ha2_pos.ne', ha3_pos.ne']; ring

/-- Pole-free polynomial form of **Theorem 3** valid for all `x : ℝ` and `3 ≤ n`. -/
theorem eval_macdonaldOrthoPoly_add_two_poleFree {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 2) =
      (macdonaldOrthoPoly ν t lam n).eval x +
      (2 * (n : ℝ) / macdonaldRecA ν t lam n) * (macdonaldOrthoPoly ν t lam (n - 1)).eval x -
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam (n - 3) / (macdonaldLeadCoeff ν t lam n) ^ 2) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t *
        (macdonaldOrthoPoly ν t lam (n - 3)).eval x +
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
          ((ν - 2 * (n : ℝ) + 3) * macdonaldLeadCoeff ν t lam (n - 2) +
            macdonaldSubleadCoeff ν t lam (n - 2)) *
            (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
          macdonaldLeadCoeff ν t lam (n - 2) *
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
              (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t) *
        (macdonaldOrthoPoly ν t lam (n - 2)).eval x -
      (1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k) *
          ∑ j ∈ Finset.range (n - 1),
            (macdonaldOrthoPoly ν t lam j).eval x *
              (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) := by
  have hn_split : n + 1 = (n - 3) + 1 + 1 + 1 + 1 := by omega
  have hn3 : n - 3 + 1 = n - 2 := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  have hn1 : n - 1 + 1 = n := by omega
  have hn0 : n - 3 + 2 = n - 1 := by omega
  have hn0' : n - 3 + 3 = n := by omega
  rw [eval_macdonaldOrthoPoly_add_two_eq_sum hν ht.le hlam0 hlam1 n x, hn_split,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    hn3, hn2, hn1, hn0, hn0',
    twoStepShiftCoeff_self hν ht.le hlam0 hlam1 n, one_mul,
    twoStepShiftCoeff_sub_one_eq hν ht.le hlam0 hlam1 (by omega),
    twoStepShiftCoeff_sub_two hν ht hlam0 hlam1 (by omega),
    twoStepShiftCoeff_sub_three hν ht hlam0 hlam1 hn]
  have hs_single : ∀ r : ℕ, Summable (fun k : ℕ ↦
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν t lam r).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
        (macdonaldOrthoPoly ν t lam r).eval x) := fun r ↦ by
    refine (summable_deriv_eval_mul_eval_weight hν ht hlam0 hlam1 n
      (pearsonTwoStepPoly ν * (macdonaldOrthoPoly ν t lam r).comp (X - C 2) *
        C ((macdonaldOrthoPoly ν t lam r).eval x))).congr fun k ↦ ?_
    simp only [eval_mul, eval_pearsonTwoStepPoly, eval_comp, eval_sub, eval_X, eval_C]; ring
  have hsum_low : ∑ j ∈ Finset.range (n - 3),
      twoStepShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
      -(1 / (t * lam ^ 2)) * ∑' k : ℕ, ∑ j ∈ Finset.range (n - 3),
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
          (macdonaldOrthoPoly ν t lam j).eval x := by
    have h1 : ∑ j ∈ Finset.range (n - 3),
        twoStepShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
        -(1 / (t * lam ^ 2)) * ∑ j ∈ Finset.range (n - 3), ∑' k : ℕ,
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
            (macdonaldOrthoPoly ν t lam j).eval x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j + 3 < n := by have := Finset.mem_range.mp hj; omega
      rw [twoStepShiftCoeff_eq_tsum_deriv hν ht hlam0 hlam1 hj', mul_assoc, ← tsum_mul_right]
    rw [h1, ← Summable.tsum_finsetSum fun j _ ↦ hs_single j]
  have hs_low := summable_sum fun j (_ : j ∈ Finset.range (n - 3)) ↦ hs_single j
  have hmerge : (∑' k : ℕ, ∑ j ∈ Finset.range (n - 3),
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
          (macdonaldOrthoPoly ν t lam j).eval x) +
      (∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν t lam (n - 3)).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
        (macdonaldOrthoPoly ν t lam (n - 3)).eval x) +
      (∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
        (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
        (macdonaldOrthoPoly ν t lam (n - 2)).eval x) =
      ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k) *
        ∑ j ∈ Finset.range (n - 1),
          (macdonaldOrthoPoly ν t lam j).eval x *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 2) := by
    rw [← hs_low.tsum_add (hs_single (n - 3)),
      ← (hs_low.add (hs_single (n - 3))).tsum_add (hs_single (n - 2))]
    refine tsum_congr fun k ↦ ?_
    have hsplit_r : n - 1 = (n - 3) + 1 + 1 := by omega
    rw [hsplit_r, Finset.sum_range_succ, Finset.sum_range_succ, hn3]
    symm; rw [mul_add, mul_add, Finset.mul_sum]; symm
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    · ring
  have h3' :
      (-(1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam (n - 3)).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) *
        (macdonaldOrthoPoly ν t lam (n - 3)).eval x =
      -(1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam (n - 3)).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
          (macdonaldOrthoPoly ν t lam (n - 3)).eval x := by
    rw [mul_assoc, ← tsum_mul_right]
  have h2' :
      ((1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k) *
        (macdonaldOrthoPoly ν t lam (n - 2)).eval x =
      (1 / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) * macdonaldWeight ν t lam k *
          (macdonaldOrthoPoly ν t lam (n - 2)).eval x := by
    rw [mul_assoc, ← tsum_mul_right]
  rw [hsum_low,
    mul_add (-(1 / (t * lam ^ 2))),
    add_mul _ _ ((macdonaldOrthoPoly ν t lam (n - 3)).eval x),
    mul_sub (1 / (t * lam ^ 2)),
    sub_mul _ _ ((macdonaldOrthoPoly ν t lam (n - 2)).eval x),
    h3', h2']
  linear_combination -(1 / (t * lam ^ 2)) * hmerge

/-- **Theorem 3** (repaired `Eq. (2.43)`): for `3 ≤ n` and `∀ k : ℕ, x ≠ (k : ℝ) - 2`,
two-step forward shift `P_n(x + 2; t, λ)` via the Christoffel–Darboux kernel and `∂_t P_n(k)`. -/
theorem eval_macdonaldOrthoPoly_add_two {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ (k : ℝ) - 2) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 2) =
      (macdonaldOrthoPoly ν t lam n).eval x +
      (2 * (n : ℝ) / macdonaldRecA ν t lam n) * (macdonaldOrthoPoly ν t lam (n - 1)).eval x -
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam (n - 3) / (macdonaldLeadCoeff ν t lam n) ^ 2) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t *
        (macdonaldOrthoPoly ν t lam (n - 3)).eval x +
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
          ((ν - 2 * (n : ℝ) + 3) * macdonaldLeadCoeff ν t lam (n - 2) +
            macdonaldSubleadCoeff ν t lam (n - 2)) *
            (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
          macdonaldLeadCoeff ν t lam (n - 2) *
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
              (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t) *
        (macdonaldOrthoPoly ν t lam (n - 2)).eval x -
      (macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k /
            (x - (k : ℝ) + 2)) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
            (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2)) := by
  rw [eval_macdonaldOrthoPoly_add_two_poleFree hν ht hlam0 hlam1 hn x]
  congr 1; rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hcd := sum_eval_macdonaldOrthoPoly_mul_eq_div hν ht.le hlam0 hlam1 (n - 2) (hx k)
  have hn2 : (n - 2) + 1 = n - 1 := by omega
  rw [hn2] at hcd
  rw [hcd]
  have hden : x - (k : ℝ) + 2 ≠ 0 := fun h0 ↦ hx k (by linarith)
  have hden' : x - ((k : ℝ) - 2) = x - (k : ℝ) + 2 := by ring
  rw [hden']
  field_simp [ht.ne', hlam0.ne', hden]

end Papers.arxiv_2107_00943

end
