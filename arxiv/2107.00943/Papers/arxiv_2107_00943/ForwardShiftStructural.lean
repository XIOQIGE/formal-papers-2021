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

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Step Forward-Shift Structural Relations and Theorem 2

Formalization of Section 2 Part B (`lines 328–421`) of Semyon Yakubovich, *Discrete orthogonal
polynomials associated with Macdonald function* (`main.tex`,
`arXiv:2107.00943`), establishing the forward and backward difference operators `(2.15)`, the
one-step forward-shift expansion `(2.17)`–`(2.24)` of $P_n^\nu(x; t, \lambda)$, **Theorem 2**
`(2.25)`, **Corollary 2** `(2.26)`, **Corollary 3** `(2.28)`, and the weight-derivative
squared-norm identity `(2.29)`.

## Main declarations

- **Difference operators & one-step expansion (`(2.15)`, `(2.17)`–`(2.24)`)**:
  `forwardDiff`, `backwardDiff`, `forwardShiftCoeff`,
  `eval_macdonaldOrthoPoly_add_one_eq_sum`, `forwardShiftCoeff_self`,
  `forwardShiftCoeff_eq_zero_of_lt`, `forwardShiftCoeff_eq_deriv_sub_add`,
  `forwardShiftCoeff_eq_tsum_deriv`, `tsum_eval_macdonaldOrthoPoly_mul_self_pred`,
  `tsum_eval_macdonaldOrthoPoly_mul_deriv_pred`, `forwardShiftCoeff_sub_one_eq_add`,
  `sum_forwardShiftCoeff_mul_eval`.
- **Theorem 2, Corollaries 2–3, & weight-derivative norm identity (`(2.25)`–`(2.29)`)**:
  `forwardShiftCoeff_sub_one`, `tsum_deriv_macdonaldOrthoPoly_mul_rec_eq`,
  `eval_macdonaldOrthoPoly_add_one_poleFree`, `eval_macdonaldOrthoPoly_add_one`,
  `forwardDiff_eval_macdonaldOrthoPoly`, `tsum_sq_eval_macdonaldOrthoPoly_mul_deriv_weight`.

## Source correspondence

`main.tex` (`arXiv:2107.00943`):
- Section 2 (`lines 328–378`): Eqs. `(2.15)`, `(2.17)`–`(2.24)`.
- Section 2 (`lines 381–421`): **Theorem 2** `(2.25)`, **Corollary 2** `(2.26)`,
  **Corollary 3** `(2.28)`, and Eq. `(2.29)`.

## Formalization notes

None (the discrepancies in Section 2 Part B occur in Eqs. `(2.30)`, `(2.32)`, `(2.38)`,
`(2.41)`, and
**Theorem 3** `(2.43)`, formalized and disproved in `TwoStepShiftStructural.lean` and
`ForwardShiftErrata.lean`).
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2107_00943

/-! ### Polynomial-shift, inner-product, and $C^1$ regularity helpers -/

private lemma coeff_X_add_C_pow_eq_zero {c : ℝ} {i j : ℕ} (hij : i < j) :
    ((X + C c : ℝ[X]) ^ i).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (by rw [(monic_X_add_C c).natDegree_pow, natDegree_X_add_C]; simpa using hij)

private lemma coeff_X_add_C_pow_self (c : ℝ) (i : ℕ) :
    ((X + C c : ℝ[X]) ^ i).coeff i = 1 := by
  have h := ((monic_X_add_C c).pow i).coeff_natDegree
  rwa [(monic_X_add_C c).natDegree_pow, natDegree_X_add_C, mul_one] at h

private lemma coeff_X_add_C_pow_succ_self (c : ℝ) (m : ℕ) :
    ((X + C c : ℝ[X]) ^ (m + 1)).coeff m = ((m + 1 : ℕ) : ℝ) * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C, ih, coeff_X_add_C_pow_self]
    push_cast; ring

private lemma coeff_X_add_C_pow_add_two_self (c : ℝ) (m : ℕ) :
    ((X + C c : ℝ[X]) ^ (m + 2)).coeff m =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 * c ^ 2 := by
  induction m with
  | zero => simp [pow_two]
  | succ m ih =>
    rw [pow_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C, ih, coeff_X_add_C_pow_succ_self]
    push_cast; ring

lemma natDegree_comp_X_add_C_le (P : ℝ[X]) (c : ℝ) :
    (P.comp (X + C c)).natDegree ≤ P.natDegree := by
  calc (P.comp (X + C c)).natDegree ≤ P.natDegree * (X + C c).natDegree := natDegree_comp_le
    _ = P.natDegree * 1 := by rw [natDegree_X_add_C]
    _ = P.natDegree := Nat.mul_one _

private lemma coeff_comp_X_add_C_eq_sum {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (c : ℝ) (m : ℕ) :
    (P.comp (X + C c)).coeff m =
      ∑ i ∈ Finset.range (d + 1), P.coeff i * ((X + C c : ℝ[X]) ^ i).coeff m := by
  conv_lhs => rw [P.as_sum_range' (d + 1) (Nat.lt_succ_of_le hd)]
  rw [Polynomial.sum_comp, ← lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lcoeff_apply, Polynomial.monomial_comp, coeff_C_mul]

lemma coeff_comp_X_add_C_self {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (c : ℝ) :
    (P.comp (X + C c)).coeff d = P.coeff d := by
  rw [coeff_comp_X_add_C_eq_sum hd c d, Finset.sum_range_succ, coeff_X_add_C_pow_self, mul_one]
  have hzero : ∑ i ∈ Finset.range d, P.coeff i * ((X + C c : ℝ[X]) ^ i).coeff d = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_X_add_C_pow_eq_zero (Finset.mem_range.mp hi), mul_zero]
  rw [hzero, zero_add]

lemma coeff_comp_X_add_C_sub_one {P : ℝ[X]} {m : ℕ} (hd : P.natDegree ≤ m + 1) (c : ℝ) :
    (P.comp (X + C c)).coeff m = P.coeff m + ((m + 1 : ℕ) : ℝ) * c * P.coeff (m + 1) := by
  rw [coeff_comp_X_add_C_eq_sum hd c m, Finset.sum_range_succ, Finset.sum_range_succ,
    coeff_X_add_C_pow_self, coeff_X_add_C_pow_succ_self]
  have hzero : ∑ i ∈ Finset.range m, P.coeff i * ((X + C c : ℝ[X]) ^ i).coeff m = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_X_add_C_pow_eq_zero (Finset.mem_range.mp hi), mul_zero]
  rw [hzero]; ring

lemma coeff_comp_X_add_C_sub_two {P : ℝ[X]} {m : ℕ} (hd : P.natDegree ≤ m + 2) (c : ℝ) :
    (P.comp (X + C c)).coeff m =
      P.coeff m + ((m + 1 : ℕ) : ℝ) * c * P.coeff (m + 1) +
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 * c ^ 2) * P.coeff (m + 2) := by
  rw [coeff_comp_X_add_C_eq_sum hd c m, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, coeff_X_add_C_pow_self, coeff_X_add_C_pow_succ_self,
    coeff_X_add_C_pow_add_two_self]
  have hzero : ∑ i ∈ Finset.range m, P.coeff i * ((X + C c : ℝ[X]) ^ i).coeff m = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_X_add_C_pow_eq_zero (Finset.mem_range.mp hi), mul_zero]
  rw [hzero]; ring

lemma discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two {ν t lam : ℝ}
    (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ n + 2) :
    discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) Q =
      Q.coeff n / macdonaldLeadCoeff ν t lam n -
        macdonaldSubleadCoeff ν t lam (n + 1) /
          (macdonaldLeadCoeff ν t lam (n + 1) * macdonaldLeadCoeff ν t lam n) *
          Q.coeff (n + 1) +
        (macdonaldSubleadCoeff ν t lam (n + 2) * macdonaldSubleadCoeff ν t lam (n + 1) /
            (macdonaldLeadCoeff ν t lam (n + 2) * macdonaldLeadCoeff ν t lam (n + 1) *
              macdonaldLeadCoeff ν t lam n) -
          macdonaldSubsubleadCoeff ν t lam (n + 2) /
            (macdonaldLeadCoeff ν t lam (n + 2) * macdonaldLeadCoeff ν t lam n)) *
          Q.coeff (n + 2) := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  conv_lhs => rw [Q.as_sum_range' (n + 3) (Nat.lt_succ_of_le hQ)]
  rw [discreteInner_sum_right hw, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range n,
      discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
        ((monomial i) (Q.coeff i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [← C_mul_X_pow_eq_monomial, discreteInner_C_mul_right, macdonaldOrthoPoly_def,
        discreteInner_discreteOrthoPoly_of_natDegree_lt hw
          ((natDegree_X_pow_le i).trans_lt (Finset.mem_range.mp hi)), mul_zero]
  have h0 : discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) (X ^ n) =
      1 / macdonaldLeadCoeff ν t lam n := by
    rw [← tsum_eval_macdonaldOrthoPoly_mul_pow_self hν ht hlam0 hlam1 n, discreteInner_def]
    exact tsum_congr fun _ ↦ by simp
  have h1 : discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) (X ^ (n + 1)) =
      -macdonaldSubleadCoeff ν t lam (n + 1) /
        (macdonaldLeadCoeff ν t lam (n + 1) * macdonaldLeadCoeff ν t lam n) := by
    rw [← tsum_eval_macdonaldOrthoPoly_mul_pow_succ hν ht hlam0 hlam1 n, discreteInner_def]
    exact tsum_congr fun _ ↦ by simp
  have h2 : discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) (X ^ (n + 2)) =
      macdonaldSubleadCoeff ν t lam (n + 2) * macdonaldSubleadCoeff ν t lam (n + 1) /
        (macdonaldLeadCoeff ν t lam (n + 2) * macdonaldLeadCoeff ν t lam (n + 1) *
          macdonaldLeadCoeff ν t lam n) -
        macdonaldSubsubleadCoeff ν t lam (n + 2) /
          (macdonaldLeadCoeff ν t lam (n + 2) * macdonaldLeadCoeff ν t lam n) := by
    rw [← tsum_eval_macdonaldOrthoPoly_mul_pow_add_two hν ht hlam0 hlam1 n, discreteInner_def]
    exact tsum_congr fun _ ↦ by simp
  rw [hlow, zero_add, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial, discreteInner_C_mul_right, discreteInner_C_mul_right,
    discreteInner_C_mul_right, h0, h1, h2]
  ring

private lemma macdonaldWeight_nonneg {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam : 0 ≤ lam)
    (k : ℕ) : 0 ≤ macdonaldWeight ν t lam k := by
  rw [macdonaldWeight_def]
  have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_nonneg (mul_nonneg (macdonaldKernel_pos hord ht).le (pow_nonneg hlam k))
    (Nat.cast_nonneg _)

private lemma div_succ_le_one {lam : ℝ} (hlam1 : lam < 1) (j : ℕ) :
    lam / ((j + 1 : ℕ) : ℝ) ≤ 1 := by
  rw [div_le_one (by positivity)]; exact hlam1.le.trans (by norm_cast; omega)

private lemma contDiffAt_tsum_pow_mul_macdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (m : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ ∑' k : ℕ, (k : ℝ) ^ m * macdonaldWeight ν t lam k) t₀ := by
  let g : ℝ → ℝ := fun t ↦
    ∑' k : ℕ, (k : ℝ) ^ m * deriv (fun u ↦ macdonaldWeight ν u lam k) t
  have hg_cont_on : ∀ t > 0, ContinuousAt g t := by
    intro t ht
    cases m with
    | zero =>
      let h : ℝ → ℝ := fun s ↦
        -macdonaldKernel ν s + ∑' j : ℕ, (-(lam / ((j + 1 : ℕ) : ℝ))) * macdonaldWeight ν s lam j
      have hsumm_at : ∀ s > 0, Summable
          (fun j : ℕ ↦ (-(lam / ((j + 1 : ℕ) : ℝ))) * macdonaldWeight ν s lam j) := fun s hs ↦ by
        refine Summable.of_norm_bounded (summable_pow_mul_gamma_div_factorial hν hlam0 hlam1 0)
          fun j ↦ ?_
        have hw0 := macdonaldWeight_nonneg hν hs.le hlam0 j
        rw [norm_mul, norm_neg, Real.norm_of_nonneg (div_nonneg hlam0 (Nat.cast_nonneg _)),
          Real.norm_of_nonneg hw0]
        simpa using mul_le_mul (div_succ_le_one hlam1 j)
          (macdonaldWeight_le_gamma_mul hν hs.le hlam0 j) hw0 zero_le_one
      have hev : g =ᶠ[𝓝 t] h := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        dsimp only [g, h]
        have hsumm_shift : Summable
            (fun k : ℕ ↦ (k : ℝ) ^ 0 * deriv (fun u ↦ macdonaldWeight ν u lam k) s) := by
          rw [← summable_nat_add_iff 1]
          exact (hsumm_at s hs).congr fun j ↦ by
            simp [deriv_macdonaldWeight_time ν lam hs (Nat.succ_pos j)]
        rw [hsumm_shift.tsum_eq_zero_add]
        simp only [Nat.cast_zero, pow_zero, one_mul, deriv_macdonaldWeight_time_zero ν lam hs]
        exact congrArg (-macdonaldKernel ν s + ·) (tsum_congr fun j ↦ by
          simp [deriv_macdonaldWeight_time ν lam hs (Nat.succ_pos j)])
      have hker_cont : ContinuousAt (fun s ↦ -macdonaldKernel ν s) t :=
        ((contDiffOn_macdonaldKernel_Ioi ν).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds ht)).neg
      have htsum_diff : DifferentiableAt ℝ
          (fun s ↦ ∑' j : ℕ, (-(lam / ((j + 1 : ℕ) : ℝ))) * macdonaldWeight ν s lam j) t := by
        let G : ℕ → ℝ → ℝ := fun j s ↦
          (-(lam / ((j + 1 : ℕ) : ℝ))) * macdonaldWeight ν s lam j
        let G' : ℕ → ℝ → ℝ := fun j s ↦
          (-(lam / ((j + 1 : ℕ) : ℝ))) * deriv (fun u ↦ macdonaldWeight ν u lam j) s
        let u : ℕ → ℝ := fun j ↦
          if j = 0 then ‖macdonaldKernel ν t‖ + 1
          else Gamma (((j - 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j - 1) / ((j - 1).factorial : ℝ)
        have hu : Summable u := by
          rw [← summable_nat_add_iff 1]
          exact (summable_pow_mul_gamma_div_factorial hν hlam0 hlam1 0).congr fun r ↦ by
            simp [u]
        have hker_pos : ContinuousAt (macdonaldKernel ν) t :=
          (contDiffOn_macdonaldKernel_Ioi ν).continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht)
        have hker_bd : ∀ᶠ s in 𝓝 t, ‖macdonaldKernel ν s‖ ≤ ‖macdonaldKernel ν t‖ + 1 := by
          filter_upwards [Metric.tendsto_nhds.mp hker_pos.norm 1 zero_lt_one] with s hs
          rw [Real.dist_eq, abs_sub_lt_iff] at hs; linarith
        obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
          (Filter.Eventually.and (Ioo_mem_nhds ht (lt_add_one t)) hker_bd)
        refine (hasDerivAt_tsum_of_isPreconnected (g := G) (g' := G') hu isOpen_Ioo
          isPreconnected_Ioo (fun j s hs ↦ ?_) (fun j s hs ↦ ?_) ⟨ha, hb⟩ (hsumm_at t ht)
          ⟨ha, hb⟩).differentiableAt
        · obtain ⟨hs0, _⟩ := hab hs
          cases j with
          | zero => exact ((hasDerivAt_macdonaldWeight_time_zero ν lam
              hs0.1).differentiableAt.hasDerivAt).const_mul _
          | succ r => exact ((hasDerivAt_macdonaldWeight_time ν lam hs0.1
              (Nat.succ_pos r)).differentiableAt.hasDerivAt).const_mul _
        · obtain ⟨hs0, hkbd⟩ := hab hs
          dsimp only [G', u]
          have hdiv0 : 0 ≤ lam / ((j + 1 : ℕ) : ℝ) := div_nonneg hlam0 (Nat.cast_nonneg _)
          cases j with
          | zero =>
            simp only [↓reduceIte, deriv_macdonaldWeight_time_zero ν lam hs0.1, norm_mul, norm_neg,
              Real.norm_of_nonneg hdiv0]
            exact ((mul_le_mul_of_nonneg_right (div_succ_le_one hlam1 0)
              (norm_nonneg _)).trans_eq (one_mul _)).trans hkbd
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
              deriv_macdonaldWeight_time ν lam hs0.1 (Nat.succ_pos r), norm_mul, norm_neg,
              Real.norm_of_nonneg hdiv0]
            have hw0 := macdonaldWeight_nonneg hν hs0.1.le hlam0 r
            rw [Real.norm_of_nonneg (div_nonneg hlam0 (Nat.cast_nonneg _)),
              Real.norm_of_nonneg hw0]
            calc (lam / ((r + 1 + 1 : ℕ) : ℝ)) * ((lam / ((r + 1 : ℕ) : ℝ)) *
                    macdonaldWeight ν s lam r)
                ≤ 1 * (1 * (Gamma ((r : ℝ) + ν + 1) * lam ^ r / (r.factorial : ℝ))) :=
                  mul_le_mul (div_succ_le_one hlam1 (r + 1)) (mul_le_mul (div_succ_le_one hlam1 r)
                    (macdonaldWeight_le_gamma_mul hν hs0.1.le hlam0 r) hw0 zero_le_one)
                    (by positivity) zero_le_one
              _ = Gamma ((r : ℝ) + ν + 1) * lam ^ r / (r.factorial : ℝ) := by ring
      exact (hker_cont.add htsum_diff.continuousAt).congr_of_eventuallyEq hev
    | succ r =>
      let h : ℝ → ℝ := fun s ↦
        (-lam) * ∑' j : ℕ, ((X + 1 : ℝ[X]) ^ r).eval (j : ℝ) * macdonaldWeight ν s lam j
      have hev : g =ᶠ[𝓝 t] h := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        dsimp only [g, h]
        have hsumm_rhs : Summable
            (fun j : ℕ ↦ ((X + 1 : ℝ[X]) ^ r).eval (j : ℝ) * macdonaldWeight ν s lam j) := by
          have heq : (fun j : ℕ ↦ ((X + 1 : ℝ[X]) ^ r).eval (j : ℝ) * macdonaldWeight ν s lam j) =
              fun j : ℕ ↦ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
                ((j : ℝ) ^ i * macdonaldWeight ν s lam j) := by
            ext j; rw [eval_pow, eval_add, eval_X, eval_one, add_pow, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [heq]
          exact summable_sum fun i _ ↦
            (summable_pow_mul_macdonaldWeight hν hs.le hlam0 hlam1 i).mul_left _
        have hstep : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (r + 1) *
            deriv (fun u ↦ macdonaldWeight ν u lam (j + 1)) s =
            (-lam) * (((X + 1 : ℝ[X]) ^ r).eval (j : ℝ) * macdonaldWeight ν s lam j) := by
          intro j
          rw [deriv_macdonaldWeight_time ν lam hs (Nat.succ_pos j)]
          simp only [eval_pow, eval_add, eval_X, eval_one]; push_cast
          have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
          rw [pow_succ']; field_simp [hj1]
        have hsumm_lhs : Summable
            (fun k : ℕ ↦ (k : ℝ) ^ (r + 1) * deriv (fun u ↦ macdonaldWeight ν u lam k) s) := by
          rw [← summable_nat_add_iff 1]
          exact (hsumm_rhs.mul_left (-lam)).congr fun j ↦ (hstep j).symm
        rw [hsumm_lhs.tsum_eq_zero_add, ← tsum_mul_left]
        simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, zero_mul, zero_add]
        exact tsum_congr hstep
      have hd_h := hasDerivAt_tsum_eval_mul_macdonaldWeight_time hν ht hlam0 hlam1
        (P := fun _ : ℝ ↦ (X + 1 : ℝ[X]) ^ r) (D := r)
        (Eventually.of_forall fun _ ↦ (natDegree_pow_le).trans (by
          rw [← C_1, natDegree_X_add_C]; simp))
        (fun j _ ↦ contDiffAt_const)
      exact (hd_h.differentiableAt.continuousAt.const_mul (-lam)).congr_of_eventuallyEq hev
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : WithTop ℕ∞) from rfl,
    contDiffAt_succ_iff_hasFDerivAt (n := 0)]
  refine ⟨fun t ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (g t), ?_, ?_⟩
  · refine ⟨Ioi 0, isOpen_Ioi.mem_nhds ht₀, fun t (ht : 0 < t) ↦ ?_⟩
    have hd := hasDerivAt_tsum_eval_mul_macdonaldWeight_time hν ht hlam0 hlam1
      (P := fun _ : ℝ ↦ (X : ℝ[X]) ^ m) (D := m)
      (Eventually.of_forall fun _ ↦ natDegree_X_pow_le m)
      (fun j _ ↦ contDiffAt_const)
    have hd' : HasDerivAt (fun s ↦ ∑' k : ℕ, (k : ℝ) ^ m * macdonaldWeight ν s lam k) (g t) t :=
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).congr_deriv
        (tsum_congr fun k ↦ by simp [deriv_const])
    exact hd'.hasFDerivAt
  · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.contDiffAt.comp t₀
      (contDiffAt_zero.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds ht₀,
        fun t (ht : 0 < t) ↦ (hg_cont_on t ht).continuousWithinAt⟩)

private lemma contDiffAt_discreteInner_macdonaldWeight_of_coeff {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) {P Q : ℝ → ℝ[X]} {d e : ℕ}
    (hP_deg : ∀ᶠ t in 𝓝 t₀, (P t).natDegree ≤ d)
    (hQ_deg : ∀ᶠ t in 𝓝 t₀, (Q t).natDegree ≤ e)
    (hP_cd : ∀ i ≤ d, ContDiffAt ℝ 1 (fun t ↦ (P t).coeff i) t₀)
    (hQ_cd : ∀ j ≤ e, ContDiffAt ℝ 1 (fun t ↦ (Q t).coeff j) t₀) :
    ContDiffAt ℝ 1 (fun t ↦ discreteInner (macdonaldWeight ν t lam) (P t) (Q t)) t₀ := by
  have hev : (fun t ↦ discreteInner (macdonaldWeight ν t lam) (P t) (Q t)) =ᶠ[𝓝 t₀]
      fun t ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P t).coeff i * (Q t).coeff j *
          ∑' k : ℕ, (k : ℝ) ^ (i + j) * macdonaldWeight ν t lam k := by
    filter_upwards [eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1,
      hP_deg, hQ_deg] with t hwt hPd hQe
    exact discreteInner_eq_sum_moments_of_natDegree_le hwt hPd hQe
  have hsum : ContDiffAt ℝ 1
      (fun t ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P t).coeff i * (Q t).coeff j *
          ∑' k : ℕ, (k : ℝ) ^ (i + j) * macdonaldWeight ν t lam k) t₀ := by
    refine ContDiffAt.sum fun i hi ↦ ContDiffAt.sum fun j hj ↦ ?_
    exact ((hP_cd i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul
      (hQ_cd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).mul
      (contDiffAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1 (i + j))
  exact hsum.congr_of_eventuallyEq hev

private lemma contDiffAt_coeff_discreteMonicOrthoPoly_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).coeff j) t₀ := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have hw0 := isAdmissibleDiscreteWeight_macdonaldWeight hν ht₀.le hlam0 hlam1
    have heq : (fun t ↦ (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).coeff j) =
        fun t ↦ (X ^ n : ℝ[X]).coeff j -
          ∑ r ∈ (Finset.range n).attach,
            (discreteInner (macdonaldWeight ν t lam) (X ^ n)
                (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1) /
              discreteInner (macdonaldWeight ν t lam)
                (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)
                (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)) *
            (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1).coeff j := by
      ext t
      rw [discreteMonicOrthoPoly_def, coeff_sub, ← Finset.sum_attach (Finset.range n)]
      simp_rw [← lcoeff_apply, map_sum, lcoeff_apply, coeff_C_mul]
    rw [heq]
    refine contDiffAt_const.sub (ContDiffAt.sum fun r _ ↦ ?_)
    have hr : r.1 < n := Finset.mem_range.mp r.2
    have hnum : ContDiffAt ℝ 1
        (fun t ↦ discreteInner (macdonaldWeight ν t lam) (X ^ n)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)) t₀ :=
      contDiffAt_discreteInner_macdonaldWeight_of_coeff hν ht₀ hlam0 hlam1 (d := n) (e := r.1)
        (Eventually.of_forall fun _ ↦ by simp)
        (Eventually.of_forall fun t ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ r.1))
        (fun _ _ ↦ contDiffAt_const) (fun k _ ↦ ih r.1 hr k)
    have hden : ContDiffAt ℝ 1
        (fun t ↦ discreteInner (macdonaldWeight ν t lam)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)) t₀ :=
      contDiffAt_discreteInner_macdonaldWeight_of_coeff hν ht₀ hlam0 hlam1 (d := r.1) (e := r.1)
        (Eventually.of_forall fun t ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ r.1))
        (Eventually.of_forall fun t ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ r.1))
        (fun k _ ↦ ih r.1 hr k) (fun k _ ↦ ih r.1 hr k)
    have hden_ne := (discreteInner_discreteMonicOrthoPoly_self_pos hw0 r.1).ne'
    exact (hnum.div hden hden_ne).mul (ih r.1 hr j)

lemma contDiffAt_coeff_macdonaldOrthoPoly_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ (macdonaldOrthoPoly ν t lam n).coeff j) t₀ := by
  have hw0 := isAdmissibleDiscreteWeight_macdonaldWeight hν ht₀.le hlam0 hlam1
  have hpos0 := discreteInner_discreteMonicOrthoPoly_self_pos hw0 n
  have heq : (fun t ↦ (macdonaldOrthoPoly ν t lam n).coeff j) =
      fun t ↦ (1 / √(discreteInner (macdonaldWeight ν t lam)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n))) *
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).coeff j := by
    ext t; rw [macdonaldOrthoPoly_def, discreteOrthoPoly_def, coeff_C_mul]
  rw [heq]
  have hinner_cd : ContDiffAt ℝ 1
      (fun t ↦ discreteInner (macdonaldWeight ν t lam)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)) t₀ :=
    contDiffAt_discreteInner_macdonaldWeight_of_coeff hν ht₀ hlam0 hlam1 (d := n) (e := n)
      (Eventually.of_forall fun t ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ n))
      (Eventually.of_forall fun t ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ n))
      (fun i _ ↦ contDiffAt_coeff_discreteMonicOrthoPoly_time hν ht₀ hlam0 hlam1 n i)
      (fun k _ ↦ contDiffAt_coeff_discreteMonicOrthoPoly_time hν ht₀ hlam0 hlam1 n k)
  have hsqrt : ContDiffAt ℝ 1
      (fun t ↦ Real.sqrt (discreteInner (macdonaldWeight ν t lam)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n))) t₀ := by
    have heq : (fun t ↦ Real.sqrt (discreteInner (macdonaldWeight ν t lam)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n))) =
        fun t ↦ (discreteInner (macdonaldWeight ν t lam)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)) ^ ((1 : ℝ) / 2) := by
      ext t; exact Real.sqrt_eq_rpow _
    rw [heq]
    exact hinner_cd.rpow contDiffAt_const hpos0.ne'
  exact (contDiffAt_const.div hsqrt (Real.sqrt_pos.mpr hpos0).ne').mul
    (contDiffAt_coeff_discreteMonicOrthoPoly_time hν ht₀ hlam0 hlam1 n j)

lemma contDiffAt_coeff_comp_X_add_C_time {t₀ : ℝ} {P : ℝ → ℝ[X]} {d : ℕ}
    (hdeg : ∀ᶠ t in 𝓝 t₀, (P t).natDegree ≤ d)
    (hcd : ∀ i ≤ d, ContDiffAt ℝ 1 (fun t ↦ (P t).coeff i) t₀) (c : ℝ) (m : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ ((P t).comp (X + C c)).coeff m) t₀ := by
  have hev : (fun t ↦ ((P t).comp (X + C c)).coeff m) =ᶠ[𝓝 t₀]
      fun t ↦ ∑ i ∈ Finset.range (d + 1), (P t).coeff i * ((X + C c : ℝ[X]) ^ i).coeff m := by
    filter_upwards [hdeg] with t ht
    exact coeff_comp_X_add_C_eq_sum ht c m
  have hsum : ContDiffAt ℝ 1
      (fun t ↦ ∑ i ∈ Finset.range (d + 1),
        (P t).coeff i * ((X + C c : ℝ[X]) ^ i).coeff m) t₀ :=
    ContDiffAt.sum fun i hi ↦
      (hcd i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul contDiffAt_const
  exact hsum.congr_of_eventuallyEq hev

lemma contDiffAt_coeff_mul_time {t₀ : ℝ} {P Q : ℝ → ℝ[X]}
    (hP : ∀ i : ℕ, ContDiffAt ℝ 1 (fun t ↦ (P t).coeff i) t₀)
    (hQ : ∀ j : ℕ, ContDiffAt ℝ 1 (fun t ↦ (Q t).coeff j) t₀) (m : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ ((P t) * (Q t)).coeff m) t₀ := by
  have heq : (fun t ↦ ((P t) * (Q t)).coeff m) =
      fun t ↦ ∑ r ∈ Finset.antidiagonal m, (P t).coeff r.1 * (Q t).coeff r.2 := by
    ext t; exact coeff_mul _ _ m
  rw [heq]
  exact ContDiffAt.sum fun r _ ↦ (hP r.1).mul (hQ r.2)

/-- Polynomial whose evaluation at `x` equals
`deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval x) t`. -/
@[expose] noncomputable def timeDerivPoly (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).coeff j) t) * X ^ j

theorem timeDerivPoly_def (ν t lam : ℝ) (n : ℕ) :
    timeDerivPoly ν t lam n =
      ∑ j ∈ Finset.range (n + 1),
        C (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).coeff j) t) * X ^ j := rfl

lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma eval_timeDerivPoly {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    (timeDerivPoly ν t lam n).eval x =
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval x) t := by
  rw [(hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n x).deriv]
  simp [timeDerivPoly_def, eval_finset_sum]

lemma natDegree_timeDerivPoly_le (ν t lam : ℝ) (n : ℕ) :
    (timeDerivPoly ν t lam n).natDegree ≤ n := by
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

lemma coeff_timeDerivPoly_self (ν t lam : ℝ) (n : ℕ) :
    (timeDerivPoly ν t lam n).coeff n = deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by
  rw [timeDerivPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  congr 1; funext s
  simp [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]

lemma coeff_timeDerivPoly_sub_one (ν t lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (timeDerivPoly ν t lam n).coeff (n - 1) =
      deriv (fun s ↦ macdonaldSubleadCoeff ν s lam n) t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, timeDerivPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, show m < m + 2 by omega, ↓reduceIte]
  congr 1; funext s; simp [macdonaldSubleadCoeff_def, macdonaldOrthoPoly_def]

lemma coeff_timeDerivPoly_sub_two (ν t lam : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (timeDerivPoly ν t lam n).coeff (n - 2) =
      deriv (fun s ↦ macdonaldSubsubleadCoeff ν s lam n) t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, timeDerivPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, show m < m + 2 + 1 by omega, ↓reduceIte]
  congr 1; funext s; simp [macdonaldSubsubleadCoeff_def, macdonaldOrthoPoly_def]

/-! ### Difference operators `(2.15)` and one-step forward-shift expansion `(2.17)`–`(2.24)` -/

/-- Forward difference operator $(\Delta f)(x) = f(x + 1) - f(x)$ (`Eq. (2.15)`). -/
@[expose] def forwardDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + 1) - f x

theorem forwardDiff_def (f : ℝ → ℝ) (x : ℝ) :
    forwardDiff f x = f (x + 1) - f x := rfl

/-- Backward difference operator $(\nabla f)(x) = f(x) - f (x - 1)$ (`Eq. (2.15)`). -/
@[expose] def backwardDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (x - 1)

theorem backwardDiff_def (f : ℝ → ℝ) (x : ℝ) :
    backwardDiff f x = f x - f (x - 1) := rfl

/-- One-step forward-shift expansion coefficient $c_{n,j}(t, \lambda) =
\sum_{k=0}^\infty P_n(k + 1; t, \lambda) P_j(k; t, \lambda) \omega_k(t, \lambda)$ (`Eq. (2.18)`). -/
@[expose] noncomputable def forwardShiftCoeff (ν t lam : ℝ) (n j : ℕ) : ℝ :=
  ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
    (macdonaldOrthoPoly ν t lam j).eval (k : ℝ) * macdonaldWeight ν t lam k

theorem forwardShiftCoeff_def (ν t lam : ℝ) (n j : ℕ) :
    forwardShiftCoeff ν t lam n j =
      ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1) *
        (macdonaldOrthoPoly ν t lam j).eval (k : ℝ) * macdonaldWeight ν t lam k := rfl

lemma forwardShiftCoeff_eq_discreteInner (ν t lam : ℝ) (n j : ℕ) :
    forwardShiftCoeff ν t lam n j =
      discreteInner (macdonaldWeight ν t lam)
        ((macdonaldOrthoPoly ν t lam n).comp (X + 1)) (macdonaldOrthoPoly ν t lam j) := by
  rw [forwardShiftCoeff_def, discreteInner_def]
  exact tsum_congr fun k ↦ by simp [eval_comp]

/-- One-step forward-shift expansion `Eq. (2.17)`:
`P_n(x + 1; t, λ) = ∑ j ∈ Finset.range (n + 1), c_{n,j} P_j(x; t, λ)`. -/
theorem eval_macdonaldOrthoPoly_add_one_eq_sum {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 1) =
      ∑ j ∈ Finset.range (n + 1),
        forwardShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam n).comp (X + 1)
  have hQ : Q.natDegree ≤ n := by
    dsimp only [Q]; rw [← C_1]
    exact (natDegree_comp_X_add_C_le _ 1).trans_eq
      (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n)
  have hexp := congrArg (Polynomial.eval x) (eq_sum_discreteOrthoPoly_of_natDegree_le hw hQ)
  have hLHS : Q.eval x = (macdonaldOrthoPoly ν t lam n).eval (x + 1) := by simp [Q, eval_comp]
  rw [hLHS, eval_finset_sum] at hexp
  rw [hexp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Q]
  rw [eval_mul, eval_C, forwardShiftCoeff_eq_discreteInner]
  simp only [macdonaldOrthoPoly_def]

lemma discreteInner_macdonaldOrthoPoly_comp_X_add_C_self {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (c : ℝ) (n : ℕ) :
    discreteInner (macdonaldWeight ν t lam)
      ((macdonaldOrthoPoly ν t lam n).comp (X + C c)) (macdonaldOrthoPoly ν t lam n) = 1 := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam n).comp (X + C c)
  have hQ : Q.natDegree ≤ n := (natDegree_comp_X_add_C_le _ c).trans_eq
    (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n)
  have hexp := congrArg (fun R : ℝ[X] ↦ R.coeff n) (eq_sum_discreteOrthoPoly_of_natDegree_le hw hQ)
  rw [coeff_finset_sum, Finset.sum_range_succ] at hexp
  have hlow : ∑ j ∈ Finset.range n,
      (C (discreteInner (macdonaldWeight ν t lam) Q
          (discreteOrthoPoly (macdonaldWeight ν t lam) j)) *
        discreteOrthoPoly (macdonaldWeight ν t lam) j).coeff n = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_discreteOrthoPoly hw j]; exact Finset.mem_range.mp hj), mul_zero]
  rw [hlow, zero_add, coeff_C_mul] at hexp
  have hLHS : Q.coeff n = macdonaldLeadCoeff ν t lam n := by
    dsimp only [Q]
    rw [coeff_comp_X_add_C_self (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n).le,
      macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
  have ha_pos := macdonaldLeadCoeff_pos hν ht hlam0 hlam1 n
  have ha_eq : (discreteOrthoPoly (macdonaldWeight ν t lam) n).coeff n =
      macdonaldLeadCoeff ν t lam n := by rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def]
  rw [hLHS, ha_eq] at hexp
  dsimp only [Q] at hexp
  rw [← macdonaldOrthoPoly_def] at hexp
  exact mul_right_cancel₀ ha_pos.ne' (hexp.symm.trans (one_mul _).symm)

lemma discreteInner_macdonaldOrthoPoly_comp_X_add_C_sub_one {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    discreteInner (macdonaldWeight ν t lam)
      ((macdonaldOrthoPoly ν t lam n).comp (X + C c)) (macdonaldOrthoPoly ν t lam (n - 1)) =
      (n : ℝ) * c / macdonaldRecA ν t lam n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let Q : ℝ[X] := (macdonaldOrthoPoly ν t lam (m + 1)).comp (X + C c)
  have hQ : Q.natDegree ≤ m + 1 := (natDegree_comp_X_add_C_le _ c).trans_eq
    (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 (m + 1))
  have hexp := congrArg (fun R : ℝ[X] ↦ R.coeff m) (eq_sum_discreteOrthoPoly_of_natDegree_le hw hQ)
  rw [coeff_finset_sum, Finset.sum_range_succ, Finset.sum_range_succ] at hexp
  have hlow : ∑ j ∈ Finset.range m,
      (C (discreteInner (macdonaldWeight ν t lam) Q
          (discreteOrthoPoly (macdonaldWeight ν t lam) j)) *
        discreteOrthoPoly (macdonaldWeight ν t lam) j).coeff m = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_discreteOrthoPoly hw j]; exact Finset.mem_range.mp hj), mul_zero]
  rw [hlow, zero_add, coeff_C_mul, coeff_C_mul] at hexp
  have hLHS : Q.coeff m =
      macdonaldSubleadCoeff ν t lam (m + 1) +
        ((m + 1 : ℕ) : ℝ) * c * macdonaldLeadCoeff ν t lam (m + 1) := by
    dsimp only [Q]
    rw [coeff_comp_X_add_C_sub_one (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 (m + 1)).le]
    simp [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, macdonaldLeadCoeff_def,
      discreteLeadCoeff_def, macdonaldOrthoPoly_def]
  have hc_self := discreteInner_macdonaldOrthoPoly_comp_X_add_C_self hν ht hlam0 hlam1 c (m + 1)
  rw [macdonaldOrthoPoly_def] at hc_self
  rw [hLHS] at hexp
  dsimp only [Q] at hexp
  rw [macdonaldOrthoPoly_def, hc_self, one_mul] at hexp
  have ha0_eq : (discreteOrthoPoly (macdonaldWeight ν t lam) m).coeff m =
      macdonaldLeadCoeff ν t lam m := by rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def]
  have hb1_eq : (discreteOrthoPoly (macdonaldWeight ν t lam) (m + 1)).coeff m =
      macdonaldSubleadCoeff ν t lam (m + 1) := by
    rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ]
  rw [ha0_eq, hb1_eq] at hexp
  have ha0_pos := macdonaldLeadCoeff_pos hν ht hlam0 hlam1 m
  have ha1_pos := macdonaldLeadCoeff_pos hν ht hlam0 hlam1 (m + 1)
  rw [macdonaldRecA_def, discreteRecA_succ]
  rw [macdonaldLeadCoeff_def] at ha0_pos
  rw [macdonaldLeadCoeff_def] at ha1_pos
  simp only [macdonaldLeadCoeff_def] at hexp
  have hsub : discreteInner (macdonaldWeight ν t lam)
        ((discreteOrthoPoly (macdonaldWeight ν t lam) (m + 1)).comp (X + C c))
        (discreteOrthoPoly (macdonaldWeight ν t lam) m) *
        discreteLeadCoeff (macdonaldWeight ν t lam) m =
      ((m + 1 : ℕ) : ℝ) * c * discreteLeadCoeff (macdonaldWeight ν t lam) (m + 1) := by linarith
  rw [macdonaldOrthoPoly_def, macdonaldOrthoPoly_def]
  field_simp [ha0_pos.ne', ha1_pos.ne']
  linear_combination hsub

lemma discreteInner_timeDerivPoly_self {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
      (timeDerivPoly ν t lam n) =
      deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t / macdonaldLeadCoeff ν t lam n := by
  rw [discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht hlam0 hlam1 n
      ((natDegree_timeDerivPoly_le ν t lam n).trans (by omega)),
    coeff_timeDerivPoly_self,
    coeff_eq_zero_of_natDegree_lt ((natDegree_timeDerivPoly_le ν t lam n).trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((natDegree_timeDerivPoly_le ν t lam n).trans_lt (by omega))]
  ring

/-- Diagonal one-step forward-shift coefficient `c_{n,n} = 1` (`Eq. (2.17)`). -/
theorem forwardShiftCoeff_self {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    forwardShiftCoeff ν t lam n n = 1 := by
  rw [forwardShiftCoeff_eq_discreteInner, ← C_1]
  exact discreteInner_macdonaldOrthoPoly_comp_X_add_C_self hν ht hlam0 hlam1 1 n

/-- Vanishing of superdiagonal one-step coefficients `c_{n,j} = 0` for `n < j`. -/
theorem forwardShiftCoeff_eq_zero_of_lt {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hnj : n < j) :
    forwardShiftCoeff ν t lam n j = 0 := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  rw [forwardShiftCoeff_eq_discreteInner, discreteInner_comm, macdonaldOrthoPoly_def]
  refine discreteInner_discreteOrthoPoly_of_natDegree_lt hw ?_
  rw [← C_1]
  exact (natDegree_comp_X_add_C_le _ 1).trans_lt
    ((natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n).trans_lt hnj)

lemma deriv_tsum_eval_mul_macdonaldWeight {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {R : ℝ → ℝ[X]} (R' : ℝ[X]) {d : ℕ}
    (hdeg : ∀ s : ℝ, (R s).natDegree ≤ d)
    (hcd : ∀ i ≤ d, ContDiffAt ℝ 1 (fun s ↦ (R s).coeff i) t)
    (hderiv : ∀ k : ℕ, deriv (fun s ↦ (R s).eval (k : ℝ)) t = R'.eval (k : ℝ)) :
    deriv (fun s ↦ ∑' k : ℕ, (R s).eval (k : ℝ) * macdonaldWeight ν s lam k) t =
      (∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k) +
      (∑' k : ℕ, (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  have hd := (hasDerivAt_tsum_eval_mul_macdonaldWeight_time hν ht hlam0.le hlam1
    (Eventually.of_forall hdeg) hcd).deriv
  have hsumm_d : Summable (fun k : ℕ ↦
      deriv (fun u ↦ (R u).eval (k : ℝ)) t * macdonaldWeight ν t lam k) := by
    have heq : (fun k : ℕ ↦ deriv (fun u ↦ (R u).eval (k : ℝ)) t * macdonaldWeight ν t lam k) =
        fun k : ℕ ↦ R'.eval (k : ℝ) * macdonaldWeight ν t lam k := by
      ext k; rw [hderiv k]
    rw [heq]; exact summable_eval_mul_weight hw R'
  have hsumm_w : Summable (fun k : ℕ ↦
      (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded
      ((summable_eval_mul_weight hw ((R t).comp (X + 1))).norm.mul_left lam) fun r ↦ ?_
    rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hdiv : lam / ((r + 1 : ℕ) : ℝ) ≤ lam := div_le_self hlam0.le hr1
    calc ‖(R t).eval ((r + 1 : ℕ) : ℝ) *
            (-(lam / ((r + 1 : ℕ) : ℝ)) * macdonaldWeight ν t lam r)‖
        = (lam / ((r + 1 : ℕ) : ℝ)) *
            ‖((R t).comp (X + 1)).eval (r : ℝ) * macdonaldWeight ν t lam r‖ := by
          rw [norm_mul, norm_mul, norm_neg,
            Real.norm_of_nonneg (div_nonneg hlam0.le (by positivity)), norm_mul]
          simp only [eval_comp, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ lam * ‖((R t).comp (X + 1)).eval (r : ℝ) * macdonaldWeight ν t lam r‖ :=
          mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  rw [hd, hsumm_d.tsum_add hsumm_w]
  congr 1; exact tsum_congr fun k ↦ by rw [hderiv k]

/-- Time-derivative decomposition `Eq. (2.19)` for `forwardShiftCoeff ν t lam n j`. -/
theorem forwardShiftCoeff_eq_deriv_sub_add {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n j : ℕ) :
    forwardShiftCoeff ν t lam n j =
      -(1 / lam) * deriv (fun s ↦ ∑' k : ℕ,
        (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) * (k : ℝ) *
          (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν s lam k) t +
      (1 / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k +
      (1 / lam) * ∑' k : ℕ,
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1)) t *
          macdonaldWeight ν t lam k := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  let R : ℝ → ℝ[X] := fun s ↦
    macdonaldOrthoPoly ν s lam n * X * (macdonaldOrthoPoly ν s lam j).comp (X - 1)
  let R' : ℝ[X] :=
    timeDerivPoly ν t lam n * X * (macdonaldOrthoPoly ν t lam j).comp (X - 1) +
    macdonaldOrthoPoly ν t lam n * X * (timeDerivPoly ν t lam j).comp (X - 1)
  have hR_deg : ∀ s : ℝ, (R s).natDegree ≤ n + 1 + j := fun s ↦ by
    calc (R s).natDegree
        ≤ (macdonaldOrthoPoly ν s lam n * X).natDegree +
            ((macdonaldOrthoPoly ν s lam j).comp (X - 1)).natDegree := natDegree_mul_le
      _ ≤ ((macdonaldOrthoPoly ν s lam n).natDegree + (X : ℝ[X]).natDegree) +
            (macdonaldOrthoPoly ν s lam j).natDegree := by
          refine add_le_add natDegree_mul_le ?_
          rw [sub_eq_add_neg, ← C_1, ← C_neg]; exact natDegree_comp_X_add_C_le _ (-1)
      _ ≤ (n + 1) + j := by
          rw [natDegree_X, macdonaldOrthoPoly_def, macdonaldOrthoPoly_def]
          exact add_le_add (add_le_add_left (natDegree_discreteOrthoPoly_le _ n) 1)
            (natDegree_discreteOrthoPoly_le _ j)
  have hR_cd : ∀ i ≤ n + 1 + j, ContDiffAt ℝ 1 (fun s ↦ (R s).coeff i) t := fun i _ ↦
    contDiffAt_coeff_mul_time (fun m ↦ contDiffAt_coeff_mul_time
      (fun r ↦ contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n r)
      (fun _ ↦ contDiffAt_const) m) (fun r ↦ by
        rw [sub_eq_add_neg, ← C_1, ← C_neg]
        exact contDiffAt_coeff_comp_X_add_C_time
          (Eventually.of_forall fun s ↦ by
            rw [macdonaldOrthoPoly_def]; exact natDegree_discreteOrthoPoly_le _ j)
          (fun l _ ↦ contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 j l) (-1) r) i
  have hR_deriv : ∀ k : ℕ, deriv (fun s ↦ (R s).eval (k : ℝ)) t = R'.eval (k : ℝ) := fun k ↦ by
    have hd1 :=
      (hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)).mul_const (k : ℝ)
    have hd2 := hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 j ((k : ℝ) - 1)
    have hd12 : HasDerivAt (fun s ↦ (R s).eval (k : ℝ)) _ t :=
      (hd1.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [R, Pi.mul_apply, eval_mul, eval_X, eval_comp, eval_sub, eval_one])
    rw [hd12.deriv,
      ← (hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)).deriv,
      ← (hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 j ((k : ℝ) - 1)).deriv]
    simp only [R', eval_add, eval_mul, eval_X, eval_comp, eval_sub, eval_one,
      eval_timeDerivPoly hν ht hlam0 hlam1]
  have hderiv := deriv_tsum_eval_mul_macdonaldWeight hν ht hlam0 hlam1 R' hR_deg hR_cd hR_deriv
  have htsum_R : (fun s ↦ ∑' k : ℕ, (R s).eval (k : ℝ) * macdonaldWeight ν s lam k) =
      fun s ↦ ∑' k : ℕ, (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) * (k : ℝ) *
        (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν s lam k :=
    funext fun s ↦ tsum_congr fun k ↦ by
      simp only [R, eval_mul, eval_X, eval_comp, eval_sub, eval_one]
  rw [htsum_R] at hderiv
  have hsumm_w : Summable (fun k : ℕ ↦
      (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun r : ℕ ↦ (R t).eval ((r + 1 : ℕ) : ℝ) *
          deriv (fun u ↦ macdonaldWeight ν u lam (r + 1)) t) =
        fun r : ℕ ↦ (-lam) * (((macdonaldOrthoPoly ν t lam n).comp (X + 1)).eval (r : ℝ) *
          (macdonaldOrthoPoly ν t lam j).eval (r : ℝ) * macdonaldWeight ν t lam r) := by
      ext r; rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
      simp only [R, eval_mul, eval_X, eval_comp, eval_sub, eval_add, eval_one]; push_cast
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr1]; ring
    rw [heq]; exact (summable_eval_mul_eval_mul_weight hw _ _).mul_left (-lam)
  have hterm_w : (1 / lam) * ∑' k : ℕ,
      (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t =
      -forwardShiftCoeff ν t lam n j := by
    rw [hsumm_w.tsum_eq_zero_add]
    simp only [R, eval_mul, eval_X, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [forwardShiftCoeff_def, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun r ↦ ?_
    rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
    simp only [eval_comp, eval_sub, eval_X, eval_one]; push_cast
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hlam0.ne', hr1]; ring
  have h1 : Summable (fun k : ℕ ↦
      (timeDerivPoly ν t lam n * X *
        ((macdonaldOrthoPoly ν t lam j).comp (X - 1))).eval (k : ℝ) *
        macdonaldWeight ν t lam k) := summable_eval_mul_weight hw _
  have h2 : Summable (fun k : ℕ ↦
      (macdonaldOrthoPoly ν t lam n * X *
        ((timeDerivPoly ν t lam j).comp (X - 1))).eval (k : ℝ) *
        macdonaldWeight ν t lam k) := summable_eval_mul_weight hw _
  have hterm_R' : ∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k =
      (∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
        (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k) +
      (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1)) t *
        macdonaldWeight ν t lam k) := by
    have heq : (fun k : ℕ ↦ R'.eval (k : ℝ) * macdonaldWeight ν t lam k) =
        fun k : ℕ ↦
          ((timeDerivPoly ν t lam n * X *
              ((macdonaldOrthoPoly ν t lam j).comp (X - 1))).eval (k : ℝ) *
            macdonaldWeight ν t lam k) +
          ((macdonaldOrthoPoly ν t lam n * X *
              ((timeDerivPoly ν t lam j).comp (X - 1))).eval (k : ℝ) *
            macdonaldWeight ν t lam k) :=
      funext fun k ↦ by simp only [R', eval_add]; ring
    rw [heq, h1.tsum_add h2]
    congr 1 <;> exact tsum_congr fun k ↦ by
      simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one,
        eval_timeDerivPoly hν ht hlam0 hlam1]
  rw [hderiv, hterm_R']
  simp only [one_div] at hterm_w ⊢
  linear_combination hterm_w

/-- Sub-subdiagonal formula `Eq. (2.20)` for `forwardShiftCoeff ν t lam n j` when `j + 1 < n`. -/
theorem forwardShiftCoeff_eq_tsum_deriv {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j + 1 < n) :
    forwardShiftCoeff ν t lam n j =
      (1 / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k := by
  rw [forwardShiftCoeff_eq_deriv_sub_add hν ht hlam0 hlam1 n j]
  have h1 : deriv (fun s ↦ ∑' k : ℕ,
      (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) * (k : ℝ) *
        (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν s lam k) t = 0 := by
    have hev : (fun s ↦ ∑' k : ℕ,
        (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) * (k : ℝ) *
          (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      have hws := isAdmissibleDiscreteWeight_macdonaldWeight hν hs.le hlam0 hlam1
      have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν s lam n).eval (k : ℝ) * (k : ℝ) *
            (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν s lam k) =
          discreteInner (macdonaldWeight ν s lam) (macdonaldOrthoPoly ν s lam n)
            (X * (macdonaldOrthoPoly ν s lam j).comp (X - 1)) := by
        rw [discreteInner_def]
        exact tsum_congr fun k ↦ by
          simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]; ring
      rw [heq, macdonaldOrthoPoly_def]
      refine discreteInner_discreteOrthoPoly_of_natDegree_lt hws ?_
      have hdeg_s : ((macdonaldOrthoPoly ν s lam j).comp (X - 1)).natDegree ≤ j := by
        rw [sub_eq_add_neg, ← C_1, ← C_neg, macdonaldOrthoPoly_def]
        exact (natDegree_comp_X_add_C_le _ (-1)).trans (natDegree_discreteOrthoPoly_le _ j)
      calc (X * (macdonaldOrthoPoly ν s lam j).comp (X - 1)).natDegree
          ≤ (X : ℝ[X]).natDegree + ((macdonaldOrthoPoly ν s lam j).comp (X - 1)).natDegree :=
            natDegree_mul_le
        _ ≤ 1 + j := by rw [natDegree_X]; exact add_le_add_right hdeg_s 1
        _ < n := by omega
    rw [hev.deriv_eq, deriv_const]
  have h2 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1)) t *
      macdonaldWeight ν t lam k = 0 := by
    have hwt := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
    have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam j).eval ((k : ℝ) - 1)) t *
          macdonaldWeight ν t lam k) =
        discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n)
          (X * (timeDerivPoly ν t lam j).comp (X - 1)) := by
      rw [discreteInner_def]
      exact tsum_congr fun k ↦ by
        simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one,
          eval_timeDerivPoly hν ht hlam0 hlam1]
        ring
    rw [heq, macdonaldOrthoPoly_def]
    refine discreteInner_discreteOrthoPoly_of_natDegree_lt hwt ?_
    have hdeg_td : ((timeDerivPoly ν t lam j).comp (X - 1)).natDegree ≤ j := by
      rw [sub_eq_add_neg, ← C_1, ← C_neg]
      exact (natDegree_comp_X_add_C_le _ (-1)).trans (natDegree_timeDerivPoly_le ν t lam j)
    calc (X * (timeDerivPoly ν t lam j).comp (X - 1)).natDegree
        ≤ (X : ℝ[X]).natDegree + ((timeDerivPoly ν t lam j).comp (X - 1)).natDegree :=
          natDegree_mul_le
      _ ≤ 1 + j := by rw [natDegree_X]; exact add_le_add_right hdeg_td 1
      _ < n := by omega
  rw [h1, h2]; ring

/-- Adjacent-degree shifted inner product `Eq. (2.21)`:
`∑' k, P_n(k) * k * P_{n-1}(k - 1) * ω_k = A_n` for `1 ≤ n`. -/
theorem tsum_eval_macdonaldOrthoPoly_mul_self_pred {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
      (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) *
      macdonaldWeight ν t lam k = macdonaldRecA ν t lam n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let Q : ℝ[X] := X * (macdonaldOrthoPoly ν t lam m).comp (X - 1)
  have hQ_deg : Q.natDegree ≤ m + 1 := by
    calc Q.natDegree
        ≤ (X : ℝ[X]).natDegree + ((macdonaldOrthoPoly ν t lam m).comp (X - 1)).natDegree :=
          natDegree_mul_le
      _ ≤ 1 + m := by
          rw [natDegree_X, sub_eq_add_neg, ← C_1, ← C_neg]
          exact add_le_add_right ((natDegree_comp_X_add_C_le _ (-1)).trans_eq
            (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 m)) 1
      _ = m + 1 := by omega
  have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 1)).eval (k : ℝ) * (k : ℝ) *
      (macdonaldOrthoPoly ν t lam m).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k) =
      discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam (m + 1)) Q := by
    rw [discreteInner_def]
    exact tsum_congr fun k ↦ by
      simp only [Q, eval_mul, eval_X, eval_comp, eval_sub, eval_one]; ring
  rw [heq, discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht hlam0 hlam1 (m + 1)
    (hQ_deg.trans (by omega))]
  have hc1 : Q.coeff (m + 1) = macdonaldLeadCoeff ν t lam m := by
    dsimp only [Q]
    rw [coeff_X_mul, sub_eq_add_neg, ← C_1, ← C_neg,
      coeff_comp_X_add_C_self (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 m).le,
      macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
  have hc2 : Q.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc3 : Q.coeff (m + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hc1, hc2, hc3, macdonaldRecA_def, discreteRecA_succ, macdonaldLeadCoeff_def,
    macdonaldLeadCoeff_def]
  ring

/-- Derivative-shifted inner product `Eq. (2.22)`:
`∑' k, P_n(k) * k * ∂_t P_{n-1}(k - 1) * ω_k = (1 / a_n) * ∂_t a_{n-1}` for `1 ≤ n`. -/
theorem tsum_eval_macdonaldOrthoPoly_mul_deriv_pred {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam (n - 1)).eval ((k : ℝ) - 1)) t *
      macdonaldWeight ν t lam k =
      (1 / macdonaldLeadCoeff ν t lam n) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam (n - 1)) t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let Q : ℝ[X] := X * (timeDerivPoly ν t lam m).comp (X - 1)
  have hQ_deg : Q.natDegree ≤ m + 1 := by
    calc Q.natDegree ≤ (X : ℝ[X]).natDegree + ((timeDerivPoly ν t lam m).comp (X - 1)).natDegree :=
          natDegree_mul_le
      _ ≤ 1 + m := by
          rw [natDegree_X, sub_eq_add_neg, ← C_1, ← C_neg]
          exact add_le_add_right ((natDegree_comp_X_add_C_le _ (-1)).trans
            (natDegree_timeDerivPoly_le ν t lam m)) 1
      _ = m + 1 := by omega
  have heq : (∑' k : ℕ, (macdonaldOrthoPoly ν t lam (m + 1)).eval (k : ℝ) * (k : ℝ) *
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 1)) t *
      macdonaldWeight ν t lam k) =
      discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam (m + 1)) Q := by
    rw [discreteInner_def]
    exact tsum_congr fun k ↦ by
      simp only [Q, eval_mul, eval_X, eval_comp, eval_sub, eval_one,
        eval_timeDerivPoly hν ht hlam0 hlam1]
      ring
  rw [heq, discreteInner_macdonaldOrthoPoly_of_natDegree_le_add_two hν ht.le hlam0 hlam1 (m + 1)
    (hQ_deg.trans (by omega))]
  have hc1 : Q.coeff (m + 1) = deriv (fun s ↦ macdonaldLeadCoeff ν s lam m) t := by
    dsimp only [Q]
    rw [coeff_X_mul, sub_eq_add_neg, ← C_1, ← C_neg,
      coeff_comp_X_add_C_self (natDegree_timeDerivPoly_le ν t lam m),
      coeff_timeDerivPoly_self]
  have hc2 : Q.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc3 : Q.coeff (m + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hc1, hc2, hc3]; ring

/-- Subdiagonal one-step coefficient identity `Eq. (2.23)` for `1 ≤ n`. -/
theorem forwardShiftCoeff_sub_one_eq_add {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    forwardShiftCoeff ν t lam n (n - 1) =
      (1 / lam) * (macdonaldRecA ν t lam n / macdonaldLeadCoeff ν t lam n) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t +
      (1 / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
          (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) *
          macdonaldWeight ν t lam k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, forwardShiftCoeff_eq_deriv_sub_add hν ht hlam0 hlam1 (m + 1) m]
  have hev : (fun s ↦ ∑' k : ℕ,
      (macdonaldOrthoPoly ν s lam (m + 1)).eval (k : ℝ) * (k : ℝ) *
        (macdonaldOrthoPoly ν s lam m).eval ((k : ℝ) - 1) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
      fun s ↦ macdonaldLeadCoeff ν s lam m / macdonaldLeadCoeff ν s lam (m + 1) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have h21 := tsum_eval_macdonaldOrthoPoly_mul_self_pred hν hs.le hlam0 hlam1
      (n := m + 1) (by omega)
    simpa [macdonaldRecA_def, discreteRecA_succ, macdonaldLeadCoeff_def] using h21
  have hda0 := (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 m).hasDerivAt
  have hda1 := (differentiableAt_macdonaldLeadCoeff_time hν ht hlam0 hlam1 (m + 1)).hasDerivAt
  have ha1_ne := (macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 1)).ne'
  have hd_quot := ((hda0.div hda1 ha1_ne).congr_of_eventuallyEq hev).deriv
  have h22 := tsum_eval_macdonaldOrthoPoly_mul_deriv_pred hν ht hlam0 hlam1 (n := m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h22
  rw [macdonaldLeadCoeff_def] at ha1_ne
  rw [hd_quot, h22, macdonaldRecA_def, discreteRecA_succ, macdonaldLeadCoeff_def,
    macdonaldLeadCoeff_def]
  have ha1_ne' : discreteLeadCoeff (macdonaldWeight ν t lam) (1 + m) ≠ 0 := by
    rw [add_comm]; exact ha1_ne
  field_simp [hlam0.ne', ha1_ne']; ring

lemma summable_deriv_eval_mul_eval_weight {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (P : ℝ[X]) :
    Summable (fun k : ℕ ↦
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        P.eval (k : ℝ) * macdonaldWeight ν t lam k) := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
  have heq : (fun k : ℕ ↦ deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        P.eval (k : ℝ) * macdonaldWeight ν t lam k) =
      fun k : ℕ ↦ (timeDerivPoly ν t lam n * P).eval (k : ℝ) * macdonaldWeight ν t lam k := by
    ext k; simp only [eval_mul, eval_timeDerivPoly hν ht hlam0 hlam1]
  rw [heq]; exact summable_eval_mul_weight hw _

/-- Lower-degree Christoffel–Darboux expansion `Eq. (2.24)` for `2 ≤ n` and `x ≠ k - 1`. -/
theorem sum_forwardShiftCoeff_mul_eval {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ (k : ℝ) - 1) :
    ∑ j ∈ Finset.range (n - 1),
        forwardShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
      (macdonaldRecA ν t lam (n - 1) / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * macdonaldWeight ν t lam k / (x - (k : ℝ) + 1)) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 1) -
            (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1)) := by
  have hsum_j : ∑ j ∈ Finset.range (n - 1),
      forwardShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
      (1 / lam) * ∑' k : ℕ, ∑ j ∈ Finset.range (n - 1),
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k *
          (macdonaldOrthoPoly ν t lam j).eval x := by
    have h1 : ∑ j ∈ Finset.range (n - 1),
        forwardShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
        (1 / lam) * ∑ j ∈ Finset.range (n - 1), ∑' k : ℕ,
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k *
            (macdonaldOrthoPoly ν t lam j).eval x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
      rw [forwardShiftCoeff_eq_tsum_deriv hν ht hlam0 hlam1 hj', mul_assoc, ← tsum_mul_right]
    rw [h1]; congr 1
    refine (Summable.tsum_finsetSum fun j _ ↦ ?_).symm
    refine (summable_deriv_eval_mul_eval_weight hν ht hlam0 hlam1 n
      (X * (macdonaldOrthoPoly ν t lam j).comp (X - 1) *
        C ((macdonaldOrthoPoly ν t lam j).eval x))).congr fun k ↦ ?_
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one, eval_C]; ring
  rw [hsum_j, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hcd := sum_eval_macdonaldOrthoPoly_mul_eq_div hν ht.le hlam0 hlam1 (n - 2) (hx k)
  have hn2 : (n - 2) + 1 = n - 1 := by omega
  rw [hn2] at hcd
  have hfac : ∑ j ∈ Finset.range (n - 1),
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
        (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k *
        (macdonaldOrthoPoly ν t lam j).eval x =
      (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
        macdonaldWeight ν t lam k) *
      ∑ j ∈ Finset.range (n - 1),
        (macdonaldOrthoPoly ν t lam j).eval x *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hfac, hcd]
  have hden : x - (k : ℝ) + 1 ≠ 0 := fun h0 ↦ hx k (by linarith)
  have hden' : x - ((k : ℝ) - 1) = x - (k : ℝ) + 1 := by ring
  rw [hden']
  field_simp [hlam0.ne', hden]

/-! ### Theorem 2 `(2.25)`, Corollaries 2–3 `(2.26)`, `(2.28)`, and norm identities
`(2.29)`–`(2.32)` -/

/-- Closed-form subdiagonal coefficient `c_{n, n - 1} = n / A_n` for `1 ≤ n` (**Corollary 2**). -/
theorem forwardShiftCoeff_sub_one {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    forwardShiftCoeff ν t lam n (n - 1) = (n : ℝ) / macdonaldRecA ν t lam n := by
  rw [forwardShiftCoeff_eq_discreteInner, ← C_1]
  simpa using discreteInner_macdonaldOrthoPoly_comp_X_add_C_sub_one hν ht hlam0 hlam1 1 hn

/-- **Corollary 2** (`Eq. (2.26)`): for `1 ≤ n`,
`∑' k, ∂_t P_n(k) * k * P_{n-1}(k - 1) * ω_k = lam * n / A_n - (A_n / a_n) * ∂_t a_n`. -/
theorem tsum_deriv_macdonaldOrthoPoly_mul_rec_eq {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
      (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k =
      lam * (n : ℝ) / macdonaldRecA ν t lam n -
        (macdonaldRecA ν t lam n / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by
  have h1 := forwardShiftCoeff_sub_one hν ht.le hlam0 hlam1 hn
  have h2 := forwardShiftCoeff_sub_one_eq_add hν ht hlam0 hlam1 hn
  rw [h1] at h2
  have hmul := congrArg (lam * ·) h2
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hA_ne : macdonaldRecA ν t lam n ≠ 0 := by
    have hp := macdonaldRecA_succ_pos hν ht.le hlam0 hlam1 (n - 1)
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at hp
    exact hp.ne'
  field_simp [hlam_ne, hA_ne] at hmul ⊢
  linear_combination -hmul

/-- Pole-free polynomial form of **Theorem 2** valid for all `x : ℝ` and `2 ≤ n`. -/
theorem eval_macdonaldOrthoPoly_add_one_poleFree {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 1) =
      (macdonaldOrthoPoly ν t lam n).eval x +
      (macdonaldRecA ν t lam n / (lam * macdonaldLeadCoeff ν t lam n)) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t *
        (macdonaldOrthoPoly ν t lam (n - 1)).eval x +
      (1 / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * macdonaldWeight ν t lam k) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) +
            ∑ j ∈ Finset.range (n - 1),
              (macdonaldOrthoPoly ν t lam j).eval x *
                (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1)) := by
  have hn_split : n + 1 = (n - 1) + 1 + 1 := by omega
  rw [eval_macdonaldOrthoPoly_add_one_eq_sum hν ht.le hlam0 hlam1 n x, hn_split,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1, forwardShiftCoeff_self hν ht.le hlam0 hlam1 n, one_mul,
    forwardShiftCoeff_sub_one_eq_add hν ht hlam0 hlam1 (by omega)]
  have hsum_low : ∑ j ∈ Finset.range (n - 1),
      forwardShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
      (1 / lam) * ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * macdonaldWeight ν t lam k) *
        ∑ j ∈ Finset.range (n - 1), (macdonaldOrthoPoly ν t lam j).eval x *
          (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) := by
    have h1 : ∑ j ∈ Finset.range (n - 1),
        forwardShiftCoeff ν t lam n j * (macdonaldOrthoPoly ν t lam j).eval x =
        (1 / lam) * ∑ j ∈ Finset.range (n - 1), ∑' k : ℕ,
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t * (k : ℝ) *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1) * macdonaldWeight ν t lam k *
            (macdonaldOrthoPoly ν t lam j).eval x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j + 1 < n := by have := Finset.mem_range.mp hj; omega
      rw [forwardShiftCoeff_eq_tsum_deriv hν ht hlam0 hlam1 hj', mul_assoc, ← tsum_mul_right]
    rw [h1]; congr 1
    rw [← Summable.tsum_finsetSum fun j _ ↦ ?_]
    · refine tsum_congr fun k ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · refine (summable_deriv_eval_mul_eval_weight hν ht hlam0 hlam1 n
        (X * (macdonaldOrthoPoly ν t lam j).comp (X - 1) *
          C ((macdonaldOrthoPoly ν t lam j).eval x))).congr fun k ↦ ?_
      simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one, eval_C]; ring
  rw [hsum_low]
  have hs1 : Summable (fun k : ℕ ↦ deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
      ((k : ℝ) * macdonaldWeight ν t lam k) *
      ∑ j ∈ Finset.range (n - 1), (macdonaldOrthoPoly ν t lam j).eval x *
        (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1)) := by
    refine (summable_deriv_eval_mul_eval_weight hν ht hlam0 hlam1 n
      (X * ∑ j ∈ Finset.range (n - 1), C ((macdonaldOrthoPoly ν t lam j).eval x) *
        (macdonaldOrthoPoly ν t lam j).comp (X - 1))).congr fun k ↦ ?_
    simp only [eval_mul, eval_X, eval_finset_sum, eval_C, eval_comp, eval_sub, eval_one]; ring
  have hs2 : Summable (fun k : ℕ ↦ deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
      (k : ℝ) * (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) *
      macdonaldWeight ν t lam k * (macdonaldOrthoPoly ν t lam (n - 1)).eval x) := by
    refine (summable_deriv_eval_mul_eval_weight hν ht hlam0 hlam1 n
      (X * (macdonaldOrthoPoly ν t lam (n - 1)).comp (X - 1) *
        C ((macdonaldOrthoPoly ν t lam (n - 1)).eval x))).congr fun k ↦ ?_
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one, eval_C]; ring
  have hcomb : (1 / lam) *
        (∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * macdonaldWeight ν t lam k) *
          ∑ j ∈ Finset.range (n - 1), (macdonaldOrthoPoly ν t lam j).eval x *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1)) +
      (1 / lam) * ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        (k : ℝ) * (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) *
        macdonaldWeight ν t lam k * (macdonaldOrthoPoly ν t lam (n - 1)).eval x =
      (1 / lam) * ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * macdonaldWeight ν t lam k) *
        ((macdonaldOrthoPoly ν t lam (n - 1)).eval x *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1) +
          ∑ j ∈ Finset.range (n - 1), (macdonaldOrthoPoly ν t lam j).eval x *
            (macdonaldOrthoPoly ν t lam j).eval ((k : ℝ) - 1)) := by
    rw [← mul_add, ← hs1.tsum_add hs2]
    exact congrArg (1 / lam * ·) (tsum_congr fun k ↦ by ring)
  rw [add_mul, mul_assoc (1 / lam) (∑' k : ℕ, _), ← tsum_mul_right]
  linear_combination hcomb

/-- **Theorem 2** (`Eq. (2.25)`): for `2 ≤ n` and `∀ k : ℕ, x ≠ (k : ℝ) - 1`,
`P_n(x + 1)` expressed via the Christoffel–Darboux kernel and `∂_t P_n(k)`. -/
theorem eval_macdonaldOrthoPoly_add_one {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ (k : ℝ) - 1) :
    (macdonaldOrthoPoly ν t lam n).eval (x + 1) =
      (macdonaldOrthoPoly ν t lam n).eval x +
      (macdonaldRecA ν t lam n / (lam * macdonaldLeadCoeff ν t lam n)) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t *
        (macdonaldOrthoPoly ν t lam (n - 1)).eval x +
      (1 / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * macdonaldWeight ν t lam k / (x - (k : ℝ) + 1)) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval x *
              (macdonaldRecA ν t lam (n - 1) *
                (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 1) +
               (x - (k : ℝ) + 1) *
                (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1)) -
            macdonaldRecA ν t lam (n - 1) *
              (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1)) := by
  rw [eval_macdonaldOrthoPoly_add_one_poleFree hν ht hlam0 hlam1 hn x]
  congr 2; refine tsum_congr fun k ↦ ?_
  have hcd := sum_eval_macdonaldOrthoPoly_mul_eq_div hν ht.le hlam0 hlam1 (n - 2) (hx k)
  have hn2 : (n - 2) + 1 = n - 1 := by omega
  rw [hn2] at hcd
  rw [hcd]
  have hden : x - (k : ℝ) + 1 ≠ 0 := fun h0 ↦ hx k (by linarith)
  have hden' : x - ((k : ℝ) - 1) = x - (k : ℝ) + 1 := by ring
  rw [hden']
  field_simp [hden]; ring

/-- **Corollary 3** (`Eq. (2.28)`): forward difference `Δ P_n(x)` for `2 ≤ n` and `x ≠ k - 1`. -/
theorem forwardDiff_eval_macdonaldOrthoPoly {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ (k : ℝ) - 1) :
    forwardDiff (fun y ↦ (macdonaldOrthoPoly ν t lam n).eval y) x =
      ((n : ℝ) / macdonaldRecA ν t lam n) * (macdonaldOrthoPoly ν t lam (n - 1)).eval x +
      (macdonaldRecA ν t lam (n - 1) / lam) * ∑' k : ℕ,
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * macdonaldWeight ν t lam k / (x - (k : ℝ) + 1)) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 1) -
            (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 1)) := by
  rw [forwardDiff_def, eval_macdonaldOrthoPoly_add_one_eq_sum hν ht.le hlam0 hlam1 n x]
  have hn_split : n + 1 = (n - 1) + 1 + 1 := by omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn_split, Finset.sum_range_succ, Finset.sum_range_succ, hn1,
    forwardShiftCoeff_self hν ht.le hlam0 hlam1 n,
    forwardShiftCoeff_sub_one hν ht.le hlam0 hlam1 (by omega),
    sum_forwardShiftCoeff_mul_eval hν ht hlam0 hlam1 hn hx]
  ring

/-- Weight-derivative squared-norm identity `Eq. (2.29)`:
`∑' k, P_n(k)^2 * ∂_t ω_k = -(2 / a_n) * ∂_t a_n`. -/
theorem tsum_sq_eval_macdonaldOrthoPoly_mul_deriv_weight {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
      deriv (fun u ↦ macdonaldWeight ν u lam k) t =
      -(2 / macdonaldLeadCoeff ν t lam n) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by
  let R : ℝ → ℝ[X] := fun s ↦ (macdonaldOrthoPoly ν s lam n) ^ 2
  let R' : ℝ[X] := C (2 : ℝ) * macdonaldOrthoPoly ν t lam n * timeDerivPoly ν t lam n
  have hR_deg : ∀ s : ℝ, (R s).natDegree ≤ 2 * n := fun s ↦
    natDegree_pow_le.trans (by
      rw [macdonaldOrthoPoly_def]; exact Nat.mul_le_mul_left 2 (natDegree_discreteOrthoPoly_le _ n))
  have hR_cd : ∀ i ≤ 2 * n, ContDiffAt ℝ 1 (fun s ↦ (R s).coeff i) t := fun i _ ↦ by
    simpa only [R, sq] using contDiffAt_coeff_mul_time
      (contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n)
      (contDiffAt_coeff_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n) i
  have hR_deriv : ∀ k : ℕ, deriv (fun s ↦ (R s).eval (k : ℝ)) t = R'.eval (k : ℝ) := fun k ↦ by
    have hd := hasDerivAt_eval_macdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)
    have hd2 : HasDerivAt (fun s ↦ (R s).eval (k : ℝ)) _ t :=
      (hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [R, sq])
    rw [hd2.deriv, ← hd.deriv]
    simp only [R', eval_mul, eval_C, eval_timeDerivPoly hν ht hlam0 hlam1]; ring
  have hderiv := deriv_tsum_eval_mul_macdonaldWeight hν ht hlam0 hlam1 R' hR_deg hR_cd hR_deriv
  have hev : (fun s ↦ ∑' k : ℕ, (R s).eval (k : ℝ) * macdonaldWeight ν s lam k) =ᶠ[𝓝 t]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    have h1 := discreteInner_macdonaldOrthoPoly hν hs.le hlam0 hlam1 n n
    simp only [↓reduceIte, discreteInner_def] at h1
    simpa [R, sq] using h1
  rw [hev.deriv_eq, deriv_const] at hderiv
  have hR'_sum : ∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k =
      (2 / macdonaldLeadCoeff ν t lam n) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by
    have heq : (∑' k : ℕ, R'.eval (k : ℝ) * macdonaldWeight ν t lam k) =
        2 * discreteInner (macdonaldWeight ν t lam)
          (macdonaldOrthoPoly ν t lam n) (timeDerivPoly ν t lam n) := by
      rw [discreteInner_def, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by simp only [R', eval_mul, eval_C]; ring
    rw [heq, discreteInner_timeDerivPoly_self hν ht.le hlam0 hlam1 n]; ring
  have hR_t : (fun k : ℕ ↦ (R t).eval (k : ℝ) * deriv (fun u ↦ macdonaldWeight ν u lam k) t) =
      fun k : ℕ ↦ ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ macdonaldWeight ν u lam k) t := funext fun k ↦ by simp [R]
  rw [hR'_sum, hR_t] at hderiv
  linarith

end Papers.arxiv_2107_00943

end
