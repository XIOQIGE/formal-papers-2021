module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import TauCeti.Probability.Distributions.Binomial.Tail
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cauchy Contour Integrals and Incomplete Beta Representations

This module formalizes the Cauchy contour-integral representations of the shifted Stirling
distribution sums $S'_{n+1,m+1}(\theta)$ and $T'_{n+1,m+1}(\theta)$, the complex saddle-point
phase representation in terms of $\phi(z)$, and the integral, reflection, binomial-tail, and
contour-integral representations of the regularized incomplete beta function $I_x(p, q)$ in
Section 3 of Swaine L. Chen and Nico M. Temme (`arXiv:2111.11221v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11221.circleIntegral_zpow_div_sub`: partial-fraction evaluation of
  $\oint_{|z|=\rho} z^k / (z^m (z - w))\,dz$ and $\oint_{|z|=\rho} z^k / (z^m (w - z))\,dz$.
* `Papers.arxiv_2111_11221.ascPochhammer_eval_add_one`: shifted rising Pochhammer expansion
  $(z + 1)_n = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n+1}{k+1} z^k$.
* `Papers.arxiv_2111_11221.stirlingSumS_succ_eq_circleIntegral` /
  `Papers.arxiv_2111_11221.stirlingSumT_succ_eq_circleIntegral`: Cauchy contour representations
  of $S'_{n+1,m+1}(\theta)$ ($\rho > \theta$) and $T'_{n+1,m+1}(\theta)$ ($\rho < \theta$).
* `Papers.arxiv_2111_11221.complexPhi` / `exp_complexPhi_eq` /
  `stirlingSumS_succ_eq_phase_circleIntegral`: complex phase function $\phi(z)$ and phase contour
  integral representation of $S'_{n+1,m+1}(\theta)$.
* `Papers.arxiv_2111_11221.regularizedIncompleteBeta_integral_and_beta` /
  `regularizedIncompleteBeta_tau_eq_sum` / `regularizedIncompleteBeta_inv_tau_eq_sum`: Euler
  integral, reflection, and finite binomial-sum representations of $I_x(p, q)$.
* `Papers.arxiv_2111_11221.regularizedIncompleteBeta_eq_circleIntegral_gt` /
  `regularizedIncompleteBeta_sub_one_eq_circleIntegral_lt` / `choose_pred_eq_circleIntegral`:
  contour representations of $I_{\tau/(1+\tau)}(m, n - m + 1)$ and $\binom{n}{m-1}$.

## Source correspondence

* `SumAsy02-Rev.tex`, ``, ``,
  ``–``, ``,
  ``–`` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Polynomial

/-! ### Partial-fraction Cauchy contour integrals -/

private lemma circleIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (circleIntegrable_sum s f c R fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sphere_zero_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) ρ) : z ≠ 0 := fun h0 ↦ by
  rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
  exact hρ.ne hz

private lemma geom_sum_pow_sub_pow (r : ℕ) (z w : ℂ) :
    (∑ j ∈ Finset.range (r + 1), w ^ j * z ^ (r - j)) * (z - w) =
      z ^ (r + 1) - w ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hshift : (∑ j ∈ Finset.range (r + 1), w ^ (j + 1) * z ^ (r + 1 - (j + 1))) =
        w * ∑ j ∈ Finset.range (r + 1), w ^ j * z ^ (r - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_sub_succ_eq_sub, pow_succ']
      ring
    rw [hshift, pow_zero, one_mul, Nat.sub_zero, add_mul, mul_assoc, ih]
    ring

private lemma inv_pow_mul_sub_eq (r : ℕ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z - w ≠ 0) :
    1 / (z ^ (r + 1) * (z - w)) =
      (1 / w ^ (r + 1)) * (z - w)⁻¹ -
        ∑ j ∈ Finset.range (r + 1), (w ^ j / w ^ (r + 1)) * (z - 0) ^ (-((j : ℤ) + 1)) := by
  have hsum : ∑ j ∈ Finset.range (r + 1), (w ^ j / w ^ (r + 1)) * (z - 0) ^ (-((j : ℤ) + 1)) =
      (∑ j ∈ Finset.range (r + 1), w ^ j * z ^ (r - j)) / (w ^ (r + 1) * z ^ (r + 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : z ^ (r + 1) = z ^ (r - j) * z ^ (j + 1) := by
      rw [← pow_add, show r - j + (j + 1) = r + 1 by omega]
    have hexp : (z - 0) ^ (-((j : ℤ) + 1)) = (z ^ (j + 1))⁻¹ := by
      rw [sub_zero, show -((j : ℤ) + 1) = -(((j + 1 : ℕ) : ℤ)) by push_cast; ring,
        zpow_neg, zpow_natCast]
    rw [hexp, hpow]
    field_simp
  rw [hsum]
  have hgeom := geom_sum_pow_sub_pow r z w
  field_simp
  linear_combination hgeom

private lemma circleIntegral_pow_div_sub_of_lt {k m : ℕ} (hkm : k < m) {w : ℂ} (hw0 : w ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hw_ne : ‖w‖ ≠ ρ) :
    (∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) =
      (1 / w ^ (m - k)) * (∮ z in C(0, ρ), (z - w)⁻¹) -
        (2 * (Real.pi : ℂ) * Complex.I) / w ^ (m - k) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m - k = r + 1 := ⟨m - k - 1, by omega⟩
  have hm_eq : m = k + (r + 1) := by omega
  have hzw_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, z - w ≠ 0 := fun z hz hsub ↦ by
    rw [sub_eq_zero.mp hsub, mem_sphere_zero_iff_norm] at hz
    exact hw_ne hz
  have hcongr : Set.EqOn (fun z : ℂ ↦ z ^ k / (z ^ m * (z - w)))
      (fun z : ℂ ↦ (1 / w ^ (r + 1)) * (z - w)⁻¹ -
        ∑ j ∈ Finset.range (r + 1), (w ^ j / w ^ (r + 1)) * (z - 0) ^ (-((j : ℤ) + 1)))
      (Metric.sphere (0 : ℂ) ρ) := fun z hz ↦ by
    dsimp only
    have hz0 : z ≠ 0 := sphere_zero_ne_zero hρ hz
    have hred : z ^ k / (z ^ m * (z - w)) = 1 / (z ^ (r + 1) * (z - w)) := by
      rw [hm_eq, pow_add]; field_simp
    rw [hred, inv_pow_mul_sub_eq r hz0 hw0 (hzw_sphere z hz)]
  rw [circleIntegral.integral_congr hρ.le hcongr, hr]
  have hint1 : CircleIntegrable (fun z : ℂ ↦ (1 / w ^ (r + 1)) * (z - w)⁻¹) 0 ρ :=
    (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz hsub ↦
      hzw_sphere z hz (by simpa using hsub)).const_mul _ |>.circleIntegrable hρ.le
  have hint_term : ∀ j ∈ Finset.range (r + 1),
      CircleIntegrable (fun z : ℂ ↦ (w ^ j / w ^ (r + 1)) * (z - 0) ^ (-((j : ℤ) + 1))) 0 ρ :=
    fun j _ ↦ (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _ fun z hz ↦
      Or.inl (by simpa using sphere_zero_ne_zero hρ hz)).const_mul _ |>.circleIntegrable hρ.le
  rw [circleIntegral.integral_sub hint1 (circleIntegrable_sum _ _ _ _ hint_term),
    circleIntegral.integral_const_mul, circleIntegral_sum _ _ _ _ hint_term,
    Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range r,
      (∮ z in C(0, ρ), (w ^ (j + 1) / w ^ (r + 1)) * (z - 0) ^ (-(((j + 1 : ℕ) : ℤ) + 1))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  rw [htail, zero_add, pow_zero, circleIntegral.integral_const_mul,
    show -(((0 : ℕ) : ℤ) + 1) = -1 by norm_num]
  simp_rw [zpow_neg_one]
  rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hρ)]
  ring

/-- Cauchy contour evaluation of `z ^ k / (z ^ m * (z - w))` around `C(0, ρ)` when `0 < ‖w‖ < ρ`:
the poles at `z = w` and `z = 0` cancel for `k < m`, leaving `(2πi) w ^ (k - m)` for `m ≤ k`. -/
theorem circleIntegral_zpow_div_sub_of_norm_lt (k m : ℕ) {w : ℂ} (hw0 : w ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ‖w‖ < ρ) :
    (∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) =
      if m ≤ k then (2 * (Real.pi : ℂ) * Complex.I) * w ^ (k - m) else 0 := by
  have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ := by simpa using hw
  split_ifs with hmk
  · have hcongr : Set.EqOn (fun z : ℂ ↦ z ^ k / (z ^ m * (z - w)))
        (fun z : ℂ ↦ (z - w)⁻¹ • z ^ (k - m)) (Metric.sphere (0 : ℂ) ρ) := fun z hz ↦ by
      dsimp only [smul_eq_mul]
      have hz0 : z ≠ 0 := sphere_zero_ne_zero hρ hz
      rw [show z ^ k = z ^ (k - m) * z ^ m by rw [← pow_add, Nat.sub_add_cancel hmk]]
      by_cases hzw : z - w = 0 <;> [simp [hzw]; field_simp]
    rw [circleIntegral.integral_congr hρ.le hcongr]
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (k - m)) (Metric.closedBall 0 ρ) :=
      (differentiable_id.pow (k - m)).differentiableOn
    simpa [smul_eq_mul] using hd.circleIntegral_sub_inv_smul hw_ball
  · rw [circleIntegral_pow_div_sub_of_lt (not_le.mp hmk) hw0 hρ hw.ne,
      circleIntegral.integral_sub_inv_of_mem_ball hw_ball]
    ring

/-- Cauchy contour evaluation of `z ^ k / (z ^ m * (z - w))` around `C(0, ρ)` when `0 < ρ < ‖w‖`:
only the pole at `z = 0` lies inside `C(0, ρ)`, contributing `-(2πi) / w ^ (m - k)` for `k < m`. -/
theorem circleIntegral_zpow_div_sub_of_lt_norm (k m : ℕ) {w : ℂ} (hw0 : w ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ρ < ‖w‖) :
    (∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) =
      if k < m then -(2 * (Real.pi : ℂ) * Complex.I) / w ^ (m - k) else 0 := by
  have hzw_closed : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, z - w ≠ 0 := fun z hz hsub ↦ by
    rw [sub_eq_zero.mp hsub, Metric.mem_closedBall, dist_zero_right] at hz
    exact hw.not_ge hz
  split_ifs with hkm
  · have hd_inv : DifferentiableOn ℂ (fun z : ℂ ↦ (z - w)⁻¹) (Metric.closedBall 0 ρ) :=
      (differentiable_id.sub (differentiable_const w)).differentiableOn.inv hzw_closed
    have hzero : (∮ z in C(0, ρ), (z - w)⁻¹) = 0 :=
      DiffContOnCl.circleIntegral_eq_zero hρ.le ⟨hd_inv.mono Metric.ball_subset_closedBall,
        hd_inv.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    rw [circleIntegral_pow_div_sub_of_lt hkm hw0 hρ hw.ne', hzero, mul_zero]
    ring
  · have hmk : m ≤ k := not_lt.mp hkm
    have hcongr : Set.EqOn (fun z : ℂ ↦ z ^ k / (z ^ m * (z - w)))
        (fun z : ℂ ↦ z ^ (k - m) / (z - w)) (Metric.sphere (0 : ℂ) ρ) := fun z hz ↦ by
      dsimp only
      rw [show z ^ k = z ^ m * z ^ (k - m) by rw [← pow_add, Nat.add_sub_of_le hmk],
        mul_div_mul_left _ _ (pow_ne_zero m (sphere_zero_ne_zero hρ hz))]
    rw [circleIntegral.integral_congr hρ.le hcongr]
    have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (k - m) / (z - w)) (Metric.closedBall 0 ρ) :=
      (differentiable_id.pow (k - m)).differentiableOn.div
        (differentiable_id.sub (differentiable_const w)).differentiableOn hzw_closed
    exact DiffContOnCl.circleIntegral_eq_zero hρ.le ⟨hd.mono Metric.ball_subset_closedBall,
      hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩

/-- Cauchy contour evaluation of `z ^ k / (z ^ m * (w - z))` around `C(0, ρ)` when `0 < ρ < ‖w‖`. -/
theorem circleIntegral_zpow_div_sub_rev_of_lt_norm (k m : ℕ) {w : ℂ} (hw0 : w ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : ρ < ‖w‖) :
    (∮ z in C(0, ρ), z ^ k / (z ^ m * (w - z))) =
      if k < m then (2 * (Real.pi : ℂ) * Complex.I) / w ^ (m - k) else 0 := by
  have hneg : (fun z : ℂ ↦ z ^ k / (z ^ m * (w - z))) =
      fun z : ℂ ↦ (-1 : ℂ) * (z ^ k / (z ^ m * (z - w))) := by
    funext z; rw [neg_one_mul, ← div_neg, show -(z ^ m * (z - w)) = z ^ m * (w - z) by ring]
  rw [hneg, circleIntegral.integral_const_mul, circleIntegral_zpow_div_sub_of_lt_norm k m hw0 hρ hw]
  split_ifs <;> ring

/-- Combined partial-fraction contour evaluation of `z ^ k / (z ^ m * (z - w))` and
`z ^ k / (z ^ m * (w - z))` around `C(0, ρ)` for both inner (`‖w‖ < ρ`) and outer (`ρ < ‖w‖`)
locations of the nonzero pole `w`. -/
theorem circleIntegral_zpow_div_sub (k m : ℕ) {w : ℂ} (hw0 : w ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (‖w‖ < ρ →
      (∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) =
        if m ≤ k then (2 * (Real.pi : ℂ) * Complex.I) * w ^ (k - m) else 0) ∧
      (ρ < ‖w‖ →
        (∮ z in C(0, ρ), z ^ k / (z ^ m * (w - z))) =
          if k < m then (2 * (Real.pi : ℂ) * Complex.I) / w ^ (m - k) else 0) ∧
      (ρ < ‖w‖ →
        (∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) =
          if k < m then -(2 * (Real.pi : ℂ) * Complex.I) / w ^ (m - k) else 0) :=
  ⟨circleIntegral_zpow_div_sub_of_norm_lt k m hw0 hρ,
    circleIntegral_zpow_div_sub_rev_of_lt_norm k m hw0 hρ,
    circleIntegral_zpow_div_sub_of_lt_norm k m hw0 hρ⟩

/-! ### Shifted rising Pochhammer expansion and contour integrals for Stirling sums -/

/-- Monomial expansion `(z + 1)_n = ∑_{k=0}^n c(n + 1, k + 1) z^k` of the shifted rising
Pochhammer polynomial in any commutative semiring. -/
theorem ascPochhammer_eval_add_one {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    (ascPochhammer R n).eval (z + 1) =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : R) * z ^ k := by
  have hpoly : (ascPochhammer R n).comp (X + 1) =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingFirst (n + 1) (k + 1) : R) * (X : R[X]) ^ k := by
    have hmul : (X : R[X]) * (ascPochhammer R n).comp (X + 1) =
        (X : R[X]) * ∑ k ∈ Finset.range (n + 1),
          C (Nat.stirlingFirst (n + 1) (k + 1) : R) * (X : R[X]) ^ k := by
      rw [← ascPochhammer_succ_left, ascPochhammer_eq_sum_C_stirlingFirst R (n + 1),
        Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, Nat.cast_zero, map_zero, zero_mul,
        add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    ext k
    simpa [coeff_X_mul] using congrArg (fun p : R[X] ↦ p.coeff (k + 1)) hmul
  have heval := congrArg (Polynomial.eval z) hpoly
  rw [eval_comp, eval_add, eval_X, eval_one, eval_finsetSum] at heval
  exact heval.trans (Finset.sum_congr rfl fun k _ ↦ by simp)

private lemma range_succ_eq_range_union_Icc {n m : ℕ} (hmn : m ≤ n) :
    Finset.range (n + 1) = Finset.range m ∪ Finset.Icc m n := by
  ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega

private lemma disjoint_range_Icc (n m : ℕ) : Disjoint (Finset.range m) (Finset.Icc m n) :=
  Finset.disjoint_left.mpr fun _ hk1 hk2 ↦
    absurd (Finset.mem_Icc.mp hk2).1 (not_le.mpr (Finset.mem_range.mp hk1))

private lemma two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma circleIntegral_sum_pow_div_sub_split (c : ℕ → ℂ) {n m : ℕ} (hmn : m ≤ n)
    {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw_ne : ‖w‖ ≠ ρ) :
    (∮ z in C(0, ρ), ((∑ k ∈ Finset.range (n + 1), c k * z ^ k) / z ^ m) * (1 / (z - w))) =
      (∑ k ∈ Finset.range m, c k * ∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) +
        ∑ k ∈ Finset.Icc m n, c k * ∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w)) := by
  have hfun : Set.EqOn
      (fun z : ℂ ↦ ((∑ k ∈ Finset.range (n + 1), c k * z ^ k) / z ^ m) * (1 / (z - w)))
      (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1), c k * (z ^ k / (z ^ m * (z - w))))
      (Metric.sphere (0 : ℂ) ρ) := fun z _ ↦ by
    dsimp only; rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [div_mul_div_comm, mul_one, mul_div_assoc]
  have hint : ∀ k ∈ Finset.range (n + 1),
      CircleIntegrable (fun z : ℂ ↦ c k * (z ^ k / (z ^ m * (z - w)))) 0 ρ := fun k _ ↦ by
    refine ((continuousOn_id.pow k).div
      ((continuousOn_id.pow m).mul (continuousOn_id.sub continuousOn_const)) ?_).const_mul _
      |>.circleIntegrable hρ.le
    intro z hz
    refine mul_ne_zero (pow_ne_zero m (sphere_zero_ne_zero hρ hz)) fun hsub ↦ ?_
    have hz_eq : z = w := sub_eq_zero.mp (by simpa using hsub)
    rw [hz_eq, mem_sphere_zero_iff_norm] at hz
    exact hw_ne hz
  rw [circleIntegral.integral_congr hρ.le hfun, circleIntegral_sum _ _ _ _ hint,
    range_succ_eq_range_union_Icc hmn, Finset.sum_union (disjoint_range_Icc n m)]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by rw [circleIntegral.integral_const_mul]

private lemma circleIntegral_sum_pow_div_sub_of_norm_lt (c : ℕ → ℂ) {n m : ℕ} (hmn : m ≤ n)
    {w : ℂ} (hw0 : w ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w‖ < ρ) :
    (∮ z in C(0, ρ), ((∑ k ∈ Finset.range (n + 1), c k * z ^ k) / z ^ m) * (1 / (z - w))) =
      (2 * (Real.pi : ℂ) * Complex.I) * ∑ k ∈ Finset.Icc m n, c k * w ^ (k - m) := by
  rw [circleIntegral_sum_pow_div_sub_split c hmn hρ hw.ne]
  have hlow : (∑ k ∈ Finset.range m, c k * ∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [circleIntegral_zpow_div_sub_of_norm_lt k m hw0 hρ hw,
        ite_eq_right_iff.mpr fun hmk ↦ absurd hmk (not_le.mpr (Finset.mem_range.mp hk)), mul_zero]
  rw [hlow, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [circleIntegral_zpow_div_sub_of_norm_lt k m hw0 hρ hw,
    ite_eq_left_iff.mpr fun hmk ↦ absurd (Finset.mem_Icc.mp hk).1 hmk]
  ring

private lemma circleIntegral_sum_pow_div_sub_of_lt_norm (c : ℕ → ℂ) {n m : ℕ} (hmn : m ≤ n)
    {w : ℂ} (hw0 : w ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hw : ρ < ‖w‖) :
    (∮ z in C(0, ρ), ((∑ k ∈ Finset.range (n + 1), c k * z ^ k) / z ^ m) * (1 / (z - w))) =
      -(2 * (Real.pi : ℂ) * Complex.I) * ∑ k ∈ Finset.range m, c k / w ^ (m - k) := by
  rw [circleIntegral_sum_pow_div_sub_split c hmn hρ hw.ne']
  have hhigh : (∑ k ∈ Finset.Icc m n, c k * ∮ z in C(0, ρ), z ^ k / (z ^ m * (z - w))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [circleIntegral_zpow_div_sub_of_lt_norm k m hw0 hρ hw,
        ite_eq_right_iff.mpr fun hkm ↦ absurd hkm (not_lt.mpr (Finset.mem_Icc.mp hk).1), mul_zero]
  rw [hhigh, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [circleIntegral_zpow_div_sub_of_lt_norm k m hw0 hρ hw,
    ite_eq_left_iff.mpr fun hkm ↦ absurd (Finset.mem_range.mp hk) hkm]
  ring

private lemma pow_mul_sum_Icc_sub (c : ℕ → ℂ) (n m : ℕ) (w : ℂ) :
    w ^ m * (∑ k ∈ Finset.Icc m n, c k * w ^ (k - m)) = ∑ k ∈ Finset.Icc m n, c k * w ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hp : w ^ m * w ^ (k - m) = w ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]
  linear_combination c k * hp

private lemma pow_mul_sum_range_div (c : ℕ → ℂ) (m : ℕ) {w : ℂ} (hw : w ≠ 0) :
    w ^ m * (∑ k ∈ Finset.range m, c k / w ^ (m - k)) = ∑ k ∈ Finset.range m, c k * w ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hp : w ^ m / w ^ (m - k) = w ^ k := by
    rw [show w ^ m = w ^ k * w ^ (m - k) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hk).le],
      mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
  rw [← mul_div_assoc, mul_comm (w ^ m), mul_div_assoc, hp]

private lemma ascPochhammer_eval_add_one_ofReal (n : ℕ) (θ : ℝ) :
    (((ascPochhammer ℝ n).eval (θ + 1) : ℝ) : ℂ) = (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) := by
  rw [ascPochhammer_eval_add_one, ascPochhammer_eval_add_one]; push_cast; rfl

/-- Cauchy contour integral representation of the upper cumulative Stirling distribution sum
`S'_{n+1,m+1}(θ)` on a circle `C(0, ρ)` enclosing `θ` (`0 < θ < ρ`) for `m ≤ n`. -/
theorem stirlingSumS_succ_eq_circleIntegral {n m : ℕ} (hmn : m ≤ n) {θ ρ : ℝ}
    (hθ : 0 < θ) (hρ : θ < ρ) :
    ((stirlingSumS (n + 1) (m + 1) θ : ℝ) : ℂ) =
      (((θ : ℂ) ^ m / (ascPochhammer ℂ n).eval ((θ : ℂ) + 1)) *
        (1 / (2 * (Real.pi : ℂ) * Complex.I))) *
        ∮ z in C(0, ρ), ((ascPochhammer ℂ n).eval (z + 1) / z ^ m) * (1 / (z - (θ : ℂ))) := by
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  simp_rw [ascPochhammer_eval_add_one n (_ : ℂ)]
  rw [← ascPochhammer_eval_add_one n (θ : ℂ),
    circleIntegral_sum_pow_div_sub_of_norm_lt
      (fun k ↦ (Nat.stirlingFirst (n + 1) (k + 1) : ℂ)) hmn hθc (lt_trans hθ hρ)
      (by simpa [abs_of_pos hθ] using hρ),
    ← (shiftedStirlingSum_eq n m hθ).1, shiftedStirlingSumS_def]
  have hnum : (∑ k ∈ Finset.Icc m n,
      (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) =
      ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show n - k = n + 1 - (k + 1) by omega, neg_one_pow_mul_signedStirlingFirst]
  rw [hnum, Complex.ofReal_div, ascPochhammer_eval_add_one_ofReal]
  push_cast
  rw [← pow_mul_sum_Icc_sub (fun k ↦ (Nat.stirlingFirst (n + 1) (k + 1) : ℂ)) n m (θ : ℂ)]
  have hpi := two_pi_I_ne_zero
  field_simp

/-- Cauchy contour integral representation of the complementary lower Stirling sum
`T'_{n+1,m+1}(θ)` on a circle `C(0, ρ)` inside `θ` (`0 < ρ < θ`) for `m ≤ n`. -/
theorem stirlingSumT_succ_eq_circleIntegral {n m : ℕ} (hmn : m ≤ n) {θ ρ : ℝ}
    (hρ : 0 < ρ) (hρθ : ρ < θ) :
    ((stirlingSumT (n + 1) (m + 1) θ : ℝ) : ℂ) =
      (((θ : ℂ) ^ m / (ascPochhammer ℂ n).eval ((θ : ℂ) + 1)) *
        (1 / (2 * (Real.pi : ℂ) * Complex.I))) *
        ∮ z in C(0, ρ), ((ascPochhammer ℂ n).eval (z + 1) / z ^ m) * (1 / ((θ : ℂ) - z)) := by
  have hθ : 0 < θ := lt_trans hρ hρθ
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hneg : (fun z : ℂ ↦ ((ascPochhammer ℂ n).eval (z + 1) / z ^ m) * (1 / ((θ : ℂ) - z))) =
      fun z : ℂ ↦ (-1 : ℂ) *
        (((∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) * z ^ k) / z ^ m) *
          (1 / (z - (θ : ℂ)))) := by
    funext z
    rw [ascPochhammer_eval_add_one, neg_one_mul, ← mul_neg, ← div_neg,
      show -(z - (θ : ℂ)) = (θ : ℂ) - z by ring]
  rw [hneg, circleIntegral.integral_const_mul,
    circleIntegral_sum_pow_div_sub_of_lt_norm
      (fun k ↦ (Nat.stirlingFirst (n + 1) (k + 1) : ℂ)) hmn hθc hρ
      (by simpa [abs_of_pos hθ] using hρθ),
    ← (shiftedStirlingSum_eq n m hθ).2, shiftedStirlingSumT_def]
  have hnum : (∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ (n - k) * (Nat.signedStirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k) =
      ∑ k ∈ Finset.range m, (Nat.stirlingFirst (n + 1) (k + 1) : ℝ) * θ ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show n - k = n + 1 - (k + 1) by omega, neg_one_pow_mul_signedStirlingFirst]
  rw [hnum, Complex.ofReal_div, ascPochhammer_eval_add_one_ofReal]
  push_cast
  rw [← pow_mul_sum_range_div (fun k ↦ (Nat.stirlingFirst (n + 1) (k + 1) : ℂ)) m hθc]
  have hpi := two_pi_I_ne_zero
  field_simp

/-! ### Complex phase function and saddle-point contour representation -/

/-- Complex phase function `ϕ(z) = ∑_{k=0}^{n-1} log(z + 1 + k) - m log z` governing the
saddle-point contour representation of `S'_{n+1,m+1}(θ)`. -/
def complexPhi (n m : ℕ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range n, Complex.log (z + 1 + (k : ℂ))) - (m : ℂ) * Complex.log z

theorem complexPhi_def (n m : ℕ) (z : ℂ) :
    complexPhi n m z =
      (∑ k ∈ Finset.range n, Complex.log (z + 1 + (k : ℂ))) - (m : ℂ) * Complex.log z := by
  rfl

private lemma ascPochhammer_complex_eval_add_one_eq_prod (n : ℕ) (z : ℂ) :
    (ascPochhammer ℂ n).eval (z + 1) = ∏ k ∈ Finset.range n, (z + 1 + (k : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

/-- Exponential identity `exp(ϕ(z)) = (z + 1)_n / z^m` away from the origin and the zeros
`z = -1, -2, ..., -n` of `(z + 1)_n`. -/
theorem exp_complexPhi_eq {n m : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hk : ∀ k < n, z + 1 + (k : ℂ) ≠ 0) :
    Complex.exp (complexPhi n m z) = (ascPochhammer ℂ n).eval (z + 1) / z ^ m := by
  rw [complexPhi_def, Complex.exp_sub, Complex.exp_sum, Complex.exp_nat_mul, Complex.exp_log hz,
    ascPochhammer_complex_eval_add_one_eq_prod]
  exact congrArg (· / z ^ m)
    (Finset.prod_congr rfl fun k hmem ↦ Complex.exp_log (hk k (Finset.mem_range.mp hmem)))

/-- Phase-function contour integral representation
`S'_{n+1,m+1}(θ) = (exp(-ϕ(θ)) / (2πi)) ∮_{|z|=ρ} exp(ϕ(z)) / (z - θ) dz` when `0 < θ < ρ` and the
circle `C(0, ρ)` avoids the negative-integer zeros `-1, ..., -n` of `(z + 1)_n`. -/
theorem stirlingSumS_succ_eq_phase_circleIntegral {n m : ℕ} (hmn : m ≤ n) {θ ρ : ℝ}
    (hθ : 0 < θ) (hρ : θ < ρ) (hρk : ∀ k < n, ρ ≠ (k : ℝ) + 1) :
    ((stirlingSumS (n + 1) (m + 1) θ : ℝ) : ℂ) =
      (Complex.exp (-complexPhi n m (θ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(0, ρ), Complex.exp (complexPhi n m z) * (1 / (z - (θ : ℂ))) := by
  have hρ0 : 0 < ρ := lt_trans hθ hρ
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hθ_shift : ∀ k < n, (θ : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k _ ↦ by
    exact_mod_cast (by positivity : 0 < θ + 1 + (k : ℝ)).ne'
  have hexp_θ : Complex.exp (-complexPhi n m (θ : ℂ)) =
      (θ : ℂ) ^ m / (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) := by
    rw [Complex.exp_neg, exp_complexPhi_eq hθc hθ_shift, inv_div]
  have hcongr : Set.EqOn
      (fun z : ℂ ↦ Complex.exp (complexPhi n m z) * (1 / (z - (θ : ℂ))))
      (fun z : ℂ ↦ ((ascPochhammer ℂ n).eval (z + 1) / z ^ m) * (1 / (z - (θ : ℂ))))
      (Metric.sphere (0 : ℂ) ρ) := fun z hz ↦ by
    dsimp only
    rw [exp_complexPhi_eq (sphere_zero_ne_zero hρ0 hz)]
    intro k hk hzero
    have hz_eq : z = -(((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; linear_combination hzero
    rw [hz_eq, mem_sphere_zero_iff_norm, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at hz
    exact hρk k hk hz.symm
  rw [hexp_θ, circleIntegral.integral_congr hρ0.le hcongr,
    stirlingSumS_succ_eq_circleIntegral hmn hθ hρ]
  ring

/-! ### Incomplete beta integral, symmetry, binomial sums, and contour representations -/

/-- Euler integral representation, Gamma-quotient formula for Euler's beta function `B(p, q)`, and
complementary symmetry `I_x(p, q) = 1 - I_{1-x}(q, p)` of the regularized incomplete beta function
for `0 < x < 1` and `p, q > 0`. -/
theorem regularizedIncompleteBeta_integral_and_beta {x p q : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hp : 0 < p) (hq : 0 < q) :
    TauCeti.regularizedIncompleteBeta p q x =
        (1 / ProbabilityTheory.beta p q) * ∫ t in (0 : ℝ)..x, t ^ (p - 1) * (1 - t) ^ (q - 1) ∧
      ProbabilityTheory.beta p q = Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) ∧
      TauCeti.regularizedIncompleteBeta p q x =
        1 - TauCeti.regularizedIncompleteBeta q p (1 - x) := by
  refine ⟨?_, rfl, TauCeti.regularizedIncompleteBeta_symm hp hq x⟩
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hp hq ⟨hx0.le, hx1.le⟩]
  ring

private lemma one_add_pow_split_real {n m : ℕ} (hmn : m ≤ n) (τ : ℝ) :
    (1 + τ) ^ n = (∑ j ∈ Finset.range m, (n.choose j : ℝ) * τ ^ j) +
      ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * τ ^ j := by
  rw [← Finset.sum_union (disjoint_range_Icc n m), ← range_succ_eq_range_union_Icc hmn,
    add_comm 1 τ, add_pow τ 1 n]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

private lemma one_sub_tau_div_one_add {τ : ℝ} (hτ : 0 < τ) : 1 - τ / (1 + τ) = 1 / (1 + τ) := by
  have : (0 : ℝ) < 1 + τ := by linarith
  field_simp; ring

/-- Lower binomial-sum representation
`I_{1/(1+τ)}(n - m + 1, m) = (1 + τ)^{-n} ∑_{j=0}^{m-1} (n.choose j) τ^j` for `1 ≤ m ≤ n` and
`0 < τ`. -/
theorem regularizedIncompleteBeta_inv_tau_eq_sum {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    TauCeti.regularizedIncompleteBeta ((n : ℝ) - m + 1) m (1 / (1 + τ)) =
      (1 + τ) ^ (-(n : ℤ)) * ∑ j ∈ Finset.range m, (n.choose j : ℝ) * τ ^ j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (n : ℝ) - m + 1 := by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  let p : unitInterval := ⟨τ / (1 + τ), div_nonneg hτ.le h1τ.le, (div_le_one h1τ).mpr (by linarith)⟩
  have hp_sub : 1 - 1 / (1 + τ) = (p : ℝ) := by
    change 1 - 1 / (1 + τ) = τ / (1 + τ); field_simp; ring
  rw [TauCeti.regularizedIncompleteBeta_symm hq_pos hm_pos (1 / (1 + τ)), hp_sub,
    ← TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p]
  have htail : ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) =
      (1 + τ) ^ (-(n : ℤ)) * ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * τ ^ j := by
    rw [Finset.mul_sum, zpow_neg, zpow_natCast]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change (n.choose j : ℝ) * (τ / (1 + τ)) ^ j * (1 - τ / (1 + τ)) ^ (n - j) =
      ((1 + τ) ^ n)⁻¹ * ((n.choose j : ℝ) * τ ^ j)
    rw [one_sub_tau_div_one_add hτ, div_pow, one_div, inv_pow,
      show (1 + τ) ^ n = (1 + τ) ^ j * (1 + τ) ^ (n - j) by
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hj).2], mul_inv]
    ring
  have hbinom := one_add_pow_split_real hmn τ
  have h1τ_pow : (1 + τ) ^ n ≠ 0 := pow_ne_zero n h1τ.ne'
  rw [htail, zpow_neg, zpow_natCast]
  field_simp
  linarith

/-- Upper binomial-sum representation
`I_{τ/(1+τ)}(m, n - m + 1) = (1 + τ)^{-n} ∑_{j=m}^n (n.choose j) τ^j` for `1 ≤ m ≤ n` and
`0 < τ`. -/
theorem regularizedIncompleteBeta_tau_eq_sum {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {τ : ℝ} (hτ : 0 < τ) :
    TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) (τ / (1 + τ)) =
      (1 + τ) ^ (-(n : ℤ)) * ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * τ ^ j := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (n : ℝ) - m + 1 := by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith
  have h1τ_pow : (1 + τ) ^ n ≠ 0 := pow_ne_zero n (by linarith : (0 : ℝ) < 1 + τ).ne'
  have hbinom := one_add_pow_split_real hmn τ
  rw [TauCeti.regularizedIncompleteBeta_symm hm_pos hq_pos (τ / (1 + τ)),
    one_sub_tau_div_one_add hτ, regularizedIncompleteBeta_inv_tau_eq_sum hm hmn hτ,
    zpow_neg, zpow_natCast]
  field_simp
  linarith

private lemma add_one_pow_complex (n : ℕ) (t : ℂ) :
    (t + 1) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * t ^ j := by
  rw [add_pow t 1 n]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Cauchy contour integral representation of `I_{τ/(1+τ)}(m, n - m + 1)` on a circle `C(0, σ)`
enclosing the pole `t = τ` (`0 < τ < σ`) for `1 ≤ m ≤ n`. -/
theorem regularizedIncompleteBeta_eq_circleIntegral_gt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {τ σ : ℝ} (hτ : 0 < τ) (hτσ : τ < σ) :
    ((TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) (τ / (1 + τ)) : ℝ) : ℂ) =
      (((τ : ℂ) ^ m / (1 + (τ : ℂ)) ^ n) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ))) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  simp_rw [add_one_pow_complex n]
  rw [circleIntegral_sum_pow_div_sub_of_norm_lt (fun j ↦ (n.choose j : ℂ)) hmn hτc
      (lt_trans hτ hτσ) (by simpa [abs_of_pos hτ] using hτσ),
    regularizedIncompleteBeta_tau_eq_sum hm hmn hτ, zpow_neg, zpow_natCast]
  push_cast
  rw [← pow_mul_sum_Icc_sub (fun j ↦ (n.choose j : ℂ)) n m (τ : ℂ)]
  have hpi := two_pi_I_ne_zero
  have h1τ : (1 : ℂ) + (τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + τ).ne'
  field_simp

/-- Cauchy contour integral representation of `I_{τ/(1+τ)}(m, n - m + 1) - 1` on a circle
`C(0, σ)` strictly inside the pole `t = τ` (`0 < σ < τ`) for `1 ≤ m ≤ n`. -/
theorem regularizedIncompleteBeta_sub_one_eq_circleIntegral_lt {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hστ : σ < τ) :
    ((TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) (τ / (1 + τ)) - 1 : ℝ) : ℂ) =
      (((τ : ℂ) ^ m / (1 + (τ : ℂ)) ^ n) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ))) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (n : ℝ) - m + 1 := by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith
  have hlhs : TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) (τ / (1 + τ)) - 1 =
      -((1 + τ) ^ (-(n : ℤ)) * ∑ j ∈ Finset.range m, (n.choose j : ℝ) * τ ^ j) := by
    rw [TauCeti.regularizedIncompleteBeta_symm hm_pos hq_pos (τ / (1 + τ)),
      one_sub_tau_div_one_add hτ, regularizedIncompleteBeta_inv_tau_eq_sum hm hmn hτ]
    ring
  simp_rw [add_one_pow_complex n]
  rw [circleIntegral_sum_pow_div_sub_of_lt_norm (fun j ↦ (n.choose j : ℂ)) hmn hτc hσ
      (by simpa [abs_of_pos hτ] using hστ),
    hlhs, zpow_neg, zpow_natCast]
  push_cast
  rw [← pow_mul_sum_range_div (fun j ↦ (n.choose j : ℂ)) m hτc]
  have hpi := two_pi_I_ne_zero
  have h1τ : (1 : ℂ) + (τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + τ).ne'
  field_simp

/-- Cauchy contour integral representation
`n.choose (m - 1) = (1 / (2πi)) ∮_{|t|=σ} (t + 1)^n / t^m dt` of the binomial coefficient for
`1 ≤ m` and `0 < σ`. -/
theorem choose_pred_eq_circleIntegral (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    ((n.choose (m - 1) : ℕ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(0, σ), (t + 1) ^ n / t ^ m := by
  have hfun : Set.EqOn (fun t : ℂ ↦ (t + 1) ^ n / t ^ m)
      (fun t : ℂ ↦ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (t - 0) ^ ((j : ℤ) - (m : ℤ)))
      (Metric.sphere (0 : ℂ) σ) := fun t ht ↦ by
    dsimp only; rw [add_one_pow_complex, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sub_zero, mul_div_assoc, ← zpow_natCast t j, ← zpow_natCast t m,
        ← zpow_sub₀ (sphere_zero_ne_zero hσ ht)]
  have hint : ∀ j ∈ Finset.range (n + 1),
      CircleIntegrable (fun t : ℂ ↦ (n.choose j : ℂ) * (t - 0) ^ ((j : ℤ) - (m : ℤ))) 0 σ :=
    fun j _ ↦ (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _ fun t ht ↦
      Or.inl (by simpa using sphere_zero_ne_zero hσ ht)).const_mul _ |>.circleIntegrable hσ.le
  rw [circleIntegral.integral_congr hσ.le hfun, circleIntegral_sum _ _ _ _ hint]
  have heval : ∀ j : ℕ,
      (∮ t in C(0, σ), (n.choose j : ℂ) * (t - 0) ^ ((j : ℤ) - (m : ℤ))) =
        if j = m - 1 then (n.choose (m - 1) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) else 0 := by
    intro j
    rw [circleIntegral.integral_const_mul]
    split_ifs with hjm
    · subst hjm
      rw [show (((m - 1 : ℕ) : ℤ) - (m : ℤ)) = -1 by omega]
      simp_rw [zpow_neg_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hσ)]
    · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  simp_rw [heval, Finset.sum_ite_eq', Finset.mem_range]
  have hpi := two_pi_I_ne_zero
  split_ifs with hmn
  · field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < m - 1), Nat.cast_zero, mul_zero]

end Papers.arxiv_2111_11221
