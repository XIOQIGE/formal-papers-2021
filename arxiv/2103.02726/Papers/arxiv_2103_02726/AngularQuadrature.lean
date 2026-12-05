module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, Joseph M. Coale,
   "Implicit Methods with Reduced Memory for Thermal Radiative Transfer", arXiv:2103.02726 (v1),
   https://arxiv.org/abs/2103.02726. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Angular Quadrature, $P_2$ Expansion, and Double-$S_4$ Rule

Formalizes discrete angular quadrature moments on $[-1, 1]$, polynomial exactness and discrete
Legendre orthogonality, the $P_2$ Legendre expansion and remainder decomposition with zero-moment
orthogonality, idempotence, quadratic reproduction, and weighted $L^2$ orthogonality, and the
8-point double-$S_4$ Gauss–Legendre quadrature set.

## Main declarations

* Discrete angular moments: `Papers.«arxiv-2103.02726».discreteScalarFlux`,
  `Papers.«arxiv-2103.02726».discreteCurrent`, `Papers.«arxiv-2103.02726».discreteSecondMoment`,
  `Papers.«arxiv-2103.02726».discreteEddingtonFactor`,
  `Papers.«arxiv-2103.02726».discreteEddingtonFactor_mem_Icc`,
  `Papers.«arxiv-2103.02726».discreteEddingtonFactor_const`.
* Angular quadrature exactness and Legendre orthogonality:
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.eval_poly`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.sum_weights_eq_two`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.sum_nodes_mul_weights_eq_zero`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.sum_sq_mul_weights_eq`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.sum_cube_mul_weights_eq_zero`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.sum_pow_four_mul_weights_eq`,
  `Papers.«arxiv-2103.02726».IsExactAngularQuadrature.discrete_legendre_orthogonality`.
* $P_2$ expansion and remainder operator: `Papers.«arxiv-2103.02726».p2ExpansionTerm`,
  `Papers.«arxiv-2103.02726».p2Expansion`, `Papers.«arxiv-2103.02726».p2Remainder`,
  `Papers.«arxiv-2103.02726».p2Expansion_eq_legendre_sum`,
  `Papers.«arxiv-2103.02726».discreteScalarFlux_p2Remainder`,
  `Papers.«arxiv-2103.02726».discreteCurrent_p2Remainder`,
  `Papers.«arxiv-2103.02726».discreteSecondMoment_p2Remainder`,
  `Papers.«arxiv-2103.02726».p2Expansion_p2Expansion_eq`,
  `Papers.«arxiv-2103.02726».p2Remainder_p2Expansion_eq_zero`,
  `Papers.«arxiv-2103.02726».p2Expansion_eq_self_of_quadratic`,
  `Papers.«arxiv-2103.02726».p2Remainder_eq_zero_of_quadratic`,
  `Papers.«arxiv-2103.02726».sum_p2Expansion_mul_p2Remainder_mul_weights_eq_zero`,
  `Papers.«arxiv-2103.02726».sum_sq_mul_weights_eq_p2Expansion_add_p2Remainder`.
* Double-$S_4$ Gauss–Legendre quadrature set: `Papers.«arxiv-2103.02726».doubleS4Nodes`,
  `Papers.«arxiv-2103.02726».doubleS4Weights`, `Papers.«arxiv-2103.02726».doubleS4Weights_pos`,
  `Papers.«arxiv-2103.02726».doubleS4Nodes_mem_Ioo`,
  `Papers.«arxiv-2103.02726».doubleS4Nodes_ne_zero`,
  `Papers.«arxiv-2103.02726».doubleS4Nodes_strictMono`,
  `Papers.«arxiv-2103.02726».doubleS4Nodes_injective`,
  `Papers.«arxiv-2103.02726».doubleS4_halfRange_pos_exact`,
  `Papers.«arxiv-2103.02726».doubleS4_halfRange_neg_exact`,
  `Papers.«arxiv-2103.02726».doubleS4_isExactAngularQuadrature`.

## Source correspondence

* `IMRM-for-TRT-preprint-arXiv.tex` (`arXiv:2103.02726v1`):
  - `\label{sec:pod}`, "POD of the Remainder Term" (Eqs. (19)–(20) and `\label{POD-delta-I}`
    (Eq. (23)), lines 471–515): `discreteScalarFlux`, `discreteCurrent`, `discreteSecondMoment`,
    `discreteEddingtonFactor`, `p2ExpansionTerm`, `p2Expansion`, `p2Remainder`, and their
    moment-orthogonality, idempotence, and weighted $L^2$ properties.
  - `\label{sec:res}` (lines 535–536): `doubleS4Nodes`, `doubleS4Weights`, half-range degree-$7$
    exactness, and degree-$7$ exactness on $[-1, 1]$.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2103_02726

/-! ### Discrete Angular Quadrature and Discrete Moments -/

/-- Discrete angular scalar flux $\tilde{\phi} = \sum_{m=1}^M I_m w_m$. -/
def discreteScalarFlux {M : ℕ} (w : Fin M → ℝ) (I : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, I m * w m

/-- Definitional equation for `discreteScalarFlux`. -/
theorem discreteScalarFlux_def {M : ℕ} (w : Fin M → ℝ) (I : Fin M → ℝ) :
    discreteScalarFlux w I = ∑ m : Fin M, I m * w m := rfl

@[simp, grind =]
theorem discreteScalarFlux_zero {M : ℕ} (w : Fin M → ℝ) : discreteScalarFlux w 0 = 0 := by
  simp [discreteScalarFlux_def]

/-- Additivity of `discreteScalarFlux` in the angular intensity. -/
theorem discreteScalarFlux_add {M : ℕ} (w I J : Fin M → ℝ) :
    discreteScalarFlux w (I + J) = discreteScalarFlux w I + discreteScalarFlux w J := by
  simp only [discreteScalarFlux_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `discreteScalarFlux` in the angular intensity. -/
theorem discreteScalarFlux_sub {M : ℕ} (w I J : Fin M → ℝ) :
    discreteScalarFlux w (I - J) = discreteScalarFlux w I - discreteScalarFlux w J := by
  simp only [discreteScalarFlux_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `discreteScalarFlux` in the angular intensity. -/
theorem discreteScalarFlux_smul {M : ℕ} (c : ℝ) (w I : Fin M → ℝ) :
    discreteScalarFlux w (c • I) = c * discreteScalarFlux w I := by
  simp only [discreteScalarFlux_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Nonnegativity of `discreteScalarFlux` for nonnegative weights and intensities. -/
theorem discreteScalarFlux_nonneg {M : ℕ} {w I : Fin M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hI : ∀ m, 0 ≤ I m) : 0 ≤ discreteScalarFlux w I :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hI m) (hw m)

/-- Discrete angular current (first angular moment) $\tilde{F} = \sum_{m=1}^M \mu_m I_m w_m$. -/
def discreteCurrent {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, μ m * I m * w m

/-- Definitional equation for `discreteCurrent`. -/
theorem discreteCurrent_def {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) :
    discreteCurrent μ w I = ∑ m : Fin M, μ m * I m * w m := rfl

@[simp, grind =]
theorem discreteCurrent_zero {M : ℕ} (μ w : Fin M → ℝ) : discreteCurrent μ w 0 = 0 := by
  simp [discreteCurrent_def]

/-- Additivity of `discreteCurrent` in the angular intensity. -/
theorem discreteCurrent_add {M : ℕ} (μ w I J : Fin M → ℝ) :
    discreteCurrent μ w (I + J) = discreteCurrent μ w I + discreteCurrent μ w J := by
  simp only [discreteCurrent_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `discreteCurrent` in the angular intensity. -/
theorem discreteCurrent_sub {M : ℕ} (μ w I J : Fin M → ℝ) :
    discreteCurrent μ w (I - J) = discreteCurrent μ w I - discreteCurrent μ w J := by
  simp only [discreteCurrent_def, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `discreteCurrent` in the angular intensity. -/
theorem discreteCurrent_smul {M : ℕ} (c : ℝ) (μ w I : Fin M → ℝ) :
    discreteCurrent μ w (c • I) = c * discreteCurrent μ w I := by
  simp only [discreteCurrent_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete second angular moment $\sum_{m=1}^M \mu_m^2 I_m w_m$. -/
def discreteSecondMoment {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, (μ m) ^ 2 * I m * w m

/-- Definitional equation for `discreteSecondMoment`. -/
theorem discreteSecondMoment_def {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) :
    discreteSecondMoment μ w I = ∑ m : Fin M, (μ m) ^ 2 * I m * w m := rfl

@[simp, grind =]
theorem discreteSecondMoment_zero {M : ℕ} (μ w : Fin M → ℝ) :
    discreteSecondMoment μ w 0 = 0 := by simp [discreteSecondMoment_def]

/-- Additivity of `discreteSecondMoment` in the angular intensity. -/
theorem discreteSecondMoment_add {M : ℕ} (μ w I J : Fin M → ℝ) :
    discreteSecondMoment μ w (I + J) =
      discreteSecondMoment μ w I + discreteSecondMoment μ w J := by
  simp only [discreteSecondMoment_def, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `discreteSecondMoment` in the angular intensity. -/
theorem discreteSecondMoment_sub {M : ℕ} (μ w I J : Fin M → ℝ) :
    discreteSecondMoment μ w (I - J) =
      discreteSecondMoment μ w I - discreteSecondMoment μ w J := by
  simp only [discreteSecondMoment_def, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `discreteSecondMoment` in the angular intensity. -/
theorem discreteSecondMoment_smul {M : ℕ} (c : ℝ) (μ w I : Fin M → ℝ) :
    discreteSecondMoment μ w (c • I) = c * discreteSecondMoment μ w I := by
  simp only [discreteSecondMoment_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `discreteSecondMoment` for nonnegative weights and intensities. -/
theorem discreteSecondMoment_nonneg {M : ℕ} {μ w I : Fin M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hI : ∀ m, 0 ≤ I m) : 0 ≤ discreteSecondMoment μ w I :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hI m)) (hw m)

/-- Discrete quasidiffusion (Eddington) factor
$f = \left(\sum_{m=1}^M \mu_m^2 I_m w_m\right) / \left(\sum_{m=1}^M I_m w_m\right)$. -/
def discreteEddingtonFactor {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) : ℝ :=
  discreteSecondMoment μ w I / discreteScalarFlux w I

/-- Definitional equation for `discreteEddingtonFactor`. -/
theorem discreteEddingtonFactor_def {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) :
    discreteEddingtonFactor μ w I = discreteSecondMoment μ w I / discreteScalarFlux w I := rfl

@[simp, grind =]
theorem discreteEddingtonFactor_zero {M : ℕ} (μ w : Fin M → ℝ) :
    discreteEddingtonFactor μ w 0 = 0 := by simp [discreteEddingtonFactor_def]

/-- Product identity `discreteEddingtonFactor μ w I * discreteScalarFlux w I =
discreteSecondMoment μ w I` when `discreteScalarFlux w I ≠ 0`. -/
theorem discreteEddingtonFactor_mul_discreteScalarFlux {M : ℕ} {μ w I : Fin M → ℝ}
    (hφ : discreteScalarFlux w I ≠ 0) :
    discreteEddingtonFactor μ w I * discreteScalarFlux w I = discreteSecondMoment μ w I := by
  rw [discreteEddingtonFactor_def, div_mul_cancel₀ _ hφ]

/-- For angular nodes in `[-1, 1]`, nonnegative weights, nonnegative intensity, and strictly
positive scalar flux, the discrete Eddington factor lies in `[0, 1]`. -/
theorem discreteEddingtonFactor_mem_Icc {M : ℕ} {μ w I : Fin M → ℝ}
    (hμ : ∀ m, μ m ∈ Set.Icc (-1 : ℝ) 1) (hw : ∀ m, 0 ≤ w m) (hI : ∀ m, 0 ≤ I m)
    (hφ : 0 < discreteScalarFlux w I) :
    discreteEddingtonFactor μ w I ∈ Set.Icc (0 : ℝ) 1 := by
  rw [discreteEddingtonFactor_def]
  refine ⟨div_nonneg (discreteSecondMoment_nonneg hw hI) hφ.le, ?_⟩
  rw [div_le_one hφ, discreteSecondMoment_def, discreteScalarFlux_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hsq : (μ m) ^ 2 ≤ 1 := by
    have habs : |μ m| ≤ 1 := abs_le.mpr (hμ m)
    nlinarith [sq_abs (μ m), abs_nonneg (μ m)]
  have hIw : 0 ≤ I m * w m := mul_nonneg (hI m) (hw m)
  calc (μ m) ^ 2 * I m * w m = (μ m) ^ 2 * (I m * w m) := by ring
    _ ≤ 1 * (I m * w m) := mul_le_mul_of_nonneg_right hsq hIw
    _ = I m * w m := one_mul _

/-! ### Exactness Predicate for Angular Quadrature on `[-1, 1]` -/

/-- An $M$-point angular quadrature rule $(\mu, w)$ is exact of degree $d$ on $[-1, 1]$ if it
integrates every monomial $\mu^k$ for $k \le d$ identically to $\int_{-1}^1 x^k\,dx$. -/
def IsExactAngularQuadrature {M : ℕ} (μ w : Fin M → ℝ) (d : ℕ) : Prop :=
  ∀ k ≤ d, ∑ m : Fin M, (μ m) ^ k * w m = ∫ x in (-1 : ℝ)..1, x ^ k

/-- Definitional equation for `IsExactAngularQuadrature`. -/
theorem isExactAngularQuadrature_def {M : ℕ} (μ w : Fin M → ℝ) (d : ℕ) :
    IsExactAngularQuadrature μ w d =
      (∀ k ≤ d, ∑ m : Fin M, (μ m) ^ k * w m = ∫ x in (-1 : ℝ)..1, x ^ k) := rfl

@[simp, grind =]
theorem isExactAngularQuadrature_iff {M : ℕ} (μ w : Fin M → ℝ) (d : ℕ) :
    IsExactAngularQuadrature μ w d ↔
      ∀ k ≤ d, ∑ m : Fin M, (μ m) ^ k * w m = ∫ x in (-1 : ℝ)..1, x ^ k := Iff.rfl

private lemma poly_eval_eq_sum (p : ℝ[X]) (t : ℝ) :
    p.eval t = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp [Polynomial.eval_finsetSum]

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x := by
  have h : (fun x : ℝ ↦ p.eval x) = fun x ↦
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k :=
    funext (poly_eval_eq_sum p)
  rw [h]
  fun_prop

namespace IsExactAngularQuadrature

/-- Monotonicity of angular quadrature exactness: degree-$d_2$ exactness implies degree-$d_1$
exactness for $d_1 \le d_2$. -/
theorem mono {M d₁ d₂ : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d₂) (hd : d₁ ≤ d₂) :
    IsExactAngularQuadrature μ w d₁ :=
  fun k hk ↦ hQ k (hk.trans hd)

/-- Exactness on monomials `x ↦ x ^ k` for `k ≤ d`. -/
theorem eval_pow {M d k : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) (hk : k ≤ d) :
    ∑ m : Fin M, (μ m) ^ k * w m = ∫ x in (-1 : ℝ)..1, x ^ k :=
  hQ k hk

/-- **Polynomial exactness on `[-1, 1]`**: if `IsExactAngularQuadrature μ w d`, then the rule
integrates every real polynomial `p` of natural degree at most `d` exactly over `[-1, 1]`. -/
theorem eval_poly {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    ∑ m : Fin M, p.eval (μ m) * w m = ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hlhs : ∑ m : Fin M, p.eval (μ m) * w m =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ m : Fin M, (μ m) ^ k * w m := by
    simp_rw [poly_eval_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hrhs : ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ x in (-1 : ℝ)..1, x ^ k := by
    simp_rw [poly_eval_eq_sum]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦ p.coeff k * x ^ k).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hQ k (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp)]

end IsExactAngularQuadrature

/-- Polynomial characterization of `IsExactAngularQuadrature`. -/
theorem isExactAngularQuadrature_iff_poly {M d : ℕ} (μ w : Fin M → ℝ) :
    IsExactAngularQuadrature μ w d ↔
      ∀ p : ℝ[X], p.natDegree ≤ d →
        ∑ m : Fin M, p.eval (μ m) * w m = ∫ x in (-1 : ℝ)..1, p.eval x := by
  refine ⟨fun hQ _ hp ↦ hQ.eval_poly hp, fun hpoly k hk ↦ ?_⟩
  simpa using hpoly (Polynomial.X ^ k) (by simpa using hk)

private lemma integral_neg_one_one_pow (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ k = (1 - (-1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [integral_pow, one_pow]

namespace IsExactAngularQuadrature

/-- Any exact angular quadrature on `[-1, 1]` has weights summing to `2`. -/
theorem sum_weights_eq_two {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) :
    ∑ m : Fin M, w m = 2 := by
  have h0 := hQ.eval_pow (Nat.zero_le d)
  rw [integral_neg_one_one_pow] at h0
  simpa using h0.trans (by norm_num)

/-- Any angular quadrature exact of degree at least `1` satisfies `∑ m, μ m * w m = 0`. -/
theorem sum_nodes_mul_weights_eq_zero {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) (hd : 1 ≤ d) :
    ∑ m : Fin M, μ m * w m = 0 := by
  have h1 := hQ.eval_pow hd
  rw [integral_neg_one_one_pow] at h1
  simpa using h1.trans (by norm_num)

/-- Any angular quadrature exact of degree at least `2` satisfies `∑ m, (μ m) ^ 2 * w m = 2 / 3`. -/
theorem sum_sq_mul_weights_eq {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) (hd : 2 ≤ d) :
    ∑ m : Fin M, (μ m) ^ 2 * w m = 2 / 3 := by
  have h2 := hQ.eval_pow hd
  rw [integral_neg_one_one_pow] at h2
  exact h2.trans (by norm_num)

/-- Any angular quadrature exact of degree at least `3` satisfies `∑ m, (μ m) ^ 3 * w m = 0`. -/
theorem sum_cube_mul_weights_eq_zero {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) (hd : 3 ≤ d) :
    ∑ m : Fin M, (μ m) ^ 3 * w m = 0 := by
  have h3 := hQ.eval_pow hd
  rw [integral_neg_one_one_pow] at h3
  exact h3.trans (by norm_num)

/-- Any angular quadrature exact of degree at least `4` satisfies `∑ m, (μ m) ^ 4 * w m = 2 / 5`. -/
theorem sum_pow_four_mul_weights_eq {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) (hd : 4 ≤ d) :
    ∑ m : Fin M, (μ m) ^ 4 * w m = 2 / 5 := by
  have h4 := hQ.eval_pow hd
  rw [integral_neg_one_one_pow] at h4
  exact h4.trans (by norm_num)

end IsExactAngularQuadrature

/-- For any angular quadrature exact of degree at least `2`, the discrete Eddington factor of a
nonzero constant (isotropic) angular intensity equals `1 / 3`. -/
theorem discreteEddingtonFactor_const {M d : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w d) (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0) :
    discreteEddingtonFactor μ w (fun _ ↦ c) = 1 / 3 := by
  have hφ : discreteScalarFlux w (fun _ ↦ c) = c * 2 := by
    rw [discreteScalarFlux_def, ← Finset.mul_sum, hQ.sum_weights_eq_two]
  have hS : discreteSecondMoment μ w (fun _ ↦ c) = c * (2 / 3) := by
    rw [discreteSecondMoment_def]
    calc ∑ m : Fin M, (μ m) ^ 2 * c * w m
        = c * ∑ m : Fin M, (μ m) ^ 2 * w m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * (2 / 3) := by rw [hQ.sum_sq_mul_weights_eq hd]
  rw [discreteEddingtonFactor_def, hφ, hS]
  field_simp [hc]

private lemma sum_quad_mul_quad_of_exact {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ∑ m : Fin M, (a₀ + a₁ * μ m + a₂ * (μ m) ^ 2) *
        (b₀ + b₁ * μ m + b₂ * (μ m) ^ 2) * w m =
      2 * a₀ * b₀ + (2 / 3) * (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) + (2 / 5) * a₂ * b₂ := by
  have h0 := hQ.sum_weights_eq_two
  have h1 := hQ.sum_nodes_mul_weights_eq_zero (by omega)
  have h2 := hQ.sum_sq_mul_weights_eq (by omega)
  have h3 := hQ.sum_cube_mul_weights_eq_zero (by omega)
  have h4 := hQ.sum_pow_four_mul_weights_eq (by omega)
  have hexp : ∀ m : Fin M,
      (a₀ + a₁ * μ m + a₂ * (μ m) ^ 2) * (b₀ + b₁ * μ m + b₂ * (μ m) ^ 2) * w m =
        (a₀ * b₀) * w m + (a₀ * b₁ + a₁ * b₀) * (μ m * w m) +
        (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) * ((μ m) ^ 2 * w m) +
        (a₁ * b₂ + a₂ * b₁) * ((μ m) ^ 3 * w m) + (a₂ * b₂) * ((μ m) ^ 4 * w m) :=
    fun m ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2, h3, h4]
  ring

private lemma eval_legendre_of_le_two {n : ℕ} (hn : n ≤ 2) (x : ℝ) :
    (Polynomial.legendre n).eval x =
      if n = 0 then 1 + 0 * x + 0 * x ^ 2
      else if n = 1 then 0 + 1 * x + 0 * x ^ 2
      else (-1 / 2 : ℝ) + 0 * x + (3 / 2 : ℝ) * x ^ 2 := by
  rcases Nat.le_succ_iff.mp hn with hn1 | rfl
  · rcases Nat.le_succ_iff.mp hn1 with hn0 | rfl
    · obtain rfl : n = 0 := Nat.le_zero.mp hn0
      rw [Polynomial.legendre_zero]; norm_num
    · rw [Polynomial.legendre_one]; norm_num
  · rw [Polynomial.legendre_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    norm_num; ring

namespace IsExactAngularQuadrature

/-- **Discrete Legendre orthogonality for $a, b \le 2$**: any angular quadrature exact of degree
$4$ on $[-1, 1]$ satisfies $\sum_{m=1}^M P_a(\mu_m) P_b(\mu_m) w_m = \frac{2}{2a + 1} \delta_{ab}$
for $a, b \le 2$. -/
theorem discrete_legendre_orthogonality {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    ∑ m : Fin M, (Polynomial.legendre a).eval (μ m) *
        (Polynomial.legendre b).eval (μ m) * w m =
      if a = b then (2 : ℝ) / (2 * (a : ℝ) + 1) else 0 := by
  simp_rw [eval_legendre_of_le_two ha, eval_legendre_of_le_two hb]
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl <;>
    simp only [↓reduceIte, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show (1 : ℕ) ≠ 0 by omega] <;>
    rw [sum_quad_mul_quad_of_exact hQ] <;>
    norm_num

end IsExactAngularQuadrature

/-! ### $P_2$ Expansion and Remainder Operator (Eqs. (19)–(20), (23)) -/

/-- Pointwise $P_2$ expansion value
$\frac{1}{2}\left(\phi + 3\mu F + \frac{5}{4}(3\mu^2 - 1)(3f - 1)\phi\right)$
at direction cosine $\mu$, scalar flux $\phi$, current $F$, and Eddington factor $f$. -/
def p2ExpansionTerm (μ φ F f : ℝ) : ℝ :=
  (1 / 2) * (φ + 3 * μ * F + (5 / 4) * (3 * μ ^ 2 - 1) * (3 * f - 1) * φ)

/-- Definitional equation for `p2ExpansionTerm`. -/
theorem p2ExpansionTerm_def (μ φ F f : ℝ) :
    p2ExpansionTerm μ φ F f =
      (1 / 2) * (φ + 3 * μ * F + (5 / 4) * (3 * μ ^ 2 - 1) * (3 * f - 1) * φ) := rfl

@[simp, grind =]
theorem p2ExpansionTerm_zero_moments (μ f : ℝ) : p2ExpansionTerm μ 0 0 f = 0 := by
  simp [p2ExpansionTerm_def]

private lemma p2ExpansionTerm_eq_quad (μ φ F f : ℝ) :
    p2ExpansionTerm μ φ F f =
      ((1 / 2) * φ - (5 / 8) * (3 * f - 1) * φ) +
        ((3 / 2) * F) * μ + ((15 / 8) * (3 * f - 1) * φ) * μ ^ 2 := by
  rw [p2ExpansionTerm_def]; ring

/-- Discrete $P_2$ expansion of the angular intensity $I$ evaluated at direction index $m$. -/
def p2Expansion {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) (m : Fin M) : ℝ :=
  p2ExpansionTerm (μ m) (discreteScalarFlux w I) (discreteCurrent μ w I)
    (discreteEddingtonFactor μ w I)

/-- Definitional equation for `p2Expansion`. -/
theorem p2Expansion_def {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) :
    p2Expansion μ w I = fun m ↦
      p2ExpansionTerm (μ m) (discreteScalarFlux w I) (discreteCurrent μ w I)
        (discreteEddingtonFactor μ w I) := rfl

@[simp, grind =]
theorem p2Expansion_apply {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) (m : Fin M) :
    p2Expansion μ w I m =
      p2ExpansionTerm (μ m) (discreteScalarFlux w I) (discreteCurrent μ w I)
        (discreteEddingtonFactor μ w I) := rfl

/-- Vanishing of `p2Expansion` on the zero intensity. -/
theorem p2Expansion_zero {M : ℕ} (μ w : Fin M → ℝ) : p2Expansion μ w 0 = 0 := by ext m; simp

/-- Discrete $P_2$ remainder operator $\Delta I_m = I_m - I_{P_2, m}$. -/
def p2Remainder {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) (m : Fin M) : ℝ :=
  I m - p2Expansion μ w I m

/-- Definitional equation for `p2Remainder`. -/
theorem p2Remainder_def {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) :
    p2Remainder μ w I = fun m ↦ I m - p2Expansion μ w I m := rfl

@[simp, grind =]
theorem p2Remainder_apply {M : ℕ} (μ w : Fin M → ℝ) (I : Fin M → ℝ) (m : Fin M) :
    p2Remainder μ w I m = I m - p2Expansion μ w I m := rfl

/-- Vanishing of `p2Remainder` on the zero intensity. -/
theorem p2Remainder_zero {M : ℕ} (μ w : Fin M → ℝ) : p2Remainder μ w 0 = 0 := by ext m; simp

/-- Exact $P_2$ plus remainder decomposition $I = I_{P_2} + \Delta I$. -/
theorem eq_p2Expansion_add_p2Remainder {M : ℕ} (μ w I : Fin M → ℝ) :
    I = p2Expansion μ w I + p2Remainder μ w I := by ext m; simp

/-- When `discreteScalarFlux w I ≠ 0`, `p2Expansion μ w I m` equals the truncated degree-$2$
Legendre expansion
$\sum_{n=0}^2 \frac{2n+1}{2} \left(\sum_{k=1}^M P_n(\mu_k) I_k w_k\right) P_n(\mu_m)$. -/
theorem p2Expansion_eq_legendre_sum {M : ℕ} {μ w I : Fin M → ℝ}
    (hφ : discreteScalarFlux w I ≠ 0) (m : Fin M) :
    p2Expansion μ w I m =
      ∑ n ∈ Finset.range 3,
        ((2 * (n : ℝ) + 1) / 2) *
          (∑ k : Fin M, (Polynomial.legendre n).eval (μ k) * I k * w k) *
          (Polynomial.legendre n).eval (μ m) := by
  rw [p2Expansion_apply, p2ExpansionTerm_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two]
  simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, one_mul, mul_one]
  have h0 : ∑ k : Fin M, I k * w k = discreteScalarFlux w I := rfl
  have h1 : ∑ k : Fin M, μ k * I k * w k = discreteCurrent μ w I := rfl
  have h2 : ∑ k : Fin M, (3 / 2 * (μ k) ^ 2 - 1 / 2) * I k * w k =
      (3 / 2) * discreteSecondMoment μ w I - (1 / 2) * discreteScalarFlux w I := by
    have hterm : ∀ k : Fin M, (3 / 2 * (μ k) ^ 2 - 1 / 2) * I k * w k =
        (3 / 2) * ((μ k) ^ 2 * I k * w k) - (1 / 2) * (I k * w k) := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [h0, h1, h2, ← discreteEddingtonFactor_mul_discreteScalarFlux hφ]
  ring

private lemma discreteScalarFlux_p2ExpansionTerm {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (φ F f : ℝ) :
    discreteScalarFlux w (fun m ↦ p2ExpansionTerm (μ m) φ F f) = φ := by
  rw [discreteScalarFlux_def]
  have hterm : ∀ m : Fin M, p2ExpansionTerm (μ m) φ F f * w m =
      (((1 / 2) * φ - (5 / 8) * (3 * f - 1) * φ) + ((3 / 2) * F) * μ m +
        ((15 / 8) * (3 * f - 1) * φ) * (μ m) ^ 2) * (1 + 0 * μ m + 0 * (μ m) ^ 2) * w m := by
    intro m; rw [p2ExpansionTerm_eq_quad]; ring
  simp_rw [hterm, sum_quad_mul_quad_of_exact hQ]
  ring

private lemma discreteCurrent_p2ExpansionTerm {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (φ F f : ℝ) :
    discreteCurrent μ w (fun m ↦ p2ExpansionTerm (μ m) φ F f) = F := by
  rw [discreteCurrent_def]
  have hterm : ∀ m : Fin M, μ m * p2ExpansionTerm (μ m) φ F f * w m =
      (((1 / 2) * φ - (5 / 8) * (3 * f - 1) * φ) + ((3 / 2) * F) * μ m +
        ((15 / 8) * (3 * f - 1) * φ) * (μ m) ^ 2) * (0 + 1 * μ m + 0 * (μ m) ^ 2) * w m := by
    intro m; rw [p2ExpansionTerm_eq_quad]; ring
  simp_rw [hterm, sum_quad_mul_quad_of_exact hQ]
  ring

private lemma discreteSecondMoment_p2ExpansionTerm {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (φ F f : ℝ) :
    discreteSecondMoment μ w (fun m ↦ p2ExpansionTerm (μ m) φ F f) = f * φ := by
  rw [discreteSecondMoment_def]
  have hterm : ∀ m : Fin M, (μ m) ^ 2 * p2ExpansionTerm (μ m) φ F f * w m =
      (((1 / 2) * φ - (5 / 8) * (3 * f - 1) * φ) + ((3 / 2) * F) * μ m +
        ((15 / 8) * (3 * f - 1) * φ) * (μ m) ^ 2) * (0 + 0 * μ m + 1 * (μ m) ^ 2) * w m := by
    intro m; rw [p2ExpansionTerm_eq_quad]; ring
  simp_rw [hterm, sum_quad_mul_quad_of_exact hQ]
  ring

/-- The $P_2$ expansion preserves the discrete scalar flux under degree-$4$ angular exactness. -/
theorem discreteScalarFlux_p2Expansion {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    discreteScalarFlux w (p2Expansion μ w I) = discreteScalarFlux w I := by
  simpa [p2Expansion_def] using
    discreteScalarFlux_p2ExpansionTerm hQ (discreteScalarFlux w I) (discreteCurrent μ w I)
      (discreteEddingtonFactor μ w I)

/-- The $P_2$ expansion preserves the discrete current under degree-$4$ angular exactness. -/
theorem discreteCurrent_p2Expansion {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    discreteCurrent μ w (p2Expansion μ w I) = discreteCurrent μ w I := by
  simpa [p2Expansion_def] using
    discreteCurrent_p2ExpansionTerm hQ (discreteScalarFlux w I) (discreteCurrent μ w I)
      (discreteEddingtonFactor μ w I)

/-- When `discreteScalarFlux w I ≠ 0`, the $P_2$ expansion preserves the discrete second moment
under degree-$4$ angular exactness. -/
theorem discreteSecondMoment_p2Expansion {M : ℕ} {μ w I : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (hφ : discreteScalarFlux w I ≠ 0) :
    discreteSecondMoment μ w (p2Expansion μ w I) = discreteSecondMoment μ w I := by
  have h := discreteSecondMoment_p2ExpansionTerm hQ (discreteScalarFlux w I)
    (discreteCurrent μ w I) (discreteEddingtonFactor μ w I)
  rwa [discreteEddingtonFactor_mul_discreteScalarFlux hφ] at h

/-- **Zero scalar flux of the $P_2$ remainder**: under degree-$4$ angular exactness,
`discreteScalarFlux w (p2Remainder μ w I) = 0`. -/
theorem discreteScalarFlux_p2Remainder {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    discreteScalarFlux w (p2Remainder μ w I) = 0 := by
  rw [p2Remainder_def, show (fun m ↦ I m - p2Expansion μ w I m) = I - p2Expansion μ w I from rfl,
    discreteScalarFlux_sub, discreteScalarFlux_p2Expansion hQ, sub_self]

/-- **Zero current of the $P_2$ remainder**: under degree-$4$ angular exactness,
`discreteCurrent μ w (p2Remainder μ w I) = 0`. -/
theorem discreteCurrent_p2Remainder {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    discreteCurrent μ w (p2Remainder μ w I) = 0 := by
  rw [p2Remainder_def, show (fun m ↦ I m - p2Expansion μ w I m) = I - p2Expansion μ w I from rfl,
    discreteCurrent_sub, discreteCurrent_p2Expansion hQ, sub_self]

/-- **Zero second moment of the $P_2$ remainder**: under degree-$4$ angular exactness and
`discreteScalarFlux w I ≠ 0`, `discreteSecondMoment μ w (p2Remainder μ w I) = 0`. -/
theorem discreteSecondMoment_p2Remainder {M : ℕ} {μ w I : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (hφ : discreteScalarFlux w I ≠ 0) :
    discreteSecondMoment μ w (p2Remainder μ w I) = 0 := by
  rw [p2Remainder_def, show (fun m ↦ I m - p2Expansion μ w I m) = I - p2Expansion μ w I from rfl,
    discreteSecondMoment_sub, discreteSecondMoment_p2Expansion hQ hφ, sub_self]

/-- **Idempotence of the $P_2$ expansion**: under degree-$4$ angular exactness,
`p2Expansion μ w (p2Expansion μ w I) = p2Expansion μ w I`. -/
theorem p2Expansion_p2Expansion_eq {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    p2Expansion μ w (p2Expansion μ w I) = p2Expansion μ w I := by
  ext m
  rw [p2Expansion_apply, p2Expansion_apply, discreteScalarFlux_p2Expansion hQ,
    discreteCurrent_p2Expansion hQ]
  by_cases hφ : discreteScalarFlux w I = 0
  · simp only [p2ExpansionTerm_def, hφ, mul_zero, zero_add]
  · have hf : discreteEddingtonFactor μ w (p2Expansion μ w I) =
        discreteEddingtonFactor μ w I := by
      rw [discreteEddingtonFactor_def, discreteScalarFlux_p2Expansion hQ,
        discreteSecondMoment_p2Expansion hQ hφ, ← discreteEddingtonFactor_def]
    rw [hf]

/-- **Vanishing remainder of a $P_2$ expansion**: under degree-$4$ angular exactness,
`p2Remainder μ w (p2Expansion μ w I) = 0`. -/
theorem p2Remainder_p2Expansion_eq_zero {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    p2Remainder μ w (p2Expansion μ w I) = 0 := by
  ext m
  rw [p2Remainder_apply, p2Expansion_p2Expansion_eq hQ, sub_self, Pi.zero_apply]

/-- **Exactness on quadratic angular functions**: under degree-$4$ angular exactness, if
`I m = a + b * μ m + c * (μ m) ^ 2` for all `m` and `discreteScalarFlux w I ≠ 0`, then
`p2Expansion μ w I = I`. -/
theorem p2Expansion_eq_self_of_quadratic {M : ℕ} {μ w I : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) {a b c : ℝ}
    (hquad : ∀ m, I m = a + b * μ m + c * (μ m) ^ 2)
    (hφ : discreteScalarFlux w I ≠ 0) :
    p2Expansion μ w I = I := by
  have hI_fun : I = fun m ↦ a + b * μ m + c * (μ m) ^ 2 := funext hquad
  have hφ_val : discreteScalarFlux w I = 2 * a + (2 / 3) * c := by
    rw [discreteScalarFlux_def, hI_fun]
    have hterm : ∀ m : Fin M, (a + b * μ m + c * (μ m) ^ 2) * w m =
        (a + b * μ m + c * (μ m) ^ 2) * (1 + 0 * μ m + 0 * (μ m) ^ 2) * w m :=
      fun m ↦ by ring
    simp_rw [hterm, sum_quad_mul_quad_of_exact hQ]
    ring
  have hF_val : discreteCurrent μ w I = (2 / 3) * b := by
    rw [discreteCurrent_def, hI_fun]
    have hterm : ∀ m : Fin M, μ m * (a + b * μ m + c * (μ m) ^ 2) * w m =
        (a + b * μ m + c * (μ m) ^ 2) * (0 + 1 * μ m + 0 * (μ m) ^ 2) * w m :=
      fun m ↦ by ring
    simp_rw [hterm, sum_quad_mul_quad_of_exact hQ]
    ring
  have hS_val : discreteSecondMoment μ w I = (2 / 3) * a + (2 / 5) * c := by
    rw [discreteSecondMoment_def, hI_fun]
    have hterm : ∀ m : Fin M, (μ m) ^ 2 * (a + b * μ m + c * (μ m) ^ 2) * w m =
        (a + b * μ m + c * (μ m) ^ 2) * (0 + 0 * μ m + 1 * (μ m) ^ 2) * w m :=
      fun m ↦ by ring
    simp_rw [hterm, sum_quad_mul_quad_of_exact hQ]
    ring
  ext m
  rw [p2Expansion_apply, p2ExpansionTerm_def, hquad m]
  have hfφ := discreteEddingtonFactor_mul_discreteScalarFlux (μ := μ) hφ
  rw [show 1 / 2 * (discreteScalarFlux w I + 3 * μ m * discreteCurrent μ w I +
        5 / 4 * (3 * μ m ^ 2 - 1) * (3 * discreteEddingtonFactor μ w I - 1) *
          discreteScalarFlux w I) =
      1 / 2 * (discreteScalarFlux w I + 3 * μ m * discreteCurrent μ w I +
        5 / 4 * (3 * μ m ^ 2 - 1) *
          (3 * (discreteEddingtonFactor μ w I * discreteScalarFlux w I) -
            discreteScalarFlux w I)) by ring,
    hfφ, hφ_val, hF_val, hS_val]
  ring

/-- **Zero remainder on quadratic angular functions**: under degree-$4$ angular exactness, if
`I m = a + b * μ m + c * (μ m) ^ 2` for all `m` and `discreteScalarFlux w I ≠ 0`, then
`p2Remainder μ w I = 0`. -/
theorem p2Remainder_eq_zero_of_quadratic {M : ℕ} {μ w I : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) {a b c : ℝ}
    (hquad : ∀ m, I m = a + b * μ m + c * (μ m) ^ 2)
    (hφ : discreteScalarFlux w I ≠ 0) :
    p2Remainder μ w I = 0 := by
  ext m
  rw [p2Remainder_apply, p2Expansion_eq_self_of_quadratic hQ hquad hφ, sub_self, Pi.zero_apply]

/-- **Weighted $L^2$ orthogonality** of the $P_2$ expansion and remainder under degree-$4$
angular exactness: `∑ m, p2Expansion μ w I m * p2Remainder μ w I m * w m = 0`. -/
theorem sum_p2Expansion_mul_p2Remainder_mul_weights_eq_zero {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    ∑ m : Fin M, p2Expansion μ w I m * p2Remainder μ w I m * w m = 0 := by
  set φ := discreteScalarFlux w I
  set F := discreteCurrent μ w I
  set f := discreteEddingtonFactor μ w I
  set c₀ := (1 / 2) * φ - (5 / 8) * (3 * f - 1) * φ
  set c₁ := (3 / 2) * F
  set c₂ := (15 / 8) * (3 * f - 1) * φ
  have hexp : ∀ m : Fin M, p2Expansion μ w I m * p2Remainder μ w I m * w m =
      c₀ * (p2Remainder μ w I m * w m) + c₁ * (μ m * p2Remainder μ w I m * w m) +
        c₂ * ((μ m) ^ 2 * p2Remainder μ w I m * w m) := fun m ↦ by
    rw [p2Expansion_apply, p2ExpansionTerm_eq_quad]
    dsimp only [c₀, c₁, c₂, φ, F, f]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR0 : ∑ m : Fin M, p2Remainder μ w I m * w m = 0 := discreteScalarFlux_p2Remainder hQ I
  have hR1 : ∑ m : Fin M, μ m * p2Remainder μ w I m * w m = 0 :=
    discreteCurrent_p2Remainder hQ I
  rw [hR0, hR1, mul_zero, mul_zero, zero_add, zero_add]
  by_cases hφ : discreteScalarFlux w I = 0
  · simp [c₂, φ, hφ]
  · have hR2 : ∑ m : Fin M, (μ m) ^ 2 * p2Remainder μ w I m * w m = 0 :=
      discreteSecondMoment_p2Remainder hQ hφ
    rw [hR2, mul_zero]

/-- **Weighted $L^2$ Pythagorean identity** for the $P_2$ decomposition under degree-$4$ angular
exactness:
`∑ m, (I m) ^ 2 * w m =`
`(∑ m, (p2Expansion μ w I m) ^ 2 * w m) + ∑ m, (p2Remainder μ w I m) ^ 2 * w m`. -/
theorem sum_sq_mul_weights_eq_p2Expansion_add_p2Remainder {M : ℕ} {μ w : Fin M → ℝ}
    (hQ : IsExactAngularQuadrature μ w 4) (I : Fin M → ℝ) :
    ∑ m : Fin M, (I m) ^ 2 * w m =
      (∑ m : Fin M, (p2Expansion μ w I m) ^ 2 * w m) +
        ∑ m : Fin M, (p2Remainder μ w I m) ^ 2 * w m := by
  have hexp : ∀ m : Fin M, (I m) ^ 2 * w m =
      (p2Expansion μ w I m) ^ 2 * w m + (p2Remainder μ w I m) ^ 2 * w m +
        2 * (p2Expansion μ w I m * p2Remainder μ w I m * w m) := fun m ↦ by
    rw [p2Remainder_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_p2Expansion_mul_p2Remainder_mul_weights_eq_zero hQ I, mul_zero, add_zero]

/-! ### Double-$S_4$ Gauss–Legendre Quadrature Set (Sec. 4, lines 535–536) -/

/-- The $8$ angular nodes of the double-$S_4$ Gauss–Legendre quadrature set on $[-1, 1]$, built
by mirroring the $4$-point unit-interval Gauss–Legendre nodes `Quadrature.gaussLegendreUnitRule 3`
onto $(-1, 0)$ (for $m < 4$) and placing them unchanged on $(0, 1)$ (for $4 \le m$), in strictly
increasing order. -/
def doubleS4Nodes (m : Fin 8) : ℝ :=
  if hm : m.val < 4 then
    -(Quadrature.gaussLegendreUnitRule 3).nodes ⟨3 - m.val, by omega⟩
  else
    (Quadrature.gaussLegendreUnitRule 3).nodes ⟨m.val - 4, by omega⟩

/-- Definitional equation for `doubleS4Nodes`. -/
theorem doubleS4Nodes_def (m : Fin 8) :
    doubleS4Nodes m = if hm : m.val < 4 then
        -(Quadrature.gaussLegendreUnitRule 3).nodes ⟨3 - m.val, by omega⟩
      else
        (Quadrature.gaussLegendreUnitRule 3).nodes ⟨m.val - 4, by omega⟩ := rfl

/-- The $8$ positive angular weights of the double-$S_4$ Gauss–Legendre quadrature set, given by
the $4$-point unit-interval Gauss–Legendre weights on each half-range $(-1, 0)$ and $(0, 1)$. -/
def doubleS4Weights (m : Fin 8) : ℝ :=
  if hm : m.val < 4 then
    (Quadrature.gaussLegendreUnitRule 3).weights ⟨3 - m.val, by omega⟩
  else
    (Quadrature.gaussLegendreUnitRule 3).weights ⟨m.val - 4, by omega⟩

/-- Definitional equation for `doubleS4Weights`. -/
theorem doubleS4Weights_def (m : Fin 8) :
    doubleS4Weights m = if hm : m.val < 4 then
        (Quadrature.gaussLegendreUnitRule 3).weights ⟨3 - m.val, by omega⟩
      else
        (Quadrature.gaussLegendreUnitRule 3).weights ⟨m.val - 4, by omega⟩ := rfl

/-- Evaluation of `doubleS4Nodes` on the lower (negative) half via `Fin.castAdd 4`. -/
theorem doubleS4Nodes_castAdd (i : Fin 4) :
    doubleS4Nodes (Fin.castAdd 4 i) =
      -(Quadrature.gaussLegendreUnitRule 3).nodes (Fin.rev i) := by
  have hi : (Fin.castAdd 4 i).val < 4 := i.isLt
  rw [doubleS4Nodes_def]
  split_ifs with h
  · congr 2; ext; simp [Fin.val_rev]
  · exact absurd hi h

/-- Evaluation of `doubleS4Nodes` on the upper (positive) half via `Fin.natAdd 4`. -/
theorem doubleS4Nodes_natAdd (i : Fin 4) :
    doubleS4Nodes (Fin.natAdd 4 i) =
      (Quadrature.gaussLegendreUnitRule 3).nodes i := by
  have hi : ¬ (Fin.natAdd 4 i).val < 4 := by simp
  rw [doubleS4Nodes_def]
  split_ifs with h
  · exact absurd h hi
  · congr 1; ext; simp

/-- Evaluation of `doubleS4Weights` on the lower (negative) half via `Fin.castAdd 4`. -/
theorem doubleS4Weights_castAdd (i : Fin 4) :
    doubleS4Weights (Fin.castAdd 4 i) =
      (Quadrature.gaussLegendreUnitRule 3).weights (Fin.rev i) := by
  have hi : (Fin.castAdd 4 i).val < 4 := i.isLt
  rw [doubleS4Weights_def]
  split_ifs with h
  · congr 1; ext; simp [Fin.val_rev]
  · exact absurd hi h

/-- Evaluation of `doubleS4Weights` on the upper (positive) half via `Fin.natAdd 4`. -/
theorem doubleS4Weights_natAdd (i : Fin 4) :
    doubleS4Weights (Fin.natAdd 4 i) =
      (Quadrature.gaussLegendreUnitRule 3).weights i := by
  have hi : ¬ (Fin.natAdd 4 i).val < 4 := by simp
  rw [doubleS4Weights_def]
  split_ifs with h
  · exact absurd h hi
  · congr 1; ext; simp

/-- Reflection symmetry of `doubleS4Nodes`: `doubleS4Nodes (Fin.rev m) = -doubleS4Nodes m`. -/
@[simp, grind =]
theorem doubleS4Nodes_rev (m : Fin 8) :
    doubleS4Nodes (Fin.rev m) = -doubleS4Nodes m := by
  rw [doubleS4Nodes_def, doubleS4Nodes_def]
  have hm : m.val < 8 := m.isLt
  have hr : (Fin.rev m).val = 7 - m.val := by simp [Fin.val_rev]
  split_ifs with h1 h2 h2
  · omega
  · congr 2; ext; simp only; omega
  · rw [neg_neg]; congr 1; ext; simp only; omega
  · omega

/-- Reflection symmetry of `doubleS4Weights`: `doubleS4Weights (Fin.rev m) = doubleS4Weights m`. -/
@[simp, grind =]
theorem doubleS4Weights_rev (m : Fin 8) :
    doubleS4Weights (Fin.rev m) = doubleS4Weights m := by
  rw [doubleS4Weights_def, doubleS4Weights_def]
  have hm : m.val < 8 := m.isLt
  have hr : (Fin.rev m).val = 7 - m.val := by simp [Fin.val_rev]
  split_ifs with h1 h2 h2
  · omega
  · congr 1; ext; simp only; omega
  · congr 1; ext; simp only; omega
  · omega

/-- Every double-$S_4$ weight is strictly positive. -/
theorem doubleS4Weights_pos (m : Fin 8) : 0 < doubleS4Weights m := by
  have hpos := Quadrature.isPositive_gaussLegendreUnitRule 3
  rw [Quadrature.UnitRule.isPositive_iff] at hpos
  rw [doubleS4Weights_def]
  split_ifs
  · exact hpos _
  · exact hpos _

/-- Every double-$S_4$ node lies in the open interval `(-1, 1)`. -/
theorem doubleS4Nodes_mem_Ioo (m : Fin 8) : doubleS4Nodes m ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [doubleS4Nodes_def]
  split_ifs
  · have hm' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨3 - m.val, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hm'
    exact ⟨by linarith [hm'.2], by linarith [hm'.1]⟩
  · have hm' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨m.val - 4, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hm'
    exact ⟨by linarith [hm'.1], hm'.2⟩

/-- Every double-$S_4$ node lies in the closed interval `[-1, 1]`. -/
theorem doubleS4Nodes_mem_Icc (m : Fin 8) : doubleS4Nodes m ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (doubleS4Nodes_mem_Ioo m)

/-- A double-$S_4$ node is negative if and only if its index satisfies `m.val < 4`. -/
@[simp, grind =]
theorem doubleS4Nodes_lt_zero_iff (m : Fin 8) : doubleS4Nodes m < 0 ↔ m.val < 4 := by
  rw [doubleS4Nodes_def]
  split_ifs with hm
  · have hm' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨3 - m.val, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hm'
    simpa [hm] using neg_lt_zero.mpr hm'.1
  · have hm' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨m.val - 4, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hm'
    exact iff_of_false (not_lt.mpr hm'.1.le) hm

/-- A double-$S_4$ node is strictly positive if and only if its index satisfies `4 ≤ m.val`. -/
@[simp, grind =]
theorem doubleS4Nodes_pos_iff (m : Fin 8) : 0 < doubleS4Nodes m ↔ 4 ≤ m.val := by
  rw [doubleS4Nodes_def]
  split_ifs with hm
  · have hm' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨3 - m.val, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hm'
    exact iff_of_false (not_lt.mpr (neg_nonpos.mpr hm'.1.le)) (by omega)
  · have hm' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨m.val - 4, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hm'
    exact iff_of_true hm'.1 (by omega)

/-- Every double-$S_4$ node is nonzero. -/
@[simp]
theorem doubleS4Nodes_ne_zero (m : Fin 8) : doubleS4Nodes m ≠ 0 := by
  by_cases hm : m.val < 4
  · exact ((doubleS4Nodes_lt_zero_iff m).mpr hm).ne
  · exact ((doubleS4Nodes_pos_iff m).mpr (by omega)).ne'

/-- The double-$S_4$ nodes are strictly increasing on `Fin 8`. -/
theorem doubleS4Nodes_strictMono : StrictMono doubleS4Nodes := by
  have hmono := Quadrature.strictMono_gaussLegendreUnitNodes 3
  rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hmono
  intro i j hij
  rw [doubleS4Nodes_def, doubleS4Nodes_def]
  split_ifs with hi hj hj
  · rw [neg_lt_neg_iff]
    exact hmono (show (⟨3 - j.val, by omega⟩ : Fin 4) < ⟨3 - i.val, by omega⟩ by
      simp [Fin.lt_def]; omega)
  · have hi' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨3 - i.val, by omega⟩
    have hj' := Quadrature.gaussLegendreUnitNodes_mem_Ioo 3 ⟨j.val - 4, by omega⟩
    rw [← Quadrature.gaussLegendreUnitRule_nodes 3] at hi' hj'
    linarith [hi'.1, hj'.1]
  · exfalso; exact hi (lt_trans hij hj)
  · exact hmono (show (⟨i.val - 4, by omega⟩ : Fin 4) < ⟨j.val - 4, by omega⟩ by
      simp [Fin.lt_def]; omega)

/-- The double-$S_4$ nodes are pairwise distinct. -/
theorem doubleS4Nodes_injective : Function.Injective doubleS4Nodes :=
  doubleS4Nodes_strictMono.injective

private lemma sum_filter_ge_four_eq_sum_natAdd (f : Fin 8 → ℝ) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin 8 ↦ 4 ≤ m.val), f m =
      ∑ i : Fin 4, f (Fin.natAdd 4 i) := by
  refine Finset.sum_bij (fun m _ ↦ ⟨m.val - 4, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_) (fun i _ ↦ ?_) (fun m hm ↦ ?_)
  · have hm1 : 4 ≤ m₁.val := (Finset.mem_filter.mp hm₁).2
    have hm2 : 4 ≤ m₂.val := (Finset.mem_filter.mp hm₂).2
    have hv : m₁.val - 4 = m₂.val - 4 := congrArg Fin.val hEq
    ext; omega
  · refine ⟨Fin.natAdd 4 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    ext; simp
  · have hm' : 4 ≤ m.val := (Finset.mem_filter.mp hm).2
    congr 1; ext; simp; omega

private lemma sum_filter_lt_four_eq_sum_castAdd (f : Fin 8 → ℝ) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4), f m =
      ∑ i : Fin 4, f (Fin.castAdd 4 i) := by
  refine Finset.sum_bij (fun m hm ↦ ⟨m.val, (Finset.mem_filter.mp hm).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hEq ↦ ?_) (fun i _ ↦ ?_) (fun _ _ ↦ rfl)
  · have hv : _ = _ := congrArg (Fin.val (n := 4)) hEq
    exact Fin.ext hv
  · exact ⟨Fin.castAdd 4 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩

/-- **Positive half-range exactness of double-$S_4$**: the four positive double-$S_4$ directions
integrate every polynomial of degree at most $7$ exactly over $[0, 1]$. -/
theorem doubleS4_halfRange_pos_exact {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin 8 ↦ 4 ≤ m.val),
        p.eval (doubleS4Nodes m) * doubleS4Weights m =
      ∫ x in (0 : ℝ)..1, p.eval x := by
  rw [sum_filter_ge_four_eq_sum_natAdd]
  have hsum : ∑ i : Fin 4, p.eval (doubleS4Nodes (Fin.natAdd 4 i)) *
        doubleS4Weights (Fin.natAdd 4 i) =
      (Quadrature.gaussLegendreUnitRule 3).eval (fun t ↦ p.eval t) := by
    rw [Quadrature.UnitRule.eval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [doubleS4Nodes_natAdd, doubleS4Weights_natAdd, smul_eq_mul, mul_comm]
  rw [hsum]
  exact Quadrature.isExactOfDegree_gaussLegendreUnitRule 3 p (by omega)

/-- **Negative half-range exactness of double-$S_4$**: the four negative double-$S_4$ directions
integrate every polynomial of degree at most $7$ exactly over $[-1, 0]$. -/
theorem doubleS4_halfRange_neg_exact {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4),
        p.eval (doubleS4Nodes m) * doubleS4Weights m =
      ∫ x in (-1 : ℝ)..0, p.eval x := by
  rw [sum_filter_lt_four_eq_sum_castAdd]
  let q : ℝ[X] := p.comp (-Polynomial.X)
  have hq_deg : q.natDegree ≤ 7 := by
    have hneg : (-Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ hneg)).trans
      (by simpa using hp)
  have hq_eval : ∀ t : ℝ, q.eval t = p.eval (-t) := fun t ↦ by
    simp [q, Polynomial.eval_comp]
  have hrev : ∑ i : Fin 4, p.eval (doubleS4Nodes (Fin.castAdd 4 i)) *
        doubleS4Weights (Fin.castAdd 4 i) =
      (Quadrature.gaussLegendreUnitRule 3).eval (fun t ↦ q.eval t) := by
    calc ∑ i : Fin 4, p.eval (doubleS4Nodes (Fin.castAdd 4 i)) *
          doubleS4Weights (Fin.castAdd 4 i)
        = ∑ i : Fin 4,
            q.eval ((Quadrature.gaussLegendreUnitRule 3).nodes (Fin.rev i)) *
              (Quadrature.gaussLegendreUnitRule 3).weights (Fin.rev i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [doubleS4Nodes_castAdd, doubleS4Weights_castAdd, hq_eval]
      _ = ∑ j : Fin 4,
            q.eval ((Quadrature.gaussLegendreUnitRule 3).nodes j) *
              (Quadrature.gaussLegendreUnitRule 3).weights j :=
            Equiv.sum_comp Fin.revPerm
              (fun j : Fin 4 ↦ q.eval ((Quadrature.gaussLegendreUnitRule 3).nodes j) *
                (Quadrature.gaussLegendreUnitRule 3).weights j)
      _ = (Quadrature.gaussLegendreUnitRule 3).eval (fun t ↦ q.eval t) := by
            rw [Quadrature.UnitRule.eval_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_eq_mul, mul_comm]
  rw [hrev, Quadrature.isExactOfDegree_gaussLegendreUnitRule 3 q (by omega)]
  simp_rw [hq_eval]
  simpa using intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x ↦ p.eval x)

/-- **Full-range polynomial exactness of double-$S_4$**: the $8$-point double-$S_4$
Gauss–Legendre rule integrates every polynomial of degree at most $7$ exactly over $[-1, 1]$. -/
theorem doubleS4_isExactAngularQuadrature_poly {p : ℝ[X]} (hp : p.natDegree ≤ 7) :
    ∑ m : Fin 8, p.eval (doubleS4Nodes m) * doubleS4Weights m =
      ∫ x in (-1 : ℝ)..1, p.eval x := by
  have hsplit : ∑ m : Fin 8, p.eval (doubleS4Nodes m) * doubleS4Weights m =
      (∑ m ∈ Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4),
          p.eval (doubleS4Nodes m) * doubleS4Weights m) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin 8 ↦ 4 ≤ m.val),
          p.eval (doubleS4Nodes m) * doubleS4Weights m) := by
    rw [Fin.sum_univ_add (a := 4) (b := 4),
      sum_filter_lt_four_eq_sum_castAdd (fun m ↦ p.eval (doubleS4Nodes m) * doubleS4Weights m),
      sum_filter_ge_four_eq_sum_natAdd (fun m ↦ p.eval (doubleS4Nodes m) * doubleS4Weights m)]
  have hp_cont : Continuous fun x : ℝ ↦ p.eval x := continuous_poly_eval p
  rw [hsplit, doubleS4_halfRange_neg_exact hp, doubleS4_halfRange_pos_exact hp,
    intervalIntegral.integral_add_adjacent_intervals
      (hp_cont.intervalIntegrable (-1) 0) (hp_cont.intervalIntegrable 0 1)]

/-- **Exactness of the double-$S_4$ Gauss–Legendre quadrature set**: exact of degree $7$ on
$[-1, 1]$ (and hence of degree $4$). -/
theorem doubleS4_isExactAngularQuadrature :
    IsExactAngularQuadrature doubleS4Nodes doubleS4Weights 7 := by
  rw [isExactAngularQuadrature_iff_poly]
  intro p hp
  exact doubleS4_isExactAngularQuadrature_poly hp

/-- Degree-$4$ exactness specialization of the double-$S_4$ Gauss–Legendre quadrature set,
supporting all $P_2$ moment-orthogonality and remainder properties. -/
theorem doubleS4_isExactAngularQuadrature_four :
    IsExactAngularQuadrature doubleS4Nodes doubleS4Weights 4 :=
  doubleS4_isExactAngularQuadrature.mono (by omega)

end Papers.arxiv_2103_02726
