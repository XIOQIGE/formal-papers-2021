module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2107_11718.Defs
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Main Exponent Range and Global Hölder Regularity of Radial Potentials

This module formalizes the main exponent range `InMainRange` (`\eqref{range}`), the first and
second radial derivative identities (`\eqref{f1}`, `\eqref{f2}`), global regularity
$C^{\lceil \alpha \rceil - 1, \alpha - (\lceil \alpha \rceil - 1)}_{\mathrm{loc}}(\mathbb{R})$
of `radialProfile α β μ e`, the non-odd-integer
$C^{\lfloor \alpha \rfloor, \alpha - \lfloor \alpha \rfloor}_{\mathrm{loc}}(\mathbb{R})$
regularity asserted in Theorem `\ref{T:main}`, global $C^3$ regularity and positivity of the third
derivative in dimension $n = 1$ for $\alpha > 3$, and the odd-integer counterexamples at
$(\alpha, n) = (3, 2)$ and $(\alpha, n) = (5, 1)$ for $\mu = \delta_0$.

## Main declarations

* Exponent range and profile symmetries:
  `Papers.«arxiv-2107.11718».InMainRange`, `Papers.«arxiv-2107.11718».radialProfile_eq_of_unit`,
  `Papers.«arxiv-2107.11718».radialProfile_two_eq`,
  `Papers.«arxiv-2107.11718».radialProfile_dirac_zero`.
* Global $C^2$ derivative formulas and sharp Hölder regularity:
  `Papers.«arxiv-2107.11718».contDiff_two_radialProfile_of_hasCompactSupportMeasure`,
  `Papers.«arxiv-2107.11718».deriv_radialProfile_eq`,
  `Papers.«arxiv-2107.11718».iteratedDeriv_two_radialProfile_eq`,
  `Papers.«arxiv-2107.11718».radialProfile_contDiff_ceil_sub_one`,
  `Papers.«arxiv-2107.11718».radialProfile_holderWith_ceil_sub_one`,
  `Papers.«arxiv-2107.11718».radialProfile_holderOnWith_ceil_sub_one`,
  `Papers.«arxiv-2107.11718».radialProfile_contDiff_floor_of_not_odd`,
  `Papers.«arxiv-2107.11718».radialProfile_holderOnWith_floor_of_not_odd`.
* One-dimensional third derivative and odd-integer counterexamples:
  `Papers.«arxiv-2107.11718».contDiff_three_radialProfile_one_dim`,
  `Papers.«arxiv-2107.11718».iteratedDeriv_three_radialProfile_one_dim_pos`,
  `Papers.«arxiv-2107.11718».not_contDiffAt_three_radialProfile_dirac_zero_fin_two`,
  `Papers.«arxiv-2107.11718».not_contDiffAt_five_radialProfile_dirac_zero_fin_one`.

## Source correspondence

* `main.tex`: Theorem `\ref{T:main}`, `\eqref{range}`,
  `\eqref{f0}`, `\eqref{f1}`, `\eqref{f2}`, lines 598–616, 836–873.

## Formalization notes

* At odd integers $\alpha \in \{3, 5, \dots\}$, the claim $f_\mu \in C^{\lfloor \alpha \rfloor,
  \alpha - \lfloor \alpha \rfloor}_{\mathrm{loc}}(\mathbb{R})$ fails for $\mu = \delta_0 \in
  \mathcal{P}_c^{ss}(\mathbb{R}^n)$ because $f_{\delta_0}^{(\alpha)}$ jumps at $0$
  (`not_contDiffAt_three_radialProfile_dirac_zero_fin_two`,
  `not_contDiffAt_five_radialProfile_dirac_zero_fin_one`); the sharp unconditional global
  regularity is $C^{\lceil \alpha \rceil - 1, \alpha - (\lceil \alpha \rceil - 1)}(\mathbb{R})$.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Main exponent range and basic radial profile identities -/

section RangeAndBasics

/-- Admissible exponent-dimension triples `(n, α, β)` along the centrifugal frontier:
`β = 2` with `2 < α < 4` when `n ≥ 2`, or `3 < α` when `n = 1`. -/
def InMainRange (n : ℕ) (α β : ℝ) : Prop :=
  β = 2 ∧ ((2 ≤ n ∧ 2 < α ∧ α < 4) ∨ (n = 1 ∧ 3 < α))

/-- Definitional expansion of `InMainRange`. -/
theorem inMainRange_def (n : ℕ) (α β : ℝ) :
    InMainRange n α β ↔ β = 2 ∧ ((2 ≤ n ∧ 2 < α ∧ α < 4) ∨ (n = 1 ∧ 3 < α)) := by rw [InMainRange]

/-- Equivalence characterizing `InMainRange`. -/
@[simp, grind =]
theorem inMainRange_iff {n : ℕ} {α β : ℝ} :
    InMainRange n α β ↔ β = 2 ∧ ((2 ≤ n ∧ 2 < α ∧ α < 4) ∨ (n = 1 ∧ 3 < α)) := by rw [InMainRange]

theorem InMainRange.beta_eq {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : β = 2 := h.1
theorem InMainRange.two_lt_alpha {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : 2 < α := by
  rcases h.2 with ⟨_, hα, _⟩ | ⟨_, hα⟩ <;> linarith
theorem InMainRange.three_lt_alpha_of_eq_one {α β : ℝ} (h : InMainRange 1 α β) : 3 < α := by
  rcases h.2 with ⟨hn, _⟩ | ⟨_, hα⟩; · omega
  · exact hα
theorem InMainRange.alpha_lt_four_of_two_le {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    (hn : 2 ≤ n) : α < 4 := by
  rcases h.2 with ⟨_, _, hα⟩ | ⟨hn1, _⟩; · exact hα
  · omega
theorem InMainRange.one_le_dim {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : 1 ≤ n := by
  rcases h.2 with ⟨hn, _⟩ | ⟨rfl, _⟩ <;> omega
theorem InMainRange.ne_zero_dim {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : NeZero n :=
  ⟨by have := h.one_le_dim; omega⟩
theorem InMainRange.beta_pos {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : 0 < β := by
  rw [h.beta_eq]; norm_num
theorem InMainRange.one_lt_beta {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : 1 < β := by
  rw [h.beta_eq]; norm_num
theorem InMainRange.beta_lt_alpha {n : ℕ} {α β : ℝ} (h : InMainRange n α β) : β < α := by
  rw [h.beta_eq]; exact h.two_lt_alpha

/-- For a spherically symmetric measure, `radialProfile α β μ e` does not depend on the choice
of unit vector `e`. -/
theorem radialProfile_eq_of_unit {n : ℕ} (α β : ℝ) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsSphericallySymmetric μ) {e₁ e₂ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (r : ℝ) : radialProfile α β μ e₁ r = radialProfile α β μ e₂ r :=
  radialProfile_eq_of_isSphericallySymmetric α β hμ (he₁.trans he₂.symm) r

/-- Explicit formula for `radialProfile α 2 (Measure.dirac 0) e r` when `‖e‖ = 1`. -/
theorem radialProfile_dirac_zero {n : ℕ} (α : ℝ) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (r : ℝ) :
    radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e r =
      |r| ^ α / α - r ^ 2 / 2 := by
  rw [radialProfile_apply, potentialConv_apply, integral_dirac, sub_zero, interactionKernel_apply,
    powerKernel_apply, powerKernel_apply, norm_smul, Real.norm_eq_abs, he, mul_one,
    Real.rpow_two, sq_abs]

private lemma norm_smul_sub_sq_eq {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖r • e - y‖ ^ 2 = (r - ⟪y, e⟫) ^ 2 + ‖y - ⟪y, e⟫ • e‖ ^ 2 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hey : ⟪e, y - ⟪y, e⟫ • e⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hee, mul_one, real_inner_comm, sub_self]
  have hdec : r • e - y = (r - ⟪y, e⟫) • e - (y - ⟪y, e⟫ • e) := by
    rw [sub_smul]; abel
  rw [hdec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one,
    inner_smul_left, hey, mul_zero, mul_zero, sub_zero]

private lemma norm_smul_sub_rpow_eq {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (p r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖r • e - y‖ ^ p = ((r - ⟪y, e⟫) ^ 2 + ‖y - ⟪y, e⟫ • e‖ ^ 2) ^ (p / 2) := by
  conv_lhs => rw [show p = (2 : ℝ) * (p / 2) by ring]
  rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, norm_smul_sub_sq_eq he r y]

private lemma sub_inner_smul_eq_zero_of_one {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1)
    (y : EuclideanSpace ℝ (Fin 1)) : y - ⟪y, e⟫ • e = 0 := by
  have hee : e 0 * e 0 = 1 := by
    have h1 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at h1
    exact h1
  ext i; fin_cases i
  have hin : ⟪y, e⟫ = y 0 * e 0 := by simp [PiLp.inner_apply, mul_comm]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hin]
  calc y 0 - y 0 * e 0 * e 0 = y 0 * (1 - e 0 * e 0) := by ring
    _ = 0 := by rw [hee, sub_self, mul_zero]

/-- Decomposition of `radialProfile α 2 μ e r` for compactly supported measures into the
`α`-potential and a quadratic polynomial. -/
theorem radialProfile_two_eq {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (r : ℝ) :
    radialProfile α 2 μ e r =
      (1 / α) * (∫ y, ‖r • e - y‖ ^ α ∂μ) - (1 / 2) * r ^ 2 +
        r * ⟪∫ y, y ∂μ, e⟫ - (1 / 2) * ∫ y, ‖y‖ ^ 2 ∂μ := by
  have := hc.isProbabilityMeasure
  have hint_α : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖r • e - y‖ ^ α / α) μ :=
    hc.integrable_continuous
      (((continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr hα).div_const α)
  have hint_2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖r • e - y‖ ^ (2 : ℝ) / 2) μ :=
    hc.integrable_continuous
      (((continuous_const.sub continuous_id).norm.rpow_const
        fun _ ↦ Or.inr (by norm_num)).div_const 2)
  have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).mp hc.integrable_norm
  have hint_in : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪e, y⟫) μ :=
    hc.integrable_continuous (continuous_const.inner continuous_id)
  have hint_nsq : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) μ :=
    hc.integrable_continuous (continuous_norm.pow 2)
  have hcomp : ∫ y, ⟪e, y⟫ ∂μ = ⟪∫ y, y ∂μ, e⟫ := by
    rw [real_inner_comm e (∫ y, y ∂μ)]
    simpa [innerSL_apply_apply] using
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) e).integral_comp_comm hint_y
  have hquad : ∫ y, ‖r • e - y‖ ^ (2 : ℝ) / 2 ∂μ =
      (1 / 2) * r ^ 2 - r * ⟪∫ y, y ∂μ, e⟫ + (1 / 2) * ∫ y, ‖y‖ ^ 2 ∂μ := by
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n), ‖r • e - y‖ ^ (2 : ℝ) / 2 =
        (r ^ 2 / 2 - r * ⟪e, y⟫) + (1 / 2) * ‖y‖ ^ 2 := fun y ↦ by
      rw [Real.rpow_two, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he,
        one_pow, mul_one, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]; ring
    simp_rw [hpt]
    rw [integral_add (f := fun y ↦ r ^ 2 / 2 - r * ⟪e, y⟫) (g := fun y ↦ (1 / 2) * ‖y‖ ^ 2)
        ((integrable_const _).sub (hint_in.const_mul _)) (hint_nsq.const_mul _),
      integral_sub (f := fun _ ↦ r ^ 2 / 2) (g := fun y ↦ r * ⟪e, y⟫)
        (integrable_const _) (hint_in.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hcomp]
    ring
  rw [radialProfile_apply, potentialConv_apply]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ interactionKernel α 2 (r • e - y)) =
      fun y ↦ ‖r • e - y‖ ^ α / α - ‖r • e - y‖ ^ (2 : ℝ) / 2 := by
    ext y; simp [interactionKernel_apply, powerKernel_apply]
  rw [heq, integral_sub hint_α hint_2, hquad, integral_div]
  ring

end RangeAndBasics

/-! ### Section 2: Uniform Hölder bounds for derivatives of `(t^2 + c^2)^{α/2}` -/

section RpowQuadPoly

private def rpowQuadPoly (α c : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | j + 1 =>
    (rpowQuadPoly α c j).derivative * (Polynomial.X ^ 2 + Polynomial.C (c ^ 2)) +
      Polynomial.C (α - 2 * (j : ℝ)) * Polynomial.X * rpowQuadPoly α c j

private lemma rpowQuadPoly_coeff_succ (α c : ℝ) (j m : ℕ) :
    (rpowQuadPoly α c (j + 1)).coeff m =
      (if 2 ≤ m then ((m : ℝ) - 1) * (rpowQuadPoly α c j).coeff (m - 1) else 0) +
        ((m : ℝ) + 1) * (rpowQuadPoly α c j).coeff (m + 1) * c ^ 2 +
        (if 1 ≤ m then (α - 2 * (j : ℝ)) * (rpowQuadPoly α c j).coeff (m - 1) else 0) := by
  rw [rpowQuadPoly, Polynomial.coeff_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
    Polynomial.coeff_derivative, mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul]
  rcases m with _ | _ | m
  · rw [sq, ← mul_assoc]; simp
  · rw [sq, ← mul_assoc]
    simp [Polynomial.coeff_derivative, -mul_eq_mul_right_iff]
    ring
  · rw [sq, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    simp; ring

private lemma rpowQuadPoly_coeff_eq_zero_of_lt (α c : ℝ) (j : ℕ) :
    ∀ m : ℕ, j < m → (rpowQuadPoly α c j).coeff m = 0 := by
  induction j with
  | zero =>
    intro m hm
    rw [rpowQuadPoly, Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  | succ j ih =>
    intro m hm
    rw [rpowQuadPoly_coeff_succ]
    have h1 : (rpowQuadPoly α c j).coeff (m - 1) = 0 := ih (m - 1) (by omega)
    have h2 : (rpowQuadPoly α c j).coeff (m + 1) = 0 := ih (m + 1) (by omega)
    simp [h1, h2]

private lemma rpowQuadPoly_natDegree_le (α c : ℝ) (j : ℕ) :
    (rpowQuadPoly α c j).natDegree ≤ j :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (rpowQuadPoly_coeff_eq_zero_of_lt α c j)

private lemma rpowQuadPoly_eval_eq_sum (α c : ℝ) (j : ℕ) (t : ℝ) :
    (rpowQuadPoly α c j).eval t =
      ∑ m ∈ Finset.range (j + 1), (rpowQuadPoly α c j).coeff m * t ^ m :=
  Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (rpowQuadPoly_natDegree_le α c j)) t

private lemma continuous_rpowQuadPoly_coeff (α : ℝ) (j m : ℕ) :
    Continuous (fun c : ℝ ↦ (rpowQuadPoly α c j).coeff m) := by
  induction j generalizing m with
  | zero => simp only [rpowQuadPoly]; exact continuous_const
  | succ j ih =>
    simp_rw [rpowQuadPoly_coeff_succ]
    refine (Continuous.add ?_ ?_).add ?_
    · by_cases hm : 2 ≤ m <;> simp only [hm, ↓reduceIte]
      · exact continuous_const.mul (ih (m - 1))
      · exact continuous_const
    · exact (continuous_const.mul (ih (m + 1))).mul (continuous_pow 2)
    · by_cases hm : 1 ≤ m <;> simp only [hm, ↓reduceIte]
      · exact continuous_const.mul (ih (m - 1))
      · exact continuous_const

private lemma continuous_rpowQuadPoly_eval (α : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ (rpowQuadPoly α p.1 j).eval p.2) := by
  simp_rw [rpowQuadPoly_eval_eq_sum]
  exact continuous_finsetSum _ fun m _ ↦
    ((continuous_rpowQuadPoly_coeff α j m).comp continuous_fst).mul
      ((continuous_pow m).comp continuous_snd)

private def rpowQuadCoeffBound (α : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, m =>
    (if 2 ≤ m then ((m : ℝ) - 1) * rpowQuadCoeffBound α j (m - 1) else 0) +
      ((m : ℝ) + 1) * rpowQuadCoeffBound α j (m + 1) +
      (if 1 ≤ m then |α - 2 * (j : ℝ)| * rpowQuadCoeffBound α j (m - 1) else 0)

private lemma rpowQuadCoeffBound_nonneg (α : ℝ) (j m : ℕ) : 0 ≤ rpowQuadCoeffBound α j m := by
  induction j generalizing m with
  | zero => cases m <;> simp [rpowQuadCoeffBound]
  | succ j ih =>
    rw [rpowQuadCoeffBound]
    refine add_nonneg (add_nonneg ?_ (mul_nonneg (by positivity) (ih (m + 1)))) ?_
    · split_ifs with hm
      · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))) (ih (m - 1))
      · exact le_rfl
    · split_ifs with hm
      · exact mul_nonneg (abs_nonneg _) (ih (m - 1))
      · exact le_rfl

private lemma abs_rpowQuadPoly_coeff_le (α c : ℝ) (j m : ℕ) (hm : m ≤ j) :
    |(rpowQuadPoly α c j).coeff m| ≤ rpowQuadCoeffBound α j m * |c| ^ (j - m) := by
  induction j generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp [rpowQuadPoly, rpowQuadCoeffBound]
  | succ j ih =>
    rw [rpowQuadPoly_coeff_succ, rpowQuadCoeffBound]
    have h1 : |if 2 ≤ m then ((m : ℝ) - 1) * (rpowQuadPoly α c j).coeff (m - 1) else 0| ≤
        (if 2 ≤ m then ((m : ℝ) - 1) * rpowQuadCoeffBound α j (m - 1) else 0) *
          |c| ^ (j + 1 - m) := by
      split_ifs with hm2
      · have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 :=
          sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))
        rw [abs_mul, abs_of_nonneg hm1_nn, show j + 1 - m = j - (m - 1) by omega, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (m - 1) (by omega)) hm1_nn
      · simp
    have h2 : |((m : ℝ) + 1) * (rpowQuadPoly α c j).coeff (m + 1) * c ^ 2| ≤
        ((m : ℝ) + 1) * rpowQuadCoeffBound α j (m + 1) * |c| ^ (j + 1 - m) := by
      by_cases hm1 : m + 1 ≤ j
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), abs_pow c 2]
        calc ((m : ℝ) + 1) * |(rpowQuadPoly α c j).coeff (m + 1)| * |c| ^ 2
            ≤ ((m : ℝ) + 1) * (rpowQuadCoeffBound α j (m + 1) * |c| ^ (j - (m + 1))) *
                |c| ^ 2 := by gcongr; exact ih (m + 1) hm1
          _ = ((m : ℝ) + 1) * rpowQuadCoeffBound α j (m + 1) *
                (|c| ^ (j - (m + 1)) * |c| ^ 2) := by ring
          _ = ((m : ℝ) + 1) * rpowQuadCoeffBound α j (m + 1) * |c| ^ (j + 1 - m) := by
              rw [← pow_add, show j - (m + 1) + 2 = j + 1 - m by omega]
      · rw [rpowQuadPoly_coeff_eq_zero_of_lt α c j (m + 1) (by omega), mul_zero, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (rpowQuadCoeffBound_nonneg α j (m + 1)))
          (pow_nonneg (abs_nonneg _) _)
    have h3 : |if 1 ≤ m then (α - 2 * (j : ℝ)) * (rpowQuadPoly α c j).coeff (m - 1) else 0| ≤
        (if 1 ≤ m then |α - 2 * (j : ℝ)| * rpowQuadCoeffBound α j (m - 1) else 0) *
          |c| ^ (j + 1 - m) := by
      split_ifs with hm1
      · rw [abs_mul, show j + 1 - m = j - (m - 1) by omega, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (m - 1) (by omega)) (abs_nonneg _)
      · simp
    conv_rhs => rw [add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

private def rpowQuadBoundConst (α : ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1), rpowQuadCoeffBound α j m

private lemma rpowQuadBoundConst_nonneg (α : ℝ) (j : ℕ) : 0 ≤ rpowQuadBoundConst α j :=
  Finset.sum_nonneg fun m _ ↦ rpowQuadCoeffBound_nonneg α j m

private lemma abs_rpowQuadPoly_eval_le (α c t : ℝ) (j : ℕ) :
    |(rpowQuadPoly α c j).eval t| ≤ rpowQuadBoundConst α j * (t ^ 2 + c ^ 2) ^ ((j : ℝ) / 2) := by
  have hsq : 0 ≤ t ^ 2 + c ^ 2 := by positivity
  have htsq : |t| ≤ (t ^ 2 + c ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg c))
  have hcsq : |c| ≤ (t ^ 2 + c ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t))
  rw [rpowQuadPoly_eval_eq_sum]
  calc |∑ m ∈ Finset.range (j + 1), (rpowQuadPoly α c j).coeff m * t ^ m|
      ≤ ∑ m ∈ Finset.range (j + 1), |(rpowQuadPoly α c j).coeff m * t ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (j + 1), rpowQuadCoeffBound α j m * (t ^ 2 + c ^ 2) ^ ((j : ℝ) / 2) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [abs_mul, abs_pow t m]
        calc |(rpowQuadPoly α c j).coeff m| * |t| ^ m
            ≤ (rpowQuadCoeffBound α j m * |c| ^ (j - m)) * |t| ^ m :=
              mul_le_mul_of_nonneg_right (abs_rpowQuadPoly_coeff_le α c j m hm_le)
                (pow_nonneg (abs_nonneg _) _)
          _ = rpowQuadCoeffBound α j m * (|c| ^ (j - m) * |t| ^ m) := by ring
          _ ≤ rpowQuadCoeffBound α j m *
                (((t ^ 2 + c ^ 2) ^ (1 / 2 : ℝ)) ^ (j - m) *
                  ((t ^ 2 + c ^ 2) ^ (1 / 2 : ℝ)) ^ m) := by
              gcongr; exact rpowQuadCoeffBound_nonneg α j m
          _ = rpowQuadCoeffBound α j m * (t ^ 2 + c ^ 2) ^ ((j : ℝ) / 2) := by
              rw [← pow_add, Nat.sub_add_cancel hm_le, ← Real.rpow_natCast, ← Real.rpow_mul hsq]
              congr 2; ring
    _ = rpowQuadBoundConst α j * (t ^ 2 + c ^ 2) ^ ((j : ℝ) / 2) := by
        rw [← Finset.sum_mul, rpowQuadBoundConst]

private lemma rpowQuadPoly_zero_eq (α : ℝ) (j : ℕ) :
    rpowQuadPoly α 0 j = Polynomial.C (∏ i ∈ Finset.range j, (α - (i : ℝ))) * Polynomial.X ^ j := by
  induction j with
  | zero => simp [rpowQuadPoly]
  | succ j ih =>
    rw [rpowQuadPoly, ih, zero_pow two_ne_zero, Polynomial.C_0, add_zero,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Finset.prod_range_succ, Polynomial.C_mul]
    have h1 : Polynomial.C (∏ i ∈ Finset.range j, (α - (i : ℝ))) *
          (Polynomial.C (j : ℝ) * Polynomial.X ^ (j - 1)) * Polynomial.X ^ 2 =
        Polynomial.C ((j : ℝ) * ∏ i ∈ Finset.range j, (α - (i : ℝ))) * Polynomial.X ^ (j + 1) := by
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel]
        calc Polynomial.C (∏ i ∈ Finset.range (j + 1), (α - (i : ℝ))) *
              (Polynomial.C ((j + 1 : ℕ) : ℝ) * Polynomial.X ^ j) * Polynomial.X ^ 2
            = (Polynomial.C (∏ i ∈ Finset.range (j + 1), (α - (i : ℝ))) *
                Polynomial.C ((j + 1 : ℕ) : ℝ)) * (Polynomial.X ^ j * Polynomial.X ^ 2) := by ring
          _ = Polynomial.C (((j + 1 : ℕ) : ℝ) *
                ∏ i ∈ Finset.range (j + 1), (α - (i : ℝ))) * Polynomial.X ^ (j + 2) := by
              rw [← Polynomial.C_mul, mul_comm (∏ _ ∈ _, _), ← pow_add]
    have h2 : Polynomial.C (α - 2 * (j : ℝ)) * Polynomial.X *
          (Polynomial.C (∏ i ∈ Finset.range j, (α - (i : ℝ))) * Polynomial.X ^ j) =
        Polynomial.C ((α - 2 * (j : ℝ)) * ∏ i ∈ Finset.range j, (α - (i : ℝ))) *
          Polynomial.X ^ (j + 1) := by
      calc Polynomial.C (α - 2 * (j : ℝ)) * Polynomial.X *
            (Polynomial.C (∏ i ∈ Finset.range j, (α - (i : ℝ))) * Polynomial.X ^ j)
          = (Polynomial.C (α - 2 * (j : ℝ)) * Polynomial.C (∏ i ∈ Finset.range j, (α - (i : ℝ)))) *
              (Polynomial.X * Polynomial.X ^ j) := by ring
        _ = Polynomial.C ((α - 2 * (j : ℝ)) * ∏ i ∈ Finset.range j, (α - (i : ℝ))) *
              Polynomial.X ^ (j + 1) := by rw [← Polynomial.C_mul, ← pow_succ']
    rw [h1, h2, ← add_mul, ← Polynomial.C_add, ← Polynomial.C_mul]
    congr 2; ring

private def rpowQuadDeriv (α c : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (rpowQuadPoly α c j).eval t * (t ^ 2 + c ^ 2) ^ (α / 2 - (j : ℝ))

private lemma abs_rpowQuadDeriv_le_of_pos (α : ℝ) {c t : ℝ} (j : ℕ) (hpos : 0 < t ^ 2 + c ^ 2) :
    |rpowQuadDeriv α c j t| ≤ rpowQuadBoundConst α j * (t ^ 2 + c ^ 2) ^ ((α - (j : ℝ)) / 2) := by
  rw [rpowQuadDeriv, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  calc |(rpowQuadPoly α c j).eval t| * (t ^ 2 + c ^ 2) ^ (α / 2 - (j : ℝ))
      ≤ (rpowQuadBoundConst α j * (t ^ 2 + c ^ 2) ^ ((j : ℝ) / 2)) *
          (t ^ 2 + c ^ 2) ^ (α / 2 - (j : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_rpowQuadPoly_eval_le α c t j) (Real.rpow_nonneg hpos.le _)
    _ = rpowQuadBoundConst α j * ((t ^ 2 + c ^ 2) ^ ((j : ℝ) / 2) *
          (t ^ 2 + c ^ 2) ^ (α / 2 - (j : ℝ))) := by ring
    _ = rpowQuadBoundConst α j * (t ^ 2 + c ^ 2) ^ ((α - (j : ℝ)) / 2) := by
        rw [← Real.rpow_add hpos]; congr 2; ring

private lemma abs_rpowQuadDeriv_le (α c t : ℝ) (j : ℕ) (hj : (j : ℝ) < α) :
    |rpowQuadDeriv α c j t| ≤ rpowQuadBoundConst α j * (t ^ 2 + c ^ 2) ^ ((α - (j : ℝ)) / 2) := by
  have hsq : 0 ≤ t ^ 2 + c ^ 2 := by positivity
  rcases eq_or_lt_of_le hsq with h0 | hpos
  · have ht0 : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    subst ht0; subst hc0
    simp only [rpowQuadDeriv, zero_pow two_ne_zero, add_zero,
      Real.zero_rpow (by linarith : (α - (j : ℝ)) / 2 ≠ 0), mul_zero]
    rcases j with _ | j
    · simp [rpowQuadPoly, Real.zero_rpow (by linarith : α / 2 ≠ 0)]
    · rw [rpowQuadPoly_zero_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero j), mul_zero, zero_mul, abs_zero]
  · exact abs_rpowQuadDeriv_le_of_pos α j hpos

private lemma continuous_rpowQuadDeriv (α : ℝ) {j : ℕ} (hj : (j : ℝ) < α) :
    Continuous (fun p : ℝ × ℝ ↦ rpowQuadDeriv α p.1 j p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨c₀, t₀⟩
  by_cases h0 : t₀ ^ 2 + c₀ ^ 2 = 0
  · have ht0 : t₀ = 0 := by nlinarith [sq_nonneg t₀, sq_nonneg c₀]
    have hc0 : c₀ = 0 := by nlinarith [sq_nonneg t₀, sq_nonneg c₀]
    subst ht0; subst hc0
    have hr0 : rpowQuadDeriv α 0 j 0 = 0 := by
      have h := abs_rpowQuadDeriv_le α 0 0 j hj
      simp only [zero_pow two_ne_zero, add_zero,
        Real.zero_rpow (by linarith : (α - (j : ℝ)) / 2 ≠ 0), mul_zero, abs_nonpos_iff] at h
      exact h
    rw [ContinuousAt, hr0, tendsto_zero_iff_norm_tendsto_zero]
    have hcont_bd : Continuous (fun p : ℝ × ℝ ↦
        rpowQuadBoundConst α j * (p.2 ^ 2 + p.1 ^ 2) ^ ((α - (j : ℝ)) / 2)) :=
      continuous_const.mul (((continuous_pow 2).comp continuous_snd).add
        ((continuous_pow 2).comp continuous_fst) |>.rpow_const fun _ ↦ Or.inr (by linarith))
    have hlim : Tendsto (fun p : ℝ × ℝ ↦
        rpowQuadBoundConst α j * (p.2 ^ 2 + p.1 ^ 2) ^ ((α - (j : ℝ)) / 2))
        (𝓝 (0, 0)) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : (α - (j : ℝ)) / 2 ≠ 0)] using hcont_bd.tendsto (0, 0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim
    intro p; simpa [Real.norm_eq_abs] using abs_rpowQuadDeriv_le α p.1 p.2 j hj
  · have hpos : 0 < t₀ ^ 2 + c₀ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    exact (continuous_rpowQuadPoly_eval α j).continuousAt.mul
      ((((continuousAt_snd.pow 2).add (continuousAt_fst.pow 2))).rpow_const (Or.inl hpos.ne'))

private lemma hasDerivAt_rpowQuadDeriv_of_ne_zero (α c t : ℝ) (j : ℕ) (hpos : 0 < t ^ 2 + c ^ 2) :
    HasDerivAt (fun x ↦ rpowQuadDeriv α c j x) (rpowQuadDeriv α c (j + 1) t) t := by
  have hp : HasDerivAt (fun x ↦ (rpowQuadPoly α c j).eval x)
      ((rpowQuadPoly α c j).derivative.eval t) t := (rpowQuadPoly α c j).hasDerivAt t
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + c ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (c ^ 2)
  have hrpow := hbase.rpow_const (p := α / 2 - (j : ℝ)) (Or.inl hpos.ne')
  refine (hp.mul hrpow).congr_deriv ?_
  have h1 : (t ^ 2 + c ^ 2) ^ (α / 2 - (j : ℝ)) =
      (t ^ 2 + c ^ 2) * (t ^ 2 + c ^ 2) ^ (α / 2 - ((j + 1 : ℕ) : ℝ)) := by
    conv_lhs => rw [show α / 2 - (j : ℝ) = 1 + (α / 2 - ((j + 1 : ℕ) : ℝ)) by push_cast; ring]
    rw [Real.rpow_add hpos, Real.rpow_one]
  have h2 : α / 2 - (j : ℝ) - 1 = α / 2 - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [rpowQuadDeriv, rpowQuadPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [h1, h2]
  ring

private lemma hasDerivAt_rpowQuadDeriv (α c t : ℝ) {j : ℕ} (hj : ((j + 1 : ℕ) : ℝ) < α) :
    HasDerivAt (fun x ↦ rpowQuadDeriv α c j x) (rpowQuadDeriv α c (j + 1) t) t := by
  have hj' : (j : ℝ) < α := by push_cast at hj; linarith
  by_cases h0 : t ^ 2 + c ^ 2 = 0
  · have ht0 : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    subst ht0; subst hc0
    have h0j : rpowQuadDeriv α 0 j 0 = 0 := by
      have h := abs_rpowQuadDeriv_le α 0 0 j hj'
      simp only [zero_pow two_ne_zero, add_zero,
        Real.zero_rpow (by linarith : (α - (j : ℝ)) / 2 ≠ 0), mul_zero, abs_nonpos_iff] at h
      exact h
    have h0j1 : rpowQuadDeriv α 0 (j + 1) 0 = 0 := by
      have h := abs_rpowQuadDeriv_le α 0 0 (j + 1) hj
      simp only [zero_pow two_ne_zero, add_zero,
        Real.zero_rpow (by linarith : (α - ((j + 1 : ℕ) : ℝ)) / 2 ≠ 0), mul_zero,
        abs_nonpos_iff] at h
      exact h
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [slope_fun_def, h0j, h0j1, vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ rpowQuadBoundConst α j * |x| ^ (α - ((j + 1 : ℕ) : ℝ)))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦
          rpowQuadBoundConst α j * |x| ^ (α - ((j + 1 : ℕ) : ℝ))) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
      have hz : rpowQuadBoundConst α j * |(0 : ℝ)| ^ (α - ((j + 1 : ℕ) : ℝ)) = 0 := by
        rw [abs_zero, Real.zero_rpow (by linarith : α - ((j + 1 : ℕ) : ℝ) ≠ 0), mul_zero]
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [hz] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun x hx ↦ ?_) hlim
    have hxne : x ≠ 0 := mem_compl_singleton_iff.mp hx
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hbd0 := abs_rpowQuadDeriv_le α 0 x j hj'
    have hsq_eq : (x ^ 2 + (0 : ℝ) ^ 2) ^ ((α - (j : ℝ)) / 2) = |x| ^ (α - (j : ℝ)) := by
      rw [zero_pow two_ne_zero, add_zero, ← sq_abs x, ← Real.rpow_ofNat |x| 2,
        ← Real.rpow_mul (abs_nonneg x), show (2 : ℝ) * ((α - (j : ℝ)) / 2) = α - (j : ℝ) by ring]
    rw [hsq_eq] at hbd0
    calc |x|⁻¹ * |rpowQuadDeriv α 0 j x|
        ≤ |x|⁻¹ * (rpowQuadBoundConst α j * |x| ^ (α - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd0 (inv_nonneg.mpr (abs_nonneg x))
      _ = rpowQuadBoundConst α j * (|x| ^ (-1 : ℝ) * |x| ^ (α - (j : ℝ))) := by
          rw [Real.rpow_neg_one]; ring
      _ = rpowQuadBoundConst α j * |x| ^ (α - ((j + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (abs_pos.mpr hxne)]; congr 2; push_cast; ring
  · exact hasDerivAt_rpowQuadDeriv_of_ne_zero α c t j (lt_of_le_of_ne (by positivity) (Ne.symm h0))

private lemma rpowQuadDeriv_zero_eq (α : ℝ) {j : ℕ} (hj : (j : ℝ) < α) (t : ℝ) :
    rpowQuadDeriv α 0 j t = (∏ i ∈ Finset.range j, (α - (i : ℝ))) *
      (if 0 ≤ t then t ^ (α - (j : ℝ)) else (-1 : ℝ) ^ j * (-t) ^ (α - (j : ℝ))) := by
  rw [rpowQuadDeriv, rpowQuadPoly_zero_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow two_ne_zero, add_zero]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [ht.not_ge, ↓reduceIte]
    have hsq : t ^ 2 = (-t) ^ 2 := by ring
    rw [hsq, ← Real.rpow_ofNat (-t) 2, ← Real.rpow_mul (by linarith),
      show (2 : ℝ) * (α / 2 - (j : ℝ)) = α - 2 * (j : ℝ) by ring,
      show t ^ j = (-1 : ℝ) ^ j * (-t) ^ j by rw [← mul_pow, neg_one_mul, neg_neg],
      mul_assoc, mul_assoc]
    congr 2
    rw [← Real.rpow_natCast (-t) j, ← Real.rpow_add (by linarith),
      show (j : ℝ) + (α - 2 * (j : ℝ)) = α - (j : ℝ) by ring]
  · simp only [le_rfl, ↓reduceIte]
    rcases j with _ | j
    · simp [Real.zero_rpow (by linarith : α / 2 ≠ 0), Real.zero_rpow (by linarith : α ≠ 0)]
    · simp [Real.zero_rpow (by push_cast at hj; linarith : α - ((j : ℝ) + 1) ≠ 0)]
  · simp only [ht.le, ↓reduceIte]
    rw [← Real.rpow_ofNat t 2, ← Real.rpow_mul ht.le,
      show (2 : ℝ) * (α / 2 - (j : ℝ)) = α - 2 * (j : ℝ) by ring, mul_assoc,
      ← Real.rpow_natCast t j, ← Real.rpow_add ht,
      show (j : ℝ) + (α - 2 * (j : ℝ)) = α - (j : ℝ) by ring]

private lemma intervalIntegrable_abs_rpow {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ (γ - 1)) volume a b := by
  suffices h0 : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ (γ - 1)) volume 0 c from
    (h0 a).symm.trans (h0 b)
  intro c
  rcases le_total 0 c with hc | hc
  · refine (intervalIntegral.intervalIntegrable_rpow' (r := γ - 1) (a := 0) (b := c)
      (by linarith)).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
    rw [uIoc_of_le hc] at ht; simp [abs_of_pos ht.1]
  · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
    refine (intervalIntegral.intervalIntegrable_rpow' (r := γ - 1) (a := 0) (b := -c)
      (by linarith)).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
    rw [uIoc_of_le (by linarith : 0 ≤ -c)] at ht; simp [abs_neg, abs_of_pos ht.1]

private lemma rpow_sub_rpow_le_sub_rpow {γ a b : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) : b ^ γ - a ^ γ ≤ (b - a) ^ γ := by
  have h := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hγ0.le hγ1
  rw [add_sub_cancel] at h; linarith

private lemma integral_abs_rpow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, |t| ^ (γ - 1) ≤ (2 / γ) * (b - a) ^ γ := by
  have hint_zero : ∀ c : ℝ, 0 ≤ c → ∫ t in (0 : ℝ)..c, |t| ^ (γ - 1) = c ^ γ / γ := fun c hc ↦ by
    have hcongr : ∫ t in (0 : ℝ)..c, |t| ^ (γ - 1) = ∫ t in (0 : ℝ)..c, t ^ (γ - 1) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le hc] at ht; simp [abs_of_pos ht.1]
    rw [hcongr, _root_.integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hγ0.ne', sub_zero]
  have h1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ∫ t in u..v, |t| ^ (γ - 1) ≤ (2 / γ) * (v - u) ^ γ := fun u v hu huv ↦ by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_rpow hγ0 u 0) (intervalIntegrable_abs_rpow hγ0 0 v)
    rw [intervalIntegral.integral_symm 0 u, hint_zero u hu, hint_zero v (hu.trans huv)] at ha
    rw [← ha, show -(u ^ γ / γ) + v ^ γ / γ = (v ^ γ - u ^ γ) / γ by ring]
    calc (v ^ γ - u ^ γ) / γ ≤ (v - u) ^ γ / γ :=
          div_le_div_of_nonneg_right (rpow_sub_rpow_le_sub_rpow hγ0 hγ1 hu huv) hγ0.le
      _ ≤ 2 * ((v - u) ^ γ / γ) :=
          le_mul_of_one_le_left (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr huv) _) hγ0.le)
            (by norm_num)
      _ = (2 / γ) * (v - u) ^ γ := by ring
  rcases le_total 0 a with ha0 | ha0
  · exact h1 a b ha0 hab
  · rcases le_total b 0 with hb0 | hb0
    · have hneg : ∫ t in a..b, |t| ^ (γ - 1) = ∫ t in (-b)..(-a), |t| ^ (γ - 1) := by
        simpa [abs_neg] using (intervalIntegral.integral_comp_neg (fun t ↦ |t| ^ (γ - 1)) (a := -b)
          (b := -a)).symm
      rw [hneg]
      simpa [sub_eq_add_neg, add_comm] using h1 (-b) (-a) (neg_nonneg.mpr hb0) (neg_le_neg hab)
    · have ha := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_rpow hγ0 a 0) (intervalIntegrable_abs_rpow hγ0 0 b)
      have hleft : ∫ t in a..(0 : ℝ), |t| ^ (γ - 1) = (-a) ^ γ / γ := by
        have hneg : ∫ t in a..(0 : ℝ), |t| ^ (γ - 1) = ∫ t in (0 : ℝ)..(-a), |t| ^ (γ - 1) := by
          simpa [abs_neg, neg_zero] using
            (intervalIntegral.integral_comp_neg (fun t ↦ |t| ^ (γ - 1)) (a := 0) (b := -a)).symm
        rw [hneg, hint_zero (-a) (neg_nonneg.mpr ha0)]
      rw [← ha, hleft, hint_zero b hb0]
      have ha_le : (-a) ^ γ ≤ (b - a) ^ γ := Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le
      have hb_le : b ^ γ ≤ (b - a) ^ γ := Real.rpow_le_rpow hb0 (by linarith) hγ0.le
      linarith [div_le_div_of_nonneg_right ha_le hγ0.le, div_le_div_of_nonneg_right hb_le hγ0.le,
        show (b - a) ^ γ / γ + (b - a) ^ γ / γ = (2 / γ) * (b - a) ^ γ by ring]

private def rpowQuadHolderConst (α : ℝ) : ℝ :=
  let k := ⌈α⌉₊ - 1
  let γ := α - (k : ℝ)
  max (2 * |∏ i ∈ Finset.range k, (α - (i : ℝ))|) (rpowQuadBoundConst α (k + 1) * (2 / γ))

private lemma rpowQuadHolderConst_nonneg (α : ℝ) : 0 ≤ rpowQuadHolderConst α :=
  le_max_of_le_left (mul_nonneg zero_le_two (abs_nonneg _))

private lemma holderWith_rpowQuadDeriv (α : ℝ) (hα : 2 < α) (c : ℝ) :
    let k := ⌈α⌉₊ - 1
    let γ := α - (k : ℝ)
    HolderWith (Real.toNNReal (rpowQuadHolderConst α)) (Real.toNNReal γ)
      (rpowQuadDeriv α c k) := by
  intro k γ
  have hceil : 3 ≤ ⌈α⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact hα)
  have hk1 : k + 1 = ⌈α⌉₊ := Nat.sub_add_cancel (by omega)
  have hlt : (k : ℝ) < α := Nat.lt_ceil.mp (by omega)
  have hle : α ≤ (k : ℝ) + 1 := by exact_mod_cast hk1 ▸ Nat.le_ceil α
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le ?_)
  intro t₁ ht₁ t₂ ht₂; clear ht₁ ht₂
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge h12)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12),
    Real.coe_toNNReal _ (rpowQuadHolderConst_nonneg α), Real.coe_toNNReal _ hγ0.le]
  by_cases hc : c = 0
  · subst hc
    rw [rpowQuadDeriv_zero_eq α hlt t₁, rpowQuadDeriv_zero_eq α hlt t₂, ← mul_sub, abs_mul]
    set P : ℝ := ∏ i ∈ Finset.range k, (α - (i : ℝ))
    have hnonpos : ∀ t : ℝ, t ≤ 0 →
        (if 0 ≤ t then t ^ γ else (-1 : ℝ) ^ k * (-t) ^ γ) = (-1 : ℝ) ^ k * (-t) ^ γ := by
      intro t ht; rcases ht.eq_or_lt with rfl | hlt'
      · simp [Real.zero_rpow hγ0.ne']
      · simp [hlt'.not_ge]
    have hdiff : |(if 0 ≤ t₁ then t₁ ^ γ else (-1 : ℝ) ^ k * (-t₁) ^ γ) -
        (if 0 ≤ t₂ then t₂ ^ γ else (-1 : ℝ) ^ k * (-t₂) ^ γ)| ≤ 2 * (t₂ - t₁) ^ γ := by
      rcases le_total 0 t₁ with ht1 | ht1
      · simp only [ht1, ht1.trans h12, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht1 h12 hγ0.le))]
        linarith [rpow_sub_rpow_le_sub_rpow hγ0 hγ1 ht1 h12,
          Real.rpow_nonneg (sub_nonneg.mpr h12) γ]
      · rcases le_total t₂ 0 with ht2 | ht2
        · rw [hnonpos t₁ ht1, hnonpos t₂ ht2, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul,
            abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le))]
          calc (-t₁) ^ γ - (-t₂) ^ γ
              ≤ (t₂ - t₁) ^ γ := by
                have h := rpow_sub_rpow_le_sub_rpow hγ0 hγ1 (by linarith) (by linarith : -t₂ ≤ -t₁)
                rwa [show -t₁ - -t₂ = t₂ - t₁ by ring] at h
            _ ≤ 2 * (t₂ - t₁) ^ γ :=
                le_mul_of_one_le_left (Real.rpow_nonneg (sub_nonneg.mpr h12) γ) (by norm_num)
        · rw [hnonpos t₁ ht1]; simp only [ht2, ↓reduceIte]
          have h1 : |(-1 : ℝ) ^ k * (-t₁) ^ γ| = (-t₁) ^ γ := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
          calc |(-1 : ℝ) ^ k * (-t₁) ^ γ - t₂ ^ γ|
              ≤ |(-1 : ℝ) ^ k * (-t₁) ^ γ| + |t₂ ^ γ| := abs_sub _ _
            _ = (-t₁) ^ γ + t₂ ^ γ := by rw [h1, abs_of_nonneg (Real.rpow_nonneg ht2 _)]
            _ ≤ (t₂ - t₁) ^ γ + (t₂ - t₁) ^ γ := add_le_add
                (Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le)
                (Real.rpow_le_rpow ht2 (by linarith) hγ0.le)
            _ = 2 * (t₂ - t₁) ^ γ := by ring
    calc |P| * |(if 0 ≤ t₁ then t₁ ^ γ else (-1 : ℝ) ^ k * (-t₁) ^ γ) -
          (if 0 ≤ t₂ then t₂ ^ γ else (-1 : ℝ) ^ k * (-t₂) ^ γ)|
        ≤ |P| * (2 * (t₂ - t₁) ^ γ) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = (2 * |P|) * (t₂ - t₁) ^ γ := by ring
      _ ≤ rpowQuadHolderConst α * (t₂ - t₁) ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (sub_nonneg.mpr h12) _)
  · have hc_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hdiff : ∀ t : ℝ, HasDerivAt (fun x ↦ rpowQuadDeriv α c k x)
        (rpowQuadDeriv α c (k + 1) t) t := fun t ↦
      hasDerivAt_rpowQuadDeriv_of_ne_zero α c t k (by positivity)
    have hcont : Continuous (fun t ↦ rpowQuadDeriv α c (k + 1) t) := by
      refine (continuous_rpowQuadPoly_eval α (k + 1)).comp (continuous_const.prodMk continuous_id)
        |>.mul (((continuous_pow 2).add continuous_const).rpow_const fun t ↦
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg t) hc_pos).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdiff t)
      (hcont.intervalIntegrable t₁ t₂)
    rw [abs_sub_comm, ← hftc]
    have hae_ne : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), t ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hbound_ae : ∀ᵐ t ∂volume.restrict (Icc t₁ t₂),
        |rpowQuadDeriv α c (k + 1) t| ≤ rpowQuadBoundConst α (k + 1) * |t| ^ (γ - 1) := by
      filter_upwards [hae_ne] with t ht
      have h1 := abs_rpowQuadDeriv_le_of_pos α (k + 1) (by positivity : 0 < t ^ 2 + c ^ 2)
      rw [show (α - ((k + 1 : ℕ) : ℝ)) / 2 = (γ - 1) / 2 by dsimp [γ]; push_cast; ring] at h1
      have hle_t : (t ^ 2 + c ^ 2) ^ ((γ - 1) / 2) ≤ (t ^ 2) ^ ((γ - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero ht)
          (le_add_of_nonneg_right (sq_nonneg c)) (by linarith)
      have hsq_eq : (t ^ 2) ^ ((γ - 1) / 2) = |t| ^ (γ - 1) := by
        rw [← sq_abs t, ← Real.rpow_ofNat |t| 2, ← Real.rpow_mul (abs_nonneg t)]
        congr 1; ring
      rw [hsq_eq] at hle_t
      exact h1.trans (mul_le_mul_of_nonneg_left hle_t (rpowQuadBoundConst_nonneg α (k + 1)))
    calc |∫ t in t₁..t₂, rpowQuadDeriv α c (k + 1) t|
        ≤ ∫ t in t₁..t₂, |rpowQuadDeriv α c (k + 1) t| :=
          intervalIntegral.abs_integral_le_integral_abs h12
      _ ≤ ∫ t in t₁..t₂, rpowQuadBoundConst α (k + 1) * |t| ^ (γ - 1) :=
          intervalIntegral.integral_mono_ae_restrict h12 (hcont.abs.intervalIntegrable t₁ t₂)
            ((intervalIntegrable_abs_rpow hγ0 t₁ t₂).const_mul _) hbound_ae
      _ = rpowQuadBoundConst α (k + 1) * ∫ t in t₁..t₂, |t| ^ (γ - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ rpowQuadBoundConst α (k + 1) * ((2 / γ) * (t₂ - t₁) ^ γ) :=
          mul_le_mul_of_nonneg_left (integral_abs_rpow_le hγ0 hγ1 h12)
            (rpowQuadBoundConst_nonneg α (k + 1))
      _ = (rpowQuadBoundConst α (k + 1) * (2 / γ)) * (t₂ - t₁) ^ γ := by ring
      _ ≤ rpowQuadHolderConst α * (t₂ - t₁) ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (sub_nonneg.mpr h12) _)

end RpowQuadPoly

/-! ### Section 3: Differentiability, derivative formulas, and sharp Hölder regularity -/

section GlobalRegularity

private def radialKernelDeriv {n : ℕ} (α : ℝ) (e : EuclideanSpace ℝ (Fin n)) (j : ℕ)
    (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rpowQuadDeriv α ‖y - ⟪y, e⟫ • e‖ j (r - ⟪y, e⟫)

private lemma radialKernelDeriv_zero {n : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    radialKernelDeriv α e 0 r y = ‖r • e - y‖ ^ α := by
  rw [radialKernelDeriv, rpowQuadDeriv, rpowQuadPoly, Polynomial.eval_one, one_mul, Nat.cast_zero,
    sub_zero, norm_smul_sub_rpow_eq he α r y]

private lemma radialKernelDeriv_one {n : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    radialKernelDeriv α e 1 r y = α * (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2) := by
  rw [radialKernelDeriv, rpowQuadDeriv, rpowQuadPoly, rpowQuadPoly, Polynomial.derivative_one,
    zero_mul, zero_add, mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, norm_smul_sub_rpow_eq he (α - 2) r y]
  have hpow : α / 2 - 1 = (α - 2) / 2 := by ring
  rw [hpow, mul_assoc]

private lemma radialKernelDeriv_two {n : ℕ} {α : ℝ} (hα : 2 < α) {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    radialKernelDeriv α e 2 r y =
      α * ((α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4) + ‖r • e - y‖ ^ (α - 2)) := by
  let t := r - ⟪y, e⟫; let c := ‖y - ⟪y, e⟫ • e‖
  have hpoly : (rpowQuadPoly α c 2).eval t = α * ((α - 2) * t ^ 2 + (t ^ 2 + c ^ 2)) := by
    rw [rpowQuadPoly, rpowQuadPoly, rpowQuadPoly, Polynomial.derivative_one, zero_mul, zero_add,
      mul_one, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  rw [radialKernelDeriv, rpowQuadDeriv, hpoly]
  change α * ((α - 2) * t ^ 2 + (t ^ 2 + c ^ 2)) * (t ^ 2 + c ^ 2) ^ (α / 2 - (2 : ℕ)) = _
  rw [Nat.cast_ofNat, norm_smul_sub_rpow_eq he (α - 4) r y, norm_smul_sub_rpow_eq he (α - 2) r y]
  change α * ((α - 2) * t ^ 2 + (t ^ 2 + c ^ 2)) * (t ^ 2 + c ^ 2) ^ (α / 2 - 2) =
    α * ((α - 2) * t ^ 2 * (t ^ 2 + c ^ 2) ^ ((α - 4) / 2) + (t ^ 2 + c ^ 2) ^ ((α - 2) / 2))
  rcases eq_or_lt_of_le (by positivity : 0 ≤ t ^ 2 + c ^ 2) with h0 | hpos
  · have ht0 : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg t, sq_nonneg c]
    rw [ht0, hc0]; simp [Real.zero_rpow (by linarith : (α - 2) / 2 ≠ 0)]
  · rw [show (t ^ 2 + c ^ 2) ^ (α / 2 - 2) = (t ^ 2 + c ^ 2) ^ ((α - 4) / 2) by congr 1; ring,
      show α * ((α - 2) * t ^ 2 + (t ^ 2 + c ^ 2)) * (t ^ 2 + c ^ 2) ^ ((α - 4) / 2) =
        α * ((α - 2) * t ^ 2 * (t ^ 2 + c ^ 2) ^ ((α - 4) / 2) +
          (t ^ 2 + c ^ 2) ^ (1 : ℝ) * (t ^ 2 + c ^ 2) ^ ((α - 4) / 2)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hpos, show (1 : ℝ) + (α - 4) / 2 = (α - 2) / 2 by ring]

private lemma continuous_radialKernelDeriv {n : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin n)}
    {j : ℕ} (hj : (j : ℝ) < α) :
    Continuous (Function.uncurry (radialKernelDeriv α e j)) := by
  have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (‖p.2 - ⟪p.2, e⟫ • e‖, p.1 - ⟪p.2, e⟫)) := by fun_prop
  exact (continuous_rpowQuadDeriv α hj).comp hc

private lemma integrable_radialKernelDeriv {n : ℕ} {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc : HasCompactSupportMeasure μ) (e : EuclideanSpace ℝ (Fin n)) {j : ℕ} (hj : (j : ℝ) < α)
    (r : ℝ) : Integrable (fun y ↦ radialKernelDeriv α e j r y) μ :=
  hc.integrable_continuous ((continuous_radialKernelDeriv hj).comp
    (continuous_const.prodMk continuous_id))

private lemma hasDerivAt_radialKernelDeriv {n : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin n)}
    {j : ℕ} (hj : ((j + 1 : ℕ) : ℝ) < α) (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun x ↦ radialKernelDeriv α e j x y) (radialKernelDeriv α e (j + 1) r y) r :=
  ((hasDerivAt_rpowQuadDeriv α ‖y - ⟪y, e⟫ • e‖ (r - ⟪y, e⟫) hj).comp r
    ((hasDerivAt_id r).sub_const _)).congr_deriv (mul_one _)

private lemma radialKernelDeriv_bound_on_ball {n : ℕ} {α : ℝ} {e : EuclideanSpace ℝ (Fin n)}
    {j : ℕ} (hj : (j : ℝ) < α) {r₀ R r : ℝ} (hr : r ∈ ball r₀ 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ R) :
    ‖radialKernelDeriv α e j r y‖ ≤
      rpowQuadBoundConst α j *
        ((|r₀| + 1 + R * ‖e‖) ^ 2 + (R + R * ‖e‖ * ‖e‖) ^ 2) ^ ((α - (j : ℝ)) / 2) := by
  have hr_abs : |r| ≤ |r₀| + 1 := by
    have hdist : |r - r₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp hr
    have htri := abs_add_le (r - r₀) r₀; rw [sub_add_cancel] at htri; linarith
  have hin : |⟪y, e⟫| ≤ R * ‖e‖ :=
    (abs_real_inner_le_norm y e).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg e))
  have ht_bd : |r - ⟪y, e⟫| ≤ |r₀| + 1 + R * ‖e‖ := (abs_sub r ⟪y, e⟫).trans (by linarith)
  have hc_bd : ‖y - ⟪y, e⟫ • e‖ ≤ R + R * ‖e‖ * ‖e‖ :=
    (norm_sub_le y (⟪y, e⟫ • e)).trans
      (by rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hy (by gcongr))
  have hsq_le : (r - ⟪y, e⟫) ^ 2 + ‖y - ⟪y, e⟫ • e‖ ^ 2 ≤
      (|r₀| + 1 + R * ‖e‖) ^ 2 + (R + R * ‖e‖ * ‖e‖) ^ 2 := by
    rw [← sq_abs (r - ⟪y, e⟫)]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) ht_bd 2)
      (pow_le_pow_left₀ (norm_nonneg _) hc_bd 2)
  rw [Real.norm_eq_abs]
  exact (abs_rpowQuadDeriv_le α _ _ j hj).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hsq_le (by linarith)) (rpowQuadBoundConst_nonneg α j))

private lemma continuous_radialKernelIntegral {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    (e : EuclideanSpace ℝ (Fin n)) {j : ℕ} (hj : (j : ℝ) < α) :
    Continuous (fun r ↦ ∫ y, radialKernelDeriv α e j r y ∂μ) := by
  have := hc.isProbabilityMeasure
  obtain ⟨R, _, hsupp⟩ := hc.exists_support_subset_closedBall
  rw [continuous_iff_continuousAt]
  intro r₀
  let M : ℝ := rpowQuadBoundConst α j *
    ((|r₀| + 1 + R * ‖e‖) ^ 2 + (R + R * ‖e‖ * ‖e‖) ^ 2) ^ ((α - (j : ℝ)) / 2)
  refine continuousAt_of_dominated (F := radialKernelDeriv α e j) (bound := fun _ ↦ M)
    (.of_forall fun r ↦ ((continuous_radialKernelDeriv hj).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const M) ?_
  · filter_upwards [ball_mem_nhds r₀ one_pos] with r hr
    filter_upwards [hc.ae_mem_support] with y hy
    exact radialKernelDeriv_bound_on_ball hj hr (mem_closedBall_zero_iff.mp (hsupp hy))
  · exact .of_forall fun y ↦ ((continuous_radialKernelDeriv hj).comp
      (continuous_id.prodMk continuous_const)).continuousAt

private lemma hasDerivAt_radialKernelIntegral {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    (e : EuclideanSpace ℝ (Fin n)) {j : ℕ} (hj : ((j + 1 : ℕ) : ℝ) < α) (r₀ : ℝ) :
    HasDerivAt (fun r ↦ ∫ y, radialKernelDeriv α e j r y ∂μ)
      (∫ y, radialKernelDeriv α e (j + 1) r₀ y ∂μ) r₀ := by
  have := hc.isProbabilityMeasure
  have hj0 : (j : ℝ) < α := by push_cast at hj; linarith
  obtain ⟨R, _, hsupp⟩ := hc.exists_support_subset_closedBall
  let M : ℝ := rpowQuadBoundConst α (j + 1) *
    ((|r₀| + 1 + R * ‖e‖) ^ 2 + (R + R * ‖e‖ * ‖e‖) ^ 2) ^ ((α - ((j + 1 : ℕ) : ℝ)) / 2)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := radialKernelDeriv α e j)
    (F' := radialKernelDeriv α e (j + 1)) (ball_mem_nhds r₀ one_pos)
    (Eventually.of_forall fun r ↦ ((continuous_radialKernelDeriv hj0).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_radialKernelDeriv hc e hj0 r₀)
    ((continuous_radialKernelDeriv hj).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ?_ (integrable_const M) (.of_forall fun y r _ ↦ hasDerivAt_radialKernelDeriv hj r y)
  · exact hres.2
  · filter_upwards [hc.ae_mem_support] with y hy r hr
    exact radialKernelDeriv_bound_on_ball hj hr (mem_closedBall_zero_iff.mp (hsupp hy))

private lemma iteratedDeriv_radialKernelIntegral {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    (e : EuclideanSpace ℝ (Fin n)) {m : ℕ} (hm : (m : ℝ) < α) :
    iteratedDeriv m (fun r ↦ ∫ y, radialKernelDeriv α e 0 r y ∂μ) =
      fun r ↦ ∫ y, radialKernelDeriv α e m r y ∂μ := by
  induction m with
  | zero => ext r; simp
  | succ m ih =>
    have hm' : (m : ℝ) < α := by push_cast at hm; linarith
    rw [iteratedDeriv_succ, ih hm']
    ext r; exact (hasDerivAt_radialKernelIntegral hc e hm r).deriv

private lemma contDiff_radialKernelIntegral {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    (e : EuclideanSpace ℝ (Fin n)) {m : ℕ} (hm : (m : ℝ) < α) :
    ContDiff ℝ m (fun r ↦ ∫ y, radialKernelDeriv α e 0 r y ∂μ) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj' : (j : ℝ) < α := lt_of_le_of_lt (by exact_mod_cast hj) hm
    rw [iteratedDeriv_radialKernelIntegral hc e hj']
    exact continuous_radialKernelIntegral hc e hj'
  · have hj' : (j : ℝ) < α := lt_of_lt_of_le (by exact_mod_cast hj) hm.le
    have hj1 : ((j + 1 : ℕ) : ℝ) < α := lt_of_le_of_lt (by exact_mod_cast hj) hm
    rw [iteratedDeriv_radialKernelIntegral hc e hj']
    exact fun r ↦ (hasDerivAt_radialKernelIntegral hc e hj1 r).differentiableAt

private lemma contDiff_radialProfile_of_lt {n : ℕ} {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {m : ℕ} (hm : (m : ℝ) < α) : ContDiff ℝ m (radialProfile α 2 μ e) := by
  have hα : 0 ≤ α := (Nat.cast_nonneg m).trans hm.le
  have heq : radialProfile α 2 μ e = fun r : ℝ ↦
      (1 / α) * (∫ y, radialKernelDeriv α e 0 r y ∂μ) - (1 / 2) * r ^ 2 +
        r * ⟪∫ y, y ∂μ, e⟫ - (1 / 2) * ∫ y, ‖y‖ ^ 2 ∂μ := by
    ext r; rw [radialProfile_two_eq hα hc e he r]
    simp_rw [radialKernelDeriv_zero he]
  rw [heq]
  have hcd := contDiff_radialKernelIntegral hc e hm
  fun_prop

private lemma iteratedDeriv_quad_eq {m : ℕ} (hm2 : 2 ≤ m) (b c x : ℝ) :
    iteratedDeriv m (fun r : ℝ ↦ -(1 / 2) * r ^ 2 + r * b - c) x =
      -(if m = 2 then (1 : ℝ) else 0) := by
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_pow 2 m,
    iteratedDeriv_mul_const_field, iteratedDeriv_fun_id, iteratedDeriv_const]
  rcases eq_or_lt_of_le hm2 with rfl | hm2'
  · simp
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hm2', show m ≠ 0 by omega, show m ≠ 1 by omega,
      show m ≠ 2 by omega]

private lemma iteratedDeriv_radialProfile_of_lt {n : ℕ} {α : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {m : ℕ} (hm : (m : ℝ) < α) (hm2 : 2 ≤ m)
    (r : ℝ) :
    iteratedDeriv m (radialProfile α 2 μ e) r =
      (1 / α) * (∫ y, radialKernelDeriv α e m r y ∂μ) - (if m = 2 then 1 else 0) := by
  have hα : 0 ≤ α := (Nat.cast_nonneg m).trans hm.le
  have heq : radialProfile α 2 μ e = fun x : ℝ ↦
      (1 / α) * (∫ y, radialKernelDeriv α e 0 x y ∂μ) +
        (-(1 / 2) * x ^ 2 + x * ⟪∫ y, y ∂μ, e⟫ - (1 / 2) * ∫ y, ‖y‖ ^ 2 ∂μ) := by
    ext x; rw [radialProfile_two_eq hα hc e he x]
    simp only [radialKernelDeriv_zero he]; ring
  have hI₀_cd : ContDiff ℝ m (fun x ↦ (1 / α) * (∫ y, radialKernelDeriv α e 0 x y ∂μ)) :=
    contDiff_const.mul (contDiff_radialKernelIntegral hc e hm)
  rw [heq, iteratedDeriv_fun_add hI₀_cd.contDiffAt (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_radialKernelIntegral hc e hm, iteratedDeriv_quad_eq hm2]
  ring

/-- For `α > 2`, `β = 2`, `‖e‖ = 1`, and any compactly supported measure `μ`,
`radialProfile α β μ e` is globally `C^2` on `ℝ`. -/
theorem contDiff_two_radialProfile_of_hasCompactSupportMeasure {n : ℕ} {α β : ℝ} (hβ : β = 2)
    (hα : 2 < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ 2 (radialProfile α β μ e) := by
  subst hβ; exact contDiff_radialProfile_of_lt hc he (by norm_num; exact hα)

/-- First derivative formula for `radialProfile α 2 μ e` when `α > 2` and `μ` is compactly
supported and centered. -/
theorem deriv_radialProfile_eq {n : ℕ} {α : ℝ} (hα : 2 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hcent : IsCentered μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (r : ℝ) :
    deriv (radialProfile α 2 μ e) r =
      ∫ y, (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2) ∂μ - r := by
  have h1 : ((1 : ℕ) : ℝ) < α := by norm_num; linarith
  have hα0 : 0 ≤ α := by linarith
  let I₀ : ℝ → ℝ := fun x ↦ (1 / α) * (∫ y, radialKernelDeriv α e 0 x y ∂μ)
  let q : ℝ → ℝ := fun x ↦ -(1 / 2) * x ^ 2 - (1 / 2) * ∫ y, ‖y‖ ^ 2 ∂μ
  have heq : radialProfile α 2 μ e = I₀ + q := by
    ext x; rw [Pi.add_apply, radialProfile_two_eq hα0 hc e he x, hcent.integral_eq_zero,
      inner_zero_left, mul_zero, add_zero]
    simp only [radialKernelDeriv_zero he, I₀, q]; ring
  have hI₀ : HasDerivAt I₀ ((1 / α) * ∫ y, radialKernelDeriv α e 1 r y ∂μ) r :=
    (hasDerivAt_radialKernelIntegral hc e h1 r).const_mul (1 / α)
  have hq : HasDerivAt q (-r) r := by
    have hd : HasDerivAt (fun x : ℝ ↦ -(1 / 2) * x ^ 2) (-r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    exact hd.sub_const _
  rw [heq, (hI₀.add hq).deriv]
  simp_rw [radialKernelDeriv_one he]
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ α * (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2)) =
      fun y ↦ α * ((r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2)) from funext fun _ ↦ by ring,
    integral_const_mul, ← mul_assoc, one_div_mul_cancel (by linarith : α ≠ 0), one_mul]
  ring

/-- Second derivative formula for `radialProfile α 2 μ e` when `α > 2` and `μ` has compact
support. -/
theorem iteratedDeriv_two_radialProfile_eq {n : ℕ} {α : ℝ} (hα : 2 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (r : ℝ) :
    iteratedDeriv 2 (radialProfile α 2 μ e) r =
      ∫ y, ((α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4) +
        ‖r • e - y‖ ^ (α - 2)) ∂μ - 1 := by
  rw [iteratedDeriv_radialProfile_of_lt hc he (by norm_num; exact hα) le_rfl r]
  simp only [↓reduceIte]
  simp_rw [radialKernelDeriv_two hα he]
  rw [integral_const_mul, ← mul_assoc, one_div_mul_cancel (by linarith : α ≠ 0), one_mul]

/-- Unconditional global regularity `ContDiff ℝ (⌈α⌉₊ - 1) (radialProfile α β μ e)` for all
`(n, α, β)` in `InMainRange` and compactly supported measures. -/
theorem radialProfile_contDiff_ceil_sub_one {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ (⌈α⌉₊ - 1) (radialProfile α β μ e) := by
  have hα := h.two_lt_alpha
  have hceil : 3 ≤ ⌈α⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact hα)
  have hlt : ((⌈α⌉₊ - 1 : ℕ) : ℝ) < α := Nat.lt_ceil.mp (by omega)
  rw [h.beta_eq]
  exact contDiff_radialProfile_of_lt hc he hlt

/-- Global sharp Hölder bound on `ℝ` for `iteratedDeriv (⌈α⌉₊ - 1) (radialProfile α β μ e)`. -/
theorem radialProfile_holderWith_ceil_sub_one {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let k := ⌈α⌉₊ - 1
    let γ := α - (k : ℝ)
    ∃ C : ℝ≥0, ∃ hγ : 0 ≤ γ,
      HolderWith C ⟨γ, hγ⟩ (iteratedDeriv k (radialProfile α β μ e)) := by
  intro k γ
  have hα := h.two_lt_alpha
  have hceil : 3 ≤ ⌈α⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact hα)
  have hk1 : k + 1 = ⌈α⌉₊ := Nat.sub_add_cancel (by omega)
  have hlt : (k : ℝ) < α := Nat.lt_ceil.mp (by omega)
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  let C : ℝ≥0 := Real.toNNReal (rpowQuadHolderConst α / α)
  let q : ℝ≥0 := Real.toNNReal γ
  have hhold : HolderWith C q (iteratedDeriv k (radialProfile α β μ e)) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun r₁ _ r₂ _ ↦ ?_)
    rw [Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ (div_nonneg (rpowQuadHolderConst_nonneg α) (by linarith)),
      Real.coe_toNNReal _ hγ0, h.beta_eq, iteratedDeriv_radialProfile_of_lt hc he hlt hk2 r₁,
      iteratedDeriv_radialProfile_of_lt hc he hlt hk2 r₂]
    have hsub : ((1 / α) * ∫ y, radialKernelDeriv α e k r₁ y ∂μ - (if k = 2 then 1 else 0)) -
        ((1 / α) * ∫ y, radialKernelDeriv α e k r₂ y ∂μ - (if k = 2 then 1 else 0)) =
        (1 / α) * ∫ y, (radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y) ∂μ := by
      rw [integral_sub (integrable_radialKernelDeriv hc e hlt r₁)
        (integrable_radialKernelDeriv hc e hlt r₂)]
      ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / α)]
    have := hc.isProbabilityMeasure
    have hint_diff : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y) μ :=
      (integrable_radialKernelDeriv hc e hlt r₁).sub (integrable_radialKernelDeriv hc e hlt r₂)
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y‖ ≤
          rpowQuadHolderConst α * |r₁ - r₂| ^ γ := fun y ↦ by
      have hhw := (holderWith_rpowQuadDeriv α hα ‖y - ⟪y, e⟫ • e‖).dist_le
        (r₁ - ⟪y, e⟫) (r₂ - ⟪y, e⟫)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (rpowQuadHolderConst_nonneg α),
        Real.coe_toNNReal _ hγ0] at hhw
      simpa [radialKernelDeriv, sub_sub_sub_cancel_right] using hhw
    have hint_le : |∫ y, (radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y) ∂μ| ≤
        rpowQuadHolderConst α * |r₁ - r₂| ^ γ := by
      calc |∫ y, (radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y) ∂μ|
          = ‖∫ y, (radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y) ∂μ‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y : EuclideanSpace ℝ (Fin n), rpowQuadHolderConst α * |r₁ - r₂| ^ γ ∂μ :=
            integral_mono hint_diff.norm (integrable_const _) hpt
        _ = rpowQuadHolderConst α * |r₁ - r₂| ^ γ := by simp [probReal_univ]
    calc (1 / α) * |∫ y, (radialKernelDeriv α e k r₁ y - radialKernelDeriv α e k r₂ y) ∂μ|
        ≤ (1 / α) * (rpowQuadHolderConst α * |r₁ - r₂| ^ γ) := by gcongr
      _ = (rpowQuadHolderConst α / α) * |r₁ - r₂| ^ γ := by ring
  refine ⟨C, hγ0, ?_⟩
  rwa [show (⟨γ, hγ0⟩ : ℝ≥0) = q from Subtype.ext (Real.coe_toNNReal γ hγ0).symm]

/-- Local sharp Hölder bound on `[a, b]` for `iteratedDeriv (⌈α⌉₊ - 1) (radialProfile α β μ e)`
covering all `(n, α, β)` in `InMainRange` (including odd integers). -/
theorem radialProfile_holderOnWith_ceil_sub_one {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (a b : ℝ) :
    let k := ⌈α⌉₊ - 1
    let γ := α - (k : ℝ)
    ∃ C : ℝ≥0, ∃ hγ : 0 ≤ γ,
      HolderOnWith C ⟨γ, hγ⟩ (iteratedDeriv k (radialProfile α β μ e)) (Icc a b) :=
  let ⟨C, hγ, hhold⟩ := radialProfile_holderWith_ceil_sub_one h hc he
  ⟨C, hγ, hhold.holderOnWith (Icc a b)⟩

private lemma exists_nat_or_floor_eq_ceil_sub_one {α : ℝ} (hα : 2 < α)
    (hnot : ¬ ∃ m : ℕ, Odd m ∧ α = (m : ℝ)) :
    ⌊α⌋₊ = ⌈α⌉₊ - 1 ∨ ∃ m : ℕ, 4 ≤ m ∧ Even m ∧ α = (m : ℝ) := by
  by_cases hnat : ∃ m : ℕ, α = (m : ℝ)
  · obtain ⟨m, rfl⟩ := hnat
    have hm3 : 3 ≤ m := by
      by_contra hlt; have hm2 : (m : ℝ) ≤ 2 := (by exact_mod_cast (by omega : m ≤ 2)); linarith
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp fun hodd ↦ hnot ⟨m, hodd, rfl⟩
    exact Or.inr ⟨k + k, by omega, ⟨k, rfl⟩, rfl⟩
  · left
    have hceil : 3 ≤ ⌈α⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact hα)
    have hlt_fl : (⌊α⌋₊ : ℝ) < α := lt_of_le_of_ne (Nat.floor_le (by linarith))
      fun heq ↦ hnat ⟨⌊α⌋₊, heq.symm⟩
    have hle_ceil : ⌈α⌉₊ ≤ ⌊α⌋₊ + 1 :=
      Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one α).le)
    have hgt_ceil : ⌊α⌋₊ < ⌈α⌉₊ := Nat.lt_ceil.mpr hlt_fl; omega

private lemma radialProfile_even_nat_one_dim {m : ℕ} (hm_even : Even m)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1) :
    radialProfile (m : ℝ) 2 μ e = fun r : ℝ ↦
      (1 / (m : ℝ)) * (∑ i ∈ Finset.range (m + 1),
        (∫ y : EuclideanSpace ℝ (Fin 1),
          ((-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * ⟪y, e⟫ ^ (m - i)) ∂μ) * r ^ i) +
        (-(1 / 2) * r ^ 2 + r * ⟪∫ y, y ∂μ, e⟫ - (1 / 2) * ∫ y, ‖y‖ ^ 2 ∂μ) := by
  ext r; obtain ⟨q, rfl⟩ := hm_even
  have hm_eq : q + q = 2 * q := by ring
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), ‖r • e - y‖ ^ ((q + q : ℕ) : ℝ) =
      (r - ⟪y, e⟫) ^ (q + q) := fun y ↦ by
    rw [norm_smul_sub_rpow_eq he ((q + q : ℕ) : ℝ) r y, sub_inner_smul_eq_zero_of_one he y,
      norm_zero, zero_pow two_ne_zero, add_zero, hm_eq]
    push_cast
    rw [show (2 * (q : ℝ)) / 2 = (q : ℝ) by ring, Real.rpow_natCast, ← pow_mul, mul_comm 2 q]
  have hsum : ∀ y : EuclideanSpace ℝ (Fin 1), (r - ⟪y, e⟫) ^ (q + q) =
      ∑ i ∈ Finset.range (q + q + 1),
        ((-1 : ℝ) ^ (q + q - i) * ((q + q).choose i : ℝ) * ⟪y, e⟫ ^ (q + q - i)) * r ^ i :=
    fun y ↦ by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [neg_eq_neg_one_mul, mul_pow]; ring
  have hint_term : ∀ i ∈ Finset.range (q + q + 1),
      Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
        ((-1 : ℝ) ^ (q + q - i) * ((q + q).choose i : ℝ) * ⟪y, e⟫ ^ (q + q - i)) * r ^ i) μ :=
    fun i _ ↦ hc.integrable_continuous
      ((continuous_const.mul ((continuous_id.inner continuous_const).pow _)).mul continuous_const)
  rw [radialProfile_two_eq (Nat.cast_nonneg _) hc e he r]
  simp_rw [hpt, hsum]; rw [integral_finsetSum _ hint_term]; simp_rw [integral_mul_const]; ring

private lemma dim_eq_one_of_even_ge_four {n m : ℕ} {β : ℝ} (h : InMainRange n (m : ℝ) β)
    (hm4 : 4 ≤ m) : n = 1 := by
  rcases h.2 with ⟨_, _, hm4'⟩ | ⟨rfl, _⟩
  · exfalso; have hlt : m < 4 := by exact_mod_cast hm4'
    omega
  · rfl

/-- Whenever `InMainRange n α β` and `α` is not an odd integer, `radialProfile α β μ e` is
globally `ContDiff ℝ ⌊α⌋₊`. -/
theorem radialProfile_contDiff_floor_of_not_odd {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    (hnot : ¬ ∃ m : ℕ, Odd m ∧ α = (m : ℝ)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ ⌊α⌋₊ (radialProfile α β μ e) := by
  rcases exists_nat_or_floor_eq_ceil_sub_one h.two_lt_alpha hnot with hfl | ⟨m, hm4, hme, rfl⟩
  · rw [hfl]; exact radialProfile_contDiff_ceil_sub_one h hc he
  · obtain rfl := dim_eq_one_of_even_ge_four h hm4
    rw [Nat.floor_natCast, h.beta_eq, radialProfile_even_nat_one_dim hme hc he]; fun_prop

/-- Whenever `InMainRange n α β` and `α` is not an odd integer,
`iteratedDeriv ⌊α⌋₊ (radialProfile α β μ e)` is locally `(α - ⌊α⌋₊)`-Hölder on every `[a, b]`. -/
theorem radialProfile_holderOnWith_floor_of_not_odd {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    (hnot : ¬ ∃ m : ℕ, Odd m ∧ α = (m : ℝ)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (a b : ℝ) :
    let γ := α - (⌊α⌋₊ : ℝ)
    ∃ C : ℝ≥0, ∃ hγ : 0 ≤ γ,
      HolderOnWith C ⟨γ, hγ⟩ (iteratedDeriv ⌊α⌋₊ (radialProfile α β μ e)) (Icc a b) := by
  intro γ
  rcases exists_nat_or_floor_eq_ceil_sub_one h.two_lt_alpha hnot with hfl | ⟨m, hm4, hme, rfl⟩
  · obtain ⟨C, hγ, hhold⟩ := radialProfile_holderOnWith_ceil_sub_one h hc he a b
    refine ⟨C, by dsimp [γ]; rw [hfl]; exact hγ, ?_⟩
    convert hhold using 2; simp [γ, hfl]
  · obtain rfl := dim_eq_one_of_even_ge_four h hm4
    have hγ0 : 0 ≤ (m : ℝ) - (⌊(m : ℝ)⌋₊ : ℝ) := by simp
    refine ⟨0, hγ0, ?_⟩
    rw [h.beta_eq]
    have hid : ∀ r : ℝ, iteratedDeriv m (radialProfile (m : ℝ) 2 μ e) r =
        (1 / (m : ℝ)) * ((∫ _y : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂μ) * (m.factorial : ℝ)) := by
      intro r
      rw [radialProfile_even_nat_one_dim hme hc he,
        iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        iteratedDeriv_quad_eq (by omega : 2 ≤ m)]
      simp only [show m ≠ 2 by omega, ↓reduceIte, neg_zero, add_zero]
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_sum fun i _ ↦ (by fun_prop : ContDiffAt ℝ m _ r)]
      simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero,
          zero_mul, mul_zero],
        zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.descFactorial_self, pow_zero, mul_one]
      simp only [pow_zero, one_mul]
    have hconst : iteratedDeriv ⌊(m : ℝ)⌋₊ (radialProfile (m : ℝ) 2 μ e) = fun _ ↦
        (1 / (m : ℝ)) * ((∫ _y : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂μ) * (m.factorial : ℝ)) := by
      ext r; rw [Nat.floor_natCast, hid r]
    rw [hconst]
    exact (HolderWith.const (C := (0 : ℝ≥0)) (r := ⟨γ, hγ0⟩)).holderOnWith (Icc a b)

end GlobalRegularity

/-! ### Section 4: One-dimensional third derivative positivity and odd-integer counterexamples -/

section OneDimAndErrata

private def signedRpow (p t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ p else -((-t) ^ p)

private lemma signedRpow_neg {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    signedRpow p (-t) = -signedRpow p t := by
  dsimp [signedRpow]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht.not_ge, (by linarith : (0 : ℝ) ≤ -t)]
  · simp [Real.zero_rpow hp]
  · simp [ht.le, (by linarith : ¬ (0 : ℝ) ≤ -t)]

private lemma strictMono_signedRpow {p : ℝ} (hp : 0 < p) : StrictMono (signedRpow p) := by
  intro s t hst; dsimp [signedRpow]
  rcases le_total 0 s with hs | hs
  · simp only [hs, hs.trans hst.le, ↓reduceIte]; exact Real.rpow_lt_rpow hs hst hp
  · rcases le_total 0 t with ht | ht
    · rcases hs.eq_or_lt with rfl | hs_lt
      · simp only [le_rfl, ht, ↓reduceIte, Real.zero_rpow hp.ne']; exact Real.rpow_pos_of_pos hst p
      · simp only [hs_lt.not_ge, ht, ↓reduceIte]
        exact lt_of_lt_of_le (neg_lt_zero.mpr (Real.rpow_pos_of_pos (by linarith) p))
          (Real.rpow_nonneg ht p)
    · have hs_lt : s < 0 := lt_of_lt_of_le hst ht
      rcases ht.eq_or_lt with rfl | ht_lt
      · simp only [hs_lt.not_ge, le_rfl, ↓reduceIte, Real.zero_rpow hp.ne', neg_lt_zero]
        exact Real.rpow_pos_of_pos (by linarith) p
      · simp only [hs_lt.not_ge, ht_lt.not_ge, ↓reduceIte, neg_lt_neg_iff]
        exact Real.rpow_lt_rpow (by linarith) (by linarith) hp

/-- In dimension `n = 1` with `α > 3` and `β = 2`, `radialProfile α β μ e` is globally `C^3`
for any compactly supported measure `μ`. -/
theorem contDiff_three_radialProfile_one_dim {α β : ℝ} (h : InMainRange 1 α β)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1) :
    ContDiff ℝ 3 (radialProfile α β μ e) := by
  rw [h.beta_eq]
  exact contDiff_radialProfile_of_lt hc he (by norm_num; exact h.three_lt_alpha_of_eq_one)

/-- In dimension `n = 1` with `α > 3` and `β = 2`, for any `μ ∈ \cP_c^{ss}(\mathbb{R})`
and unit vector `e`, the third derivative of `radialProfile α β μ e` is strictly positive on
`(0, ∞)`. -/
theorem iteratedDeriv_three_radialProfile_one_dim_pos {α β : ℝ} (h : InMainRange 1 α β)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) : 0 < iteratedDeriv 3 (radialProfile α β μ e) r := by
  have := hc.isProbabilityMeasure
  have hα3 : 3 < α := h.three_lt_alpha_of_eq_one
  have hα : ((3 : ℕ) : ℝ) < α := by norm_num; exact hα3
  rw [h.beta_eq, iteratedDeriv_radialProfile_of_lt hc he hα (by omega) r]
  simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, sub_zero]
  have hker : ∀ y : EuclideanSpace ℝ (Fin 1), radialKernelDeriv α e 3 r y =
      α * (α - 1) * (α - 2) * signedRpow (α - 3) (r - ⟪y, e⟫) := fun y ↦ by
    rw [radialKernelDeriv, sub_inner_smul_eq_zero_of_one he y, norm_zero,
      rpowQuadDeriv_zero_eq α hα]
    have hprod : ∏ i ∈ Finset.range 3, (α - (i : ℝ)) = α * (α - 1) * (α - 2) := by
      simp [Finset.prod_range_succ, mul_assoc]
    rw [hprod, show ((-1 : ℝ) ^ 3) = -1 by norm_num]
    dsimp [signedRpow]; split_ifs <;> simp
  simp_rw [hker, integral_const_mul]
  have hscal : (1 / α) * (α * (α - 1) * (α - 2) *
      ∫ y : EuclideanSpace ℝ (Fin 1), signedRpow (α - 3) (r - ⟪y, e⟫) ∂μ) =
      (α - 1) * (α - 2) * ∫ y : EuclideanSpace ℝ (Fin 1), signedRpow (α - 3) (r - ⟪y, e⟫) ∂μ := by
    field_simp [(by linarith : α ≠ 0)]
  rw [hscal]
  refine mul_pos (mul_pos (by linarith) (by linarith)) ?_
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      signedRpow (α - 3) (r - ⟪y, e⟫)) μ := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ signedRpow (α - 3) (r - ⟪y, e⟫)) =
        fun y ↦ radialKernelDeriv α e 3 r y / (α * (α - 1) * (α - 2)) := by
      ext y; rw [hker y]
      field_simp [(by linarith : α ≠ 0), (by linarith : α - 1 ≠ 0), (by linarith : α - 2 ≠ 0)]
    exact hc.integrable_continuous (heq ▸ (((continuous_radialKernelDeriv hα).comp
      (continuous_const.prodMk continuous_id)).div_const _))
  have hneg_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y) :=
    (continuous_neg (G := EuclideanSpace ℝ (Fin 1))).measurable
  have hneg_int : ∫ y : EuclideanSpace ℝ (Fin 1), signedRpow (α - 3) (r - ⟪y, e⟫) ∂μ =
      ∫ y : EuclideanSpace ℝ (Fin 1), signedRpow (α - 3) (r + ⟪y, e⟫) ∂μ := by
    conv_lhs => rw [← hss.map_neg_eq_self]
    rw [integral_map hneg_meas.aemeasurable
      (by rw [hss.map_neg_eq_self]; exact hint.aestronglyMeasurable)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [inner_neg_left, sub_neg_eq_add])
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦
      signedRpow (α - 3) (r + ⟪y, e⟫)) μ := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ signedRpow (α - 3) (r + ⟪y, e⟫)) =
        (fun y ↦ signedRpow (α - 3) (r - ⟪y, e⟫)) ∘ (fun y ↦ -y) := by
      ext y; simp [inner_neg_left]
    rw [heq]
    exact (integrable_map_measure
      (by rw [hss.map_neg_eq_self]; exact hint.aestronglyMeasurable)
      hneg_meas.aemeasurable).mp (by rw [hss.map_neg_eq_self]; exact hint)
  have hsum_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin 1),
      (signedRpow (α - 3) (r - ⟪y, e⟫) + signedRpow (α - 3) (r + ⟪y, e⟫)) ∂μ := by
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 1),
        0 < signedRpow (α - 3) (r - ⟪y, e⟫) + signedRpow (α - 3) (r + ⟪y, e⟫) := fun y ↦ by
      have hs := strictMono_signedRpow (by linarith : 0 < α - 3)
        (by linarith : -(r + ⟪y, e⟫) < r - ⟪y, e⟫)
      rw [signedRpow_neg (by linarith : α - 3 ≠ 0)] at hs; linarith
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (hpt y).le) (hint.add hint2)]
    have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin 1) ↦
        signedRpow (α - 3) (r - ⟪y, e⟫) + signedRpow (α - 3) (r + ⟪y, e⟫)) = univ := by
      ext y; simp [(hpt y).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have h2eq : (2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 1), signedRpow (α - 3) (r - ⟪y, e⟫) ∂μ =
      ∫ y : EuclideanSpace ℝ (Fin 1),
        (signedRpow (α - 3) (r - ⟪y, e⟫) + signedRpow (α - 3) (r + ⟪y, e⟫)) ∂μ := by
    rw [integral_add hint hint2, ← hneg_int]; ring
  linarith

private lemma nat_factorial_div_eq {m : ℕ} (hm : 0 < m) :
    (m.factorial : ℝ) / (m : ℝ) = ((m - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp

private lemma dirac_zero_iteratedDeriv_Ioi {n m : ℕ} (hm3 : 3 ≤ m)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv m (radialProfile (m : ℝ) 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) r =
      ((m - 1).factorial : ℝ) := by
  have hf_eq : EqOn (radialProfile (m : ℝ) 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e)
      (fun x : ℝ ↦ x ^ m / (m : ℝ) - x ^ 2 / 2) (Ioi 0) := fun x hx ↦ by
    rw [radialProfile_dirac_zero (m : ℝ) he x, abs_of_pos hx, Real.rpow_natCast]
  rw [hf_eq.iteratedDeriv_of_isOpen isOpen_Ioi m hr,
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_div_const,
    iteratedDeriv_pow m m, iteratedDeriv_div_const, iteratedDeriv_pow 2 m,
    Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, zero_div, sub_zero]
  exact nat_factorial_div_eq (by omega)

private lemma dirac_zero_iteratedDeriv_Iio_of_odd {n m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {r : ℝ} (hr : r < 0) :
    iteratedDeriv m (radialProfile (m : ℝ) 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) r =
      -(((m - 1).factorial : ℝ)) := by
  have hf_eq : EqOn (radialProfile (m : ℝ) 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e)
      (fun x : ℝ ↦ -(x ^ m / (m : ℝ)) - x ^ 2 / 2) (Iio 0) := fun x hx ↦ by
    rw [radialProfile_dirac_zero (m : ℝ) he x, abs_of_neg hx, Real.rpow_natCast,
      hodd.neg_pow, neg_div]
  rw [hf_eq.iteratedDeriv_of_isOpen isOpen_Iio m hr,
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_fun_neg,
    iteratedDeriv_div_const, iteratedDeriv_pow m m, iteratedDeriv_div_const,
    iteratedDeriv_pow 2 m, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, zero_div, sub_zero,
    nat_factorial_div_eq (by omega)]

private lemma not_contDiffAt_dirac_zero_of_odd {n m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ¬ ContDiffAt ℝ m
      (radialProfile (m : ℝ) 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) 0 := by
  intro hcd
  have hcont : ContinuousAt (iteratedDeriv m
      (radialProfile (m : ℝ) 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e)) 0 := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (LinearIsometryEquiv.continuous _).continuousAt.comp
      (hcd.continuousAt_iteratedFDeriv le_rfl)
  have hr_lim : Tendsto (iteratedDeriv m (radialProfile (m : ℝ) 2
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e))
      (𝓝[>] 0) (𝓝 ((m - 1).factorial : ℝ)) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (dirac_zero_iteratedDeriv_Ioi hm3 he hr).symm)
  have hl_lim : Tendsto (iteratedDeriv m (radialProfile (m : ℝ) 2
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e))
      (𝓝[<] 0) (𝓝 (-((m - 1).factorial : ℝ))) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦
      (dirac_zero_iteratedDeriv_Iio_of_odd hm3 hodd he hr).symm)
  have heq1 := tendsto_nhds_unique
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) hr_lim
  have heq2 := tendsto_nhds_unique
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))) hl_lim
  have hpos : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  linarith

/-- Odd-integer counterexample at `(n, α, β) = (2, 3, 2)`: the Dirac mass at the origin belongs
to `\cP_c^{ss}(\mathbb{R}^2)`, yet `radialProfile 3 2 (Measure.dirac 0) e₀` fails to be `C^3` at
`0` because its third derivative jumps from `-2` on `(-∞, 0)` to `+2` on `(0, ∞)`. -/
theorem not_contDiffAt_three_radialProfile_dirac_zero_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    InMainRange 2 3 2 ∧ IsSphericallySymmetric μ ∧ HasCompactSupportMeasure μ ∧
      (∀ r > 0, iteratedDeriv 3 (radialProfile 3 2 μ e₀) r = 2) ∧
      (∀ r < 0, iteratedDeriv 3 (radialProfile 3 2 μ e₀) r = -2) ∧
      ¬ ContDiffAt ℝ 3 (radialProfile 3 2 μ e₀) 0 := by
  intro e₀ μ
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  exact ⟨by norm_num [inMainRange_iff], isSphericallySymmetric_dirac_zero 2,
    hasCompactSupportMeasure_dirac 0,
    fun r hr ↦ (dirac_zero_iteratedDeriv_Ioi (n := 2) (m := 3) le_rfl he₀ hr).trans (by norm_num),
    fun r hr ↦ (dirac_zero_iteratedDeriv_Iio_of_odd (n := 2) (m := 3) le_rfl (by decide) he₀ hr
      ).trans (by norm_num),
    not_contDiffAt_dirac_zero_of_odd (n := 2) (m := 3) le_rfl (by decide) he₀⟩

/-- Odd-integer counterexample at `(n, α, β) = (1, 5, 2)`: the Dirac mass at the origin belongs
to `\cP_c^{ss}(\mathbb{R})`, yet `radialProfile 5 2 (Measure.dirac 0) e₀` fails to be `C^5` at
`0` because its fifth derivative jumps from `-24` on `(-∞, 0)` to `+24` on `(0, ∞)`. -/
theorem not_contDiffAt_five_radialProfile_dirac_zero_fin_one :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    InMainRange 1 5 2 ∧ IsSphericallySymmetric μ ∧ HasCompactSupportMeasure μ ∧
      (∀ r > 0, iteratedDeriv 5 (radialProfile 5 2 μ e₀) r = 24) ∧
      (∀ r < 0, iteratedDeriv 5 (radialProfile 5 2 μ e₀) r = -24) ∧
      ¬ ContDiffAt ℝ 5 (radialProfile 5 2 μ e₀) 0 := by
  intro e₀ μ
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  exact ⟨by norm_num [inMainRange_iff], isSphericallySymmetric_dirac_zero 1,
    hasCompactSupportMeasure_dirac 0,
    fun r hr ↦ (dirac_zero_iteratedDeriv_Ioi (n := 1) (m := 5) (by omega) he₀ hr).trans
      (by norm_num [Nat.factorial_succ]),
    fun r hr ↦ (dirac_zero_iteratedDeriv_Iio_of_odd (n := 1) (m := 5) (by omega) (by decide) he₀
      hr).trans (by norm_num [Nat.factorial_succ]),
    not_contDiffAt_dirac_zero_of_odd (n := 1) (m := 5) (by omega) (by decide) he₀⟩

end OneDimAndErrata

end Papers.arxiv_2107_11718
