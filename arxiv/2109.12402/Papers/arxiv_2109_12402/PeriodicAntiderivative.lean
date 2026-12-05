module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Periodic Poincaré Inequalities and Mean-Zero Periodic Antiderivatives

This module develops the $2\pi$-periodic Fourier and Sobolev toolkit needed for the
periodic antiderivative construction and Poincaré estimates of Sanchit Chaturvedi and Jonathan
Luk, *Phase mixing for solutions to 1D transport equation in a confining potential*
(`arXiv:2109.12402`).

## Main definitions

* `Papers.arxiv_2109_12402.periodicMean`: mean $(2\pi)^{-1} \int_0^{2\pi} h(u)\,du$.
* `Papers.arxiv_2109_12402.zeroMeanPart`: mean-zero projection $h(Q) - \overline{h}$.
* `Papers.arxiv_2109_12402.primitiveZeroMean`: cumulative integral $\int_0^Q (h(u) -
\overline{h})\,du$.
* `Papers.arxiv_2109_12402.periodicAntideriv`: canonical mean-zero $2\pi$-periodic antiderivative
of a
  $2\pi$-periodic function.
* `Papers.arxiv_2109_12402.periodicAntiderivParam`: angle-variable antiderivative
  `periodicAntideriv (fun u ↦ F t u K) Q` depending on parameters $(t, K)$.
* `Papers.arxiv_2109_12402.commutingField`: commuting transport vector field
  $Y F(t, Q, K) = t \cdot dc(K) \cdot \partial_Q F(t, Q, K) - \partial_K F(t, Q, K)$.

## Main declarations

* `Papers.arxiv_2109_12402.integral_sq_le_integral_deriv_sq_of_periodic`,
  `Papers.arxiv_2109_12402.integral_deriv_sq_le_iteratedDeriv_sq_of_periodic`: $2\pi$-periodic
  Wirtinger and iterated Poincaré inequalities (Eq. (5.2)).
* `Papers.arxiv_2109_12402.integral_zeroMeanPart`,
  `Papers.arxiv_2109_12402.periodic_primitiveZeroMean`,
  `Papers.arxiv_2109_12402.periodic_periodicAntideriv`,
  `Papers.arxiv_2109_12402.integral_periodicAntideriv`: periodicity and mean-zero properties of
  `periodicAntideriv`.
* `Papers.arxiv_2109_12402.hasDerivAt_periodicAntideriv`,
  `Papers.arxiv_2109_12402.deriv_periodicAntideriv`,
  `Papers.arxiv_2109_12402.hasDerivAt_deriv_periodicAntideriv`,
  `Papers.arxiv_2109_12402.deriv_deriv_periodicAntideriv`,
  `Papers.arxiv_2109_12402.contDiff_periodicAntideriv`: derivatives
  $\partial_Q \bar{g} = \bar{f} - \overline{f}$, $\partial_Q^2 \bar{g} = \partial_Q \bar{f}$
  (Eq. (5.3)), and regularity preservation.
* `Papers.arxiv_2109_12402.fourierCoeffOn_periodicAntideriv_zero`,
  `Papers.arxiv_2109_12402.fourierCoeffOn_periodicAntideriv_ne_zero`,
  `Papers.arxiv_2109_12402.hasSum_sq_fourierCoeffOn_periodicAntideriv`,
  `Papers.arxiv_2109_12402.hasSum_inv_sq_mul_fourierCoeffOn_periodicAntideriv`: Fourier and
  Parseval correspondence for `periodicAntideriv`.
* `Papers.arxiv_2109_12402.integral_sq_periodicAntideriv_le_l2`,
  `Papers.arxiv_2109_12402.integral_sq_periodicAntideriv_le_bound`,
  `Papers.arxiv_2109_12402.abs_periodicAntideriv_le`: $L^2$ and pointwise $L^\infty$ bounds.
* `Papers.arxiv_2109_12402.contDiffOn_periodicAntiderivParam`,
  `Papers.arxiv_2109_12402.deriv_t_periodicAntiderivParam`,
  `Papers.arxiv_2109_12402.deriv_Q_periodicAntiderivParam`,
  `Papers.arxiv_2109_12402.deriv_Q_sq_periodicAntiderivParam`,
  `Papers.arxiv_2109_12402.deriv_K_periodicAntiderivParam`: smooth parametric dependence and
  partials.
* `Papers.arxiv_2109_12402.commutingField_periodicAntiderivParam`,
  `Papers.arxiv_2109_12402.commutingField_iterate_periodicAntiderivParam`: commutation of
  `periodicAntiderivParam` with $Y$ and $Y^\ell$ (Lemma 5.6).

## Source correspondence

* `Glassey.VP.210924.tex`:
  - Section 5 (Eq. (5.2), lines 575–578):
    `integral_sq_le_integral_deriv_sq_of_periodic`,
    `integral_deriv_sq_le_iteratedDeriv_sq_of_periodic`.
  - Section 5, Lemma 5.6 (Eq. (5.3), Eq. (5.4), lines 611–628):
    `periodicAntideriv`, `periodicAntiderivParam`, `commutingField`, and the
    Fourier, $L^2$/$L^\infty$, and commutation results.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2109_12402

/-! ### 1. 2π-Periodic Wirtinger and Iterated Poincaré Inequalities -/

/-- The sharp $2\pi$-periodic Wirtinger inequality for a $C^1$ function of period $2\pi$ and zero
mean on $[0, 2\pi]$. -/
theorem integral_sq_le_integral_deriv_sq_of_periodic {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ 1 h)
    (hzero : ∫ Q in (0 : ℝ)..(2 * Real.pi), h Q = 0) :
    ∫ Q in (0 : ℝ)..(2 * Real.pi), h Q ^ 2 ≤
      ∫ Q in (0 : ℝ)..(2 * Real.pi), deriv h Q ^ 2 := by
  have hh_ac : AbsolutelyContinuousOnInterval h 0 (2 * Real.pi) :=
    (hh.contDiffOn (s := uIcc 0 (2 * Real.pi))).absolutelyContinuousOnInterval
  have hhd : ∀ᵐ t, t ∈ uIoc 0 (2 * Real.pi) → HasDerivAt h (deriv h t) t :=
    Filter.Eventually.of_forall fun t _ ↦ (hh.differentiable one_ne_zero t).hasDerivAt
  have hhab : h 0 = h (2 * Real.pi) := by
    simpa using (hper 0).symm
  have hh'L2 : MemLp (deriv h) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    ((hh.continuous_deriv le_rfl).continuousOn.memLp_top_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).mono_exponent le_top
  have hw := TauCeti.integral_norm_sub_average_sq_le Real.two_pi_pos hh_ac hhd hhab hh'L2
  have havg : ⨍ y in (0 : ℝ)..(2 * Real.pi), h y = 0 := by
    rw [interval_average_eq, hzero, smul_zero]
  have hconst : ((2 * Real.pi - 0) / (2 * Real.pi)) ^ 2 = 1 := by
    simp [Real.two_pi_pos.ne']
  simpa [havg, hconst, Real.norm_eq_abs, sq_abs] using hw

/-- Iterated Poincaré inequality for a $2\pi$-periodic $C^l$ function ($l \ge 1$): the $L^2$
energy of $\partial_Q h$ on $[0, 2\pi]$ is bounded by that of $\partial_Q^l h$. -/
theorem integral_deriv_sq_le_iteratedDeriv_sq_of_periodic {h : ℝ → ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ l h) :
    ∫ Q in (0 : ℝ)..(2 * Real.pi), deriv h Q ^ 2 ≤
      ∫ Q in (0 : ℝ)..(2 * Real.pi), iteratedDeriv l h Q ^ 2 := by
  induction l, hl using Nat.le_induction with
  | base =>
    simp only [iteratedDeriv_one, le_rfl]
  | succ k hk ih =>
    have hhk : ContDiff ℝ k h := hh.of_le (by exact_mod_cast Nat.le_succ k)
    have hg1 : ContDiff ℝ 1 (iteratedDeriv k h) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hh).2
    have hgper : Function.Periodic (iteratedDeriv k h) (2 * Real.pi) := hper.iteratedDeriv k
    have hgzero : ∫ Q in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k h Q = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [iteratedDeriv_succ]
      have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (iteratedDeriv m h) (deriv (iteratedDeriv m h) x) x := fun x _ ↦
        (hh.differentiable_iteratedDeriv m
          (by exact_mod_cast Nat.lt_succ_of_lt (Nat.lt_succ_self m)) x).hasDerivAt
      have hint : IntervalIntegrable (deriv (iteratedDeriv m h)) volume 0 (2 * Real.pi) := by
        rw [← iteratedDeriv_succ]
        exact hg1.continuous.intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      exact sub_eq_zero.mpr (by simpa using hper.iteratedDeriv m 0)
    have hstep := integral_sq_le_integral_deriv_sq_of_periodic hgper hg1 hgzero
    rw [← iteratedDeriv_succ] at hstep
    exact (ih hhk).trans hstep

/-! ### 2. Canonical Mean-Zero 2π-Periodic Antiderivative Operator -/

/-- The mean value of `h : ℝ → ℝ` over `[0, 2π]`. -/
def periodicMean (h : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), h u

/-- Defining formula for `periodicMean`. -/
theorem periodicMean_def (h : ℝ → ℝ) :
    periodicMean h = (2 * Real.pi)⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), h u := rfl

/-- The mean-zero projection of `h : ℝ → ℝ` on `[0, 2π]`. -/
def zeroMeanPart (h : ℝ → ℝ) (Q : ℝ) : ℝ := h Q - periodicMean h

/-- Defining formula for `zeroMeanPart`. -/
theorem zeroMeanPart_def (h : ℝ → ℝ) : zeroMeanPart h = fun Q ↦ h Q - periodicMean h := rfl

@[simp, grind =]
theorem zeroMeanPart_apply (h : ℝ → ℝ) (Q : ℝ) : zeroMeanPart h Q = h Q - periodicMean h := rfl

/-- The cumulative integral $\int_0^Q (h(u) - \overline{h})\,du$ of the mean-zero part of `h`. -/
def primitiveZeroMean (h : ℝ → ℝ) (Q : ℝ) : ℝ := ∫ u in (0 : ℝ)..Q, zeroMeanPart h u

/-- Defining formula for `primitiveZeroMean`. -/
theorem primitiveZeroMean_def (h : ℝ → ℝ) :
    primitiveZeroMean h = fun Q ↦ ∫ u in (0 : ℝ)..Q, zeroMeanPart h u := rfl

@[simp, grind =]
theorem primitiveZeroMean_apply (h : ℝ → ℝ) (Q : ℝ) :
    primitiveZeroMean h Q = ∫ u in (0 : ℝ)..Q, zeroMeanPart h u := rfl

/-- The canonical mean-zero $2\pi$-periodic antiderivative of `h`: the primitive of its
mean-zero part shifted to have zero mean on $[0, 2\pi]$. -/
def periodicAntideriv (h : ℝ → ℝ) (Q : ℝ) : ℝ :=
  primitiveZeroMean h Q - periodicMean (primitiveZeroMean h)

/-- Defining formula for `periodicAntideriv`. -/
theorem periodicAntideriv_def (h : ℝ → ℝ) :
    periodicAntideriv h = fun Q ↦ primitiveZeroMean h Q - periodicMean (primitiveZeroMean h) := rfl

@[simp, grind =]
theorem periodicAntideriv_apply (h : ℝ → ℝ) (Q : ℝ) :
    periodicAntideriv h Q = primitiveZeroMean h Q - periodicMean (primitiveZeroMean h) := rfl

@[simp]
theorem periodicMean_const (c : ℝ) : periodicMean (fun _ ↦ c) = c := by
  rw [periodicMean_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Additivity of `periodicMean` for interval-integrable functions on `[0, 2π]`. -/
theorem periodicMean_add {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntervalIntegrable h₁ volume 0 (2 * Real.pi))
    (hh₂ : IntervalIntegrable h₂ volume 0 (2 * Real.pi)) :
    periodicMean (fun Q ↦ h₁ Q + h₂ Q) = periodicMean h₁ + periodicMean h₂ := by
  simp only [periodicMean_def, intervalIntegral.integral_add hh₁ hh₂, mul_add]

/-- Difference linearity of `periodicMean` for interval-integrable functions on `[0, 2π]`. -/
theorem periodicMean_sub {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntervalIntegrable h₁ volume 0 (2 * Real.pi))
    (hh₂ : IntervalIntegrable h₂ volume 0 (2 * Real.pi)) :
    periodicMean (fun Q ↦ h₁ Q - h₂ Q) = periodicMean h₁ - periodicMean h₂ := by
  simp only [periodicMean_def, intervalIntegral.integral_sub hh₁ hh₂, mul_sub]

/-- Scalar homogeneity of `periodicMean`. -/
theorem periodicMean_const_mul (c : ℝ) (h : ℝ → ℝ) :
    periodicMean (fun Q ↦ c * h Q) = c * periodicMean h := by
  simp only [periodicMean_def, intervalIntegral.integral_const_mul]
  ring

/-- The derivative of a $2\pi$-periodic $C^1$ function has zero periodic mean. -/
theorem periodicMean_deriv_eq_zero {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ 1 h) :
    periodicMean (deriv h) = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h (deriv h x) x := fun x _ ↦
    (hh.differentiable one_ne_zero x).hasDerivAt
  have hint : IntervalIntegrable (deriv h) volume 0 (2 * Real.pi) :=
    (hh.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi)
  rw [periodicMean_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hper0 : h (2 * Real.pi) = h 0 := by simpa using hper 0
  rw [hper0, sub_self, mul_zero]

/-- The mean-zero part of an interval-integrable function has zero integral over `[0, 2π]`. -/
theorem integral_zeroMeanPart {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), zeroMeanPart h u = 0 := by
  simp only [zeroMeanPart_apply]
  rw [intervalIntegral.integral_sub hh intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, periodicMean_def,
    ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, sub_self]

/-- The primitive of the mean-zero part of a $2\pi$-periodic function is $2\pi$-periodic. -/
theorem periodic_primitiveZeroMean {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi))
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    Function.Periodic (primitiveZeroMean h) (2 * Real.pi) := by
  intro Q
  have hzper : Function.Periodic (zeroMeanPart h) (2 * Real.pi) := fun x ↦ by
    simp only [zeroMeanPart_apply, hper x]
  have hzint : ∀ a b, IntervalIntegrable (zeroMeanPart h) volume a b :=
    hzper.intervalIntegrable₀ Real.two_pi_pos.ne' (hh.sub intervalIntegrable_const)
  rw [primitiveZeroMean_apply, primitiveZeroMean_apply,
    hzper.intervalIntegral_add_eq_add 0 Q hzint, zero_add,
    integral_zeroMeanPart hh, add_zero]

/-- `periodicAntideriv h` is $2\pi$-periodic when `h` is $2\pi$-periodic and integrable on
`[0, 2π]`. -/
theorem periodic_periodicAntideriv {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi))
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    Function.Periodic (periodicAntideriv h) (2 * Real.pi) := fun Q ↦ by
  simp only [periodicAntideriv_apply, (periodic_primitiveZeroMean hper hh) Q]

/-- Continuity of `primitiveZeroMean h` for continuous `h`. -/
theorem continuous_primitiveZeroMean {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (primitiveZeroMean h) := by
  have hc : Continuous (zeroMeanPart h) := hh.sub continuous_const
  exact intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0

/-- Continuity of `periodicAntideriv h` for continuous `h`. -/
theorem continuous_periodicAntideriv {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (periodicAntideriv h) :=
  (continuous_primitiveZeroMean hh).sub continuous_const

/-- `periodicAntideriv h` has mean zero on `[0, 2π]` for continuous `h`. -/
theorem integral_periodicAntideriv {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ Q in (0 : ℝ)..(2 * Real.pi), periodicAntideriv h Q = 0 := by
  change ∫ Q in (0 : ℝ)..(2 * Real.pi), zeroMeanPart (primitiveZeroMean h) Q = 0
  exact integral_zeroMeanPart ((continuous_primitiveZeroMean hh).intervalIntegrable 0 (2 * Real.pi))

/-- `periodicAntideriv h` is everywhere differentiable with derivative `zeroMeanPart h`. -/
theorem hasDerivAt_periodicAntideriv {h : ℝ → ℝ} (hh : Continuous h) (Q : ℝ) :
    HasDerivAt (periodicAntideriv h) (zeroMeanPart h Q) Q := by
  have hc : Continuous (zeroMeanPart h) := hh.sub continuous_const
  have hp := (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable 0 Q) (hc.stronglyMeasurableAtFilter volume (𝓝 Q))
    hc.continuousAt).hasDerivAt
  simpa only [periodicAntideriv_def, primitiveZeroMean_apply] using
    hp.sub_const (periodicMean (primitiveZeroMean h))

/-- Pointwise derivative of `periodicAntideriv h` for continuous `h`. -/
theorem deriv_periodicAntideriv {h : ℝ → ℝ} (hh : Continuous h) (Q : ℝ) :
    deriv (periodicAntideriv h) Q = zeroMeanPart h Q :=
  (hasDerivAt_periodicAntideriv hh Q).deriv

/-- For a $C^1$ function `h`, the derivative of `periodicAntideriv h` has derivative `deriv h`. -/
theorem hasDerivAt_deriv_periodicAntideriv {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (Q : ℝ) :
    HasDerivAt (deriv (periodicAntideriv h)) (deriv h Q) Q := by
  have heq : deriv (periodicAntideriv h) = fun q ↦ h q - periodicMean h := by
    ext q
    exact deriv_periodicAntideriv hh.continuous q
  rw [heq]
  exact (hh.differentiable one_ne_zero Q).hasDerivAt.sub_const _

/-- Second derivative identity $\partial_Q^2 (\mathrm{periodicAntideriv}\, h) = \partial_Q h$. -/
theorem deriv_deriv_periodicAntideriv {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (Q : ℝ) :
    deriv (deriv (periodicAntideriv h)) Q = deriv h Q :=
  (hasDerivAt_deriv_periodicAntideriv hh Q).deriv

/-- `periodicAntideriv` gains one derivative over `h` at any order `n : ℕ∞`. -/
theorem contDiff_succ_periodicAntideriv {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) (periodicAntideriv h) := by
  have hc : Continuous h := hh.continuous
  have hd : Differentiable ℝ (periodicAntideriv h) := fun Q ↦
    (hasDerivAt_periodicAntideriv hc Q).differentiableAt
  have hderiv : ContDiff ℝ (n : ℕ∞ω) (deriv (periodicAntideriv h)) := by
    have heq : deriv (periodicAntideriv h) = fun Q ↦ h Q - periodicMean h := by
      ext Q
      exact deriv_periodicAntideriv hc Q
    rw [heq]
    exact hh.sub contDiff_const
  exact contDiff_succ_iff_deriv.mpr ⟨hd, fun hn ↦ absurd hn WithTop.coe_ne_top, hderiv⟩

/-- `periodicAntideriv` preserves $C^n$ regularity for any `n : ℕ∞`. -/
theorem contDiff_periodicAntideriv {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (periodicAntideriv h) :=
  (contDiff_succ_periodicAntideriv hh).of_le le_self_add

private theorem primitiveZeroMean_const_mul (h : ℝ → ℝ) (c Q : ℝ) :
    primitiveZeroMean (fun u ↦ c * h u) Q = c * primitiveZeroMean h Q := by
  have hzm : (fun u ↦ zeroMeanPart (fun v ↦ c * h v) u) = fun u ↦ c * zeroMeanPart h u := by
    ext u
    simp only [zeroMeanPart_apply, periodicMean_const_mul]
    ring
  rw [primitiveZeroMean_apply, hzm, intervalIntegral.integral_const_mul, primitiveZeroMean_apply]

/-- Scalar homogeneity of `periodicAntideriv`. -/
theorem periodicAntideriv_const_mul (h : ℝ → ℝ) (c Q : ℝ) :
    periodicAntideriv (fun u ↦ c * h u) Q = c * periodicAntideriv h Q := by
  have hp : primitiveZeroMean (fun u ↦ c * h u) = fun q ↦ c * primitiveZeroMean h q :=
    funext (primitiveZeroMean_const_mul h c)
  rw [periodicAntideriv_apply, hp, periodicMean_const_mul]
  simp only [periodicAntideriv_apply]
  ring

private theorem primitiveZeroMean_sub {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (Q : ℝ) :
    primitiveZeroMean (fun u ↦ h₁ u - h₂ u) Q =
      primitiveZeroMean h₁ Q - primitiveZeroMean h₂ Q := by
  have hzm : (fun u ↦ zeroMeanPart (fun v ↦ h₁ v - h₂ v) u) =
      fun u ↦ zeroMeanPart h₁ u - zeroMeanPart h₂ u := by
    ext u
    simp only [zeroMeanPart_apply,
      periodicMean_sub (hh₁.intervalIntegrable _ _) (hh₂.intervalIntegrable _ _)]
    ring
  have hi₁ : IntervalIntegrable (zeroMeanPart h₁) volume 0 Q :=
    (hh₁.sub continuous_const).intervalIntegrable 0 Q
  have hi₂ : IntervalIntegrable (zeroMeanPart h₂) volume 0 Q :=
    (hh₂.sub continuous_const).intervalIntegrable 0 Q
  rw [primitiveZeroMean_apply, hzm, intervalIntegral.integral_sub hi₁ hi₂,
    primitiveZeroMean_apply, primitiveZeroMean_apply]

/-- Additivity (difference) of `periodicAntideriv` for continuous functions. -/
theorem periodicAntideriv_sub {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (Q : ℝ) :
    periodicAntideriv (fun u ↦ h₁ u - h₂ u) Q =
      periodicAntideriv h₁ Q - periodicAntideriv h₂ Q := by
  have hp : primitiveZeroMean (fun u ↦ h₁ u - h₂ u) =
      fun q ↦ primitiveZeroMean h₁ q - primitiveZeroMean h₂ q :=
    funext (primitiveZeroMean_sub hh₁ hh₂)
  rw [periodicAntideriv_apply, hp,
    periodicMean_sub ((continuous_primitiveZeroMean hh₁).intervalIntegrable _ _)
      ((continuous_primitiveZeroMean hh₂).intervalIntegrable _ _)]
  simp only [periodicAntideriv_apply]
  ring

/-- For a $2\pi$-periodic $C^1$ function `h`, applying `periodicAntideriv` to `deriv h` recovers
`zeroMeanPart h`. -/
theorem periodicAntideriv_deriv {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hh : ContDiff ℝ 1 h) (Q : ℝ) :
    periodicAntideriv (deriv h) Q = zeroMeanPart h Q := by
  have hp : ∀ q, primitiveZeroMean (deriv h) q = h q - h 0 := fun q ↦ by
    have hzm : (fun u ↦ zeroMeanPart (deriv h) u) = deriv h := by
      ext u
      simp [zeroMeanPart_apply, periodicMean_deriv_eq_zero hper hh]
    rw [primitiveZeroMean_apply, hzm]
    have hd : ∀ x ∈ uIcc (0 : ℝ) q, HasDerivAt h (deriv h x) x := fun x _ ↦
      (hh.differentiable one_ne_zero x).hasDerivAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hh.continuous_deriv le_rfl).intervalIntegrable 0 q)
  have hmean : periodicMean (primitiveZeroMean (deriv h)) = periodicMean h - h 0 := by
    have hfun : primitiveZeroMean (deriv h) = fun q ↦ h q - h 0 := funext hp
    rw [hfun]
    simpa [periodicMean_const] using
      periodicMean_sub (hh.continuous.intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const
  rw [periodicAntideriv_apply, hp Q, hmean, zeroMeanPart_apply]
  ring

/-! ### 3. Fourier Coefficients, Parseval Correspondence, and L²/L∞ Bounds -/

private theorem continuous_periodicAntideriv_twoPi {h : ℝ → ℝ} (hh : Continuous h) :
    periodicAntideriv h (0 + 2 * Real.pi) = periodicAntideriv h 0 := by
  have hdiff : periodicAntideriv h (0 + 2 * Real.pi) - periodicAntideriv h 0 =
      ∫ u in (0 : ℝ)..(2 * Real.pi), zeroMeanPart h u := by
    simp only [periodicAntideriv_apply, primitiveZeroMean_apply, intervalIntegral.integral_same,
      zero_add, sub_sub_sub_cancel_right, sub_zero]
  rw [sub_eq_zero.mp (hdiff.trans (integral_zeroMeanPart (hh.intervalIntegrable _ _)))]

private theorem fourierCoeffOn_ofReal_const (hab : (0 : ℝ) < 0 + 2 * Real.pi) (c : ℝ)
    {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffOn hab (fun _ : ℝ ↦ (c : ℂ)) k = 0 := by
  have hconst := TauCeti.fourierCoeffOn_const_add_mul_fourier hab (c : ℂ) 0 0 k
  simpa [hk] using hconst

/-- The zeroth Fourier coefficient of `periodicAntideriv h` on `[0, 2π]` vanishes. -/
theorem fourierCoeffOn_periodicAntideriv_zero {h : ℝ → ℝ} (hh : Continuous h) :
    fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
      (Complex.ofReal ∘ periodicAntideriv h) 0 = 0 := by
  have hab := lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, Function.comp_apply,
    zero_add, sub_zero, intervalIntegral.integral_ofReal]
  rw [integral_periodicAntideriv hh, Complex.ofReal_zero, smul_zero]

/-- For $k \ne 0$, the $k$-th Fourier coefficient of `periodicAntideriv h` on `[0, 2π]` equals
$(ik)^{-1}$ times the $k$-th Fourier coefficient of `h`. -/
theorem fourierCoeffOn_periodicAntideriv_ne_zero {h : ℝ → ℝ} (hh : Continuous h) {k : ℤ}
    (hk : k ≠ 0) :
    fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
        (Complex.ofReal ∘ periodicAntideriv h) k =
      (Complex.I * k)⁻¹ *
        fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos) (Complex.ofReal ∘ h) k := by
  have hab := lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos
  have hc1 : ContDiff ℝ 1 (periodicAntideriv h) := by
    simpa using contDiff_succ_periodicAntideriv (n := (0 : ℕ∞)) (contDiff_zero.mpr hh)
  have hg_cd : ContDiff ℝ 1 (Complex.ofReal ∘ periodicAntideriv h) :=
    Complex.ofRealCLM.contDiff.comp hc1
  have hg_ac : AbsolutelyContinuousOnInterval (Complex.ofReal ∘ periodicAntideriv h) 0
      (0 + 2 * Real.pi) :=
    (hg_cd.contDiffOn (s := uIcc 0 (0 + 2 * Real.pi))).absolutelyContinuousOnInterval
  have hgg' : ∀ᵐ t, t ∈ uIoc 0 (0 + 2 * Real.pi) →
      HasDerivAt (Complex.ofReal ∘ periodicAntideriv h)
        ((Complex.ofReal ∘ zeroMeanPart h) t) t :=
    Filter.Eventually.of_forall fun t _ ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_periodicAntideriv hh t)
  have hgab : (Complex.ofReal ∘ periodicAntideriv h) 0 =
      (Complex.ofReal ∘ periodicAntideriv h) (0 + 2 * Real.pi) := by
    simp only [Function.comp_apply, continuous_periodicAntideriv_twoPi hh]
  have hibp := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints hab hg_ac hgg' hgab k
  have hzm : fourierCoeffOn hab (Complex.ofReal ∘ zeroMeanPart h) k =
      fourierCoeffOn hab (Complex.ofReal ∘ h) k := by
    have hsub : Complex.ofReal ∘ zeroMeanPart h =
        fun t ↦ (Complex.ofReal ∘ h) t - (periodicMean h : ℂ) := by
      ext t
      simp [zeroMeanPart_apply]
    rw [hsub, TauCeti.fourierCoeffOn_sub hab
        ((Complex.continuous_ofReal.comp hh).intervalIntegrable 0 (0 + 2 * Real.pi))
        intervalIntegrable_const,
      fourierCoeffOn_ofReal_const hab (periodicMean h) hk, sub_zero]
  rw [hzm] at hibp
  have hcoeff : (2 * Real.pi * Complex.I * k / ((0 + 2 * Real.pi) - 0) : ℂ) =
      Complex.I * k := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [zero_add, sub_zero]
    field_simp
  push_cast at hibp
  rw [hcoeff, smul_eq_mul] at hibp
  have hik : (Complex.I * k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  rw [← hibp.symm]
  rw [← mul_assoc, inv_mul_cancel₀ hik, one_mul]

/-- Parseval's identity for `periodicAntideriv h` on `[0, 2π]`. -/
theorem hasSum_sq_fourierCoeffOn_periodicAntideriv {h : ℝ → ℝ} (hh : Continuous h) :
    HasSum
      (fun k : ℤ ↦
        ‖fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
          (Complex.ofReal ∘ periodicAntideriv h) k‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ Q in (0 : ℝ)..(2 * Real.pi), periodicAntideriv h Q ^ 2) := by
  have hab := lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos
  have hg_memLp : MemLp (Complex.ofReal ∘ periodicAntideriv h) 2
      (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) :=
    ((Complex.continuous_ofReal.comp (continuous_periodicAntideriv hh)).continuousOn
      |>.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self).mono_exponent le_top
  have hp := hasSum_sq_fourierCoeffOn hab hg_memLp
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_add,
    sub_zero, smul_eq_mul] using hp

/-- Frequency-weighted Parseval identity expressing the $L^2$ norm of `periodicAntideriv h` in terms
of the Fourier coefficients of `h`. -/
theorem hasSum_inv_sq_mul_fourierCoeffOn_periodicAntideriv {h : ℝ → ℝ} (hh : Continuous h) :
    HasSum
      (fun k : ℤ ↦
        if k = 0 then (0 : ℝ)
        else (k : ℝ)⁻¹ ^ 2 *
          ‖fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) Real.two_pi_pos)
            (Complex.ofReal ∘ h) k‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ Q in (0 : ℝ)..(2 * Real.pi), periodicAntideriv h Q ^ 2) := by
  refine (hasSum_sq_fourierCoeffOn_periodicAntideriv hh).congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    simp only [ite_true, fourierCoeffOn_periodicAntideriv_zero hh, norm_zero, zero_pow two_ne_zero]
  · simp only [hk, ↓reduceIte, fourierCoeffOn_periodicAntideriv_ne_zero hh hk, norm_mul, norm_inv,
      Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
    simp only [sq_abs, inv_pow]

/-- $L^2$ bound: $\|\mathrm{periodicAntideriv}\, h\|_{L^2([0,2\pi])} \le \|h\|_{L^2([0,2\pi])}$. -/
theorem integral_sq_periodicAntideriv_le_l2 {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    ∫ Q in (0 : ℝ)..(2 * Real.pi), periodicAntideriv h Q ^ 2 ≤
      ∫ Q in (0 : ℝ)..(2 * Real.pi), h Q ^ 2 := by
  have hg_per : Function.Periodic (periodicAntideriv h) (2 * Real.pi) :=
    periodic_periodicAntideriv hper (hh.intervalIntegrable 0 (2 * Real.pi))
  have hg_cd : ContDiff ℝ 1 (periodicAntideriv h) := by
    simpa using contDiff_succ_periodicAntideriv (n := (0 : ℕ∞)) (contDiff_zero.mpr hh)
  have hw := integral_sq_le_integral_deriv_sq_of_periodic hg_per hg_cd
    (integral_periodicAntideriv hh)
  have hderiv : (fun Q ↦ deriv (periodicAntideriv h) Q ^ 2) =
      fun Q ↦ h Q ^ 2 + (-2 * periodicMean h * h Q + periodicMean h ^ 2) := by
    ext Q
    rw [deriv_periodicAntideriv hh Q, zeroMeanPart_apply]
    ring
  rw [hderiv] at hw
  have hint1 : IntervalIntegrable (fun Q ↦ h Q ^ 2) volume 0 (2 * Real.pi) :=
    (hh.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun Q ↦ -2 * periodicMean h * h Q + periodicMean h ^ 2)
      volume 0 (2 * Real.pi) :=
    ((hh.const_mul _).add continuous_const).intervalIntegrable 0 (2 * Real.pi)
  have hint3 : IntervalIntegrable (fun Q ↦ -2 * periodicMean h * h Q) volume 0 (2 * Real.pi) :=
    (hh.const_mul _).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_add hint3 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    at hw
  have hint_h : ∫ Q in (0 : ℝ)..(2 * Real.pi), h Q = 2 * Real.pi * periodicMean h := by
    rw [periodicMean_def, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [hint_h] at hw
  have hnonneg : 0 ≤ 2 * Real.pi * periodicMean h ^ 2 := by positivity
  linarith

/-- Uniform $L^2$ bound for `periodicAntideriv h` when $|h| \le M$. -/
theorem integral_sq_periodicAntideriv_le_bound {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ Q, |h Q| ≤ M) :
    ∫ Q in (0 : ℝ)..(2 * Real.pi), periodicAntideriv h Q ^ 2 ≤ 2 * Real.pi * M ^ 2 := by
  have hint1 : IntervalIntegrable (fun Q ↦ h Q ^ 2) volume 0 (2 * Real.pi) :=
    (hh.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ M ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hle : ∫ Q in (0 : ℝ)..(2 * Real.pi), h Q ^ 2 ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun Q _ ↦ ?_
    rw [← sq_abs (h Q)]
    exact sq_le_sq' (by linarith [abs_nonneg (h Q), hM Q, hM0]) (hM Q)
  have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 = 2 * Real.pi * M ^ 2 := by
    simp [smul_eq_mul, mul_comm]
  exact (integral_sq_periodicAntideriv_le_l2 hh hper).trans (hle.trans_eq hconst)

private theorem abs_periodicMean_le {g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ u ∈ uIcc (0 : ℝ) (2 * Real.pi), |g u| ≤ B) :
    |periodicMean g| ≤ B := by
  rw [periodicMean_def, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (f := g) (C := B) fun u hu ↦ by
      simpa [Real.norm_eq_abs] using hB u (uIoc_subset_uIcc hu)
  have hsub : |(2 * Real.pi - 0 : ℝ)| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos Real.two_pi_pos]
  rw [Real.norm_eq_abs, hsub] at hint
  calc (2 * Real.pi)⁻¹ * |∫ u in (0 : ℝ)..(2 * Real.pi), g u|
      ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) := by gcongr
    _ = B := by field_simp

/-- Uniform pointwise $L^\infty$ bound on `periodicAntideriv h` when $|h| \le M$. -/
theorem abs_periodicAntideriv_le {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) {M : ℝ} (hM : ∀ Q, |h Q| ≤ M) (Q : ℝ) :
    |periodicAntideriv h Q| ≤ 8 * Real.pi * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  have hm : |periodicMean h| ≤ M := abs_periodicMean_le fun u _ ↦ hM u
  have hzm : ∀ u, |zeroMeanPart h u| ≤ 2 * M := fun u ↦ by
    rw [zeroMeanPart_apply]
    exact (abs_sub _ _).trans (by linarith [hM u, hm])
  have hp_Icc : ∀ q ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |primitiveZeroMean h q| ≤ 4 * Real.pi * M := fun q hq ↦ by
    rw [primitiveZeroMean_apply]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := q)
      (f := zeroMeanPart h) (C := 2 * M) fun u _ ↦ by
        simpa [Real.norm_eq_abs] using hzm u
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hq.1] at hint
    calc |∫ u in (0 : ℝ)..q, zeroMeanPart h u|
        ≤ 2 * M * q := hint
      _ ≤ 2 * M * (2 * Real.pi) := mul_le_mul_of_nonneg_left hq.2 (by linarith)
      _ = 4 * Real.pi * M := by ring
  have hp_all : ∀ q : ℝ, |primitiveZeroMean h q| ≤ 4 * Real.pi * M := fun q ↦ by
    let ε := Int.fract (q / (2 * Real.pi)) * (2 * Real.pi)
    have hε : ε ∈ Set.Ico 0 (2 * Real.pi) :=
      Int.fract_div_mul_self_mem_Ico (2 * Real.pi) q Real.two_pi_pos
    have hq_eq : q = ε + ⌊q / (2 * Real.pi)⌋ • (2 * Real.pi) :=
      (Int.fract_div_mul_self_add_zsmul_eq (2 * Real.pi) q Real.two_pi_pos.ne').symm
    have hp_per : Function.Periodic (primitiveZeroMean h) (2 * Real.pi) :=
      periodic_primitiveZeroMean hper (hh.intervalIntegrable _ _)
    rw [hq_eq, (hp_per.zsmul ⌊q / (2 * Real.pi)⌋) ε]
    exact hp_Icc ε (Set.Ico_subset_Icc_self hε)
  have hpm : |periodicMean (primitiveZeroMean h)| ≤ 4 * Real.pi * M :=
    abs_periodicMean_le fun u _ ↦ hp_all u
  rw [periodicAntideriv_apply]
  exact (abs_sub _ _).trans (by linarith [hp_all Q, hpm])

/-! ### 4. Parametric Smooth Dependence and Commutation with Y -/

/-- Parameterized mean-zero $2\pi$-periodic antiderivative in the angle variable $Q$. -/
def periodicAntiderivParam (F : ℝ → ℝ → ℝ → ℝ) (t Q K : ℝ) : ℝ :=
  periodicAntideriv (fun u ↦ F t u K) Q

/-- Defining formula for `periodicAntiderivParam`. -/
theorem periodicAntiderivParam_def (F : ℝ → ℝ → ℝ → ℝ) :
    periodicAntiderivParam F = fun t Q K ↦ periodicAntideriv (fun u ↦ F t u K) Q :=
  (rfl)

/-- Pointwise evaluation of `periodicAntiderivParam`. -/
@[simp, grind =]
theorem periodicAntiderivParam_apply (F : ℝ → ℝ → ℝ → ℝ) (t Q K : ℝ) :
    periodicAntiderivParam F t Q K = periodicAntideriv (fun u ↦ F t u K) Q :=
  (rfl)

/-- The commuting vector field $Y F(t, Q, K) = t \cdot dc(K) \cdot \partial_Q F(t, Q, K) -
\partial_K F(t, Q, K)$ on $(t, Q, K)$ functions. -/
def commutingField (dc : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t Q K : ℝ) : ℝ :=
  t * dc K * deriv (fun q ↦ F t q K) Q - deriv (fun k ↦ F t Q k) K

/-- Defining formula for `commutingField`. -/
theorem commutingField_def (dc : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) :
    commutingField dc F =
      fun t Q K ↦ t * dc K * deriv (fun q ↦ F t q K) Q - deriv (fun k ↦ F t Q k) K :=
  (rfl)

/-- Pointwise evaluation of `commutingField`. -/
@[simp, grind =]
theorem commutingField_apply (dc : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t Q K : ℝ) :
    commutingField dc F t Q K =
      t * dc K * deriv (fun q ↦ F t q K) Q - deriv (fun k ↦ F t Q k) K :=
  (rfl)

private theorem contDiffOn_periodicMean_param {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {n : ℕ∞} {W : Set H} (hW : IsOpen W) {G : H → ℝ → ℝ}
    (hG : ContDiffOn ℝ n (fun p : H × ℝ ↦ G p.1 p.2) (W ×ˢ univ)) :
    ContDiffOn ℝ n (fun x ↦ periodicMean (G x)) W := by
  have hsub : ContDiffOn ℝ n (Function.uncurry G) (W ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    hG.mono (prod_mono_right (subset_univ _))
  exact contDiffOn_const.mul (hsub.parametric_intervalIntegral hW)

private theorem contDiffOn_primitiveZeroMean_param {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {n : ℕ∞} {W : Set H} (hW : IsOpen W) {G : H → ℝ → ℝ}
    (hG : ContDiffOn ℝ n (fun p : H × ℝ ↦ G p.1 p.2) (W ×ˢ univ)) :
    ContDiffOn ℝ n (fun p : H × ℝ ↦ primitiveZeroMean (G p.1) p.2) (W ×ˢ univ) := by
  have hm : ContDiffOn ℝ n (fun x ↦ periodicMean (G x)) W :=
    contDiffOn_periodicMean_param hW hG
  let zm : H × ℝ → ℝ := fun p ↦ zeroMeanPart (G p.1) p.2
  have hzm : ContDiffOn ℝ n zm (W ×ˢ univ) :=
    hG.sub (hm.comp contDiffOn_fst fun _ hp ↦ hp.1)
  have hmap : ContDiffOn ℝ n (Function.uncurry fun p : H × ℝ ↦ fun θ : ℝ ↦ zm (p.1, θ * p.2))
      ((W ×ˢ univ) ×ˢ [[(0 : ℝ), 1]]) :=
    hzm.comp ((contDiff_fst.fst).prodMk (contDiff_snd.mul contDiff_fst.snd)).contDiffOn
      fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hint := hmap.parametric_intervalIntegral (μ := volume) (hW.prod isOpen_univ)
  have hmul : ContDiffOn ℝ n (fun p : H × ℝ ↦ p.2 * ∫ θ in (0 : ℝ)..1, zm (p.1, θ * p.2))
      (W ×ˢ univ) :=
    contDiffOn_snd.mul hint
  refine hmul.congr fun p _ ↦ ?_
  have hsubst : p.2 * ∫ θ in (0 : ℝ)..1, zm (p.1, θ * p.2) = ∫ u in (0 : ℝ)..p.2, zm (p.1, u) := by
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
        (fun u ↦ zm (p.1, u)) p.2
  rw [hsubst]
  rfl

private theorem contDiffOn_periodicAntideriv_param {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {n : ℕ∞} {W : Set H} (hW : IsOpen W) {G : H → ℝ → ℝ}
    (hG : ContDiffOn ℝ n (fun p : H × ℝ ↦ G p.1 p.2) (W ×ˢ univ)) :
    ContDiffOn ℝ n (fun p : H × ℝ ↦ periodicAntideriv (G p.1) p.2) (W ×ˢ univ) := by
  have hP := contDiffOn_primitiveZeroMean_param hW hG
  have hmP := contDiffOn_periodicMean_param hW (G := fun x q ↦ primitiveZeroMean (G x) q) hP
  exact hP.sub (hmP.comp contDiffOn_fst fun _ hp ↦ hp.1)

/-- Smooth parametric dependence of `periodicAntiderivParam F` on `ℝ × ℝ × U` for any open set
`U : Set ℝ` and $C^n$ map `F` ($n : \mathbb{N}^\infty$). -/
theorem contDiffOn_periodicAntiderivParam {n : ℕ∞} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ periodicAntiderivParam F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ U) := by
  let G : ℝ × ℝ → ℝ → ℝ := fun p u ↦ F p.1 u p.2
  let φ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.2, q.1.2)
  let ψ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p ↦ ((p.1, p.2.2), p.2.1)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_fst.fst).prodMk (contDiff_snd.prodMk contDiff_fst.snd)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst
  have hG : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ G q.1 q.2) ((univ ×ˢ U) ×ˢ univ) :=
    hF.comp (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      fun q hq ↦ ⟨mem_univ _, mem_univ _, hq.1.2⟩
  have hA := contDiffOn_periodicAntideriv_param (isOpen_univ.prod hU) hG
  have hψ_on : ContDiffOn ℝ n ψ (univ ×ˢ univ ×ˢ U) :=
    (hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  exact (hA.comp hψ_on fun p hp ↦ ⟨⟨mem_univ _, hp.2.2⟩, mem_univ _⟩).congr fun _ _ ↦ rfl

private theorem hasDerivAt_integral_param {V : Set ℝ} (hV : IsOpen V) {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ G p.1 p.2) (V ×ˢ univ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ V) (a b : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in a..b, G x u) (∫ u in a..b, deriv (fun x ↦ G x u) x₀) x₀ := by
  have hVprod : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  have hsub : {x₀} ×ˢ uIcc a b ⊆ V ×ˢ (univ : Set ℝ) := fun p hp ↦ by
    rcases p with ⟨x, u⟩
    have hx : x = x₀ := mem_singleton_iff.mp hp.1
    rw [hx]
    exact ⟨hx₀, mem_univ _⟩
  have hderiv := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hVprod hG hsub).2
  refine hderiv.congr_deriv (intervalIntegral.integral_congr fun u _ ↦ ?_)
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (x₀, u) :=
    (hG.differentiableOn one_ne_zero (x₀, u) ⟨hx₀, mem_univ u⟩).differentiableAt
      (hVprod.mem_nhds ⟨hx₀, mem_univ u⟩)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x₀
    ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ u))).deriv.symm

private theorem hasDerivAt_periodicAntideriv_param {V : Set ℝ} (hV : IsOpen V)
    {G : ℝ → ℝ → ℝ} (hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ G p.1 p.2) (V ×ˢ univ))
    {x₀ : ℝ} (hx₀ : x₀ ∈ V) (Q : ℝ) :
    HasDerivAt (fun x ↦ periodicAntideriv (G x) Q)
      (periodicAntideriv (fun u ↦ deriv (fun x ↦ G x u) x₀) Q) x₀ := by
  have hm := (hasDerivAt_integral_param hV hG hx₀ 0 (2 * Real.pi)).const_mul (2 * Real.pi)⁻¹
  have hzm_pt : ∀ u, HasDerivAt (fun x ↦ zeroMeanPart (G x) u)
      (zeroMeanPart (fun v ↦ deriv (fun x ↦ G x v) x₀) u) x₀ := fun u ↦ by
    have hGx := ((hG.differentiableOn one_ne_zero (x₀, u) ⟨hx₀, mem_univ u⟩).differentiableAt
      ((hV.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ u⟩)).hasFDerivAt.comp_hasDerivAt x₀
      ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ u))
    have hGx' : HasDerivAt (fun x ↦ G x u) (deriv (fun x ↦ G x u) x₀) x₀ :=
      hGx.congr_deriv hGx.deriv.symm
    exact hGx'.sub hm
  have hm_cd : ContDiffOn ℝ 1 (fun x ↦ periodicMean (G x)) V :=
    contDiffOn_periodicMean_param hV hG
  have hzm_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ zeroMeanPart (G p.1) p.2) (V ×ˢ univ) :=
    hG.sub (hm_cd.comp contDiffOn_fst fun _ hp ↦ hp.1)
  have hP_pt : ∀ q, HasDerivAt (fun x ↦ primitiveZeroMean (G x) q)
      (primitiveZeroMean (fun u ↦ deriv (fun x ↦ G x u) x₀) q) x₀ := fun q ↦ by
    have hP_raw :=
      hasDerivAt_integral_param hV (G := fun x u ↦ zeroMeanPart (G x) u) hzm_cd hx₀ 0 q
    refine hP_raw.congr_deriv (intervalIntegral.integral_congr fun u _ ↦ ?_)
    exact (hzm_pt u).deriv
  have hP_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ primitiveZeroMean (G p.1) p.2) (V ×ˢ univ) :=
    contDiffOn_primitiveZeroMean_param hV hG
  have hmP := (hasDerivAt_integral_param hV (G := fun x q ↦ primitiveZeroMean (G x) q)
    hP_cd hx₀ 0 (2 * Real.pi)).const_mul (2 * Real.pi)⁻¹
  have hmP' : HasDerivAt (fun x ↦ periodicMean (primitiveZeroMean (G x)))
      (periodicMean (primitiveZeroMean (fun u ↦ deriv (fun x ↦ G x u) x₀))) x₀ := by
    refine hmP.congr_deriv ?_
    simp only [periodicMean_def]
    congr 1
    exact intervalIntegral.integral_congr fun q _ ↦ (hP_pt q).deriv
  exact (hP_pt Q).sub hmP'

/-- Differentiation in $t$ commutes with `periodicAntiderivParam`. -/
theorem hasDerivAt_t_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    HasDerivAt (fun s ↦ periodicAntiderivParam F s Q K)
      (periodicAntiderivParam (fun s u k ↦ deriv (fun r ↦ F r u k) s) t Q K) t := by
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2 K) (univ ×ˢ univ) :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun _ _ ↦ ⟨mem_univ _, mem_univ _, hK⟩
  exact hasDerivAt_periodicAntideriv_param isOpen_univ hG (mem_univ t) Q

/-- Derivative in $t$ of `periodicAntiderivParam F` equals `periodicAntiderivParam (∂_t F)`. -/
theorem deriv_t_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    deriv (fun s ↦ periodicAntiderivParam F s Q K) t =
      periodicAntiderivParam (fun s u k ↦ deriv (fun r ↦ F r u k) s) t Q K :=
  (hasDerivAt_t_periodicAntiderivParam hF hK).deriv

/-- Angle derivative $\partial_Q (\text{periodicAntiderivParam } F)(t, Q, K) = F(t, Q, K) -
\overline{F}(t, \cdot, K)$. -/
theorem deriv_Q_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    deriv (fun q ↦ periodicAntiderivParam F t q K) Q =
      F t Q K - periodicMean (fun u ↦ F t u K) := by
  have hc : Continuous (fun u ↦ F t u K) :=
    hF.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      fun u ↦ ⟨mem_univ _, mem_univ _, hK⟩
  exact deriv_periodicAntideriv hc Q

/-- Second angle derivative $\partial_Q^2 (\mathrm{periodicAntiderivParam}\, F) = \partial_Q F$. -/
theorem deriv_Q_sq_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    deriv (fun q ↦ deriv (fun q' ↦ periodicAntiderivParam F t q' K) q) Q =
      deriv (fun q ↦ F t q K) Q := by
  have h1 : ContDiff ℝ 1 (fun q ↦ F t q K) :=
    contDiffOn_univ.mp
      (hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun q _ ↦ ⟨mem_univ _, mem_univ _, hK⟩)
  exact deriv_deriv_periodicAntideriv h1 Q

/-- Differentiation in $K$ commutes with `periodicAntiderivParam`. -/
theorem hasDerivAt_K_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    HasDerivAt (fun k ↦ periodicAntiderivParam F t Q k)
      (periodicAntiderivParam (fun s u k ↦ deriv (fun r ↦ F s u r) k) t Q K) K := by
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ F t p.2 p.1) (U ×ˢ univ) :=
    hF.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)).contDiffOn
      fun p hp ↦ ⟨mem_univ _, mem_univ _, hp.1⟩
  exact hasDerivAt_periodicAntideriv_param hU hG hK Q

/-- Derivative in $K$ of `periodicAntiderivParam F` equals `periodicAntiderivParam (∂_K F)`. -/
theorem deriv_K_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {t Q K : ℝ} (hK : K ∈ U) :
    deriv (fun k ↦ periodicAntiderivParam F t Q k) K =
      periodicAntiderivParam (fun s u k ↦ deriv (fun r ↦ F s u r) k) t Q K :=
  (hasDerivAt_K_periodicAntiderivParam hU hF hK).deriv

/-- `periodicAntiderivParam F` is $2\pi$-periodic in $Q$ for each $K \in U$. -/
theorem periodic_periodicAntiderivParam {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    (hcont : ∀ t K, K ∈ U → Continuous (fun Q ↦ F t Q K))
    {t K : ℝ} (hK : K ∈ U) :
    Function.Periodic (fun Q ↦ periodicAntiderivParam F t Q K) (2 * Real.pi) :=
  periodic_periodicAntideriv (hper t K hK) ((hcont t K hK).intervalIntegrable 0 (2 * Real.pi))

/-- `commutingField dc` preserves $2\pi$-periodicity in $Q$ for $K \in U$ when $U$ is open. -/
theorem periodic_commutingField {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    {t K : ℝ} (hK : K ∈ U) :
    Function.Periodic (fun Q ↦ commutingField dc F t Q K) (2 * Real.pi) := by
  intro Q
  simp only [commutingField_apply]
  have hQ : deriv (fun q ↦ F t q K) (Q + 2 * Real.pi) = deriv (fun q ↦ F t q K) Q :=
    (hper t K hK).deriv Q
  have hK_ev : (fun k ↦ F t (Q + 2 * Real.pi) k) =ᶠ[𝓝 K] fun k ↦ F t Q k := by
    filter_upwards [hU.mem_nhds hK] with k hk
    exact hper t k hk Q
  rw [hQ, hK_ev.deriv_eq]

private theorem deriv_Q_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ))) :
    deriv (fun q ↦ F p.1 q p.2.2) p.2.1 =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 1, 0) := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p :=
    ((hF.of_le hn).differentiableOn one_ne_zero p hp).differentiableAt (hS.mem_nhds hp)
  have hγ : HasDerivAt (fun q : ℝ ↦ (p.1, q, p.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2.1 hγ).deriv

private theorem deriv_K_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n)
    (hF : ContDiffOn ℝ n (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ))) :
    deriv (fun k ↦ F p.1 p.2.1 k) p.2.2 =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 0, 1) := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p :=
    ((hF.of_le hn).differentiableOn one_ne_zero p hp).differentiableAt (hS.mem_nhds hp)
  have hγ : HasDerivAt (fun k : ℝ ↦ (p.1, p.2.1, k)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  exact (hd.hasFDerivAt.comp_hasDerivAt p.2.2 hγ).deriv

/-- `commutingField dc` preserves $C^\infty$ smoothness on `univ ×ˢ univ ×ˢ U` for open `U`. -/
theorem contDiffOn_commutingField {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (hdc : ContDiffOn ℝ ∞ dc U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ commutingField dc F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ U) := by
  let H : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ H) (univ ×ˢ univ ×ˢ U) :=
    hF.fderiv_of_isOpen hS le_rfl
  have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ deriv (fun q ↦ F p.1 q p.2.2) p.2.1)
      (univ ×ˢ univ ×ˢ U) :=
    (hDf.clm_apply contDiffOn_const).congr fun p hp ↦ deriv_Q_eq_fderiv hU (by simp) hF hp
  have hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ deriv (fun k ↦ F p.1 p.2.1 k) p.2.2)
      (univ ×ˢ univ ×ˢ U) :=
    (hDf.clm_apply contDiffOn_const).congr fun p hp ↦ deriv_K_eq_fderiv hU (by simp) hF hp
  have hdc' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 * dc p.2.2) (univ ×ˢ univ ×ˢ U) :=
    contDiffOn_fst.mul (hdc.comp (contDiff_snd.snd).contDiffOn fun _ hp ↦ hp.2.2)
  exact ((hdc'.mul hQ).sub hK).congr fun p _ ↦ rfl

private theorem commutingField_congr_of_mem {dc : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (heq : ∀ t Q K, K ∈ U → F₁ t Q K = F₂ t Q K)
    {t Q K : ℝ} (hK : K ∈ U) :
    commutingField dc F₁ t Q K = commutingField dc F₂ t Q K := by
  have hQ : deriv (fun q ↦ F₁ t q K) Q = deriv (fun q ↦ F₂ t q K) Q := by
    congr 1
    ext q
    exact heq t q K hK
  have hK_ev : (fun k ↦ F₁ t Q k) =ᶠ[𝓝 K] fun k ↦ F₂ t Q k := by
    filter_upwards [hU.mem_nhds hK] with k hk
    exact heq t Q k hk
  simp only [commutingField_apply, hQ, hK_ev.deriv_eq]

/-- Iterates of `commutingField dc` preserve $C^\infty$ smoothness on `univ ×ˢ univ ×ˢ U`. -/
theorem contDiffOn_commutingField_iterate {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (hdc : ContDiffOn ℝ ∞ dc U) (ℓ : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (commutingField dc)^[ℓ] F p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ U) := by
  induction ℓ with
  | zero => simpa using hF
  | succ ℓ ih =>
    simpa only [Function.iterate_succ_apply'] using contDiffOn_commutingField hU ih hdc

/-- Iterates of `commutingField dc` preserve $2\pi$-periodicity in $Q$ for $K \in U$. -/
theorem periodic_commutingField_iterate {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    (ℓ : ℕ) {t K : ℝ} (hK : K ∈ U) :
    Function.Periodic (fun Q ↦ (commutingField dc)^[ℓ] F t Q K) (2 * Real.pi) := by
  induction ℓ generalizing t K with
  | zero => simpa using hper t K hK
  | succ ℓ ih =>
    simpa only [Function.iterate_succ_apply'] using
      periodic_commutingField hU (fun s k hk ↦ ih hk) hK

/-- Commutation of `commutingField dc` with `periodicAntiderivParam` on `ℝ × ℝ × U`. -/
theorem commutingField_periodicAntiderivParam {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    {t Q K : ℝ} (hK : K ∈ U) :
    commutingField dc (periodicAntiderivParam F) t Q K =
      periodicAntiderivParam (commutingField dc F) t Q K := by
  have hS : IsOpen (univ ×ˢ univ ×ˢ U : Set (ℝ × ℝ × ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod hU)
  have hslice_cd : ContDiff ℝ 1 (fun q ↦ F t q K) :=
    contDiffOn_univ.mp
      (hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun q _ ↦ ⟨mem_univ _, mem_univ _, hK⟩)
  have hdQ_cont : Continuous (fun u ↦ deriv (fun q ↦ F t q K) u) :=
    hslice_cd.continuous_deriv le_rfl
  have hdK_cont : Continuous (fun u ↦ deriv (fun k ↦ F t u k) K) := by
    have hDf : ContinuousOn (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2))
        (univ ×ˢ univ ×ˢ U) :=
      hF.continuousOn_fderiv_of_isOpen hS le_rfl
    have hcont_fd : Continuous (fun u ↦
        fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (t, u, K) (0, 0, 1)) :=
      (hDf.clm_apply continuousOn_const).comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        fun u ↦ ⟨mem_univ _, mem_univ _, hK⟩
    refine hcont_fd.congr fun u ↦ ?_
    exact (deriv_K_eq_fderiv hU le_rfl hF (p := (t, u, K)) ⟨mem_univ _, mem_univ _, hK⟩).symm
  rw [commutingField_apply, deriv_Q_periodicAntiderivParam hF hK,
    deriv_K_periodicAntiderivParam hU hF hK]
  simp only [periodicAntiderivParam_apply, commutingField_apply]
  rw [periodicAntideriv_sub (hdQ_cont.const_mul _) hdK_cont Q,
    periodicAntideriv_const_mul _ _ Q,
    periodicAntideriv_deriv (hper t K hK) hslice_cd Q, zeroMeanPart_apply]

/-- Commutation of iterated commuting fields $Y^\ell$ with `periodicAntiderivParam` on
`ℝ × ℝ × U` for every $\ell \in \mathbb{N}$. -/
theorem commutingField_iterate_periodicAntiderivParam {dc : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U))
    (hdc : ContDiffOn ℝ ∞ dc U)
    (hper : ∀ t K, K ∈ U → Function.Periodic (fun Q ↦ F t Q K) (2 * Real.pi))
    (ℓ : ℕ) {t Q K : ℝ} (hK : K ∈ U) :
    (commutingField dc)^[ℓ] (periodicAntiderivParam F) t Q K =
      periodicAntiderivParam ((commutingField dc)^[ℓ] F) t Q K := by
  induction ℓ generalizing t Q K with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcongr : commutingField dc ((commutingField dc)^[ℓ] (periodicAntiderivParam F)) t Q K =
        commutingField dc (periodicAntiderivParam ((commutingField dc)^[ℓ] F)) t Q K :=
      commutingField_congr_of_mem hU (fun s q k hk ↦ ih hk) hK
    have hFl_cd : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ × ℝ ↦ (commutingField dc)^[ℓ] F p.1 p.2.1 p.2.2) (univ ×ˢ univ ×ˢ U) :=
      (contDiffOn_commutingField_iterate hU hF hdc ℓ).of_le (by simp)
    have hFl_per : ∀ s k, k ∈ U →
        Function.Periodic (fun q ↦ (commutingField dc)^[ℓ] F s q k) (2 * Real.pi) :=
      fun s k hk ↦ periodic_commutingField_iterate hU hper ℓ hk
    rw [hcongr, commutingField_periodicAntiderivParam hU hFl_cd hFl_per hK]

end Papers.arxiv_2109_12402
