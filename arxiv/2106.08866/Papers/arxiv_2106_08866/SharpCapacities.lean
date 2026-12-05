module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.AlgebraicLemmas
public import Papers.arxiv_2106_08866.Capacity

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Convolution.Jensen
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Sharp Two-Sided Capacity Estimates for the Weighted Operator `L_σ`

This module formalizes the coefficient decay property of the model weighted elliptic operator
`L_σ u = ∑ i, ∂_i ((1 + |x| ^ 2) ^ (-σ / 2) ∂_i u)` (`weightCoeff σ`), sharp two-sided
concentric `(L, p)`-capacity estimates for `1 < p` and `n ≥ 2`, and Examples 1, 3, and 6 of
`arXiv:2106.08866v1`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.08866».hasCoeffDecay_weightCoeff`: coefficient decay `(14)` for
  `weightCoeff σ`.
* `Papers.«arxiv-2106.08866».eCondenserCap_weightCoeff_concentric_bounds`: two-sided power bounds
  for `\mathrm{cap}_{L,p}(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n)`.
* `Papers.«arxiv-2106.08866».eCondenserCap_weightCoeff_double_concentric_bounds`: two-sided power
  bounds for `\mathrm{cap}_{L,p}(\overline{B}_R, \mathbb{R}^n \setminus B_{2R}; \mathbb{R}^n)`.
* `Papers.«arxiv-2106.08866».example_1`: Example 1 (`\eqref{(17)}`, `\eqref{(18)}`), sharpness of
  Proposition 3.
* `Papers.«arxiv-2106.08866».example_3`: Example 3 (`\eqref{(22)}`, `\eqref{(23)}`), sharpness of
  Propositions 4 and 5.
* `Papers.«arxiv-2106.08866».example_6`: Example 6 (`\eqref{(28)}`--`\eqref{(32)}`), sharpness
  of Propositions 6 and 7.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 2: Examples 1, 3,
  and 6 (`\eqref{(17)}`, `\eqref{(18)}`, `\eqref{(22)}`, `\eqref{(23)}`,
  `\eqref{(28)}`--`\eqref{(32)}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Coefficient decay and concentric upper bound for `weightCoeff σ` -/

private lemma isNonnegEllipticCoeff_weightCoeff (n : ℕ) (σ : ℝ) :
    IsNonnegEllipticCoeff (weightCoeff (n := n) σ) :=
  isNonnegEllipticCoeff_smul_id_of_continuous (contDiff_radialPow (-σ / 2)).continuous
    fun x ↦ Real.rpow_nonneg (by positivity) _

private lemma sum_sq_weightCoeff_eq_norm_sq {n : ℕ} (σ : ℝ) (x : E n) :
    (∑ i : Fin n, ∑ j : Fin n, weightCoeff σ x i j ^ 2) = ‖weightCoeff σ x‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖weightCoeff σ x i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.sq_sqrt hnn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- The weighted diffusion coefficient field `weightCoeff σ` satisfies the decay condition `(14)`
with exponent `σ` and constant `n * max (4 ^ σ) (2 ^ (-σ))`. -/
theorem hasCoeffDecay_weightCoeff (n : ℕ) (σ : ℝ) :
    HasCoeffDecay (weightCoeff (n := n) σ)
      ((n : ℝ) * max ((4 : ℝ) ^ σ) ((2 : ℝ) ^ (-σ))) σ := by
  refine ⟨1, zero_lt_one, fun R hR x hx ↦ ?_⟩
  have hx_lo : R / 2 ≤ ‖x‖ := by
    by_contra hlt; push Not at hlt; exact hx.2 (mem_ball_zero_iff.2 hlt)
  rw [sum_sq_weightCoeff_eq_norm_sq]
  exact norm_sq_weightCoeff_le_on_annulus σ hR hx_lo (mem_ball_zero_iff.1 hx.1).le

private lemma eCondenserCap_weightCoeff_concentric_upper {n : ℕ} [NeZero n] (σ : ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ R : ℝ, 1 < R →
      eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal (C₂ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) := by
  let A : ℝ := (n : ℝ) * max ((4 : ℝ) ^ σ) ((2 : ℝ) ^ (-σ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hA_pos : 0 < A := mul_pos hn_pos
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) σ) (le_max_left _ _))
  let V : ℝ := (volume (ball (0 : E n) 1)).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hV_eq : ENNReal.ofReal V = volume (ball (0 : E n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let C₂ : ℝ := A ^ (p / 4) * ((2 * Real.sqrt n) ^ p * V)
  refine ⟨C₂, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hM : ∀ x ∈ ball (0 : E n) R \ ball (0 : E n) (R / 2),
      ∑ i : Fin n, ∑ j : Fin n, weightCoeff σ x i j ^ 2 ≤ A * R ^ (-2 * σ) := fun x hx ↦ by
    have hx_lo : R / 2 ≤ ‖x‖ := by
      by_contra hlt; push Not at hlt; exact hx.2 (mem_ball_zero_iff.2 hlt)
    rw [sum_sq_weightCoeff_eq_norm_sq]
    exact norm_sq_weightCoeff_le_on_annulus σ hR.le hx_lo (mem_ball_zero_iff.1 hx.1).le
  have hcomb : eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2))
      (ball (0 : E n) R)ᶜ ≤
      ENNReal.ofReal ((A * R ^ (-2 * σ)) ^ (p / 4)) *
        (ENNReal.ofReal ((2 * Real.sqrt n) ^ p * R ^ ((n : ℝ) - p)) * ENNReal.ofReal V) := by
    rw [hV_eq]
    exact (proposition_1_of_bound (isNonnegEllipticCoeff_weightCoeff n σ) hp (half_pos hR_pos)
      (half_lt_self hR_pos) (mul_nonneg hA_pos.le (Real.rpow_nonneg hR_pos.le _)) hM).trans
      (mul_le_mul' le_rfl (eLaplacianCap_concentric_le_rpow n hp hR_pos))
  refine hcomb.trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hR_pos.le _)),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  congr 1
  rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le,
    show (A ^ (p / 4) * R ^ ((-2 * σ) * (p / 4))) *
        ((2 * Real.sqrt n) ^ p * R ^ ((n : ℝ) - p) * V) =
      C₂ * (R ^ ((-2 * σ) * (p / 4)) * R ^ ((n : ℝ) - p)) by dsimp only [C₂]; ring,
    ← Real.rpow_add hR_pos]
  congr 2; ring

/-! ### Concentric capacity lower bound via mollification, Jensen, Fubini, and 1D FTC -/

private lemma lipschitzWith_of_isCapAdmissible {n : ℕ} {R : ℝ} {φ : E n → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  obtain ⟨C, hC⟩ := hφ.locLipschitz (closedBall (0 : E n) (R + 1))
    (isCompact_closedBall (0 : E n) (R + 1))
  refine ⟨max C 1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hc : ∀ a ∈ closedBall (0 : E n) (R + 1), ∀ b ∈ closedBall (0 : E n) (R + 1),
      dist (φ a) (φ b) ≤ (max C 1 : ℝ) * dist a b := fun a ha b hb ↦
    (hC.dist_le_mul a ha b hb).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C 1) dist_nonneg)
  have hcross : ∀ a ∈ ball (0 : E n) R, ∀ b ∉ closedBall (0 : E n) (R + 1),
      dist (φ a) (φ b) ≤ (max C 1 : ℝ) * dist a b := fun a ha b hb ↦ by
    have hfb : φ b = 0 := hφ.eq_zero_on_G b fun hmem ↦
      hb (ball_subset_closedBall ((ball_subset_ball (by linarith)) hmem))
    have ha_norm : ‖a‖ < R := mem_ball_zero_iff.1 ha
    have hb_norm : R + 1 < ‖b‖ := by simpa [mem_closedBall_zero_iff] using hb
    have hdist : 1 < dist a b := by
      rw [dist_eq_norm, norm_sub_rev]; linarith [norm_sub_norm_le b a]
    have hfa : dist (φ a) (φ b) ≤ dist a b := by
      rw [Real.dist_eq, hfb, sub_zero, abs_of_nonneg (hφ.nonneg a)]
      exact (hφ.le_one a).trans hdist.le
    exact hfa.trans (le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_right C 1))
  have hsub : ball (0 : E n) R ⊆ closedBall (0 : E n) (R + 1) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  by_cases hx : x ∈ ball (0 : E n) R <;> by_cases hy : y ∈ ball (0 : E n) R
  · exact hc x (hsub hx) y (hsub hy)
  · by_cases hy_cb : y ∈ closedBall (0 : E n) (R + 1)
    · exact hc x (hsub hx) y hy_cb
    · exact hcross x hx y hy_cb
  · by_cases hx_cb : x ∈ closedBall (0 : E n) (R + 1)
    · exact hc x hx_cb y (hsub hy)
    · rw [dist_comm (φ x) (φ y), dist_comm x y]; exact hcross y hy x hx_cb
  · rw [hφ.eq_zero_on_G x hx, hφ.eq_zero_on_G y hy, dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg

private def capBump (n : ℕ) {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : E n) where
  rIn := R / 32
  rOut := R / 16
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private lemma mollify_eq_one_at_left {m : ℕ} {R : ℝ} (hR : 0 < R) {φ : E (m + 1) → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E (m + 1)) (R / 2)) (ball (0 : E (m + 1)) R)ᶜ φ)
    {y' : E m} (hy' : y' ∈ closedBall (0 : E m) (R / 4)) :
    ((capBump (m + 1) hR).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)
      (EuclideanSpace.consEquivL ℝ m (R / 4, y')) = 1 := by
  let x₀ : E (m + 1) := EuclideanSpace.consEquivL ℝ m (R / 4, y')
  have hx₀_sq : ‖x₀‖ ^ 2 < (3 * R / 8) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp_rw [x₀, EuclideanSpace.consEquivL_apply_zero, EuclideanSpace.consEquivL_apply_succ,
      Real.norm_of_nonneg (show 0 ≤ R / 4 by positivity)]
    have hy'_sq : ∑ j : Fin m, ‖y' j‖ ^ 2 ≤ (R / 4) ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy') 2
    nlinarith [sq_nonneg R]
  have hx₀_lt : ‖x₀‖ < 3 * R / 8 := by nlinarith [norm_nonneg x₀]
  have hx₀_mem : x₀ ∈ closedBall (0 : E (m + 1)) (R / 2) :=
    mem_closedBall_zero_iff.2 (by linarith)
  have hconst : ∀ z ∈ ball x₀ (capBump (m + 1) hR).rOut, φ z = φ x₀ := fun z hz ↦ by
    have hzx : ‖z - x₀‖ < R / 16 := by simpa [capBump, dist_eq_norm] using hz
    have hz_mem : z ∈ closedBall (0 : E (m + 1)) (R / 2) := mem_closedBall_zero_iff.2 (by
      calc ‖z‖ = ‖x₀ + (z - x₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x₀‖ + ‖z - x₀‖ := norm_add_le _ _
        _ ≤ R / 2 := by linarith)
    rw [hφ.eq_one_on_D z hz_mem, hφ.eq_one_on_D x₀ hx₀_mem]
  rw [(capBump (m + 1) hR).normed_convolution_eq_right hconst, hφ.eq_one_on_D x₀ hx₀_mem]

private lemma mollify_eq_zero_at_right {m : ℕ} {R : ℝ} (hR : 0 < R) {φ : E (m + 1) → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E (m + 1)) (R / 2)) (ball (0 : E (m + 1)) R)ᶜ φ)
    (y' : E m) :
    ((capBump (m + 1) hR).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)
      (EuclideanSpace.consEquivL ℝ m (2 * R, y')) = 0 := by
  let x₁ : E (m + 1) := EuclideanSpace.consEquivL ℝ m (2 * R, y')
  have hx₁_ge : 2 * R ≤ ‖x₁‖ := by
    calc 2 * R = ‖x₁ 0‖ := by
          rw [EuclideanSpace.consEquivL_apply_zero, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖x₁‖ := PiLp.norm_apply_le x₁ 0
  have hx₁_mem : x₁ ∈ (ball (0 : E (m + 1)) R)ᶜ := by
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
  have hconst : ∀ z ∈ ball x₁ (capBump (m + 1) hR).rOut, φ z = φ x₁ := fun z hz ↦ by
    have hzx : ‖z - x₁‖ < R / 16 := by simpa [capBump, dist_eq_norm] using hz
    have hxz : ‖x₁ - z‖ < R / 16 := by rwa [norm_sub_rev]
    have htri : ‖x₁‖ ≤ ‖z‖ + ‖x₁ - z‖ := by simpa [sub_add_cancel] using norm_add_le z (x₁ - z)
    have hz_mem : z ∈ (ball (0 : E (m + 1)) R)ᶜ := by
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
    rw [hφ.eq_zero_on_G z hz_mem, hφ.eq_zero_on_G x₁ hx₁_mem]
  rw [(capBump (m + 1) hR).normed_convolution_eq_right hconst, hφ.eq_zero_on_G x₁ hx₁_mem]

private lemma consEquivL_fst_line_hasDerivAt {m : ℕ} (y' : E m) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ EuclideanSpace.consEquivL ℝ m (s, y'))
      (EuclideanSpace.single 0 (1 : ℝ)) t := by
  have hline : (fun s : ℝ ↦ EuclideanSpace.consEquivL ℝ m (s, y')) =
      fun s ↦ EuclideanSpace.consEquivL ℝ m (0, y') +
        s • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
    ext s i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  rw [hline]
  simpa using HasDerivAt.const_add (EuclideanSpace.consEquivL ℝ m (0, y'))
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)))

private lemma one_le_lintegral_deriv_mollify {m : ℕ} {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 1 < p)
    {φ : E (m + 1) → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E (m + 1)) (R / 2)) (ball (0 : E (m + 1)) R)ᶜ φ)
    (hφ_lip : ∃ K : ℝ≥0, LipschitzWith K φ) {y' : E m} (hy' : y' ∈ closedBall (0 : E m) (R / 4)) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((7 / 4 * R) ^ (p - 1)) *
      ∫⁻ t in Ioc (R / 4) (2 * R),
        ‖fderiv ℝ ((capBump (m + 1) hR).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)
          (EuclideanSpace.consEquivL ℝ m (t, y'))
          (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))‖ₑ ^ p := by
  obtain ⟨_, hK⟩ := hφ_lip
  let ρ := capBump (m + 1) hR
  let ψ : E (m + 1) → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hK.continuous.locallyIntegrable
  let e₀ : E (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hderiv : ∀ t ∈ uIcc (R / 4) (2 * R),
      HasDerivAt (fun s : ℝ ↦ ψ (EuclideanSpace.consEquivL ℝ m (s, y')))
        (fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀) t := fun t _ ↦
    ((hψ_smooth.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt t
      (consEquivL_fst_line_hasDerivAt y' t)
  have hcont_fderiv :
      Continuous fun t : ℝ ↦ fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀ :=
    ((hψ_smooth.continuous_fderiv (by simp)).comp
      ((EuclideanSpace.consEquivL ℝ m).continuous.comp
        (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  have hint_ftc : ∫ t in (R / 4)..(2 * R),
      fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀ = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_fderiv.intervalIntegrable (R / 4) (2 * R))]
    dsimp only [ψ, ρ]
    rw [mollify_eq_zero_at_right hR hφ y', mollify_eq_one_at_left hR hφ hy']
    norm_num
  have hle : R / 4 ≤ 2 * R := by linarith
  have h1_le_int : (1 : ℝ) ≤ ∫ t in Ioc (R / 4) (2 * R),
      |fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀| := by
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle
      (f := fun t : ℝ ↦ fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀)
    rw [hint_ftc, abs_neg, abs_one, intervalIntegral.integral_of_le hle] at habs
    simpa only [Real.norm_eq_abs] using habs
  have h1_le_lint : (1 : ℝ≥0∞) ≤ ∫⁻ t in Ioc (R / 4) (2 * R),
      ‖fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀‖ₑ := by
    have hint_abs : IntegrableOn (fun t : ℝ ↦
        |fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀|) (Ioc (R / 4) (2 * R)) volume :=
      (hcont_fderiv.abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_le_ofReal h1_le_int).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_abs (.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun t ↦ by rw [← Real.norm_eq_abs, ofReal_norm]
  have hholder := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioc (R / 4) (2 * R)))
    (u := fun t ↦ ‖fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀‖ₑ) hp.le
  have hmu : (volume.restrict (Ioc (R / 4) (2 * R))) univ = ENNReal.ofReal (7 / 4 * R) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; congr 1; ring
  rw [hmu, ENNReal.ofReal_rpow_of_pos (by positivity)] at hholder
  calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
    _ ≤ (∫⁻ t in Ioc (R / 4) (2 * R),
          ‖fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow h1_le_lint (by positivity)
    _ ≤ _ := hholder

private lemma lintegral_mollify_strip_le_annulus {m : ℕ} {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 1 < p)
    {φ : E (m + 1) → ℝ}
    (hφ : IsCapAdmissible (closedBall (0 : E (m + 1)) (R / 2)) (ball (0 : E (m + 1)) R)ᶜ φ)
    {K : ℝ≥0} (hK : LipschitzWith K φ) :
    ∫⁻ y' in closedBall (0 : E m) (R / 4), ∫⁻ t in Ioc (R / 4) (2 * R),
      ‖fderiv ℝ ((capBump (m + 1) hR).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ)
        (EuclideanSpace.consEquivL ℝ m (t, y'))
        (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))‖ₑ ^ p ≤
    ∫⁻ z in closedBall (0 : E (m + 1)) R \ ball (0 : E (m + 1)) (3 * R / 16),
      ‖lineDeriv ℝ φ z (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))‖ₑ ^ p := by
  let ρ := capBump (m + 1) hR
  let ψ : E (m + 1) → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  let e₀ : E (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  let S : Set (E (m + 1)) :=
    EuclideanSpace.consEquivL ℝ m '' (Ioc (R / 4) (2 * R) ×ˢ closedBall (0 : E m) (R / 4))
  let A : Set (E (m + 1)) :=
    closedBall (0 : E (m + 1)) R \ ball (0 : E (m + 1)) (3 * R / 16)
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hK.continuous.locallyIntegrable
  have hmeas_ψ : Measurable fun x : E (m + 1) ↦ ‖fderiv ℝ ψ x e₀‖ₑ ^ p :=
    ((hψ_smooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).measurable.eNorm.pow_const p
  have hA_meas : MeasurableSet A :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  let F : E (m + 1) → ℝ≥0∞ := A.indicator fun z ↦ ‖lineDeriv ℝ φ z e₀‖ₑ ^ p
  have hF_meas : Measurable F :=
    ((measurable_lineDeriv hK.continuous).eNorm.pow_const p).indicator hA_meas
  have h_strip_eq :
      ∫⁻ y' in closedBall (0 : E m) (R / 4), ∫⁻ t in Ioc (R / 4) (2 * R),
        ‖fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀‖ₑ ^ p =
      ∫⁻ x in S, ‖fderiv ℝ ψ x e₀‖ₑ ^ p := by
    have hemb := (EuclideanSpace.consEquivL ℝ m).toHomeomorph.measurableEmbedding
    have hpre : (EuclideanSpace.consEquivL ℝ m) ⁻¹' S =
        Ioc (R / 4) (2 * R) ×ˢ closedBall (0 : E m) (R / 4) :=
      (EuclideanSpace.consEquivL ℝ m).toEquiv.preimage_image _
    rw [← (EuclideanSpace.measurePreserving_consEquivL m).setLIntegral_comp_preimage_emb hemb _ S,
      hpre]
    exact (setLIntegral_prod_symm _ (hmeas_ψ.comp
      (EuclideanSpace.consEquivL ℝ m).continuous.measurable).aemeasurable).symm
  have h_jensen : ∀ x : E (m + 1),
      ‖fderiv ℝ ψ x e₀‖ₑ ^ p ≤
        ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) *
          ENNReal.ofReal (‖lineDeriv ℝ φ (x - t) e₀‖ ^ p) := fun x ↦ by
    have hfd : fderiv ℝ ψ x e₀ =
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y ↦ lineDeriv ℝ φ y e₀) x := hK.fderiv_normed_convolution_apply ρ x e₀
    have hj := (convexOn_rpow hp.le).ofReal_map_norm_convolution_le_lintegral (F := ℝ)
      (μ := volume) (fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (zero_lt_one.trans hp).le)
      (Eventually.of_forall (ρ.nonneg_normed (μ := volume))) (ρ.integral_normed (μ := volume))
      (measurable_lineDeriv (𝕜 := ℝ) (F := ℝ) (v := e₀) hK.continuous).aestronglyMeasurable x
    rwa [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), hfd]
  have h_pt_S : ∀ x ∈ S,
      ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) *
        ENNReal.ofReal (‖lineDeriv ℝ φ (x - t) e₀‖ ^ p) ≤
      ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) * F (x - t) := by
    rintro x ⟨⟨s, y'⟩, ⟨hs, _⟩, rfl⟩
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ ball (0 : E (m + 1)) ρ.rOut
    · have hxt_ge : 3 * R / 16 < ‖EuclideanSpace.consEquivL ℝ m (s, y') - t‖ := by
        have hx_gt : R / 4 < ‖EuclideanSpace.consEquivL ℝ m (s, y')‖ := by
          calc R / 4 < ‖s‖ := by
                rw [Real.norm_of_nonneg (by linarith [hs.1])]; exact hs.1
            _ = ‖EuclideanSpace.consEquivL ℝ m (s, y') 0‖ := by
                rw [EuclideanSpace.consEquivL_apply_zero]
            _ ≤ ‖EuclideanSpace.consEquivL ℝ m (s, y')‖ := PiLp.norm_apply_le _ 0
        have ht_lt : ‖t‖ < R / 16 := by simpa [ρ, capBump] using mem_ball_zero_iff.1 ht
        have htri : ‖EuclideanSpace.consEquivL ℝ m (s, y')‖ ≤
            ‖EuclideanSpace.consEquivL ℝ m (s, y') - t‖ + ‖t‖ := by
          simpa [sub_add_cancel] using norm_add_le (EuclideanSpace.consEquivL ℝ m (s, y') - t) t
        linarith
      by_cases hcb : EuclideanSpace.consEquivL ℝ m (s, y') - t ∈ closedBall (0 : E (m + 1)) R
      · have hA : EuclideanSpace.consEquivL ℝ m (s, y') - t ∈ A :=
          ⟨hcb, fun hmem ↦ hxt_ge.not_ge (mem_ball_zero_iff.1 hmem).le⟩
        dsimp only [F]
        rw [indicator_of_mem hA, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
      · have hev : φ =ᶠ[𝓝 (EuclideanSpace.consEquivL ℝ m (s, y') - t)] fun _ ↦ 0 :=
          eventuallyEq_iff_exists_mem.2
            ⟨(closedBall (0 : E (m + 1)) R)ᶜ, isClosed_closedBall.isOpen_compl.mem_nhds hcb,
              fun z hz ↦ hφ.eq_zero_on_G z fun hz' ↦ hz (ball_subset_closedBall hz')⟩
        have hzero : lineDeriv ℝ φ (EuclideanSpace.consEquivL ℝ m (s, y') - t) e₀ = 0 := by
          rw [hev.lineDeriv_eq]
          exact ((hasFDerivAt_const (0 : ℝ) _).hasLineDerivAt e₀).lineDeriv
        simp only [hzero, norm_zero, Real.zero_rpow (by positivity : p ≠ 0), ENNReal.ofReal_zero,
          mul_zero, zero_le]
    · have ht0 : ρ.normed volume t = 0 := by
        rw [← Function.notMem_support, ρ.support_normed_eq]; exact ht
      simp only [ht0, ENNReal.ofReal_zero, zero_mul, zero_le]
  have h_uncurry : AEMeasurable (Function.uncurry fun x t : E (m + 1) ↦
      ENNReal.ofReal (ρ.normed volume t) * F (x - t)) (volume.prod volume) :=
    ((ENNReal.continuous_ofReal.comp
      (ρ.continuous_normed.comp continuous_snd)).measurable.aemeasurable).mul
      (hF_meas.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable
  have hS_meas : MeasurableSet S :=
    (EuclideanSpace.consEquivL ℝ m).toHomeomorph.measurableEmbedding.measurableSet_image.2
      (measurableSet_Ioc.prod isClosed_closedBall.measurableSet)
  have h_rho_one : ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
      (.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]
  calc ∫⁻ y' in closedBall (0 : E m) (R / 4), ∫⁻ t in Ioc (R / 4) (2 * R),
        ‖fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀‖ₑ ^ p
      = ∫⁻ x in S, ‖fderiv ℝ ψ x e₀‖ₑ ^ p := h_strip_eq
    _ ≤ ∫⁻ x in S, ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) *
          ENNReal.ofReal (‖lineDeriv ℝ φ (x - t) e₀‖ ^ p) := lintegral_mono fun x ↦ h_jensen x
    _ ≤ ∫⁻ x in S, ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) * F (x - t) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem hS_meas fun x hx ↦ h_pt_S x hx)
    _ ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) * F (x - t) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (ρ.normed volume t) * F (x - t) :=
        lintegral_lintegral_swap h_uncurry
    _ = ∫⁻ t, ENNReal.ofReal (ρ.normed volume t) * ∫⁻ z, F z := lintegral_congr fun t ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self F t]
    _ = (∫⁻ t, ENNReal.ofReal (ρ.normed volume t)) * ∫⁻ z, F z :=
        lintegral_mul_const _ (ENNReal.continuous_ofReal.comp ρ.continuous_normed).measurable
    _ = ∫⁻ z in A, ‖lineDeriv ℝ φ z e₀‖ₑ ^ p := by
        rw [h_rho_one, one_mul, lintegral_indicator hA_meas]

private lemma lintegral_annulus_le_capIntegrand {m : ℕ} (σ : ℝ) {p : ℝ} (hp : 1 < p)
    {R : ℝ} (hR : 1 < R) {φ : E (m + 1) → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ) :
    let Kσ : ℝ := max ((2 : ℝ) ^ (σ * p / 4)) (((3 / 16 : ℝ) ^ 2) ^ (σ * p / 4))
    ∫⁻ z in closedBall (0 : E (m + 1)) R \ ball (0 : E (m + 1)) (3 * R / 16),
      ‖lineDeriv ℝ φ z (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))‖ₑ ^ p ≤
    ENNReal.ofReal (Kσ * R ^ (σ * p / 2)) * ∫⁻ z, capIntegrand (weightCoeff σ) p φ z := by
  intro Kσ
  let A : Set (E (m + 1)) := closedBall (0 : E (m + 1)) R \ ball (0 : E (m + 1)) (3 * R / 16)
  let e₀ : E (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hA_meas : MeasurableSet A :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hpt : ∀ᵐ z ∂volume.restrict A,
      ‖lineDeriv ℝ φ z e₀‖ₑ ^ p ≤
        ENNReal.ofReal (Kσ * R ^ (σ * p / 2)) * capIntegrand (weightCoeff σ) p φ z := by
    filter_upwards [ae_restrict_mem hA_meas,
      ae_restrict_of_ae (hK.ae_differentiableAt (μ := volume))] with z hz hdiff
    have hgrad_sum : (fderiv ℝ φ z e₀) ^ 2 ≤
        ∑ i : Fin (m + 1), (fderiv ℝ φ z (EuclideanSpace.single i 1)) ^ 2 := by
      dsimp only [e₀]
      exact Finset.single_le_sum
        (fun i _ ↦ sq_nonneg (fderiv ℝ φ z (EuclideanSpace.single i 1)))
        (Finset.mem_univ (0 : Fin (m + 1)))
    have hed : energyDensity (weightCoeff σ) φ z =
        (1 + ‖z‖ ^ 2) ^ (-σ / 2) *
          ∑ i : Fin (m + 1), (fderiv ℝ φ z (EuclideanSpace.single i 1)) ^ 2 := by
      rw [energyDensity_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [weightCoeff_apply, hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [weightCoeff_apply, ↓reduceIte]; ring
    have hz1_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hed_nonneg : 0 ≤ energyDensity (weightCoeff σ) φ z := by
      rw [hed]
      exact mul_nonneg (Real.rpow_nonneg hz1_pos.le _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_eq : ∑ i : Fin (m + 1), (fderiv ℝ φ z (EuclideanSpace.single i 1)) ^ 2 =
        (1 + ‖z‖ ^ 2) ^ (σ / 2) * energyDensity (weightCoeff σ) φ z := by
      rw [hed, ← mul_assoc, ← Real.rpow_add hz1_pos, show σ / 2 + -σ / 2 = 0 by ring,
        Real.rpow_zero, one_mul]
    have hweight_le : (1 + ‖z‖ ^ 2) ^ (σ * p / 4) ≤ Kσ * R ^ (σ * p / 2) := by
      rcases le_or_gt 0 σ with hσ | hσ
      · have hsq1 : ‖z‖ ^ 2 ≤ R ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg z]) (mem_closedBall_zero_iff.1 hz.1)
        have hbase : 1 + ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by nlinarith [hsq1]
        have hrpow := Real.rpow_le_rpow hz1_pos.le hbase (by positivity : 0 ≤ σ * p / 4)
        rw [Real.mul_rpow zero_le_two (sq_nonneg R), ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * (σ * p / 4) = σ * p / 2 by ring] at hrpow
        exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hR_pos.le _))
      · have hz_lo : 3 * R / 16 ≤ ‖z‖ := by
          by_contra hlt; push Not at hlt; exact hz.2 (mem_ball_zero_iff.2 hlt)
        have hsq : (3 * R / 16) ^ 2 ≤ ‖z‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg z]) hz_lo
        have hbase : (3 / 16 : ℝ) ^ 2 * R ^ 2 ≤ 1 + ‖z‖ ^ 2 := by linarith
        have hexp_np : σ * p / 4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hσ.le (zero_lt_one.trans hp).le) (by norm_num)
        have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (3 / 16 : ℝ) ^ 2 * R ^ 2)
          hbase hexp_np
        rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg R), ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * (σ * p / 4) = σ * p / 2 by ring] at hrpow
        exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hR_pos.le _))
    have hreal : ‖lineDeriv ℝ φ z e₀‖ ^ p ≤
        (Kσ * R ^ (σ * p / 2)) * (energyDensity (weightCoeff σ) φ z) ^ (p / 2) := by
      have hsq_le : ‖lineDeriv ℝ φ z e₀‖ ^ 2 ≤
          (1 + ‖z‖ ^ 2) ^ (σ / 2) * energyDensity (weightCoeff σ) φ z := by
        rw [hdiff.lineDeriv_eq_fderiv, Real.norm_eq_abs, sq_abs, ← hsum_eq]; exact hgrad_sum
      have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity : 0 ≤ p / 2)
      rw [← Real.rpow_natCast ‖lineDeriv ℝ φ z e₀‖ 2, ← Real.rpow_mul (norm_nonneg _),
        Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring,
        Real.mul_rpow (Real.rpow_nonneg hz1_pos.le _) hed_nonneg, ← Real.rpow_mul hz1_pos.le,
        show σ / 2 * (p / 2) = σ * p / 4 by ring] at hrpow
      exact hrpow.trans (mul_le_mul_of_nonneg_right hweight_le (Real.rpow_nonneg hed_nonneg _))
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      capIntegrand_def, ← ENNReal.ofReal_mul (mul_nonneg
        (le_trans (Real.rpow_pos_of_pos two_pos _).le (le_max_left _ _))
        (Real.rpow_nonneg hR_pos.le _))]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ∫⁻ z in A, ‖lineDeriv ℝ φ z e₀‖ₑ ^ p
      ≤ ∫⁻ z in A, ENNReal.ofReal (Kσ * R ^ (σ * p / 2)) *
          capIntegrand (weightCoeff σ) p φ z := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Kσ * R ^ (σ * p / 2)) *
          ∫⁻ z in A, capIntegrand (weightCoeff σ) p φ z :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Kσ * R ^ (σ * p / 2)) * ∫⁻ z, capIntegrand (weightCoeff σ) p φ z :=
        mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

private lemma eCondenserCap_weightCoeff_concentric_lower {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    {p : ℝ} (hp : 1 < p) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ R : ℝ, 1 < R →
      ENNReal.ofReal (C₁ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) ≤
        eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let V : ℝ := (volume (ball (0 : E m) 1)).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E m) zero_lt_one).ne' measure_ball_lt_top.ne
  have hV_eq : ENNReal.ofReal V = volume (ball (0 : E m) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  let Kσ : ℝ := max ((2 : ℝ) ^ (σ * p / 4)) (((3 / 16 : ℝ) ^ 2) ^ (σ * p / 4))
  have hKσ_pos : 0 < Kσ := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) (le_max_left _ _)
  let A₁ : ℝ := (1 / 4 : ℝ) ^ m * V
  let A₂ : ℝ := (7 / 4 : ℝ) ^ (p - 1) * Kσ
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  refine ⟨A₁ / A₂, div_pos hA₁_pos hA₂_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans hR
  rw [eCondenserCap_def]
  refine le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
  obtain ⟨K, hK⟩ := lipschitzWith_of_isCapAdmissible hφ
  let ρ := capBump (m + 1) hR_pos
  let ψ : E (m + 1) → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  let e₀ : E (m + 1) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have h1 : volume (closedBall (0 : E m) (R / 4)) ≤
      ENNReal.ofReal ((7 / 4 * R) ^ (p - 1)) *
        ∫⁻ y' in closedBall (0 : E m) (R / 4), ∫⁻ t in Ioc (R / 4) (2 * R),
          ‖fderiv ℝ ψ (EuclideanSpace.consEquivL ℝ m (t, y')) e₀‖ₑ ^ p := by
    rw [← one_mul (volume _), ← setLIntegral_const,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet
      fun y' hy' ↦ one_le_lintegral_deriv_mollify hR_pos hp hφ ⟨K, hK⟩ hy')
  have hvol_eq : volume (closedBall (0 : E m) (R / 4)) = ENNReal.ofReal (A₁ * R ^ (m : ℝ)) := by
    rw [volume.addHaar_closedBall (0 : E m) (by positivity), finrank_euclideanSpace_fin, ← hV_eq,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show R / 4 = (1 / 4 : ℝ) * R by ring, mul_pow, ← Real.rpow_natCast R m]
    dsimp only [A₁]; ring
  have hcoef : ENNReal.ofReal ((7 / 4 * R) ^ (p - 1)) * ENNReal.ofReal (Kσ * R ^ (σ * p / 2)) =
      ENNReal.ofReal (A₂ * R ^ (p - 1 + σ * p / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 1
    rw [Real.mul_rpow (by positivity) hR_pos.le,
      show (7 / 4 : ℝ) ^ (p - 1) * R ^ (p - 1) * (Kσ * R ^ (σ * p / 2)) =
        A₂ * (R ^ (p - 1) * R ^ (σ * p / 2)) by dsimp only [A₂]; ring,
      ← Real.rpow_add hR_pos]
  have hcomb : ENNReal.ofReal (A₁ * R ^ (m : ℝ)) ≤
      (∫⁻ z, capIntegrand (weightCoeff σ) p φ z) *
        ENNReal.ofReal (A₂ * R ^ (p - 1 + σ * p / 2)) := by
    rw [mul_comm _ (ENNReal.ofReal _), ← hvol_eq, ← hcoef, mul_assoc]
    exact h1.trans (mul_le_mul' le_rfl ((lintegral_mollify_strip_le_annulus hR_pos hp hφ hK).trans
      (lintegral_annulus_le_capIntegrand σ hp hR hK)))
  have hb_pos : 0 < A₂ * R ^ (p - 1 + σ * p / 2) :=
    mul_pos hA₂_pos (Real.rpow_pos_of_pos hR_pos _)
  refine le_trans ?_ ((ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hb_pos).ne'
    ENNReal.ofReal_ne_top).2 hcomb)
  rw [← ENNReal.ofReal_div_of_pos hb_pos]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have hexp_eq : (m : ℝ) - (p - 1 + σ * p / 2) = (2 * ((m + 1 : ℕ) : ℝ) - p * (σ + 2)) / 2 := by
    push_cast; ring
  rw [← hexp_eq, Real.rpow_sub hR_pos]; ring

/-! ### Main two-sided capacity bounds and Examples 1, 3, 6 -/

/-- Two-sided `(L, p)`-capacity estimate for `weightCoeff σ` on concentric condensers
`(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n)` with `n ≥ 2`, `p > 1`, and
`R > 1`. -/
theorem eCondenserCap_weightCoeff_concentric_bounds {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    {p : ℝ} (hp : 1 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : ℝ, 1 < R →
      ENNReal.ofReal (C₁ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) ≤
        eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ∧
      eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal (C₂ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C₁, hC₁, hlo⟩ := eCondenserCap_weightCoeff_concentric_lower hn σ hp
  obtain ⟨C₂, hC₂, hhi⟩ :=
    eCondenserCap_weightCoeff_concentric_upper (n := n) σ (zero_lt_one.trans hp)
  exact ⟨C₁, C₂, hC₁, hC₂, fun R hR ↦ ⟨hlo R hR, hhi R hR⟩⟩

/-- Two-sided `(L, p)`-capacity estimate for `weightCoeff σ` on the outer concentric condenser
`(\overline{B}_R, \mathbb{R}^n \setminus B_{2R}; \mathbb{R}^n)` with `n ≥ 2`, `p > 1`, and
`R > 1`. -/
theorem eCondenserCap_weightCoeff_double_concentric_bounds {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    {p : ℝ} (hp : 1 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : ℝ, 1 < R →
      ENNReal.ofReal (C₁ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) ≤
        eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) R) (ball (0 : E n) (2 * R))ᶜ ∧
      eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) R) (ball (0 : E n) (2 * R))ᶜ ≤
        ENNReal.ofReal (C₂ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) := by
  obtain ⟨C₁', C₂', hC₁', hC₂', hbounds⟩ := eCondenserCap_weightCoeff_concentric_bounds hn σ hp
  let e : ℝ := (2 * (n : ℝ) - p * (σ + 2)) / 2
  refine ⟨C₁' * (2 : ℝ) ^ e, C₂' * (2 : ℝ) ^ e,
    mul_pos hC₁' (Real.rpow_pos_of_pos two_pos e),
    mul_pos hC₂' (Real.rpow_pos_of_pos two_pos e), fun R hR ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbounds (2 * R) (by linarith)
  rw [show (2 * R) / 2 = R by ring,
    Real.mul_rpow zero_le_two (zero_lt_one.trans hR).le, ← mul_assoc] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma le_ofReal_const_of_rpow_nonpos {f : ℝ → ℝ≥0∞} {C e : ℝ}
    (hC : 0 < C) (he : e ≤ 0)
    (hup : ∀ R : ℝ, 1 < R → f R ≤ ENNReal.ofReal (C * R ^ e)) :
    ∀ R : ℝ, 1 < R → f R ≤ ENNReal.ofReal C := fun R hR ↦
  (hup R hR).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC.le
    (Real.rpow_le_one_of_one_le_of_nonpos hR.le he)))

private lemma tendsto_ennreal_and_toReal_of_bounds {f : ℝ → ℝ≥0∞} {C₁ C₂ e : ℝ}
    (hC₁ : 0 < C₁) (he : 0 < e)
    (hlo : ∀ R : ℝ, 1 < R → ENNReal.ofReal (C₁ * R ^ e) ≤ f R)
    (hup : ∀ R : ℝ, 1 < R → f R ≤ ENNReal.ofReal (C₂ * R ^ e)) :
    Filter.Tendsto f Filter.atTop (𝓝 ⊤) ∧
      Filter.Tendsto (fun R : ℝ ↦ (f R).toReal) Filter.atTop Filter.atTop := by
  have hreal_top : Filter.Tendsto (fun R : ℝ ↦ C₁ * R ^ e) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).const_mul_atTop hC₁
  refine ⟨tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp hreal_top) ?_,
    tendsto_atTop_mono' Filter.atTop ?_ hreal_top⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR; exact hlo R hR
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hfin : f R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup R hR)
    have hmono := ENNReal.toReal_mono hfin (hlo R hR)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hC₁.le
      (Real.rpow_nonneg (zero_lt_one.trans hR).le e))] at hmono

private lemma rpow_concentric_bounds {f : ℝ → ℝ≥0∞} {a b e r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hbd : ∀ R : ℝ, 1 < R → ENNReal.ofReal (a * R ^ e) ≤ f R ∧ f R ≤ ENNReal.ofReal (b * R ^ e)) :
    ∃ a' b' : ℝ, 0 < a' ∧ 0 < b' ∧ ∀ R : ℝ, 1 < R →
      ENNReal.ofReal (a' * R ^ (e * r)) ≤ (f R) ^ r ∧
      (f R) ^ r ≤ ENNReal.ofReal (b' * R ^ (e * r)) := by
  refine ⟨a ^ r, b ^ r, Real.rpow_pos_of_pos ha _, Real.rpow_pos_of_pos hb _, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans hR
  obtain ⟨hlo, hhi⟩ := hbd R hR
  rw [Real.rpow_mul hR_pos.le, ← Real.mul_rpow ha.le (Real.rpow_nonneg hR_pos.le e),
    ← Real.mul_rpow hb.le (Real.rpow_nonneg hR_pos.le e),
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hR_pos.le e)) hr.le,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hb.le (Real.rpow_nonneg hR_pos.le e)) hr.le]
  exact ⟨ENNReal.rpow_le_rpow hlo hr.le, ENNReal.rpow_le_rpow hhi hr.le⟩

/-- **Example 1** (`\label{(17),(18)}`): for `n ≥ 2` and `σ : ℝ`, the `(L, 2)`-capacity of
`(\overline{B}_{R/2}, \mathbb{R}^n \setminus B_R; \mathbb{R}^n)` for `weightCoeff σ` obeys the
two-sided bound `C₁ R^{n - σ - 2} ≤ cap_{L,2} ≤ C₂ R^{n - σ - 2}` for all `R > 1`. Consequently,
it is bounded above for `σ ≥ n - 2` and diverges to `+∞` as `R → ∞` for `σ < n - 2`. -/
theorem example_1 {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ R : ℝ, 1 < R →
      ENNReal.ofReal (C₁ * R ^ ((n : ℝ) - σ - 2)) ≤
        eCondenserCap (weightCoeff σ) 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ∧
      eCondenserCap (weightCoeff σ) 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal (C₂ * R ^ ((n : ℝ) - σ - 2))) ∧
    ((n : ℝ) - 2 ≤ σ → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 < R →
      eCondenserCap (weightCoeff σ) 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
        ENNReal.ofReal C) ∧
    (σ < (n : ℝ) - 2 →
      Filter.Tendsto (fun R : ℝ ↦
        eCondenserCap (weightCoeff σ) 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
        Filter.atTop (𝓝 ⊤) ∧
      Filter.Tendsto (fun R : ℝ ↦
        condenserCap (weightCoeff σ) 2 (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
        Filter.atTop Filter.atTop) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbounds⟩ :=
    eCondenserCap_weightCoeff_concentric_bounds hn σ one_lt_two
  rw [show (2 * (n : ℝ) - 2 * (σ + 2)) / 2 = (n : ℝ) - σ - 2 by ring] at hbounds
  refine ⟨⟨C₁, C₂, hC₁, hC₂, hbounds⟩,
    fun hσ ↦ ⟨C₂, hC₂, le_ofReal_const_of_rpow_nonpos hC₂ (by linarith)
      fun R hR ↦ (hbounds R hR).2⟩,
    fun hσ ↦ tendsto_ennreal_and_toReal_of_bounds hC₁ (by linarith)
      (fun R hR ↦ (hbounds R hR).1) (fun R hR ↦ (hbounds R hR).2)⟩

/-- **Example 3** (`\label{(22),(23)}`): sharp two-sided `(L, p)`-capacity bounds and critical
asymptotics for `weightCoeff σ` (`n ≥ 2`), showing sharpness of Propositions 4 and 5. -/
theorem example_3 {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    (∀ {p : ℝ}, 1 < p →
      (∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ R : ℝ, 1 < R →
        ENNReal.ofReal (C₃ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2)) ≤
          eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ∧
        eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
          ENNReal.ofReal (C₄ * R ^ ((2 * (n : ℝ) - p * (σ + 2)) / 2))) ∧
      (-2 < σ → σ < (n : ℝ) - 2 →
        (2 * (n : ℝ) / (σ + 2) ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 < R →
          eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
            ENNReal.ofReal C) ∧
        (p < 2 * (n : ℝ) / (σ + 2) →
          Filter.Tendsto (fun R : ℝ ↦
            eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
            Filter.atTop (𝓝 ⊤) ∧
          Filter.Tendsto (fun R : ℝ ↦
            condenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
            Filter.atTop Filter.atTop))) ∧
    (∀ {q ν : ℝ}, 1 < q → 0 < ν → ν < 1 → ν < q - 1 →
      let p := 2 * (q - ν) / (q - 1)
      (∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ R : ℝ, 1 < R →
        ENNReal.ofReal
          (C₃ * R ^ ((((n : ℝ) - σ - 2) * q - ((n : ℝ) - ν * (σ + 2))) / (q - 1))) ≤
          eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ∧
        eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
          ENNReal.ofReal
            (C₄ * R ^ ((((n : ℝ) - σ - 2) * q - ((n : ℝ) - ν * (σ + 2))) / (q - 1)))) ∧
      (-2 < σ → σ < (n : ℝ) - 2 →
        (q ≤ ((n : ℝ) - ν * (σ + 2)) / ((n : ℝ) - σ - 2) →
          ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 < R →
            eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ ≤
              ENNReal.ofReal C) ∧
        ((n : ℝ) / ((n : ℝ) - σ - 2) ≤ q →
          Filter.Tendsto (fun R : ℝ ↦
            eCondenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
            Filter.atTop (𝓝 ⊤) ∧
          Filter.Tendsto (fun R : ℝ ↦
            condenserCap (weightCoeff σ) p (closedBall (0 : E n) (R / 2)) (ball (0 : E n) R)ᶜ)
            Filter.atTop Filter.atTop))) := by
  refine ⟨fun {p} hp ↦ ?_, fun {q ν} hq hν_pos _ _ ↦ ?_⟩
  · obtain ⟨C₃, C₄, hC₃, hC₄, hbounds⟩ := eCondenserCap_weightCoeff_concentric_bounds hn σ hp
    refine ⟨⟨C₃, C₄, hC₃, hC₄, hbounds⟩, fun hσ_lo _ ↦ ⟨fun hp_ge ↦ ?_, fun hp_lt ↦ ?_⟩⟩
    · exact ⟨C₄, hC₄, le_ofReal_const_of_rpow_nonpos hC₄
        (by linarith [(div_le_iff₀ (by linarith : 0 < σ + 2)).1 hp_ge])
        fun R hR ↦ (hbounds R hR).2⟩
    · exact tendsto_ennreal_and_toReal_of_bounds hC₃
        (by linarith [(lt_div_iff₀ (by linarith : 0 < σ + 2)).1 hp_lt])
        (fun R hR ↦ (hbounds R hR).1) (fun R hR ↦ (hbounds R hR).2)
  · intro p
    have hq1 : 0 < q - 1 := sub_pos.2 hq
    have hp : 1 < p := by dsimp only [p]; rw [one_lt_div hq1]; linarith
    obtain ⟨C₃, C₄, hC₃, hC₄, hbounds⟩ := eCondenserCap_weightCoeff_concentric_bounds hn σ hp
    have hexp : (2 * (n : ℝ) - p * (σ + 2)) / 2 =
        (((n : ℝ) - σ - 2) * q - ((n : ℝ) - ν * (σ + 2))) / (q - 1) := by
      dsimp only [p]; field_simp [hq1.ne']; ring
    rw [hexp] at hbounds
    refine ⟨⟨C₃, C₄, hC₃, hC₄, hbounds⟩, fun hσ_lo hσ_hi ↦ ⟨fun hq_le ↦ ?_, fun hq_ge ↦ ?_⟩⟩
    · exact ⟨C₄, hC₄, le_ofReal_const_of_rpow_nonpos hC₄
        (div_nonpos_of_nonpos_of_nonneg
          (by linarith [(le_div_iff₀ (by linarith : 0 < (n : ℝ) - σ - 2)).1 hq_le]) hq1.le)
        fun R hR ↦ (hbounds R hR).2⟩
    · have hmul := (div_le_iff₀ (by linarith : 0 < (n : ℝ) - σ - 2)).1 hq_ge
      have hnum : 0 < ((n : ℝ) - σ - 2) * q - ((n : ℝ) - ν * (σ + 2)) := by
        nlinarith [mul_pos hν_pos (by linarith : 0 < σ + 2)]
      exact tendsto_ennreal_and_toReal_of_bounds hC₃ (div_pos hnum hq1)
        (fun R hR ↦ (hbounds R hR).1) (fun R hR ↦ (hbounds R hR).2)

private lemma condenserCapProduct_weightCoeff_bounds {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) :
    ∃ C₉ C₁₀ : ℝ, 0 < C₉ ∧ 0 < C₁₀ ∧ ∀ R : ℝ, 1 < R →
      ENNReal.ofReal (C₉ * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4) *
          R ^ ((2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂))) ≤
        condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ∧
      condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤
        ENNReal.ofReal (C₁₀ * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4) *
          R ^ ((2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂))) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hb_dbl₁⟩ :=
    eCondenserCap_weightCoeff_double_concentric_bounds hn σ hp₁
  obtain ⟨D₁, D₂, hD₁, hD₂, hb_half₂⟩ := eCondenserCap_weightCoeff_concentric_bounds hn σ hp₂
  obtain ⟨F₁, F₂, hF₁, hF₂, h_dbl_p₁⟩ :=
    rpow_concentric_bounds hB₁ hB₂ (by positivity : (0 : ℝ) < 1 / 2) hb_dbl₁
  obtain ⟨G₁, G₂, hG₁, hG₂, h_half_p₂⟩ :=
    rpow_concentric_bounds hD₁ hD₂ (one_div_pos.2 (zero_lt_one.trans hp₂)) hb_half₂
  rw [show ((2 * (n : ℝ) - p₁ * (σ + 2)) / 2) * (1 / 2) =
    (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 by ring] at h_dbl_p₁
  rw [show ((2 * (n : ℝ) - p₂ * (σ + 2)) / 2) * (1 / p₂) =
    (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) by ring] at h_half_p₂
  refine ⟨F₁ * G₁, F₂ * G₂, mul_pos hF₁ hG₁, mul_pos hF₂ hG₂, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans hR
  obtain ⟨hlo₁, hhi₁⟩ := h_dbl_p₁ R hR
  obtain ⟨hlo₂, hhi₂⟩ := h_half_p₂ R hR
  rw [condenserCapProduct_def]
  exact ⟨(le_of_eq (congrArg ENNReal.ofReal (by ring))).trans
      ((ENNReal.ofReal_mul (mul_nonneg hF₁.le (Real.rpow_nonneg hR_pos.le _))).symm ▸
        mul_le_mul' hlo₁ hlo₂),
    (mul_le_mul' hhi₁ hhi₂).trans_eq
      ((ENNReal.ofReal_mul (mul_nonneg hF₂.le (Real.rpow_nonneg hR_pos.le _))).symm.trans
        (congrArg ENNReal.ofReal (by ring)))⟩

/-- **Example 6** (`\label{(28)}`--`\label{(32)}`): sharp two-sided bounds for the capacity
product `\mathfrak{C}_{L,p_1,p_2}(R)` associated with `weightCoeff σ` (`n ≥ 2`), showing
sharpness of Propositions 6 and 7. -/
theorem example_6 {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    (∀ {p₁ p₂ : ℝ}, 1 < p₁ → 1 < p₂ →
      (∃ C₅ C₆ : ℝ, 0 < C₅ ∧ 0 < C₆ ∧ ∀ R : ℝ, 1 < R →
        ENNReal.ofReal (C₅ * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4)) ≤
          (eCondenserCap (weightCoeff σ) p₁ (closedBall (0 : E n) (R / 2))
            (ball (0 : E n) R)ᶜ) ^ (1 / 2 : ℝ) ∧
        (eCondenserCap (weightCoeff σ) p₁ (closedBall (0 : E n) (R / 2))
            (ball (0 : E n) R)ᶜ) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C₆ * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4))) ∧
      (∃ C₇ C₈ : ℝ, 0 < C₇ ∧ 0 < C₈ ∧ ∀ R : ℝ, 1 < R →
        ENNReal.ofReal (C₇ * R ^ ((2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂))) ≤
          (eCondenserCap (weightCoeff σ) p₂ (closedBall (0 : E n) R)
            (ball (0 : E n) (2 * R))ᶜ) ^ (1 / p₂) ∧
        (eCondenserCap (weightCoeff σ) p₂ (closedBall (0 : E n) R)
            (ball (0 : E n) (2 * R))ᶜ) ^ (1 / p₂) ≤
          ENNReal.ofReal (C₈ * R ^ ((2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂)))) ∧
      (∃ C₉ C₁₀ : ℝ, 0 < C₉ ∧ 0 < C₁₀ ∧ ∀ R : ℝ, 1 < R →
        ENNReal.ofReal (C₉ * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4) *
            R ^ ((2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂))) ≤
          condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ∧
        condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤
          ENNReal.ofReal (C₁₀ * R ^ ((2 * (n : ℝ) - p₁ * (σ + 2)) / 4) *
            R ^ ((2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂))))) ∧
    (∀ {ν p₁ p₂ : ℝ}, -2 < σ → σ < (n : ℝ) - 2 → 0 < ν → ν < 1 →
      ν < (σ + 2) / ((n : ℝ) - σ - 2) →
      2 * ((n : ℝ) - ν * ((n : ℝ) - σ - 2)) / (σ + 2) ≤ p₁ →
      2 * (n : ℝ) / (σ + 2 - ν * ((n : ℝ) - σ - 2)) ≤ p₂ →
      ∃ C₁₁ : ℝ, 0 < C₁₁ ∧ ∀ R : ℝ, 1 < R →
        condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤ ENNReal.ofReal C₁₁) ∧
    (∀ {q ν : ℝ}, 1 < q → 0 < ν → ν < 1 → ν < q - 1 →
      let p₁ := 2 * (q - ν) / (q - 1)
      let p₂ := 2 * q / (q - 1 - ν)
      let e := (2 * q - 1 - ν) * (q * ((n : ℝ) - σ - 2) - n) / (2 * q * (q - 1))
      (∃ C₁₂ C₁₃ : ℝ, 0 < C₁₂ ∧ 0 < C₁₃ ∧ ∀ R : ℝ, 1 < R →
        ENNReal.ofReal (C₁₂ * R ^ e) ≤ condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ∧
        condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤ ENNReal.ofReal (C₁₃ * R ^ e)) ∧
      (-2 < σ → σ < (n : ℝ) - 2 →
        (q ≤ (n : ℝ) / ((n : ℝ) - σ - 2) → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 < R →
          condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤ ENNReal.ofReal C) ∧
        ((n : ℝ) / ((n : ℝ) - σ - 2) < q →
          Filter.Tendsto (condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂)
            Filter.atTop (𝓝 ⊤) ∧
          Filter.Tendsto (realCondenserCapProduct (weightCoeff (n := n) σ) p₁ p₂)
            Filter.atTop Filter.atTop)) ∧
      ((n : ℝ) - 2 ≤ σ → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 < R →
        condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤ ENNReal.ofReal C)) := by
  refine ⟨fun {p₁ p₂} hp₁ hp₂ ↦ ?_, fun {ν p₁ p₂} hσ_lo hσ_hi _ _ hν_up hp₁ hp₂ ↦ ?_,
    fun {q ν} hq _ _ hν_q ↦ ?_⟩
  · obtain ⟨A₁, A₂, hA₁, hA₂, hb_half₁⟩ := eCondenserCap_weightCoeff_concentric_bounds hn σ hp₁
    obtain ⟨E₁, E₂, hE₁, hE₂, hb_dbl₂⟩ :=
      eCondenserCap_weightCoeff_double_concentric_bounds hn σ hp₂
    obtain ⟨C₅, C₆, hC₅, hC₆, h28⟩ :=
      rpow_concentric_bounds hA₁ hA₂ (by positivity : (0 : ℝ) < 1 / 2) hb_half₁
    obtain ⟨C₇, C₈, hC₇, hC₈, h29⟩ :=
      rpow_concentric_bounds hE₁ hE₂ (one_div_pos.2 (zero_lt_one.trans hp₂)) hb_dbl₂
    rw [show ((2 * (n : ℝ) - p₁ * (σ + 2)) / 2) * (1 / 2) =
      (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 by ring] at h28
    rw [show ((2 * (n : ℝ) - p₂ * (σ + 2)) / 2) * (1 / p₂) =
      (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) by ring] at h29
    exact ⟨⟨C₅, C₆, hC₅, hC₆, h28⟩, ⟨C₇, C₈, hC₇, hC₈, h29⟩,
      condenserCapProduct_weightCoeff_bounds hn σ hp₁ hp₂⟩
  · have hσ2 : 0 < σ + 2 := by linarith
    have hν_mul : ν * ((n : ℝ) - σ - 2) < σ + 2 := (lt_div_iff₀ (by linarith)).1 hν_up
    have hden₂ : 0 < σ + 2 - ν * ((n : ℝ) - σ - 2) := by linarith
    have hp₁_gt2 : 2 < p₁ := ((lt_div_iff₀ hσ2).2 (by nlinarith)).trans_le hp₁
    have hp₂_gt2 : 2 < p₂ := ((lt_div_iff₀ hden₂).2 (by nlinarith)).trans_le hp₂
    obtain ⟨_, C₁₀, _, hC₁₀, h30⟩ := condenserCapProduct_weightCoeff_bounds hn σ
      (one_lt_two.trans hp₁_gt2) (one_lt_two.trans hp₂_gt2)
    have h1 : 2 * ((n : ℝ) - ν * ((n : ℝ) - σ - 2)) ≤ p₁ * (σ + 2) := (div_le_iff₀ hσ2).1 hp₁
    have h2 : 2 * (n : ℝ) ≤ p₂ * (σ + 2 - ν * ((n : ℝ) - σ - 2)) := (div_le_iff₀ hden₂).1 hp₂
    have hb' : (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) ≤ -(ν * ((n : ℝ) - σ - 2) / 2) := by
      rw [div_le_iff₀ (by positivity)]
      calc 2 * (n : ℝ) - p₂ * (σ + 2) ≤ -p₂ * (ν * ((n : ℝ) - σ - 2)) := by linarith
        _ = -(ν * ((n : ℝ) - σ - 2) / 2) * (2 * p₂) := by ring
    refine ⟨C₁₀, hC₁₀, fun R hR ↦ (h30 R hR).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans hR)]
    exact mul_le_of_le_one_right hC₁₀.le
      (Real.rpow_le_one_of_one_le_of_nonpos hR.le (by linarith))
  · intro p₁ p₂ e
    have hq1 : 0 < q - 1 := sub_pos.2 hq
    have hq1ν : 0 < q - 1 - ν := sub_pos.2 hν_q
    have hq_pos : 0 < q := zero_lt_one.trans hq
    have hp₁ : 1 < p₁ := by dsimp only [p₁]; rw [one_lt_div hq1]; linarith
    have hp₂ : 1 < p₂ := by dsimp only [p₂]; rw [one_lt_div hq1ν]; linarith
    obtain ⟨C₁₂, C₁₃, hC₁₂, hC₁₃, h30⟩ := condenserCapProduct_weightCoeff_bounds hn σ hp₁ hp₂
    have hid :
        (2 * (n : ℝ) - p₁ * (σ + 2)) / 4 + (2 * (n : ℝ) - p₂ * (σ + 2)) / (2 * p₂) = e := by
      dsimp only [p₁, p₂, e]; field_simp [hq_pos.ne', hq1.ne', hq1ν.ne']; ring
    have hbounds : ∀ R : ℝ, 1 < R →
        ENNReal.ofReal (C₁₂ * R ^ e) ≤ condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ∧
        condenserCapProduct (weightCoeff (n := n) σ) p₁ p₂ R ≤
          ENNReal.ofReal (C₁₃ * R ^ e) := fun R hR ↦ by
      simpa only [mul_assoc, ← Real.rpow_add (zero_lt_one.trans hR), hid] using h30 R hR
    have hfac1 : 0 < 2 * q - 1 - ν := by linarith
    refine ⟨⟨C₁₂, C₁₃, hC₁₂, hC₁₃, hbounds⟩,
      fun _ hσ_hi ↦ ⟨fun hq_le ↦ ?_, fun hq_gt ↦ ?_⟩, fun hσ_ge ↦ ?_⟩
    · have hmul := (le_div_iff₀ (by linarith : 0 < (n : ℝ) - σ - 2)).1 hq_le
      exact ⟨C₁₃, hC₁₃, le_ofReal_const_of_rpow_nonpos hC₁₃
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac1.le (by linarith))
          (by positivity)) fun R hR ↦ (hbounds R hR).2⟩
    · have hmul := (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - σ - 2)).1 hq_gt
      exact tendsto_ennreal_and_toReal_of_bounds hC₁₂
        (div_pos (mul_pos hfac1 (by linarith)) (by positivity))
        (fun R hR ↦ (hbounds R hR).1) (fun R hR ↦ (hbounds R hR).2)
    · have h1 : q * ((n : ℝ) - σ - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq_pos.le (by linarith)
      exact ⟨C₁₃, hC₁₃, le_ofReal_const_of_rpow_nonpos hC₁₃
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac1.le (by linarith))
          (by positivity)) fun R hR ↦ (hbounds R hR).2⟩

end Papers.arxiv_2106_08866
