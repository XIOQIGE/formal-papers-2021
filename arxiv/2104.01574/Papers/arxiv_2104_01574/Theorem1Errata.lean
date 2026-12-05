module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01574.PlaneEnvelopes
public import Papers.arxiv_2104_01574.ExamplesCurves
public import Papers.arxiv_2104_01574.ExamplesSpin
public import Papers.arxiv_2104_01574.ExamplesSpinCusp

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Counterexamples for Section 2.3 and Section 4 statements

This module formalizes six concrete `C^∞` counterexamples on canonical Euclidean, sphere, and
cotangent-bundle carriers verifying the exact scope hypotheses and coordinate formulas in
Section 2.3 (Theorem 1 (3)) and Section 4 (Examples 4.1 (1), 4.1 (4), 4.2 (1)–(2)) of Takashi
Nishimura's paper *Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity
2022), in Lean with standard Lean axioms.

## Main declarations

* `theorem1_part3_e1_not_implies_e2`: smooth planar line family on `ℝ` creating a pointwise
  `E₁`-envelope everywhere (whose `E₁`-envelope `|t|` fails to be `C^∞` at `0`) while neither
  creating an `E₂`-envelope nor being creative.
* `theorem1_part3_e2_not_implies_e1`: smooth planar line family on `ℝ` which is creative and
  creates an `E₂`-envelope while failing to create a pointwise `E₁`-envelope at `0`, where `ν` is
  neither regular nor locally constant.
* `example4_2_2_planar_circle_counterexample`: planar unit circle in `ℝ³` (smooth, unit-speed,
  positive curvature `κ = 1`, vanishing torsion `τ = 0`) witnessing that without nonvanishing /
  dense torsion the osculating-plane envelope classification, trivial `(b, n)` PDE uniqueness, and
  `(b, t)` PDE solution family fail for the constant envelope `g = 0`.
* `example4_2_1_flat_interval_alpha_counterexample`: smooth unit-speed plane curve flat on `(-1, 1)`
  with `κ(2) > 0` and `⟪r(2), t(2)⟫ > 0`, showing that on non-dense curvature examples the vanishing
  condition off `(a, b)` applies to the tangential perturbation `β = α - ⟪r, t⟫` rather than `α`.
* `example4_1_1_discriminant_e1_counterexample`: in Example 4.1 (1) with `θ₀ = 0`, `α = id`, and
  `β = 0`, `E₁ = D = {X | X 1 = 0}` holds unconditionally while `Set.range f = {0} ≠ D` and `β` is
  not surjective.
* `example4_1_4_printed_coordinate_counterexample`: in Example 4.1 (4) with `θ₀ = 0`, the printed
  fiber coordinate `∓ 30 t^2 (2t^2 + 5t^8) / (4 + 25t^6)^(3/2)` (`dγ̃/dt` rather than the `dΘ`
  coordinate) fails `IsCreator`, `TauCeti.IsHorizontalMap`, and `IsEnvelope` for both signs.

## Source correspondence

* Unqualified `(E₁) ⇒ (E₂)` and `(E₂) ⇒ (E₁)` claims (`\label{theorem1}` (3),
  `\label{proof_1(3)}`): Section 1 and Section 2.3.
* Uniform spin discriminant comparison (`\label{example1}` (1)) and printed `θ₀ = 0` fiber
  coordinate (`\label{example1}` (4)): Section 4, Example 4.1 (1) and (4).
* Flat-interval perturbation off `(a, b)` (`\label{example0}` (1)): Section 4, Example 4.2 (1).
* Osculating-plane envelope classification and coupled `(b, n)` and `(b, t)` PDE systems
  (`\label{example0}` (2)): Section 4, Example 4.2 (2).

## Formalization notes

* In Theorem 1 (3), `(E₁) ⇒ (E₂)` requires `C^∞` smoothness of the pointwise `E₁`-envelope
  (`theorem1_part3_e1_not_implies_e2`), and `(E₂) ⇒ (E₁)` requires `ν` to be regular or locally
  constant (`theorem1_part3_e2_not_implies_e1`).
* In Example 4.1 (1), for `θ₀ ∈ πℤ`, `E₁ = D` holds unconditionally rather than depending on
  surjectivity of `β` (`example4_1_1_discriminant_e1_counterexample`).
* In Example 4.1 (4), the displayed `θ₀ = 0` formulas print `dγ̃/dt` rather than the `dΘ` fiber
  coordinate `∓ (2t^2 + 5t^8) / √(4 + 25t^6)` (`example4_1_4_printed_coordinate_counterexample`).
* In Example 4.2 (1), when `{s | κ(s) ≠ 0}` is not dense and `κ = 0` on `(a, b)`, the vanishing
  condition outside `(a, b)` applies to the perturbation `β = α - ⟪r, t⟫` rather than to `α`
  (`example4_2_1_flat_interval_alpha_counterexample`).
* In Example 4.2 (2), the universal classification of osculating-plane envelopes and the uniqueness
  / characterization of solutions to the `(b, n)` and `(b, t)` PDE systems require nonvanishing (or
  dense nonvanishing) torsion `τ` (`example4_2_2_planar_circle_counterexample`).
-/

public section

open Filter Manifold Metric Polynomial Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Shared coordinate and trigonometric helpers -/

section Helpers

private def toEuc1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ r

private lemma toEuc1_apply (r : ℝ) : toEuc1 r 0 = r := rfl

private lemma unitTangent1_zero : unitTangent1 0 = 1 := rfl

private lemma contDiff_coord0 (k : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k + 1)) ↦ p 0) :=
  (EuclideanSpace.proj (0 : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).contDiff

private lemma contMDiff_coord0 (k : ℕ) :
    ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin (k + 1)) ↦ p 0) :=
  (contDiff_coord0 k).contMDiff

private lemma contDiff_toEuc1 : ContDiff ℝ ∞ toEuc1 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (1 : ℝ →L[ℝ] ℝ).smulRight unitTangent1
  have hL : toEuc1 = L := by ext r i; fin_cases i; simp [toEuc1, L, unitTangent1_zero]
  rw [hL]
  exact L.contDiff

private lemma hasDerivAt_comp_toEuc1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : EuclideanSpace ℝ (Fin 1) → F} (hξ : ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ ξ) (r : ℝ) :
    HasDerivAt (fun s ↦ ξ (toEuc1 s)) (mvfderiv (𝓡 1) ξ (toEuc1 r) unitTangent1) r := by
  have hdiff : DifferentiableAt ℝ ξ (toEuc1 r) :=
    mdifferentiableAt_iff_differentiableAt.mp ((hξ (toEuc1 r)).mdifferentiableAt (by simp))
  have hto : HasDerivAt toEuc1 unitTangent1 r := by
    rw [show toEuc1 = fun s : ℝ ↦ s • unitTangent1 by
      ext s i; fin_cases i; simp [toEuc1, unitTangent1_zero]]
    simpa using (hasDerivAt_id r).smul_const unitTangent1
  refine (hdiff.hasFDerivAt.comp_hasDerivAt r hto).congr_deriv ?_
  rw [mvfderiv_eq_fderiv]; rfl

private lemma deriv_comp_toEuc1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : EuclideanSpace ℝ (Fin 1) → F} (hξ : ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ ξ) (r : ℝ) :
    deriv (fun s ↦ ξ (toEuc1 s)) r = mvfderiv (𝓡 1) ξ (toEuc1 r) unitTangent1 :=
  (hasDerivAt_comp_toEuc1 hξ r).deriv

private lemma tendsto_coord0_nhdsNE (t₀ : EuclideanSpace ℝ (Fin 1)) :
    Filter.Tendsto (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) (𝓝[≠] t₀) (𝓝[≠] (t₀ 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨((contDiff_coord0 0).continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht h0
  exact ht (by ext i; fin_cases i; exact h0)

private lemma sin_ne_zero_of_ne_zero_of_abs_lt_pi {u : ℝ} (hu : u ≠ 0)
    (hpi : |u| < Real.pi) : Real.sin u ≠ 0 := by
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk_abs : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right
    (by simpa [abs_mul, abs_of_pos Real.pi_pos, ← hk] using hpi : |(k : ℝ)| * Real.pi < 1 * Real.pi)
    Real.pi_pos.le
  have hk_int : -1 < k ∧ k < 1 :=
    ⟨by exact_mod_cast (abs_lt.mp hk_abs).1, by exact_mod_cast (abs_lt.mp hk_abs).2⟩
  have hk0 : k = 0 := by omega
  exact hu (by rw [← hk, hk0]; simp)

private lemma inner_rotQuarter_unitVecAngle (α β : ℝ) :
    ⟪rotQuarter (unitVecAngle α : AmbientSpace 1), (unitVecAngle β : AmbientSpace 1)⟫_ℝ =
      Real.sin (β - α) := by
  have hrot : rotQuarter (unitVecAngle α : AmbientSpace 1) = -tauVecAngle α := by
    rw [tauVecAngle_eq_neg_rotQuarter, neg_neg]
  rw [hrot, inner_neg_left, inner_tauVecAngle_unitVecAngle_diff, neg_neg]

end Helpers

/-! ### Counterexample 1: `(E₁) ⇏ (E₂)` without smoothness of the `E₁`-envelope -/

section Counterexample1

private def θ_ce1 (t : ℝ) : ℝ := expNegInvGlue t - expNegInvGlue (-t)
private def γ_ce1 (t : ℝ) : ℝ := t * (expNegInvGlue t + expNegInvGlue (-t))
private def ν_ce1 (x : EuclideanSpace ℝ (Fin 1)) : UnitSphere 1 := unitVecAngle (θ_ce1 (x 0))
private def φ_ce1 (x : EuclideanSpace ℝ (Fin 1)) : AmbientSpace 1 :=
  γ_ce1 (x 0) • (ν_ce1 x : AmbientSpace 1)

private lemma contDiff_θ_ce1 : ContDiff ℝ ∞ θ_ce1 :=
  expNegInvGlue.contDiff.sub (expNegInvGlue.contDiff.comp contDiff_neg)

private lemma contDiff_γ_ce1 : ContDiff ℝ ∞ γ_ce1 :=
  contDiff_id.mul (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp contDiff_neg))

private lemma contMDiff_ν_ce1 : ContMDiff (𝓡 1) (𝓡 1) ∞ ν_ce1 :=
  contMDiff_unitVecAngle.comp (contDiff_θ_ce1.comp (contDiff_coord0 0)).contMDiff

private lemma contMDiff_φ_ce1 : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ_ce1 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  exact (contDiff_γ_ce1.comp (contDiff_coord0 0)).contMDiff.smul
    (contMDiff_coe_sphere.comp contMDiff_ν_ce1)

private lemma θ_ce1_zero : θ_ce1 0 = 0 := by simp [θ_ce1]
private lemma γ_ce1_zero : γ_ce1 0 = 0 := by simp [γ_ce1]
private lemma θ_ce1_pos_eq {t : ℝ} (ht : 0 < t) : θ_ce1 t = Real.exp (-t⁻¹) := by
  simp [θ_ce1, expNegInvGlue, not_le.mpr ht, neg_nonpos.mpr ht.le]
private lemma θ_ce1_neg_eq {t : ℝ} (ht : t < 0) : θ_ce1 t = -Real.exp t⁻¹ := by
  simp [θ_ce1, expNegInvGlue, ht.le, not_le.mpr (neg_pos.mpr ht)]
private lemma γ_ce1_pos_eq {t : ℝ} (ht : 0 < t) : γ_ce1 t = t * Real.exp (-t⁻¹) := by
  simp [γ_ce1, expNegInvGlue, not_le.mpr ht, neg_nonpos.mpr ht.le]
private lemma γ_ce1_neg_eq {t : ℝ} (ht : t < 0) : γ_ce1 t = t * Real.exp t⁻¹ := by
  simp [γ_ce1, expNegInvGlue, ht.le, not_le.mpr (neg_pos.mpr ht)]

private lemma strictMono_θ_ce1 : StrictMono θ_ce1 := by
  intro a b hab
  rcases lt_or_ge 0 a with ha_pos | ha_nonpos
  · rw [θ_ce1_pos_eq ha_pos, θ_ce1_pos_eq (ha_pos.trans hab), Real.exp_lt_exp, neg_lt_neg_iff]
    exact inv_strictAnti₀ ha_pos hab
  · rcases lt_or_ge 0 b with hb_pos | hb_nonpos
    · have ha_le : θ_ce1 a ≤ 0 := by
        rw [θ_ce1, expNegInvGlue.zero_of_nonpos ha_nonpos, zero_sub, neg_nonpos]
        exact expNegInvGlue.nonneg (-a)
      exact ha_le.trans_lt (by rw [θ_ce1_pos_eq hb_pos]; exact Real.exp_pos _)
    · have ha_neg : a < 0 := hab.trans_le hb_nonpos
      rcases eq_or_lt_of_le hb_nonpos with rfl | hb_neg
      · rw [θ_ce1_zero, θ_ce1_neg_eq ha_neg, neg_lt_zero]; exact Real.exp_pos _
      · rw [θ_ce1_neg_eq ha_neg, θ_ce1_neg_eq hb_neg, neg_lt_neg_iff, Real.exp_lt_exp]
        exact (inv_lt_inv_of_neg hb_neg ha_neg).mpr hab

private lemma abs_θ_ce1_lt_one (t : ℝ) : |θ_ce1 t| < 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [θ_ce1_neg_eq ht, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (inv_lt_zero.mpr ht)
  · simp [θ_ce1_zero]
  · rw [θ_ce1_pos_eq ht, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr ht))

private lemma γ_ce1_div_θ_ce1 {t : ℝ} (ht : t ≠ 0) : γ_ce1 t / θ_ce1 t = |t| := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · rw [γ_ce1_neg_eq ht_neg, θ_ce1_neg_eq ht_neg, div_neg,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne', abs_of_neg ht_neg]
  · rw [γ_ce1_pos_eq ht_pos, θ_ce1_pos_eq ht_pos,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne', abs_of_pos ht_pos]

private lemma hasDerivAt_θ_ce1_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt θ_ce1 ((t ^ 2)⁻¹ * (expNegInvGlue t + expNegInvGlue (-t))) t := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hev : θ_ce1 =ᶠ[𝓝 t] fun s ↦ -Real.exp s⁻¹ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht_neg) fun _ hs ↦ θ_ce1_neg_eq hs
    refine (((hasDerivAt_inv ht_neg.ne).exp.neg).congr_deriv ?_).congr_of_eventuallyEq hev
    simp [expNegInvGlue, ht_neg.le, not_le.mpr (neg_pos.mpr ht_neg)]; ring
  · have hev : θ_ce1 =ᶠ[𝓝 t] fun s ↦ Real.exp (-s⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun _ hs ↦ θ_ce1_pos_eq hs
    refine (((hasDerivAt_inv ht_pos.ne').neg.exp).congr_deriv ?_).congr_of_eventuallyEq hev
    simp [expNegInvGlue, not_le.mpr ht_pos, neg_nonpos.mpr ht_pos.le]; ring

private lemma deriv_θ_ce1_pos {t : ℝ} (ht : t ≠ 0) : 0 < deriv θ_ce1 t := by
  rw [(hasDerivAt_θ_ce1_ne_zero ht).deriv]
  refine mul_pos (inv_pos.mpr (sq_pos_of_ne_zero ht)) ?_
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg t)
      (expNegInvGlue.pos_of_pos (neg_pos.mpr ht_neg))
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos ht_pos) (expNegInvGlue.nonneg (-t))

private lemma hasDerivAt_γ_ce1_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt γ_ce1 ((1 + |t|⁻¹) * (expNegInvGlue t + expNegInvGlue (-t))) t := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hev : γ_ce1 =ᶠ[𝓝 t] fun s ↦ s * Real.exp s⁻¹ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht_neg) fun _ hs ↦ γ_ce1_neg_eq hs
    refine (((hasDerivAt_id' t).mul (hasDerivAt_inv ht_neg.ne).exp).congr_deriv
      ?_).congr_of_eventuallyEq hev
    simp only [expNegInvGlue, ht_neg.le, ↓reduceIte, not_le.mpr (neg_pos.mpr ht_neg), inv_neg,
      neg_neg, zero_add, abs_of_neg ht_neg]
    field_simp
  · have hev : γ_ce1 =ᶠ[𝓝 t] fun s ↦ s * Real.exp (-s⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun _ hs ↦ γ_ce1_pos_eq hs
    refine (((hasDerivAt_id' t).mul (hasDerivAt_inv ht_pos.ne').neg.exp).congr_deriv
      ?_).congr_of_eventuallyEq hev
    simp only [expNegInvGlue, not_le.mpr ht_pos, ↓reduceIte, neg_nonpos.mpr ht_pos.le, add_zero,
      abs_of_pos ht_pos, Pi.neg_apply]
    field_simp

private lemma deriv_γ_ce1_eq_mul_deriv_θ_ce1 {t : ℝ} (ht : t ≠ 0) :
    deriv γ_ce1 t = (t ^ 2 + |t|) * deriv θ_ce1 t := by
  rw [(hasDerivAt_γ_ce1_ne_zero ht).deriv, (hasDerivAt_θ_ce1_ne_zero ht).deriv, ← sq_abs t]
  field_simp [abs_ne_zero.mpr ht]

private lemma createsPointwiseE1Envelope_ce1 : CreatesPointwiseE1Envelope φ_ce1 ν_ce1 := by
  rw [createsPointwiseE1Envelope_def]
  intro t₀
  let r₀ : ℝ := t₀ 0
  let q : ℝ → ℝ := fun s ↦
    (γ_ce1 s - γ_ce1 r₀ * Real.cos (θ_ce1 s - θ_ce1 r₀)) / Real.sin (θ_ce1 s - θ_ce1 r₀)
  let J : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := fun t ↦
    γ_ce1 r₀ • (unitVecAngle (θ_ce1 r₀) : AmbientSpace 1) +
      q (t 0) • rotQuarter (unitVecAngle (θ_ce1 r₀) : AmbientSpace 1)
  have hsin_ne : ∀ s : ℝ, s ≠ r₀ → Real.sin (θ_ce1 s - θ_ce1 r₀) ≠ 0 := by
    intro s hs
    have hne : θ_ce1 s - θ_ce1 r₀ ≠ 0 := sub_ne_zero.mpr (strictMono_θ_ce1.injective.ne hs)
    have hpi : |θ_ce1 s - θ_ce1 r₀| < Real.pi := by
      calc |θ_ce1 s - θ_ce1 r₀|
          ≤ |θ_ce1 s| + |θ_ce1 r₀| := abs_sub _ _
        _ < 1 + 1 := add_lt_add (abs_θ_ce1_lt_one s) (abs_θ_ce1_lt_one r₀)
        _ ≤ Real.pi := by linarith [Real.two_le_pi]
    exact sin_ne_zero_of_ne_zero_of_abs_lt_pi hne hpi
  have hJ_mem : ∀ᶠ t in 𝓝[≠] t₀,
      J t ∈ hyperplane (φ_ce1 t) (ν_ce1 t) ∩ hyperplane (φ_ce1 t₀) (ν_ce1 t₀) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hs_ne : t 0 ≠ r₀ := fun h0 ↦ ht (by ext i; fin_cases i; exact h0)
    have hsin := hsin_ne (t 0) hs_ne
    refine ⟨mem_hyperplane_iff_inner_eq.mpr ?_, mem_hyperplane_iff_inner_eq.mpr ?_⟩
    · simp only [J, φ_ce1, ν_ce1, inner_add_left, real_inner_smul_left,
        inner_unitVecAngle_unitVecAngle, inner_rotQuarter_unitVecAngle, unitSphere_inner_self,
        mul_one]
      change γ_ce1 r₀ * Real.cos (θ_ce1 (t 0) - θ_ce1 r₀) +
          q (t 0) * Real.sin (θ_ce1 (t 0) - θ_ce1 r₀) = γ_ce1 (t 0)
      dsimp only [q]; field_simp [hsin]; ring
    · simp only [J, φ_ce1, ν_ce1, r₀, inner_add_left, real_inner_smul_left,
        unitSphere_inner_self, inner_rotQuarter_self, mul_one, mul_zero, add_zero]
  have hq_lim : ∃ c₀ : ℝ, Filter.Tendsto q (𝓝[≠] r₀) (𝓝 c₀) := by
    have hθ_lim : Filter.Tendsto (fun s : ℝ ↦ θ_ce1 s - θ_ce1 r₀) (𝓝[≠] r₀) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Filter.Tendsto (fun s : ℝ ↦ θ_ce1 s - θ_ce1 r₀) (𝓝 r₀) (𝓝 0) := by
          simpa using
            (contDiff_θ_ce1.continuous.continuousAt (x := r₀)).tendsto.sub_const (θ_ce1 r₀)
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_ne_zero.mpr (strictMono_θ_ce1.injective.ne hs)
    have h_u_div_sin :
        Filter.Tendsto (fun s ↦ (θ_ce1 s - θ_ce1 r₀) / Real.sin (θ_ce1 s - θ_ce1 r₀))
          (𝓝[≠] r₀) (𝓝 1) := by
      simpa [Function.comp_def, inv_div, div_self one_ne_zero] using
        (Real.tendsto_sin_div_nhdsNE_zero.inv₀ one_ne_zero).comp hθ_lim
    rcases eq_or_ne r₀ 0 with hr₀ | hr₀
    · refine ⟨0, ?_⟩
      have h_alg : (fun s : ℝ ↦ |s| * (θ_ce1 s / Real.sin (θ_ce1 s))) =ᶠ[𝓝[≠] r₀] q := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ r₀)
        have hs0 : s ≠ 0 := hr₀ ▸ hs
        have hsin0 : Real.sin (θ_ce1 s) ≠ 0 := by simpa [hr₀, θ_ce1_zero] using hsin_ne s hs
        have hθ0 : θ_ce1 s ≠ 0 :=
          fun h ↦ hs0 (strictMono_θ_ce1.injective (h.trans θ_ce1_zero.symm))
        dsimp only [q]
        rw [hr₀, θ_ce1_zero, γ_ce1_zero, zero_mul, sub_zero, sub_zero, ← γ_ce1_div_θ_ce1 hs0]
        field_simp [hθ0, hsin0]
      have h_u_div_sin' :
          Filter.Tendsto (fun s ↦ θ_ce1 s / Real.sin (θ_ce1 s)) (𝓝[≠] r₀) (𝓝 1) := by
        simpa [hr₀, θ_ce1_zero] using h_u_div_sin
      have habs : Filter.Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] r₀) (𝓝 0) := by
        have h0 : Filter.Tendsto (fun s : ℝ ↦ |s|) (𝓝 r₀) (𝓝 |r₀|) :=
          (continuous_abs.continuousAt (x := r₀)).tendsto
        simpa [hr₀] using h0.mono_left nhdsWithin_le_nhds
      have hprod := habs.mul h_u_div_sin'
      rw [zero_mul] at hprod
      exact hprod.congr' h_alg
    · refine ⟨deriv γ_ce1 r₀ / deriv θ_ce1 r₀, ?_⟩
      have hγ_d : HasDerivAt γ_ce1 (deriv γ_ce1 r₀) r₀ :=
        ((contDiff_γ_ce1.differentiable (by simp)) r₀).hasDerivAt
      have hθ_d : HasDerivAt θ_ce1 (deriv θ_ce1 r₀) r₀ :=
        ((contDiff_θ_ce1.differentiable (by simp)) r₀).hasDerivAt
      have h_slopes : Filter.Tendsto (fun s ↦ slope γ_ce1 r₀ s / slope θ_ce1 r₀ s) (𝓝[≠] r₀)
          (𝓝 (deriv γ_ce1 r₀ / deriv θ_ce1 r₀)) :=
        hγ_d.tendsto_slope.div hθ_d.tendsto_slope (deriv_θ_ce1_pos hr₀).ne'
      have h_cos_div_u :
          Filter.Tendsto (fun s ↦ (1 - Real.cos (θ_ce1 s - θ_ce1 r₀)) / (θ_ce1 s - θ_ce1 r₀))
            (𝓝[≠] r₀) (𝓝 0) :=
        Real.tendsto_one_sub_cos_div_nhdsNE_zero.comp hθ_lim
      have h_alg : (fun s ↦ (slope γ_ce1 r₀ s / slope θ_ce1 r₀ s +
            γ_ce1 r₀ * ((1 - Real.cos (θ_ce1 s - θ_ce1 r₀)) / (θ_ce1 s - θ_ce1 r₀))) *
          ((θ_ce1 s - θ_ce1 r₀) / Real.sin (θ_ce1 s - θ_ce1 r₀))) =ᶠ[𝓝[≠] r₀] q := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ r₀)
        have hsr : s - r₀ ≠ 0 := sub_ne_zero.mpr hs
        have hu : θ_ce1 s - θ_ce1 r₀ ≠ 0 := sub_ne_zero.mpr (strictMono_θ_ce1.injective.ne hs)
        have hsin := hsin_ne s hs
        simp only [slope_def_field, q]; field_simp [hsr, hu, hsin]; ring
      have hlim := ((h_slopes.add (h_cos_div_u.const_mul (γ_ce1 r₀))).mul h_u_div_sin)
      rw [mul_zero, add_zero, mul_one] at hlim
      exact hlim.congr' h_alg
  obtain ⟨c₀, hc₀⟩ := hq_lim
  refine ⟨γ_ce1 r₀ • (unitVecAngle (θ_ce1 r₀) : AmbientSpace 1) +
      c₀ • rotQuarter (unitVecAngle (θ_ce1 r₀) : AmbientSpace 1), ?_⟩
  rw [isPointwiseE1EnvelopeAt_def]
  exact ⟨J, hJ_mem, tendsto_const_nhds.add ((hc₀.comp (tendsto_coord0_nhdsNE t₀)).smul_const _)⟩

private lemma not_createsEnvelope_ce1 : ¬ CreatesEnvelope φ_ce1 ν_ce1 := by
  rw [createsEnvelope_def]
  rintro ⟨f, hf⟩
  let g : ℝ → ℝ := fun s ↦ ⟪f (toEuc1 s), rotQuarter (ν_ce1 (toEuc1 s) : AmbientSpace 1)⟫_ℝ
  have hg_smooth : ContDiff ℝ ∞ g := by
    let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
      TauCeti.finrank_euclideanSpace_fin_succ_fact 1
    have hf_cd : ContDiff ℝ ∞ (fun s ↦ f (toEuc1 s)) :=
      (contMDiff_iff_contDiff.mp hf.smooth_f).comp contDiff_toEuc1
    have hν_cd : ContDiff ℝ ∞ (fun s ↦ (ν_ce1 (toEuc1 s) : AmbientSpace 1)) :=
      contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere.comp contMDiff_ν_ce1).comp
        contDiff_toEuc1.contMDiff)
    exact hf_cd.inner ℝ (rotQuarter.toContinuousLinearEquiv.contDiff.comp hν_cd)
  have hΘ_md : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ θ_ce1 (x 0)) :=
    (contDiff_θ_ce1.comp (contDiff_coord0 0)).contMDiff
  have hsupp_eq : (fun s ↦ supportFn φ_ce1 ν_ce1 (toEuc1 s)) = γ_ce1 := by
    funext s; simp [supportFn_apply, φ_ce1, real_inner_smul_left, toEuc1_apply]
  have hderiv_eq : ∀ s : ℝ, deriv γ_ce1 s = g s * deriv θ_ce1 s := by
    intro s
    have hfact := (fact5_2_envelope_decomp_univ hΘ_md (fun _ ↦ rfl) hf
      (toEuc1 s) unitTangent1).2
    have h1 : mvfderiv (𝓡 1) (supportFn φ_ce1 ν_ce1) (toEuc1 s) unitTangent1 = deriv γ_ce1 s := by
      rw [← deriv_comp_toEuc1 (contMDiff_supportFn contMDiff_φ_ce1 contMDiff_ν_ce1) s, hsupp_eq]
    have h2 : mvfderiv (𝓡 1) (fun x : EuclideanSpace ℝ (Fin 1) ↦ θ_ce1 (x 0))
        (toEuc1 s) unitTangent1 = deriv θ_ce1 s := by
      rw [← deriv_comp_toEuc1 hΘ_md s]; rfl
    have h3 : -⟪f (toEuc1 s), tauVecAngle (θ_ce1 (toEuc1 s 0))⟫_ℝ = g s := by
      rw [tauVecAngle_eq_neg_rotQuarter, inner_neg_right, neg_neg]; rfl
    exact h1.symm.trans (hfact.trans (by rw [h2, h3]))
  have hg_ne0 : ∀ s : ℝ, s ≠ 0 → g s = s ^ 2 + |s| := fun s hs ↦ by
    have hd := hderiv_eq s
    rw [deriv_γ_ce1_eq_mul_deriv_θ_ce1 hs] at hd
    exact (mul_right_cancel₀ (deriv_θ_ce1_pos hs).ne' hd).symm
  have hg_eq : g = fun s : ℝ ↦ s ^ 2 + |s| := Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    hg_smooth.continuous ((continuous_pow 2).add continuous_abs) hg_ne0
  have habs_eq : (abs : ℝ → ℝ) = fun s : ℝ ↦ g s - s ^ 2 := by funext s; rw [hg_eq]; ring
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    rw [habs_eq]; exact (hg_smooth.differentiable (by simp) 0).sub ((differentiableAt_id).pow 2)
  exact not_differentiableAt_abs_zero habs_diff

/-- **Counterexample 1 (`(E₁) ⇏ (E₂)` in Section 2.3 / Theorem 1 (3))**: there exist smooth
`φ, ν` on `ℝ` (`EuclideanSpace ℝ (Fin 1)`) creating a pointwise `E₁`-envelope at every point
while neither creating an `E₂`-envelope nor being creative. -/
theorem theorem1_part3_e1_not_implies_e2 :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1)
      (ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1),
      ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ ∧
      ContMDiff (𝓡 1) (𝓡 1) ∞ ν ∧
      CreatesPointwiseE1Envelope φ ν ∧
      ¬ CreatesEnvelope φ ν ∧
      ¬ IsCreative φ ν := by
  refine ⟨φ_ce1, ν_ce1, contMDiff_φ_ce1, contMDiff_ν_ce1, createsPointwiseE1Envelope_ce1,
    not_createsEnvelope_ce1, ?_⟩
  intro hcre
  exact not_createsEnvelope_ce1
    ((gauge_theorem1_n1 contMDiff_φ_ce1 contMDiff_ν_ce1).1.mpr hcre)

end Counterexample1

/-! ### Counterexample 2: `(E₂) ⇏ (E₁)` when `ν` is neither regular nor locally constant -/

section Counterexample2

private def oscGlue (p q : ℝ[X]) (t : ℝ) : ℝ :=
  (p.eval t⁻¹ * Real.sin t⁻¹ + q.eval t⁻¹ * Real.cos t⁻¹) * expNegInvGlue t

private lemma tendsto_oscGlue_zero (p q : ℝ[X]) :
    Filter.Tendsto (oscGlue p q) (𝓝 0) (𝓝 0) := by
  have hsum : Filter.Tendsto
      (fun t ↦ |p.eval t⁻¹ * expNegInvGlue t| + |q.eval t⁻¹ * expNegInvGlue t|) (𝓝 0) (𝓝 0) := by
    simpa using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).abs.add
      (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).abs
  refine squeeze_zero_norm (fun t ↦ ?_) hsum
  rw [Real.norm_eq_abs, oscGlue, add_mul]
  calc |p.eval t⁻¹ * Real.sin t⁻¹ * expNegInvGlue t + q.eval t⁻¹ * Real.cos t⁻¹ * expNegInvGlue t|
      ≤ |p.eval t⁻¹ * Real.sin t⁻¹ * expNegInvGlue t| +
        |q.eval t⁻¹ * Real.cos t⁻¹ * expNegInvGlue t| := abs_add_le _ _
    _ = |p.eval t⁻¹| * |Real.sin t⁻¹| * expNegInvGlue t +
        |q.eval t⁻¹| * |Real.cos t⁻¹| * expNegInvGlue t := by
        simp [abs_mul, abs_of_nonneg (expNegInvGlue.nonneg t)]
    _ ≤ |p.eval t⁻¹| * 1 * expNegInvGlue t + |q.eval t⁻¹| * 1 * expNegInvGlue t := by
        gcongr
        · exact expNegInvGlue.nonneg t
        · exact Real.abs_sin_le_one _
        · exact expNegInvGlue.nonneg t
        · exact Real.abs_cos_le_one _
    _ = |p.eval t⁻¹ * expNegInvGlue t| + |q.eval t⁻¹ * expNegInvGlue t| := by
        simp [abs_mul, abs_of_nonneg (expNegInvGlue.nonneg t)]

private lemma hasDerivAt_oscGlue (p q : ℝ[X]) (t : ℝ) :
    HasDerivAt (oscGlue p q)
      (oscGlue (X ^ 2 * (p + q - derivative (R := ℝ) p))
        (X ^ 2 * (q - p - derivative (R := ℝ) q)) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : oscGlue p q =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun _ hs ↦ by
        simp [oscGlue, expNegInvGlue.zero_of_nonpos hs.le]
    rw [show oscGlue (X ^ 2 * (p + q - derivative (R := ℝ) p))
        (X ^ 2 * (q - p - derivative (R := ℝ) q)) t = 0 by
      simp [oscGlue, expNegInvGlue.zero_of_nonpos ht.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : oscGlue p q 0 = 0 := by simp [oscGlue]
    rw [show oscGlue (X ^ 2 * (p + q - derivative (R := ℝ) p))
        (X ^ 2 * (q - p - derivative (R := ℝ) q)) 0 = 0 by simp [oscGlue],
      hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_oscGlue_zero (p * X) (q * X)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [slope_def_field, sub_zero, h0, sub_zero]; simp only [oscGlue, eval_mul, eval_X]
    field_simp [hs]
  · have hev : oscGlue p q =ᶠ[𝓝 t]
        fun s ↦ (p.eval s⁻¹ * Real.sin s⁻¹ + q.eval s⁻¹ * Real.cos s⁻¹) * Real.exp (-s⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ by
        simp [oscGlue, expNegInvGlue, not_le.mpr hs]
    have hlin_u := (((p.hasDerivAt t⁻¹).mul (Real.hasDerivAt_sin t⁻¹)).add
      ((q.hasDerivAt t⁻¹).mul (Real.hasDerivAt_cos t⁻¹))).mul (hasDerivAt_neg t⁻¹).exp
    refine ((hlin_u.comp t (hasDerivAt_inv ht.ne')).congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [Pi.add_apply, Pi.mul_apply, oscGlue, eval_mul, eval_pow, eval_X, eval_sub,
      eval_add, expNegInvGlue, ite_eq_right (not_le.mpr ht), inv_pow]
    ring

private lemma differentiable_oscGlue (p q : ℝ[X]) : Differentiable ℝ (oscGlue p q) := fun t ↦
  (hasDerivAt_oscGlue p q t).differentiableAt

private lemma contDiff_poly_sin_cos_expNegInvGlue (p q : ℝ[X]) :
    ContDiff ℝ ∞ (fun t ↦ (p.eval t⁻¹ * Real.sin t⁻¹ + q.eval t⁻¹ * Real.cos t⁻¹) *
      expNegInvGlue t) := by
  change ContDiff ℝ ∞ (oscGlue p q)
  refine contDiff_infty.2 fun m ↦ ?_
  induction m generalizing p q with
  | zero => exact contDiff_zero.2 (differentiable_oscGlue p q).continuous
  | succ m ihm =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨differentiable_oscGlue p q, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (oscGlue p q) = oscGlue (X ^ 2 * (p + q - derivative (R := ℝ) p))
        (X ^ 2 * (q - p - derivative (R := ℝ) q)) from
      funext fun t ↦ (hasDerivAt_oscGlue p q t).deriv]
    exact ihm _ _

private def θ_ce2 (t : ℝ) : ℝ := (1 / 2 : ℝ) * (Real.sin t⁻¹ * expNegInvGlue t)
private def ν_ce2 (x : EuclideanSpace ℝ (Fin 1)) : UnitSphere 1 := unitVecAngle (θ_ce2 (x 0))
private def g_ce2 (t : ℝ) : ℝ := Real.sin (θ_ce2 t)
private def f_ce2_real (t : ℝ) : AmbientSpace 1 :=
  WithLp.toLp 2
    ![-(∫ s in (0 : ℝ)..t, (g_ce2 s) ^ 2), ∫ s in (0 : ℝ)..t, g_ce2 s * Real.cos (θ_ce2 s)]
private def φ_ce2 (x : EuclideanSpace ℝ (Fin 1)) : AmbientSpace 1 := f_ce2_real (x 0)
private def f_ce2 : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := φ_ce2

private lemma contDiff_θ_ce2 : ContDiff ℝ ∞ θ_ce2 := by
  rw [show θ_ce2 = fun t ↦ (1 / 2 : ℝ) *
      (((1 : ℝ[X]).eval t⁻¹ * Real.sin t⁻¹ + (0 : ℝ[X]).eval t⁻¹ * Real.cos t⁻¹) *
        expNegInvGlue t) from funext fun t ↦ by simp [θ_ce2]]
  exact contDiff_const.mul (contDiff_poly_sin_cos_expNegInvGlue 1 0)

private lemma contMDiff_ν_ce2 : ContMDiff (𝓡 1) (𝓡 1) ∞ ν_ce2 :=
  contMDiff_unitVecAngle.comp (contDiff_θ_ce2.comp (contDiff_coord0 0)).contMDiff

private lemma contDiff_g_ce2 : ContDiff ℝ ∞ g_ce2 := Real.contDiff_sin.comp contDiff_θ_ce2

private lemma hasDerivAt_f_ce2_real (t : ℝ) :
    HasDerivAt f_ce2_real (g_ce2 t • rotQuarter (unitVecAngle (θ_ce2 t) : AmbientSpace 1)) t := by
  let h₁ : ℝ → ℝ := fun s ↦ (g_ce2 s) ^ 2
  let h₂ : ℝ → ℝ := fun s ↦ g_ce2 s * Real.cos (θ_ce2 s)
  have h₁c : Continuous h₁ := (contDiff_g_ce2.pow 2).continuous
  have h₂c : Continuous h₂ :=
    (contDiff_g_ce2.mul (Real.contDiff_cos.comp contDiff_θ_ce2)).continuous
  have hd₁ := (intervalIntegral.integral_hasDerivAt_right (h₁c.intervalIntegrable 0 t)
    (h₁c.stronglyMeasurableAtFilter _ _) h₁c.continuousAt).neg
  have hd₂ := intervalIntegral.integral_hasDerivAt_right (h₂c.intervalIntegrable 0 t)
    (h₂c.stronglyMeasurableAtFilter _ _) h₂c.continuousAt
  rw [show f_ce2_real = fun r ↦
      (-(∫ s in (0 : ℝ)..r, h₁ s)) • (WithLp.toLp 2 ![1, 0] : AmbientSpace 1) +
        (∫ s in (0 : ℝ)..r, h₂ s) • (WithLp.toLp 2 ![0, 1] : AmbientSpace 1) from by
    ext r i; fin_cases i <;> simp [f_ce2_real, h₁, h₂]]
  exact ((hd₁.smul_const (WithLp.toLp 2 ![1, 0] : AmbientSpace 1)).add
    (hd₂.smul_const (WithLp.toLp 2 ![0, 1] : AmbientSpace 1))).congr_deriv
    (by ext i; fin_cases i <;> simp [h₁, h₂, g_ce2, sq])

private lemma contDiff_f_ce2_real : ContDiff ℝ ∞ f_ce2_real := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_f_ce2_real t).differentiableAt, ?_⟩
  rw [show deriv f_ce2_real =
      fun t ↦ g_ce2 t • rotQuarter (unitVecAngle (θ_ce2 t) : AmbientSpace 1) from
    funext fun t ↦ (hasDerivAt_f_ce2_real t).deriv]
  exact contDiff_g_ce2.smul (rotQuarter.toContinuousLinearEquiv.contDiff.comp
    (contMDiff_iff_contDiff.mp
      (contMDiff_coe_sphere.comp (contMDiff_unitVecAngle.comp contDiff_θ_ce2.contMDiff))))

private lemma contMDiff_φ_ce2 : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ_ce2 :=
  (contDiff_f_ce2_real.comp (contDiff_coord0 0)).contMDiff

private lemma isGaussMap_ce2 : IsGaussMap f_ce2 ν_ce2 := by
  refine ⟨contMDiff_φ_ce2, contMDiff_ν_ce2, fun x v ↦ ?_⟩
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfd : HasFDerivAt f_ce2
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (g_ce2 (x 0) • rotQuarter (unitVecAngle (θ_ce2 (x 0)) : AmbientSpace 1))).comp p₀) x :=
    (hasDerivAt_f_ce2_real (x 0)).hasFDerivAt.comp x p₀.hasFDerivAt
  rw [mvfderiv_eq_fderiv, hfd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left]
  change _ * (_ * ⟪rotQuarter (ν_ce2 x : AmbientSpace 1), (ν_ce2 x : AmbientSpace 1)⟫_ℝ) = 0
  rw [inner_rotQuarter_self, mul_zero, mul_zero]

private lemma not_isPointwiseE1EnvelopeAt_ce2_zero (X₀ : AmbientSpace 1) :
    ¬ IsPointwiseE1EnvelopeAt φ_ce2 ν_ce2 0 X₀ := by
  rw [isPointwiseE1EnvelopeAt_def]
  rintro ⟨X, hX_ev, _⟩
  let tSeq : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * Real.pi)
  let sSeq : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 3 / 2) * Real.pi)
  have ht_pos (k : ℕ) : 0 < tSeq k := by dsimp only [tSeq]; positivity [Real.pi_pos]
  have hs_pos (k : ℕ) : 0 < sSeq k := by dsimp only [sSeq]; positivity [Real.pi_pos]
  have hs_lt_t (k : ℕ) : sSeq k < tSeq k :=
    one_div_lt_one_div_of_lt (by positivity [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hθ_t (k : ℕ) : θ_ce2 (tSeq k) = 0 := by
    have hinv : (tSeq k)⁻¹ = ((k + 1 : ℕ) : ℝ) * Real.pi := by simp [tSeq]
    rw [θ_ce2, hinv, Real.sin_nat_mul_pi, zero_mul, mul_zero]
  have hθ_s_ne (k : ℕ) : θ_ce2 (sSeq k) ≠ 0 := by
    have hinv : (sSeq k)⁻¹ = ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := by
      simp only [sSeq, one_div, inv_inv]; ring
    have hsin : Real.sin (sSeq k)⁻¹ = (-1 : ℝ) ^ (k + 1) := by
      rw [hinv, Real.sin_add_pi_div_two]
      simpa [Nat.cast_add, Nat.cast_one] using Real.cos_nat_mul_pi (k + 1)
    rw [θ_ce2, hsin]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (expNegInvGlue.pos_of_pos (hs_pos k)).ne')
  have hθ_s_abs (k : ℕ) : |θ_ce2 (sSeq k)| < Real.pi := by
    rw [θ_ce2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
      abs_of_nonneg (expNegInvGlue.nonneg _)]
    have hexp_le : expNegInvGlue (sSeq k) ≤ 1 := by
      rw [expNegInvGlue, ite_eq_right (not_le.mpr (hs_pos k)), Real.exp_le_one_iff, neg_nonpos]
      exact inv_nonneg.mpr (hs_pos k).le
    calc (1 / 2 : ℝ) * (|Real.sin (sSeq k)⁻¹| * expNegInvGlue (sSeq k))
        ≤ (1 / 2 : ℝ) * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.abs_sin_le_one _) hexp_le (expNegInvGlue.nonneg _) zero_le_one)
          (by norm_num)
      _ < Real.pi := by linarith [Real.two_le_pi]
  have hg_sq_pos (k : ℕ) : 0 < (g_ce2 (sSeq k)) ^ 2 :=
    sq_pos_of_ne_zero (sin_ne_zero_of_ne_zero_of_abs_lt_pi (hθ_s_ne k) (hθ_s_abs k))
  have hint_pos (k : ℕ) : 0 < ∫ s in (0 : ℝ)..tSeq k, (g_ce2 s) ^ 2 := by
    have hc : Continuous (fun s ↦ (g_ce2 s) ^ 2) := (contDiff_g_ce2.pow 2).continuous
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (ht_pos k) continuousOn_const hc.continuousOn (fun _ _ ↦ sq_nonneg _)
        ⟨sSeq k, ⟨(hs_pos k).le, (hs_lt_t k).le⟩, hg_sq_pos k⟩
  have hcoord0_neg (k : ℕ) : (f_ce2_real (tSeq k)) 0 < 0 := by
    change -(∫ s in (0 : ℝ)..tSeq k, (g_ce2 s) ^ 2) < 0; linarith [hint_pos k]
  have hdisj (k : ℕ) :
      hyperplane (φ_ce2 (toEuc1 (tSeq k))) (ν_ce2 (toEuc1 (tSeq k))) ∩
        hyperplane (φ_ce2 0) (ν_ce2 0) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro Y ⟨hYt, hY0⟩
    have hν0 : (ν_ce2 0 : AmbientSpace 1) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [ν_ce2, θ_ce2]
    have hνt : (ν_ce2 (toEuc1 (tSeq k)) : AmbientSpace 1) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp [ν_ce2, toEuc1_apply, hθ_t k]
    have h0_eq : Y 0 = 0 := by
      simpa [φ_ce2, f_ce2_real, PiLp.inner_apply, Fin.sum_univ_two, hν0] using
        mem_hyperplane_iff_inner_eq.mp hY0
    have ht_eq : Y 0 = (f_ce2_real (tSeq k)) 0 := by
      simpa [φ_ce2, toEuc1_apply, PiLp.inner_apply, Fin.sum_univ_two, hνt] using
        mem_hyperplane_iff_inner_eq.mp hYt
    linarith [hcoord0_neg k, h0_eq, ht_eq]
  have ht_lim : Filter.Tendsto (fun k : ℕ ↦ toEuc1 (tSeq k)) Filter.atTop
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k h0 ↦
      (ht_pos k).ne' (congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0)⟩
    have ht0 : Filter.Tendsto tSeq Filter.atTop (𝓝 0) := by
      have h_inv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [tSeq, one_div, mul_inv, mul_comm] using h_inv.mul_const (Real.pi⁻¹)
    have h0 : toEuc1 0 = 0 := by ext i; fin_cases i; rfl
    simpa [h0, Function.comp_def] using
      (contDiff_toEuc1.continuous.continuousAt (x := 0)).tendsto.comp ht0
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht_lim.eventually hX_ev)
  simpa [hdisj K] using hK K le_rfl

/-- **Counterexample 2 (`(E₂) ⇏ (E₁)` in Section 2.3 / Theorem 1 (3))**: there exist smooth
`φ, ν, f` on `ℝ` (`EuclideanSpace ℝ (Fin 1)`) such that `ν` is a Gauss map of `f`, `f` is an
`E₂`-envelope of `(φ, ν)` (so `(φ, ν)` is creative and creates an envelope), yet no pointwise
`E₁`-envelope exists at `0`. -/
theorem theorem1_part3_e2_not_implies_e1 :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1)
      (ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1)
      (f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1),
      ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ ∧
      ContMDiff (𝓡 1) (𝓡 1) ∞ ν ∧
      IsGaussMap f ν ∧
      IsEnvelope φ ν f ∧
      CreatesEnvelope φ ν ∧
      IsCreative φ ν ∧
      (∀ X₀ : AmbientSpace 1, ¬ IsPointwiseE1EnvelopeAt φ ν 0 X₀) ∧
      ¬ CreatesPointwiseE1Envelope φ ν := by
  have henv : IsEnvelope φ_ce2 ν_ce2 f_ce2 := isEnvelope_self_iff_isGaussMap.mpr isGaussMap_ce2
  have hcre_env : CreatesEnvelope φ_ce2 ν_ce2 := createsEnvelope_def.mpr ⟨f_ce2, henv⟩
  have hcre : IsCreative φ_ce2 ν_ce2 :=
    (gauge_theorem1_n1 contMDiff_φ_ce2 contMDiff_ν_ce2).1.mp hcre_env
  refine ⟨φ_ce2, ν_ce2, f_ce2, contMDiff_φ_ce2, contMDiff_ν_ce2, isGaussMap_ce2, henv, hcre_env,
    hcre, not_isPointwiseE1EnvelopeAt_ce2_zero, fun h ↦ ?_⟩
  rw [createsPointwiseE1Envelope_def] at h
  obtain ⟨X₀, hX₀⟩ := h 0
  exact not_isPointwiseE1EnvelopeAt_ce2_zero X₀ hX₀

end Counterexample2

/-! ### Counterexample 3: Planar circle in Example 4.2 (2) with vanishing torsion -/

section Counterexample3

private def r_circ (s : ℝ) : AmbientSpace 2 := WithLp.toLp 2 ![Real.cos s, Real.sin s, 0]
private def t_circ (s : ℝ) : AmbientSpace 2 := WithLp.toLp 2 ![-Real.sin s, Real.cos s, 0]

private def n_circ (s : ℝ) : UnitSphere 2 :=
  ⟨WithLp.toLp 2 ![-Real.cos s, -Real.sin s, 0], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.cos_sq_add_sin_sq]⟩

private def b_circ (_s : ℝ) : UnitSphere 2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]⟩

private def g_zero (_p : EuclideanSpace ℝ (Fin 2)) : AmbientSpace 2 := 0

private lemma contDiff_r_circ : ContDiff ℝ ∞ r_circ := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] AmbientSpace 2 := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  rw [show r_circ = fun s ↦ e ![Real.cos s, Real.sin s, 0] from by
    ext s i; fin_cases i <;> simp [r_circ, e]]
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos; exact Real.contDiff_sin; exact contDiff_const])

private lemma hasDerivAt_plane3 {f₁ f₂ : ℝ → ℝ} {d₁ d₂ s : ℝ}
    (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s) :
    HasDerivAt (fun u ↦ (WithLp.toLp 2 ![f₁ u, f₂ u, 0] : AmbientSpace 2))
      (WithLp.toLp 2 ![d₁, d₂, 0]) s := by
  let b0 : AmbientSpace 2 := WithLp.toLp 2 ![1, 0, 0]
  let b1 : AmbientSpace 2 := WithLp.toLp 2 ![0, 1, 0]
  rw [show (fun u ↦ (WithLp.toLp 2 ![f₁ u, f₂ u, 0] : AmbientSpace 2)) =
      fun u ↦ f₁ u • b0 + f₂ u • b1 from by ext u i; fin_cases i <;> simp [b0, b1]]
  exact ((h₁.smul_const b0).add (h₂.smul_const b1)).congr_deriv
    (by ext i; fin_cases i <;> simp [b0, b1])

private lemma hasDerivAt_r_circ (s : ℝ) : HasDerivAt r_circ (t_circ s) s :=
  hasDerivAt_plane3 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)

private lemma hasDerivAt_t_circ (s : ℝ) : HasDerivAt t_circ (n_circ s : AmbientSpace 2) s :=
  hasDerivAt_plane3 (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)

private lemma hasDerivAt_n_circ (s : ℝ) :
    HasDerivAt (fun u ↦ (n_circ u : AmbientSpace 2)) (-t_circ s) s :=
  (hasDerivAt_plane3 (Real.hasDerivAt_cos s).neg (Real.hasDerivAt_sin s).neg).congr_deriv
    (by ext i; fin_cases i <;> simp [t_circ])

/-- **Counterexample 3 (`Example 4.2 (2)` planar circle with `τ = 0`)**: the planar unit circle
`r(s) = (cos s, sin s, 0)` in `ℝ³` is smooth, unit-speed, has nonvanishing curvature `κ = 1 > 0`
and vanishing torsion `τ = 0`, yet the zero map `g = 0` is an envelope of the osculating-plane
family `H_{(r, b)}` not of the form `r(s) + β(s, u) t(s)` and solves both the `(b, n)` and
`(b, t)` coupled PDE systems without belonging to the claimed solution families. -/
theorem example4_2_2_planar_circle_counterexample :
    ∃ (r t : ℝ → AmbientSpace 2) (n b : ℝ → UnitSphere 2)
      (g : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2),
      let φ : EuclideanSpace ℝ (Fin 2) → AmbientSpace 2 := fun p ↦ r (p 0)
      let ν : EuclideanSpace ℝ (Fin 2) → UnitSphere 2 := fun p ↦ b (p 0)
      ContDiff ℝ ∞ r ∧
      (∀ s : ℝ, t s = deriv r s) ∧
      (∀ s : ℝ, ‖t s‖ = 1) ∧
      (∀ s : ℝ, 0 < ‖deriv t s‖) ∧
      (∀ s : ℝ, deriv t s = ‖deriv t s‖ • (n s : AmbientSpace 2)) ∧
      (∀ s : ℝ, deriv (fun u ↦ (n u : AmbientSpace 2)) s = -‖deriv t s‖ • t s) ∧
      (∀ s : ℝ, ⟪deriv (fun u ↦ (n u : AmbientSpace 2)) s, (b s : AmbientSpace 2)⟫_ℝ = 0) ∧
      (∀ s : ℝ, deriv (fun u ↦ (b u : AmbientSpace 2)) s = 0) ∧
      (∀ s : ℝ, ⟪t s, (n s : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪t s, (b s : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪(n s : AmbientSpace 2), (b s : AmbientSpace 2)⟫_ℝ = 0 ∧
        Matrix.det ![⇑(t s), ⇑(n s : AmbientSpace 2), ⇑(b s : AmbientSpace 2)] = 1) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ φ ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ ν ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, AmbientSpace 2) ∞ g ∧
      IsEnvelope φ ν g ∧
      (¬ ∃ β : EuclideanSpace ℝ (Fin 2) → ℝ,
        ∀ p : EuclideanSpace ℝ (Fin 2), g p = r (p 0) + β p • t (p 0)) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        ⟪fderiv ℝ g p (EuclideanSpace.single 0 1), (b (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪fderiv ℝ g p (EuclideanSpace.single 1 1), (b (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪fderiv ℝ g p (EuclideanSpace.single 0 1), (n (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪fderiv ℝ g p (EuclideanSpace.single 1 1), (n (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪g p - r (p 0), (b (p 0) : AmbientSpace 2)⟫_ℝ = 0) ∧
      g ≠ (fun p ↦ r (p 0)) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        ⟪fderiv ℝ g p (EuclideanSpace.single 0 1), (b (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪fderiv ℝ g p (EuclideanSpace.single 1 1), (b (p 0) : AmbientSpace 2)⟫_ℝ = 0 ∧
        ⟪fderiv ℝ g p (EuclideanSpace.single 0 1), t (p 0)⟫_ℝ = 0 ∧
        ⟪fderiv ℝ g p (EuclideanSpace.single 1 1), t (p 0)⟫_ℝ = 0 ∧
        ⟪g p - r (p 0), (b (p 0) : AmbientSpace 2)⟫_ℝ = 0) ∧
      (¬ ∃ c : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
        g p = r (p 0) + (-(p 0) + c) • t (p 0)) := by
  have hg_fd (p : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ g_zero p = 0 := by
    change fderiv ℝ (fun _ ↦ (0 : AmbientSpace 2)) p = 0; exact fderiv_const_apply 0
  refine ⟨r_circ, t_circ, n_circ, b_circ, g_zero, contDiff_r_circ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact (hasDerivAt_r_circ s).deriv.symm
  · intro s
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [t_circ, Fin.sum_univ_three, Real.sin_sq_add_cos_sq]
  · intro s; rw [(hasDerivAt_t_circ s).deriv, norm_eq_of_mem_sphere]; exact zero_lt_one
  · intro s; rw [(hasDerivAt_t_circ s).deriv, norm_eq_of_mem_sphere, one_smul]
  · intro s; rw [(hasDerivAt_n_circ s).deriv, (hasDerivAt_t_circ s).deriv, norm_eq_of_mem_sphere,
      neg_smul, one_smul]
  · intro s; rw [(hasDerivAt_n_circ s).deriv]
    simp [t_circ, b_circ, PiLp.inner_apply, Fin.sum_univ_three]
  · intro s
    rw [show (fun u ↦ (b_circ u : AmbientSpace 2)) = fun _ ↦ WithLp.toLp 2 ![0, 0, 1] from rfl,
      deriv_const]
  · intro s
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [t_circ, n_circ, PiLp.inner_apply, Fin.sum_univ_three]; ring
    · simp [t_circ, b_circ, PiLp.inner_apply, Fin.sum_univ_three]
    · simp [n_circ, b_circ, PiLp.inner_apply, Fin.sum_univ_three]
    · change Matrix.det (Matrix.of ![⇑(t_circ s), ⇑(n_circ s : AmbientSpace 2),
        ⇑(b_circ s : AmbientSpace 2)]) = 1
      rw [Matrix.det_fin_three]; simp [t_circ, n_circ, b_circ]
      linear_combination Real.sin_sq_add_cos_sq s
  · exact contDiff_r_circ.contMDiff.comp (contMDiff_coord0 1)
  · exact contMDiff_const
  · exact contMDiff_const
  · refine ⟨fun p ↦ mem_hyperplane_iff.mpr ?_, contMDiff_const, contMDiff_const, fun p v ↦ ?_⟩
    · simp [g_zero, r_circ, b_circ, PiLp.inner_apply, Fin.sum_univ_three]
    · have hm : mvfderiv (𝓡 2) g_zero p = 0 := by
        change mvfderiv (𝓡 2) (fun _ ↦ (0 : AmbientSpace 2)) p = 0
        exact mvfderiv_const (0 : AmbientSpace 2)
      rw [hm, zero_apply, inner_zero_left]
  · rintro ⟨β, hβ⟩; have h0 := congrArg (fun v : AmbientSpace 2 ↦ v 0) (hβ 0)
    simp [g_zero, r_circ, t_circ] at h0
  · intro p; simp [hg_fd p, g_zero, r_circ, b_circ, PiLp.inner_apply, Fin.sum_univ_three]
  · intro h; have h0 := congrArg (fun v : AmbientSpace 2 ↦ v 0) (congrFun h 0)
    simp [g_zero, r_circ] at h0
  · intro p; simp [hg_fd p, g_zero, r_circ, b_circ, PiLp.inner_apply, Fin.sum_univ_three]
  · rintro ⟨c, hc⟩; have h0 := congrArg (fun v : AmbientSpace 2 ↦ v 0) (hc 0)
    simp [g_zero, r_circ, t_circ] at h0

end Counterexample3

/-! ### Counterexample 4: Flat-interval perturbation vanishing condition in Example 4.2 (1) -/

section Counterexample4

private def θ_flat (s : ℝ) : ℝ :=
  expNegInvGlue (s - 1)

private def r_flat (s : ℝ) : AmbientSpace 1 :=
  WithLp.toLp 2 ![1 + ∫ u in (0 : ℝ)..s, Real.cos (θ_flat u),
    ∫ u in (0 : ℝ)..s, Real.sin (θ_flat u)]

private lemma contDiff_θ_flat : ContDiff ℝ ∞ θ_flat :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma hasDerivAt_r_flat (s : ℝ) :
    HasDerivAt r_flat (unitVecAngle (θ_flat s) : AmbientSpace 1) s := by
  let b0 : AmbientSpace 1 := WithLp.toLp 2 ![1, 0]
  let b1 : AmbientSpace 1 := WithLp.toLp 2 ![0, 1]
  have hcos : Continuous fun u ↦ Real.cos (θ_flat u) :=
    Real.continuous_cos.comp contDiff_θ_flat.continuous
  have hsin : Continuous fun u ↦ Real.sin (θ_flat u) :=
    Real.continuous_sin.comp contDiff_θ_flat.continuous
  have hd0 : HasDerivAt (fun t ↦ 1 + ∫ u in (0 : ℝ)..t, Real.cos (θ_flat u))
      (Real.cos (θ_flat s)) s := by
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hcos.intervalIntegrable 0 s) (hcos.stronglyMeasurableAtFilter _ _) hcos.continuousAt
    simpa using hI.const_add 1
  have hd1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, Real.sin (θ_flat u))
      (Real.sin (θ_flat s)) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hsin.intervalIntegrable 0 s) (hsin.stronglyMeasurableAtFilter _ _) hsin.continuousAt
  have hr : r_flat = fun t ↦
      (1 + ∫ u in (0 : ℝ)..t, Real.cos (θ_flat u)) • b0 +
        (∫ u in (0 : ℝ)..t, Real.sin (θ_flat u)) • b1 := by
    ext t i
    fin_cases i <;> simp [r_flat, b0, b1]
  rw [hr]
  exact ((hd0.smul_const b0).add (hd1.smul_const b1)).congr_deriv (by
    ext i
    fin_cases i <;> simp [b0, b1])

private lemma contDiff_r_flat : ContDiff ℝ ∞ r_flat := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_r_flat s).differentiableAt, ?_⟩
  rw [show deriv r_flat = fun s ↦ (unitVecAngle (θ_flat s) : AmbientSpace 1) from
    funext fun s ↦ (hasDerivAt_r_flat s).deriv]
  exact contDiff_coe_unitVecAngle.comp contDiff_θ_flat

private lemma norm_deriv_r_flat (s : ℝ) : ‖deriv r_flat s‖ = 1 := by
  rw [(hasDerivAt_r_flat s).deriv, norm_eq_of_mem_sphere]

private lemma hasDerivAt_θ_flat_two : HasDerivAt θ_flat (Real.exp (-1)) 2 := by
  have hev : θ_flat =ᶠ[𝓝 (2 : ℝ)] fun u ↦ Real.exp (-(u - 1)⁻¹) := by
    filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with u hu
    simp [θ_flat, expNegInvGlue, not_le.mpr (sub_pos.mpr hu)]
  have hd : HasDerivAt (fun u ↦ Real.exp (-(u - 1)⁻¹)) (Real.exp (-1)) 2 := by
    have hinv : HasDerivAt (fun u : ℝ ↦ (u - 1)⁻¹) (-1) 2 := by
      have hs := ((hasDerivAt_id (2 : ℝ)).sub_const 1).inv (by norm_num)
      refine hs.congr_deriv ?_
      norm_num
    have hcomp := (Real.hasDerivAt_exp (-(2 - 1 : ℝ)⁻¹)).comp 2 hinv.neg
    refine hcomp.congr_deriv ?_
    norm_num
  exact hd.congr_of_eventuallyEq hev

private lemma planeCurvature_r_flat_two : planeCurvature r_flat 2 = Real.exp (-1) := by
  have ht_eq : planeTangent r_flat = fun s ↦ (unitVecAngle (θ_flat s) : AmbientSpace 1) :=
    funext fun s ↦ (hasDerivAt_r_flat s).deriv
  have hdt : HasDerivAt (planeTangent r_flat)
      (Real.exp (-1) • (-tauVecAngle (θ_flat 2))) 2 := by
    rw [ht_eq]
    exact (hasDerivAt_coe_unitVecAngle (θ_flat 2)).scomp 2 hasDerivAt_θ_flat_two
  have hn : (planeNormal r_flat norm_deriv_r_flat 2 : AmbientSpace 1) =
      -tauVecAngle (θ_flat 2) := by
    rw [coe_planeNormal, ht_eq, tauVecAngle_eq_neg_rotQuarter, neg_neg]
  rw [planeCurvature_eq_inner_planeNormal r_flat norm_deriv_r_flat 2, hdt.deriv, hn,
    real_inner_smul_left, inner_neg_left, inner_neg_right, neg_neg, tauVecAngle_inner_self,
    mul_one]

private lemma inner_r_flat_planeTangent_two_pos :
    0 < ⟪r_flat 2, planeTangent r_flat 2⟫_ℝ := by
  have ht2 : planeTangent r_flat 2 = (unitVecAngle (θ_flat 2) : AmbientSpace 1) :=
    (hasDerivAt_r_flat 2).deriv
  have hθ2_eq : θ_flat 2 = Real.exp (-1) := by
    simp [θ_flat, expNegInvGlue]
    norm_num
  have hθ_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 2) :
      0 ≤ θ_flat u ∧ θ_flat u < 1 := by
    refine ⟨expNegInvGlue.nonneg _, ?_⟩
    have hle : θ_flat u ≤ θ_flat 2 := expNegInvGlue.monotone (by linarith [hu.2])
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith [hθ2_eq]
  have hcos_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 ≤ Real.cos (θ_flat u) := by
    intro u hu
    obtain ⟨h0, h1⟩ := hθ_bd u hu
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], h1.le.trans (by linarith [Real.two_le_pi])⟩
  have hsin_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 2, 0 ≤ Real.sin (θ_flat u) := by
    intro u hu
    obtain ⟨h0, h1⟩ := hθ_bd u hu
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (h1.le.trans (by linarith [Real.two_le_pi]))
  have hint_cos : 0 ≤ ∫ u in (0 : ℝ)..2, Real.cos (θ_flat u) :=
    intervalIntegral.integral_nonneg (by norm_num) hcos_nonneg
  have hint_sin : 0 ≤ ∫ u in (0 : ℝ)..2, Real.sin (θ_flat u) :=
    intervalIntegral.integral_nonneg (by norm_num) hsin_nonneg
  have hcos2 : 0 < Real.cos (θ_flat 2) := by
    obtain ⟨h0, h1⟩ := hθ_bd 2 ⟨by norm_num, le_rfl⟩
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  have hsin2 : 0 ≤ Real.sin (θ_flat 2) := hsin_nonneg 2 ⟨by norm_num, le_rfl⟩
  rw [ht2, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [r_flat, coe_unitVecAngle_apply_zero, coe_unitVecAngle_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  nlinarith

/-- **Counterexample 4 (`Example 4.2 (1)` vanishing off `(a, b)`)**: there exists a smooth
unit-speed plane curve `r : ℝ → ℝ²` with `κ(s) = 0` on `(-1, 1)` such that for any function
`α : ℝ → ℝ` vanishing outside `(-1, 1)`, both `dγ̃/ds = α(s) κ(s)` (at `s = 2`) and the
envelope condition `IsEnvelope (r ∘ proj₀) (n ∘ proj₀) (α t + ⟪r, n⟫ n)` fail. -/
theorem example4_2_1_flat_interval_alpha_counterexample :
    ∃ (r : ℝ → AmbientSpace 1) (hr_unit : ∀ s, ‖deriv r s‖ = 1),
      ContDiff ℝ ∞ r ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 1, planeCurvature r s = 0) ∧
      ∀ α : ℝ → ℝ, (∀ s, s ∉ Set.Ioo (-1 : ℝ) 1 → α s = 0) →
        deriv (fun u ↦ ⟪r u, (planeNormal r hr_unit u : AmbientSpace 1)⟫_ℝ) 2 ≠
          α 2 * planeCurvature r 2 ∧
        deriv (fun u ↦ ⟪r u, (planeNormal r hr_unit u : AmbientSpace 1)⟫_ℝ) 2 ≠
          -(α 2 * planeCurvature r 2) ∧
        ¬ IsEnvelope (fun x : EuclideanSpace ℝ (Fin 1) ↦ r (x 0))
            (fun x : EuclideanSpace ℝ (Fin 1) ↦ planeNormal r hr_unit (x 0))
            (fun x : EuclideanSpace ℝ (Fin 1) ↦
              α (x 0) • planeTangent r (x 0) +
                ⟪r (x 0), (planeNormal r hr_unit (x 0) : AmbientSpace 1)⟫_ℝ •
                  (planeNormal r hr_unit (x 0) : AmbientSpace 1)) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  refine ⟨r_flat, norm_deriv_r_flat, contDiff_r_flat, ?_, ?_⟩
  · intro s hs
    have hev : planeTangent r_flat =ᶠ[𝓝 s] fun _ ↦ (unitVecAngle 0 : AmbientSpace 1) := by
      filter_upwards [gt_mem_nhds hs.2] with u hu
      have hθ0 : θ_flat u = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      have ht_eq : planeTangent r_flat u = (unitVecAngle (θ_flat u) : AmbientSpace 1) :=
        (hasDerivAt_r_flat u).deriv
      rw [ht_eq, hθ0]
    rw [planeCurvature_eq_inner_planeNormal r_flat norm_deriv_r_flat s, hev.deriv_eq, deriv_const,
      inner_zero_left]
  · intro α hα_out
    have hα2 : α 2 = 0 := hα_out 2 (by simp)
    have hγ_deriv :
        deriv (fun u ↦ ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ) 2 =
          -(planeCurvature r_flat 2 * ⟪r_flat 2, planeTangent r_flat 2⟫_ℝ) := by
      have hr_at : HasDerivAt r_flat (planeTangent r_flat 2) 2 := by
        have ht2 : planeTangent r_flat 2 = (unitVecAngle (θ_flat 2) : AmbientSpace 1) :=
          (hasDerivAt_r_flat 2).deriv
        rw [ht2]
        exact hasDerivAt_r_flat 2
      have hn_cd := contMDiff_iff_contDiff.mp
        (contMDiff_coe_sphere.comp (contMDiff_planeNormal contDiff_r_flat norm_deriv_r_flat))
      have hn_at : HasDerivAt
          (fun u ↦ (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1))
          (-(planeCurvature r_flat 2) • planeTangent r_flat 2) 2 := by
        rw [← planeSerretFrenet_normal contDiff_r_flat norm_deriv_r_flat 2]
        exact (hn_cd.differentiable (by simp) 2).hasDerivAt
      have hd := hr_at.inner ℝ hn_at
      rw [hd.deriv, inner_planeTangent_planeNormal, real_inner_smul_right]
      ring
    have hneg :
        deriv (fun u ↦ ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ) 2 <
          0 := by
      rw [hγ_deriv, planeCurvature_r_flat_two]
      exact neg_neg_of_pos (mul_pos (Real.exp_pos _) inner_r_flat_planeTangent_two_pos)
    refine ⟨by rw [hα2, zero_mul]; exact hneg.ne,
      by rw [hα2, zero_mul, neg_zero]; exact hneg.ne, ?_⟩
    intro hf
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 := fun x ↦
      α (x 0) • planeTangent r_flat (x 0) +
        ⟪r_flat (x 0), (planeNormal r_flat norm_deriv_r_flat (x 0) : AmbientSpace 1)⟫_ℝ •
          (planeNormal r_flat norm_deriv_r_flat (x 0) : AmbientSpace 1)
    let x2 : EuclideanSpace ℝ (Fin 1) := toEuc1 2
    let n2 : AmbientSpace 1 := (planeNormal r_flat norm_deriv_r_flat 2 : AmbientSpace 1)
    have hd_zero : deriv (fun u ↦ ⟪f (toEuc1 u), n2⟫_ℝ) 2 = 0 := by
      have hf_at : DifferentiableAt ℝ f x2 :=
        mdifferentiableAt_iff_differentiableAt.mp ((hf.smooth_f x2).mdifferentiableAt (by simp))
      have htoEuc : HasDerivAt toEuc1 unitTangent1 2 := by
        have heq : toEuc1 = fun r : ℝ ↦ r • unitTangent1 := funext fun r ↦
          eq_smul_unitTangent1 (toEuc1 r)
        rw [heq]
        simpa using (hasDerivAt_id (2 : ℝ)).smul_const unitTangent1
      have hfa : HasDerivAt (fun u ↦ f (toEuc1 u)) (fderiv ℝ f x2 unitTangent1) 2 := by
        have hcomp := hf_at.hasFDerivAt.comp 2 htoEuc.hasFDerivAt
        refine hcomp.hasDerivAt.congr_deriv ?_
        change fderiv ℝ f x2 ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) unitTangent1) 1) = _
        simp
      have horth : ⟪n2, mvfderiv (𝓡 1) f x2 unitTangent1⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hf.isGaussMap.orthogonal x2 unitTangent1
      rw [mvfderiv_eq_fderiv] at horth
      change ⟪n2, fderiv ℝ f x2 unitTangent1⟫_ℝ = 0 at horth
      have hinn : HasDerivAt (fun u ↦ ⟪n2, f (toEuc1 u)⟫_ℝ)
          ⟪n2, fderiv ℝ f x2 unitTangent1⟫_ℝ 2 :=
        (innerSL ℝ n2).hasFDerivAt.comp_hasDerivAt 2 hfa
      have hcomm : (fun u ↦ ⟪f (toEuc1 u), n2⟫_ℝ) = fun u ↦ ⟪n2, f (toEuc1 u)⟫_ℝ :=
        funext fun u ↦ real_inner_comm _ _
      rw [hcomm, hinn.deriv, horth]
    have hd_ev : (fun u ↦ ⟪f (toEuc1 u), n2⟫_ℝ) =ᶠ[𝓝 (2 : ℝ)]
        fun u ↦ ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ *
          ⟪(planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1), n2⟫_ℝ := by
      filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with u hu
      have hαu : α u = 0 := hα_out u (by
        simp only [Set.mem_Ioo, not_and, not_lt]
        intro _; linarith)
      simp [f, toEuc1_apply, hαu, real_inner_smul_left]
    have hd_prod : deriv (fun u ↦
        ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ *
          ⟪(planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1), n2⟫_ℝ) 2 =
        deriv (fun u ↦
          ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ) 2 := by
      let γu : ℝ → ℝ :=
        fun u ↦ ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ
      let nu : ℝ → ℝ :=
        fun u ↦ ⟪(planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1), n2⟫_ℝ
      have hn_cd := contMDiff_iff_contDiff.mp
        (contMDiff_coe_sphere.comp (contMDiff_planeNormal contDiff_r_flat norm_deriv_r_flat))
      have hγ_cd : ContDiff ℝ ∞ γu := contDiff_r_flat.inner ℝ hn_cd
      have hnu_at : HasDerivAt nu 0 2 := by
        have hna : HasDerivAt
            (fun u ↦ (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1))
            (-(planeCurvature r_flat 2) • planeTangent r_flat 2) 2 := by
          rw [← planeSerretFrenet_normal contDiff_r_flat norm_deriv_r_flat 2]
          exact (hn_cd.differentiable (by simp) 2).hasDerivAt
        have hd := hna.inner ℝ (hasDerivAt_const 2 n2)
        simpa [nu, n2, real_inner_smul_left, inner_planeTangent_planeNormal] using hd
      have hmul := (hγ_cd.differentiable (by simp) 2).hasDerivAt.mul hnu_at
      have hnu2 : nu 2 = 1 := unitSphere_inner_self _
      change deriv (γu * nu) 2 = deriv γu 2
      simpa [nu, hnu2] using hmul.deriv
    have hcontra :
        deriv (fun u ↦ ⟪r_flat u, (planeNormal r_flat norm_deriv_r_flat u : AmbientSpace 1)⟫_ℝ) 2 =
          0 := by
      rw [← hd_prod, ← hd_ev.deriv_eq, hd_zero]
    linarith [hneg, hcontra]

end Counterexample4

/-! ### Counterexample 5: Example 4.1 (1), `θ₀ = 0`, `E₁ = D` vs `E₂ ≠ D` -/

section Counterexample5

/-- **Counterexample 5 (`Example 4.1 (1)`, `θ₀ = 0`, `E₁` vs `E₂ = D`)**: taking `α = id`,
`θ₀ = 0`, and `β = 0`, the smooth line family `φ(t) = (t, 0)`, `ν(t) = (0, 1)` satisfies
`E₁ = D = {X | X 1 = 0}` and `CreatesPointwiseE1Envelope φ ν`, while the envelope `f(t) = (0, 0)`
from the `β`-formula has image `Set.range f = {0} ≠ D` (so `E₁ ≠ Set.range f`) and `β` is not
surjective. -/
theorem example4_1_1_discriminant_e1_counterexample :
    let α : ℝ → ℝ := id
    let β : ℝ → ℝ := fun _ ↦ 0
    let θ₀ : ℝ := 0
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![α (t 0), 0]
    let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun _ ↦ unitVecAngle (Real.pi / 2 + θ₀)
    let D : Set (AmbientSpace 1) :=
      {X : AmbientSpace 1 | ∃ t : ℝ,
        ⟪X - φ (WithLp.toLp 2 fun _ ↦ t),
          (ν (WithLp.toLp 2 fun _ ↦ t) : AmbientSpace 1)⟫_ℝ = 0 ∧
        deriv (fun s : ℝ ↦ ⟪X - φ (WithLp.toLp 2 fun _ ↦ s),
          (ν (WithLp.toLp 2 fun _ ↦ s) : AmbientSpace 1)⟫_ℝ) t = 0}
    let E₁ : Set (AmbientSpace 1) :=
      {X₀ : AmbientSpace 1 | ∃ t₀ : EuclideanSpace ℝ (Fin 1),
        IsPointwiseE1EnvelopeAt φ ν t₀ X₀}
    let f : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ (0 : ℤ) * β (t 0), 0]
    (¬ ∃ c : ℝ, ∀ r : ℝ, α r = c) ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ ∧
      ContMDiff (𝓡 1) (𝓡 1) ∞ ν ∧
      IsEnvelope φ ν f ∧
      D = {X : AmbientSpace 1 | X 1 = 0} ∧
      E₁ = D ∧
      CreatesPointwiseE1Envelope φ ν ∧
      Set.range f = {0} ∧
      Set.range f ≠ D ∧
      E₁ ≠ Set.range f ∧
      ¬ Function.Surjective β := by
  intro α β θ₀ φ ν D E₁ f
  have hnc : ¬ ∃ c : ℝ, ∀ r : ℝ, α r = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    dsimp [α] at h0 h1
    linarith
  have hφ_eq : φ = fun t ↦ (t 0) • (WithLp.toLp 2 ![1, 0] : AmbientSpace 1) :=
    funext fun t ↦ by ext i; fin_cases i <;> simp [φ, α]
  have hφ_sm : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ := by
    rw [hφ_eq]
    exact ((contDiff_coord0 0).smul contDiff_const).contMDiff
  have hf_env : IsEnvelope φ ν f :=
    (example4_1_1_envelopes_of_mem_pi_mul_int α (θ₀ := θ₀) (k := 0) (by simp [θ₀])).1
      β contDiff_const |>.1
  obtain ⟨hD, hE1, hcre1, hsurj_iff⟩ :=
    example4_1_1_discriminant_mem α β (θ₀ := θ₀) (k := 0) (by simp [θ₀])
  have hf0 : f = fun _ ↦ 0 := funext fun t ↦ by ext i; fin_cases i <;> simp [f, β]
  have hrange_zero : Set.range f = {0} := by rw [hf0, Set.range_const]
  have hnot_surj : ¬ Function.Surjective β := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    simp [β] at hx
  have hne : Set.range f ≠ D := fun h ↦ hnot_surj (hsurj_iff.mp h)
  have hE1_ne : E₁ ≠ Set.range f := by
    dsimp only [E₁, φ, ν]
    rw [hE1]
    exact hne.symm
  exact ⟨hnc, hφ_sm, contMDiff_const, hf_env, hD, hE1, hcre1, hrange_zero, hne,
    hE1_ne, hnot_surj⟩

end Counterexample5

/-! ### Counterexample 6: Example 4.1 (4) printed `θ₀ = 0` coordinate formula -/

section Counterexample6

private lemma coe_unitVecAngle_ex4 (r : ℝ) :
    (unitVecAngle (Real.pi / 2 + Real.arctan (5 * r ^ 3 / 2)) : AmbientSpace 1) =
      (1 / √(4 + 25 * r ^ 6)) • WithLp.toLp 2 ![-5 * r ^ 3, 2] := by
  have hpos : 0 < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : √(1 + (5 * r ^ 3 / 2) ^ 2) = √(4 + 25 * r ^ 6) / 2 := by
    rw [show 1 + (5 * r ^ 3 / 2) ^ 2 = (4 + 25 * r ^ 6) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  ext i
  fin_cases i
  · change (unitVecAngle (Real.pi / 2 + Real.arctan (5 * r ^ 3 / 2)) : AmbientSpace 1) 0 = _
    rw [coe_unitVecAngle_apply_zero, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_mul, zero_sub, Real.sin_arctan, hsqrt]
    simp; field_simp [hpos.ne']
  · change (unitVecAngle (Real.pi / 2 + Real.arctan (5 * r ^ 3 / 2)) : AmbientSpace 1) 1 = _
    rw [coe_unitVecAngle_apply_one, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Real.cos_arctan, hsqrt]
    simp; field_simp [hpos.ne']

private lemma rpow_three_div_two_ex4 (r : ℝ) :
    (4 + 25 * r ^ 6) ^ ((3 : ℝ) / 2) = (4 + 25 * r ^ 6) * √(4 + 25 * r ^ 6) := by
  have hpos : (0 : ℝ) < 4 + 25 * r ^ 6 := by positivity
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma ex4_zero_supportFn (α : ℝ → ℝ) (r : ℝ) :
    let ν₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + Real.arctan (5 * (t 0) ^ 3 / 2))
    let φ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] + α (t 0) • rotQuarter (ν₀ t : AmbientSpace 1)
    supportFn φ₀ ν₀ (toEuc1 r) = -3 * r ^ 5 / √(4 + 25 * r ^ 6) := by
  intro ν₀ φ₀
  have hνr : (ν₀ (toEuc1 r) : AmbientSpace 1) =
      (1 / √(4 + 25 * r ^ 6)) • WithLp.toLp 2 ![-5 * r ^ 3, 2] := by
    simpa [ν₀, toEuc1_apply] using coe_unitVecAngle_ex4 r
  rw [supportFn_apply]
  dsimp only [φ₀]
  rw [inner_add_left, real_inner_smul_left, inner_rotQuarter_self, mul_zero, add_zero, hνr,
    real_inner_smul_right, toEuc1_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma deriv_ex4_zero_supportFn (α : ℝ → ℝ) (r : ℝ) :
    let ν₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + Real.arctan (5 * (t 0) ^ 3 / 2))
    let φ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] + α (t 0) • rotQuarter (ν₀ t : AmbientSpace 1)
    deriv (fun u : ℝ ↦ supportFn φ₀ ν₀ (toEuc1 u)) r =
      (-30 * r ^ 2 * (2 * r ^ 2 + 5 * r ^ 8)) / (4 + 25 * r ^ 6) ^ ((3 : ℝ) / 2) := by
  intro ν₀ φ₀
  rw [show (fun u : ℝ ↦ supportFn φ₀ ν₀ (toEuc1 u)) =
      fun u : ℝ ↦ -3 * u ^ 5 / √(4 + 25 * u ^ 6) from funext (ex4_zero_supportFn α)]
  have hD_pos : (0 : ℝ) < 4 + 25 * r ^ 6 := by positivity
  have hsq_pos : (0 : ℝ) < √(4 + 25 * r ^ 6) := Real.sqrt_pos.mpr hD_pos
  have hnum : HasDerivAt (fun u : ℝ ↦ -3 * u ^ 5) (-15 * r ^ 4) r := by
    simpa using ((hasDerivAt_pow 5 r).const_mul (-3 : ℝ)).congr_deriv (by ring)
  have hD : HasDerivAt (fun u : ℝ ↦ 4 + 25 * u ^ 6) (150 * r ^ 5) r :=
    (((hasDerivAt_pow 6 r).const_mul 25).const_add 4).congr_deriv (by ring)
  have hden : HasDerivAt (fun u : ℝ ↦ √(4 + 25 * u ^ 6))
      (150 * r ^ 5 / (2 * √(4 + 25 * r ^ 6))) r :=
    ((Real.hasDerivAt_sqrt hD_pos.ne').comp r hD).congr_deriv (by ring)
  have hq : deriv (fun u : ℝ ↦ -3 * u ^ 5 / √(4 + 25 * u ^ 6)) r =
      (-15 * r ^ 4 * √(4 + 25 * r ^ 6) - -3 * r ^ 5 * (150 * r ^ 5 / (2 * √(4 + 25 * r ^ 6)))) /
        √(4 + 25 * r ^ 6) ^ 2 :=
    (hnum.div hden hsq_pos.ne').deriv
  rw [hq, rpow_three_div_two_ex4]
  field_simp [hD_pos.ne', hsq_pos.ne']
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- **Counterexample 6 (`Example 4.1 (4)`, printed `θ₀ = 0` fiber coordinate)**: for any smooth `α`
and either sign `s ∈ {-1, 1}`, using the printed `dγ̃/dt` formula
`s * (-30 * t^2 * (2t^2 + 5t^8)) / (4 + 25t^6)^(3/2)` as the `dΘ` fiber coordinate defines a
smooth section `Ω_print : ℝ → T*S¹` over `ν₀` whose reconstructed map `f_print` misses `(1, 1)` at
`t = 1`, so `¬ IsEnvelope φ₀ ν₀ f_print`, `¬ IsCreator φ₀ ν₀ Ω_print`, and
`¬ TauCeti.IsHorizontalMap ... (Ω_print, supportFn φ₀ ν₀)`. -/
theorem example4_1_4_printed_coordinate_counterexample {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let ν₀ : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 :=
      fun t ↦ unitVecAngle (Real.pi / 2 + Real.arctan (5 * (t 0) ^ 3 / 2))
    let φ₀ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] + α (t 0) • rotQuarter (ν₀ t : AmbientSpace 1)
    let Θ : ℝ → ℝ := fun r ↦ Real.pi / 2 + Real.arctan (5 * r ^ 3 / 2)
    let c_print : ℝ → ℝ :=
      fun r ↦ s * (-30 * r ^ 2 * (2 * r ^ 2 + 5 * r ^ 8)) / (4 + 25 * r ^ 6) ^ ((3 : ℝ) / 2)
    let Ω_print : EuclideanSpace ℝ (Fin 1) → TauCeti.CotangentBundle (𝓡 1) (UnitSphere 1) :=
      fun t ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (ν₀ t)
        (ambientToCotangent (ν₀ t) (c_print (t 0) • rotQuarter (ν₀ t : AmbientSpace 1)))
    let f_print : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ cotangentToAmbient (Ω_print t).proj (Ω_print t).2 +
        supportFn φ₀ ν₀ t • (ν₀ t : AmbientSpace 1)
    (s = 1 → ∀ r : ℝ,
        c_print r = deriv (fun u : ℝ ↦ supportFn φ₀ ν₀ (WithLp.toLp 2 fun _ ↦ u)) r) ∧
      ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ∞ Ω_print ∧
      (∀ t, (Ω_print t).proj = ν₀ t) ∧
      (∀ t, (Ω_print t).2 (tangentSpaceCast (𝓡 1) (ν₀ t) (Ω_print t).proj
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) = c_print (t 0)) ∧
      f_print (WithLp.toLp 2 fun _ ↦ 1) ≠ WithLp.toLp 2 ![1, 1] ∧
      ¬ IsEnvelope φ₀ ν₀ f_print ∧
      ¬ IsCreator φ₀ ν₀ Ω_print ∧
      ¬ TauCeti.IsHorizontalMap (𝓡 1)
        (TauCeti.CotangentBundle.liouvilleForm (𝓡 1)
          (UnitSphere 1)).contactization.kerDistribution
        (fun t ↦ (Ω_print t, supportFn φ₀ ν₀ t)) := by
  intro ν₀ φ₀ Θ c_print Ω_print f_print
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hc_deriv : s = 1 → ∀ r : ℝ,
      c_print r = deriv (fun u : ℝ ↦ supportFn φ₀ ν₀ (WithLp.toLp 2 fun _ ↦ u)) r := by
    rintro rfl r
    dsimp only [c_print]
    rw [one_mul]
    exact (deriv_ex4_zero_supportFn α r).symm
  have hΘ_sm : ContDiff ℝ ∞ Θ :=
    contDiff_const.add
      (Real.contDiff_arctan.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 5 * r ^ 3 / 2)))
  have hν_sm : ContMDiff (𝓡 1) (𝓡 1) ∞ ν₀ :=
    contMDiff_unitVecAngle.comp (hΘ_sm.comp (contDiff_coord0 0)).contMDiff
  have hc_eq : c_print = fun r : ℝ ↦
      s * (-30 * r ^ 2 * (2 * r ^ 2 + 5 * r ^ 8)) / ((4 + 25 * r ^ 6) * √(4 + 25 * r ^ 6)) :=
    funext fun r ↦ by dsimp only [c_print]; rw [rpow_three_div_two_ex4]
  have hc_sm : ContDiff ℝ ∞ c_print := by
    rw [hc_eq]
    refine ContDiff.div (by fun_prop)
      ((by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 4 + 25 * r ^ 6)).mul
        ((by fun_prop : ContDiff ℝ ∞ (fun r : ℝ ↦ 4 + 25 * r ^ 6)).sqrt
          fun _ ↦ by positivity))
      fun _ ↦ mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hvec_sm : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞
      (fun t ↦ c_print (t 0) • rotQuarter (ν₀ t : AmbientSpace 1)) :=
    (hc_sm.comp (contDiff_coord0 0)).contMDiff.smul
      (rotQuarter.toContinuousLinearEquiv.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hν_sm))
  have hΩ_sm : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ∞
      Ω_print :=
    (contMDiff_ambientToCotangent 1).comp (hν_sm.prodMk hvec_sm)
  have hcoord : ∀ t, (Ω_print t).2 (tangentSpaceCast (𝓡 1) (ν₀ t) (Ω_print t).proj
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) = c_print (t 0) := by
    intro t
    have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
        ((↑) : UnitSphere 1 → AmbientSpace 1) (unitVecAngle (Θ (t 0))) :=
      (contMDiff_coe_sphere (n := 1) (m := ∞) (unitVecAngle (Θ (t 0)))).mdifferentiableAt
        (by simp)
    have hu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0)) :=
      (contMDiff_unitVecAngle (Θ (t 0))).mdifferentiableAt (by simp)
    have hpush : mvfderiv (𝓡 1) ((↑) : UnitSphere 1 → AmbientSpace 1) (ν₀ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0)))) =
        rotQuarter (ν₀ t : AmbientSpace 1) := by
      change mvfderiv (𝓡 1) ((↑) : UnitSphere 1 → AmbientSpace 1) (unitVecAngle (Θ (t 0)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0)))) = _
      rw [← mvfderiv_comp_apply (Θ (t 0)) hcoe hu ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))),
        mvfderiv_eq_fderiv]
      change fderiv ℝ (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1)) (Θ (t 0)) 1 = _
      rw [(hasDerivAt_coe_unitVecAngle (Θ (t 0))).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, tauVecAngle_eq_neg_rotQuarter,
        neg_neg]
    change (ambientToCotangent (ν₀ t) (c_print (t 0) • rotQuarter (ν₀ t : AmbientSpace 1)))
        (tangentSpaceCast (𝓡 1) (ν₀ t) (ν₀ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))))) = _
    rw [show tangentSpaceCast (𝓡 1) (ν₀ t) (ν₀ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0)))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitVecAngle (Θ (t 0))
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (Θ (t 0))) from rfl,
      ambientToCotangent_apply, hpush, real_inner_smul_left,
      LinearIsometryEquiv.inner_map_map, unitSphere_inner_self, mul_one]
  have hamb : ∀ t, cotangentToAmbient (Ω_print t).proj (Ω_print t).2 =
      c_print (t 0) • rotQuarter (ν₀ t : AmbientSpace 1) := by
    intro t
    change cotangentToAmbient (ν₀ t)
        (ambientToCotangent (ν₀ t) (c_print (t 0) • rotQuarter (ν₀ t : AmbientSpace 1))) = _
    exact cotangentToAmbient_ambientToCotangent (by
      rw [real_inner_smul_left, inner_rotQuarter_self, mul_zero])
  have hf_ne : f_print (WithLp.toLp 2 fun _ ↦ 1) ≠ WithLp.toLp 2 ![1, 1] := by
    intro heq
    let t₁ : EuclideanSpace ℝ (Fin 1) := toEuc1 1
    have hdot := congrArg (fun v : AmbientSpace 1 ↦ ⟪v, rotQuarter (ν₀ t₁ : AmbientSpace 1)⟫_ℝ)
      heq
    have hlhs : ⟪f_print t₁, rotQuarter (ν₀ t₁ : AmbientSpace 1)⟫_ℝ = c_print 1 := by
      dsimp only [f_print]
      rw [inner_add_left, hamb t₁, real_inner_smul_left, real_inner_smul_left,
        inner_self_rotQuarter, mul_zero, add_zero, LinearIsometryEquiv.inner_map_map,
        unitSphere_inner_self, mul_one]
      rfl
    have hν1 : (ν₀ t₁ : AmbientSpace 1) = (1 / √29) • WithLp.toLp 2 ![-5, 2] := by
      have h := coe_unitVecAngle_ex4 1
      norm_num at h
      simpa [ν₀, t₁, toEuc1_apply] using h
    have hrhs : ⟪(WithLp.toLp 2 ![1, 1] : AmbientSpace 1),
        rotQuarter (ν₀ t₁ : AmbientSpace 1)⟫_ℝ = -7 / √29 := by
      have hq : rotQuarter (WithLp.toLp 2 ![-5, 2] : AmbientSpace 1) = WithLp.toLp 2 ![-2, -5] := by
        ext i; fin_cases i <;> simp
      rw [hν1, map_smul, hq, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hc1 : c_print 1 = s * (-210 : ℝ) / (29 * √29) := by
      rw [hc_eq]
      norm_num
    change ⟪f_print t₁, rotQuarter (ν₀ t₁ : AmbientSpace 1)⟫_ℝ =
      ⟪(WithLp.toLp 2 ![1, 1] : AmbientSpace 1), rotQuarter (ν₀ t₁ : AmbientSpace 1)⟫_ℝ at hdot
    rw [hlhs, hc1, hrhs] at hdot
    have hsq_pos : (0 : ℝ) < √29 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := congrArg (fun x : ℝ ↦ x * (29 * √29)) hdot
    have hnum : s * (-210 : ℝ) = -203 := by
      field_simp [hsq_pos.ne'] at hmul
      linarith
    rcases hs with rfl | rfl <;> norm_num at hnum
  have hnot_env : ¬ IsEnvelope φ₀ ν₀ f_print := by
    intro hf_env
    have hex := (example4_1_4 hα 0).2.2.2.2.2 0 (by simp)
    simp only [add_zero] at hex
    obtain ⟨g, _, hg_uniq⟩ := createsUniqueEnvelope_def.mp hex.1
    have hfg : f_print = fun t ↦ WithLp.toLp 2 ![(t 0) ^ 2, (t 0) ^ 5] :=
      (hg_uniq f_print hf_env).trans (hg_uniq _ hex.2.1).symm
    have h1 := congrFun hfg (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    norm_num at h1
    exact hf_ne h1
  have hnot_cre : ¬ IsCreator φ₀ ν₀ Ω_print := fun hcre ↦
    hnot_env (by simpa [f_print] using hcre.envelope_isEnvelope)
  have hφ_sm : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ₀ := by
    have hp : ContDiff ℝ ∞ (fun r : ℝ ↦ (WithLp.toLp 2 ![r ^ 2, r ^ 5] : AmbientSpace 1)) := by
      let e : (Fin 2 → ℝ) ≃L[ℝ] AmbientSpace 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      rw [show (fun r : ℝ ↦ (WithLp.toLp 2 ![r ^ 2, r ^ 5] : AmbientSpace 1)) =
          fun r ↦ e ![r ^ 2, r ^ 5] from by ext r i; fin_cases i <;> simp [e]]
      exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> [exact contDiff_id.pow 2; exact contDiff_id.pow 5])
    exact (hp.comp (contDiff_coord0 0)).contMDiff.add
      ((hα.comp (contDiff_coord0 0)).contMDiff.smul
        (rotQuarter.toContinuousLinearEquiv.contDiff.contMDiff.comp
          (contMDiff_coe_sphere.comp hν_sm)))
  have hnot_hor : ¬ TauCeti.IsHorizontalMap (𝓡 1)
      (TauCeti.CotangentBundle.liouvilleForm (𝓡 1)
        (UnitSphere 1)).contactization.kerDistribution
      (fun t ↦ (Ω_print t, supportFn φ₀ ν₀ t)) := fun hhor ↦
    hnot_cre ((isCreator_iff_isHorizontalMap_contactization hν_sm
      (contMDiff_supportFn hφ_sm hν_sm)).mpr ⟨hΩ_sm, fun _ ↦ rfl, hhor⟩)
  exact ⟨hc_deriv, hΩ_sm, fun _ ↦ rfl, hcoord, hf_ne, hnot_env, hnot_cre, hnot_hor⟩

end Counterexample6

end Papers.arxiv_2104_01574

end
