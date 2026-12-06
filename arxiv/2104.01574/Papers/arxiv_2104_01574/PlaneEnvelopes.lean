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

public import Papers.arxiv_2104_01574.GaugeTheory

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Planar E₁-envelopes, E₂-envelopes, and repaired Theorem 1 (3)

This module formalizes Section 2.3 and the repaired Theorem 1 (3) of Takashi Nishimura's paper
*Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022), relating
planar `E₁`-envelopes (limits of nearby line intersections) and `E₂`-envelopes (`IsEnvelope`),
under standard Lean axioms.

## Main declarations

* Planar `E₁`-envelopes: `IsPointwiseE1EnvelopeAt`, `CreatesPointwiseE1Envelope`,
  `IsSmoothE1Envelope`, and `IsSequentialE1Envelope` (with `_def` unfolding lemmas).
* `(E₁) ⇒ (E₂)` under smoothness of the envelope: `IsSmoothE1Envelope.isSequentialE1Envelope`,
  `isEnvelope_of_isSequentialE1Envelope`, and `isEnvelope_of_isSmoothE1Envelope`.
* `(E₂) ⇒ (E₁)` at regular or locally constant points of `ν`:
  `isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint` and
  `isPointwiseE1EnvelopeAt_of_isEnvelope_of_locallyConstant`.
* Immersion equivalences (repaired Theorem 1 (3)) and non-vacuity witness:
  `isEnvelope_iff_isSmoothE1Envelope_of_immersion`,
  `createsEnvelope_iff_exists_isSmoothE1Envelope_of_immersion`,
  `createsEnvelope_iff_createsPointwiseE1Envelope_of_immersion`,
  `pointwiseE1EnvelopeSet_eq_range_of_immersion`, and `planeEnvelopes_unitCircle_witness`.

## Source correspondence

* Planar `E₁`-envelope vs `E₂`-envelope equivalence (repaired with smoothness of the envelope in
  the `(E₁) ⇒ (E₂)` direction and regularity or local constancy of `ν` in the `(E₂) ⇒ (E₁)`
  direction): Section 2.3 and Theorem 1 (3).
-/

public section

open Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Section 2.3: E₁-envelopes and repaired Theorem 1 (3) -/

section E1Envelopes

private theorem unitTangent1_apply_zero : unitTangent1 0 = 1 := rfl

private def ι (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  r • unitTangent1

private theorem ι_apply_zero (r : ℝ) : (ι r) 0 = r := by
  simp [ι, unitTangent1_apply_zero]

private theorem ι_coord_eq (v : EuclideanSpace ℝ (Fin 1)) : ι (v 0) = v :=
  (eq_smul_unitTangent1 v).symm

private theorem continuous_ι : Continuous ι :=
  continuous_id.smul continuous_const

private theorem contDiff_ι : ContDiff ℝ ∞ ι :=
  contDiff_id.smul contDiff_const

private theorem hasDerivAt_ι (r : ℝ) : HasDerivAt ι unitTangent1 r := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (1 : ℝ →L[ℝ] ℝ).smulRight unitTangent1
  have hL : ι = L := by
    ext s
    simp [ι, L]
  have hL1 : L 1 = unitTangent1 := by simp [L]
  rw [hL, ← hL1]
  exact L.hasDerivAt

private theorem norm_unitTangent1 : ‖unitTangent1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp [unitTangent1_apply_zero]

private def tangentUnit1 {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] (t : N) : TangentSpace (𝓡 1) t :=
  unitTangent1

private def tangentCoord {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {t : N} (v : TangentSpace (𝓡 1) t) : ℝ :=
  let vE : EuclideanSpace ℝ (Fin 1) := v
  vE 0

private theorem clm_tangentSpace_one_apply {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : N} (L : TangentSpace (𝓡 1) t →L[ℝ] E) (v : TangentSpace (𝓡 1) t) :
    L v = tangentCoord v • L (tangentUnit1 t) := by
  let vE : EuclideanSpace ℝ (Fin 1) := v
  have hveq : v = tangentCoord v • tangentUnit1 t := eq_smul_unitTangent1 vE
  exact (congrArg L hveq).trans (L.map_smul (tangentCoord v) (tangentUnit1 t))

private theorem eq_zero_of_sin_eq_zero_of_abs_lt_pi {u : ℝ}
    (hsin : Real.sin u = 0) (hpi : |u| < Real.pi) : u = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hk_abs : |(k : ℝ)| < 1 := by
    have h1 : |(k : ℝ)| * Real.pi < 1 * Real.pi := by
      simpa [abs_mul, abs_of_pos Real.pi_pos, ← hk] using hpi
    exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  have hk_real : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_abs
  have hk_int : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hk_real.1, by exact_mod_cast hk_real.2⟩
  have hk0 : k = 0 := by omega
  linarith [hk, show (k : ℝ) * Real.pi = 0 by simp [hk0]]

private theorem exists_tendsto_nhdsNE {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] (t₀ : N) :
    ∃ u : ℕ → N, (∀ i, u i ≠ t₀) ∧ Filter.Tendsto u Filter.atTop (𝓝 t₀) := by
  let e := extChartAt (𝓡 1) t₀
  have htarget_open : IsOpen e.target := isOpen_extChartAt_target t₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp htarget_open (e t₀)
    (mem_extChartAt_target t₀)
  let s : ℕ → ℝ := fun i ↦ r / (2 * ((i : ℝ) + 1))
  let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦ e t₀ + ι (s i)
  have hz_ball (i : ℕ) : z i ∈ Metric.ball (e t₀) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ι, norm_smul, norm_unitTangent1,
      mul_one]
    have hs_pos : 0 < s i := by positivity
    rw [Real.norm_of_nonneg hs_pos.le]
    dsimp only [s]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) < 2 * ((i : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    nlinarith
  have hz_ne (i : ℕ) : z i ≠ e t₀ := by
    intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simp only [z, PiLp.add_apply, ι_apply_zero, add_eq_left] at h0
    have hs_pos : 0 < s i := by positivity
    exact hs_pos.ne' h0
  let u : ℕ → N := fun i ↦ e.symm (z i)
  refine ⟨u, fun i h ↦ ?_, ?_⟩
  · have heq := congrArg e h
    rw [e.right_inv (hr_ball (hz_ball i))] at heq
    exact hz_ne i heq
  · have hs_lim : Filter.Tendsto s Filter.atTop (𝓝 0) := by
      have h_inv : Filter.Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hmul := (tendsto_const_nhds (x := r / 2)).mul h_inv
      simpa [s, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
    have hz_lim : Filter.Tendsto z Filter.atTop (𝓝 (e t₀)) := by
      simpa [z, ι] using tendsto_const_nhds.add (hs_lim.smul_const unitTangent1)
    have hc := (continuousAt_extChartAt_symm (I := 𝓡 1) t₀).tendsto
    rw [extChartAt_to_inv] at hc
    exact hc.comp hz_lim

private theorem deriv_chart_add_ι_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : N → E} {t₀ : N} (hξ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) ξ t₀) :
    deriv (fun r : ℝ ↦ ξ ((extChartAt (𝓡 1) t₀).symm (extChartAt (𝓡 1) t₀ t₀ + ι r))) 0 =
      mvfderiv (𝓡 1) ξ t₀ (tangentUnit1 t₀) := by
  let e := extChartAt (𝓡 1) t₀
  let cur : ℝ → N := fun r ↦ e.symm (e t₀ + ι r)
  have htarget_open : IsOpen e.target := isOpen_extChartAt_target t₀
  have h0_eq : e t₀ + ι 0 = e t₀ := by simp [ι]
  have hcur0 : cur 0 = t₀ := by simp [cur, ι, e]
  have hcur_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) cur 0 := by
    have hsymm_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) e.symm (e t₀) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) t₀).contMDiffAt
        (htarget_open.mem_nhds (mem_extChartAt_target t₀))).mdifferentiableAt (by simp)
    have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (fun r : ℝ ↦ e t₀ + ι r) 0 :=
      (contMDiff_const.add contDiff_ι.contMDiff).mdifferentiableAt (by simp)
    exact (h0_eq ▸ hsymm_at).comp 0 hlin
  have hdiff_cur : DifferentiableAt ℝ (ξ ∘ cur) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp ((hcur0 ▸ hξ).comp 0 hcur_md)
  have hderiv : mvfderiv 𝓘(ℝ, ℝ) (ξ ∘ cur) 0 1 = deriv (ξ ∘ cur) 0 := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      hdiff_cur.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
    change (1 : ℝ) • deriv (ξ ∘ cur) 0 = deriv (ξ ∘ cur) 0
    exact one_smul ℝ _
  have hV_open : IsOpen ((fun r : ℝ ↦ e t₀ + ι r) ⁻¹' e.target) :=
    htarget_open.preimage (continuous_const.add continuous_ι)
  have h0_V : (0 : ℝ) ∈ (fun r : ℝ ↦ e t₀ + ι r) ⁻¹' e.target := by
    rw [mem_preimage, h0_eq]
    exact mem_extChartAt_target t₀
  have he_cur : e ∘ cur =ᶠ[𝓝 0] fun r : ℝ ↦ e t₀ + ι r := by
    filter_upwards [hV_open.mem_nhds h0_V] with r hr
    exact e.right_inv hr
  have ht₀_chart : t₀ ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) t₀).source :=
    mem_chart_source _ t₀
  have he_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e t₀ :=
    ((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := t₀)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 1)) t₀).open_source.mem_nhds ht₀_chart)).mdifferentiableAt
      (by simp)
  have hcomp_e := mfderiv_comp_apply_of_eq 0 he_at hcur_md hcur0 1
  have hmf_e : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e t₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    TauCeti.mfderiv_extChartAt_eq_id t₀
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (e ∘ cur) 0 1 = unitTangent1 := by
    rw [he_cur.mfderiv_eq, mfderiv_eq_fderiv,
      ((hasDerivAt_ι 0).const_add (e t₀)).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    change (1 : ℝ) • unitTangent1 = unitTangent1
    exact one_smul ℝ _
  have hcur_deriv : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cur 0 1 = tangentUnit1 (cur 0) := by
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (e ∘ cur) 0 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cur 0 1 := by
      have hmf_apply (w : EuclideanSpace ℝ (Fin 1)) :
          mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e t₀ w = w := by
        rw [hmf_e]
        rfl
      exact hcomp_e.trans (hmf_apply _)
    exact h2.symm.trans h1
  have hcomp_ξ : mvfderiv 𝓘(ℝ, ℝ) (ξ ∘ cur) 0 1 =
      mvfderiv (𝓡 1) ξ t₀
        (tangentSpaceCast (𝓡 1) (cur 0) t₀ (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cur 0 1)) :=
    mvfderiv_comp_apply_of_eq 0 hξ hcur_md hcur0 1
  have hcast : tangentSpaceCast (𝓡 1) (cur 0) t₀ (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cur 0 1) =
      tangentUnit1 t₀ :=
    hcur_deriv
  rw [hderiv, hcast] at hcomp_ξ
  exact hcomp_ξ

private theorem deriv_chart_ι_coord {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {ξ : N → ℝ} {t₀ : N} (hξ : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) ξ t₀) :
    deriv (fun r : ℝ ↦ ξ ((extChartAt (𝓡 1) t₀).symm (ι r))) ((extChartAt (𝓡 1) t₀ t₀) 0) =
      mvfderiv (𝓡 1) ξ t₀ (tangentUnit1 t₀) := by
  let e := extChartAt (𝓡 1) t₀
  let p₀ : ℝ := (e t₀) 0
  have hp₀ : ι p₀ = e t₀ := ι_coord_eq (e t₀)
  have hshift : (fun r : ℝ ↦ ξ (e.symm (ι r))) =
      fun r : ℝ ↦ ξ (e.symm (e t₀ + ι (r - p₀))) := by
    ext r
    congr 2
    rw [← hp₀]
    simp only [ι]
    rw [sub_smul, add_sub_cancel]
  change deriv (fun r : ℝ ↦ ξ (e.symm (ι r))) p₀ = _
  rw [hshift]
  change deriv (fun r : ℝ ↦ (fun s : ℝ ↦ ξ (e.symm (e t₀ + ι s))) (r - p₀)) p₀ = _
  rw [deriv_comp_sub_const (fun s : ℝ ↦ ξ (e.symm (e t₀ + ι s))) p₀, sub_self]
  exact deriv_chart_add_ι_zero hξ

/-- `X₀` is a pointwise `E₁`-limit of intersections of nearby lines at `t₀`. -/
def IsPointwiseE1EnvelopeAt {N : Type*} [TopologicalSpace N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1)
    (t₀ : N) (X₀ : AmbientSpace 1) : Prop :=
  ∃ X : N → AmbientSpace 1,
    (∀ᶠ t in 𝓝[≠] t₀, X t ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀)) ∧
      Filter.Tendsto X (𝓝[≠] t₀) (𝓝 X₀)

/-- Unfolding lemma for `IsPointwiseE1EnvelopeAt`. -/
theorem isPointwiseE1EnvelopeAt_def {N : Type*} [TopologicalSpace N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1)
    (t₀ : N) (X₀ : AmbientSpace 1) :
    IsPointwiseE1EnvelopeAt φ ν t₀ X₀ ↔
      ∃ X : N → AmbientSpace 1,
        (∀ᶠ t in 𝓝[≠] t₀, X t ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀)) ∧
          Filter.Tendsto X (𝓝[≠] t₀) (𝓝 X₀) := by
  rw [IsPointwiseE1EnvelopeAt]

/-- A line family creates a pointwise `E₁`-envelope if a pointwise `E₁`-limit exists at every
parameter point. -/
def CreatesPointwiseE1Envelope {N : Type*} [TopologicalSpace N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1) : Prop :=
  ∀ t₀ : N, ∃ X₀ : AmbientSpace 1, IsPointwiseE1EnvelopeAt φ ν t₀ X₀

/-- Unfolding lemma for `CreatesPointwiseE1Envelope`. -/
theorem createsPointwiseE1Envelope_def {N : Type*} [TopologicalSpace N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1) :
    CreatesPointwiseE1Envelope φ ν ↔
      ∀ t₀ : N, ∃ X₀ : AmbientSpace 1, IsPointwiseE1EnvelopeAt φ ν t₀ X₀ := by
  rw [CreatesPointwiseE1Envelope]

/-- `f` is a smooth `E₁`-envelope if `f` is smooth and `f t₀` is a pointwise `E₁`-limit at every
parameter point `t₀`. -/
def IsSmoothE1Envelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1) (f : N → AmbientSpace 1) : Prop :=
  ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f ∧ ∀ t₀ : N, IsPointwiseE1EnvelopeAt φ ν t₀ (f t₀)

/-- Unfolding lemma for `IsSmoothE1Envelope`. -/
theorem isSmoothE1Envelope_def {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1) (f : N → AmbientSpace 1) :
    IsSmoothE1Envelope φ ν f ↔
      ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f ∧
        ∀ t₀ : N, IsPointwiseE1EnvelopeAt φ ν t₀ (f t₀) := by
  rw [IsSmoothE1Envelope]

/-- `f` is a sequential `E₁`-envelope if `f` is smooth and at every `t₀` there is a sequence
`u i → t₀` (`u i ≠ t₀`) and points
`X i ∈ hyperplane (φ (u i)) (ν (u i)) ∩ hyperplane (φ t₀) (ν t₀)` converging to `f t₀`. -/
def IsSequentialE1Envelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1) (f : N → AmbientSpace 1) : Prop :=
  ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f ∧
    ∀ t₀ : N, ∃ (u : ℕ → N) (X : ℕ → AmbientSpace 1),
      (∀ i, u i ≠ t₀) ∧
      Filter.Tendsto u Filter.atTop (𝓝 t₀) ∧
      (∀ i, X i ∈ hyperplane (φ (u i)) (ν (u i)) ∩ hyperplane (φ t₀) (ν t₀)) ∧
      Filter.Tendsto X Filter.atTop (𝓝 (f t₀))

/-- Unfolding lemma for `IsSequentialE1Envelope`. -/
theorem isSequentialE1Envelope_def {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    (φ : N → AmbientSpace 1) (ν : N → UnitSphere 1) (f : N → AmbientSpace 1) :
    IsSequentialE1Envelope φ ν f ↔
      ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f ∧
        ∀ t₀ : N, ∃ (u : ℕ → N) (X : ℕ → AmbientSpace 1),
          (∀ i, u i ≠ t₀) ∧
          Filter.Tendsto u Filter.atTop (𝓝 t₀) ∧
          (∀ i, X i ∈ hyperplane (φ (u i)) (ν (u i)) ∩ hyperplane (φ t₀) (ν t₀)) ∧
          Filter.Tendsto X Filter.atTop (𝓝 (f t₀)) := by
  rw [IsSequentialE1Envelope]

/-- Every smooth `E₁`-envelope is a sequential `E₁`-envelope. -/
theorem IsSmoothE1Envelope.isSequentialE1Envelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hf : IsSmoothE1Envelope φ ν f) :
    IsSequentialE1Envelope φ ν f := by
  refine ⟨hf.1, fun t₀ ↦ ?_⟩
  obtain ⟨X, hX_ev, hX_lim⟩ := hf.2 t₀
  obtain ⟨u₀, hu₀_ne, hu₀_lim⟩ := exists_tendsto_nhdsNE t₀
  have hu₀_ne_lim : Filter.Tendsto u₀ Filter.atTop (𝓝[≠] t₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu₀_lim, Filter.Eventually.of_forall hu₀_ne⟩
  have hmem_ev : ∀ᶠ i in Filter.atTop,
      X (u₀ i) ∈ hyperplane (φ (u₀ i)) (ν (u₀ i)) ∩ hyperplane (φ t₀) (ν t₀) :=
    hu₀_ne_lim.eventually hX_ev
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hmem_ev
  refine ⟨fun i ↦ u₀ (i + K), fun i ↦ X (u₀ (i + K)),
    fun i ↦ hu₀_ne (i + K),
    hu₀_lim.comp (Filter.tendsto_add_atTop_nat K),
    fun i ↦ hK (i + K) (Nat.le_add_left K i),
    (hX_lim.comp hu₀_ne_lim).comp (Filter.tendsto_add_atTop_nat K)⟩

/-- Every sequential `E₁`-envelope with smooth normal map is an `E₂`-envelope. -/
theorem isEnvelope_of_isSequentialE1Envelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) (hf : IsSequentialE1Envelope φ ν f) :
    IsEnvelope φ ν f := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hf_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ f := hf.1
  have hmem : ∀ t₀ : N, f t₀ ∈ hyperplane (φ t₀) (ν t₀) := by
    intro t₀
    obtain ⟨u, X, _, _, hX_mem, hX_lim⟩ := hf.2 t₀
    have hinner : ∀ i, ⟪X i - φ t₀, (ν t₀ : AmbientSpace 1)⟫_ℝ = 0 :=
      fun i ↦ mem_hyperplane_iff.mp (hX_mem i).2
    have hcont : Continuous fun w : AmbientSpace 1 ↦ ⟪w - φ t₀, (ν t₀ : AmbientSpace 1)⟫_ℝ :=
      (continuous_id.sub continuous_const).inner continuous_const
    have hlim : Filter.Tendsto (fun i ↦ ⟪X i - φ t₀, (ν t₀ : AmbientSpace 1)⟫_ℝ)
        Filter.atTop (𝓝 ⟪f t₀ - φ t₀, (ν t₀ : AmbientSpace 1)⟫_ℝ) :=
      (hcont.tendsto (f t₀)).comp hX_lim
    have hlim0 : Filter.Tendsto (fun i ↦ ⟪X i - φ t₀, (ν t₀ : AmbientSpace 1)⟫_ℝ)
        Filter.atTop (𝓝 0) := by
      simp only [hinner]
      exact tendsto_const_nhds
    exact mem_hyperplane_iff.mpr (tendsto_nhds_unique hlim hlim0)
  refine ⟨hmem, ⟨hf_smooth, hν, fun t₀ v ↦ ?_⟩⟩
  obtain ⟨u, X, hu_ne, hu_lim, hX_mem, hX_lim⟩ := hf.2 t₀
  let e := extChartAt (𝓡 1) t₀
  let s : ℕ → ℝ := fun i ↦ (e (u i) - e t₀) 0
  have he_src_ev : ∀ᶠ i in Filter.atTop, u i ∈ e.source :=
    hu_lim.eventually (extChartAt_source_mem_nhds t₀)
  have hs_ne_ev : ∀ᶠ i in Filter.atTop, s i ≠ 0 := by
    filter_upwards [he_src_ev] with i hi
    intro hs0
    have he_eq : e (u i) = e t₀ := by
      ext j
      fin_cases j
      simpa [s] using sub_eq_zero.mp hs0
    exact hu_ne i (e.injOn hi (mem_extChartAt_source t₀) he_eq)
  have hs_lim : Filter.Tendsto s Filter.atTop (𝓝 0) := by
    have he_cont : ContinuousAt e t₀ := continuousAt_extChartAt t₀
    have hsub : Filter.Tendsto (fun i ↦ e (u i) - e t₀) Filter.atTop (𝓝 0) := by
      simpa using (he_cont.tendsto.comp hu_lim).sub_const (e t₀)
    have hproj :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.tendsto 0
    exact (hproj.comp hsub).congr fun i ↦ by simp [s]
  have hs_ne_lim : Filter.Tendsto s Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs_lim, hs_ne_ev⟩
  let g : ℝ → AmbientSpace 1 := fun r ↦ f (e.symm (e t₀ + ι r))
  let n_curve : ℝ → AmbientSpace 1 := fun r ↦ (ν (e.symm (e t₀ + ι r)) : AmbientSpace 1)
  let η_curve : ℝ → ℝ := fun r ↦ ⟪g r, n_curve r⟫_ℝ
  have hcurve_diff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1)
      (fun r : ℝ ↦ e.symm (e t₀ + ι r)) 0 := by
    have h0_eq : e t₀ + ι 0 = e t₀ := by simp [ι]
    have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) e.symm (e t₀) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) t₀).contMDiffAt
        ((isOpen_extChartAt_target t₀).mem_nhds (mem_extChartAt_target t₀))).mdifferentiableAt
        (by simp)
    have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (fun r : ℝ ↦ e t₀ + ι r) 0 :=
      (contMDiff_const.add contDiff_ι.contMDiff).mdifferentiableAt (by simp)
    exact (h0_eq ▸ hsymm).comp 0 hlin
  have hcoe_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ (ν t : AmbientSpace 1)) :=
    contMDiff_coe_sphere.comp hν
  have h0_pt : e.symm (e t₀ + ι 0) = t₀ := by simp [ι, e]
  have hf0 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1) f t₀ :=
    (hf_smooth t₀).mdifferentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientSpace 1)
        (f ∘ fun r : ℝ ↦ e.symm (e t₀ + ι r)) 0 :=
      (h0_pt ▸ hf0).comp 0 hcurve_diff
    exact mdifferentiableAt_iff_differentiableAt.mp h1
  have hn_diff : DifferentiableAt ℝ n_curve 0 := by
    have hn0 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
        (fun t ↦ (ν t : AmbientSpace 1)) t₀ :=
      (hcoe_smooth t₀).mdifferentiableAt (by simp)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, AmbientSpace 1)
        ((fun t ↦ (ν t : AmbientSpace 1)) ∘ fun r : ℝ ↦ e.symm (e t₀ + ι r)) 0 :=
      (h0_pt ▸ hn0).comp 0 hcurve_diff
    exact mdifferentiableAt_iff_differentiableAt.mp h1
  have hη_diff : HasDerivAt η_curve
      (⟪deriv g 0, n_curve 0⟫_ℝ + ⟪g 0, deriv n_curve 0⟫_ℝ) 0 :=
    (hg_diff.hasDerivAt.inner ℝ hn_diff.hasDerivAt).congr_deriv (add_comm _ _)
  have hslope_eq : ∀ᶠ i in Filter.atTop,
      slope η_curve 0 (s i) = ⟪X i, slope n_curve 0 (s i)⟫_ℝ := by
    filter_upwards [he_src_ev, hs_ne_ev] with i hi _
    have hpt : e.symm (e t₀ + ι (s i)) = u i := by
      have heu : e t₀ + ι (s i) = e (u i) := by
        ext j
        fin_cases j
        simp [s, ι_apply_zero]
      rw [heu, e.left_inv hi]
    have hη_i : η_curve (s i) = ⟪X i, (ν (u i) : AmbientSpace 1)⟫_ℝ := by
      simp only [η_curve, g, n_curve, hpt]
      have hfu := mem_hyperplane_iff_inner_eq.mp (hmem (u i))
      have hXu := mem_hyperplane_iff_inner_eq.mp (hX_mem i).1
      exact hfu.trans hXu.symm
    have hη_0 : η_curve 0 = ⟪X i, (ν t₀ : AmbientSpace 1)⟫_ℝ := by
      simp only [η_curve, g, n_curve, h0_pt]
      have hft := mem_hyperplane_iff_inner_eq.mp (hmem t₀)
      have hXt := mem_hyperplane_iff_inner_eq.mp (hX_mem i).2
      exact hft.trans hXt.symm
    have hn_i : n_curve (s i) = (ν (u i) : AmbientSpace 1) := by simp [n_curve, hpt]
    have hn_0 : n_curve 0 = (ν t₀ : AmbientSpace 1) := by simp [n_curve, h0_pt]
    rw [slope_def_field, slope_def_module, sub_zero, hη_i, hη_0, hn_i, hn_0,
      real_inner_smul_right, inner_sub_right, div_eq_inv_mul]
  have hlhs_lim : Filter.Tendsto (fun i ↦ slope η_curve 0 (s i))
      Filter.atTop (𝓝 (⟪deriv g 0, n_curve 0⟫_ℝ + ⟪g 0, deriv n_curve 0⟫_ℝ)) :=
    hη_diff.tendsto_slope.comp hs_ne_lim
  have hrhs_lim : Filter.Tendsto (fun i ↦ ⟪X i, slope n_curve 0 (s i)⟫_ℝ)
      Filter.atTop (𝓝 ⟪f t₀, deriv n_curve 0⟫_ℝ) :=
    hX_lim.inner (hn_diff.hasDerivAt.tendsto_slope.comp hs_ne_lim)
  have hlhs_lim' : Filter.Tendsto (fun i ↦ slope η_curve 0 (s i))
      Filter.atTop (𝓝 ⟪f t₀, deriv n_curve 0⟫_ℝ) :=
    hrhs_lim.congr' (hslope_eq.mono fun _ h ↦ h.symm)
  have heq_lim := tendsto_nhds_unique hlhs_lim hlhs_lim'
  have hg0 : g 0 = f t₀ := by simp [g, h0_pt]
  have hn0 : n_curve 0 = (ν t₀ : AmbientSpace 1) := by simp [n_curve, h0_pt]
  rw [hg0, hn0] at heq_lim
  have hderiv_orth : ⟪deriv g 0, (ν t₀ : AmbientSpace 1)⟫_ℝ = 0 := by linarith
  have hdg_eq : deriv g 0 = mvfderiv (𝓡 1) f t₀ (tangentUnit1 t₀) :=
    deriv_chart_add_ι_zero hf0
  rw [hdg_eq] at hderiv_orth
  rw [clm_tangentSpace_one_apply (mvfderiv (𝓡 1) f t₀) v, real_inner_smul_left,
    hderiv_orth, mul_zero]

/-- Every smooth `E₁`-envelope with smooth normal map is an `E₂`-envelope. -/
theorem isEnvelope_of_isSmoothE1Envelope {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) (hf : IsSmoothE1Envelope φ ν f) :
    IsEnvelope φ ν f :=
  isEnvelope_of_isSequentialE1Envelope hν hf.isSequentialE1Envelope

end E1Envelopes

/-! ### Repaired Theorem 1 (3): `(E₂) ⇒ (E₁)` and immersion equivalence -/

section RepairedTheorem1Part3

private theorem mvfderiv_unitVecAngle_unitTangent1_ne_zero {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {ν : N → UnitSphere 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) {U : Set N} {Θ : N → ℝ} (hU : IsOpen U)
    (hΘ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ U)
    (hνU : ∀ t ∈ U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t)) {t : N} (ht : t ∈ U)
    (hreg : mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0) :
    mvfderiv (𝓡 1) Θ t (tangentUnit1 t) ≠ 0 := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  intro h0
  apply hreg
  ext v
  have hinj : Function.Injective
      (mvfderiv (𝓡 1) ((↑) : UnitSphere 1 → AmbientSpace 1) (ν t)) :=
    injective_mvfderiv_subtypeVal_sphere (ν t)
  have hcoe_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
      ((↑) : UnitSphere 1 → AmbientSpace 1) (ν t) :=
    (contMDiff_coe_sphere (n := 1) (m := ∞) (ν t)).mdifferentiableAt (by simp)
  have hν_at : MDifferentiableAt (𝓡 1) (𝓡 1) ν t := (hν t).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp_apply t hcoe_at hν_at v
  have hΘv0 : mvfderiv (𝓡 1) Θ t v = 0 := by
    rw [clm_tangentSpace_one_apply (mvfderiv (𝓡 1) Θ t) v, h0, smul_zero]
  change mvfderiv (𝓡 1) (fun y ↦ (ν y : AmbientSpace 1)) t v = _ at hcomp
  rw [mvfderiv_unitVecAngle_comp hU hΘ hνU ht v, hΘv0, zero_smul] at hcomp
  simpa using hinj (hcomp.symm.trans (map_zero _).symm)

private theorem deriv_chart_curve_eq_smul {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    (t₀ t : N) (ht : t ∈ (extChartAt (𝓡 1) t₀).source) :
    ∃ w : ℝ, w ≠ 0 ∧
      ∀ (ξ : N → ℝ), MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) ξ t →
        deriv (fun r : ℝ ↦ ξ ((extChartAt (𝓡 1) t₀).symm (ι r))) ((extChartAt (𝓡 1) t₀ t) 0) =
          w * mvfderiv (𝓡 1) ξ t (tangentUnit1 t) := by
  let e := extChartAt (𝓡 1) t₀
  let r₀ : ℝ := (e t) 0
  let cur : ℝ → N := fun r ↦ e.symm (ι r)
  have htarget_open : IsOpen e.target := isOpen_extChartAt_target t₀
  have hιr₀ : ι r₀ = e t := ι_coord_eq (e t)
  have hcur_r₀ : cur r₀ = t := by simp [cur, hιr₀, e.left_inv ht]
  have hcur_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) cur r₀ := by
    have hzt : ι r₀ ∈ e.target := hιr₀ ▸ e.map_source ht
    have hsymm_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) e.symm (ι r₀) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) t₀).contMDiffAt
        (htarget_open.mem_nhds hzt)).mdifferentiableAt (by simp)
    exact hsymm_at.comp r₀ (contDiff_ι.contMDiff.mdifferentiableAt (by simp))
  let vT : TangentSpace (𝓡 1) t :=
    tangentSpaceCast (𝓡 1) (cur r₀) t (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cur r₀ 1)
  have hvT_ne : vT ≠ 0 := by
    intro hv0
    have hV_open : IsOpen (ι ⁻¹' e.target) := htarget_open.preimage continuous_ι
    have hr₀_V : r₀ ∈ ι ⁻¹' e.target := by simpa [hιr₀] using e.map_source ht
    have he_cur : e ∘ cur =ᶠ[𝓝 r₀] ι := by
      filter_upwards [hV_open.mem_nhds hr₀_V] with r hr
      exact e.right_inv hr
    have ht_chart : t ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) t₀).source := by
      rwa [← extChartAt_source (I := 𝓡 1) t₀]
    have he_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) e t :=
      ((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := t₀)).contMDiffAt
        ((chartAt (EuclideanSpace ℝ (Fin 1)) t₀).open_source.mem_nhds ht_chart)).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp_of_eq he_at hcur_md hcur_r₀
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (e ∘ cur) r₀ 1 = unitTangent1 := by
      rw [he_cur.mfderiv_eq, mfderiv_eq_fderiv, (hasDerivAt_ι r₀).hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      change (1 : ℝ) • unitTangent1 = unitTangent1
      exact one_smul ℝ _
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (e ∘ cur) r₀ 1 = 0 := by
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have hv' : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cur r₀ 1 = 0 := by
        simpa [vT, hcur_r₀] using hv0
      rw [hv', map_zero]
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (h1.symm.trans h2)
    change unitTangent1 0 = (0 : ℝ) at h0
    rw [unitTangent1_apply_zero] at h0
    exact one_ne_zero h0
  let w : ℝ := tangentCoord vT
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hvT_ne
    let vTE : EuclideanSpace ℝ (Fin 1) := vT
    have hveq : vT = w • tangentUnit1 t := eq_smul_unitTangent1 vTE
    exact hveq.trans (by simp [h0])
  refine ⟨w, hw_ne, fun ξ hξ ↦ ?_⟩
  have hcomp := mvfderiv_comp_apply_of_eq r₀ hξ hcur_md hcur_r₀ 1
  have hdiff_cur : DifferentiableAt ℝ (ξ ∘ cur) r₀ :=
    mdifferentiableAt_iff_differentiableAt.mp ((hcur_r₀ ▸ hξ).comp r₀ hcur_md)
  have hderiv : mvfderiv 𝓘(ℝ, ℝ) (ξ ∘ cur) r₀ 1 = deriv (ξ ∘ cur) r₀ := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      hdiff_cur.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
    change (1 : ℝ) • deriv (ξ ∘ cur) r₀ = deriv (ξ ∘ cur) r₀
    exact one_smul ℝ _
  change mvfderiv 𝓘(ℝ, ℝ) (ξ ∘ cur) r₀ 1 = mvfderiv (𝓡 1) ξ t vT at hcomp
  rw [hderiv, clm_tangentSpace_one_apply (mvfderiv (𝓡 1) ξ t) vT, smul_eq_mul] at hcomp
  exact hcomp

/-- At any regular point of `ν`, an `E₂`-envelope is a pointwise `E₁`-envelope: nearby lines
`hyperplane (φ t) (ν t)` and `hyperplane (φ t₀) (ν t₀)` intersect at a unique point `J t`, and
`J t → f t₀` as `t → t₀` (`t ≠ t₀`). -/
theorem isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hf : IsEnvelope φ ν f) {t₀ : N} (hreg : mfderiv (𝓡 1) (𝓡 1) ν t₀ ≠ 0) :
    (∀ᶠ t in 𝓝[≠] t₀,
      ∃! X : AmbientSpace 1, X ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀)) ∧
    (∀ J : N → AmbientSpace 1,
      (∀ᶠ t in 𝓝[≠] t₀, J t ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀)) →
      Filter.Tendsto J (𝓝[≠] t₀) (𝓝 (f t₀))) ∧
    IsPointwiseE1EnvelopeAt φ ν t₀ (f t₀) ∧
    (∀ X₀ : AmbientSpace 1, IsPointwiseE1EnvelopeAt φ ν t₀ X₀ → X₀ = f t₀) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  obtain ⟨U, Θ, hU, ht₀U, hΘ, hνU⟩ := exists_smooth_angle_lift hf.smooth_ν t₀
  have hΘ_deriv_ne : mvfderiv (𝓡 1) Θ t₀ ≠ 0 := by
    intro h0
    refine mvfderiv_unitVecAngle_unitTangent1_ne_zero hf.smooth_ν hU hΘ hνU ht₀U hreg ?_
    rw [h0, zero_apply]
  let e := extChartAt (𝓡 1) t₀
  let p₀ : ℝ := (e t₀) 0
  let θ : ℝ → ℝ := fun r ↦ Θ (e.symm (ι r))
  let γ_chart : ℝ → ℝ := fun r ↦ supportFn φ ν (e.symm (ι r))
  let V : Set ℝ := ι ⁻¹' (e.target ∩ e.symm ⁻¹' U)
  have htarget_open : IsOpen e.target := isOpen_extChartAt_target t₀
  have hV_open : IsOpen V :=
    ((continuousOn_extChartAt_symm t₀).isOpen_inter_preimage htarget_open hU).preimage
      continuous_ι
  have hp₀_ι : ι p₀ = e t₀ := ι_coord_eq (e t₀)
  have hp₀_V : p₀ ∈ V := by
    simp only [V, mem_preimage, mem_inter_iff, hp₀_ι]
    exact ⟨mem_extChartAt_target t₀, by simpa [e, extChartAt_to_inv] using ht₀U⟩
  have hθ_cd : ContDiffOn ℝ ∞ θ V := by
    have hsymm_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) ∞ e.symm e.target :=
      contMDiffOn_extChartAt_symm (I := 𝓡 1) t₀
    have hcomp1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
        (Θ ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
      hΘ.comp (hsymm_cd.mono inter_subset_left) fun _ hy ↦ hy.2
    exact contMDiffOn_iff_contDiffOn.mp
      (hcomp1.comp contDiff_ι.contMDiff.contMDiffOn fun _ hr ↦ hr)
  have hθ_deriv_ne : deriv θ p₀ ≠ 0 := by
    have hΘ_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) Θ t₀ :=
      (hΘ.contMDiffAt (hU.mem_nhds ht₀U)).mdifferentiableAt (by simp)
    have h1 : mvfderiv (𝓡 1) Θ t₀ (tangentUnit1 t₀) = deriv θ p₀ :=
      (deriv_chart_ι_coord hΘ_at).symm
    rw [← h1]
    intro h0
    apply hΘ_deriv_ne
    ext v
    rw [clm_tangentSpace_one_apply (mvfderiv (𝓡 1) Θ t₀) v, h0, smul_zero, zero_apply]
  have hθ_deriv_cont : ContinuousAt (deriv θ) p₀ :=
    ((hθ_cd.deriv_of_isOpen hV_open (m := ∞) (n := ∞) (by simp)).continuousOn).continuousAt
      (hV_open.mem_nhds hp₀_V)
  have hθ_cont : ContinuousAt θ p₀ := hθ_cd.continuousOn.continuousAt (hV_open.mem_nhds hp₀_V)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_V⟩ := Metric.isOpen_iff.mp hV_open p₀ hp₀_V
  obtain ⟨δ₂, hδ₂_pos, hδ₂_pi⟩ := Metric.continuousAt_iff.mp hθ_cont Real.pi Real.pi_pos
  have h_inj_nhds : ∃ δ > 0, Metric.ball p₀ δ ⊆ V ∧
      (∀ r ∈ Metric.ball p₀ δ, |θ r - θ p₀| < Real.pi) ∧
      Set.InjOn θ (Metric.ball p₀ δ) := by
    rcases lt_or_gt_of_ne hθ_deriv_ne with hneg | hpos
    · obtain ⟨δ₃, hδ₃_pos, hδ₃_neg⟩ :=
        Metric.continuousAt_iff.mp hθ_deriv_cont (-deriv θ p₀) (neg_pos.mpr hneg)
      let δ := min δ₁ (min δ₂ δ₃)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
      refine ⟨δ, hδ_pos, (Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_V,
        fun r hr ↦ hδ₂_pi (lt_of_lt_of_le hr (min_le_right _ _ |>.trans (min_le_left _ _))), ?_⟩
      have hanti : StrictAntiOn θ (Metric.ball p₀ δ) := by
        refine strictAntiOn_of_deriv_neg (convex_ball p₀ δ)
          (hθ_cd.continuousOn.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_V))
          fun r hr ↦ ?_
        have hr₃ : dist r p₀ < δ₃ := lt_of_lt_of_le (interior_subset hr)
          (min_le_right _ _ |>.trans (min_le_right _ _))
        have hdist := Real.dist_eq (deriv θ r) (deriv θ p₀) ▸ hδ₃_neg hr₃
        linarith [(abs_lt.mp hdist).2]
      exact hanti.injOn
    · obtain ⟨δ₃, hδ₃_pos, hδ₃_pos'⟩ :=
        Metric.continuousAt_iff.mp hθ_deriv_cont (deriv θ p₀) hpos
      let δ := min δ₁ (min δ₂ δ₃)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
      refine ⟨δ, hδ_pos, (Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_V,
        fun r hr ↦ hδ₂_pi (lt_of_lt_of_le hr (min_le_right _ _ |>.trans (min_le_left _ _))), ?_⟩
      have hmono : StrictMonoOn θ (Metric.ball p₀ δ) := by
        refine strictMonoOn_of_deriv_pos (convex_ball p₀ δ)
          (hθ_cd.continuousOn.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_V))
          fun r hr ↦ ?_
        have hr₃ : dist r p₀ < δ₃ := lt_of_lt_of_le (interior_subset hr)
          (min_le_right _ _ |>.trans (min_le_right _ _))
        have hdist := Real.dist_eq (deriv θ r) (deriv θ p₀) ▸ hδ₃_pos' hr₃
        linarith [(abs_lt.mp hdist).1]
      exact hmono.injOn
  obtain ⟨δ, hδ_pos, hδ_V, hδ_pi, hδ_inj⟩ := h_inj_nhds
  let W : Set N := e.source ∩ (fun t : N ↦ (e t) 0) ⁻¹' Metric.ball p₀ δ
  have hW_open : IsOpen W := by
    have hcont_coord : ContinuousOn (fun t : N ↦ (e t) 0) e.source :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        ℝ).continuous.comp_continuousOn (continuousOn_extChartAt t₀)
    exact hcont_coord.isOpen_inter_preimage (isOpen_extChartAt_source t₀)
      (Metric.isOpen_ball (x := p₀) (ε := δ))
  have ht₀W : t₀ ∈ W := ⟨mem_extChartAt_source t₀, by simp [p₀, hδ_pos]⟩
  have hW_U : ∀ t ∈ W, t ∈ U := by
    intro t ht
    have hV : (e t) 0 ∈ V := hδ_V ht.2
    simp only [V, mem_preimage, mem_inter_iff, ι_coord_eq (e t)] at hV
    rw [← e.left_inv ht.1]
    exact hV.2
  have hW_sin_ne : ∀ t ∈ W, t ≠ t₀ → Real.sin (Θ t - Θ t₀) ≠ 0 := by
    intro t ht hne hsin
    have hθt : θ ((e t) 0) = Θ t := by simp [θ, ι_coord_eq (e t), e.left_inv ht.1]
    have hθt₀ : θ p₀ = Θ t₀ := by simp [θ, hp₀_ι, e]
    have hpi : |Θ t - Θ t₀| < Real.pi := by
      rw [← hθt, ← hθt₀]
      exact hδ_pi ((e t) 0) ht.2
    have hzero : Θ t - Θ t₀ = 0 := eq_zero_of_sin_eq_zero_of_abs_lt_pi hsin hpi
    have hθeq : θ ((e t) 0) = θ p₀ := by linarith [hθt, hθt₀, hzero]
    have hcoord_eq : (e t) 0 = p₀ := hδ_inj ht.2 (by simp [p₀, hδ_pos]) hθeq
    have he_eq : e t = e t₀ := by ext j; fin_cases j; exact hcoord_eq
    exact hne (e.injOn ht.1 (mem_extChartAt_source t₀) he_eq)
  have hinter_iff (t : N) (htU : t ∈ U) (hsin : Real.sin (Θ t - Θ t₀) ≠ 0) (X : AmbientSpace 1) :
      X ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀) ↔
        X = (-(supportFn φ ν t - supportFn φ ν t₀ * Real.cos (Θ t - Θ t₀)) /
          Real.sin (Θ t - Θ t₀)) • tauVecAngle (Θ t₀) +
          supportFn φ ν t₀ • (ν t₀ : AmbientSpace 1) := by
    let xτ := ⟪X, tauVecAngle (Θ t₀)⟫_ℝ
    let xν := ⟪X, (ν t₀ : AmbientSpace 1)⟫_ℝ
    have hX : X = xτ • tauVecAngle (Θ t₀) + xν • (ν t₀ : AmbientSpace 1) := by
      dsimp only [xτ, xν]
      rw [hνU t₀ ht₀U]
      exact ambientSpace_one_eq_tau_add_unitVecAngle X (Θ t₀)
    constructor
    · rintro ⟨ht_mem, ht₀_mem⟩
      have hxν : xν = supportFn φ ν t₀ := by
        dsimp only [xν]
        rw [supportFn_apply]
        exact mem_hyperplane_iff_inner_eq.mp ht₀_mem
      have ht_inner : ⟪X, (ν t : AmbientSpace 1)⟫_ℝ = supportFn φ ν t := by
        rw [supportFn_apply]
        exact mem_hyperplane_iff_inner_eq.mp ht_mem
      rw [hX, hxν, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hνU t htU, hνU t₀ ht₀U, inner_tauVecAngle_unitVecAngle_diff,
        inner_unitVecAngle_unitVecAngle] at ht_inner
      have hxτ : xτ = -(supportFn φ ν t - supportFn φ ν t₀ * Real.cos (Θ t - Θ t₀)) /
          Real.sin (Θ t - Θ t₀) := by
        field_simp [hsin]
        linarith
      rw [hX, hxτ, hxν]
    · rintro rfl
      refine ⟨mem_hyperplane_iff_inner_eq.mpr ?_, mem_hyperplane_iff_inner_eq.mpr ?_⟩
      · simp only [inner_add_left, real_inner_smul_left, hνU t htU, hνU t₀ ht₀U,
          inner_tauVecAngle_unitVecAngle_diff, inner_unitVecAngle_unitVecAngle, supportFn_apply]
        field_simp [hsin]
        ring
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hνU t₀ ht₀U,
          inner_tauVecAngle_unitVecAngle, ← hνU t₀ ht₀U, unitSphere_inner_self, mul_zero,
          mul_one, zero_add, supportFn_apply]
  have ha : ∀ᶠ t in 𝓝[≠] t₀,
      ∃! X : AmbientSpace 1, X ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hW_open.mem_nhds ht₀W] with t ht hne
    let X₀ := (-(supportFn φ ν t - supportFn φ ν t₀ * Real.cos (Θ t - Θ t₀)) /
      Real.sin (Θ t - Θ t₀)) • tauVecAngle (Θ t₀) +
      supportFn φ ν t₀ • (ν t₀ : AmbientSpace 1)
    exact ⟨X₀, (hinter_iff t (hW_U t ht) (hW_sin_ne t ht hne) X₀).mpr rfl,
      fun X hX ↦ (hinter_iff t (hW_U t ht) (hW_sin_ne t ht hne) X).mp hX⟩
  let xτ_fun : N → ℝ := fun t ↦
    -(supportFn φ ν t - supportFn φ ν t₀ * Real.cos (Θ t - Θ t₀)) / Real.sin (Θ t - Θ t₀)
  have hxτ_lim : Filter.Tendsto xτ_fun (𝓝[≠] t₀) (𝓝 ⟪f t₀, tauVecAngle (Θ t₀)⟫_ℝ) := by
    have he_tend : Filter.Tendsto (fun t : N ↦ (e t) 0) (𝓝[≠] t₀) (𝓝[≠] p₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : N ↦ (e t) 0) t₀ :=
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
            ℝ).continuous.continuousAt.comp (continuousAt_extChartAt t₀)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [hW_open.mem_nhds ht₀W] with t ht hne hcoord
        apply hne
        have he_eq : e t = e t₀ := by ext j; fin_cases j; exact hcoord
        exact e.injOn ht.1 (mem_extChartAt_source t₀) he_eq
    let g_coord : ℝ → ℝ := fun r ↦
      -(γ_chart r - γ_chart p₀ * Real.cos (θ r - θ p₀)) / Real.sin (θ r - θ p₀)
    have h_eq_ev : xτ_fun =ᶠ[𝓝[≠] t₀] fun t ↦ g_coord ((e t) 0) := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hW_open.mem_nhds ht₀W] with t ht _
      dsimp only [xτ_fun, g_coord, γ_chart, θ]
      rw [ι_coord_eq (e t), e.left_inv ht.1, hp₀_ι, e.left_inv (mem_extChartAt_source t₀)]
    have hγ_smooth := hf.smooth_supportFn
    have hγ_chart_diff : DifferentiableAt ℝ γ_chart p₀ := by
      have hγ_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (supportFn φ ν) t₀ :=
        (hγ_smooth t₀).mdifferentiableAt (by simp)
      have hsymm_at : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) e.symm (e t₀) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) t₀).contMDiffAt
          (htarget_open.mem_nhds (mem_extChartAt_target t₀))).mdifferentiableAt (by simp)
      have hleft : e.symm (e t₀) = t₀ := e.left_inv (mem_extChartAt_source t₀)
      have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ)
          (supportFn φ ν ∘ e.symm) (e t₀) :=
        (hleft ▸ hγ_at).comp (e t₀) hsymm_at
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ_chart p₀ :=
        (hp₀_ι ▸ h1).comp p₀ (contDiff_ι.contMDiff.mdifferentiableAt (by simp))
      exact mdifferentiableAt_iff_differentiableAt.mp h2
    have hθ_chart_diff : DifferentiableAt ℝ θ p₀ :=
      (hθ_cd.differentiableOn (by simp)).differentiableAt (hV_open.mem_nhds hp₀_V)
    have hγ_deriv : deriv γ_chart p₀ = -⟪f t₀, tauVecAngle (Θ t₀)⟫_ℝ * deriv θ p₀ := by
      have hdecomp :=
        (fact5_2_envelope_decomp hU hΘ hνU hf ht₀U (tangentUnit1 t₀)).2
      have h1 : mvfderiv (𝓡 1) (supportFn φ ν) t₀ (tangentUnit1 t₀) = deriv γ_chart p₀ :=
        (deriv_chart_ι_coord ((hγ_smooth t₀).mdifferentiableAt (by simp))).symm
      have h2 : mvfderiv (𝓡 1) Θ t₀ (tangentUnit1 t₀) = deriv θ p₀ :=
        (deriv_chart_ι_coord
          ((hΘ.contMDiffAt (hU.mem_nhds ht₀U)).mdifferentiableAt (by simp))).symm
      rw [h1, h2] at hdecomp
      exact hdecomp
    have hθ_ne_lim : Filter.Tendsto (fun r ↦ θ r - θ p₀) (𝓝[≠] p₀) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (hθ_cont.tendsto.sub_const (θ p₀)).mono_left nhdsWithin_le_nhds
      · rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with r hr hr_ne hsub0
        exact hr_ne (hδ_inj hr (Metric.mem_ball_self hδ_pos) (sub_eq_zero.mp hsub0))
    have h_u_div_sin :
        Filter.Tendsto (fun r ↦ (θ r - θ p₀) / Real.sin (θ r - θ p₀)) (𝓝[≠] p₀) (𝓝 1) := by
      have hinv := (Real.tendsto_sin_div_nhdsNE_zero.inv₀ one_ne_zero).comp hθ_ne_lim
      simpa [Function.comp_def, inv_div, div_self one_ne_zero] using hinv
    have h_cos_div_u :
        Filter.Tendsto (fun r ↦ (1 - Real.cos (θ r - θ p₀)) / (θ r - θ p₀)) (𝓝[≠] p₀) (𝓝 0) :=
      Real.tendsto_one_sub_cos_div_nhdsNE_zero.comp hθ_ne_lim
    have h_slopes :
        Filter.Tendsto (fun r ↦ slope γ_chart p₀ r / slope θ p₀ r) (𝓝[≠] p₀)
          (𝓝 (deriv γ_chart p₀ / deriv θ p₀)) :=
      (hγ_chart_diff.hasDerivAt.tendsto_slope).div
        (hθ_chart_diff.hasDerivAt.tendsto_slope) hθ_deriv_ne
    have h_g_tend : Filter.Tendsto g_coord (𝓝[≠] p₀) (𝓝 ⟪f t₀, tauVecAngle (Θ t₀)⟫_ℝ) := by
      have h_alg : (fun r ↦ -(slope γ_chart p₀ r / slope θ p₀ r) *
          ((θ r - θ p₀) / Real.sin (θ r - θ p₀)) -
          γ_chart p₀ * ((1 - Real.cos (θ r - θ p₀)) / (θ r - θ p₀)) *
          ((θ r - θ p₀) / Real.sin (θ r - θ p₀))) =ᶠ[𝓝[≠] p₀] g_coord := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with r hr hr_ne
        have hr_sub : r - p₀ ≠ 0 := sub_ne_zero.mpr hr_ne
        have hu_ne : θ r - θ p₀ ≠ 0 :=
          fun h ↦ hr_ne (hδ_inj hr (Metric.mem_ball_self hδ_pos) (sub_eq_zero.mp h))
        have hsin_ne : Real.sin (θ r - θ p₀) ≠ 0 :=
          fun hsin ↦ hu_ne (eq_zero_of_sin_eq_zero_of_abs_lt_pi hsin (hδ_pi r hr))
        simp only [slope_def_field, g_coord]
        field_simp [hr_sub, hu_ne, hsin_ne]
        ring
      have hlim_expr : Filter.Tendsto
          (fun r ↦ -(slope γ_chart p₀ r / slope θ p₀ r) *
            ((θ r - θ p₀) / Real.sin (θ r - θ p₀)) -
            γ_chart p₀ * ((1 - Real.cos (θ r - θ p₀)) / (θ r - θ p₀)) *
            ((θ r - θ p₀) / Real.sin (θ r - θ p₀)))
          (𝓝[≠] p₀)
          (𝓝 (-(deriv γ_chart p₀ / deriv θ p₀) * 1 - γ_chart p₀ * 0 * 1)) :=
        ((h_slopes.neg).mul h_u_div_sin).sub
          ((tendsto_const_nhds.mul h_cos_div_u).mul h_u_div_sin)
      have hval : -(deriv γ_chart p₀ / deriv θ p₀) * 1 - γ_chart p₀ * 0 * 1 =
          ⟪f t₀, tauVecAngle (Θ t₀)⟫_ℝ := by
        rw [hγ_deriv]
        field_simp [hθ_deriv_ne]
        ring
      rw [hval] at hlim_expr
      exact hlim_expr.congr' h_alg
    exact (h_g_tend.comp he_tend).congr' (h_eq_ev.mono fun _ h ↦ h.symm)
  have hb : ∀ J : N → AmbientSpace 1,
      (∀ᶠ t in 𝓝[≠] t₀, J t ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀)) →
      Filter.Tendsto J (𝓝[≠] t₀) (𝓝 (f t₀)) := by
    intro J hJ_ev
    have hJ_eq : J =ᶠ[𝓝[≠] t₀]
        fun t ↦ xτ_fun t • tauVecAngle (Θ t₀) + supportFn φ ν t₀ • (ν t₀ : AmbientSpace 1) := by
      have hW_ev : ∀ᶠ t in 𝓝[≠] t₀, t ∈ W := nhdsWithin_le_nhds (hW_open.mem_nhds ht₀W)
      have hne_ev : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := eventually_mem_nhdsWithin
      filter_upwards [hJ_ev, hW_ev, hne_ev] with t hJt ht hne
      exact (hinter_iff t (hW_U t ht) (hW_sin_ne t ht hne) (J t)).mp hJt
    have hlim_rhs : Filter.Tendsto
        (fun t ↦ xτ_fun t • tauVecAngle (Θ t₀) + supportFn φ ν t₀ • (ν t₀ : AmbientSpace 1))
        (𝓝[≠] t₀)
        (𝓝 (⟪f t₀, tauVecAngle (Θ t₀)⟫_ℝ • tauVecAngle (Θ t₀) +
          supportFn φ ν t₀ • (ν t₀ : AmbientSpace 1))) :=
      (hxτ_lim.smul_const (tauVecAngle (Θ t₀))).add tendsto_const_nhds
    have hf_eq := (fact5_2_envelope_decomp hU hΘ hνU hf ht₀U 0).1
    rw [← hf_eq] at hlim_rhs
    exact hlim_rhs.congr' (hJ_eq.mono fun _ h ↦ h.symm)
  have hc : IsPointwiseE1EnvelopeAt φ ν t₀ (f t₀) := by
    let J₀ : N → AmbientSpace 1 :=
      fun t ↦ xτ_fun t • tauVecAngle (Θ t₀) + supportFn φ ν t₀ • (ν t₀ : AmbientSpace 1)
    have hJ₀_ev : ∀ᶠ t in 𝓝[≠] t₀, J₀ t ∈ hyperplane (φ t) (ν t) ∩ hyperplane (φ t₀) (ν t₀) := by
      have hW_ev : ∀ᶠ t in 𝓝[≠] t₀, t ∈ W := nhdsWithin_le_nhds (hW_open.mem_nhds ht₀W)
      have hne_ev : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := eventually_mem_nhdsWithin
      filter_upwards [hW_ev, hne_ev] with t ht hne
      exact (hinter_iff t (hW_U t ht) (hW_sin_ne t ht hne) (J₀ t)).mpr rfl
    exact ⟨J₀, hJ₀_ev, hb J₀ hJ₀_ev⟩
  have hd : ∀ X₀ : AmbientSpace 1, IsPointwiseE1EnvelopeAt φ ν t₀ X₀ → X₀ = f t₀ := by
    intro X₀ ⟨X, hX_ev, hX_lim⟩
    have h_nebot : (𝓝[≠] t₀).NeBot := by
      obtain ⟨u, hu_ne, hu_lim⟩ := exists_tendsto_nhdsNE t₀
      exact (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall hu_ne⟩).neBot
    exact tendsto_nhds_unique hX_lim (hb X hX_ev)
  exact ⟨ha, hb, hc, hd⟩

/-- At any point where `ν` is locally constant, an `E₂`-envelope is a pointwise `E₁`-envelope. -/
theorem isPointwiseE1EnvelopeAt_of_isEnvelope_of_locallyConstant {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hf : IsEnvelope φ ν f) {t₀ : N} (hν_const : ν =ᶠ[𝓝 t₀] fun _ ↦ ν t₀) :
    IsPointwiseE1EnvelopeAt φ ν t₀ (f t₀) := by
  obtain ⟨U, hU_eq, hU_open, ht₀U⟩ := eventually_nhds_iff.mp hν_const
  let e := extChartAt (𝓡 1) t₀
  have htarget_open : IsOpen e.target := isOpen_extChartAt_target t₀
  have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm t₀).isOpen_inter_preimage htarget_open hU_open
  have het₀_mem : e t₀ ∈ e.target ∩ e.symm ⁻¹' U := by
    refine ⟨mem_extChartAt_target t₀, ?_⟩
    rw [mem_preimage, e.left_inv (mem_extChartAt_source t₀)]
    exact ht₀U
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hpre_open (e t₀) het₀_mem
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ⟪f (e.symm z), (ν t₀ : AmbientSpace 1)⟫_ℝ
  have hψ_diff : ∀ z ∈ Metric.ball (e t₀) r, DifferentiableAt ℝ ψ z := by
    intro z hz
    have hzt : z ∈ e.target := (hr_ball hz).1
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) e.symm z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) t₀).contMDiffAt
        (htarget_open.mem_nhds hzt)).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1) f (e.symm z) :=
      (hf.smooth_f (e.symm z)).mdifferentiableAt (by simp)
    have hcomp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, AmbientSpace 1)
        (f ∘ e.symm) z := hf_md.comp z hsymm_md
    have hlin : DifferentiableAt ℝ (fun w : AmbientSpace 1 ↦ ⟪w, (ν t₀ : AmbientSpace 1)⟫_ℝ)
        (f (e.symm z)) := by
      have heq : (fun w : AmbientSpace 1 ↦ ⟪w, (ν t₀ : AmbientSpace 1)⟫_ℝ) =
          (innerSL ℝ (ν t₀ : AmbientSpace 1)) := by
        ext w
        simp [real_inner_comm]
      rw [heq]
      exact (innerSL ℝ (ν t₀ : AmbientSpace 1)).differentiableAt
    exact hlin.comp z (mdifferentiableAt_iff_differentiableAt.mp hcomp)
  have hψ_deriv0 : ∀ z ∈ Metric.ball (e t₀) r, fderiv ℝ ψ z = 0 := by
    intro z hz
    have hzt : z ∈ e.target := (hr_ball hz).1
    have hzu : e.symm z ∈ U := (hr_ball hz).2
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) e.symm z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) t₀).contMDiffAt
        (htarget_open.mem_nhds hzt)).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1) f (e.symm z) :=
      (hf.smooth_f (e.symm z)).mdifferentiableAt (by simp)
    ext w
    rw [zero_apply]
    have hcomp_fderiv :
        fderiv ℝ (fun y ↦ (innerSL ℝ (ν t₀ : AmbientSpace 1)) (f (e.symm y))) z w =
          (innerSL ℝ (ν t₀ : AmbientSpace 1)) (fderiv ℝ (f ∘ e.symm) z w) := by
      have hd := (innerSL ℝ (ν t₀ : AmbientSpace 1)).hasFDerivAt.comp z
        (mdifferentiableAt_iff_differentiableAt.mp (hf_md.comp z hsymm_md)).hasFDerivAt
      change fderiv ℝ (⇑(innerSL ℝ (ν t₀ : AmbientSpace 1)) ∘ (f ∘ e.symm)) z w = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    have hψ_eq : ψ = fun y ↦ (innerSL ℝ (ν t₀ : AmbientSpace 1)) (f (e.symm y)) := by
      ext y
      simp [ψ, real_inner_comm]
    have hm := mvfderiv_comp_apply z hf_md hsymm_md ((NormedSpace.fromTangentSpace z).symm w)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hm
    have hνz : ν (e.symm z) = ν t₀ := hU_eq (e.symm z) hzu
    rw [hψ_eq, hcomp_fderiv, innerSL_apply_apply, real_inner_comm, hm, ← hνz]
    exact hf.isGaussMap.orthogonal (e.symm z) _
  have hψ_const : ∀ z ∈ Metric.ball (e t₀) r, ψ z = ψ (e t₀) := fun z hz ↦
    (convex_ball (e t₀) r).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hψ_diff y hy).differentiableWithinAt)
      (fun y hy ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
        exact hψ_deriv0 y hy)
      hz (Metric.mem_ball_self hr_pos)
  let W : Set N := e.source ∩ e ⁻¹' Metric.ball (e t₀) r
  have hW_open : IsOpen W := isOpen_extChartAt_preimage' t₀ Metric.isOpen_ball
  have ht₀W : t₀ ∈ W := ⟨mem_extChartAt_source t₀, Metric.mem_ball_self hr_pos⟩
  refine ⟨fun _ ↦ f t₀, ?_, tendsto_const_nhds⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hW_open.mem_nhds ht₀W] with t ht _
  have hte : e t ∈ Metric.ball (e t₀) r := ht.2
  have htu : t ∈ U := by
    have := (hr_ball hte).2
    rwa [mem_preimage, e.left_inv ht.1] at this
  have hνt : ν t = ν t₀ := hU_eq t htu
  have hmem_t : f t₀ ∈ hyperplane (φ t) (ν t) := by
    rw [mem_hyperplane_iff_inner_eq, ← supportFn_apply, ← hf.inner_eq_supportFn t, hνt]
    have hc := hψ_const (e t) hte
    simpa [ψ, e.left_inv ht.1, e.left_inv (mem_extChartAt_source t₀)] using hc.symm
  exact ⟨hmem_t, hf.mem_hyperplane t₀⟩

/-- When `ν` is an immersion, `E₂`-envelopes and smooth `E₁`-envelopes coincide. -/
theorem isEnvelope_iff_isSmoothE1Envelope_of_immersion {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) (himm : ∀ t : N, mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0) :
    IsEnvelope φ ν f ↔ IsSmoothE1Envelope φ ν f := by
  constructor
  · intro hf
    exact ⟨hf.smooth_f, fun t₀ ↦
      (isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint hf (himm t₀)).2.2.1⟩
  · exact isEnvelope_of_isSmoothE1Envelope hν

/-- When `ν` is an immersion, existence of an `E₂`-envelope is equivalent to existence of a smooth
`E₁`-envelope. -/
theorem createsEnvelope_iff_exists_isSmoothE1Envelope_of_immersion {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) (himm : ∀ t : N, mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0) :
    CreatesEnvelope φ ν ↔ ∃ f : N → AmbientSpace 1, IsSmoothE1Envelope φ ν f := by
  rw [createsEnvelope_def]
  exact exists_congr fun _ ↦ isEnvelope_iff_isSmoothE1Envelope_of_immersion hν himm

/-- When `φ` and `ν` are smooth and `ν` is an immersion, creating an `E₂`-envelope is equivalent
to creating a pointwise `E₁`-envelope. -/
theorem createsEnvelope_iff_createsPointwiseE1Envelope_of_immersion {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ) (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν)
    (himm : ∀ t : N, mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0) :
    CreatesEnvelope φ ν ↔ CreatesPointwiseE1Envelope φ ν := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  constructor
  · rw [createsEnvelope_def]
    rintro ⟨f, hf⟩ t₀
    exact ⟨f t₀, (isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint hf (himm t₀)).2.2.1⟩
  · intro _
    have hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (supportFn φ ν) := contMDiff_supportFn hφ hν
    let dν : ∀ t : N, TangentSpace (𝓡 1) t →L[ℝ] AmbientSpace 1 :=
      fun t ↦ mvfderiv (𝓡 1) (fun y ↦ (ν y : AmbientSpace 1)) t
    let coeff : N → ℝ := fun t ↦
      mvfderiv (𝓡 1) (supportFn φ ν) t (tangentUnit1 t) /
        ⟪dν t (tangentUnit1 t), rotQuarter (ν t : AmbientSpace 1)⟫_ℝ
    let ωv : N → AmbientSpace 1 := fun t ↦ coeff t • rotQuarter (ν t : AmbientSpace 1)
    have hcoeff_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ coeff := by
      intro t₀
      obtain ⟨U, Θ, hU, ht₀U, hΘ, hνU⟩ := exists_smooth_angle_lift hν t₀
      let e := extChartAt (𝓡 1) t₀
      let V : Set ℝ := ι ⁻¹' (e.target ∩ e.symm ⁻¹' U)
      let g₁ : ℝ → ℝ := fun r ↦ supportFn φ ν (e.symm (ι r))
      let g₂ : ℝ → ℝ := fun r ↦ Θ (e.symm (ι r))
      have htarget_open : IsOpen e.target := isOpen_extChartAt_target t₀
      have hV_open : IsOpen V :=
        ((continuousOn_extChartAt_symm t₀).isOpen_inter_preimage htarget_open hU).preimage
          continuous_ι
      have hsymm_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) ∞ e.symm e.target :=
        contMDiffOn_extChartAt_symm (I := 𝓡 1) t₀
      have hg₁_cd : ContDiffOn ℝ ∞ g₁ V := by
        have hcomp1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
            (supportFn φ ν ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
          (hγ.contMDiffOn (s := Set.univ)).comp (hsymm_cd.mono inter_subset_left)
            fun _ _ ↦ Set.mem_univ _
        exact contMDiffOn_iff_contDiffOn.mp
          (hcomp1.comp contDiff_ι.contMDiff.contMDiffOn fun _ hr ↦ hr)
      have hg₂_cd : ContDiffOn ℝ ∞ g₂ V := by
        have hcomp1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
            (Θ ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) :=
          hΘ.comp (hsymm_cd.mono inter_subset_left) fun _ hy ↦ hy.2
        exact contMDiffOn_iff_contDiffOn.mp
          (hcomp1.comp contDiff_ι.contMDiff.contMDiffOn fun _ hr ↦ hr)
      let W : Set N := U ∩ e.source
      have hW_open : IsOpen W := hU.inter (isOpen_extChartAt_source t₀)
      have ht₀W : t₀ ∈ W := ⟨ht₀U, mem_extChartAt_source t₀⟩
      have h_eq : Set.EqOn coeff (fun t ↦ deriv g₁ ((e t) 0) / deriv g₂ ((e t) 0)) W := by
        intro t ⟨htU, hte⟩
        obtain ⟨w, hw_ne, hderiv_w⟩ := deriv_chart_curve_eq_smul t₀ t hte
        have hdg₁ : deriv g₁ ((e t) 0) =
            w * mvfderiv (𝓡 1) (supportFn φ ν) t (tangentUnit1 t) :=
          hderiv_w (supportFn φ ν) ((hγ t).mdifferentiableAt (by simp))
        have hdg₂ : deriv g₂ ((e t) 0) =
            w * mvfderiv (𝓡 1) Θ t (tangentUnit1 t) :=
          hderiv_w Θ ((hΘ.contMDiffAt (hU.mem_nhds htU)).mdifferentiableAt (by simp))
        have hdν_eq : ⟪dν t (tangentUnit1 t), rotQuarter (ν t : AmbientSpace 1)⟫_ℝ =
            mvfderiv (𝓡 1) Θ t (tangentUnit1 t) := by
          dsimp only [dν]
          rw [mvfderiv_unitVecAngle_comp hU hΘ hνU htU (tangentUnit1 t),
            real_inner_smul_left, hνU t htU, tauVecAngle_eq_neg_rotQuarter, neg_neg,
            show ⟪rotQuarter (unitVecAngle (Θ t) : AmbientSpace 1),
              rotQuarter (unitVecAngle (Θ t) : AmbientSpace 1)⟫_ℝ = 1 from by
              rw [LinearIsometryEquiv.inner_map_map, unitSphere_inner_self],
            mul_one]
        have hΘ_ne : mvfderiv (𝓡 1) Θ t (tangentUnit1 t) ≠ 0 :=
          mvfderiv_unitVecAngle_unitTangent1_ne_zero hν hU hΘ hνU htU (himm t)
        dsimp only [coeff]
        rw [hdν_eq, hdg₁, hdg₂]
        field_simp [hw_ne, hΘ_ne]
      have he_coord_md : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : N ↦ (e t) 0) W :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
          ℝ).contDiff.contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt (I := 𝓡 1) (x := t₀)).mono
            (by rw [← extChartAt_source (I := 𝓡 1) t₀]; exact inter_subset_right))
      have he_V : ∀ t ∈ W, (e t) 0 ∈ V := fun t ⟨htU, hte⟩ ↦ by
        simp only [V, mem_preimage, mem_inter_iff, ι_coord_eq (e t)]
        exact ⟨e.map_source hte, by simpa [e.left_inv hte] using htU⟩
      have hdg₁_on : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : N ↦ deriv g₁ ((e t) 0)) W :=
        (hg₁_cd.deriv_of_isOpen hV_open (m := ∞) (n := ∞) (by simp)).contMDiffOn.comp
          he_coord_md he_V
      have hdg₂_on : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : N ↦ deriv g₂ ((e t) 0)) W :=
        (hg₂_cd.deriv_of_isOpen hV_open (m := ∞) (n := ∞) (by simp)).contMDiffOn.comp
          he_coord_md he_V
      have hdg₂_ne : ∀ t ∈ W, deriv g₂ ((e t) 0) ≠ 0 := by
        intro t ⟨htU, hte⟩ h0
        obtain ⟨w, hw_ne, hderiv_w⟩ := deriv_chart_curve_eq_smul t₀ t hte
        have hdg₂ := hderiv_w Θ ((hΘ.contMDiffAt (hU.mem_nhds htU)).mdifferentiableAt (by simp))
        have hΘ_ne : mvfderiv (𝓡 1) Θ t (tangentUnit1 t) ≠ 0 :=
          mvfderiv_unitVecAngle_unitTangent1_ne_zero hν hU hΘ hνU htU (himm t)
        have hmul0 : w * mvfderiv (𝓡 1) Θ t (tangentUnit1 t) = 0 :=
          hdg₂.symm.trans h0
        exact (mul_eq_zero.mp hmul0).elim hw_ne hΘ_ne
      have hdiv_on : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun t : N ↦ deriv g₁ ((e t) 0) / deriv g₂ ((e t) 0)) W :=
        hdg₁_on.div₀ hdg₂_on hdg₂_ne
      exact (hdiv_on.contMDiffAt (hW_open.mem_nhds ht₀W)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds ht₀W) h_eq)
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ (ν t : AmbientSpace 1)) :=
      contMDiff_coe_sphere.comp hν
    have hωv_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ ωv :=
      hcoeff_smooth.smul (rotQuarter.toContinuousLinearEquiv.contDiff.contMDiff.comp hcoe)
    have hcre : IsCreative φ ν := by
      refine (isCreative_iff_ambient hν hγ).mpr ⟨ωv, hωv_smooth, fun t ↦ ?_, fun t v ↦ ?_⟩
      · simp [ωv, real_inner_smul_left]
      · have hcoe_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
            ((↑) : UnitSphere 1 → AmbientSpace 1) (ν t) :=
          (contMDiff_coe_sphere (n := 1) (m := ∞) (ν t)).mdifferentiableAt (by simp)
        have hν_at : MDifferentiableAt (𝓡 1) (𝓡 1) ν t := (hν t).mdifferentiableAt (by simp)
        have hcomp := mvfderiv_comp_apply t hcoe_at hν_at (tangentUnit1 t)
        have horth : ⟪dν t (tangentUnit1 t), (ν t : AmbientSpace 1)⟫_ℝ = 0 := by
          change ⟪mvfderiv (𝓡 1) (((↑) : UnitSphere 1 → AmbientSpace 1) ∘ ν) t
            (tangentUnit1 t), (ν t : AmbientSpace 1)⟫_ℝ = 0
          rw [hcomp, real_inner_comm]
          exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (ν t) _
        obtain ⟨θt, hθt⟩ := exists_angle_eq_unitSphere (ν t)
        have hdecomp : dν t (tangentUnit1 t) =
            ⟪dν t (tangentUnit1 t), rotQuarter (ν t : AmbientSpace 1)⟫_ℝ •
              rotQuarter (ν t : AmbientSpace 1) := by
          have h := ambientSpace_one_eq_tau_add_unitVecAngle (dν t (tangentUnit1 t)) θt
          rw [hθt, horth, zero_smul, add_zero] at h
          have htau : tauVecAngle θt = -rotQuarter (ν t : AmbientSpace 1) := by
            rw [tauVecAngle_eq_neg_rotQuarter, hθt]
          rw [htau, inner_neg_right, smul_neg, neg_smul, neg_neg] at h
          exact h
        have hden_ne : ⟪dν t (tangentUnit1 t), rotQuarter (ν t : AmbientSpace 1)⟫_ℝ ≠ 0 := by
          intro h0
          apply himm t
          ext w
          have hinj := injective_mvfderiv_subtypeVal_sphere (n := 1) (ν t)
          have hcompw := mvfderiv_comp_apply t hcoe_at hν_at w
          have hd0 : dν t (tangentUnit1 t) = 0 := by
            rw [hdecomp, h0, zero_smul]
          have hdw0 : dν t w = 0 := by
            rw [clm_tangentSpace_one_apply (dν t) w, hd0, smul_zero]
          change mvfderiv (𝓡 1) (fun y ↦ (ν y : AmbientSpace 1)) t w = _ at hcompw
          simpa [dν] using hinj (hcompw.symm.trans (hdw0.trans (map_zero _).symm))
        rw [clm_tangentSpace_one_apply (mvfderiv (𝓡 1) (supportFn φ ν) t) v,
          clm_tangentSpace_one_apply (dν t) v, smul_eq_mul, real_inner_smul_right]
        dsimp only [ωv, coeff]
        rw [real_inner_smul_left, real_inner_comm (rotQuarter (ν t : AmbientSpace 1)),
          div_mul_cancel₀ _ (by rwa [real_inner_comm])]
    exact (gauge_theorem1_n1 hφ hν).1.mpr hcre

/-- When `ν` is at every point either regular (`mfderiv ν t ≠ 0`) or locally constant,
`E₂`-envelopes and smooth `E₁`-envelopes coincide. -/
theorem isEnvelope_iff_isSmoothE1Envelope_of_regular_or_locallyConstant {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν)
    (hreg_or_const : ∀ t : N, mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0 ∨ ν =ᶠ[𝓝 t] fun _ ↦ ν t) :
    IsEnvelope φ ν f ↔ IsSmoothE1Envelope φ ν f := by
  constructor
  · intro hf
    refine ⟨hf.smooth_f, fun t₀ ↦ ?_⟩
    rcases hreg_or_const t₀ with hreg | hconst
    · exact (isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint hf hreg).2.2.1
    · exact isPointwiseE1EnvelopeAt_of_isEnvelope_of_locallyConstant hf hconst
  · exact isEnvelope_of_isSmoothE1Envelope hν

/-- When `ν` is at every point either regular or locally constant, creating an `E₂`-envelope is
equivalent to admitting a smooth `E₁`-envelope. -/
theorem createsEnvelope_iff_exists_isSmoothE1Envelope_of_regular_or_locallyConstant {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1}
    (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν)
    (hreg_or_const : ∀ t : N, mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0 ∨ ν =ᶠ[𝓝 t] fun _ ↦ ν t) :
    CreatesEnvelope φ ν ↔ ∃ f : N → AmbientSpace 1, IsSmoothE1Envelope φ ν f := by
  rw [createsEnvelope_def]
  exact exists_congr fun _ ↦
    isEnvelope_iff_isSmoothE1Envelope_of_regular_or_locallyConstant hν hreg_or_const

/-- When `ν` is an immersion and `f` is an `E₂`-envelope, the set of pointwise `E₁`-envelope points
equals `Set.range f` ("these two envelopes are exactly the same" in Theorem 1 (3)). -/
theorem pointwiseE1EnvelopeSet_eq_range_of_immersion {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]
    {φ : N → AmbientSpace 1} {ν : N → UnitSphere 1} {f : N → AmbientSpace 1}
    (hf : IsEnvelope φ ν f) (himm : ∀ t : N, mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0) :
    {X₀ : AmbientSpace 1 | ∃ t₀ : N, IsPointwiseE1EnvelopeAt φ ν t₀ X₀} = Set.range f := by
  ext X₀
  constructor
  · rintro ⟨t₀, hX₀⟩
    refine ⟨t₀, ?_⟩
    exact ((isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint hf (himm t₀)).2.2.2 X₀ hX₀).symm
  · rintro ⟨t₀, rfl⟩
    exact ⟨t₀, (isPointwiseE1EnvelopeAt_of_isEnvelope_of_isRegularPoint hf (himm t₀)).2.2.1⟩

/-- Non-vacuity witness for `PlaneEnvelopes`: on `ℝ` (`EuclideanSpace ℝ (Fin 1)`), the unit
circle `φ(t) = (cos t, sin t)` with outward normal `ν(t) = unitVecAngle t` is an immersion
(`mfderiv ν t ≠ 0`) and satisfies `IsEnvelope φ ν φ`, `IsSmoothE1Envelope φ ν φ`,
`IsSequentialE1Envelope φ ν φ`, `CreatesPointwiseE1Envelope φ ν`, and
`{X₀ | ∃ t₀, IsPointwiseE1EnvelopeAt φ ν t₀ X₀} = Set.range φ`. -/
theorem planeEnvelopes_unitCircle_witness :
    let φ : EuclideanSpace ℝ (Fin 1) → AmbientSpace 1 :=
      fun t ↦ (unitVecAngle (t 0) : AmbientSpace 1)
    let ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1 := fun t ↦ unitVecAngle (t 0)
    ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ ∧
      ContMDiff (𝓡 1) (𝓡 1) ∞ ν ∧
      (∀ t : EuclideanSpace ℝ (Fin 1), mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0) ∧
      IsEnvelope φ ν φ ∧
      IsSmoothE1Envelope φ ν φ ∧
      IsSequentialE1Envelope φ ν φ ∧
      CreatesPointwiseE1Envelope φ ν ∧
      {X₀ : AmbientSpace 1 | ∃ t₀ : EuclideanSpace ℝ (Fin 1),
        IsPointwiseE1EnvelopeAt φ ν t₀ X₀} = Set.range φ := by
  intro φ ν
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hcoord : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff
  have hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν := contMDiff_unitVecAngle.comp hcoord
  have hφ : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ φ := contMDiff_coe_sphere.comp hν
  have himm : ∀ t : EuclideanSpace ℝ (Fin 1), mfderiv (𝓡 1) (𝓡 1) ν t ≠ 0 := by
    intro t h0
    have hcomp_eq := mvfderiv_unitVecAngle_comp (N := EuclideanSpace ℝ (Fin 1)) (ν := ν)
      isOpen_univ hcoord.contMDiffOn (fun _ _ ↦ rfl) (Set.mem_univ t) (tangentUnit1 t)
    have hd_coord :
        mvfderiv (𝓡 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) t (tangentUnit1 t) = 1 := by
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) t :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      rw [TauCeti.mvfderiv_eq_fderiv_apply, hfd.fderiv]
      exact unitTangent1_apply_zero
    rw [hd_coord, one_smul] at hcomp_eq
    have hcoe_at : MDifferentiableAt (𝓡 1) 𝓘(ℝ, AmbientSpace 1)
        ((↑) : UnitSphere 1 → AmbientSpace 1) (ν t) :=
      (contMDiff_coe_sphere (n := 1) (m := ∞) (ν t)).mdifferentiableAt (by simp)
    have hν_at : MDifferentiableAt (𝓡 1) (𝓡 1) ν t := (hν t).mdifferentiableAt (by simp)
    have hchain := mvfderiv_comp_apply t hcoe_at hν_at (tangentUnit1 t)
    rw [h0, zero_apply, map_zero] at hchain
    have htau0 : -tauVecAngle (t 0) = 0 := hcomp_eq.symm.trans hchain
    have hnorm := norm_tauVecAngle (t 0)
    rw [neg_eq_zero.mp htau0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hf_env : IsEnvelope φ ν φ := by
    refine ⟨fun t ↦ self_mem_hyperplane (φ t) (ν t), hφ, hν, fun t v ↦ ?_⟩
    rw [mvfderiv_unitVecAngle_comp (N := EuclideanSpace ℝ (Fin 1)) (ν := ν)
      isOpen_univ hcoord.contMDiffOn (fun _ _ ↦ rfl) (Set.mem_univ t) v,
      real_inner_smul_left, inner_neg_left, inner_tauVecAngle_unitVecAngle, neg_zero, mul_zero]
  have hf_smooth_e1 : IsSmoothE1Envelope φ ν φ :=
    (isEnvelope_iff_isSmoothE1Envelope_of_immersion hν himm).mp hf_env
  have hf_seq_e1 : IsSequentialE1Envelope φ ν φ := hf_smooth_e1.isSequentialE1Envelope
  have hcre_pt : CreatesPointwiseE1Envelope φ ν :=
    (createsEnvelope_iff_createsPointwiseE1Envelope_of_immersion hφ hν himm).mp
      (createsEnvelope_def.mpr ⟨φ, hf_env⟩)
  have hset : {X₀ : AmbientSpace 1 | ∃ t₀ : EuclideanSpace ℝ (Fin 1),
      IsPointwiseE1EnvelopeAt φ ν t₀ X₀} = Set.range φ :=
    pointwiseE1EnvelopeSet_eq_range_of_immersion hf_env himm
  exact ⟨hφ, hν, himm, hf_env, hf_smooth_e1, hf_seq_e1, hcre_pt, hset⟩

end RepairedTheorem1Part3

end Papers.arxiv_2104_01574

end
