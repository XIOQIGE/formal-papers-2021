module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Zouhair, Akram Ben Aissa,
   "Qualitative properties for the 1-D Impulsive Wave Equation: Controllability and
   Observability", arXiv:2106.02868, https://arxiv.org/abs/2106.02868. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DenseRange
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2106_02868.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Impulse Approximate Controllability (Section 3)

Formalizes Section 3 of `arXiv:2106.02868` (*Qualitative properties for the 1-D Impulsive Wave
Equation: Controllability and Observability*):

- Localized subdomain control space `SubdomainL2 ω := L²(ω; ℂ)`, zero-extension isometry
  `subdomainExtendOp : L²(ω; ℂ) →L[ℂ] L²(Ω; ℂ)`, its restriction adjoint `subdomainRestrictOp`,
  and the localized impulse operator `B_ω = (0, 1_ω)^⊤` (`subdomainImpulseOp`, `\eqref{3.3}`).
- Single-pulse mild terminal state `singlePulseTerminalState` at `T > τ > 0`, bounded control-to-
  state operator `impulseControlMap`, and **Definition 3.1 (`IsImpulseApproxControllable`)**
  together with `isImpulseApproxControllable_iff_denseRange`.
- **Lemma 3.2 (`lemma_3_2_denseRange_tfae`)**: four-way Hilbert-space
  characterization of dense range via `ContinuousLinearMap.denseRange_tfae`.
- **Theorem 3.1**:
  - **Case 1 (`ω = Ω`)**: `not_isImpulseApproxControllable_full_domain` exhibits an explicit
    displacement target `S(T - τ)(e_1, 0)^⊤` unreachable at distance `≥ 1` from `0` by any single
    velocity-only impulse `B_Ω Υ`, while `velocity_approx_controllable_full_domain` proves exact
    and approximate controllability of the velocity component on `L²(Ω)`.
  - **Case 2 (`ω ⊆ Ω`, finite modal basis `{Φ^1, ..., Φ^N}`)**:
    `chebyshev_sin_coeffs_eq_zero_of_ae_eq_zero` proves linear independence of
    `{sin(k π x)}_{k=1}^N` a.e. on any measurable `ω ⊆ (0, 1)` of positive measure using
    Chebyshev polynomials of the second kind (`Polynomial.Chebyshev.U`), yielding
    `theorem_3_1_modal_approx_controllable`.

All declarations live strictly inside `namespace Papers.arxiv_2106_02868`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2106_02868

/-! ### Subdomain control space `L²(ω; ℂ)` and localized impulse operator `B_ω` -/

/-- Lebesgue measure restricted to a spatial control subdomain `ω ⊆ Ω`. -/
abbrev subdomainMeasure (ω : Set ℝ) : Measure ℝ :=
  volume.restrict ω

/-- Complex control Hilbert space `L²(ω; ℂ)` on a spatial subdomain `ω ⊆ Ω`. -/
abbrev SubdomainL2 (ω : Set ℝ) :=
  Lp ℂ 2 (subdomainMeasure ω)

/-- Zero-extension of `u ∈ L²(ω; ℂ)` to `L²(Ω; ℂ)` (`\mathbf{1}_ω u`). -/
def subdomainExtendOp {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    SubdomainL2 ω →L[ℂ] ComplexL2Omega := by
  have hmem_res : ∀ u : SubdomainL2 ω, MemLp (u : ℝ → ℂ) 2 (omegaMeasure.restrict ω) := by
    intro u
    have h : MemLp (u : ℝ → ℂ) 2 (volume.restrict ω) := Lp.memLp u
    rwa [← Measure.restrict_restrict_of_subset hω_sub] at h
  have hbound : ∀ u : SubdomainL2 ω,
      MemLp (ω.indicator (u : ℝ → ℂ)) 2 omegaMeasure ∧
        ‖((memLp_indicator_iff_restrict hω_meas.nullMeasurableSet).mpr (hmem_res u)).toLp
          (ω.indicator (u : ℝ → ℂ))‖ ≤ 1 * ‖u‖ := by
    intro u
    have hmem : MemLp (ω.indicator (u : ℝ → ℂ)) 2 omegaMeasure :=
      (memLp_indicator_iff_restrict hω_meas.nullMeasurableSet).mpr (hmem_res u)
    refine ⟨hmem, ?_⟩
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      L2.inner_def, L2.inner_def]
    have hae1 : (fun x =>
        ⟪(hmem.toLp (ω.indicator (u : ℝ → ℂ)) : ℝ → ℂ) x,
          (hmem.toLp (ω.indicator (u : ℝ → ℂ)) : ℝ → ℂ) x⟫_ℂ) =ᵐ[omegaMeasure]
        ω.indicator (fun x => ⟪(u : ℝ → ℂ) x, (u : ℝ → ℂ) x⟫_ℂ) := by
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxω : x ∈ ω
      · simp [hxω]
      · simp [hxω]
    rw [integral_congr_ae hae1, integral_indicator hω_meas,
      Measure.restrict_restrict_of_subset hω_sub]
  refine LinearMap.mkContinuous
    { toFun := fun u => (hbound u).1.toLp (ω.indicator (u : ℝ → ℂ))
      map_add' := fun u v => by
        refine Lp.ext ?_
        have hae_add : ∀ᵐ x ∂omegaMeasure, x ∈ ω →
            ((u + v : SubdomainL2 ω) : ℝ → ℂ) x = (u : ℝ → ℂ) x + (v : ℝ → ℂ) x := by
          refine (ae_restrict_iff' hω_meas).mp ?_
          rw [Measure.restrict_restrict_of_subset hω_sub]
          exact Lp.coeFn_add u v
        filter_upwards [(hbound (u + v)).1.coeFn_toLp, (hbound u).1.coeFn_toLp,
          (hbound v).1.coeFn_toLp, Lp.coeFn_add (hbound u).1.toLp (hbound v).1.toLp,
          hae_add] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        by_cases hxω : x ∈ ω
        · rw [Set.indicator_of_mem hxω, Set.indicator_of_mem hxω, Set.indicator_of_mem hxω]
          exact h5 hxω
        · simp [hxω]
      map_smul' := fun c u => by
        refine Lp.ext ?_
        have hae_smul : ∀ᵐ x ∂omegaMeasure, x ∈ ω →
            ((c • u : SubdomainL2 ω) : ℝ → ℂ) x = c * (u : ℝ → ℂ) x := by
          refine (ae_restrict_iff' hω_meas).mp ?_
          rw [Measure.restrict_restrict_of_subset hω_sub]
          exact Lp.coeFn_smul c u
        filter_upwards [(hbound (c • u)).1.coeFn_toLp, (hbound u).1.coeFn_toLp,
          Lp.coeFn_smul c (hbound u).1.toLp, hae_smul] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]
        by_cases hxω : x ∈ ω
        · rw [Set.indicator_of_mem hxω, Set.indicator_of_mem hxω]
          exact h4 hxω
        · simp [hxω] }
    1 (fun u => (hbound u).2)

/-- Almost-everywhere evaluation of `subdomainExtendOp`. -/
theorem coeFn_subdomainExtendOp {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω)
    (u : SubdomainL2 ω) :
    (subdomainExtendOp hω_sub hω_meas u : ℝ → ℂ) =ᵐ[omegaMeasure]
      ω.indicator (u : ℝ → ℂ) := by
  dsimp only [subdomainExtendOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Restriction operator `L²(Ω; ℂ) →L[ℂ] L²(ω; ℂ)` adjoint to zero-extension. -/
def subdomainRestrictOp {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (_hω_meas : MeasurableSet ω) :
    ComplexL2Omega →L[ℂ] SubdomainL2 ω := by
  have hres_le : subdomainMeasure ω ≤ omegaMeasure :=
    Measure.restrict_mono hω_sub le_rfl
  refine LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).mono_measure hres_le).toLp (v : ℝ → ℂ)
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (u + v)).mono_measure hres_le).coeFn_toLp,
          ((Lp.memLp u).mono_measure hres_le).coeFn_toLp,
          ((Lp.memLp v).mono_measure hres_le).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).mono_measure hres_le).toLp (u : ℝ → ℂ))
            (((Lp.memLp v).mono_measure hres_le).toLp (v : ℝ → ℂ)),
          (Lp.coeFn_add u v).filter_mono
            (Measure.absolutelyContinuous_of_le hres_le).ae_le] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
      map_smul' := fun c v => by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • v)).mono_measure hres_le).coeFn_toLp,
          ((Lp.memLp v).mono_measure hres_le).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp v).mono_measure hres_le).toLp (v : ℝ → ℂ)),
          (Lp.coeFn_smul c v).filter_mono
            (Measure.absolutelyContinuous_of_le hres_le).ae_le] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply] }
    1 (fun v => by
      change ‖((Lp.memLp v).mono_measure hres_le).toLp (v : ℝ → ℂ)‖ ≤ 1 * ‖v‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        L2.inner_def, L2.inner_def]
      have hae1 : (fun x =>
          ⟪(((Lp.memLp v).mono_measure hres_le).toLp (v : ℝ → ℂ) : ℝ → ℂ) x,
            (((Lp.memLp v).mono_measure hres_le).toLp (v : ℝ → ℂ) : ℝ → ℂ) x⟫_ℂ) =ᵐ[
            subdomainMeasure ω] fun x => ⟪(v : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ := by
        filter_upwards [((Lp.memLp v).mono_measure hres_le).coeFn_toLp] with x hx
        rw [hx]
      rw [integral_congr_ae hae1]
      have hint_nonneg : ∀ x, 0 ≤ RCLike.re ⟪(v : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ := fun _ =>
        inner_self_nonneg (𝕜 := ℂ)
      have hint_eq : ∀ f : ComplexL2Omega,
          (∫ x, ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ ∂omegaMeasure).re =
            ∫ x, RCLike.re ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ ∂omegaMeasure := fun f => by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
        rfl
      have hint_eq_sub :
          (∫ x, ⟪(v : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ ∂subdomainMeasure ω).re =
            ∫ x, RCLike.re ⟪(v : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ ∂subdomainMeasure ω := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          ((L2.integrable_inner v v).mono_measure hres_le)]
        rfl
      change (∫ x, ⟪(v : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ ∂subdomainMeasure ω).re ≤
        (∫ x, ⟪(v : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ ∂omegaMeasure).re
      rw [hint_eq_sub, hint_eq]
      exact setIntegral_mono_set (L2.integrable_inner v v).re
        (Filter.Eventually.of_forall hint_nonneg) (Filter.Eventually.of_forall hω_sub))

/-- Almost-everywhere evaluation of `subdomainRestrictOp`. -/
theorem coeFn_subdomainRestrictOp {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (_hω_meas : MeasurableSet ω)
    (v : ComplexL2Omega) :
    (subdomainRestrictOp hω_sub _hω_meas v : ℝ → ℂ) =ᵐ[subdomainMeasure ω] (v : ℝ → ℂ) := by
  dsimp only [subdomainRestrictOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Adjoint identity `⟪subdomainExtendOp u, v⟫_ℂ = ⟪u, subdomainRestrictOp v⟫_ℂ`. -/
theorem inner_subdomainExtendOp_left {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet)
    (hω_meas : MeasurableSet ω) (u : SubdomainL2 ω) (v : ComplexL2Omega) :
    ⟪subdomainExtendOp hω_sub hω_meas u, v⟫_ℂ =
      ⟪u, subdomainRestrictOp hω_sub hω_meas v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hae1 : (fun x => ⟪(subdomainExtendOp hω_sub hω_meas u : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      omegaMeasure] ω.indicator (fun x => ⟪(u : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ) := by
    filter_upwards [coeFn_subdomainExtendOp hω_sub hω_meas u] with x hx
    rw [hx]
    by_cases hxω : x ∈ ω
    · simp [hxω]
    · simp [hxω]
  have hae2 : (fun x => ⟪(u : ℝ → ℂ) x, (subdomainRestrictOp hω_sub hω_meas v : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      subdomainMeasure ω] fun x => ⟪(u : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ := by
    filter_upwards [coeFn_subdomainRestrictOp hω_sub hω_meas v] with x hx
    rw [hx]
  rw [integral_congr_ae hae1, integral_indicator hω_meas,
    Measure.restrict_restrict_of_subset hω_sub, integral_congr_ae hae2]

/-- `(subdomainExtendOp hω_sub hω_meas).adjoint = subdomainRestrictOp hω_sub hω_meas`. -/
@[simp]
theorem subdomainExtendOp_adjoint {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet)
    (hω_meas : MeasurableSet ω) :
    (subdomainExtendOp hω_sub hω_meas).adjoint = subdomainRestrictOp hω_sub hω_meas := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_subdomainExtendOp_left]

/-- Hilbert-space adjoint of `waveImpulseOp` is velocity projection `x ↦ x.vel`. -/
@[simp]
theorem waveImpulseOp_adjoint_apply (x : WaveEnergySpace) :
    waveImpulseOp.adjoint x = x.vel := by
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WaveEnergySpace.inner_apply,
    waveImpulseOp_disp, waveImpulseOp_vel, inner_zero_left, zero_add]

/-- Localized impulse input operator `B_ω = (0, 1_ω)^⊤ : L²(ω; ℂ) →L[ℂ] ℋ` (`\eqref{3.3}`). -/
def subdomainImpulseOp {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    SubdomainL2 ω →L[ℂ] WaveEnergySpace :=
  waveImpulseOp.comp (subdomainExtendOp hω_sub hω_meas)

@[simp]
theorem subdomainImpulseOp_apply {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω)
    (u : SubdomainL2 ω) :
    subdomainImpulseOp hω_sub hω_meas u = waveImpulseOp (subdomainExtendOp hω_sub hω_meas u) :=
  rfl

@[simp]
theorem subdomainImpulseOp_adjoint_apply {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet)
    (hω_meas : MeasurableSet ω) (x : WaveEnergySpace) :
    (subdomainImpulseOp hω_sub hω_meas).adjoint x =
      subdomainRestrictOp hω_sub hω_meas x.vel := by
  rw [subdomainImpulseOp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    waveImpulseOp_adjoint_apply, subdomainExtendOp_adjoint]

/-! ### Single-pulse control system `\eqref{s3.1}` / `\eqref{3.3}` and Definition 3.1 -/

/-- Mild terminal state `ψ(T, Υ_τ, ψ₀)` at time `T` of the single-pulse system `\eqref{s3.1}`
with pulse instant `τ` and control `Υ : L²(ω; ℂ)`. -/
def singlePulseTerminalState (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω)
    (Υ : SubdomainL2 ω) (ψ₀ : WaveEnergySpace) : WaveEnergySpace :=
  impulsiveWaveTrajectory ![τ] ![subdomainExtendOp hω_sub hω_meas Υ] ψ₀ T

/-- Bounded linear control-to-state map `G : L²(ω; ℂ) →L[ℂ] ℋ`, `G Υ = S(T - τ) B_ω Υ`. -/
def impulseControlMap (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    SubdomainL2 ω →L[ℂ] WaveEnergySpace :=
  (waveGroupOp (T - τ)).comp (subdomainImpulseOp hω_sub hω_meas)

@[simp]
theorem impulseControlMap_apply (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (Υ : SubdomainL2 ω) :
    impulseControlMap T τ hω_sub hω_meas Υ =
      waveGroupOp (T - τ) (subdomainImpulseOp hω_sub hω_meas Υ) :=
  rfl

@[simp]
theorem impulseControlMap_adjoint_apply (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (ϑ : WaveEnergySpace) :
    (impulseControlMap T τ hω_sub hω_meas).adjoint ϑ =
      subdomainRestrictOp hω_sub hω_meas (waveGroupOp (τ - T) ϑ).vel := by
  rw [impulseControlMap, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    waveGroupOp_adjoint, subdomainImpulseOp_adjoint_apply, neg_sub]

/-- Exact affine decomposition `ψ(T, Υ_τ, ψ₀) = S(T) ψ₀ + G Υ_τ` for `0 < τ < T`. -/
theorem singlePulseTerminalState_eq {T τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω)
    (Υ : SubdomainL2 ω) (ψ₀ : WaveEnergySpace) :
    singlePulseTerminalState T τ hω_sub hω_meas Υ ψ₀ =
      waveGroupOp T ψ₀ + impulseControlMap T τ hω_sub hω_meas Υ := by
  have hT_nonneg : 0 ≤ T := (hτ_pos.trans hτ_lt).le
  rw [singlePulseTerminalState,
    impulsiveWaveTrajectory_eq_of_nonneg _ _ hT_nonneg,
    Fin.sum_univ_one]
  simp [hτ_lt, impulseControlMap_apply]

/-- **Definition 3.1 (Impulse approximate controllability)** of Section 3 of `arXiv:2106.02868`:
system `\eqref{3.3}` is impulse approximately controllable on `[0, T]` with pulse time `τ` and
control subdomain `ω` if every target state `ψ¹ ∈ ℋ` can be approximated arbitrarily closely in `ℋ`
from every initial state `ψ₀ ∈ ℋ` by choosing `Υ_τ ∈ L²(ω; ℂ)`. -/
def IsImpulseApproxControllable (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) : Prop :=
  ∀ (ψ₀ ψ₁ : WaveEnergySpace) (ε : ℝ), 0 < ε →
    ∃ Υ : SubdomainL2 ω,
      ‖singlePulseTerminalState T τ hω_sub hω_meas Υ ψ₀ - ψ₁‖ < ε

/-- Equivalence between impulse approximate controllability on `[0, T]` (`0 < τ < T`) and
`DenseRange (impulseControlMap T τ hω_sub hω_meas)`. -/
theorem isImpulseApproxControllable_iff_denseRange {T τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T)
    {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    IsImpulseApproxControllable T τ hω_sub hω_meas ↔
      DenseRange (impulseControlMap T τ hω_sub hω_meas) := by
  rw [IsImpulseApproxControllable, ContinuousLinearMap.denseRange_iff_forall_exists_norm_sub_lt]
  refine ⟨fun h v ε hε => ?_, fun h ψ₀ ψ₁ ε hε => ?_⟩
  · obtain ⟨Υ, hΥ⟩ := h 0 v ε hε
    rw [singlePulseTerminalState_eq hτ_pos hτ_lt, map_zero, zero_add] at hΥ
    exact ⟨Υ, hΥ⟩
  · obtain ⟨Υ, hΥ⟩ := h (ψ₁ - waveGroupOp T ψ₀) ε hε
    refine ⟨Υ, ?_⟩
    rw [singlePulseTerminalState_eq hτ_pos hτ_lt]
    simpa [add_sub_assoc, sub_sub_eq_add_sub, add_comm] using hΥ

/-! ### Lemma 3.2: Four-way dense-range characterization -/

/-- **Section 3, Lemma 3.2**: for any bounded linear operator `G : W →L[𝕜] Z`
between complete inner product spaces over `𝕜`, the following four properties are equivalent:
1. `DenseRange G` (`\overline{\mathrm{Rang}(G)} = Z`),
2. `LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) = ⊥` (`\ker(G^*) = \{0\}`),
3. `∀ v : Z, v ≠ 0 → 0 < RCLike.re ⟪G (G.adjoint v), v⟫_𝕜` (`\langle G G^* v, v \rangle > 0`),
4. `∀ v : Z, Tendsto (α ↦ α • (G.dampedNormalEquiv hα).symm v) (𝓝[>] 0) (𝓝 0)`. -/
theorem lemma_3_2_denseRange_tfae {𝕜 W Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]
    (G : W →L[𝕜] Z) :
    List.TFAE [
      DenseRange G,
      LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) = ⊥,
      ∀ v : Z, v ≠ 0 → 0 < RCLike.re ⟪G (G.adjoint v), v⟫_𝕜,
      ∀ v : Z, Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then (α : 𝕜) • (G.dampedNormalEquiv hα).symm v else 0)
        (𝓝[>] 0) (𝓝 0)
    ] :=
  G.denseRange_tfae

/-! ### Theorem 3.1, Case 1 (`ω = Ω`): Full-space obstruction & velocity controllability -/

/-- **Source Erratum 2 (Theorem 3.1 Case 1, `arXiv:2106.02868v1` Section 3)**:
On the full energy space `ℋ = H^1_0(Ω) × L²(Ω)` (`ω = Ω`), for any `0 < τ < T`, the target state
`ψ¹ = S(T - τ)(e_1, 0)^⊤ ∈ ℋ` lies at energy distance `≥ 1` from
`singlePulseTerminalState T τ Ω Υ 0` for every impulse control `Υ ∈ L²(Ω; ℂ)`, because
`B_Ω Υ = (0, Υ)^⊤` acts only on velocity. -/
theorem theorem_3_1_case1_full_domain_distance_ge_one {T τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T)
    (Υ : SubdomainL2 omegaSet) :
    1 ≤ ‖singlePulseTerminalState T τ Set.Subset.rfl isOpen_Ioo.measurableSet Υ 0 -
      waveGroupOp (T - τ) ⟨dirichletSineC 1, 0⟩‖ := by
  rw [singlePulseTerminalState_eq hτ_pos hτ_lt, map_zero, zero_add, impulseControlMap_apply,
    subdomainImpulseOp_apply, ← map_sub]
  have hiso := Isometry.norm_map_of_map_zero (waveGroupOp_isometry (T - τ)) (map_zero _)
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow]
  have hnorm_eq :
      ‖waveGroupOp (T - τ)
        (waveImpulseOp (subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ) -
          (⟨dirichletSineC 1, 0⟩ : WaveEnergySpace))‖ ^ 2 =
      ‖(⟨-dirichletSineC 1, subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ⟩ :
        WaveEnergySpace)‖ ^ 2 := by
    have hvec :
        waveImpulseOp (subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ) -
          (⟨dirichletSineC 1, 0⟩ : WaveEnergySpace) =
        ⟨-dirichletSineC 1, subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ⟩ := by
      refine WaveEnergySpace.ext ?_ ?_
      · change 0 - dirichletSineC 1 = -dirichletSineC 1
        simp
      · change (waveImpulseOp (subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ)).vel -
            (0 : ComplexL2Omega) =
          subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ
        rw [waveImpulseOp_vel, sub_zero]
    rw [hvec, hiso]
  rw [hnorm_eq, WaveEnergySpace.norm_sq_eq, norm_neg,
    orthonormal_dirichletSineC.norm_eq_one 1, one_pow]
  linarith [sq_nonneg ‖subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ‖]

/-- Full-state approximate controllability in `ℋ = H^1_0(Ω) × L²(Ω)` fails for `ω = Ω`. -/
theorem not_isImpulseApproxControllable_full_domain {T τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T) :
    ¬ IsImpulseApproxControllable T τ Set.Subset.rfl isOpen_Ioo.measurableSet := by
  intro hctrl
  obtain ⟨Υ, hΥ⟩ := hctrl 0 (waveGroupOp (T - τ) ⟨dirichletSineC 1, 0⟩) (1 / 2) (by norm_num)
  linarith [theorem_3_1_case1_full_domain_distance_ge_one hτ_pos hτ_lt Υ]

/-- **Positive velocity-component controllability on `ω = Ω` (Section 3, Case 1)**:
For `ω = Ω` and `0 < τ < T`, from every initial state `ψ₀ ∈ ℋ` and for every desired post-impulse
velocity `v¹ ∈ L²(Ω; ℂ)` and `ε > 0`, there exists `Υ ∈ L²(Ω; ℂ)` such that the pulled-back
terminal state `S(τ - T) ψ(T, Υ, ψ₀)` has velocity component within `ε` of `v¹` (in fact equal to
`v¹` by choosing `Υ = v¹ - (S(τ) ψ₀).vel`). -/
theorem theorem_3_1_case1_velocity_controllable {T τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < T)
    (ψ₀ : WaveEnergySpace) (v₁ : ComplexL2Omega) {ε : ℝ} (hε : 0 < ε) :
    ∃ Υ : SubdomainL2 omegaSet,
      ‖(waveGroupOp (τ - T)
        (singlePulseTerminalState T τ Set.Subset.rfl isOpen_Ioo.measurableSet Υ ψ₀)).vel - v₁‖ <
        ε := by
  let Υ : SubdomainL2 omegaSet := v₁ - (waveGroupOp τ ψ₀).vel
  refine ⟨Υ, ?_⟩
  rw [singlePulseTerminalState_eq hτ_pos hτ_lt, map_add, impulseControlMap_apply]
  have hcomp1 : waveGroupOp (τ - T) (waveGroupOp T ψ₀) = waveGroupOp τ ψ₀ := by
    have hadd := DFunLike.congr_fun (waveGroupOp_add (τ - T) T) ψ₀
    simp only [ContinuousLinearMap.comp_apply, sub_add_cancel] at hadd
    exact hadd.symm
  have hcomp2 :
      waveGroupOp (τ - T)
        (waveGroupOp (T - τ)
          (subdomainImpulseOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ)) =
      subdomainImpulseOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ := by
    have hadd := DFunLike.congr_fun (waveGroupOp_add (τ - T) (T - τ))
      (subdomainImpulseOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ)
    have hzero : τ - T + (T - τ) = 0 := by ring
    rw [hzero, waveGroupOp_zero, ContinuousLinearMap.id_apply] at hadd
    exact hadd.symm
  rw [hcomp1, hcomp2]
  have hext : subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ = Υ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ,
      ae_restrict_mem isOpen_Ioo.measurableSet] with x hx1 hx2
    rw [hx1, Set.indicator_of_mem hx2]
  have hvel :
      (waveGroupOp τ ψ₀ +
        subdomainImpulseOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ).vel = v₁ := by
    change (waveGroupOp τ ψ₀).vel + subdomainExtendOp Set.Subset.rfl isOpen_Ioo.measurableSet Υ = v₁
    rw [hext]
    dsimp only [Υ]
    exact add_sub_cancel _ _
  rw [hvel, sub_self, norm_zero]
  exact hε

/-! ### Theorem 3.1, Case 2 (`ω ⊆ Ω`, finite basis `{Φ^1, ..., Φ^N}`): Chebyshev proof -/

/-- `k`-th positive-frequency raw eigenfunction `Φ^{k+1}` (`k : ℕ`) from Lemma 3.1. -/
def posRawEigenfun (k : ℕ) : WaveEnergySpace :=
  waveEigenfunRaw ⟨(k + 1 : ℤ), by positivity⟩

/-- Finite-dimensional positive-frequency modal subspace
`V_N = span_ℂ {Φ^1, ..., Φ^N} ⊆ ℋ` from Theorem 3.1 Case 2. -/
def modalSubspace (N : ℕ) : Submodule ℂ WaveEnergySpace :=
  Submodule.span ℂ (Set.range fun k : Fin N => posRawEigenfun k.1)

instance instFiniteDimensionalModalSubspace (N : ℕ) : FiniteDimensional ℂ (modalSubspace N) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Orthogonal projection `P_{V_N} : ℋ →L[ℂ] V_N` onto the modal subspace `V_N`. -/
def modalProj (N : ℕ) : WaveEnergySpace →L[ℂ] modalSubspace N :=
  (modalSubspace N).orthogonalProjectionOnto

/-- Modal single-pulse control map `P_{V_N} ∘ G : L²(ω; ℂ) →L[ℂ] V_N`. -/
def modalImpulseControlMap (N : ℕ) (T τ : ℝ) {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) :
    SubdomainL2 ω →L[ℂ] modalSubspace N :=
  (modalProj N).comp (impulseControlMap T τ hω_sub hω_meas)

/-- Pointwise velocity representative of `posRawEigenfun k` on `Ω = (0, 1)`:
`(Φ^{k+1})_vel(x) = i (k + 1) π sin((k + 1) π x)`. -/
theorem coeFn_posRawEigenfun_vel (k : ℕ) :
    ((posRawEigenfun k).vel : ℝ → ℂ) =ᵐ[omegaMeasure] fun x : ℝ =>
      waveEigenvalue ⟨(k + 1 : ℤ), by positivity⟩ *
        (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) := by
  let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  let n : NZInt := ⟨(m : ℤ), Int.natCast_ne_zero.mpr m.ne_zero⟩
  have hn_pos : 0 < n.1 := Int.natCast_pos.mpr m.pos
  have hn_abs : nzIntAbs n = m := nzIntAbs_natCast m
  have habs_val : |(n : ℝ)| * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    have h1 : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    rw [abs_of_pos h1]
    dsimp [n, m]
    push_cast
    ring
  have heig_val : waveEigenvalue n = Complex.I * (((k + 1 : ℕ) : ℝ) * Real.pi : ℂ) := by
    rw [waveEigenvalue_apply]
    dsimp [n, m]
    push_cast
    ring
  have hvel_eq : (posRawEigenfun k).vel =
      ((|(n : ℝ)| * Real.pi : ℝ) : ℂ) •
        (((Real.sqrt 2)⁻¹ : ℂ) • (Complex.I • sineL2C m)) := by
    have hpos : posRawEigenfun k = waveEigenfunRaw n := rfl
    rw [hpos, waveEigenfunRaw_eq_smul_waveEigenbasis]
    change ((|(n : ℝ)| * Real.pi : ℝ) : ℂ) • (waveEigenbasis n).vel = _
    rw [waveEigenbasis_apply, waveEigenbasisVec_vel, hn_abs]
  rw [hvel_eq]
  filter_upwards [Lp.coeFn_smul ((|(n : ℝ)| * Real.pi : ℝ) : ℂ)
      (((Real.sqrt 2)⁻¹ : ℂ) • (Complex.I • sineL2C m)),
    Lp.coeFn_smul ((Real.sqrt 2)⁻¹ : ℂ) (Complex.I • sineL2C m),
    Lp.coeFn_smul Complex.I (sineL2C m),
    coeFn_sineL2C m] with x h1 h2 h3 h4
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one]
  have hm_cast : ((m : ℝ) * Real.pi * x : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.pi * x := by
    dsimp [m]
  have heig_goal : waveEigenvalue ⟨(k + 1 : ℤ), by positivity⟩ =
      Complex.I * (((k + 1 : ℕ) : ℝ) * Real.pi : ℂ) := heig_val
  rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, Pi.smul_apply, h4, sineModeFun_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, habs_val, Complex.ofReal_mul, Complex.ofReal_mul,
    heig_goal, hm_cast]
  calc
    (((k + 1 : ℕ) : ℝ) * Real.pi : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℂ) * (Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ))))
      = (Complex.I * (((k + 1 : ℕ) : ℝ) * Real.pi : ℂ)) *
          (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) := by ring
    _ = (Complex.I * (((k + 1 : ℕ) : ℝ) * Real.pi : ℂ)) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) := by rw [hsq, mul_one]

/-- **Chebyshev Polynomial Linear Independence Lemma (Section 3, Case 2, `\eqref{3.16}`)**:
If `ω ⊆ (0, 1)` is measurable with positive Lebesgue measure (`0 < volume ω`) and
`∑_{k=1}^N c_k sin(k π x) = 0` for almost every `x ∈ ω`, then `c_k = 0` for all `k = 1, ..., N`.
Proof via Chebyshev polynomials of the second kind `sin(k π x) = sin(π x) U_{k-1}(cos(π x))`. -/
theorem chebyshev_sin_coeffs_eq_zero_of_ae_eq_zero {N : ℕ} {ω : Set ℝ}
    (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (hω_pos : 0 < volume ω)
    (c : Fin N → ℂ)
    (hsum : (fun x : ℝ =>
        ∑ k : Fin N, c k * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ)) =ᵐ[
        subdomainMeasure ω] 0) :
    c = 0 := by
  let P : Polynomial ℂ :=
    ∑ k : Fin N, Polynomial.C (c k) * Polynomial.Chebyshev.U ℂ (k.1 : ℤ)
  have hP_ae : ∀ᵐ x : ℝ ∂subdomainMeasure ω,
      P.eval ((Real.cos (Real.pi * x) : ℝ) : ℂ) = 0 := by
    filter_upwards [hsum, ae_restrict_mem hω_meas] with x hx hxω
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := hω_sub hxω
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hxIoo.1)
        (by nlinarith [Real.pi_pos, hxIoo.2])
    have hsin_ne : (Real.sin (Real.pi * x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    have hcheb : ∀ k : Fin N,
        (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) =
          (Polynomial.Chebyshev.U ℂ (k.1 : ℤ)).eval ((Real.cos (Real.pi * x) : ℝ) : ℂ) *
            (Real.sin (Real.pi * x) : ℂ) := by
      intro k
      have hreal := Polynomial.Chebyshev.U_real_cos (Real.pi * x) (k.1 : ℤ)
      have harg : (((k.1 : ℤ) + 1 : ℝ) * (Real.pi * x)) =
          ((k.1 + 1 : ℕ) : ℝ) * Real.pi * x := by
        push_cast; ring
      rw [harg] at hreal
      have hcomp := congrArg (fun r : ℝ => (r : ℂ)) hreal
      simpa [Complex.ofReal_mul] using hcomp.symm
    have hprod : P.eval ((Real.cos (Real.pi * x) : ℝ) : ℂ) *
        (Real.sin (Real.pi * x) : ℂ) = 0 := by
      have h1 : P.eval ((Real.cos (Real.pi * x) : ℝ) : ℂ) *
          (Real.sin (Real.pi * x) : ℂ) =
          ∑ k : Fin N, c k * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) := by
        dsimp only [P]
        change (Polynomial.evalRingHom ((Real.cos (Real.pi * x) : ℝ) : ℂ))
          (∑ k : Fin N, Polynomial.C (c k) * Polynomial.Chebyshev.U ℂ (k.1 : ℤ)) *
          (Real.sin (Real.pi * x) : ℂ) = _
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (Polynomial.C (c k) * Polynomial.Chebyshev.U ℂ (k.1 : ℤ)).eval
          ((Real.cos (Real.pi * x) : ℝ) : ℂ) * (Real.sin (Real.pi * x) : ℂ) = _
        rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, ← hcheb k]
      rw [h1]
      exact hx
    exact (mul_eq_zero.mp hprod).resolve_right hsin_ne
  have hP_zero : P = 0 := by
    by_contra hP_ne
    let R : Finset ℂ := P.roots.toFinset
    let bad : Set ℝ := {x ∈ ω | ((Real.cos (Real.pi * x) : ℝ) : ℂ) ∈ R}
    have hbad_sub : bad ⊆
        ⋃ r ∈ R, {x ∈ omegaSet | ((Real.cos (Real.pi * x) : ℝ) : ℂ) = r} := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨((Real.cos (Real.pi * x) : ℝ) : ℂ),
        Set.mem_iUnion.mpr ⟨hx.2, hω_sub hx.1, rfl⟩⟩
    have hfiber_null : ∀ r : ℂ,
        volume {x ∈ omegaSet | ((Real.cos (Real.pi * x) : ℝ) : ℂ) = r} = 0 := by
      intro r
      have hsub_single :
          Subsingleton {x ∈ omegaSet | ((Real.cos (Real.pi * x) : ℝ) : ℂ) = r} := by
        refine ⟨fun a b => ?_⟩
        ext
        have hcos_eq : Real.cos (Real.pi * a.1) = Real.cos (Real.pi * b.1) :=
          Complex.ofReal_injective (a.2.2.trans b.2.2.symm)
        have ha_mem : Real.pi * a.1 ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by nlinarith [Real.pi_pos, a.2.1.1], by nlinarith [Real.pi_pos, a.2.1.2]⟩
        have hb_mem : Real.pi * b.1 ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by nlinarith [Real.pi_pos, b.2.1.1], by nlinarith [Real.pi_pos, b.2.1.2]⟩
        have hpi_eq : Real.pi * a.1 = Real.pi * b.1 :=
          Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos_eq
        exact mul_left_cancel₀ Real.pi_ne_zero hpi_eq
      exact Set.Subsingleton.measure_zero
        (fun x hx y hy => congrArg Subtype.val (@Subsingleton.elim _ hsub_single ⟨x, hx⟩ ⟨y, hy⟩))
        volume
    have hbad_null : volume bad = 0 :=
      measure_mono_null hbad_sub
        (measure_biUnion_null_iff R.countable_toSet |>.mpr fun r _ => hfiber_null r)
    have hae_not_bad : ∀ᵐ x : ℝ ∂subdomainMeasure ω, x ∉ bad := by
      rw [ae_restrict_iff' hω_meas]
      have hcompl : volume bad = 0 := hbad_null
      rw [← compl_compl bad] at hcompl
      filter_upwards [ae_iff.mpr hcompl] with x hx _
      exact hx
    have h_empty : (Set.univ : Set ℝ) =ᵐ[subdomainMeasure ω] (∅ : Set ℝ) := by
      filter_upwards [hP_ae, hae_not_bad, ae_restrict_mem hω_meas] with x hroot hnot hxω
      exfalso
      apply hnot
      refine ⟨hxω, Multiset.mem_toFinset.mpr ?_⟩
      exact (Polynomial.mem_roots hP_ne).mpr (by simpa using hroot)
    have hzero_meas : subdomainMeasure ω Set.univ = 0 := by
      rw [measure_congr h_empty, measure_empty]
    rw [Measure.restrict_apply_univ] at hzero_meas
    exact hω_pos.ne' hzero_meas
  ext k
  obtain ⟨m, hm_lt⟩ := k
  suffices hdown : ∀ d : ℕ, (hd : d < N) → c ⟨N - 1 - d, by omega⟩ = 0 by
    have hidx : (⟨m, hm_lt⟩ : Fin N) = ⟨N - 1 - (N - 1 - m), by omega⟩ := by
      ext
      dsimp
      omega
    rw [hidx]
    exact hdown (N - 1 - m) (by omega)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    let j : ℕ := N - 1 - d
    have hj : j < N := by omega
    have hcoeff0 : (Polynomial.lcoeff ℂ j) P = 0 := by
      change P.coeff j = 0
      rw [hP_zero, Polynomial.coeff_zero]
    dsimp only [P] at hcoeff0
    rw [map_sum] at hcoeff0
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin N =>
        (Polynomial.lcoeff ℂ j) (Polynomial.C (c i) * Polynomial.Chebyshev.U ℂ (i.1 : ℤ)))
      (Finset.mem_univ ⟨j, hj⟩)
    rw [← hsplit] at hcoeff0
    have hrest0 : ∑ i ∈ Finset.univ.erase ⟨j, hj⟩,
        (Polynomial.lcoeff ℂ j) (Polynomial.C (c i) * Polynomial.Chebyshev.U ℂ (i.1 : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      change (Polynomial.C (c i) * Polynomial.Chebyshev.U ℂ (i.1 : ℤ)).coeff j = 0
      have hne : i ≠ ⟨j, hj⟩ := (Finset.mem_erase.mp hi).1
      have hij : i.1 ≠ j := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [Polynomial.coeff_C_mul]
        have hdeg : (Polynomial.Chebyshev.U ℂ (i.1 : ℤ)).natDegree < j := by
          rw [Polynomial.Chebyshev.natDegree_U_natCast]; exact hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      · have hi_lt : i.1 < N := i.2
        have hci_idx : i = ⟨N - 1 - (N - 1 - i.1), by omega⟩ := by
          ext
          dsimp
          omega
        have hci : c i = 0 := by
          rw [hci_idx]
          exact ih (N - 1 - i.1) (by omega) (by omega)
        simp [hci]
    rw [hrest0, add_zero] at hcoeff0
    change (Polynomial.C (c ⟨j, hj⟩) * Polynomial.Chebyshev.U ℂ (j : ℤ)).coeff j = 0 at hcoeff0
    rw [Polynomial.coeff_C_mul] at hcoeff0
    have hlead : (Polynomial.Chebyshev.U ℂ (j : ℤ)).coeff j = (2 : ℂ) ^ j := by
      have hdeg : (Polynomial.Chebyshev.U ℂ (j : ℤ)).natDegree = j :=
        Polynomial.Chebyshev.natDegree_U_natCast ℂ j
      have hlc : (Polynomial.Chebyshev.U ℂ (j : ℤ)).leadingCoeff = (2 : ℂ) ^ j :=
        Polynomial.Chebyshev.leadingCoeff_U_natCast ℂ j
      change (Polynomial.Chebyshev.U ℂ (j : ℤ)).coeff j = (2 : ℂ) ^ j
      calc
        (Polynomial.Chebyshev.U ℂ (j : ℤ)).coeff j =
            (Polynomial.Chebyshev.U ℂ (j : ℤ)).coeff
              (Polynomial.Chebyshev.U ℂ (j : ℤ)).natDegree := by rw [hdeg]
        _ = (Polynomial.Chebyshev.U ℂ (j : ℤ)).leadingCoeff := rfl
        _ = (2 : ℂ) ^ j := hlc
    rw [hlead] at hcoeff0
    exact (mul_eq_zero.mp hcoeff0).resolve_right (pow_ne_zero j two_ne_zero)

/-- **Section 3, Theorem 3.1 (Case 2 — Dense range of modal control operator)**:
For every `N : ℕ`, every `T τ : ℝ`, and every measurable subdomain `ω ⊆ Ω = (0, 1)` of positive
Lebesgue measure (`0 < volume ω`), the projected single-pulse control operator
`modalImpulseControlMap N T τ hω_sub hω_meas : L²(ω; ℂ) →L[ℂ] span_ℂ {Φ^1, ..., Φ^N}` has dense
range. -/
theorem theorem_3_1_modal_approx_controllable (N : ℕ) (T τ : ℝ)
    {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet) (hω_meas : MeasurableSet ω) (hω_pos : 0 < volume ω) :
    DenseRange (modalImpulseControlMap N T τ hω_sub hω_meas) := by
  have htfae := lemma_3_2_denseRange_tfae (modalImpulseControlMap N T τ hω_sub hω_meas)
  have h12 : DenseRange (modalImpulseControlMap N T τ hω_sub hω_meas) ↔
      LinearMap.ker ((modalImpulseControlMap N T τ hω_sub hω_meas).adjoint :
        modalSubspace N →ₗ[ℂ] SubdomainL2 ω) = ⊥ :=
    htfae.out 1 2
  rw [h12, Submodule.eq_bot_iff]
  intro ϑ hϑ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hϑ
  have hmem : ϑ.1 ∈ Submodule.span ℂ (Set.range fun k : Fin N => posRawEigenfun k.1) := ϑ.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha_eq⟩ := hmem
  have hadj_eq : (modalImpulseControlMap N T τ hω_sub hω_meas).adjoint ϑ =
      subdomainRestrictOp hω_sub hω_meas (waveGroupOp (τ - T) ϑ.1).vel := by
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, modalImpulseControlMap,
      ContinuousLinearMap.comp_apply, impulseControlMap_apply]
    have hproj : ⟪(modalSubspace N).starProjection
        (waveGroupOp (T - τ) (subdomainImpulseOp hω_sub hω_meas u)), ϑ.1⟫_ℂ =
        ⟪waveGroupOp (T - τ) (subdomainImpulseOp hω_sub hω_meas u), ϑ.1⟫_ℂ := by
      have h0 := Submodule.starProjection_inner_eq_zero
        (waveGroupOp (T - τ) (subdomainImpulseOp hω_sub hω_meas u)) ϑ.1 ϑ.2
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0.symm
    change ⟪(modalSubspace N).starProjection
        (waveGroupOp (T - τ) (subdomainImpulseOp hω_sub hω_meas u)), ϑ.1⟫_ℂ = _
    rw [hproj, ← ContinuousLinearMap.adjoint_inner_right (waveGroupOp (T - τ)),
      waveGroupOp_adjoint, neg_sub, subdomainImpulseOp_apply,
      ← ContinuousLinearMap.adjoint_inner_right waveImpulseOp,
      waveImpulseOp_adjoint_apply, inner_subdomainExtendOp_left]
  rw [hadj_eq] at hϑ
  have hS_eq : waveGroupOp (τ - T) ϑ.1 =
      ∑ k : Fin N,
        (a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) • posRawEigenfun k.1 := by
    rw [← ha_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, posRawEigenfun, waveGroupOp_apply_waveEigenfunRaw, smul_smul]
  let c : Fin N → ℂ := fun k =>
    a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩ *
      waveEigenvalue ⟨(k.1 + 1 : ℤ), by positivity⟩
  have hvel_ae_omega : ((waveGroupOp (τ - T) ϑ.1).vel : ℝ → ℂ) =ᵐ[omegaMeasure]
      fun x : ℝ => ∑ k : Fin N, c k * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) := by
    rw [hS_eq]
    have hvel_sum :
        (∑ k : Fin N,
          (a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
            posRawEigenfun k.1).vel =
        ∑ k : Fin N,
          (a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
            (posRawEigenfun k.1).vel := by
      clear hϑ ha_eq hS_eq c
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
        rfl
    rw [hvel_sum]
    have hterm : ∀ k : Fin N,
        (((a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
          (posRawEigenfun k.1).vel : ComplexL2Omega) : ℝ → ℂ) =ᵐ[omegaMeasure]
        fun x : ℝ => c k * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) := by
      intro k
      filter_upwards [Lp.coeFn_smul
          (a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩)
          (posRawEigenfun k.1).vel,
        coeFn_posRawEigenfun_vel k] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      dsimp only [c]
      ring
    have hall : ∀ᵐ x : ℝ ∂omegaMeasure, ∀ k : Fin N,
        (((a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
          (posRawEigenfun k.1).vel : ComplexL2Omega) : ℝ → ℂ) x =
        c k * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ) :=
      ae_all_iff.mpr hterm
    have hfin_coe : ∀ s : Finset (Fin N),
        ((∑ k ∈ s,
          (a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
            (posRawEigenfun k.1).vel : ComplexL2Omega) : ℝ → ℂ) =ᵐ[omegaMeasure]
        fun x : ℝ => ∑ k ∈ s,
          (((a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
            (posRawEigenfun k.1).vel : ComplexL2Omega) : ℝ → ℂ) x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 omegaMeasure
      | insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        filter_upwards [Lp.coeFn_add
          ((a k * waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩) •
            (posRawEigenfun k.1).vel)
          (∑ j ∈ s, (a j * waveMultiplier (τ - T) ⟨(j.1 + 1 : ℤ), by positivity⟩) •
            (posRawEigenfun j.1).vel), ih] with x h1 h2
        rw [h1, Pi.add_apply, h2]
    filter_upwards [hfin_coe Finset.univ, hall] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl fun k _ => hx2 k
  have hres_ae : (fun x : ℝ =>
      ∑ k : Fin N, c k * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) : ℂ)) =ᵐ[
      subdomainMeasure ω] 0 := by
    have h0 := (Lp.ext_iff.mp hϑ).trans (Lp.coeFn_zero ℂ 2 (subdomainMeasure ω))
    have hres_eq := coeFn_subdomainRestrictOp hω_sub hω_meas (waveGroupOp (τ - T) ϑ.1).vel
    have hvel_sub := hvel_ae_omega.filter_mono
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hω_sub le_rfl)).ae_le
    filter_upwards [h0, hres_eq, hvel_sub] with x hx1 hx2 hx3
    rw [← hx3, ← hx2, hx1, Pi.zero_apply]
  have hc_zero := chebyshev_sin_coeffs_eq_zero_of_ae_eq_zero hω_sub hω_meas hω_pos c hres_ae
  have ha_zero : ∀ k : Fin N, a k = 0 := by
    intro k
    have hck : c k = 0 := congrFun hc_zero k
    dsimp only [c] at hck
    have hmult_ne : waveMultiplier (τ - T) ⟨(k.1 + 1 : ℤ), by positivity⟩ ≠ 0 :=
      waveMultiplier_ne_zero _ _
    have heig_ne : waveEigenvalue ⟨(k.1 + 1 : ℤ), by positivity⟩ ≠ 0 := by
      rw [waveEigenvalue_apply]
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact Int.cast_ne_zero.mpr (by positivity)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hck).resolve_right heig_ne)).resolve_right hmult_ne
  apply Subtype.ext
  rw [← ha_eq]
  exact Finset.sum_eq_zero fun k _ => by simp [ha_zero k]

/-- **Section 3, Theorem 3.1 (Case 2 — Single-pulse modal controllability on `[0, T]`)**:
For every `N : ℕ`, `0 < τ < T`, and every measurable subdomain `ω ⊆ Ω` with `0 < volume ω`,
the single-pulse system `\eqref{3.3}` is impulse approximately controllable on the
finite-dimensional positive-frequency modal subspace `V_N = span_ℂ {Φ^1, ..., Φ^N}`: for every
`ψ₀ ∈ ℋ`, `ψ₁ ∈ V_N`, and `ε > 0`, there exists `Υ ∈ L²(ω; ℂ)` such that
`‖P_{V_N}(ψ(T, Υ, ψ₀)) - ψ₁‖ < ε`. -/
theorem theorem_3_1_case2_modal_impulse_controllable (N : ℕ) {T τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < T) {ω : Set ℝ} (hω_sub : ω ⊆ omegaSet)
    (hω_meas : MeasurableSet ω) (hω_pos : 0 < volume ω)
    (ψ₀ : WaveEnergySpace) (ψ₁ : modalSubspace N) {ε : ℝ} (hε : 0 < ε) :
    ∃ Υ : SubdomainL2 ω,
      ‖modalProj N (singlePulseTerminalState T τ hω_sub hω_meas Υ ψ₀) - ψ₁‖ < ε := by
  have hdense := (ContinuousLinearMap.denseRange_iff_forall_exists_norm_sub_lt _).mp
    (theorem_3_1_modal_approx_controllable N T τ hω_sub hω_meas hω_pos)
  obtain ⟨Υ, hΥ⟩ := hdense (ψ₁ - modalProj N (waveGroupOp T ψ₀)) ε hε
  refine ⟨Υ, ?_⟩
  rw [singlePulseTerminalState_eq hτ_pos hτ_lt, map_add]
  change ‖modalProj N (waveGroupOp T ψ₀) + modalImpulseControlMap N T τ hω_sub hω_meas Υ - ψ₁‖ < ε
  simpa [add_sub_assoc, sub_sub_eq_add_sub, add_comm] using hΥ

end Papers.arxiv_2106_02868

end
