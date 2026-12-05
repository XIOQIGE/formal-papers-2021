module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12328.PicardOperators
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Perturbed Controlled ODE Flows and Process-Noise Sensitivity

Develops the Carathéodory perturbed controlled ODE flow, Banach `Lp ∞` disturbance spaces, smooth
process-noise dependence, variational Cauchy equations, compact-ball bounds, and time-uniform
process-noise stability theory (`arXiv:2104.12328`, Section 4.4 and Section 5) under standard Lean
axioms.

## Main declarations

* Disturbance spaces & operators: `memLp_restrict_subset`, `integrableOn_Icc_of_lp_top_subset`,
  `MeasNoiseLp`, `ProcNoiseLp`, `WindowNoiseSpace`, `GlobalMeasNoiseLp`, `GlobalProcNoiseLp`,
  `GlobalNoiseSpace`, `restrictLpCLM`, `extendZeroLpCLM`, `restrictWindowNoiseCLM`,
  `extendWindowNoiseCLM`.
* Perturbed Carathéodory flow: `IsPerturbedControlSol`, `HasGlobalPerturbedFlow`,
  `perturbedControlFlow`, `perturbedRefTraj`, `perturbedRefPath`,
  `perturbedRefPath_eq_const_add_primCLM`.
* Smoothness, variational equation, & ball bounds: `contDiff_perturbedRefPath`,
  `contDiff_perturbedRefTraj_w`, `contDiff_perturbedRefTraj_global_w`,
  `fderiv_perturbedRefTraj_eq_integral`, `eqOn_fderiv_perturbedRefTraj_of_integral`,
  `exists_bound_perturbedRefTraj_ball`, `exists_bound_perturbedRefTraj_window`,
  `exists_bound_fderiv_perturbedRefTraj_ball`, `exists_bound_fderiv_perturbedRefTraj_window`.
* Time-uniform stability & witnesses: `HasUniformBoundedProcessNoiseDeriv`,
  `hasUniformBoundedProcessNoiseDeriv_iff_procNoiseLp`, `exists_uniform_bound_perturbedRefTraj`,
  `exists_uniform_bound_perturbedRefTraj_procNoiseLp`, `processNoiseDeriv_witnesses`.

## Source correspondence

- `ex_article.tex`:
  - Section 4.4 (`\label{sec:stability}`, `\label{eq:general_perturbed_dyn_continous_time}`,
    `\label{eq:reference_traj_perturbed}`, `\label{lem:bounded_x_bar}`,
    `\label{lem:diff_process_noise}`, `\label{eq:diff_x_perturbed_w}`,
    `\label{eq:bounded_x_perturbed_t}`, `\label{as:bounded_diff_x_tilde_w}`,
    `\label{lem:boubnde_x_tilde_uniform}`).
  - Section 5, Remark 5.3 (open-loop drift vs linearly stabilized feedback under process noise).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2104_12328.MHE

/-! ## 1. Canonical `Lp ∞` Disturbance Spaces, Restriction, and Zero-Extension Operators -/

section NoiseSpaces

/-- Restriction of an `Lp ∞` equivalence class from `S₂` to `S₁ ⊆ S₂` preserves `MemLp ∞`. -/
theorem memLp_restrict_subset {E : Type*} [NormedAddCommGroup E] {S₁ S₂ : Set ℝ}
    (hsub : S₁ ⊆ S₂) (v : Lp E ∞ (volume.restrict S₂)) :
    MemLp v ∞ (volume.restrict S₁) :=
  (Lp.memLp v).mono_measure (Measure.restrict_mono hsub le_rfl)

/-- Every element of `Lp E ∞ (volume.restrict S)` is Bochner integrable on any `Icc a b ⊆ S`. -/
theorem integrableOn_Icc_of_lp_top_subset {E : Type*} [NormedAddCommGroup E]
    {S : Set ℝ} {a b : ℝ} (hsub : Icc a b ⊆ S) (v : Lp E ∞ (volume.restrict S)) :
    IntegrableOn v (Icc a b) volume :=
  MemLp.integrable le_top (memLp_restrict_subset hsub v)

/-- Continuous linear restriction from `Lp E ∞ (volume.restrict S₂)` to `S₁ ⊆ S₂`. -/
noncomputable def restrictLpCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) :
    Lp E ∞ (volume.restrict S₂) →L[ℝ] Lp E ∞ (volume.restrict S₁) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_restrict_subset hsub v).toLp v
      map_add' := fun v₁ v₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_restrict_subset hsub (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_restrict_subset hsub v₁).toLp v₁)
            ((memLp_restrict_subset hsub v₂).toLp v₂),
          (memLp_restrict_subset hsub v₁).coeFn_toLp, (memLp_restrict_subset hsub v₂).coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add v₁ v₂)]
          with τ h12 hadd h1 h2 hv using by rw [h12, hadd, Pi.add_apply, h1, h2, hv, Pi.add_apply]
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]
        filter_upwards [(memLp_restrict_subset hsub (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_restrict_subset hsub v).toLp v),
          (memLp_restrict_subset hsub v).coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c v)]
          with τ hcv hsm h1 hv using by rw [hcv, hsm, Pi.smul_apply, h1, hv, Pi.smul_apply] }
    1 fun v ↦ by
      rw [one_mul]
      refine norm_lp_top_le_of_ae ((memLp_restrict_subset hsub v).toLp v) (norm_nonneg v) ?_
      filter_upwards [(memLp_restrict_subset hsub v).coeFn_toLp,
        ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_lp_top v)]
        with τ hcoe hnorm using hcoe ▸ hnorm

theorem restrictLpCLM_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (v : Lp E ∞ (volume.restrict S₂)) :
    restrictLpCLM E hsub v = (memLp_restrict_subset hsub v).toLp v := rfl

/-- Almost-everywhere agreement on `S₁` between `restrictLpCLM E hsub v` and `v`. -/
theorem restrictLpCLM_coeFn_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (v : Lp E ∞ (volume.restrict S₂)) :
    (restrictLpCLM E hsub v : ℝ → E) =ᵐ[volume.restrict S₁] v :=
  (memLp_restrict_subset hsub v).coeFn_toLp

/-- Operator-norm bound `‖restrictLpCLM E hsub‖ ≤ 1`. -/
theorem norm_restrictLpCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) : ‖restrictLpCLM E hsub‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Contractive pointwise norm bound `‖restrictLpCLM E hsub v‖ ≤ ‖v‖`. -/
theorem norm_restrictLpCLM_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (v : Lp E ∞ (volume.restrict S₂)) :
    ‖restrictLpCLM E hsub v‖ ≤ ‖v‖ :=
  ((restrictLpCLM E hsub).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (norm_restrictLpCLM_le hsub) (norm_nonneg v)).trans_eq
      (one_mul ‖v‖))

@[simp, grind =] theorem restrictLpCLM_rfl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (v : Lp E ∞ (volume.restrict S)) :
    restrictLpCLM E (Subset.rfl : S ⊆ S) v = v := Lp.ext (restrictLpCLM_coeFn_ae Subset.rfl v)

/-- Functoriality of `restrictLpCLM` under nested set inclusions `S₁ ⊆ S₂ ⊆ S₃`. -/
theorem restrictLpCLM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ S₃ : Set ℝ} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (restrictLpCLM E h₁₂).comp (restrictLpCLM E h₂₃) = restrictLpCLM E (h₁₂.trans h₂₃) := by
  ext v : 1; refine Lp.ext ?_
  filter_upwards [restrictLpCLM_coeFn_ae h₁₂ (restrictLpCLM E h₂₃ v),
    ae_restrict_of_ae_restrict_of_subset h₁₂ (restrictLpCLM_coeFn_ae h₂₃ v),
    restrictLpCLM_coeFn_ae (h₁₂.trans h₂₃) v] with τ h1 h2 h3 using (h1.trans h2).trans h3.symm

@[simp, grind =] theorem restrictLpCLM_restrictLpCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ S₃ : Set ℝ} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃)
    (v : Lp E ∞ (volume.restrict S₃)) :
    restrictLpCLM E h₁₂ (restrictLpCLM E h₂₃ v) = restrictLpCLM E (h₁₂.trans h₂₃) v :=
  congr_arg (fun T : Lp E ∞ (volume.restrict S₃) →L[ℝ] Lp E ∞ (volume.restrict S₁) ↦ T v)
    (restrictLpCLM_comp h₁₂ h₂₃)

/-- Continuous linear isometric zero-extension from `Lp E ∞` on `S₁` to `S₂ ⊇ S₁`. -/
noncomputable def extendZeroLpCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂) :
    Lp E ∞ (volume.restrict S₁) →L[ℝ] Lp E ∞ (volume.restrict S₂) :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume hS₁.nullMeasurableSet hsub).toContinuousLinearMap

theorem extendZeroLpCLM_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂) :
    extendZeroLpCLM E hS₁ hsub =
      (TauCeti.extendByZeroLpₗᵢ ℝ volume hS₁.nullMeasurableSet hsub).toContinuousLinearMap := rfl

/-- Almost-everywhere indicator representation of `extendZeroLpCLM` on `S₂`. -/
theorem extendZeroLpCLM_coeFn_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂)
    (v : Lp E ∞ (volume.restrict S₁)) :
    (extendZeroLpCLM E hS₁ hsub v : ℝ → E) =ᵐ[volume.restrict S₂] S₁.indicator v :=
  TauCeti.coeFn_extendByZeroLpₗᵢ ℝ hS₁.nullMeasurableSet hsub v

/-- Isometric norm preservation `‖extendZeroLpCLM E hS₁ hsub v‖ = ‖v‖`. -/
@[simp, grind =] theorem norm_extendZeroLpCLM_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂)
    (v : Lp E ∞ (volume.restrict S₁)) : ‖extendZeroLpCLM E hS₁ hsub v‖ = ‖v‖ :=
  (TauCeti.extendByZeroLpₗᵢ ℝ volume hS₁.nullMeasurableSet hsub).norm_map v

/-- Restricting a zero-extended `Lp ∞` signal back to `S₁` is the identity. -/
@[simp, grind =] theorem restrictLpCLM_extendZeroLpCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂)
    (v : Lp E ∞ (volume.restrict S₁)) :
    restrictLpCLM E hsub (extendZeroLpCLM E hS₁ hsub v) = v :=
  Lp.ext ((restrictLpCLM_coeFn_ae hsub (extendZeroLpCLM E hS₁ hsub v)).trans
    (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hS₁.nullMeasurableSet hsub v))

/-- Finite-interval measurement-noise Banach space `L_∞([a, b], ℝ^{n_y})`. -/
abbrev MeasNoiseLp (n_y : ℕ) (a b : ℝ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n_y)) ∞ (volume.restrict (Icc a b))

/-- Finite-horizon process-noise Banach space `L_∞([0, t], ℝ^{n_x})`. -/
abbrev ProcNoiseLp (n_x : ℕ) (t : ℝ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc 0 t))

/-- Moving-horizon disturbance space
`Θ_{t, T} = L_∞([t - T, t], ℝ^{n_y}) × L_∞([0, t], ℝ^{n_x})`. -/
abbrev WindowNoiseSpace (n_y n_x : ℕ) (t T : ℝ) : Type :=
  MeasNoiseLp n_y (t - T) t × ProcNoiseLp n_x t

/-- Global semi-infinite measurement-noise Banach space `L_∞([0, ∞), ℝ^{n_y})`. -/
abbrev GlobalMeasNoiseLp (n_y : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n_y)) ∞ (volume.restrict (Ici (0 : ℝ)))

/-- Global semi-infinite process-noise Banach space `L_∞([0, ∞), ℝ^{n_x})`. -/
abbrev GlobalProcNoiseLp (n_x : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Ici (0 : ℝ)))

/-- Global joint disturbance space `Θ = L_∞([0, ∞), ℝ^{n_y}) × L_∞([0, ∞), ℝ^{n_x})`. -/
abbrev GlobalNoiseSpace (n_y n_x : ℕ) : Type := GlobalMeasNoiseLp n_y × GlobalProcNoiseLp n_x

/-- Continuous linear restriction from `Θ` to `Θ_{t, T}` (`T ≤ t`). -/
noncomputable def restrictWindowNoiseCLM (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t) :
    GlobalNoiseSpace n_y n_x →L[ℝ] WindowNoiseSpace n_y n_x t T :=
  (restrictLpCLM (EuclideanSpace ℝ (Fin n_y))
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sub_nonneg.mpr ht)))).prodMap
    (restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) Icc_subset_Ici_self)

theorem restrictWindowNoiseCLM_def (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t) :
    restrictWindowNoiseCLM n_y n_x ht =
      (restrictLpCLM (EuclideanSpace ℝ (Fin n_y))
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sub_nonneg.mpr ht)))).prodMap
        (restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) Icc_subset_Ici_self) := rfl

@[simp, grind =] theorem restrictWindowNoiseCLM_apply (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t)
    (η : GlobalNoiseSpace n_y n_x) :
    restrictWindowNoiseCLM n_y n_x ht η =
      (restrictLpCLM (EuclideanSpace ℝ (Fin n_y))
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sub_nonneg.mpr ht))) η.1,
      restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) Icc_subset_Ici_self η.2) := rfl

/-- Contractive norm bound `‖restrictWindowNoiseCLM n_y n_x ht η‖ ≤ ‖η‖`. -/
theorem norm_restrictWindowNoiseCLM_apply_le (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t)
    (η : GlobalNoiseSpace n_y n_x) : ‖restrictWindowNoiseCLM n_y n_x ht η‖ ≤ ‖η‖ := by
  rw [restrictWindowNoiseCLM_apply, Prod.norm_mk, Prod.norm_def]
  exact max_le_max (norm_restrictLpCLM_apply_le _ η.1) (norm_restrictLpCLM_apply_le _ η.2)

/-- Operator-norm bound `‖restrictWindowNoiseCLM n_y n_x ht‖ ≤ 1`. -/
theorem norm_restrictWindowNoiseCLM_le (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t) :
    ‖restrictWindowNoiseCLM n_y n_x ht‖ ≤ 1 :=
  (restrictWindowNoiseCLM n_y n_x ht).opNorm_le_bound zero_le_one fun η ↦ by
    simpa only [one_mul] using norm_restrictWindowNoiseCLM_apply_le n_y n_x ht η

/-- Continuous linear isometric zero-extension from `WindowNoiseSpace n_y n_x t T` into `Θ`. -/
noncomputable def extendWindowNoiseCLM (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t) :
    WindowNoiseSpace n_y n_x t T →L[ℝ] GlobalNoiseSpace n_y n_x :=
  (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_y)) measurableSet_Icc
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sub_nonneg.mpr ht)))).prodMap
    (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_x)) measurableSet_Icc Icc_subset_Ici_self)

theorem extendWindowNoiseCLM_def (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t) :
    extendWindowNoiseCLM n_y n_x ht =
      (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_y)) measurableSet_Icc
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sub_nonneg.mpr ht)))).prodMap
        (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_x)) measurableSet_Icc Icc_subset_Ici_self) := rfl

@[simp, grind =] theorem extendWindowNoiseCLM_apply (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t)
    (η : WindowNoiseSpace n_y n_x t T) :
    extendWindowNoiseCLM n_y n_x ht η =
      (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_y)) measurableSet_Icc
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sub_nonneg.mpr ht))) η.1,
      extendZeroLpCLM (EuclideanSpace ℝ (Fin n_x)) measurableSet_Icc Icc_subset_Ici_self η.2) := rfl

/-- Isometric norm identity `‖extendWindowNoiseCLM n_y n_x ht η‖ = ‖η‖`. -/
@[grind =] theorem norm_extendWindowNoiseCLM_apply (n_y n_x : ℕ) {t T : ℝ} (ht : T ≤ t)
    (η : WindowNoiseSpace n_y n_x t T) : ‖extendWindowNoiseCLM n_y n_x ht η‖ = ‖η‖ := by
  rw [extendWindowNoiseCLM_apply, Prod.norm_mk, Prod.norm_def, norm_extendZeroLpCLM_apply,
    norm_extendZeroLpCLM_apply]

/-- Right-inverse identity `restrictWindowNoiseCLM ∘ extendWindowNoiseCLM = id`. -/
@[grind =] theorem restrictWindowNoiseCLM_extendWindowNoiseCLM (n_y n_x : ℕ) {t T : ℝ}
    (ht : T ≤ t) (η : WindowNoiseSpace n_y n_x t T) :
    restrictWindowNoiseCLM n_y n_x ht (extendWindowNoiseCLM n_y n_x ht η) = η := by
  ext : 1 <;> simp

end NoiseSpaces

/-! ## 2. Perturbed Carathéodory Controlled ODE Trajectories and Flow -/

section PerturbedFlow

variable {n_x n_u : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

/-- Carathéodory integral solution `γ` of `x'(s) = f(x(s), u(s)) + w(s)` on `[s₁, s₂]` from `ξ`. -/
def IsPerturbedControlSol
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (w : ℝ → EuclideanSpace ℝ (Fin n_x))
    (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) (γ : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ContinuousOn γ (Icc s₁ s₂) ∧ ∀ s ∈ Icc s₁ s₂, γ s = ξ + ∫ τ in s₁..s, (f (γ τ, u τ) + w τ)

theorem isPerturbedControlSol_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (w : ℝ → EuclideanSpace ℝ (Fin n_x))
    (s₁ s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) (γ : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsPerturbedControlSol f u w s₁ s₂ ξ γ = (ContinuousOn γ (Icc s₁ s₂) ∧
      ∀ s ∈ Icc s₁ s₂, γ s = ξ + ∫ τ in s₁..s, (f (γ τ, u τ) + w τ)) := rfl

@[simp, grind =] theorem isPerturbedControlSol_iff {w : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {s₁ s₂ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)} {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} :
    IsPerturbedControlSol f u w s₁ s₂ ξ γ ↔ ContinuousOn γ (Icc s₁ s₂) ∧
      ∀ s ∈ Icc s₁ s₂, γ s = ξ + ∫ τ in s₁..s, (f (γ τ, u τ) + w τ) := Iff.rfl

theorem IsPerturbedControlSol.apply_left {w : ℝ → EuclideanSpace ℝ (Fin n_x)} {s₁ s₂ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n_x)} {γ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hγ : IsPerturbedControlSol f u w s₁ s₂ ξ γ) (hs : s₁ ≤ s₂) : γ s₁ = ξ := by
  simpa using hγ.2 s₁ ⟨le_rfl, hs⟩

theorem IsPerturbedControlSol.mono_right {w : ℝ → EuclideanSpace ℝ (Fin n_x)} {s₁ s₂ s₃ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n_x)} {γ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hγ : IsPerturbedControlSol f u w s₁ s₃ ξ γ) (hs₂₃ : s₂ ≤ s₃) :
    IsPerturbedControlSol f u w s₁ s₂ ξ γ :=
  ⟨hγ.1.mono (Icc_subset_Icc_right hs₂₃), fun s hs ↦ hγ.2 s ⟨hs.1, hs.2.trans hs₂₃⟩⟩

/-- Transfer of `IsPerturbedControlSol` across signals agreeing a.e. on `[s₁, s₂]`. -/
theorem IsPerturbedControlSol.congr_ae {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n_x)} {s₁ s₂ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n_x)} {γ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hγ : IsPerturbedControlSol f u w₁ s₁ s₂ ξ γ) (hw : w₁ =ᵐ[volume.restrict (Icc s₁ s₂)] w₂) :
    IsPerturbedControlSol f u w₂ s₁ s₂ ξ γ := by
  refine ⟨hγ.1, fun s hs ↦ ?_⟩
  rw [hγ.2 s hs]; congr 1
  have hsub : uIoc s₁ s ⊆ Icc s₁ s₂ :=
    uIoc_of_le hs.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  refine intervalIntegral.integral_congr_ae_restrict ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hw] with τ hτ using by rw [hτ]

/-- Equivalence of `IsPerturbedControlSol` under zero process noise with `IsControlSol`. -/
@[grind =] theorem isPerturbedControlSol_zero_iff {s₁ s₂ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n_x)} {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} :
    IsPerturbedControlSol f u 0 s₁ s₂ ξ γ ↔ IsControlSol f u s₁ s₂ ξ γ := by
  simp

private lemma eqOn_of_sub_eq_integral_shifted {s₁ s₂ : ℝ}
    {γ₁ γ₂ W : ℝ → EuclideanSpace ℝ (Fin n_x)} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hγ₁ : ContinuousOn γ₁ (Icc s₁ s₂)) (hγ₂ : ContinuousOn γ₂ (Icc s₁ s₂))
    (hW : ContinuousOn W (Icc s₁ s₂)) (hdiff : ∀ s ∈ Icc s₁ s₂,
      γ₁ s - γ₂ s = ∫ τ in s₁..s, (f (γ₁ τ + W τ, u τ) - f (γ₂ τ + W τ, u τ))) :
    EqOn γ₁ γ₂ (Icc s₁ s₂) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hγ₁.add hW)
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hγ₂.add hW)
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc hs₁ hs₁₂
  let Rx := max R₁ R₂
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall 0 Rx).prod (convex_closedBall 0 Ru))
    ((isCompact_closedBall 0 Rx).prod (isCompact_closedBall 0 Ru))
  have hbound : ∀ s ∈ Icc s₁ s₂, ‖γ₁ s - γ₂ s‖ ≤ 0 * Real.exp ((L : ℝ) * (s - s₁)) := by
    refine TauCeti.le_mul_exp_of_le_add_mul_integral (hγ₁.sub hγ₂).norm L.coe_nonneg fun s hs ↦ ?_
    have hi₁ := hu.intervalIntegrable_comp hs₁ hs.1
      ((hγ₁.add hW).mono (Icc_subset_Icc_right hs.2)) hf.continuous
    have hi₂ := hu.intervalIntegrable_comp hs₁ hs.1
      ((hγ₂.add hW).mono (Icc_subset_Icc_right hs.2)) hf.continuous
    have hiL : IntervalIntegrable (fun τ ↦ (L : ℝ) * ‖γ₁ τ - γ₂ τ‖) volume s₁ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (((hγ₁.sub hγ₂).norm.const_mul (L : ℝ)).mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc
    rw [hdiff s hs, zero_add, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
      (intervalIntegral.integral_mono_on hs.1 (hi₁.sub hi₂).norm hiL fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Icc s₁ s₂ := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hle := hL.norm_sub_le (x := (γ₁ τ + W τ, u τ)) (y := (γ₂ τ + W τ, u τ))
      ⟨mem_closedBall_zero_iff.mpr ((hR₁ τ hτ').trans (le_max_left _ _)),
        mem_closedBall_zero_iff.mpr (hRu τ hτ')⟩
      ⟨mem_closedBall_zero_iff.mpr ((hR₂ τ hτ').trans (le_max_right _ _)),
        mem_closedBall_zero_iff.mpr (hRu τ hτ')⟩
    rwa [Prod.mk_sub_mk, add_sub_add_right_eq_sub, sub_self, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _)] at hle
  intro s hs; have h0 := hbound s hs; rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0

/-- **Grönwall uniqueness for perturbed controlled ODEs** on `[s₁, s₂]` (`0 ≤ s₁ ≤ s₂`). -/
theorem IsPerturbedControlSol.unique {w : ℝ → EuclideanSpace ℝ (Fin n_x)} {s₁ s₂ : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n_x)} {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hw : IntegrableOn w (Icc s₁ s₂) volume) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hγ₁ : IsPerturbedControlSol f u w s₁ s₂ ξ γ₁)
    (hγ₂ : IsPerturbedControlSol f u w s₁ s₂ ξ γ₂) : EqOn γ₁ γ₂ (Icc s₁ s₂) := by
  refine eqOn_of_sub_eq_integral_shifted hf hu hs₁ hs₁₂ hγ₁.1 hγ₂.1 (W := fun _ ↦ 0)
    continuousOn_const fun s hs ↦ ?_
  have hi₁ := hu.intervalIntegrable_comp hs₁ hs.1
    (hγ₁.1.mono (Icc_subset_Icc_right hs.2)) hf.continuous
  have hi₂ := hu.intervalIntegrable_comp hs₁ hs.1
    (hγ₂.1.mono (Icc_subset_Icc_right hs.2)) hf.continuous
  have hiw : IntervalIntegrable w volume s₁ s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hw.mono_set (Icc_subset_Icc_right hs.2))
  simp only [add_zero]
  rw [hγ₁.2 s hs, hγ₂.2 s hs, intervalIntegral.integral_add hi₁ hiw,
    intervalIntegral.integral_add hi₂ hiw, intervalIntegral.integral_sub hi₁ hi₂]; abel

/-- Existence of forward Carathéodory solutions on `[s₁, s₂]` for all `0 ≤ s₁ ≤ s₂`, initial
states `ξ`, and signals `w ∈ Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc s₁ s₂))`. -/
def HasGlobalPerturbedFlow
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → ∀ (ξ : EuclideanSpace ℝ (Fin n_x))
    (w : Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc s₁ s₂))),
    ∃ γ, IsPerturbedControlSol f u w s₁ s₂ ξ γ

theorem hasGlobalPerturbedFlow_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    HasGlobalPerturbedFlow f u = (∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ →
      ∀ ξ (w : Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc s₁ s₂))),
        ∃ γ, IsPerturbedControlSol f u w s₁ s₂ ξ γ) := rfl

@[simp, grind =] theorem hasGlobalPerturbedFlow_iff :
    HasGlobalPerturbedFlow f u ↔ ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ →
      ∀ ξ (w : Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc s₁ s₂))),
        ∃ γ, IsPerturbedControlSol f u w s₁ s₂ ξ γ := Iff.rfl

/-- Every system with a global perturbed flow also has an unperturbed global control flow. -/
theorem HasGlobalPerturbedFlow.hasGlobalControlFlow (hpflow : HasGlobalPerturbedFlow f u) :
    HasGlobalControlFlow f u := fun _ _ hs₁ hs₁₂ ξ ↦
  let ⟨γ, hγ⟩ := hpflow hs₁ hs₁₂ ξ 0
  ⟨γ, isPerturbedControlSol_zero_iff.mp (hγ.congr_ae (Lp.coeFn_zero _ _ _))⟩

/-- Perturbed controlled ODE flow `φ̃_f(s₂; s₁, ξ, u, w)` of `x' = f(x, u) + w` at time `s₂` from
`ξ` at `s₁`, defaulting to `ξ` outside `0 ≤ s₁ ≤ s₂` or when unintegrable or unsolvable. -/
noncomputable def perturbedControlFlow
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (w : ℝ → EuclideanSpace ℝ (Fin n_x))
    (s₂ s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) : EuclideanSpace ℝ (Fin n_x) :=
  @dite _ (0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ IntegrableOn w (Icc s₁ s₂) volume ∧
      ∃ γ, IsPerturbedControlSol f u w s₁ s₂ ξ γ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2.2.2 s₂) (fun _ ↦ ξ)

theorem perturbedControlFlow_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (w : ℝ → EuclideanSpace ℝ (Fin n_x))
    (s₂ s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    perturbedControlFlow f u w s₂ s₁ ξ =
      @dite _ (0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ IntegrableOn w (Icc s₁ s₂) volume ∧
          ∃ γ, IsPerturbedControlSol f u w s₁ s₂ ξ γ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.2.2.2 s₂) (fun _ ↦ ξ) := rfl

/-- Perturbed reference trajectory `x̃(t, w) := φ̃_f(t; 0, x₀, u, w)` starting from `x₀` at `0`. -/
noncomputable def perturbedRefTraj
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (w : ℝ → EuclideanSpace ℝ (Fin n_x)) (t : ℝ) : EuclideanSpace ℝ (Fin n_x) :=
  perturbedControlFlow f u w t 0 x₀

theorem perturbedRefTraj_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (w : ℝ → EuclideanSpace ℝ (Fin n_x)) (t : ℝ) :
    perturbedRefTraj f u x₀ w t = perturbedControlFlow f u w t 0 x₀ := rfl

@[simp, grind =] theorem perturbedControlFlow_self
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (w : ℝ → EuclideanSpace ℝ (Fin n_x))
    (s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    perturbedControlFlow f u w s₁ s₁ ξ = ξ := by
  classical
  rw [perturbedControlFlow_def]; split_ifs with h
  · exact (Classical.choose_spec h.2.2.2).apply_left le_rfl
  · rfl

@[simp, grind =] theorem perturbedRefTraj_zero_time
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (w : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    perturbedRefTraj f u x₀ w 0 = x₀ := perturbedControlFlow_self f u w 0 x₀

/-- With zero process noise, `perturbedControlFlow` reduces identically to `controlFlow`. -/
@[simp, grind =] theorem perturbedControlFlow_zero
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (s₂ s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    perturbedControlFlow f u 0 s₂ s₁ ξ = controlFlow f u s₂ s₁ ξ := by
  classical
  have hchoose : ∀ {P Q : (ℝ → EuclideanSpace ℝ (Fin n_x)) → Prop} (hPQ : P = Q)
      (hp : ∃ γ, P γ) (hq : ∃ γ, Q γ), Classical.choose hp = Classical.choose hq := by
    rintro P _ rfl _ _; rfl
  have hpred : IsPerturbedControlSol f u 0 s₁ s₂ ξ = IsControlSol f u s₁ s₂ ξ :=
    funext fun _ ↦ propext isPerturbedControlSol_zero_iff
  rw [perturbedControlFlow_def, controlFlow_def]
  split_ifs with h₁ h₂ h₂
  · exact congr_fun (hchoose hpred h₁.2.2.2 h₂.2.2) s₂
  · exact (h₂ ⟨h₁.1, h₁.2.1, by simpa only [isPerturbedControlSol_zero_iff] using h₁.2.2.2⟩).elim
  · exact (h₁ ⟨h₂.1, h₂.2.1, integrableOn_zero,
      by simpa only [isPerturbedControlSol_zero_iff] using h₂.2.2⟩).elim
  · rfl

/-- With zero process noise, `perturbedRefTraj` reduces identically to `refTraj`. -/
@[simp, grind =] theorem perturbedRefTraj_zero
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℝ) :
    perturbedRefTraj f u x₀ 0 t = refTraj f u x₀ t := by
  rw [perturbedRefTraj_def, refTraj_def, perturbedControlFlow_zero]

/-- Under `C¹` regularity of `f`, piecewise continuity of `u`, and integrability of `w` on
`[s₁, s₂]` (`0 ≤ s₁`), any Carathéodory solution `γ` agrees with
`s ↦ perturbedControlFlow f u w s s₁ ξ` across `[s₁, s₂]`. -/
theorem perturbedControlFlow_eq_of_isPerturbedControlSol
    {w : ℝ → EuclideanSpace ℝ (Fin n_x)} {s₁ s₂ : ℝ} {ξ : EuclideanSpace ℝ (Fin n_x)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n_x)} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hw : IntegrableOn w (Icc s₁ s₂) volume)
    (hs₁ : 0 ≤ s₁) (hγ : IsPerturbedControlSol f u w s₁ s₂ ξ γ) :
    ∀ s ∈ Icc s₁ s₂, perturbedControlFlow f u w s s₁ ξ = γ s := by
  intro s hs
  have hγs : IsPerturbedControlSol f u w s₁ s ξ γ := hγ.mono_right hs.2
  have hws : IntegrableOn w (Icc s₁ s) volume := hw.mono_set (Icc_subset_Icc_right hs.2)
  have hex : 0 ≤ s₁ ∧ s₁ ≤ s ∧ IntegrableOn w (Icc s₁ s) volume ∧
      ∃ γ', IsPerturbedControlSol f u w s₁ s ξ γ' := ⟨hs₁, hs.1, hws, γ, hγs⟩
  rw [perturbedControlFlow_def, dite_eq_left hex]
  exact (Classical.choose_spec hex.2.2.2).unique hf hu hws hs₁ hs.1 hγs ⟨hs.1, le_rfl⟩

/-- Under `HasGlobalPerturbedFlow f u`, `s ↦ perturbedControlFlow f u w s s₁ ξ` is the unique
Carathéodory solution of `x' = f(x, u) + w` on `[s₁, s₂]` (`0 ≤ s₁ ≤ s₂`) for any
`w ∈ Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc s₁ s₂))`. -/
theorem isPerturbedControlSol_perturbedControlFlow {s₁ s₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (ξ : EuclideanSpace ℝ (Fin n_x))
    (w : Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict (Icc s₁ s₂))) :
    IsPerturbedControlSol f u w s₁ s₂ ξ (fun s ↦ perturbedControlFlow f u w s s₁ ξ) := by
  obtain ⟨γ, hγ⟩ := hpflow hs₁ hs₁₂ ξ w
  have heq : EqOn (fun s ↦ perturbedControlFlow f u w s s₁ ξ) γ (Icc s₁ s₂) :=
    perturbedControlFlow_eq_of_isPerturbedControlSol hf hu (integrableOn_lp_top w) hs₁ hγ
  refine ⟨hγ.1.congr heq, fun s hs ↦ ?_⟩
  rw [heq hs, hγ.2 s hs]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs.1] at hτ
  rw [heq ⟨hτ.1, hτ.2.trans hs.2⟩]

/-- Almost-everywhere congruence of `perturbedControlFlow` on `Icc s₁ s₂` for `s ≤ s₂`. -/
theorem perturbedControlFlow_congr_ae {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {s₁ s₂ s : ℝ} (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U) (hs : s ≤ s₂)
    (hw : w₁ =ᵐ[volume.restrict (Icc s₁ s₂)] w₂) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    perturbedControlFlow f u w₁ s s₁ ξ = perturbedControlFlow f u w₂ s s₁ ξ := by
  classical
  have hws : w₁ =ᵐ[volume.restrict (Icc s₁ s)] w₂ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) hw
  rw [perturbedControlFlow_def, perturbedControlFlow_def]; split_ifs with h₁ h₂ h₂
  · exact (Classical.choose_spec h₁.2.2.2).unique hf hu h₁.2.2.1 h₁.1 h₁.2.1
      ((Classical.choose_spec h₂.2.2.2).congr_ae hws.symm) ⟨h₁.2.1, le_rfl⟩
  · obtain ⟨γ, hγ⟩ := h₁.2.2.2
    exact (h₂ ⟨h₁.1, h₁.2.1, h₁.2.2.1.congr_fun_ae hws, γ, hγ.congr_ae hws⟩).elim
  · obtain ⟨γ, hγ⟩ := h₂.2.2.2
    exact (h₁ ⟨h₂.1, h₂.2.1, h₂.2.2.1.congr_fun_ae hws.symm, γ, hγ.congr_ae hws.symm⟩).elim
  · rfl

/-- Almost-everywhere congruence of `perturbedRefTraj` on `Icc 0 t` for `s ≤ t`. -/
theorem perturbedRefTraj_congr_ae {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n_x)} {t s : ℝ}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U) (hs : s ≤ t)
    (hw : w₁ =ᵐ[volume.restrict (Icc 0 t)] w₂) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    perturbedRefTraj f u x₀ w₁ s = perturbedRefTraj f u x₀ w₂ s :=
  perturbedControlFlow_congr_ae hf hu hs hw x₀

/-- Restricting an `Lp ∞` process-noise signal to `S₁ ⊆ S₂` containing `Icc 0 s` preserves
`perturbedRefTraj` at time `s`. -/
theorem perturbedRefTraj_restrictLpCLM {S₁ S₂ : Set ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hsub : S₁ ⊆ S₂) (hIcc : Icc 0 s ⊆ S₁) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (w : Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict S₂)) :
    perturbedRefTraj f u x₀ (restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) hsub w) s =
      perturbedRefTraj f u x₀ w s :=
  perturbedRefTraj_congr_ae hf hu le_rfl
    (ae_restrict_of_ae_restrict_of_subset hIcc (restrictLpCLM_coeFn_ae hsub w)) x₀

/-- Zero-extending an `Lp ∞` process-noise signal from `S₁` to `S₂ ⊇ S₁` preserves
`perturbedRefTraj` at time `s` whenever `Icc 0 s ⊆ S₁`. -/
theorem perturbedRefTraj_extendZeroLpCLM {S₁ S₂ : Set ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U) (hS₁ : MeasurableSet S₁)
    (hsub : S₁ ⊆ S₂) (hIcc : Icc 0 s ⊆ S₁) (x₀ : EuclideanSpace ℝ (Fin n_x))
    (w : Lp (EuclideanSpace ℝ (Fin n_x)) ∞ (volume.restrict S₁)) :
    perturbedRefTraj f u x₀ (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_x)) hS₁ hsub w) s =
      perturbedRefTraj f u x₀ w s :=
  perturbedRefTraj_congr_ae hf hu le_rfl
    (ae_restrict_of_ae_restrict_of_subset hIcc
      (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ hS₁.nullMeasurableSet hsub w)) x₀

/-- Bundled perturbed reference path `s ↦ perturbedRefTraj f u x₀ w s.1` in
`C(Icc 0 t, ℝ^{n_x})`. -/
noncomputable def perturbedRefPath
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℝ)
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t) (w : ProcNoiseLp n_x t) :
    C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) :=
  ⟨fun s ↦ perturbedRefTraj f u x₀ w s.1,
    (isPerturbedControlSol_perturbedControlFlow hf hu hpflow le_rfl ht x₀ w).1.comp_continuous
      continuous_subtype_val Subtype.prop⟩

theorem perturbedRefPath_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) (t : ℝ)
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t) (w : ProcNoiseLp n_x t) :
    perturbedRefPath f u x₀ t hf hu hpflow ht w =
      ⟨fun s ↦ perturbedRefTraj f u x₀ w s.1,
        (isPerturbedControlSol_perturbedControlFlow hf hu hpflow le_rfl ht x₀ w).1.comp_continuous
          continuous_subtype_val Subtype.prop⟩ := rfl

@[simp, grind =] theorem perturbedRefPath_apply {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t) (w : ProcNoiseLp n_x t) (s : Icc 0 t) :
    perturbedRefPath f u x₀ t hf hu hpflow ht w s = perturbedRefTraj f u x₀ w s.1 := rfl

/-- Banach-space Picard fixed-point equation for `perturbedRefPath` in `C(Icc 0 t, ℝ^{n_x})`. -/
theorem perturbedRefPath_eq_const_add_primCLM {t : ℝ} {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t) (w : ProcNoiseLp n_x t) :
    perturbedRefPath f u x₀ t hf hu hpflow ht w = ContinuousMap.const (Icc 0 t) x₀ +
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht
        (nemLp hu le_rfl ht hf.continuous (perturbedRefPath f u x₀ t hf hu hpflow ht w) + w) := by
  let γ := perturbedRefPath f u x₀ t hf hu hpflow ht w
  have hsol := isPerturbedControlSol_perturbedControlFlow hf hu hpflow le_rfl ht x₀ w
  refine ContinuousMap.ext fun s ↦ ?_
  have hsol_s : perturbedRefTraj f u x₀ w s.1 = _ := hsol.2 s.1 s.2
  rw [ContinuousMap.add_apply, ContinuousMap.const_apply, primCLM_apply, perturbedRefPath_apply,
    hsol_s]; congr 1
  have hsub : uIoc 0 s.1 ⊆ Icc 0 t :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  refine intervalIntegral.integral_congr_ae_restrict ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_add (nemLp hu le_rfl ht hf.continuous γ) w),
    ae_restrict_of_ae_restrict_of_subset hsub (nemLp_coeFn_ae hu le_rfl ht hf.continuous γ),
    ae_restrict_mem measurableSet_uIoc] with τ hadd hnem hτ
  rw [hadd, Pi.add_apply, hnem, IccExtend_of_mem ht γ (hsub hτ), perturbedRefPath_apply,
    perturbedRefTraj_def]

end PerturbedFlow

/-! ## 3. Smoothness, Variational Equation in `w`, and Uniform Bounds on `Lp ∞` Balls -/

section SmoothnessAndBounds

variable {n_x n_u : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
  {x₀ : EuclideanSpace ℝ (Fin n_x)}

private noncomputable def stateJac
    (g : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)) :
    EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) →
      (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x)) :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))
    (EuclideanSpace ℝ (Fin n_x))).flip (.inl ℝ _ _)) ∘ fderiv ℝ g)

private lemma continuous_stateJac (hf : ContDiff ℝ 1 f) : Continuous (stateJac f) :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n_x))
    (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u))
    (EuclideanSpace ℝ (Fin n_x))).flip (.inl ℝ _ _)).continuous).comp
      (hf.continuous_fderiv one_ne_zero)

private lemma eq_perturbedRefPath_of_picard_zero {t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t)
    {w : ProcNoiseLp n_x t} {γ : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x))}
    (h0 : γ - ContinuousMap.const (Icc 0 t) x₀ -
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht (nemLp hu le_rfl ht hf.continuous γ + w) = 0) :
    γ = perturbedRefPath f u x₀ t hf hu hpflow ht w := by
  have hγ_eq : γ = ContinuousMap.const (Icc 0 t) x₀ +
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht (nemLp hu le_rfl ht hf.continuous γ + w) :=
    sub_eq_zero.mp (by rwa [sub_sub] at h0)
  have hsol : IsPerturbedControlSol f u w 0 t x₀ (IccExtend ht γ) := by
    refine ⟨γ.continuous.Icc_extend'.continuousOn, fun s hs ↦ ?_⟩
    rw [IccExtend_of_mem ht γ hs]
    have happ := congr_arg (fun η : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) ↦ η ⟨s, hs⟩) hγ_eq
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, primCLM_apply] at happ
    rw [happ]; congr 1
    have hsub : uIoc 0 s ⊆ Icc 0 t :=
      uIoc_of_le hs.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_add (nemLp hu le_rfl ht hf.continuous γ) w),
      ae_restrict_of_ae_restrict_of_subset hsub (nemLp_coeFn_ae hu le_rfl ht hf.continuous γ)]
      with τ hadd hnem using by rw [hadd, Pi.add_apply, hnem]
  refine ContinuousMap.ext fun s ↦ ?_
  rw [perturbedRefPath_apply, perturbedRefTraj_def,
    perturbedControlFlow_eq_of_isPerturbedControlSol hf hu (integrableOn_lp_top w) le_rfl hsol
      s.1 s.2, IccExtend_of_mem ht γ s.2]

private lemma exists_contDiffAt_of_picard_ift {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m)
    {Ψ : X × C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) → C(Icc 0 t, EuclideanSpace ℝ (Fin n_x))}
    (hΨ : ContDiff ℝ m Ψ) {z₀ : X} {y₀ : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x))}
    (h0 : Ψ (z₀, y₀) = 0)
    {M₀ : Lp (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x)) ∞
      (volume.restrict (Icc 0 t))}
    (hfd : HasFDerivAt (fun y ↦ Ψ (z₀, y))
      (ContinuousLinearMap.id ℝ C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) -
        (primCLM (EuclideanSpace ℝ (Fin n_x)) ht).comp
          (evalPathCLM (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x)) ht M₀)) y₀) :
    ∃ ψ : X → C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)),
      ContDiffAt ℝ m ψ z₀ ∧ ∀ᶠ z in 𝓝 z₀, Ψ (z, ψ z) = 0 := by
  have hm_ne : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hm)
  let u₀ : X × C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) := (z₀, y₀)
  have hfderiv_comp :
      fderiv ℝ Ψ u₀ ∘L .inr ℝ X C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) =
      ContinuousLinearMap.id ℝ C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) -
        (primCLM (EuclideanSpace ℝ (Fin n_x)) ht).comp
          (evalPathCLM (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x)) ht M₀) :=
    (((hΨ.differentiable hm_ne u₀).hasFDerivAt.comp y₀
      ((hasFDerivAt_const z₀ y₀).prodMk (hasFDerivAt_id y₀)))).unique hfd
  have hi : (fderiv ℝ Ψ u₀ ∘L .inr ℝ X C(Icc 0 t, EuclideanSpace ℝ (Fin n_x))).IsInvertible :=
    hfderiv_comp ▸ picardLinearIsInvertible ht M₀
  obtain ⟨W, hW_open, hz₀W, hψ_smooth⟩ :=
    hΨ.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (mem_univ u₀) hm_ne hi
  let hΨ_at : ContDiffAt ℝ m Ψ u₀ := hΨ.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (mem_univ u₀))
  refine ⟨hΨ_at.implicitFunction hm_ne hi, hψ_smooth.contDiffAt (hW_open.mem_nhds hz₀W), ?_⟩
  filter_upwards [hΨ_at.eventually_apply_implicitFunction hm_ne hi] with z hz
  rwa [show Ψ u₀ = 0 from h0] at hz

/-- `C^m` smoothness (`1 ≤ m`) of `w ↦ perturbedRefPath ... w` from `ProcNoiseLp n_x t` into
`C(Icc 0 t, ℝ^{n_x})`, proved via the Banach-space implicit function theorem. -/
theorem contDiff_perturbedRefPath {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t) :
    ContDiff ℝ m
      (perturbedRefPath f u x₀ t (hf.of_le (by exact_mod_cast hm)) hu hpflow ht) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm)
  let Γ := perturbedRefPath f u x₀ t hf1 hu hpflow ht
  let Ψ : ProcNoiseLp n_x t × C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) →
      C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) := fun p ↦
    p.2 - ContinuousMap.const (Icc 0 t) x₀ -
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht (nemLp hu le_rfl ht hf.continuous p.2 + p.1)
  have hΨ : ContDiff ℝ m Ψ := (contDiff_snd.sub contDiff_const).sub
    ((primCLM (EuclideanSpace ℝ (Fin n_x)) ht).contDiff.comp
      (((contDiff_nemLp hu le_rfl ht hf).comp contDiff_snd).add contDiff_fst))
  refine contDiff_iff_contDiffAt.mpr fun w₀ ↦ ?_
  obtain ⟨ψ, hψ, hev⟩ := exists_contDiffAt_of_picard_ift ht hm hΨ
    (by dsimp only [Ψ, Γ]; rw [sub_sub, sub_eq_zero]
        exact perturbedRefPath_eq_const_add_primCLM hf1 hu hpflow ht w₀)
    (((hasFDerivAt_id (Γ w₀)).sub_const (ContinuousMap.const (Icc 0 t) x₀)).sub
      ((primCLM (EuclideanSpace ℝ (Fin n_x)) ht).hasFDerivAt.comp (Γ w₀)
        ((hasFDerivAt_nemLp hu le_rfl ht hf1 (Γ w₀)).add_const w₀)))
  exact hψ.congr_of_eventuallyEq
    (hev.mono fun w hw ↦ (eq_perturbedRefPath_of_picard_zero hf1 hu hpflow ht hw).symm)

/-- `C^m` smoothness (`1 ≤ m`) of `w ↦ perturbedRefTraj f u x₀ w s` on `ProcNoiseLp n_x t` for
every `s ∈ [0, t]`. -/
theorem contDiff_perturbedRefTraj_w {t s : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hs : s ∈ Icc 0 t) :
    ContDiff ℝ m (fun w : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w s) := by
  let ev : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) →L[ℝ] EuclideanSpace ℝ (Fin n_x) :=
    ContinuousMap.evalCLM ℝ ⟨s, hs⟩
  exact ev.contDiff.comp (contDiff_perturbedRefPath (x₀ := x₀) hm hf hu hpflow (hs.1.trans hs.2))

/-- `C^m` smoothness (`1 ≤ m`) of `w ↦ perturbedRefTraj f u x₀ w s` on `GlobalProcNoiseLp n_x` for
every time `s : ℝ`. -/
theorem contDiff_perturbedRefTraj_global_w {s : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) :
    ContDiff ℝ m (fun w : GlobalProcNoiseLp n_x ↦ perturbedRefTraj f u x₀ w s) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm)
  by_cases hs : 0 ≤ s
  · let R_s := restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)
    have heq : (fun w : GlobalProcNoiseLp n_x ↦ perturbedRefTraj f u x₀ w s) =
        (fun w' : ProcNoiseLp n_x s ↦ perturbedRefTraj f u x₀ w' s) ∘ R_s :=
      funext fun w ↦ (perturbedRefTraj_restrictLpCLM hf1 hu _ subset_rfl x₀ w).symm
    rw [heq]
    exact (contDiff_perturbedRefTraj_w hm hf hu hpflow ⟨hs, le_rfl⟩).comp R_s.contDiff
  · have heq : (fun w : GlobalProcNoiseLp n_x ↦ perturbedRefTraj f u x₀ w s) = fun _ ↦ x₀ :=
      funext fun _ ↦ by
        rw [perturbedRefTraj_def, perturbedControlFlow_def, dite_eq_right fun hc ↦ hs hc.2.1]
    rw [heq]; exact contDiff_const

private lemma fderiv_perturbedRefTraj_eq_evalCLM_comp_fderiv {t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t)
    (s : Icc 0 t) (w : ProcNoiseLp n_x t) :
    fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s.1) w =
      (ContinuousMap.evalCLM ℝ s).comp
        (fderiv ℝ (perturbedRefPath f u x₀ t hf hu hpflow ht) w) := by
  have hpath := (contDiff_perturbedRefPath (x₀ := x₀) le_rfl hf hu hpflow ht).differentiable
    one_ne_zero w
  exact ((ContinuousMap.evalCLM ℝ s).hasFDerivAt.comp w hpath.hasFDerivAt).fderiv

private lemma fderiv_perturbedRefPath_eq {t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t)
    (w Δw : ProcNoiseLp n_x t) :
    fderiv ℝ (perturbedRefPath f u x₀ t hf hu hpflow ht) w Δw =
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht Δw +
        primCLM (EuclideanSpace ℝ (Fin n_x)) ht
          (evalPathCLM (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x)) ht
            (nemLp hu le_rfl ht (continuous_stateJac hf)
              (perturbedRefPath f u x₀ t hf hu hpflow ht w))
            (fderiv ℝ (perturbedRefPath f u x₀ t hf hu hpflow ht) w Δw)) := by
  let Γ := perturbedRefPath f u x₀ t hf hu hpflow ht
  have hΓ_fd : HasFDerivAt Γ (fderiv ℝ Γ w) w :=
    ((contDiff_perturbedRefPath (x₀ := x₀) le_rfl hf hu hpflow ht).differentiable
      one_ne_zero w).hasFDerivAt
  have hnem := ((hasFDerivAt_nemLp hu le_rfl ht hf (Γ w)).comp w hΓ_fd).add (hasFDerivAt_id w)
  have hrhs := (((primCLM (EuclideanSpace ℝ (Fin n_x)) ht).hasFDerivAt.comp w hnem).const_add
    (ContinuousMap.const (Icc 0 t) x₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ perturbedRefPath_eq_const_add_primCLM hf hu hpflow ht w')
  have happ := congr_arg
    (fun T : ProcNoiseLp n_x t →L[ℝ] C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) ↦ T Δw)
    (hΓ_fd.unique hrhs)
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
    map_add] at happ
  conv_lhs => rw [happ]
  exact add_comm _ _

/-- At initial time `0`, the process-noise Fréchet derivative of `perturbedRefTraj` vanishes. -/
theorem fderiv_perturbedRefTraj_zero_time {t : ℝ} (w : ProcNoiseLp n_x t) :
    fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' 0) w = 0 := by simp

/-- Continuity on `Icc 0 t` of the process-noise directional variation
`s ↦ fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w Δw`. -/
theorem continuousOn_fderiv_perturbedRefTraj_apply {t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t)
    (w Δw : ProcNoiseLp n_x t) :
    ContinuousOn
      (fun s ↦ fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w Δw)
      (Icc 0 t) := by
  let Z := fderiv ℝ (perturbedRefPath f u x₀ t hf hu hpflow ht) w Δw
  refine continuousOn_iff_continuous_domRestrict.mpr (Z.continuous.congr fun s ↦ ?_)
  rw [domRestrict_apply, fderiv_perturbedRefTraj_eq_evalCLM_comp_fderiv hf hu hpflow ht s w]; rfl

private lemma primCLM_evalPath_stateJac_add_apply {t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t)
    (w Δw : ProcNoiseLp n_x t) (Y : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x))) (s : Icc 0 t) :
    primCLM (EuclideanSpace ℝ (Fin n_x)) ht
      (evalPathCLM (EuclideanSpace ℝ (Fin n_x)) (EuclideanSpace ℝ (Fin n_x)) ht
        (nemLp hu le_rfl ht (continuous_stateJac hf)
          (perturbedRefPath f u x₀ t hf hu hpflow ht w)) Y + Δw) s =
      ∫ τ in (0 : ℝ)..s.1,
        (stateJac f (perturbedRefTraj f u x₀ w τ, u τ) (IccExtend ht Y τ) + Δw τ) := by
  let Γ := perturbedRefPath f u x₀ t hf hu hpflow ht
  let M_w := nemLp hu le_rfl ht (continuous_stateJac hf) (Γ w)
  have hsub : uIoc 0 s.1 ⊆ Icc 0 t :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  rw [primCLM_apply]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (Lp.coeFn_add (evalPathCLM _ _ ht M_w Y) Δw),
    ae_restrict_of_ae_restrict_of_subset hsub (evalPathCLM_coeFn_ae ht M_w Y),
    ae_restrict_of_ae_restrict_of_subset hsub
      (nemLp_coeFn_ae hu le_rfl ht (continuous_stateJac hf) (Γ w)),
    ae_restrict_mem measurableSet_uIoc] with τ hadd hev hnem hτ
  rw [hadd, Pi.add_apply, hev, hnem, IccExtend_of_mem ht (Γ w) (hsub hτ), perturbedRefPath_apply]

/-- Linear Carathéodory integral equation for `z(s) = d_w x̃(s, w) Δw` on `Icc 0 t` (`0 ≤ t`). -/
theorem fderiv_perturbedRefTraj_eq_integral {t s : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hs : s ∈ Icc 0 t) (w Δw : ProcNoiseLp n_x t) :
    fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w Δw =
      ∫ τ in (0 : ℝ)..s,
        (((fderiv ℝ f (perturbedRefTraj f u x₀ w τ, u τ)).comp (.inl ℝ _ _))
          (fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' τ) w Δw) +
            Δw τ) := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  let Z := fderiv ℝ (perturbedRefPath f u x₀ t hf hu hpflow ht) w Δw
  have happ := congr_arg (fun η : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) ↦ η ⟨s, hs⟩)
    (fderiv_perturbedRefPath_eq (x₀ := x₀) hf hu hpflow ht w Δw)
  rw [fderiv_perturbedRefTraj_eq_evalCLM_comp_fderiv hf hu hpflow ht ⟨s, hs⟩ w]
  change Z ⟨s, hs⟩ = _
  rw [happ, ← map_add (primCLM (EuclideanSpace ℝ (Fin n_x)) ht), add_comm Δw,
    primCLM_evalPath_stateJac_add_apply hf hu hpflow ht w Δw Z ⟨s, hs⟩]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs.1] at hτ
  rw [IccExtend_of_mem ht Z ⟨hτ.1, hτ.2.trans hs.2⟩,
    fderiv_perturbedRefTraj_eq_evalCLM_comp_fderiv hf hu hpflow ht ⟨τ, hτ.1, hτ.2.trans hs.2⟩ w]
  rfl

/-- Uniqueness of the variational Cauchy problem for `d_w x̃(·, w) Δw` on `Icc 0 t`. -/
theorem eqOn_fderiv_perturbedRefTraj_of_integral {t : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (ht : 0 ≤ t) (w Δw : ProcNoiseLp n_x t)
    (hz_cont : ContinuousOn z (Icc 0 t))
    (hz_eq : ∀ s ∈ Icc 0 t, z s = ∫ τ in (0 : ℝ)..s,
      (((fderiv ℝ f (perturbedRefTraj f u x₀ w τ, u τ)).comp (.inl ℝ _ _)) (z τ) + Δw τ)) :
    EqOn z (fun s ↦ fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w Δw)
      (Icc 0 t) := by
  let M_w := nemLp hu le_rfl ht (continuous_stateJac hf)
    (perturbedRefPath f u x₀ t hf hu hpflow ht w)
  let Z := fderiv ℝ (perturbedRefPath f u x₀ t hf hu hpflow ht) w Δw
  let Z' : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) := ⟨(Icc 0 t).domRestrict z, hz_cont.domRestrict⟩
  have hZ'_pic : picardLinearEquiv ht M_w Z' = primCLM (EuclideanSpace ℝ (Fin n_x)) ht Δw := by
    rw [picardLinearEquiv_apply, sub_eq_iff_eq_add, add_comm,
      ← map_add (primCLM (EuclideanSpace ℝ (Fin n_x)) ht)]
    refine ContinuousMap.ext fun s ↦ ?_
    change z s.1 = _
    rw [hz_eq s.1 s.2, primCLM_evalPath_stateJac_add_apply hf hu hpflow ht w Δw Z' s]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le s.2.1] at hτ
    rw [IccExtend_of_mem ht Z' ⟨hτ.1, hτ.2.trans s.2.2⟩]; rfl
  have hZ_pic : picardLinearEquiv ht M_w Z = primCLM (EuclideanSpace ℝ (Fin n_x)) ht Δw := by
    rw [picardLinearEquiv_apply, sub_eq_iff_eq_add]
    exact fderiv_perturbedRefPath_eq hf hu hpflow ht w Δw
  have hZZ' : Z' = Z := (picardLinearEquiv ht M_w).injective (hZ'_pic.trans hZ_pic.symm)
  intro s hs; dsimp only
  rw [fderiv_perturbedRefTraj_eq_evalCLM_comp_fderiv hf hu hpflow ht ⟨s, hs⟩ w]
  exact congr_arg (fun η : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) ↦ η ⟨s, hs⟩) hZZ'

private lemma isCompact_lipschitz_zero_Icc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 ≤ t) (K_lip : ℝ≥0) :
    IsCompact {W : C(Icc 0 t, E) | LipschitzWith K_lip W ∧ W ⟨0, left_mem_Icc.mpr ht⟩ = 0} := by
  let t₀ : Icc 0 t := ⟨0, left_mem_Icc.mpr ht⟩
  set A := {W : C(Icc 0 t, E) | LipschitzWith K_lip W ∧ W t₀ = 0}
  have hA_closed : IsClosed A :=
    ((isClosed_setOfPred_lipschitzWith K_lip).preimage continuous_coeFun).inter
      (isClosed_eq (continuous_eval_const t₀) continuous_const)
  have hequi : Equicontinuous fun W : A ↦ ⇑(W : C(Icc 0 t, E)) :=
    (LipschitzWith.uniformEquicontinuous _ K_lip fun W ↦ W.2.1).equicontinuous
  have hball (s : Icc 0 t) : ∃ Q : Set E, IsCompact Q ∧ ∀ W : A, (W : C(Icc 0 t, E)) s ∈ Q := by
    refine ⟨closedBall 0 ((K_lip : ℝ) * t), ProperSpace.isCompact_closedBall _ _, fun W ↦ ?_⟩
    have hd := W.2.1.dist_le_mul s t₀
    rw [W.2.2, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg s.2.1] at hd
    exact mem_closedBall.mpr (hd.trans (mul_le_mul_of_nonneg_left s.2.2 K_lip.2))
  have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hball
  rw [Subtype.range_coe] at hrange
  exact hrange.of_isClosed_subset hA_closed subset_closure

private lemma lipschitz_primCLM_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t ν_t : ℝ} (ht : 0 ≤ t) (hν : 0 ≤ ν_t)
    {w : Lp E ∞ (volume.restrict (Icc 0 t))} (hw : ‖w‖ ≤ ν_t) :
    LipschitzWith ⟨ν_t, hν⟩ (primCLM E ht w) ∧
      primCLM E ht w ⟨0, left_mem_Icc.mpr ht⟩ = 0 := by
  refine ⟨lipschitzWith_iff_dist_le_mul.mpr fun s₁ s₂ ↦ ?_, by simp⟩
  have hstep : ∀ a b : Icc 0 t, a.1 ≤ b.1 →
      dist (primCLM E ht w a) (primCLM E ht w b) ≤ ν_t * dist a b := by
    intro a b hab
    have hi₁ : IntervalIntegrable w volume 0 a.1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le a.2.1).mpr
        ((integrableOn_lp_top w).mono_set (Icc_subset_Icc_right a.2.2))
    have hi₂ : IntervalIntegrable w volume a.1 b.1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((integrableOn_lp_top w).mono_set (Icc_subset_Icc a.2.1 b.2.2))
    have hdiff : primCLM E ht w b - primCLM E ht w a = ∫ τ in a.1..b.1, w τ := by
      rw [primCLM_apply, primCLM_apply, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
        add_sub_cancel_left]
    have hsub : uIoc a.1 b.1 ⊆ Icc 0 t :=
      uIoc_of_le hab ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc a.2.1 b.2.2)
    have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc a.1 b.1 → ‖w τ‖ ≤ ν_t :=
      ae_imp_of_ae_restrict ((ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_lp_top w)).mono
        fun _ hτ ↦ hτ.trans hw)
    rw [dist_comm, dist_eq_norm, hdiff, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rcases le_total s₁.1 s₂.1 with hs | hs
  · exact hstep s₁ s₂ hs
  · rw [dist_comm, dist_comm s₁ s₂]; exact hstep s₂ s₁ hs

private lemma exists_primCLM_eq_of_lipschitz_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 ≤ t) {K_lip : ℝ≥0}
    {W : C(Icc 0 t, E)} (hW_lip : LipschitzWith K_lip W)
    (hW0 : W ⟨0, left_mem_Icc.mpr ht⟩ = 0) :
    ∃ w : Lp E ∞ (volume.restrict (Icc 0 t)), primCLM E ht w = W := by
  let W_ext : ℝ → E := IccExtend ht W
  have hW_ext_lip : LipschitzWith K_lip W_ext := by
    simpa only [W_ext, IccExtend, mul_one] using hW_lip.comp (LipschitzWith.projIcc ht)
  have hv_mem : MemLp (deriv W_ext) ∞ (volume.restrict (Icc 0 t)) :=
    memLp_top_of_bound (aestronglyMeasurable_deriv W_ext _) K_lip
      (Eventually.of_forall fun _ ↦ norm_deriv_le_of_lipschitz hW_ext_lip)
  refine ⟨hv_mem.toLp (deriv W_ext), ContinuousMap.ext fun s ↦ ?_⟩
  have hsub : uIoc 0 s.1 ⊆ Icc 0 t :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  have hAC : AbsolutelyContinuousOnInterval W_ext 0 s.1 :=
    (hW_ext_lip.lipschitzOnWith (s := uIcc 0 s.1)).absolutelyContinuousOnInterval
  rw [primCLM_apply, intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset hsub hv_mem.coeFn_toLp),
    hAC.integral_deriv_eq_sub_of_finiteDimensional]
  dsimp only [W_ext]
  rw [IccExtend_of_mem ht W s.2, IccExtend_of_mem ht W (left_mem_Icc.mpr ht), hW0, sub_zero]

private lemma shifted_picard_unique {t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (ht : 0 ≤ t)
    {W y₁ y₂ : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x))}
    (hy₁ : y₁ - ContinuousMap.const (Icc 0 t) x₀ -
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht (nemLp hu le_rfl ht hf.continuous (y₁ + W)) = 0)
    (hy₂ : y₂ - ContinuousMap.const (Icc 0 t) x₀ -
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht (nemLp hu le_rfl ht hf.continuous (y₂ + W)) = 0) :
    y₁ = y₂ := by
  have heq : EqOn (IccExtend ht y₁) (IccExtend ht y₂) (Icc 0 t) := by
    refine eqOn_of_sub_eq_integral_shifted (W := IccExtend ht W) hf hu le_rfl ht
      y₁.continuous.Icc_extend'.continuousOn y₂.continuous.Icc_extend'.continuousOn
      W.continuous.Icc_extend'.continuousOn fun s hs ↦ ?_
    have h₁ := congr_arg (fun η : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) ↦ η ⟨s, hs⟩)
      (sub_eq_zero.mp (by rwa [sub_sub] at hy₁))
    have h₂ := congr_arg (fun η : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) ↦ η ⟨s, hs⟩)
      (sub_eq_zero.mp (by rwa [sub_sub] at hy₂))
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at h₁ h₂
    rw [IccExtend_of_mem ht y₁ hs, IccExtend_of_mem ht y₂ hs, h₁, h₂, add_sub_add_left_eq_sub,
      ← ContinuousMap.sub_apply, ← map_sub, primCLM_apply]
    have hsub : uIoc 0 s ⊆ Icc 0 t :=
      uIoc_of_le hs.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_sub (nemLp hu le_rfl ht hf.continuous (y₁ + W))
          (nemLp hu le_rfl ht hf.continuous (y₂ + W))),
      ae_restrict_of_ae_restrict_of_subset hsub
        (nemLp_coeFn_ae hu le_rfl ht hf.continuous (y₁ + W)),
      ae_restrict_of_ae_restrict_of_subset hsub
        (nemLp_coeFn_ae hu le_rfl ht hf.continuous (y₂ + W)),
      ae_restrict_mem measurableSet_uIoc] with τ hsub_fn hnem₁ hnem₂ hτ
    rw [hsub_fn, Pi.sub_apply, hnem₁, hnem₂, IccExtend_of_mem ht (y₁ + W) (hsub hτ),
      IccExtend_of_mem ht (y₂ + W) (hsub hτ), IccExtend_of_mem ht y₁ (hsub hτ),
      IccExtend_of_mem ht y₂ (hsub hτ), IccExtend_of_mem ht W (hsub hτ)]; rfl
  refine ContinuousMap.ext fun s ↦ ?_
  have hs := heq s.2; rwa [IccExtend_of_mem ht y₁ s.2, IccExtend_of_mem ht y₂ s.2] at hs

/-- Uniform state-norm bound on `perturbedRefTraj f u x₀ w s` across all `s ∈ [0, t]` and all
process-noise signals `w ∈ ProcNoiseLp n_x t` in any closed ball `‖w‖ ≤ ν_t` (`ν_t > 0`), proved
via Arzelà–Ascoli compactness of Lipschitz primitives and the Banach implicit function theorem. -/
theorem exists_bound_perturbedRefTraj_ball {t ν_t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (ht : 0 ≤ t) (hν : 0 < ν_t) :
    ∃ M > 0, ∀ s ∈ Icc 0 t, ∀ w : ProcNoiseLp n_x t, ‖w‖ ≤ ν_t →
      ‖perturbedRefTraj f u x₀ w s‖ ≤ M := by
  let K_lip : ℝ≥0 := ⟨ν_t, hν.le⟩
  let K : Set C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) :=
    {W | LipschitzWith K_lip W ∧ W ⟨0, left_mem_Icc.mpr ht⟩ = 0}
  have hK_compact : IsCompact K :=
    isCompact_lipschitz_zero_Icc (EuclideanSpace ℝ (Fin n_x)) ht K_lip
  let Φ : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) × C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) →
      C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)) := fun p ↦
    p.2 - ContinuousMap.const (Icc 0 t) x₀ -
      primCLM (EuclideanSpace ℝ (Fin n_x)) ht (nemLp hu le_rfl ht hf.continuous (p.2 + p.1))
  have hΦ : ContDiff ℝ 1 Φ := (contDiff_snd.sub contDiff_const).sub
    ((primCLM (EuclideanSpace ℝ (Fin n_x)) ht).contDiff.comp
      ((contDiff_nemLp hu le_rfl ht hf).comp (contDiff_snd.add contDiff_fst)))
  let Γ := perturbedRefPath f u x₀ t hf hu hpflow ht
  have hsol_prim : ∀ w : ProcNoiseLp n_x t,
      Φ (primCLM (EuclideanSpace ℝ (Fin n_x)) ht w,
        Γ w - primCLM (EuclideanSpace ℝ (Fin n_x)) ht w) = 0 := fun w ↦ by
    dsimp only [Φ]; rw [sub_add_cancel, sub_sub, sub_eq_zero]
    have heq := perturbedRefPath_eq_const_add_primCLM (x₀ := x₀) hf hu hpflow ht w
    rw [map_add] at heq
    calc
      Γ w - primCLM (EuclideanSpace ℝ (Fin n_x)) ht w =
          (ContinuousMap.const (Icc 0 t) x₀ +
            (primCLM _ ht (nemLp hu le_rfl ht hf.continuous (Γ w)) + primCLM _ ht w)) -
            primCLM _ ht w := by rw [← heq]
      _ = ContinuousMap.const (Icc 0 t) x₀ +
          primCLM _ ht (nemLp hu le_rfl ht hf.continuous (Γ w)) := by abel
  have hex_K : ∀ W : K, ∃ y : C(Icc 0 t, EuclideanSpace ℝ (Fin n_x)), Φ (W.1, y) = 0 := by
    rintro ⟨W, hW_lip, hW0⟩
    obtain ⟨w, rfl⟩ := exists_primCLM_eq_of_lipschitz_zero ht hW_lip hW0
    exact ⟨Γ w - primCLM (EuclideanSpace ℝ (Fin n_x)) ht w, hsol_prim w⟩
  choose sol hsol using hex_K
  have hsol_cont : Continuous sol := by
    rw [continuous_iff_continuousAt]; intro W₀
    have hnem_fd := ((hasFDerivAt_nemLp hu le_rfl ht hf (sol W₀ + W₀.1)).comp (sol W₀)
      ((hasFDerivAt_id (sol W₀)).add_const W₀.1)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hfd_inr := (((hasFDerivAt_id (sol W₀)).sub_const (ContinuousMap.const (Icc 0 t) x₀)).sub
      ((primCLM (EuclideanSpace ℝ (Fin n_x)) ht).hasFDerivAt.comp (sol W₀)
        hnem_fd)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨ψ, hψ, hev⟩ := exists_contDiffAt_of_picard_ift ht le_rfl hΦ (hsol W₀) hfd_inr
    refine (hψ.continuousAt.comp (continuous_subtype_val.continuousAt (x := W₀))).congr ?_
    filter_upwards [(continuous_subtype_val.continuousAt (x := W₀)).preimage_mem_nhds hev]
      with W hW using shifted_picard_unique hf hu ht hW (hsol W)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  obtain ⟨M₀, hM₀⟩ := (isCompact_range hsol_cont).exists_bound_of_continuousOn continuousOn_id
  refine ⟨max 1 M₀ + t * ν_t, by positivity, fun s hs w hw ↦ ?_⟩
  let P_w := primCLM (EuclideanSpace ℝ (Fin n_x)) ht w
  have hW_mem : P_w ∈ K := lipschitz_primCLM_of_norm_le ht hν.le hw
  have hy_eq : Γ w - P_w = sol ⟨P_w, hW_mem⟩ :=
    shifted_picard_unique hf hu ht (hsol_prim w) (hsol ⟨P_w, hW_mem⟩)
  have hy_norm : ‖Γ w - P_w‖ ≤ max 1 M₀ :=
    hy_eq ▸ (hM₀ _ ⟨⟨P_w, hW_mem⟩, rfl⟩).trans (le_max_right 1 M₀)
  have hW_norm : ‖P_w‖ ≤ t * ν_t :=
    ((norm_primCLM_le ht w).trans_eq (by rw [sub_zero])).trans (mul_le_mul_of_nonneg_left hw ht)
  refine (ContinuousMap.norm_coe_le_norm (Γ w) ⟨s, hs⟩).trans ?_
  calc
    ‖Γ w‖ = ‖(Γ w - P_w) + P_w‖ := by rw [sub_add_cancel]
    _ ≤ ‖Γ w - P_w‖ + ‖P_w‖ := norm_add_le _ _
    _ ≤ max 1 M₀ + t * ν_t := add_le_add hy_norm hW_norm

/-- Moving-horizon specialization of `exists_bound_perturbedRefTraj_ball`: for any `0 < T`, `T ≤ t`,
and `ν_t > 0`, `perturbedRefTraj f u x₀ w s` is uniformly bounded across `s ∈ [t - T, t]` and
`‖w‖ ≤ ν_t`. -/
theorem exists_bound_perturbedRefTraj_window {T t ν_t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hT : 0 < T) (ht : T ≤ t) (hν : 0 < ν_t) :
    ∃ M > 0, ∀ s ∈ Icc (t - T) t, ∀ w : ProcNoiseLp n_x t, ‖w‖ ≤ ν_t →
      ‖perturbedRefTraj f u x₀ w s‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_bound_perturbedRefTraj_ball (x₀ := x₀) hf hu hpflow (hT.le.trans ht) hν
  exact ⟨M, hM, fun s hs w hw ↦ hbound s ⟨(sub_nonneg.mpr ht).trans hs.1, hs.2⟩ w hw⟩

/-- Uniform operator-norm bound on the process-noise Fréchet derivative
`fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w` across all `s ∈ [0, t]`
and all `w ∈ ProcNoiseLp n_x t` in `‖w‖ ≤ ν_t` (`ν_t > 0`). -/
theorem exists_bound_fderiv_perturbedRefTraj_ball {t ν_t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (ht : 0 ≤ t) (hν : 0 < ν_t) :
    ∃ M_d > 0, ∀ s ∈ Icc 0 t, ∀ w : ProcNoiseLp n_x t, ‖w‖ ≤ ν_t →
      ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w‖ ≤ M_d := by
  obtain ⟨Mx, _, hMx⟩ := exists_bound_perturbedRefTraj_ball (x₀ := x₀) hf hu hpflow ht hν
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc le_rfl ht
  obtain ⟨σ₀, hσ₀⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Mx).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru)).exists_bound_of_continuousOn
      (continuous_stateJac hf).continuousOn
  let σ := max 0 σ₀
  have hσ_nonneg : 0 ≤ σ := le_max_left 0 σ₀
  let M_d := max 1 (t * Real.exp (σ * t))
  have hM_d_pos : 0 < M_d := lt_max_of_lt_left zero_lt_one
  refine ⟨M_d, hM_d_pos, fun s hs w hw ↦ ?_⟩
  let Γ := perturbedRefPath f u x₀ t hf hu hpflow ht
  have hM_norm : ‖nemLp hu le_rfl ht (continuous_stateJac hf) (Γ w)‖ ≤ σ :=
    norm_nemLp_le_of_forall hu le_rfl ht (continuous_stateJac hf) (Γ w) hσ_nonneg fun τ ↦
      (hσ₀ (Γ w τ, u τ.1)
        ⟨mem_closedBall_zero_iff.mpr (hMx τ.1 τ.2 w hw),
          mem_closedBall_zero_iff.mpr (hRu τ.1 τ.2)⟩).trans (le_max_right 0 σ₀)
  refine (fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w).opNorm_le_bound
    hM_d_pos.le fun Δw ↦ ?_
  rw [fderiv_perturbedRefTraj_eq_evalCLM_comp_fderiv hf hu hpflow ht ⟨s, hs⟩ w]
  have hZ_eq := fderiv_perturbedRefPath_eq (x₀ := x₀) hf hu hpflow ht w Δw
  have hZ_gr := norm_le_mul_exp_of_eq_add_primCLM ht hσ_nonneg hM_norm hZ_eq
  rw [sub_zero] at hZ_gr
  have hprim_le : ‖primCLM (EuclideanSpace ℝ (Fin n_x)) ht Δw‖ ≤ t * ‖Δw‖ := by
    simpa only [sub_zero] using norm_primCLM_le ht Δw
  calc
    ‖(fderiv ℝ Γ w Δw) ⟨s, hs⟩‖ ≤ ‖fderiv ℝ Γ w Δw‖ :=
      ContinuousMap.norm_coe_le_norm (fderiv ℝ Γ w Δw) ⟨s, hs⟩
    _ ≤ (t * ‖Δw‖) * Real.exp (σ * t) :=
      hZ_gr.trans (mul_le_mul_of_nonneg_right hprim_le (Real.exp_nonneg _))
    _ = (t * Real.exp (σ * t)) * ‖Δw‖ := by ring
    _ ≤ M_d * ‖Δw‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg Δw)

/-- Moving-horizon specialization of `exists_bound_fderiv_perturbedRefTraj_ball`: for any `0 < T`,
`T ≤ t`, and `ν_t > 0`, `‖d_w x̃(s, w)‖` is uniformly bounded across `s ∈ [t - T, t]` and
`‖w‖ ≤ ν_t`. -/
theorem exists_bound_fderiv_perturbedRefTraj_window {T t ν_t : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hT : 0 < T) (ht : T ≤ t) (hν : 0 < ν_t) :
    ∃ M_d > 0, ∀ s ∈ Icc (t - T) t, ∀ w : ProcNoiseLp n_x t, ‖w‖ ≤ ν_t →
      ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w‖ ≤ M_d := by
  obtain ⟨M_d, hM_d, hbound⟩ :=
    exists_bound_fderiv_perturbedRefTraj_ball (x₀ := x₀) hf hu hpflow (hT.le.trans ht) hν
  exact ⟨M_d, hM_d, fun s hs w hw ↦ hbound s ⟨(sub_nonneg.mpr ht).trans hs.1, hs.2⟩ w hw⟩

end SmoothnessAndBounds

/-! ## 4. Time-Uniform Process-Noise Derivative Bounds and Stability Witnesses -/

section UniformProcessNoiseStability

variable {n_x n_u : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
  {x₀ : EuclideanSpace ℝ (Fin n_x)}

/-- Time-uniform boundedness of the process-noise differential `d_w x̃(t, w)` on a positive closed
ball `‖w‖ ≤ ν` in `GlobalProcNoiseLp n_x` across all times `t ≥ 0`. -/
def HasUniformBoundedProcessNoiseDeriv
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ w : GlobalProcNoiseLp n_x, ‖w‖ ≤ ν →
    ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' t)
      (restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) Icc_subset_Ici_self w)‖ ≤ M

theorem hasUniformBoundedProcessNoiseDeriv_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    HasUniformBoundedProcessNoiseDeriv f u x₀ =
      (∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ w : GlobalProcNoiseLp n_x, ‖w‖ ≤ ν →
        ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' t)
          (restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) Icc_subset_Ici_self w)‖ ≤ M) := rfl

@[simp, grind =] theorem hasUniformBoundedProcessNoiseDeriv_iff :
    HasUniformBoundedProcessNoiseDeriv f u x₀ ↔
      ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ w : GlobalProcNoiseLp n_x, ‖w‖ ≤ ν →
        ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' t)
          (restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) Icc_subset_Ici_self w)‖ ≤ M := Iff.rfl

/-- Equivalence of `HasUniformBoundedProcessNoiseDeriv` with quantifying directly over finite
horizon signals `w_t ∈ ProcNoiseLp n_x t` satisfying `‖w_t‖ ≤ ν`, via isometric zero-extension. -/
theorem hasUniformBoundedProcessNoiseDeriv_iff_procNoiseLp :
    HasUniformBoundedProcessNoiseDeriv f u x₀ ↔
      ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ w_t : ProcNoiseLp n_x t, ‖w_t‖ ≤ ν →
        ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' t) w_t‖ ≤ M := by
  refine ⟨fun ⟨ν, hν, M, hM, hbound⟩ ↦ ⟨ν, hν, M, hM, fun t ht w_t hw_t ↦ ?_⟩,
    fun ⟨ν, hν, M, hM, hbound⟩ ↦
      ⟨ν, hν, M, hM, fun t ht w hw ↦ hbound t ht _ ((norm_restrictLpCLM_apply_le _ w).trans hw)⟩⟩
  have h := hbound t ht
    (extendZeroLpCLM (EuclideanSpace ℝ (Fin n_x)) measurableSet_Icc Icc_subset_Ici_self w_t)
    ((norm_extendZeroLpCLM_apply measurableSet_Icc Icc_subset_Ici_self w_t).trans_le hw_t)
  rwa [restrictLpCLM_extendZeroLpCLM] at h

/-- Under `HasUniformBoundedProcessNoiseDeriv f u x₀`, the Fréchet derivative on `ProcNoiseLp n_x t`
is uniformly bounded across all `s ∈ [0, t]`, `t ≥ 0`, and `‖w_t‖ ≤ ν`. -/
theorem HasUniformBoundedProcessNoiseDeriv.exists_bound_fderiv_procNoiseLp
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀) :
    ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ s ∈ Icc 0 t, ∀ w_t : ProcNoiseLp n_x t, ‖w_t‖ ≤ ν →
      ‖fderiv ℝ (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) w_t‖ ≤ M := by
  obtain ⟨ν, hν, M, hM, hbound⟩ := hasUniformBoundedProcessNoiseDeriv_iff_procNoiseLp.mp hderiv
  refine ⟨ν, hν, M, hM, fun t _ s hs w_t hw_t ↦ ?_⟩
  let R_s_t := restrictLpCLM (EuclideanSpace ℝ (Fin n_x))
    (Icc_subset_Icc_right hs.2 : Icc (0 : ℝ) s ⊆ Icc 0 t)
  let φ_s : ProcNoiseLp n_x s → EuclideanSpace ℝ (Fin n_x) :=
    fun w_s ↦ perturbedRefTraj f u x₀ w_s s
  have heq : (fun w' : ProcNoiseLp n_x t ↦ perturbedRefTraj f u x₀ w' s) = φ_s ∘ R_s_t :=
    funext fun w' ↦ (perturbedRefTraj_restrictLpCLM hf hu _ subset_rfl x₀ w').symm
  have hφ_diff : DifferentiableAt ℝ φ_s (R_s_t w_t) :=
    (contDiff_perturbedRefTraj_w le_rfl hf hu hpflow ⟨hs.1, le_rfl⟩).differentiable
      one_ne_zero (R_s_t w_t)
  rw [heq, (hφ_diff.hasFDerivAt.comp w_t R_s_t.hasFDerivAt).fderiv]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hbound s hs.1 (R_s_t w_t) ((norm_restrictLpCLM_apply_le _ w_t).trans hw_t))
      (norm_restrictLpCLM_le _) (norm_nonneg _) hM.le)).trans_eq (mul_one M)

/-- Under `HasUniformBoundedProcessNoiseDeriv f u x₀`, the Fréchet derivative on
`GlobalProcNoiseLp n_x` is uniformly bounded across all `t ≥ 0` and `‖w‖ ≤ ν`. -/
theorem HasUniformBoundedProcessNoiseDeriv.exists_bound_fderiv_globalProcNoiseLp
    (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀) :
    ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ w : GlobalProcNoiseLp n_x, ‖w‖ ≤ ν →
      ‖fderiv ℝ (fun w' : GlobalProcNoiseLp n_x ↦ perturbedRefTraj f u x₀ w' t) w‖ ≤ M := by
  obtain ⟨ν, hν, M, hM, hbound⟩ := hderiv
  refine ⟨ν, hν, M, hM, fun t ht w hw ↦ ?_⟩
  let R_t := restrictLpCLM (EuclideanSpace ℝ (Fin n_x)) (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  let φ_t : ProcNoiseLp n_x t → EuclideanSpace ℝ (Fin n_x) :=
    fun w_t ↦ perturbedRefTraj f u x₀ w_t t
  have heq : (fun w' : GlobalProcNoiseLp n_x ↦ perturbedRefTraj f u x₀ w' t) = φ_t ∘ R_t :=
    funext fun w' ↦ (perturbedRefTraj_restrictLpCLM hf hu _ subset_rfl x₀ w').symm
  have hφ_diff : DifferentiableAt ℝ φ_t (R_t w) :=
    (contDiff_perturbedRefTraj_w le_rfl hf hu hpflow ⟨ht, le_rfl⟩).differentiable
      one_ne_zero (R_t w)
  rw [heq, (hφ_diff.hasFDerivAt.comp w R_t.hasFDerivAt).fderiv]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hbound t ht w hw) (norm_restrictLpCLM_le _) (norm_nonneg _) hM.le)).trans_eq
    (mul_one M)

/-- Time-uniform state boundedness of `perturbedRefTraj f u x₀ w t` on `‖w‖ ≤ ν` whenever
`HasUniformBoundedProcessNoiseDeriv f u x₀` holds and `refTraj f u x₀` is uniformly bounded. -/
theorem exists_uniform_bound_perturbedRefTraj (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀)
    (href : ∃ B, ∀ t ≥ 0, ‖refTraj f u x₀ t‖ ≤ B) :
    ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ w : GlobalProcNoiseLp n_x, ‖w‖ ≤ ν →
      ‖perturbedRefTraj f u x₀ w t‖ ≤ M := by
  obtain ⟨ν, hν, M_d, hM_d, hbound_d⟩ :=
    hderiv.exists_bound_fderiv_globalProcNoiseLp hf hu hpflow
  obtain ⟨B, hB⟩ := href
  refine ⟨ν, hν, max 0 B + M_d * ν,
    add_pos_of_nonneg_of_pos (le_max_left 0 B) (mul_pos hM_d hν), fun t ht w hw ↦ ?_⟩
  let g : GlobalProcNoiseLp n_x → EuclideanSpace ℝ (Fin n_x) :=
    fun w' ↦ perturbedRefTraj f u x₀ w' t
  have hg_diff : Differentiable ℝ g :=
    (contDiff_perturbedRefTraj_global_w le_rfl hf hu hpflow).differentiable one_ne_zero
  have hmvt := (convex_closedBall (0 : GlobalProcNoiseLp n_x) ν).norm_image_sub_le_of_norm_fderiv_le
    (fun w' _ ↦ hg_diff w') (fun w' hw' ↦ hbound_d t ht w' (mem_closedBall_zero_iff.mp hw'))
    (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hν.le)) (mem_closedBall_zero_iff.mpr hw)
  rw [sub_zero] at hmvt
  have hg0 : g 0 = refTraj f u x₀ t := by
    have hae : (⇑(0 : GlobalProcNoiseLp n_x) : ℝ → EuclideanSpace ℝ (Fin n_x)) =ᵐ[
        volume.restrict (Icc 0 t)] 0 :=
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self (Lp.coeFn_zero _ _ _)
    rw [show g 0 = perturbedRefTraj f u x₀ (0 : GlobalProcNoiseLp n_x) t from rfl,
      perturbedRefTraj_congr_ae hf hu le_rfl hae x₀, perturbedRefTraj_zero]
  calc
    ‖g w‖ = ‖g 0 + (g w - g 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g 0‖ + ‖g w - g 0‖ := norm_add_le _ _
    _ ≤ max 0 B + M_d * ν := add_le_add ((hg0 ▸ hB t ht).trans (le_max_right 0 B))
        (hmvt.trans (mul_le_mul_of_nonneg_left hw hM_d.le))

/-- Finite-horizon counterpart of `exists_uniform_bound_perturbedRefTraj`: time-uniform bound on
`perturbedRefTraj f u x₀ w s` across all `0 ≤ s ≤ t` and `w ∈ ProcNoiseLp n_x t` with `‖w‖ ≤ ν`. -/
theorem exists_uniform_bound_perturbedRefTraj_procNoiseLp (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u)
    (hderiv : HasUniformBoundedProcessNoiseDeriv f u x₀)
    (href : ∃ B, ∀ t ≥ 0, ‖refTraj f u x₀ t‖ ≤ B) :
    ∃ ν > 0, ∃ M > 0, ∀ t ≥ 0, ∀ s ∈ Icc 0 t, ∀ w : ProcNoiseLp n_x t, ‖w‖ ≤ ν →
      ‖perturbedRefTraj f u x₀ w s‖ ≤ M := by
  obtain ⟨ν, hν, M, hM, hbound⟩ := exists_uniform_bound_perturbedRefTraj hf hu hpflow hderiv href
  refine ⟨ν, hν, M, hM, fun t _ s hs w hw ↦ ?_⟩
  rw [← perturbedRefTraj_extendZeroLpCLM hf hu measurableSet_Icc Icc_subset_Ici_self
    (Icc_subset_Icc_right hs.2 : Icc (0 : ℝ) s ⊆ Icc 0 t) x₀ w]
  exact hbound s hs.1 _
    ((norm_extendZeroLpCLM_apply measurableSet_Icc Icc_subset_Ici_self w).trans_le hw)

private lemma continuousOn_primitive_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {g : ℝ → E}
    (hg : MemLp g ∞ (volume.restrict (Icc a b))) :
    ContinuousOn (fun s ↦ ∫ τ in a..s, g τ) (Icc a b) := by
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_primitive_lp_top hab (hg.toLp g)).congr fun s ↦ ?_)
  have hsub : uIoc a s.1 ⊆ Icc a b :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  exact intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset hsub hg.coeFn_toLp)

private lemma isPerturbedControlSol_linear_damped {d : ℕ} {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (ξ : EuclideanSpace ℝ (Fin d))
    (w : Lp (EuclideanSpace ℝ (Fin d)) ∞ (volume.restrict (Icc s₁ s₂))) :
    IsPerturbedControlSol (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ -p.1 + p.2)
      (fun _ ↦ 0) w s₁ s₂ ξ
      (fun s ↦ Real.exp (-(s - s₁)) • ξ + Real.exp (-s) • ∫ τ in s₁..s, Real.exp τ • w τ) := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ Real.exp τ • w τ
  have hg_mem : MemLp g ∞ (volume.restrict (Icc s₁ s₂)) := by
    refine memLp_top_of_bound
      (Real.continuous_exp.aestronglyMeasurable.smul (Lp.aestronglyMeasurable w))
      (Real.exp s₂ * ‖w‖) ?_
    filter_upwards [ae_norm_le_lp_top w, ae_restrict_mem measurableSet_Icc] with τ hw hτ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]
    exact mul_le_mul (Real.exp_le_exp.mpr hτ.2) hw (norm_nonneg _) (Real.exp_pos s₂).le
  let I : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ∫ τ in s₁..s, g τ
  let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ Real.exp (-(s - s₁)) • ξ + Real.exp (-s) • I s
  have hγ_cont : ContinuousOn γ (Icc s₁ s₂) :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).continuousOn.smul
      continuousOn_const).add
      ((Real.continuous_exp.comp continuous_neg).continuousOn.smul
        (continuousOn_primitive_of_memLp hs₁₂ hg_mem))
  refine ⟨hγ_cont, fun s hs ↦ ?_⟩
  have hg_int_s : IntervalIntegrable g volume s₁ s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (IntegrableOn.mono_set (MemLp.integrable le_top hg_mem) (Icc_subset_Icc_right hs.2))
  have hI_ac : AbsolutelyContinuousOnInterval I s₁ s :=
    hg_int_s.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have he₁_ac : AbsolutelyContinuousOnInterval (fun τ ↦ Real.exp (-(τ - s₁)) • ξ) s₁ s :=
    ((Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg).smul
      contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have he₂_ac : AbsolutelyContinuousOnInterval (fun τ ↦ Real.exp (-τ)) s₁ s :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn.absolutelyContinuousOnInterval
  have hγ_ac : AbsolutelyContinuousOnInterval γ s₁ s := he₁_ac.add (he₂_ac.smul hI_ac)
  have hγ_deriv : ∀ᵐ τ, τ ∈ uIoc s₁ s → HasDerivAt γ (-γ τ + w τ) τ := by
    filter_upwards [hg_int_s.ae_hasDerivAt_integral] with τ hτ_ld hmem
    have hI_d : HasDerivAt I (g τ) τ := hτ_ld (uIoc_subset_uIcc hmem) s₁ left_mem_uIcc
    have he₁_d := (((hasDerivAt_id' τ).sub_const s₁).neg.exp).smul (hasDerivAt_const τ ξ)
    have he₂_d := ((hasDerivAt_id' τ).neg.exp).smul hI_d
    refine (he₁_d.add he₂_d).congr_deriv ?_
    dsimp only [γ, g]
    simp only [Pi.neg_apply, smul_zero, zero_add, mul_neg, mul_one, smul_smul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_smul, neg_smul, neg_add_rev]
    abel
  have hftc := hγ_ac.integral_eq_sub_of_ae_hasDerivAt hγ_deriv
  have hγ_s₁ : γ s₁ = ξ := by simp [γ, I]
  simp only [add_zero]
  rw [hftc, hγ_s₁, add_sub_cancel]

/-- Nontrivial `[NeZero d]` separation witnesses for `HasUniformBoundedProcessNoiseDeriv`:
1. **Negative witness**: the open-loop single integrator `f(x, u) = u` with `u = 0` and `x₀ = 0`
   satisfies `HasGlobalPerturbedFlow` and has bounded unperturbed `refTraj`, yet fails
   `HasUniformBoundedProcessNoiseDeriv` (constant process noise produces unbounded linear drift).
2. **Positive witness**: the linearly stabilized feedback dynamics `f(x, u) = -x + u` with `u = 0`
   and `x₀ = 0` satisfies both `HasGlobalPerturbedFlow` and `HasUniformBoundedProcessNoiseDeriv`
   (with uniform derivative norm bound `≤ 1` and bounded unperturbed `refTraj`). -/
theorem processNoiseDeriv_witnesses (d : ℕ) [NeZero d] :
    (∃ (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : ℝ → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ f ∧ IsPiecewiseContinuousInput u univ ∧ HasGlobalPerturbedFlow f u ∧
        (∀ t ≥ 0, refTraj f u 0 t = 0) ∧ ¬ HasUniformBoundedProcessNoiseDeriv f u 0) ∧
    (∃ (f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (u : ℝ → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ f ∧ IsPiecewiseContinuousInput u univ ∧ HasGlobalPerturbedFlow f u ∧
        (∀ t ≥ 0, refTraj f u 0 t = 0) ∧ HasUniformBoundedProcessNoiseDeriv f u 0) := by
  let u₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  have hu₀ : IsPiecewiseContinuousInput u₀ univ := isPiecewiseContinuousInput_const (mem_univ _)
  refine ⟨?_, ?_⟩
  · let f_open : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := fun p ↦ p.2
    have hpflow_open : HasGlobalPerturbedFlow f_open u₀ := fun s₁ s₂ _ hs₁₂ ξ w ↦
      ⟨fun s ↦ ξ + ∫ τ in s₁..s, w τ,
        continuousOn_const.add (continuousOn_primitive_of_memLp hs₁₂ (Lp.memLp w)),
        fun _ _ ↦ by dsimp only [f_open, u₀]; simp⟩
    have href_open : ∀ t ≥ 0, refTraj f_open u₀ 0 t = 0 := fun t ht ↦ by
      rw [refTraj_def]
      exact controlFlow_eq_of_isControlSol contDiff_snd hu₀ le_rfl
        ⟨continuousOn_const, fun _ _ ↦ by dsimp only [f_open, u₀]; simp⟩ t ⟨ht, le_rfl⟩
    refine ⟨f_open, u₀, contDiff_snd, hu₀, hpflow_open, href_open, fun hbad ↦ ?_⟩
    obtain ⟨ν, hν, M, hM, hbound⟩ := hasUniformBoundedProcessNoiseDeriv_iff_procNoiseLp.mp hbad
    let t := M + 1
    have ht : 0 ≤ t := by positivity
    let L_t : ProcNoiseLp d t →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousMap.evalCLM ℝ (⟨t, ht, le_rfl⟩ : Icc 0 t)).comp
        (primCLM (EuclideanSpace ℝ (Fin d)) ht)
    have htraj_eq : (fun w' : ProcNoiseLp d t ↦ perturbedRefTraj f_open u₀ 0 w' t) = L_t := by
      ext w' : 1
      have hsol : IsPerturbedControlSol f_open u₀ w' 0 t 0 (fun s ↦ ∫ τ in (0 : ℝ)..s, w' τ) :=
        ⟨continuousOn_primitive_of_memLp ht (Lp.memLp w'),
          fun _ _ ↦ by dsimp only [f_open, u₀]; simp⟩
      rw [perturbedRefTraj_def,
        perturbedControlFlow_eq_of_isPerturbedControlSol contDiff_snd hu₀ (integrableOn_lp_top w')
          le_rfl hsol t ⟨ht, le_rfl⟩]; rfl
    have hop_le : ‖L_t‖ ≤ M := by
      have hb := hbound t ht 0 (by rw [norm_zero]; exact hν.le)
      rwa [htraj_eq, L_t.fderiv] at hb
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hc_mem : MemLp (fun _ : ℝ ↦ e₀) ∞ (volume.restrict (Icc 0 t)) :=
      memLp_top_of_bound continuous_const.aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by rw [he₀_norm])
    let Δw : ProcNoiseLp d t := hc_mem.toLp (fun _ ↦ e₀)
    have hΔw_norm : ‖Δw‖ ≤ 1 := norm_lp_top_le_of_ae Δw zero_le_one
      (hc_mem.coeFn_toLp.mono fun _ hτ ↦ by rw [hτ, he₀_norm])
    have hL_eval : L_t Δw = t • e₀ := by
      change ∫ τ in (0 : ℝ)..t, Δw τ = t • e₀
      have hsub : uIoc 0 t ⊆ Icc 0 t := uIoc_of_le ht ▸ Ioc_subset_Icc_self
      rw [intervalIntegral.integral_congr_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset hsub hc_mem.coeFn_toLp),
        intervalIntegral.integral_const, sub_zero]
    have hlow : t ≤ ‖L_t Δw‖ := by
      rw [hL_eval, norm_smul, Real.norm_of_nonneg ht, he₀_norm, mul_one]
    have hupp : ‖L_t Δw‖ ≤ M := (L_t.le_opNorm Δw).trans
      ((mul_le_mul hop_le hΔw_norm (norm_nonneg _) hM.le).trans_eq (mul_one M))
    linarith [hlow, hupp]
  · let L_stab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      -(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) +
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    have hpflow_stab : HasGlobalPerturbedFlow L_stab u₀ := fun _ _ _ hs₁₂ ξ w ↦
      ⟨_, isPerturbedControlSol_linear_damped hs₁₂ ξ w⟩
    have href_stab : ∀ t ≥ 0, refTraj L_stab u₀ 0 t = 0 := fun t ht ↦ by
      rw [refTraj_def]
      exact controlFlow_eq_of_isControlSol L_stab.contDiff hu₀ le_rfl
        ⟨continuousOn_const, fun _ _ ↦ by simp [L_stab, u₀]⟩ t ⟨ht, le_rfl⟩
    refine ⟨L_stab, u₀, L_stab.contDiff, hu₀, hpflow_stab, href_stab,
      hasUniformBoundedProcessNoiseDeriv_iff_procNoiseLp.mpr ⟨1, zero_lt_one, 1, zero_lt_one,
        fun t ht w_t _ ↦ ?_⟩⟩
    refine (fderiv ℝ (fun w' : ProcNoiseLp d t ↦ perturbedRefTraj L_stab u₀ 0 w' t)
      w_t).opNorm_le_bound zero_le_one fun Δw ↦ ?_
    have hsol := isPerturbedControlSol_linear_damped ht 0 Δw
    have hz_eq : EqOn
        (fun s ↦ (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin d)) +
          Real.exp (-s) • ∫ τ in (0 : ℝ)..s, Real.exp τ • Δw τ)
        (fun s ↦ fderiv ℝ (fun w' : ProcNoiseLp d t ↦ perturbedRefTraj L_stab u₀ 0 w' s) w_t Δw)
        (Icc 0 t) := by
      refine eqOn_fderiv_perturbedRefTraj_of_integral L_stab.contDiff hu₀ hpflow_stab ht w_t Δw ?_
        fun s hs ↦ ?_
      · simpa only [smul_zero] using hsol.1
      · simpa only [L_stab.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          L_stab, add_apply, neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          Function.comp_apply, add_zero, smul_zero, zero_add] using hsol.2 s hs
    have hval := (hz_eq ⟨ht, le_rfl⟩).symm
    dsimp only at hval; rw [zero_smul, zero_add] at hval
    rw [hval, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    have hi_rhs : IntervalIntegrable (fun τ ↦ Real.exp τ * ‖Δw‖) volume 0 t :=
      (Real.continuous_exp.mul continuous_const).intervalIntegrable 0 t
    have hae : ∀ᵐ τ ∂volume, τ ∈ Ioc 0 t → ‖Real.exp τ • Δw τ‖ ≤ Real.exp τ * ‖Δw‖ :=
      ae_imp_of_ae_restrict
        ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (ae_norm_le_lp_top Δw)).mono
          fun τ hw ↦ by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos τ).le]
            exact mul_le_mul_of_nonneg_left hw (Real.exp_pos τ).le)
    have hexp_int : ∫ τ in (0 : ℝ)..t, Real.exp τ = Real.exp t - 1 := by
      simpa only [Real.exp_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
          (Real.continuous_exp.intervalIntegrable 0 t)
    have hint_le : ‖∫ τ in (0 : ℝ)..t, Real.exp τ • Δw τ‖ ≤ (Real.exp t - 1) * ‖Δw‖ :=
      (intervalIntegral.norm_integral_le_of_norm_le ht hae hi_rhs).trans_eq
        ((intervalIntegral.integral_mul_const _ _).trans (by rw [hexp_int]))
    have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-t) * ‖∫ τ in (0 : ℝ)..t, Real.exp τ • Δw τ‖
        ≤ Real.exp (-t) * ((Real.exp t - 1) * ‖Δw‖) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos (-t)).le
      _ = (1 - Real.exp (-t)) * ‖Δw‖ := by linear_combination ‖Δw‖ * hexp_cancel
      _ ≤ 1 * ‖Δw‖ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-t)]) (norm_nonneg Δw)
      _ = ‖Δw‖ := one_mul ‖Δw‖

end UniformProcessNoiseStability

end Papers.arxiv_2104_12328.MHE
