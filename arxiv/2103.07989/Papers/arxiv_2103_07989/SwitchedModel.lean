module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Normalized SIR Model, Non-Ideal Relay Operator, and Two-Threshold Switched Dynamics

Formalization of Sections 2.1–2.3 and 3.1 of Dmitrii Rachinskii and Samiha Rouf, "Dynamics of SIR
model with heterogeneous response to intervention policy" (`arXiv:2103.07989v1`, `2021`), under
standard Lean axioms:

1. **Domains, base and normalized SIR vector fields, and time-rescaling equivalence** (§2.1):
   the invariant simplex `sirSimplex`, nonnegative and positive quadrants `closedPosQuadrant` and
   `openPosQuadrant`, recovered density `recoveredDensity`, equilibria `infectionFreeEq` and
   `endemicEq`, vector fields `baseSIRField` and `normSIRField`, time-rescaling equivalence
   between them, positive invariance, and global forward existence and uniqueness.
2. **Global and local stability of the constant-parameter SIR model** (§2.1):
   global asymptotic stability of `(0, 1)` in `closedPosQuadrant` for `0 ≤ R₀ < 1`; saddle
   instability of `(0, 1)`, global asymptotic stability of `endemicEq R₀ ρ` in `openPosQuadrant`,
   and the stable-focus characterization `ρ * R₀ ^ 2 < 4 * (R₀ - 1)` for `1 < R₀`.
3. **Non-ideal relay operator and two-threshold switched system** (§2.2, §2.3, §3.1):
   initial compatibility `IsCompatibleRelayInit`, non-ideal relay operator `relayOp` with
   compatibility, constant-input, and semigroup properties, switching rule `switchedR0` and its
   relay representation, equilibrium classification and local stability in Proposition 1, bistable
   comparison, and parameter witnesses.

## Source correspondence

- Source file: `Paper_copy.tex`.
- Section 2.1 (`\label{basemodel}`, `\label{r0model}`, `\label{equil}`, `\label{focus}`):
  `baseSIRField`, `normSIRField`, `infectionFreeEq`, `endemicEq`, time-rescaling equivalence,
  positive invariance, global well-posedness, global stability for `R₀ < 1`, saddle instability and
  endemic global stability for `1 < R₀`, and focus condition.
- Section 2.2 (`\label{RR}`, `\label{II}`, `\label{relay1eq}`): `switchedR0` and switched system
  trajectories.
- Section 2.3 (`\label{EE}`, `\label{p0}`): equilibrium classification, local stability, and
  bistable comparison in Proposition 1.
- Section 3.1 (`\label{v1}`–`\label{rev}`): `IsCompatibleRelayInit`, `relayOp`, compatibility,
  semigroup law, and equivalence with `switchedR0`.

## Formalization notes

- Line 169 of `Paper_copy.tex` prints `"if R_0 < 1, then the
  infection free equilibrium is a saddle"`, a typographical slip for `R_0 > 1`; we prove global
  asymptotic stability when `R₀ < 1` (showing `(0, 1)` is not a saddle) and saddle instability
  when `1 < R₀`.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2103_07989

/-! ### 1. Domains, Equilibria, Vector Fields, and Time Rescaling (§2.1) -/

section DomainsAndFields

/-- Closed epidemiological simplex `{(I, S) : ℝ × ℝ | 0 ≤ I ∧ 0 ≤ S ∧ I + S ≤ 1}` in `(I, S)`
coordinates. -/
def sirSimplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
theorem sirSimplex_def : sirSimplex = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := rfl
@[simp, grind =] theorem mem_sirSimplex_iff {p : ℝ × ℝ} :
    p ∈ sirSimplex ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := Iff.rfl

/-- Closed nonnegative quadrant `{(I, S) : ℝ × ℝ | 0 ≤ I ∧ 0 ≤ S}`. -/
def closedPosQuadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
theorem closedPosQuadrant_def : closedPosQuadrant = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := rfl
@[simp, grind =] theorem mem_closedPosQuadrant_iff {p : ℝ × ℝ} :
    p ∈ closedPosQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- Open positive quadrant `{(I, S) : ℝ × ℝ | 0 < I ∧ 0 < S}`. -/
def openPosQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
theorem openPosQuadrant_def : openPosQuadrant = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := rfl
@[simp, grind =] theorem mem_openPosQuadrant_iff {p : ℝ × ℝ} :
    p ∈ openPosQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := Iff.rfl

/-- Recovered population density `R = 1 - I - S` associated with state `p = (I, S)`. -/
def recoveredDensity (p : ℝ × ℝ) : ℝ := 1 - p.1 - p.2
theorem recoveredDensity_def (p : ℝ × ℝ) : recoveredDensity p = 1 - p.1 - p.2 := rfl
@[simp, grind =] theorem recoveredDensity_apply (p : ℝ × ℝ) :
    recoveredDensity p = 1 - p.1 - p.2 := rfl

/-- Infection-free equilibrium `(I_*, S_*) = (0, 1)`. -/
def infectionFreeEq : ℝ × ℝ := (0, 1)
theorem infectionFreeEq_def : infectionFreeEq = (0, 1) := rfl
@[simp, grind =] theorem infectionFreeEq_fst : infectionFreeEq.1 = 0 := rfl
@[simp, grind =] theorem infectionFreeEq_snd : infectionFreeEq.2 = 1 := rfl

/-- Endemic equilibrium `(I^*, S^*) = ((1 - 1 / R₀) * ρ, 1 / R₀)`. -/
noncomputable def endemicEq (R₀ ρ : ℝ) : ℝ × ℝ := ((1 - 1 / R₀) * ρ, 1 / R₀)
theorem endemicEq_def (R₀ ρ : ℝ) : endemicEq R₀ ρ = ((1 - 1 / R₀) * ρ, 1 / R₀) := rfl
@[simp, grind =] theorem endemicEq_fst (R₀ ρ : ℝ) : (endemicEq R₀ ρ).1 = (1 - 1 / R₀) * ρ := rfl
@[simp, grind =] theorem endemicEq_snd (R₀ ρ : ℝ) : (endemicEq R₀ ρ).2 = 1 / R₀ := rfl

theorem sirSimplex_subset_closedPosQuadrant : sirSimplex ⊆ closedPosQuadrant :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩
theorem openPosQuadrant_subset_closedPosQuadrant : openPosQuadrant ⊆ closedPosQuadrant :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩
theorem isOpen_openPosQuadrant : IsOpen openPosQuadrant :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
theorem isClosed_closedPosQuadrant : IsClosed closedPosQuadrant :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)

private lemma isCompact_closedPosQuadrant_inter_sum_le (M : ℝ) :
    IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M} := by
  have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M} =
      closedPosQuadrant ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ M} := by ext p; simp; tauto
  refine Metric.isCompact_of_isClosed_isBounded
    (heq ▸ isClosed_closedPosQuadrant.inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨max M 0, fun p hp ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  change max |p.1| |p.2| ≤ max M 0; rw [abs_of_nonneg hp.1, abs_of_nonneg hp.2.1]
  exact max_le (by linarith [hp.2.1, hp.2.2, le_max_left M 0])
    (by linarith [hp.1, hp.2.2, le_max_left M 0])

theorem isCompact_sirSimplex : IsCompact sirSimplex :=
  isCompact_closedPosQuadrant_inter_sum_le 1

theorem isClosed_sirSimplex : IsClosed sirSimplex := isCompact_sirSimplex.isClosed

theorem infectionFreeEq_mem_sirSimplex : infectionFreeEq ∈ sirSimplex := by simp

theorem infectionFreeEq_mem_closedPosQuadrant : infectionFreeEq ∈ closedPosQuadrant := by simp

theorem recoveredDensity_endemicEq (R₀ ρ : ℝ) :
    recoveredDensity (endemicEq R₀ ρ) = (1 - ρ) * (1 - 1 / R₀) := by
  simp only [recoveredDensity_apply, endemicEq_fst, endemicEq_snd]; ring

theorem endemicEq_mem_openPosQuadrant {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    endemicEq R₀ ρ ∈ openPosQuadrant :=
  ⟨mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hR₀)) hρ, div_pos zero_lt_one (by linarith)⟩

theorem endemicEq_mem_sirSimplex {R₀ ρ : ℝ} (hR₀ : 1 ≤ R₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    endemicEq R₀ ρ ∈ sirSimplex := by
  have hinv_le : 1 / R₀ ≤ 1 := (div_le_one (by linarith)).mpr hR₀
  refine ⟨mul_nonneg (sub_nonneg.mpr hinv_le) hρ0, div_nonneg zero_le_one (by linarith), ?_⟩
  simp only [endemicEq_fst, endemicEq_snd]
  rw [show (1 - 1 / R₀) * ρ + 1 / R₀ = 1 - (1 - ρ) * (1 - 1 / R₀) by ring]
  linarith [mul_nonneg (sub_nonneg.mpr hρ1) (sub_nonneg.mpr hinv_le)]

/-- Unscaled SIR vector field in `(I, S)` coordinates:
`I' = β * S * I - (γ + μ) * I`, `S' = -β * S * I - μ * S + μ`. -/
def baseSIRField (β γ μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (β * p.2 * p.1 - (γ + μ) * p.1, -β * p.2 * p.1 - μ * p.2 + μ)

theorem baseSIRField_def (β γ μ : ℝ) (p : ℝ × ℝ) :
    baseSIRField β γ μ p = (β * p.2 * p.1 - (γ + μ) * p.1, -β * p.2 * p.1 - μ * p.2 + μ) :=
  rfl

@[simp, grind =]
theorem baseSIRField_apply (β γ μ : ℝ) (p : ℝ × ℝ) :
    baseSIRField β γ μ p = (β * p.2 * p.1 - (γ + μ) * p.1, -β * p.2 * p.1 - μ * p.2 + μ) :=
  rfl

/-- Time-rescaled normalized SIR vector field in `(I, S)` coordinates:
`I' = R₀ * S * I - I`, `S' = -R₀ * S * I - ρ * S + ρ`. -/
def normSIRField (R₀ ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R₀ * p.2 * p.1 - p.1, -R₀ * p.2 * p.1 - ρ * p.2 + ρ)

theorem normSIRField_def (R₀ ρ : ℝ) (p : ℝ × ℝ) :
    normSIRField R₀ ρ p = (R₀ * p.2 * p.1 - p.1, -R₀ * p.2 * p.1 - ρ * p.2 + ρ) := rfl

@[simp, grind =]
theorem normSIRField_apply (R₀ ρ : ℝ) (p : ℝ × ℝ) :
    normSIRField R₀ ρ p = (R₀ * p.2 * p.1 - p.1, -R₀ * p.2 * p.1 - ρ * p.2 + ρ) := rfl

theorem normSIRField_infectionFreeEq (R₀ ρ : ℝ) :
    normSIRField R₀ ρ infectionFreeEq = 0 := by ext <;> simp

theorem normSIRField_endemicEq {R₀ ρ : ℝ} (hR₀ : R₀ ≠ 0) :
    normSIRField R₀ ρ (endemicEq R₀ ρ) = 0 := by
  ext <;> simp only [normSIRField_apply, endemicEq_fst, endemicEq_snd, Prod.fst_zero,
    Prod.snd_zero] <;> field_simp [hR₀] <;> ring

theorem contDiff_normSIRField (R₀ ρ : ℝ) : ContDiff ℝ 1 (normSIRField R₀ ρ) :=
  (((contDiff_const.mul contDiff_snd).mul contDiff_fst).sub contDiff_fst).prodMk
    ((((contDiff_const.mul contDiff_snd).mul contDiff_fst).sub
      (contDiff_const.mul contDiff_snd)).add contDiff_const)

theorem locallyLipschitzOn_normSIRField (R₀ ρ : ℝ) (Ω : Set (ℝ × ℝ)) :
    LocallyLipschitzOn Ω (normSIRField R₀ ρ) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := (contDiff_normSIRField R₀ ρ).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

theorem baseSIRField_eq_smul_normSIRField {β γ μ : ℝ} (hc : γ + μ ≠ 0) (p : ℝ × ℝ) :
    baseSIRField β γ μ p = (γ + μ) • normSIRField (β / (γ + μ)) (μ / (γ + μ)) p := by
  ext <;> simp only [baseSIRField_apply, normSIRField_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp [hc]

private lemma deriv_rescale_fwd {β γ μ : ℝ} {s₁ s₂ : Set ℝ} {x : ℝ → ℝ × ℝ}
    (hc : γ + μ ≠ 0) (hmaps : MapsTo (fun τ : ℝ ↦ τ / (γ + μ)) s₂ s₁)
    (h : ∀ t ∈ s₁, HasDerivWithinAt x (baseSIRField β γ μ (x t)) s₁ t) :
    ∀ τ ∈ s₂, HasDerivWithinAt (fun u ↦ x (u / (γ + μ)))
      (normSIRField (β / (γ + μ)) (μ / (γ + μ)) (x (τ / (γ + μ)))) s₂ τ := fun τ hτ ↦ by
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ s / (γ + μ)) (γ + μ)⁻¹ s₂ τ :=
    ((hasDerivAt_id' τ).div_const (γ + μ)).hasDerivWithinAt.congr_deriv (by ring)
  refine ((h _ (hmaps hτ)).scomp τ hlin hmaps).congr_deriv ?_
  rw [baseSIRField_eq_smul_normSIRField hc, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma deriv_rescale_bwd {β γ μ : ℝ} {s₁ s₂ : Set ℝ} {x : ℝ → ℝ × ℝ}
    (hc : γ + μ ≠ 0) (hmaps : MapsTo (fun t : ℝ ↦ (γ + μ) * t) s₁ s₂)
    (h : ∀ τ ∈ s₂, HasDerivWithinAt (fun u ↦ x (u / (γ + μ)))
      (normSIRField (β / (γ + μ)) (μ / (γ + μ)) (x (τ / (γ + μ)))) s₂ τ) :
    ∀ t ∈ s₁, HasDerivWithinAt x (baseSIRField β γ μ (x t)) s₁ t := fun t ht ↦ by
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ (γ + μ) * s) (γ + μ) s₁ t :=
    ((hasDerivAt_id' t).const_mul (γ + μ)).hasDerivWithinAt.congr_deriv (by ring)
  have hcomp := (h _ (hmaps ht)).scomp t hlin hmaps
  simp only [Function.comp_def, mul_div_cancel_left₀ _ hc] at hcomp ⊢
  exact hcomp.congr_deriv (baseSIRField_eq_smul_normSIRField hc (x t)).symm

/-- Time-rescaling equivalence between the unscaled SIR model and the normalized SIR model on
`[0, T]` and `[0, (γ + μ) * T]` for `γ + μ > 0`, `R₀ = β / (γ + μ)`, and `ρ = μ / (γ + μ)`. -/
theorem isLocalForwardODESol_baseSIR_iff_normSIR {β γ μ T : ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hc : 0 < γ + μ) :
    ODE.IsLocalForwardODESol (baseSIRField β γ μ) Ω x₀ T x ↔
      ODE.IsLocalForwardODESol (normSIRField (β / (γ + μ)) (μ / (γ + μ))) Ω x₀
        ((γ + μ) * T) (fun τ ↦ x (τ / (γ + μ))) := by
  have hc0 := hc.ne'
  have hm1 : MapsTo (fun τ : ℝ ↦ τ / (γ + μ)) (Icc 0 ((γ + μ) * T)) (Icc 0 T) := fun τ hτ ↦
    ⟨div_nonneg hτ.1 hc.le, (div_le_iff₀ hc).mpr (by linarith [hτ.2])⟩
  have hm2 : MapsTo (fun t : ℝ ↦ (γ + μ) * t) (Icc 0 T) (Icc 0 ((γ + μ) * T)) := fun t ht ↦
    ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  exact
    ⟨fun hx ↦ ⟨mul_nonneg hc.le hx.nonneg, by simpa using hx.apply_zero,
        fun _ hτ ↦ hx.mem_domain (hm1 hτ), deriv_rescale_fwd hc0 hm1 hx.2.2.2⟩,
     fun hy ↦ ⟨nonneg_of_mul_nonneg_right hy.nonneg hc, by simpa using hy.apply_zero,
        fun t ht ↦ by simpa [mul_div_cancel_left₀ t hc0] using hy.mem_domain (hm2 ht),
        deriv_rescale_bwd hc0 hm2 hy.2.2.2⟩⟩

/-- Global time-rescaling equivalence between `baseSIRField` and `normSIRField` on `[0, ∞)`. -/
theorem isGlobalForwardODESol_baseSIR_iff_normSIR {β γ μ : ℝ} {Ω : Set (ℝ × ℝ)}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hc : 0 < γ + μ) :
    ODE.IsGlobalForwardODESol (baseSIRField β γ μ) Ω x₀ x ↔
      ODE.IsGlobalForwardODESol (normSIRField (β / (γ + μ)) (μ / (γ + μ))) Ω x₀
        (fun τ ↦ x (τ / (γ + μ))) := by
  have hc0 := hc.ne'
  have hm1 : MapsTo (fun τ : ℝ ↦ τ / (γ + μ)) (Ici 0) (Ici 0) := fun _ hτ ↦ div_nonneg hτ hc.le
  have hm2 : MapsTo (fun t : ℝ ↦ (γ + μ) * t) (Ici 0) (Ici 0) := fun _ ht ↦ mul_nonneg hc.le ht
  exact
    ⟨fun hx ↦ ⟨by simpa using hx.apply_zero, fun _ hτ ↦ hx.mem_domain (hm1 hτ),
        deriv_rescale_fwd hc0 hm1 hx.2.2⟩,
     fun hy ↦ ⟨by simpa using hy.apply_zero,
        fun t ht ↦ by simpa [mul_div_cancel_left₀ t hc0] using hy.mem_domain (hm2 ht),
        deriv_rescale_bwd hc0 hm2 hy.2.2⟩⟩

end DomainsAndFields

/-! ### 2. Positive Invariance and Global Well-Posedness (§2.1) -/

section InvarianceAndWellPosedness

private lemma fst_eq_mul_exp_of_Icc {R₀ ρ T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (normSIRField R₀ ρ) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 = x₀.1 * Real.exp (∫ s in 0..t, (R₀ * (x s).2 - 1)) := by
  have hg_cont : ContinuousOn (fun s ↦ R₀ * (x s).2 - 1) (Icc 0 T) :=
    (continuousOn_const.mul (continuous_snd.comp_continuousOn hx.continuousOn)).sub
      continuousOn_const
  have hP : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ (x s).1) ((R₀ * (x u).2 - 1) * (x u).1) (Icc 0 T) u :=
    fun u hu ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hx.hasDerivWithinAt hu)).congr_deriv (by simp; ring)
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg_cont
    hP ⟨le_rfl, hx.nonneg⟩ ht
  simpa [smul_eq_mul, hx.apply_zero, mul_comm] using hsol

private lemma mul_exp_neg_le_max {A r : ℝ} (hr : 0 ≤ r) :
    A * Real.exp (-r) ≤ max A 0 := by
  calc A * Real.exp (-r) ≤ max A 0 * Real.exp (-r) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max A 0 * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) (le_max_right _ _)
    _ = max A 0 := mul_one _

private lemma localSol_nonneg_of_closedPosQuadrant {R₀ ρ T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 ≤ ρ) (hx₀ : x₀ ∈ closedPosQuadrant)
    (hx : ODE.IsLocalForwardODESol (normSIRField R₀ ρ) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ closedPosQuadrant := by
  have hI : 0 ≤ (x t).1 := by
    rw [fst_eq_mul_exp_of_Icc hx ht]; exact mul_nonneg hx₀.1 (Real.exp_pos _).le
  have hS : 0 ≤ (x t).2 := by
    by_contra hnot; push Not at hnot
    let Sset : Set ℝ := {s ∈ Icc 0 t | 0 ≤ (x s).2}
    have hx_sub : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
    have hS_cl : IsClosed Sset :=
      (continuous_snd.comp_continuousOn hx_sub).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    let t₀ := sSup Sset
    have ht₀_mem : t₀ ∈ Sset :=
      hS_cl.csSup_mem ⟨0, ⟨⟨le_rfl, ht.1⟩, by rw [hx.apply_zero]; exact hx₀.2⟩⟩
        ⟨t, fun _ hs ↦ hs.1.2⟩
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 (fun h ↦ by linarith [h ▸ ht₀_mem.2])
    have hS_nonpos : ∀ s ∈ Icc t₀ t, (x s).2 ≤ 0 := fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hgt
      · have hcont : ContinuousWithinAt (fun r ↦ (x r).2) (Ioc t₀ t) t₀ :=
          (continuous_snd.comp_continuousOn hx_sub t₀ ht₀_mem.1).mono
            (fun r hr ↦ ⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩)
        have hne : (𝓝[Ioc t₀ t] t₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
        refine le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
        by_contra hpos
        exact not_le_of_gt hr.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
          ⟨⟨ht₀_mem.1.1.trans hr.1.le, hr.2⟩, (not_le.mp hpos).le⟩)
      · by_contra hpos
        exact not_le_of_gt hgt (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
          ⟨⟨ht₀_mem.1.1.trans hgt.le, hs.2⟩, (not_le.mp hpos).le⟩)
    have hS₀ : (x t₀).2 = 0 := le_antisymm (hS_nonpos t₀ ⟨le_rfl, ht₀_lt.le⟩) ht₀_mem.2
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun s ↦ -(x s).2) (V' := fun s ↦ R₀ * (x s).2 * (x s).1 + ρ * (x s).2 - ρ)
      (a := t₀) (b := t) (lam := 0)
      ((continuous_snd.comp_continuousOn hx_sub).neg.mono fun _ hs ↦ ⟨ht₀_mem.1.1.trans hs.1, hs.2⟩)
      (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans_le ht.2⟩)).neg.congr_deriv
        (by simp; ring))
      (fun s hs ↦ by
        have hIs : 0 ≤ (x s).1 := by
          rw [fst_eq_mul_exp_of_Icc hx ⟨ht₀_mem.1.1.trans hs.1, hs.2.le.trans ht.2⟩]
          exact mul_nonneg hx₀.1 (Real.exp_pos _).le
        have hSs := hS_nonpos s (Ico_subset_Icc_self hs)
        have h1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hR₀ hSs) hIs
        have h2 := mul_nonpos_of_nonneg_of_nonpos hρ hSs
        linarith) ⟨ht₀_lt.le, le_rfl⟩
    simp only [hS₀, neg_zero, zero_mul] at hgr; linarith
  exact ⟨hI, hS⟩

private lemma localSol_pos_of_openPosQuadrant {R₀ ρ T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 ≤ ρ) (hx₀ : x₀ ∈ openPosQuadrant)
    (hx : ODE.IsLocalForwardODESol (normSIRField R₀ ρ) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ openPosQuadrant := by
  have hI : 0 < (x t).1 := by
    rw [fst_eq_mul_exp_of_Icc hx ht]; exact mul_pos hx₀.1 (Real.exp_pos _)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn hx.continuousOn)).bddAbove
  let M : ℝ := R₀ * max M₀ 0 + ρ
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -(x s).2) (V' := fun s ↦ R₀ * (x s).2 * (x s).1 + ρ * (x s).2 - ρ)
    (a := 0) (b := T) (lam := M)
    (continuous_snd.comp_continuousOn hx.continuousOn).neg
    (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)).neg.congr_deriv (by simp; ring))
    (fun s hs ↦ by
      have hnn := localSol_nonneg_of_closedPosQuadrant hR₀ hρ
        (openPosQuadrant_subset_closedPosQuadrant hx₀) hx (Ico_subset_Icc_self hs)
      have hIs_le : (x s).1 ≤ max M₀ 0 :=
        (hM₀ ⟨s, Ico_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _)
      have h1 : (R₀ * (x s).1 + ρ) * (x s).2 ≤ M * (x s).2 :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; gcongr) hnn.2
      linarith) ht
  have hexp : 0 < x₀.2 * Real.exp (-(M * (t - 0))) := mul_pos hx₀.2 (Real.exp_pos _)
  rw [hx.apply_zero] at hgr; exact ⟨hI, by linarith⟩

private lemma localSol_sum_sub_le {R₀ ρ T C m : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (normSIRField R₀ ρ) univ x₀ T x)
    (hle : ∀ s ∈ Ico 0 T, -(x s).1 - ρ * (x s).2 + ρ ≤ -m * ((x s).1 + (x s).2 - C))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2 - C ≤ (x₀.1 + x₀.2 - C) * Real.exp (-(m * (t - 0))) := by
  have hV_cont : ContinuousOn (fun s ↦ (x s).1 + (x s).2 - C) (Icc 0 T) :=
    ((continuous_fst.comp_continuousOn hx.continuousOn).add
      (continuous_snd.comp_continuousOn hx.continuousOn)).sub continuousOn_const
  have hV_d : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ (x s).1 + (x s).2 - C) (-(x s).1 - ρ * (x s).2 + ρ) (Ici s) s :=
    fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun u ↦ (x u).1) (R₀ * (x s).2 * (x s).1 - (x s).1) (Ici s) s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici hs)
      have h2 : HasDerivWithinAt (fun u ↦ (x u).2)
          (-R₀ * (x s).2 * (x s).1 - ρ * (x s).2 + ρ) (Ici s) s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici hs)
      exact ((h1.add h2).sub_const C).congr_deriv (by ring)
  simpa only [hx.apply_zero] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hle ht

private lemma localSol_mem_sirSimplex {R₀ ρ T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx₀ : x₀ ∈ sirSimplex)
    (hx : ODE.IsLocalForwardODESol (normSIRField R₀ ρ) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ sirSimplex := by
  have hnn := localSol_nonneg_of_closedPosQuadrant hR₀ hρ0
    (sirSimplex_subset_closedPosQuadrant hx₀) hx ht
  refine ⟨hnn.1, hnn.2, ?_⟩
  have hgr := localSol_sum_sub_le (C := 1) (m := ρ) hx (fun s hs ↦ by
    have hnn_s := localSol_nonneg_of_closedPosQuadrant hR₀ hρ0
      (sirSimplex_subset_closedPosQuadrant hx₀) hx (Ico_subset_Icc_self hs)
    linarith [mul_nonneg (sub_nonneg.mpr hρ1) hnn_s.1]) ht
  linarith [mul_nonpos_of_nonpos_of_nonneg (show x₀.1 + x₀.2 - 1 ≤ 0 by linarith [hx₀.2.2])
    (Real.exp_pos (-(ρ * (t - 0)))).le]

private lemma localSol_sum_le_of_closedPosQuadrant {R₀ ρ T : ℝ} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 < ρ) (hx₀ : x₀ ∈ closedPosQuadrant)
    (hx : ODE.IsLocalForwardODESol (normSIRField R₀ ρ) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2 ≤ max (x₀.1 + x₀.2) (ρ / min 1 ρ) := by
  let m : ℝ := min 1 ρ
  have hm_pos : 0 < m := lt_min zero_lt_one hρ
  have hgr := localSol_sum_sub_le (C := ρ / m) (m := m) hx (fun s hs ↦ by
    have hnn := localSol_nonneg_of_closedPosQuadrant hR₀ hρ.le hx₀ hx (Ico_subset_Icc_self hs)
    have h1 : m * (x s).1 ≤ 1 * (x s).1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hnn.1
    have h2 : m * (x s).2 ≤ ρ * (x s).2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hnn.2
    have hρm : m * (ρ / m) = ρ := mul_div_cancel₀ ρ hm_pos.ne'
    linarith) ht
  have hmul : (x₀.1 + x₀.2 - ρ / m) * Real.exp (-(m * (t - 0))) ≤ max (x₀.1 + x₀.2 - ρ / m) 0 :=
    mul_exp_neg_le_max (by nlinarith [ht.1, hm_pos])
  have hmax : max (x₀.1 + x₀.2 - ρ / m) 0 = max (x₀.1 + x₀.2) (ρ / m) - ρ / m := by
    rcases le_total (x₀.1 + x₀.2) (ρ / m) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]
  linarith

theorem isPositivelyInvariant_normSIRField_closedPosQuadrant {R₀ ρ : ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 ≤ ρ) :
    ODE.IsPositivelyInvariant (normSIRField R₀ ρ) closedPosQuadrant :=
  fun _ hx hx0 _ ht ↦
    localSol_nonneg_of_closedPosQuadrant hR₀ hρ hx0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

theorem isPositivelyInvariant_normSIRField_openPosQuadrant {R₀ ρ : ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 ≤ ρ) : ODE.IsPositivelyInvariant (normSIRField R₀ ρ) openPosQuadrant :=
  fun _ hx hx0 _ ht ↦ localSol_pos_of_openPosQuadrant hR₀ hρ hx0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

theorem isPositivelyInvariant_normSIRField_sirSimplex {R₀ ρ : ℝ}
    (hR₀ : 0 ≤ R₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ODE.IsPositivelyInvariant (normSIRField R₀ ρ) sirSimplex :=
  fun _ hx hx0 _ ht ↦ localSol_mem_sirSimplex hR₀ hρ0 hρ1 hx0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

theorem isPositivelyInvariant_baseSIRField_sirSimplex {β γ μ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hc : 0 < γ + μ) :
    ODE.IsPositivelyInvariant (baseSIRField β γ μ) sirSimplex := fun x hx hx0 t ht ↦ by
  have hy := (isGlobalForwardODESol_baseSIR_iff_normSIR hc).mp hx
  rw [show x 0 = x (0 / (γ + μ)) by simp] at hy
  have hinv := isPositivelyInvariant_normSIRField_sirSimplex
    (div_nonneg hβ hc.le) (div_nonneg hμ hc.le) ((div_le_one hc).mpr (by linarith))
    (fun τ ↦ x (τ / (γ + μ))) hy (by simpa using hx0) ((γ + μ) * t) (mul_nonneg hc.le ht)
  simpa [mul_div_cancel_left₀ t hc.ne'] using hinv

theorem existsUnique_globalForwardODESol_normSIRField_sirSimplex {R₀ ρ : ℝ} {x₀ : ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx₀ : x₀ ∈ sirSimplex) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (normSIRField R₀ ρ) sirSimplex x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (normSIRField R₀ ρ) sirSimplex x₀ y →
        EqOn y x (Ici 0) :=
  let ⟨x, hx, hxK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_normSIRField R₀ ρ univ) isCompact_sirSimplex
    (subset_univ _) hx₀ fun _ _ _ hx _ ht ↦ localSol_mem_sirSimplex hR₀ hρ0 hρ1 hx₀ hx ht
  ⟨x, ⟨hx.apply_zero, hxK, hx.2.2⟩, fun y hy ↦ huniq y (hy.mono_domain (subset_univ _))⟩

theorem existsUnique_globalForwardODESol_normSIRField_closedPosQuadrant {R₀ ρ : ℝ} {x₀ : ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 < ρ) (hx₀ : x₀ ∈ closedPosQuadrant) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (normSIRField R₀ ρ) closedPosQuadrant x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (normSIRField R₀ ρ) closedPosQuadrant x₀ y → EqOn y x (Ici 0) :=
  let M : ℝ := max (x₀.1 + x₀.2) (ρ / min 1 ρ)
  let ⟨x, hx, hxK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_normSIRField R₀ ρ univ)
    (isCompact_closedPosQuadrant_inter_sum_le M) (subset_univ _) ⟨hx₀.1, hx₀.2, le_max_left _ _⟩
    fun _ _ _ hx _ ht ↦
      have hnn := localSol_nonneg_of_closedPosQuadrant hR₀ hρ.le hx₀ hx ht
      ⟨hnn.1, hnn.2, localSol_sum_le_of_closedPosQuadrant hR₀ hρ hx₀ hx ht⟩
  ⟨x, ⟨hx.apply_zero, fun t ht ↦ ⟨(hxK t ht).1, (hxK t ht).2.1⟩, hx.2.2⟩,
    fun y hy ↦ huniq y (hy.mono_domain (subset_univ _))⟩

theorem existsUnique_globalForwardODESol_normSIRField_openPosQuadrant {R₀ ρ : ℝ} {x₀ : ℝ × ℝ}
    (hR₀ : 0 ≤ R₀) (hρ : 0 < ρ) (hx₀ : x₀ ∈ openPosQuadrant) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (normSIRField R₀ ρ) openPosQuadrant x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (normSIRField R₀ ρ) openPosQuadrant x₀ y →
        EqOn y x (Ici 0) :=
  let ⟨x, hx, huniq⟩ := existsUnique_globalForwardODESol_normSIRField_closedPosQuadrant hR₀ hρ
    (openPosQuadrant_subset_closedPosQuadrant hx₀)
  ⟨x, ⟨hx.apply_zero, fun t ht ↦ isPositivelyInvariant_normSIRField_openPosQuadrant hR₀ hρ.le x
      (by simpa only [hx.apply_zero] using hx.mono_domain (subset_univ _))
      (by rw [hx.apply_zero]; exact hx₀) t ht, hx.2.2⟩,
    fun y hy ↦ huniq y (hy.mono_domain openPosQuadrant_subset_closedPosQuadrant)⟩

end InvarianceAndWellPosedness

/-! ### 3. Equilibrium Stability, Saddle Instability, and Focus Condition (§2.1) -/

section ConstantSIRStability

/-- Jacobian matrix of `normSIRField R₀ ρ` at `p = (I, S)`. -/
def normSIRJacobian (R₀ ρ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then R₀ * p.2 - 1 else R₀ * p.1)
    else (if j = 0 then -R₀ * p.2 else -R₀ * p.1 - ρ)

theorem normSIRJacobian_def (R₀ ρ : ℝ) (p : ℝ × ℝ) :
    normSIRJacobian R₀ ρ p = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then R₀ * p.2 - 1 else R₀ * p.1)
      else (if j = 0 then -R₀ * p.2 else -R₀ * p.1 - ρ) := rfl

@[simp, grind =] theorem normSIRJacobian_infectionFreeEq_trace (R₀ ρ : ℝ) :
    (normSIRJacobian R₀ ρ infectionFreeEq).trace = R₀ - 1 - ρ := by
  simp [normSIRJacobian, Matrix.trace_fin_two]; ring

@[simp, grind =] theorem normSIRJacobian_infectionFreeEq_det (R₀ ρ : ℝ) :
    (normSIRJacobian R₀ ρ infectionFreeEq).det = -(R₀ - 1) * ρ := by
  simp [normSIRJacobian, Matrix.det_fin_two]; ring

@[simp, grind =] theorem normSIRJacobian_endemicEq_trace {R₀ ρ : ℝ} (hR₀ : R₀ ≠ 0) :
    (normSIRJacobian R₀ ρ (endemicEq R₀ ρ)).trace = -R₀ * ρ := by
  simp only [normSIRJacobian, Matrix.trace_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, endemicEq_fst, endemicEq_snd]; field_simp [hR₀]; ring

@[simp, grind =] theorem normSIRJacobian_endemicEq_det {R₀ ρ : ℝ} (hR₀ : R₀ ≠ 0) :
    (normSIRJacobian R₀ ρ (endemicEq R₀ ρ)).det = (R₀ - 1) * ρ := by
  simp only [normSIRJacobian, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, endemicEq_fst, endemicEq_snd]; field_simp [hR₀]; ring

theorem normSIRField_hasFDerivAt (R₀ ρ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (normSIRField R₀ ρ) (ODE.prodMatrixCLM (normSIRJacobian R₀ ρ p)) p := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ R₀ * q.2 * q.1 - q.1)
      ((R₀ * p.2 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (R₀ * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((h2.const_mul R₀).mul h1).sub h1).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -R₀ * q.2 * q.1 - ρ * q.2 + ρ)
      ((-R₀ * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-R₀ * p.1 - ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((((h2.const_mul (-R₀)).mul h1).sub (h2.const_mul ρ)).add_const ρ).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  exact (hf1.prodMk hf2).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ by ext <;> simp [normSIRJacobian])

private lemma tendsto_const_mul_exp_neg {A μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-μ * t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using
    tendsto_const_nhds (x := A) |>.mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ))

private lemma tendsto_const_mul_exp_neg_shift {A μ T₀ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-μ * (t - T₀))) atTop (𝓝 0) := by
  refine (tendsto_const_mul_exp_neg (A := A * Real.exp (μ * T₀)) hμ).congr fun t ↦ ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- When `R₀ < 1` and `0 < ρ`, `infectionFreeEq = (0, 1)` is locally asymptotically stable
(hence not a saddle). -/
theorem infectionFreeEq_isLocallyAsymptoticallyStable_of_lt_one {R₀ ρ : ℝ}
    (hR₀ : R₀ < 1) (hρ : 0 < ρ) :
    ODE.IsLocallyAsymptoticallyStable (normSIRField R₀ ρ) infectionFreeEq :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (normSIRField_infectionFreeEq R₀ ρ)
    (normSIRField_hasFDerivAt R₀ ρ infectionFreeEq)
    (by rw [normSIRJacobian_infectionFreeEq_trace]; linarith)
    (by rw [normSIRJacobian_infectionFreeEq_det]; nlinarith)

/-- Global asymptotic stability of the infection-free equilibrium `(0, 1)` in `closedPosQuadrant`
when `0 ≤ R₀ < 1` and `0 < ρ`. -/
theorem infectionFreeEq_isGloballyAsymptoticallyStableIn_closedPosQuadrant {R₀ ρ : ℝ}
    (hR₀_nn : 0 ≤ R₀) (hR₀ : R₀ < 1) (hρ : 0 < ρ) :
    ODE.IsGloballyAsymptoticallyStableIn (normSIRField R₀ ρ) closedPosQuadrant infectionFreeEq := by
  refine ⟨infectionFreeEq_mem_closedPosQuadrant,
    (infectionFreeEq_isLocallyAsymptoticallyStable_of_lt_one hR₀ hρ).isLyapunovStable,
    fun x hx hx0 ↦ ?_⟩
  have hpos_inv : ∀ t ≥ 0, x t ∈ closedPosQuadrant :=
    isPositivelyInvariant_normSIRField_closedPosQuadrant hR₀_nn hρ.le x hx hx0
  let I : ℝ → ℝ := fun t ↦ (x t).1; let S : ℝ → ℝ := fun t ↦ (x t).2
  have hI_cont : ContinuousOn I (Ici 0) := continuous_fst.comp_continuousOn hx.continuousOn
  have hS_cont : ContinuousOn S (Ici 0) := continuous_snd.comp_continuousOn hx.continuousOn
  have hI_d : ∀ t ≥ 0, HasDerivWithinAt I (R₀ * S t * I t - I t) (Ici t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).congr_deriv (by simp [I, S])
  have hS_d : ∀ t ≥ 0, HasDerivWithinAt S (-R₀ * S t * I t - ρ * S t + ρ) (Ici t) t :=
    fun t ht ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).congr_deriv (by simp [I, S])
  have hU_up : ∀ t ≥ 0, S t - 1 ≤ (S 0 - 1) * Real.exp (-ρ * t) := fun t ht ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ S s - 1) (V' := fun s ↦ -R₀ * S s * I s - ρ * S s + ρ) (lam := ρ)
      (hS_cont.sub continuousOn_const) (fun s hs ↦ (hS_d s hs).sub_const 1)
      (fun s hs ↦ by
        have hnn := hpos_inv s hs; linarith [mul_nonneg (mul_nonneg hR₀_nn hnn.2) hnn.1]) ht
    simpa [sub_zero] using h
  have hS_bdd : ∀ t ≥ 0, S t ≤ 1 + max (S 0 - 1) 0 := fun t ht ↦ by
    have h1 := mul_exp_neg_le_max (A := S 0 - 1) (r := ρ * t) (mul_nonneg hρ.le ht)
    rw [← neg_mul] at h1; linarith [hU_up t ht]
  let c : ℝ := (1 - R₀) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hev_rate : ∃ T₁ ≥ (0 : ℝ), ∀ t ≥ T₁, R₀ * S t - 1 ≤ -c := by
    rcases eq_or_lt_of_le hR₀_nn with rfl | hR₀_pos
    · exact ⟨0, le_rfl, fun _ _ ↦ by dsimp [c]; linarith⟩
    · obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (tendsto_const_mul_exp_neg (A := S 0 - 1) hρ)
        ((1 - R₀) / (2 * R₀)) (by positivity)
      refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
      have hdist := hT₀ t ((le_max_left _ _).trans ht); rw [Real.dist_eq, sub_zero] at hdist
      have h3 := mul_le_mul_of_nonneg_left
        ((hU_up t ((le_max_right _ _).trans ht)).trans ((le_abs_self _).trans hdist.le)) hR₀_nn
      have h4 : R₀ * ((1 - R₀) / (2 * R₀)) = (1 - R₀) / 2 := by field_simp [hR₀_pos.ne']
      dsimp [c]; linarith
  obtain ⟨T₁, hT₁_nn, hT₁⟩ := hev_rate
  have hI_lim : Tendsto I atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_exp_neg_shift hc_pos)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hpos_inv t ht).1)
      (eventually_ge_atTop T₁ |>.mono fun t ht ↦ ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (hI_cont.mono (fun _ hs ↦ hT₁_nn.trans hs)) (fun s hs ↦ hI_d s (hT₁_nn.trans hs))
        (fun s hs ↦ by
          linarith [mul_le_mul_of_nonneg_right (hT₁ s hs) (hpos_inv s (hT₁_nn.trans hs)).1]) ht)
  have hS_lim : Tendsto S atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let M_S : ℝ := 1 + max (S 0 - 1) 0
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hI_lim
      ((ρ * ε / 4) / (R₀ * M_S + 1)) (by positivity)
    let T₃ : ℝ := max T₂ 0; have hT₃_nn : 0 ≤ T₃ := le_max_right _ _
    have hlow : ∀ t ≥ T₃, -(S t - 1) ≤
        -(S T₃ - 1) * Real.exp (-ρ * (t - T₃)) + (ε / 4) * (1 - Real.exp (-ρ * (t - T₃))) :=
      fun t ht ↦ by
        have hgr := ODE.le_affine_exp_of_hasDerivWithinAt_le (a := T₃) (μ := ρ) (c := ρ * ε / 4)
          hρ (hS_cont.sub continuousOn_const |>.neg.mono (fun _ hs ↦ hT₃_nn.trans hs))
          (fun s hs ↦ (hS_d s (hT₃_nn.trans hs)).sub_const 1 |>.neg)
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := hT₃_nn.trans hs; have hIs_nn : 0 ≤ I s := (hpos_inv s hs0).1
            have hIs_lt : I s < (ρ * ε / 4) / (R₀ * M_S + 1) := by
              have hd := hT₂ s ((le_max_left _ _).trans hs)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hIs_nn] at hd; exact hd
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hS_bdd s hs0) hR₀_nn) hIs_nn
            have h2 : R₀ * M_S * I s ≤ (R₀ * M_S + 1) * ((ρ * ε / 4) / (R₀ * M_S + 1)) := by
              nlinarith [show 0 ≤ R₀ * M_S by positivity]
            rw [mul_div_cancel₀ _ (by positivity : R₀ * M_S + 1 ≠ 0)] at h2
            dsimp [I, S]; linarith) ht
        rwa [show (ρ * ε / 4) / ρ = ε / 4 by field_simp [hρ.ne']] at hgr
    obtain ⟨T₄, hT₄⟩ := Metric.tendsto_atTop.mp (tendsto_const_mul_exp_neg (A := S 0 - 1) hρ)
      (ε / 2) (by linarith)
    obtain ⟨T₅, hT₅⟩ := Metric.tendsto_atTop.mp
      (tendsto_const_mul_exp_neg_shift (A := -(S T₃ - 1)) (T₀ := T₃) hρ) (ε / 2) (by linarith)
    refine ⟨max T₃ (max T₄ T₅), fun t ht ↦ ?_⟩
    have ht3 : T₃ ≤ t := (le_max_left _ _).trans ht
    have h2 : (S 0 - 1) * Real.exp (-ρ * t) < ε / 2 := (le_abs_self _).trans_lt
      (by simpa [Real.dist_eq] using hT₄ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)))
    have h3 : -(S T₃ - 1) * Real.exp (-ρ * (t - T₃)) < ε / 2 := (le_abs_self _).trans_lt
      (by simpa [Real.dist_eq] using hT₅ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))
    have h4 : (ε / 4) * (1 - Real.exp (-ρ * (t - T₃))) ≤ ε / 4 := by
      nlinarith [Real.exp_pos (-ρ * (t - T₃))]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlow t ht3], by linarith [hU_up t (hT₃_nn.trans ht3)]⟩
  simpa [infectionFreeEq, I, S] using hI_lim.prodMk_nhds hS_lim

/-- Saddle instability of `infectionFreeEq = (0, 1)` when `1 < R₀` and `0 < ρ`: the Jacobian has
strictly negative determinant `-(R₀ - 1) * ρ < 0` (with eigenvalues `R₀ - 1 > 0` and `-ρ < 0`), so
`infectionFreeEq` is not Lyapunov stable. -/
theorem infectionFreeEq_saddle_of_one_lt {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    (normSIRJacobian R₀ ρ infectionFreeEq).det < 0 ∧
      ODE.IsPlanarCharRoot (normSIRJacobian R₀ ρ infectionFreeEq 0 0)
        (normSIRJacobian R₀ ρ infectionFreeEq 0 1) (normSIRJacobian R₀ ρ infectionFreeEq 1 0)
        (normSIRJacobian R₀ ρ infectionFreeEq 1 1) (R₀ - 1) ∧
      ODE.IsPlanarCharRoot (normSIRJacobian R₀ ρ infectionFreeEq 0 0)
        (normSIRJacobian R₀ ρ infectionFreeEq 0 1) (normSIRJacobian R₀ ρ infectionFreeEq 1 0)
        (normSIRJacobian R₀ ρ infectionFreeEq 1 1) (-ρ) ∧
      ¬ ODE.IsLyapunovStable (normSIRField R₀ ρ) infectionFreeEq :=
  have hdet : (normSIRJacobian R₀ ρ infectionFreeEq).det < 0 := by
    rw [normSIRJacobian_infectionFreeEq_det]; nlinarith
  ⟨hdet, by simp [ODE.isPlanarCharRoot_iff, normSIRJacobian]; norm_cast; ring,
    by simp [ODE.isPlanarCharRoot_iff, normSIRJacobian]; norm_cast; ring,
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg (normSIRField_infectionFreeEq R₀ ρ)
      (contDiff_normSIRField R₀ ρ).contDiffAt (normSIRField_hasFDerivAt R₀ ρ infectionFreeEq) hdet⟩

/-- Local asymptotic stability of `endemicEq R₀ ρ` when `1 < R₀` and `0 < ρ`. -/
theorem endemicEq_isLocallyAsymptoticallyStable_of_one_lt {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    ODE.IsLocallyAsymptoticallyStable (normSIRField R₀ ρ) (endemicEq R₀ ρ) :=
  have hR₀_ne : R₀ ≠ 0 := by linarith
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (normSIRField_endemicEq hR₀_ne) (normSIRField_hasFDerivAt R₀ ρ (endemicEq R₀ ρ))
    (by rw [normSIRJacobian_endemicEq_trace hR₀_ne]; nlinarith)
    (by rw [normSIRJacobian_endemicEq_det hR₀_ne]; nlinarith)

/-- Focus condition: for `1 < R₀` and `0 < ρ`, the endemic equilibrium has non-real
complex-conjugate Jacobian eigenvalues with strictly negative real part if and only if
`ρ * R₀ ^ 2 < 4 * (R₀ - 1)`. -/
theorem endemicEq_focus_iff {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    ρ * R₀ ^ 2 < 4 * (R₀ - 1) ↔
      ∀ μ : ℂ, ((normSIRJacobian R₀ ρ (endemicEq R₀ ρ)).map Complex.ofReal).charpoly.eval μ = 0 →
        μ.re < 0 ∧ μ.im ≠ 0 := by
  let M := normSIRJacobian R₀ ρ (endemicEq R₀ ρ)
  have hR₀_ne : R₀ ≠ 0 := by linarith
  have htr : M.trace < 0 := by dsimp [M]; rw [normSIRJacobian_endemicEq_trace hR₀_ne]; nlinarith
  have hdet : 0 < M.det := by dsimp [M]; rw [normSIRJacobian_endemicEq_det hR₀_ne]; nlinarith
  have hdisc_eq : M.trace ^ 2 - 4 * M.det = ρ * (ρ * R₀ ^ 2 - 4 * (R₀ - 1)) := by
    dsimp [M]; rw [normSIRJacobian_endemicEq_trace hR₀_ne, normSIRJacobian_endemicEq_det hR₀_ne]
    ring
  rw [show ρ * R₀ ^ 2 < 4 * (R₀ - 1) ↔ M.trace ^ 2 < 4 * M.det from
    ⟨fun h ↦ by nlinarith [mul_neg_of_pos_of_neg hρ (sub_neg.mpr h)], fun h ↦ by
      have : ρ * (ρ * R₀ ^ 2 - 4 * (R₀ - 1)) < 0 := by linarith [hdisc_eq]
      nlinarith [mul_pos_iff.mp (by linarith : 0 < ρ * (4 * (R₀ - 1) - ρ * R₀ ^ 2))]⟩]
  refine ⟨fun hdisc μ hμ ↦ ?_, fun heig ↦ ?_⟩
  · have hfoc := ODE.charpoly_finTwo_stableFocus htr hdisc
    rcases hfoc.2.2.2.2.2.2 μ |>.mp hμ with rfl | rfl
    · exact ⟨hfoc.2.1, hfoc.2.2.2.1⟩
    · exact ⟨hfoc.2.2.1, hfoc.2.2.2.2.1⟩
  · rcases ODE.charpoly_finTwo_hurwitz_trichotomy htr hdet with
      ⟨hlt, _⟩ | ⟨_, r₁, _, _, _, hr₁⟩ | ⟨_, hr⟩
    · exact hlt
    · exact False.elim ((heig (r₁ : ℂ) ((hr₁ (r₁ : ℂ)).mpr (Or.inl rfl))).2 rfl)
    · exact False.elim ((heig ((M.trace / 2 : ℝ) : ℂ) ((hr _).mpr rfl)).2 rfl)

private lemma tendsto_of_sq_le_mul {f W : ℝ → ℝ} {L C : ℝ}
    (hW : Tendsto W atTop (𝓝 0)) (hle : ∀ t ≥ (0 : ℝ), (f t - L) ^ 2 ≤ C * W t) :
    Tendsto f atTop (𝓝 L) := by
  have h0 := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hW)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun _ _ ↦ sq_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono hle))
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h0
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)

/-- Global asymptotic stability of the endemic equilibrium `endemicEq R₀ ρ` in `openPosQuadrant`
when `1 < R₀` and `0 < ρ`. -/
theorem endemicEq_isGloballyAsymptoticallyStableIn_openPosQuadrant {R₀ ρ : ℝ}
    (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    ODE.IsGloballyAsymptoticallyStableIn (normSIRField R₀ ρ) openPosQuadrant (endemicEq R₀ ρ) := by
  refine ⟨endemicEq_mem_openPosQuadrant hR₀ hρ,
    (endemicEq_isLocallyAsymptoticallyStable_of_one_lt hR₀ hρ).isLyapunovStable, fun x hx hx0 ↦ ?_⟩
  have hR₀_pos : 0 < R₀ := by linarith
  have h1ρ : 0 < 1 + ρ := by linarith
  let I_star : ℝ := (1 - 1 / R₀) * ρ
  let S_star : ℝ := 1 / R₀
  have hIstar_pos : 0 < I_star := mul_pos (sub_pos.mpr ((div_lt_one hR₀_pos).mpr hR₀)) hρ
  have hx_open : ∀ t ≥ 0, x t ∈ openPosQuadrant :=
    isPositivelyInvariant_normSIRField_openPosQuadrant hR₀_pos.le hρ.le x hx hx0
  let M : ℝ := max ((x 0).1 + (x 0).2) (ρ / min 1 ρ)
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M}
  have hK_comp : IsCompact K := isCompact_closedPosQuadrant_inter_sum_le M
  have hx_K : ∀ t ≥ 0, x t ∈ K := fun t ht ↦
    ⟨(hx_open t ht).1.le, (hx_open t ht).2.le, localSol_sum_le_of_closedPosQuadrant hR₀_pos.le hρ
      (openPosQuadrant_subset_closedPosQuadrant hx0) (hx.restrict_Icc ht) ⟨ht, le_rfl⟩⟩
  let V : (ℝ × ℝ) → ℝ := fun p ↦ (1 / R₀) * (p.1 - I_star - I_star * Real.log (p.1 / I_star)) +
    (1 / (2 * (1 + ρ))) * ((p.1 - I_star) + (p.2 - S_star)) ^ 2
  let W : (ℝ × ℝ) → ℝ := fun p ↦
    (1 / (1 + ρ)) * (p.1 - I_star) ^ 2 + (ρ / (1 + ρ)) * (p.2 - S_star) ^ 2
  have hV_nn : ∀ t ≥ 0, 0 ≤ V (x t) := fun t ht ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hx_open t ht).1 hIstar_pos)) hIstar_pos.le
    have hEq : I_star * ((x t).1 / I_star - 1) = (x t).1 - I_star := by field_simp [hIstar_pos.ne']
    have h1 : 0 ≤ (1 / R₀) * ((x t).1 - I_star - I_star * Real.log ((x t).1 / I_star)) :=
      mul_nonneg (div_nonneg zero_le_one hR₀_pos.le) (by linarith)
    have h2 : 0 ≤ (1 / (2 * (1 + ρ))) * (((x t).1 - I_star) + ((x t).2 - S_star)) ^ 2 := by
      positivity
    dsimp [V]; linarith
  have hV_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ V (x s)) (-W (x t)) (Ici t) t := fun t ht ↦ by
    have hIt : 0 < (x t).1 := (hx_open t ht).1
    have hI_d : HasDerivWithinAt (fun s ↦ (x s).1) (R₀ * (x t).2 * (x t).1 - (x t).1) (Ici t) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hx.hasDerivWithinAt_Ici ht)
    have hS_d : HasDerivWithinAt (fun s ↦ (x s).2)
        (-R₀ * (x t).2 * (x t).1 - ρ * (x t).2 + ρ) (Ici t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hx.hasDerivWithinAt_Ici ht)
    have hlog_d : HasDerivWithinAt (fun s ↦ Real.log ((x s).1 / I_star))
        (((R₀ * (x t).2 * (x t).1 - (x t).1) / I_star) * ((x t).1 / I_star)⁻¹) (Ici t) t := by
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_log (div_pos hIt hIstar_pos).ne').comp_hasDerivWithinAt t
          (hI_d.div_const I_star)
    have h1_d := ((hI_d.sub_const I_star).sub (hlog_d.const_mul I_star)).const_mul (1 / R₀)
    have hsum_d : HasDerivWithinAt (fun s ↦ ((x s).1 - I_star) + ((x s).2 - S_star))
        ((R₀ * (x t).2 * (x t).1 - (x t).1) + (-R₀ * (x t).2 * (x t).1 - ρ * (x t).2 + ρ))
        (Ici t) t := (hI_d.sub_const I_star).add (hS_d.sub_const S_star)
    have hsq_d : HasDerivWithinAt
        (fun s ↦ (1 / (2 * (1 + ρ))) * (((x s).1 - I_star) + ((x s).2 - S_star)) ^ 2)
        ((1 / (2 * (1 + ρ))) * (2 * (((x t).1 - I_star) + ((x t).2 - S_star)) *
          ((R₀ * (x t).2 * (x t).1 - (x t).1) +
            (-R₀ * (x t).2 * (x t).1 - ρ * (x t).2 + ρ)))) (Ici t) t :=
      ((hsum_d.pow 2).const_mul (1 / (2 * (1 + ρ)))).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    refine (h1_d.add hsq_d).congr_deriv ?_
    dsimp [W, I_star, S_star]; field_simp [hR₀_pos.ne', h1ρ.ne', hIt.ne', hIstar_pos.ne']; ring
  have hVx_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) := fun t ht ↦ by
    have hlog_c := (continuousAt_fst.div_const I_star).log (div_pos (hx_open t ht).1 hIstar_pos).ne'
    have hV_c : ContinuousAt V (x t) := ContinuousAt.add
      (continuousAt_const.mul ((continuousAt_fst.sub continuousAt_const).sub
        (continuousAt_const.mul hlog_c))) (by fun_prop)
    exact hV_c.comp_continuousWithinAt (hx.continuousOn t ht)
  have hVx_anti : AntitoneOn (fun t ↦ V (x t)) (Ici 0) := fun s hs _ _ hst ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun r ↦ V (x r))
      (V' := fun r ↦ -W (x r)) (a := s) (lam := 0) (hVx_cont.mono (fun _ hr ↦ hs.trans hr))
      (fun r hr ↦ hV_deriv r (hs.trans hr))
      (fun r _ ↦ by
        have hW : 0 ≤ W (x r) := by dsimp [W]; positivity
        simpa using neg_nonpos.mpr hW) hst
  let L : ℝ := sInf ((fun t ↦ V (x t)) '' Ici 0)
  have hV_lim : Tendsto (fun t ↦ V (x t)) atTop (𝓝 L) := by
    have hbdd : BddBelow ((fun t ↦ V (x t)) '' Ici 0) := ⟨0, fun _ ⟨t, ht, hvt⟩ ↦ hvt ▸ hV_nn t ht⟩
    have hne : ((fun t ↦ V (x t)) '' Ici (0 : ℝ)).Nonempty := ⟨V (x 0), 0, le_rfl, rfl⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩; have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨s, hs0, rfl⟩))]
    linarith [hVx_anti hT0 hs0 ((le_max_left T 0).trans hs)]
  obtain ⟨C, hC⟩ := (hK_comp.image (contDiff_normSIRField R₀ ρ).continuous).isBounded.exists_norm_le
  have hx_uc : UniformContinuousOn x (Ici 0) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
    have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine ⟨ε / max C 1, div_pos hε hCpos, fun t ht s hs hts ↦ ?_⟩
    have hlip : ‖x t - x s‖ ≤ C * |t - s| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ hx.hasDerivWithinAt hr)
          (fun r hr ↦ hC (normSIRField R₀ ρ (x r)) ⟨x r, hx_K r hr, rfl⟩) hs ht
    rw [dist_eq_norm] at hts ⊢
    calc ‖x t - x s‖ ≤ max C 1 * |t - s| :=
        hlip.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
      _ < max C 1 * (ε / max C 1) := by gcongr; simpa [Real.norm_eq_abs] using hts
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hW_lim : Tendsto (fun t ↦ W (x t)) atTop (𝓝 0) := by
    have hWx_uc := (hK_comp.uniformContinuousOn_of_continuous
      (by fun_prop : Continuous fun p ↦ -W p).continuousOn).comp hx_uc (fun t ht ↦ hx_K t ht)
    simpa using (ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      hVx_cont hV_lim hV_deriv hWx_uc).neg
  have hI_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 I_star) :=
    tendsto_of_sq_le_mul (C := 1 + ρ) hW_lim fun t _ ↦ by
      have h1 : (1 + ρ) * W (x t) = ((x t).1 - I_star) ^ 2 + ρ * ((x t).2 - S_star) ^ 2 := by
        dsimp [W]; field_simp [h1ρ.ne']
      nlinarith [sq_nonneg ((x t).2 - S_star)]
  have hS_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 S_star) :=
    tendsto_of_sq_le_mul (C := (1 + ρ) / ρ) hW_lim fun t _ ↦ by
      have h1 : ((1 + ρ) / ρ) * W (x t) =
          (1 / ρ) * ((x t).1 - I_star) ^ 2 + ((x t).2 - S_star) ^ 2 := by
        dsimp [W]; field_simp [h1ρ.ne', hρ.ne']
      nlinarith [sq_nonneg ((x t).1 - I_star), div_pos zero_lt_one hρ]
  simpa [endemicEq, I_star, S_star] using hI_lim.prodMk_nhds hS_lim

end ConstantSIRStability

/-! ### 4. Non-Ideal Relay Operator and Two-Threshold Switched System (§2.2, §2.3, §3.1) -/

section RelayAndSwitchedSystem

/-- Initial compatibility of relay memory `r₀ ∈ {0, 1}` with threshold pair `α = (α₁, α₂)` and
initial input value `i₀`. -/
def IsCompatibleRelayInit (α : ℝ × ℝ) (i₀ r₀ : ℝ) : Prop :=
  (r₀ = 0 ∨ r₀ = 1) ∧ (i₀ ≤ α.1 → r₀ = 0) ∧ (α.2 ≤ i₀ → r₀ = 1)
theorem isCompatibleRelayInit_def (α : ℝ × ℝ) (i₀ r₀ : ℝ) :
    IsCompatibleRelayInit α i₀ r₀ =
      ((r₀ = 0 ∨ r₀ = 1) ∧ (i₀ ≤ α.1 → r₀ = 0) ∧ (α.2 ≤ i₀ → r₀ = 1)) := rfl
@[simp, grind =] theorem isCompatibleRelayInit_iff {α : ℝ × ℝ} {i₀ r₀ : ℝ} :
    IsCompatibleRelayInit α i₀ r₀ ↔
      (r₀ = 0 ∨ r₀ = 1) ∧ (i₀ ≤ α.1 → r₀ = 0) ∧ (α.2 ≤ i₀ → r₀ = 1) := Iff.rfl

theorem IsCompatibleRelayInit.eq_zero_or_one {α : ℝ × ℝ} {i₀ r₀ : ℝ}
    (h : IsCompatibleRelayInit α i₀ r₀) : r₀ = 0 ∨ r₀ = 1 := h.1
theorem IsCompatibleRelayInit.eq_zero_of_le {α : ℝ × ℝ} {i₀ r₀ : ℝ}
    (h : IsCompatibleRelayInit α i₀ r₀) (hi : i₀ ≤ α.1) : r₀ = 0 := h.2.1 hi
theorem IsCompatibleRelayInit.eq_one_of_ge {α : ℝ × ℝ} {i₀ r₀ : ℝ}
    (h : IsCompatibleRelayInit α i₀ r₀) (hi : α.2 ≤ i₀) : r₀ = 1 := h.2.2 hi

theorem isCompatibleRelayInit_zero_iff {α : ℝ × ℝ} {i₀ : ℝ} :
    IsCompatibleRelayInit α i₀ 0 ↔ i₀ < α.2 :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦ zero_ne_one (h.2.2 hge),
   fun hlt ↦ ⟨Or.inl rfl, fun _ ↦ rfl, fun hge ↦ False.elim (not_lt_of_ge hge hlt)⟩⟩
theorem isCompatibleRelayInit_one_iff {α : ℝ × ℝ} {i₀ : ℝ} :
    IsCompatibleRelayInit α i₀ 1 ↔ α.1 < i₀ :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ one_ne_zero (h.2.1 hle),
   fun hlt ↦ ⟨Or.inr rfl, fun hle ↦ False.elim (not_lt_of_ge hle hlt), fun _ ↦ rfl⟩⟩

/-- Non-ideal relay operator `R_α[r₀] I` evaluated at time `t ≥ 0`. -/
noncomputable def relayOp (α : ℝ × ℝ) (r₀ : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact
    if ∃ t₁ ∈ Icc 0 t, I t₁ ≤ α.1 ∧ ∀ τ ∈ Ioc t₁ t, I τ < α.2 then 0
    else if ∃ t₁ ∈ Icc 0 t, α.2 ≤ I t₁ ∧ ∀ τ ∈ Ioc t₁ t, α.1 < I τ then 1
    else r₀

theorem relayOp_def (α : ℝ × ℝ) (r₀ : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    relayOp α r₀ I t = by
      classical
      exact
        if ∃ t₁ ∈ Icc 0 t, I t₁ ≤ α.1 ∧ ∀ τ ∈ Ioc t₁ t, I τ < α.2 then 0
        else if ∃ t₁ ∈ Icc 0 t, α.2 ≤ I t₁ ∧ ∀ τ ∈ Ioc t₁ t, α.1 < I τ then 1
        else r₀ := rfl

private lemma relay_branch_disjoint {α : ℝ × ℝ} {I : ℝ → ℝ} {t : ℝ} (hα : α.1 < α.2)
    (h1 : ∃ t₁ ∈ Icc 0 t, I t₁ ≤ α.1 ∧ ∀ τ ∈ Ioc t₁ t, I τ < α.2)
    (h2 : ∃ t₂ ∈ Icc 0 t, α.2 ≤ I t₂ ∧ ∀ τ ∈ Ioc t₂ t, α.1 < I τ) : False := by
  obtain ⟨t₁, ht₁, hI₁, hup⟩ := h1; obtain ⟨t₂, ht₂, hI₂, hlo⟩ := h2
  rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
  · exact not_lt_of_ge hI₂ (hup t₂ ⟨h12, ht₂.2⟩)
  · linarith
  · exact not_lt_of_ge hI₁ (hlo t₁ ⟨h21, ht₁.2⟩)

private lemma relay_trichotomy {α : ℝ × ℝ} {I : ℝ → ℝ} {t : ℝ} (hI : ContinuousOn I (Icc 0 t)) :
    (∃ t₁ ∈ Icc 0 t, I t₁ ≤ α.1 ∧ ∀ τ ∈ Ioc t₁ t, I τ < α.2) ∨
    (∃ t₁ ∈ Icc 0 t, α.2 ≤ I t₁ ∧ ∀ τ ∈ Ioc t₁ t, α.1 < I τ) ∨
    (∀ τ ∈ Icc 0 t, α.1 < I τ ∧ I τ < α.2) := by
  let E : Set ℝ := {τ ∈ Icc 0 t | I τ ≤ α.1 ∨ α.2 ≤ I τ}
  by_cases hE : E.Nonempty
  · have hE_cl : IsClosed E := by
      have heq : E = Icc 0 t ∩ I ⁻¹' (Iic α.1 ∪ Ici α.2) := by ext τ; simp [E]; tauto
      exact heq ▸ hI.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)
    let t₁ : ℝ := sSup E
    have ht₁_mem : t₁ ∈ E := hE_cl.csSup_mem hE ⟨t, fun _ hs ↦ hs.1.2⟩
    have hmid : ∀ τ ∈ Ioc t₁ t, α.1 < I τ ∧ I τ < α.2 := fun τ hτ ↦ by
      by_contra hnot; rw [not_and_or, not_lt, not_lt] at hnot
      exact not_le_of_gt hτ.1 (le_csSup ⟨t, fun _ hs ↦ hs.1.2⟩
        ⟨⟨ht₁_mem.1.1.trans hτ.1.le, hτ.2⟩, hnot⟩)
    rcases ht₁_mem.2 with hle | hge
    · exact Or.inl ⟨t₁, ht₁_mem.1, hle, fun τ hτ ↦ (hmid τ hτ).2⟩
    · exact Or.inr (Or.inl ⟨t₁, ht₁_mem.1, hge, fun τ hτ ↦ (hmid τ hτ).1⟩)
  · right; right; intro τ hτ; by_contra hnot; rw [not_and_or, not_lt, not_lt] at hnot
    exact hE ⟨τ, hτ, hnot⟩

theorem relayOp_eq_zero_of_exists {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ}
    (h : ∃ t₁ ∈ Icc 0 t, I t₁ ≤ α.1 ∧ ∀ τ ∈ Ioc t₁ t, I τ < α.2) : relayOp α r₀ I t = 0 := by
  classical
  rw [relayOp_def]; split_ifs; rfl

theorem relayOp_eq_one_of_exists {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ} (hα : α.1 < α.2)
    (h : ∃ t₁ ∈ Icc 0 t, α.2 ≤ I t₁ ∧ ∀ τ ∈ Ioc t₁ t, α.1 < I τ) : relayOp α r₀ I t = 1 := by
  classical
  rw [relayOp_def]; split_ifs with h1
  · exact False.elim (relay_branch_disjoint hα h1 h)
  · rfl

theorem relayOp_eq_init_of_mem_Ioo {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ}
    (h : ∀ τ ∈ Icc 0 t, α.1 < I τ ∧ I τ < α.2) : relayOp α r₀ I t = r₀ := by
  classical
  rw [relayOp_def]; split_ifs with h1 h2
  · obtain ⟨t₁, ht₁, hle, _⟩ := h1; exact False.elim (not_lt_of_ge hle (h t₁ ht₁).1)
  · obtain ⟨t₁, ht₁, hge, _⟩ := h2; exact False.elim (not_lt_of_ge hge (h t₁ ht₁).2)
  · rfl

theorem relayOp_eq_zero_or_one {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ}
    (hr₀ : r₀ = 0 ∨ r₀ = 1) : relayOp α r₀ I t = 0 ∨ relayOp α r₀ I t = 1 := by
  classical
  rw [relayOp_def]; split_ifs <;> tauto

@[grind =]
theorem relayOp_zero {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ}
    (h : IsCompatibleRelayInit α (I 0) r₀) : relayOp α r₀ I 0 = r₀ := by
  classical
  rw [relayOp_def]; split_ifs with h1 h2
  · obtain ⟨t₁, ht₁, hle, _⟩ := h1; exact (h.eq_zero_of_le (le_antisymm ht₁.2 ht₁.1 ▸ hle)).symm
  · obtain ⟨t₁, ht₁, hge, _⟩ := h2; exact (h.eq_one_of_ge (le_antisymm ht₁.2 ht₁.1 ▸ hge)).symm
  · rfl

theorem relayOp_eq_zero_of_le {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hI : I t ≤ α.1) : relayOp α r₀ I t = 0 :=
  relayOp_eq_zero_of_exists ⟨t, ⟨ht, le_rfl⟩, hI, fun _ hτ ↦ False.elim (not_lt_of_ge hτ.2 hτ.1)⟩

theorem relayOp_eq_one_of_ge {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ}
    (hα : α.1 < α.2) (ht : 0 ≤ t) (hI : α.2 ≤ I t) : relayOp α r₀ I t = 1 :=
  relayOp_eq_one_of_exists hα ⟨t, ⟨ht, le_rfl⟩, hI, fun _ hτ ↦ False.elim (not_lt_of_ge hτ.2 hτ.1)⟩

theorem relayOp_isCompatibleRelayInit {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {t : ℝ}
    (hα : α.1 < α.2) (ht : 0 ≤ t) (hr₀ : r₀ = 0 ∨ r₀ = 1) :
    IsCompatibleRelayInit α (I t) (relayOp α r₀ I t) :=
  ⟨relayOp_eq_zero_or_one hr₀, fun hle ↦ relayOp_eq_zero_of_le ht hle,
    fun hge ↦ relayOp_eq_one_of_ge hα ht hge⟩

theorem relayOp_const {α : ℝ × ℝ} {c r₀ t : ℝ} (ht : 0 ≤ t)
    (h : IsCompatibleRelayInit α c r₀) : relayOp α r₀ (fun _ ↦ c) t = r₀ := by
  by_cases hc1 : c ≤ α.1
  · rw [relayOp_eq_zero_of_le ht hc1, h.eq_zero_of_le hc1]
  · by_cases hc2 : α.2 ≤ c
    · classical
      rw [relayOp_def]; split_ifs with h1 h2
      · obtain ⟨_, _, hle, _⟩ := h1; exact False.elim (hc1 hle)
      · exact (h.eq_one_of_ge hc2).symm
      · exact False.elim (h2 ⟨t, ⟨ht, le_rfl⟩, hc2, fun _ hτ ↦ False.elim (not_lt_of_ge hτ.2 hτ.1)⟩)
    · exact relayOp_eq_init_of_mem_Ioo fun _ _ ↦ ⟨lt_of_not_ge hc1, lt_of_not_ge hc2⟩

private lemma relay_pred_congr {I₁ I₂ : ℝ → ℝ} {t : ℝ} (heq : EqOn I₁ I₂ (Icc 0 t))
    (P Q : ℝ → Prop) :
    (∃ t₁ ∈ Icc 0 t, P (I₁ t₁) ∧ ∀ τ ∈ Ioc t₁ t, Q (I₁ τ)) ↔
      (∃ t₁ ∈ Icc 0 t, P (I₂ t₁) ∧ ∀ τ ∈ Ioc t₁ t, Q (I₂ τ)) :=
  ⟨fun ⟨t₁, ht₁, hp, hq⟩ ↦ ⟨t₁, ht₁, heq ht₁ ▸ hp,
      fun τ hτ ↦ heq ⟨ht₁.1.trans hτ.1.le, hτ.2⟩ ▸ hq τ hτ⟩,
   fun ⟨t₁, ht₁, hp, hq⟩ ↦ ⟨t₁, ht₁, (heq ht₁).symm ▸ hp,
      fun τ hτ ↦ (heq ⟨ht₁.1.trans hτ.1.le, hτ.2⟩).symm ▸ hq τ hτ⟩⟩

theorem relayOp_congr {α : ℝ × ℝ} {r₀ : ℝ} {I₁ I₂ : ℝ → ℝ} {t : ℝ}
    (heq : EqOn I₁ I₂ (Icc 0 t)) : relayOp α r₀ I₁ t = relayOp α r₀ I₂ t := by
  classical
  simp only [relayOp_def, relay_pred_congr heq (· ≤ α.1) (· < α.2),
    relay_pred_congr heq (α.2 ≤ ·) (α.1 < ·)]

theorem relayOp_eq_zero_of_forall_lt {α : ℝ × ℝ} {I : ℝ → ℝ} {t : ℝ}
    (h : ∀ τ ∈ Icc 0 t, I τ < α.2) : relayOp α 0 I t = 0 := by
  classical
  rw [relayOp_def]; split_ifs with _ h2
  · rfl
  · obtain ⟨t₁, ht₁, hge, _⟩ := h2; exact False.elim (not_lt_of_ge hge (h t₁ ht₁))
  · rfl

theorem relayOp_eq_one_of_forall_gt {α : ℝ × ℝ} {I : ℝ → ℝ} {t : ℝ}
    (h : ∀ τ ∈ Icc 0 t, α.1 < I τ) : relayOp α 1 I t = 1 := by
  classical
  rw [relayOp_def]; split_ifs with h1
  · obtain ⟨t₁, ht₁, hle, _⟩ := h1; exact False.elim (not_lt_of_ge hle (h t₁ ht₁))
  · rfl
  · rfl

private lemma relay_subinterval_iff {I : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    {P Q : ℝ → Prop} (hmid : ∀ τ ∈ Icc s t, ¬ P (I τ) ∧ Q (I τ)) :
    (∃ t₁ ∈ Icc 0 t, P (I t₁) ∧ ∀ τ ∈ Ioc t₁ t, Q (I τ)) ↔
      (∃ t₁ ∈ Icc 0 s, P (I t₁) ∧ ∀ τ ∈ Ioc t₁ s, Q (I τ)) :=
  ⟨fun ⟨t₁, ht₁, hp, hq⟩ ↦ ⟨t₁, ⟨ht₁.1, by_contra fun hgt ↦
      (hmid t₁ ⟨(not_le.mp hgt).le, ht₁.2⟩).1 hp⟩, hp, fun τ hτ ↦ hq τ ⟨hτ.1, hτ.2.trans hst⟩⟩,
   fun ⟨t₁, ht₁, hp, hq⟩ ↦ ⟨t₁, ⟨ht₁.1, ht₁.2.trans hst⟩, hp, fun τ hτ ↦
      (le_or_gt τ s).elim (fun h ↦ hq τ ⟨hτ.1, h⟩) (fun h ↦ (hmid τ ⟨h.le, hτ.2⟩).2)⟩⟩

/-- Semigroup property of the non-ideal relay operator on continuous inputs. -/
theorem relayOp_add {α : ℝ × ℝ} {r₀ : ℝ} {I : ℝ → ℝ} {s t : ℝ}
    (hα : α.1 < α.2) (hs : 0 ≤ s) (hst : s ≤ t) (hI : ContinuousOn I (Icc 0 t)) :
    relayOp α r₀ I t = relayOp α (relayOp α r₀ I s) (fun u ↦ I (s + u)) (t - s) := by
  let J : ℝ → ℝ := fun u ↦ I (s + u)
  have hmaps : MapsTo (fun u : ℝ ↦ s + u) (Icc 0 (t - s)) (Icc 0 t) :=
    fun u hu ↦ ⟨add_nonneg hs hu.1, by linarith [hu.2]⟩
  have hJ : ContinuousOn J (Icc 0 (t - s)) :=
    hI.comp (continuous_const.add continuous_id).continuousOn hmaps
  rcases relay_trichotomy (α := α) hJ with hA | hB | hC
  · obtain ⟨u₁, hu₁, hle, hup⟩ := hA
    rw [relayOp_eq_zero_of_exists ⟨u₁, hu₁, hle, hup⟩]
    exact relayOp_eq_zero_of_exists ⟨s + u₁, hmaps hu₁, hle, fun τ hτ ↦ by
      simpa [J, add_sub_cancel] using hup (τ - s) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  · obtain ⟨u₁, hu₁, hge, hlo⟩ := hB
    rw [relayOp_eq_one_of_exists hα ⟨u₁, hu₁, hge, hlo⟩]
    exact relayOp_eq_one_of_exists hα ⟨s + u₁, hmaps hu₁, hge, fun τ hτ ↦ by
      simpa [J, add_sub_cancel] using hlo (τ - s) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  · rw [relayOp_eq_init_of_mem_Ioo hC]
    have hmid : ∀ τ ∈ Icc s t, α.1 < I τ ∧ I τ < α.2 := fun τ hτ ↦ by
      simpa [J, add_sub_cancel] using hC (τ - s) ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2 s⟩
    classical
    simp only [relayOp_def,
      relay_subinterval_iff hst (P := (· ≤ α.1)) (Q := (· < α.2))
        (fun τ hτ ↦ ⟨not_le_of_gt (hmid τ hτ).1, (hmid τ hτ).2⟩),
      relay_subinterval_iff hst (P := (α.2 ≤ ·)) (Q := (α.1 < ·))
        (fun τ hτ ↦ ⟨not_le_of_gt (hmid τ hτ).2, (hmid τ hτ).1⟩)]

/-- Two-threshold basic reproduction number switching rule for an initial state below `Iint`. -/
noncomputable def switchedR0 (Rnat Rint Inat Iint : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact
    if (∀ τ ∈ Icc 0 t, I τ < Iint) ∨
        (∃ t₁ ∈ Icc 0 t, I t₁ ≤ Inat ∧ ∀ τ ∈ Ioc t₁ t, I τ < Iint)
    then Rnat
    else if ∃ t₁ ∈ Icc 0 t, Iint ≤ I t₁ ∧ ∀ τ ∈ Ioc t₁ t, Inat < I τ
    then Rint
    else Rnat

/-- Relay-parameterized basic reproduction number `R₀(t) = Rnat - (Rnat - Rint) * R_α[r₀] I(t)`. -/
noncomputable def switchedRelayR0 (Rnat Rint Inat Iint r₀ : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  Rnat - (Rnat - Rint) * relayOp (Inat, Iint) r₀ I t

theorem switchedRelayR0_def (Rnat Rint Inat Iint r₀ : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    switchedRelayR0 Rnat Rint Inat Iint r₀ I t =
      Rnat - (Rnat - Rint) * relayOp (Inat, Iint) r₀ I t := rfl

theorem switchedR0_eq_switchedRelayR0 {Rnat Rint Inat Iint t : ℝ} {I : ℝ → ℝ}
    (hI_ord : Inat < Iint) (_ht : 0 ≤ t) (hI : ContinuousOn I (Icc 0 t)) :
    switchedR0 Rnat Rint Inat Iint I t = switchedRelayR0 Rnat Rint Inat Iint 0 I t := by
  classical
  rcases relay_trichotomy (α := (Inat, Iint)) hI with h1 | h2 | h3
  · rw [switchedRelayR0_def, relayOp_eq_zero_of_exists h1, mul_zero, sub_zero, switchedR0]
    split_ifs with h <;> first | rfl | exact False.elim (h (Or.inr h1))
  · rw [switchedRelayR0_def, relayOp_eq_one_of_exists hI_ord h2, mul_one, sub_sub_cancel,
      switchedR0]
    split_ifs with ha
    · rcases ha with hlt | h1
      · obtain ⟨t₁, ht₁, hge, _⟩ := h2; exact False.elim (not_lt_of_ge hge (hlt t₁ ht₁))
      · exact False.elim (relay_branch_disjoint hI_ord h1 h2)
    · rfl
  · rw [switchedRelayR0_def, relayOp_eq_init_of_mem_Ioo h3, mul_zero, sub_zero, switchedR0]
    split_ifs with h <;> first | rfl | exact False.elim (h (Or.inl fun τ hτ ↦ (h3 τ hτ).2))

/-- Local forward solution on `[0, T]` inside `sirSimplex` of the two-threshold switched SIR
system with compatible initial relay memory `r₀`. -/
def IsSwitchedLocalSol (Rnat Rint Inat Iint ρ : ℝ) (x₀ : ℝ × ℝ) (r₀ T : ℝ)
    (x : ℝ → ℝ × ℝ) : Prop :=
  0 ≤ T ∧ IsCompatibleRelayInit (Inat, Iint) x₀.1 r₀ ∧ x 0 = x₀ ∧
    (∀ t ∈ Icc 0 T, x t ∈ sirSimplex) ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x
        (normSIRField (switchedRelayR0 Rnat Rint Inat Iint r₀ (fun s ↦ (x s).1) t) ρ (x t))
        (Icc 0 T) t

/-- Global forward solution on `[0, ∞)` inside `sirSimplex` of the two-threshold switched SIR
system with compatible initial relay memory `r₀`. -/
def IsSwitchedGlobalSol (Rnat Rint Inat Iint ρ : ℝ) (x₀ : ℝ × ℝ) (r₀ : ℝ)
    (x : ℝ → ℝ × ℝ) : Prop :=
  IsCompatibleRelayInit (Inat, Iint) x₀.1 r₀ ∧ x 0 = x₀ ∧
    (∀ t ∈ Ici 0, x t ∈ sirSimplex) ∧
    ∀ t ∈ Ici 0,
      HasDerivWithinAt x
        (normSIRField (switchedRelayR0 Rnat Rint Inat Iint r₀ (fun s ↦ (x s).1) t) ρ (x t))
        (Ici 0) t

theorem IsSwitchedGlobalSol.restrict_Icc {Rnat Rint Inat Iint ρ : ℝ} {x₀ : ℝ × ℝ} {r₀ T : ℝ}
    {x : ℝ → ℝ × ℝ} (hx : IsSwitchedGlobalSol Rnat Rint Inat Iint ρ x₀ r₀ x) (hT : 0 ≤ T) :
    IsSwitchedLocalSol Rnat Rint Inat Iint ρ x₀ r₀ T x :=
  ⟨hT, hx.1, hx.2.1, fun _ ht ↦ hx.2.2.1 _ ht.1,
    fun _ ht ↦ (hx.2.2.2 _ ht.1).mono Icc_subset_Ici_self⟩

/-- For any global switched solution starting with `r₀ = 0`, `switchedRelayR0` coincides with
`switchedR0` at all times `t ≥ 0`. -/
theorem IsSwitchedGlobalSol.switchedRelayR0_eq_switchedR0 {Rnat Rint Inat Iint ρ : ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hI_ord : Inat < Iint)
    (hx : IsSwitchedGlobalSol Rnat Rint Inat Iint ρ x₀ 0 x) {t : ℝ} (ht : 0 ≤ t) :
    switchedRelayR0 Rnat Rint Inat Iint 0 (fun s ↦ (x s).1) t =
      switchedR0 Rnat Rint Inat Iint (fun s ↦ (x s).1) t :=
  (switchedR0_eq_switchedRelayR0 hI_ord ht
    (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.2.2.2 s hs.1)).continuousWithinAt.mono Icc_subset_Ici_self)).symm

/-- Equilibrium pair `(p, r₀)` of the two-threshold switched SIR system. -/
def IsSwitchedEquilibrium (Rnat Rint Inat Iint ρ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) : Prop :=
  IsSwitchedGlobalSol Rnat Rint Inat Iint ρ p r₀ (fun _ ↦ p)

/-- Endemic equilibrium pair `(p, r₀)` (`0 < p.1`) of the two-threshold switched SIR system. -/
def IsSwitchedEndemicEquilibrium (Rnat Rint Inat Iint ρ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) : Prop :=
  IsSwitchedEquilibrium Rnat Rint Inat Iint ρ p r₀ ∧ 0 < p.1

theorem isSwitchedEquilibrium_iff {Rnat Rint Inat Iint ρ : ℝ} {p : ℝ × ℝ} {r₀ : ℝ} :
    IsSwitchedEquilibrium Rnat Rint Inat Iint ρ p r₀ ↔
      p ∈ sirSimplex ∧ IsCompatibleRelayInit (Inat, Iint) p.1 r₀ ∧
        normSIRField (Rnat - (Rnat - Rint) * r₀) ρ p = 0 := by
  constructor
  · intro ⟨hcomp, _, hmem, hderiv⟩
    refine ⟨hmem 0 le_rfl, hcomp, ?_⟩
    have hd := hderiv 0 le_rfl
    rw [switchedRelayR0_def, relayOp_const le_rfl hcomp] at hd
    exact (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) p).derivWithin (uniqueDiffWithinAt_Ici 0))
  · rintro ⟨hmem, hcomp, hzero⟩
    refine ⟨hcomp, rfl, fun _ _ ↦ hmem, fun t ht ↦ ?_⟩
    rw [switchedRelayR0_def, relayOp_const ht hcomp, hzero]
    exact hasDerivWithinAt_const t (Ici 0) p

/-- Lyapunov stability of a switched equilibrium pair `(p_star, r_star)`. -/
def IsSwitchedLyapunovStable (Rnat Rint Inat Iint ρ : ℝ) (p_star : ℝ × ℝ) (r_star : ℝ) :
    Prop :=
  IsSwitchedEquilibrium Rnat Rint Inat Iint ρ p_star r_star ∧
    ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → ℝ × ℝ,
      IsSwitchedLocalSol Rnat Rint Inat Iint ρ (x 0) r_star T x →
        ‖x 0 - p_star‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - p_star‖ < ε

/-- Local asymptotic stability of a switched equilibrium pair `(p_star, r_star)`. -/
def IsSwitchedLocallyAsymptoticallyStable (Rnat Rint Inat Iint ρ : ℝ)
    (p_star : ℝ × ℝ) (r_star : ℝ) : Prop :=
  IsSwitchedLyapunovStable Rnat Rint Inat Iint ρ p_star r_star ∧
    ∃ δ > 0, ∀ x : ℝ → ℝ × ℝ,
      IsSwitchedGlobalSol Rnat Rint Inat Iint ρ (x 0) r_star x →
        ‖x 0 - p_star‖ < δ → Tendsto x atTop (𝓝 p_star)

private lemma exists_first_exit_norm_ge {x : ℝ → ℝ × ℝ} {p_star : ℝ × ℝ} {T r : ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T)) (h0 : ‖x 0 - p_star‖ < r)
    (ht : ∃ t ∈ Icc 0 T, r ≤ ‖x t - p_star‖) :
    ∃ T₁ ∈ Icc 0 T, 0 < T₁ ∧ r ≤ ‖x T₁ - p_star‖ ∧ ∀ s ∈ Icc 0 T₁, ‖x s - p_star‖ ≤ r := by
  let Sset : Set ℝ := {s ∈ Icc 0 T | r ≤ ‖x s - p_star‖}
  have hS_cl : IsClosed Sset :=
    ((hx_cont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t, ht_mem, ht_ge⟩ := ht
  let T₁ : ℝ := sInf Sset
  have hT₁_mem : T₁ ∈ Sset := hS_cl.csInf_mem ⟨t, ht_mem, ht_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁_mem.1.1 fun h ↦ by linarith [h ▸ hT₁_mem.2]
  have hlt : ∀ s ∈ Ico 0 T₁, ‖x s - p_star‖ < r := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hT₁_mem.1.2⟩, hge⟩)
  have hle : ‖x T₁ - p_star‖ ≤ r := by
    have hcont : ContinuousWithinAt (fun s ↦ ‖x s - p_star‖) (Ico 0 T₁) T₁ :=
      ((hx_cont.sub continuousOn_const).norm T₁ hT₁_mem.1).mono
        fun s hs ↦ ⟨hs.1, hs.2.le.trans hT₁_mem.1.2⟩
    have hne : (𝓝[Ico 0 T₁] T₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT₁_pos]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  exact ⟨T₁, hT₁_mem.1, hT₁_pos, hT₁_mem.2, fun s hs ↦
    hs.2.eq_or_lt.elim (fun h ↦ h ▸ hle) (fun hlt_s ↦ (hlt s ⟨hs.1, hlt_s⟩).le)⟩

private lemma switched_lyapunovStable_of_local_ball {Rnat Rint Inat Iint ρ : ℝ}
    {p_star : ℝ × ℝ} {r_star R_mode ε₀ : ℝ}
    (hmode : R_mode = Rnat - (Rnat - Rint) * r_star)
    (hstab_ode : ODE.IsLocallyAsymptoticallyStable (normSIRField R_mode ρ) p_star)
    (hconst_r : ∀ x : ℝ → ℝ × ℝ, ∀ T ≥ 0, (∀ t ∈ Icc 0 T, ‖x t - p_star‖ < ε₀) →
      ∀ t ∈ Icc 0 T, relayOp (Inat, Iint) r_star (fun s ↦ (x s).1) t = r_star)
    (heq_sw : IsSwitchedEquilibrium Rnat Rint Inat Iint ρ p_star r_star) (hε₀ : 0 < ε₀) :
    IsSwitchedLyapunovStable Rnat Rint Inat Iint ρ p_star r_star := by
  refine ⟨heq_sw, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (ε₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hε₀)
  obtain ⟨δ, hδ, hode_stab⟩ := hstab_ode.1.2 ε' hε'
  refine ⟨min δ (ε' / 2), lt_min hδ (half_pos hε'), fun T _ x hx hinit t ht ↦ ?_⟩
  by_contra hnot
  obtain ⟨T₁, hT₁_mem, _, hT₁_ge, hT₁_le⟩ := exists_first_exit_norm_ge
    (fun s hs ↦ (hx.2.2.2.2 s hs).continuousWithinAt)
    ((hinit.trans_le (min_le_right _ _)).trans (half_lt_self hε'))
    ⟨t, ht, le_trans (min_le_left _ _) (not_lt.mp hnot)⟩
  have hx_ode : ODE.IsLocalForwardODESol (normSIRField R_mode ρ) univ (x 0) T₁ x :=
    ⟨hT₁_mem.1, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      have hsub : Icc 0 T₁ ⊆ Icc 0 T := Icc_subset_Icc_right hT₁_mem.2
      have hderiv := (hx.2.2.2.2 s (hsub hs)).mono hsub
      rwa [switchedRelayR0_def, hconst_r x T₁ hT₁_mem.1 (fun r hr ↦ (hT₁_le r hr).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hε₀))) s hs, ← hmode] at hderiv⟩
  exact not_lt_of_ge hT₁_ge
    (hode_stab T₁ hT₁_mem.1 x hx_ode (hinit.trans_le (min_le_left _ _)) T₁ ⟨hT₁_mem.1, le_rfl⟩)

private lemma switched_locallyAsymptoticallyStable_of_local_ball {Rnat Rint Inat Iint ρ : ℝ}
    {p_star : ℝ × ℝ} {r_star R_mode ε₀ : ℝ}
    (hmode : R_mode = Rnat - (Rnat - Rint) * r_star)
    (hstab_ode : ODE.IsLocallyAsymptoticallyStable (normSIRField R_mode ρ) p_star)
    (hconst_r : ∀ x : ℝ → ℝ × ℝ, ∀ T ≥ 0, (∀ t ∈ Icc 0 T, ‖x t - p_star‖ < ε₀) →
      ∀ t ∈ Icc 0 T, relayOp (Inat, Iint) r_star (fun s ↦ (x s).1) t = r_star)
    (heq_sw : IsSwitchedEquilibrium Rnat Rint Inat Iint ρ p_star r_star) (hε₀ : 0 < ε₀) :
    IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ p_star r_star := by
  have hlyap := switched_lyapunovStable_of_local_ball hmode hstab_ode hconst_r heq_sw hε₀
  obtain ⟨δ_att, hδ_att, hattr⟩ := hstab_ode.2
  obtain ⟨δ_stab, hδ_stab, hstab_sw⟩ := hlyap.2 (ε₀ / 2) (half_pos hε₀)
  refine ⟨hlyap, min δ_att δ_stab, lt_min hδ_att hδ_stab, fun x hx hinit ↦ ?_⟩
  have hball : ∀ t ≥ (0 : ℝ), ‖x t - p_star‖ < ε₀ := fun t ht ↦
    (hstab_sw t ht x (hx.restrict_Icc ht) (hinit.trans_le (min_le_right _ _))
      t ⟨ht, le_rfl⟩).trans (half_lt_self hε₀)
  have hx_ode : ODE.IsGlobalForwardODESol (normSIRField R_mode ρ) univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      have hderiv := hx.2.2.2 t ht
      rwa [switchedRelayR0_def,
        hconst_r x t ht (fun s hs ↦ hball s hs.1) t ⟨ht, le_rfl⟩, ← hmode] at hderiv⟩
  exact hattr x hx_ode (hinit.trans_le (min_le_left _ _))

/-- Classification of infection-free (`p.1 = 0`) equilibria of the switched system: `(0, 1)` with
`r₀ = 0` is the unique equilibrium on `I = 0`. -/
theorem infectionFreeEq_isSwitchedEquilibrium_iff {Rnat Rint Inat Iint ρ : ℝ}
    (hInat : 0 < Inat) (hIint : 0 < Iint) (hρ : 0 < ρ) {p : ℝ × ℝ} {r₀ : ℝ} (hp1 : p.1 = 0) :
    IsSwitchedEquilibrium Rnat Rint Inat Iint ρ p r₀ ↔ p = infectionFreeEq ∧ r₀ = 0 := by
  rw [isSwitchedEquilibrium_iff]
  refine ⟨fun ⟨_, hc, hz⟩ ↦ ?_, ?_⟩
  · have hr₀ : r₀ = 0 := hc.eq_zero_or_one.elim id
      (fun h ↦ False.elim (one_ne_zero (h ▸ hc.eq_zero_of_le (hp1 ▸ hInat.le))))
    subst hr₀
    have hp2 : p.2 = 1 := by
      have h2 := congrArg Prod.snd hz
      simp only [normSIRField_apply, hp1, mul_zero, sub_zero, zero_sub, Prod.snd_zero] at h2
      nlinarith
    exact ⟨Prod.ext hp1 hp2, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨infectionFreeEq_mem_sirSimplex,
      isCompatibleRelayInit_zero_iff.mpr (by simpa using hIint), by simp⟩

/-- Saddle instability of the infection-free equilibrium `(infectionFreeEq, 0)` of the switched
system when `1 < Rnat`, `0 < ρ ≤ 1`, and `0 < Iint`. -/
theorem not_isSwitchedLyapunovStable_infectionFreeEq {Rnat Rint Inat Iint ρ : ℝ}
    (hIint : 0 < Iint) (hRnat : 1 < Rnat) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ¬ IsSwitchedLyapunovStable Rnat Rint Inat Iint ρ infectionFreeEq 0 := by
  intro hstab
  let ε₀ : ℝ := min (Iint / 2) ((Rnat - 1) / (4 * Rnat))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hIint) (div_pos (by linarith) (by linarith))
  have hε₀_half : ε₀ < 1 / 2 := by
    have h1 : (Rnat - 1) / (4 * Rnat) < 1 / 4 :=
      (div_lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * Rnat) (by norm_num)).mpr (by linarith)
    exact (min_le_right _ _).trans_lt (h1.trans (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := hstab.2 ε₀ hε₀_pos
  let ι : ℝ := min (δ / 2) (ε₀ / 2)
  have hι_pos : 0 < ι := lt_min (half_pos hδ) (half_pos hε₀_pos)
  have hι_lt_eps : ι < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)
  obtain ⟨x, hx, _⟩ := existsUnique_globalForwardODESol_normSIRField_sirSimplex
    (by linarith : 0 ≤ Rnat) hρ.le hρ1
    (⟨hι_pos.le, by linarith [hι_lt_eps, hε₀_half], by linarith⟩ : (ι, 1 - ι) ∈ sirSimplex)
  have hnorm0 : ‖x 0 - infectionFreeEq‖ = ι := by
    rw [hx.apply_zero]; change max |ι - 0| |(1 - ι) - 1| = ι
    rw [show (1 - ι) - 1 = -ι by ring, sub_zero, abs_neg, abs_of_pos hι_pos, max_self]
  have hx_init : ‖x 0 - infectionFreeEq‖ < δ :=
    hnorm0.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hI_le_norm : ∀ t ≥ (0 : ℝ), (x t).1 ≤ ‖x t - infectionFreeEq‖ := fun t ht ↦
    (by rw [sub_zero, abs_of_nonneg (hx.mem_domain ht).1] : (x t).1 = |(x t).1 - 0|).trans_le
      (le_max_left _ _)
  have hex_exit : ∃ T ≥ (0 : ℝ), ε₀ ≤ ‖x T - infectionFreeEq‖ := by
    by_contra hall; push Not at hall
    let c : ℝ := 3 * (Rnat - 1) / 4
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hI_ge : ∀ t ≥ (0 : ℝ), ι * Real.exp (c * t) ≤ (x t).1 := fun t ht ↦ by
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun s ↦ -(x s).1) (V' := fun s ↦ -(Rnat * (x s).2 * (x s).1 - (x s).1))
        (a := 0) (lam := -c) (continuous_fst.comp_continuousOn hx.continuousOn).neg
        (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt_Ici hs)).neg.congr_deriv (by simp))
        (fun s hs ↦ by
          have hS_bd := lt_of_le_of_lt (le_max_right |(x s).1 - 0| |(x s).2 - 1|) (hall s hs)
          have hR_lo : Rnat * (1 - ε₀) < Rnat * (x s).2 :=
            mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hS_bd).1]) (by linarith)
          have hRε : Rnat * ε₀ ≤ (Rnat - 1) / 4 :=
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq
              (by field_simp [show Rnat ≠ 0 by linarith])
          have hrate : c ≤ Rnat * (x s).2 - 1 := by dsimp [c]; linarith
          nlinarith [(hx.mem_domain hs).1]) ht
      rw [hx.apply_zero, neg_neg, sub_zero] at hgr; change -(x t).1 ≤ -ι * Real.exp (c * t) at hgr
      linarith
    let T : ℝ := max 0 ((Real.log (ε₀ / ι) + 1) / c)
    have hT0 : 0 ≤ T := le_max_left _ _
    have hcT : Real.log (ε₀ / ι) < c * T := by
      have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 ((Real.log (ε₀ / ι) + 1) / c)) hc_pos.le
      rw [mul_div_cancel₀ _ hc_pos.ne'] at h2; linarith
    have hexp : ε₀ < ι * Real.exp (c * T) := (div_lt_iff₀' hι_pos).mp
      (by simpa only [Real.exp_log (div_pos hε₀_pos hι_pos)] using Real.exp_lt_exp.mpr hcT)
    linarith [hI_ge T hT0, hI_le_norm T hT0, hall T hT0]
  obtain ⟨T, hT_nn, hT_ge⟩ := hex_exit
  obtain ⟨T₁, hT₁_mem, _, hT₁_ge, hT₁_le⟩ := exists_first_exit_norm_ge
    (hx.continuousOn.mono Icc_subset_Ici_self) (hnorm0 ▸ hι_lt_eps) ⟨T, ⟨hT_nn, le_rfl⟩, hT_ge⟩
  have hI_lt : ∀ s ∈ Icc 0 T₁, (x s).1 < Iint := fun s hs ↦ by
    linarith [hI_le_norm s hs.1, hT₁_le s hs, min_le_left (Iint / 2) ((Rnat - 1) / (4 * Rnat))]
  have hx_sw : IsSwitchedLocalSol Rnat Rint Inat Iint ρ (x 0) 0 T₁ x :=
    ⟨hT₁_mem.1, isCompatibleRelayInit_zero_iff.mpr (hI_lt 0 ⟨le_rfl, hT₁_mem.1⟩), rfl,
      fun s hs ↦ hx.mem_domain hs.1, fun s hs ↦ by
      have hsub : Icc 0 T₁ ⊆ Ici 0 := Icc_subset_Ici_self
      have hderiv := (hx.hasDerivWithinAt hs.1).mono hsub
      rwa [switchedRelayR0_def, relayOp_eq_zero_of_forall_lt (fun τ hτ ↦ hI_lt τ
        ⟨hτ.1, hτ.2.trans hs.2⟩), mul_zero, sub_zero]⟩
  exact not_lt_of_ge hT₁_ge (hball T₁ hT₁_mem.1 x hx_sw hx_init T₁ ⟨hT₁_mem.1, le_rfl⟩)

private lemma normSIRField_eq_zero_of_fst_pos {R ρ : ℝ} {p : ℝ × ℝ}
    (hR : R ≠ 0) (hp1 : 0 < p.1) (hz : normSIRField R ρ p = 0) : p = endemicEq R ρ := by
  have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.snd hz
  simp only [normSIRField_apply, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hp2 : p.2 = 1 / R := by
    have : R * p.2 - 1 = 0 := mul_right_cancel₀ hp1.ne' (by linarith)
    field_simp [hR]; linarith
  have hp1_eq : p.1 = (1 - 1 / R) * ρ := by rw [hp2] at h2; field_simp [hR] at h2 ⊢; linarith
  exact Prod.ext hp1_eq hp2

/-- Exact characterization of endemic (`0 < p.1`) equilibria `(p, r₀)` of the two-threshold
switched system when `1 < Rint < Rnat` and `0 < ρ ≤ 1`. -/
theorem isSwitchedEndemicEquilibrium_iff {Rnat Rint Inat Iint ρ : ℝ}
    (hRint : 1 < Rint) (hR_ord : Rint < Rnat) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {p : ℝ × ℝ} {r₀ : ℝ} :
    IsSwitchedEndemicEquilibrium Rnat Rint Inat Iint ρ p r₀ ↔
      (p = endemicEq Rnat ρ ∧ r₀ = 0 ∧ (endemicEq Rnat ρ).1 < Iint) ∨
      (p = endemicEq Rint ρ ∧ r₀ = 1 ∧ Inat < (endemicEq Rint ρ).1) := by
  rw [IsSwitchedEndemicEquilibrium, isSwitchedEquilibrium_iff]
  have hRnat : 1 < Rnat := hRint.trans hR_ord
  refine ⟨fun ⟨⟨_, hc, hz⟩, hp1⟩ ↦ ?_, ?_⟩
  · rcases hc.eq_zero_or_one with rfl | rfl
    · have hp := normSIRField_eq_zero_of_fst_pos (R := Rnat) (ρ := ρ) (by linarith) hp1
        (by simpa using hz)
      exact Or.inl ⟨hp, rfl, hp ▸ isCompatibleRelayInit_zero_iff.mp hc⟩
    · have hp := normSIRField_eq_zero_of_fst_pos (R := Rint) (ρ := ρ) (by linarith) hp1
        (by simpa using hz)
      exact Or.inr ⟨hp, rfl, hp ▸ isCompatibleRelayInit_one_iff.mp hc⟩
  · rintro (⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hgt⟩)
    · exact ⟨⟨endemicEq_mem_sirSimplex hRnat.le hρ.le hρ1, isCompatibleRelayInit_zero_iff.mpr hlt,
        by simpa using normSIRField_endemicEq (ρ := ρ) (by linarith)⟩,
        (endemicEq_mem_openPosQuadrant hRnat hρ).1⟩
    · exact ⟨⟨endemicEq_mem_sirSimplex hRint.le hρ.le hρ1, isCompatibleRelayInit_one_iff.mpr hgt,
        by simpa using normSIRField_endemicEq (ρ := ρ) (by linarith)⟩,
        (endemicEq_mem_openPosQuadrant hRint hρ).1⟩

/-- Local asymptotic stability of `(endemicEq Rnat ρ, 0)` when `(endemicEq Rnat ρ).1 < Iint`. -/
theorem endemicEq_nat_isSwitchedLocallyAsymptoticallyStable {Rnat Rint Inat Iint ρ : ℝ}
    (hRnat : 1 < Rnat) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hlt : (endemicEq Rnat ρ).1 < Iint) :
    IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rnat ρ) 0 :=
  switched_locallyAsymptoticallyStable_of_local_ball (R_mode := Rnat)
    (ε₀ := Iint - (endemicEq Rnat ρ).1) (by ring)
    (endemicEq_isLocallyAsymptoticallyStable_of_one_lt hRnat hρ)
    (fun x T _ hball t ht ↦ relayOp_eq_zero_of_forall_lt fun τ hτ ↦ by
      linarith [(abs_lt.mp ((le_max_left _ _ : |(x τ).1 - (endemicEq Rnat ρ).1| ≤
        ‖x τ - endemicEq Rnat ρ‖).trans_lt (hball τ ⟨hτ.1, hτ.2.trans ht.2⟩))).2])
    (isSwitchedEquilibrium_iff.mpr ⟨endemicEq_mem_sirSimplex hRnat.le hρ.le hρ1,
      isCompatibleRelayInit_zero_iff.mpr hlt,
      by simpa using normSIRField_endemicEq (ρ := ρ) (by linarith)⟩) (sub_pos.mpr hlt)

/-- Local asymptotic stability of `(endemicEq Rint ρ, 1)` when `Inat < (endemicEq Rint ρ).1`. -/
theorem endemicEq_int_isSwitchedLocallyAsymptoticallyStable {Rnat Rint Inat Iint ρ : ℝ}
    (hRint : 1 < Rint) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hgt : Inat < (endemicEq Rint ρ).1) :
    IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rint ρ) 1 :=
  switched_locallyAsymptoticallyStable_of_local_ball (R_mode := Rint)
    (ε₀ := (endemicEq Rint ρ).1 - Inat) (by ring)
    (endemicEq_isLocallyAsymptoticallyStable_of_one_lt hRint hρ)
    (fun x T _ hball t ht ↦ relayOp_eq_one_of_forall_gt fun τ hτ ↦ by
      linarith [(abs_lt.mp ((le_max_left _ _ : |(x τ).1 - (endemicEq Rint ρ).1| ≤
        ‖x τ - endemicEq Rint ρ‖).trans_lt (hball τ ⟨hτ.1, hτ.2.trans ht.2⟩))).1])
    (isSwitchedEquilibrium_iff.mpr ⟨endemicEq_mem_sirSimplex hRint.le hρ.le hρ1,
      isCompatibleRelayInit_one_iff.mpr hgt,
      by simpa using normSIRField_endemicEq (ρ := ρ) (by linarith)⟩) (sub_pos.mpr hgt)

/-- Equilibrium classification and local asymptotic stability for the two-threshold switched SIR
system across the four threshold-placement regimes (`1 < Rint < Rnat`, `0 < ρ ≤ 1`,
`Inat < Iint`). -/
theorem proposition_one {Rnat Rint Inat Iint ρ : ℝ}
    (hRint : 1 < Rint) (hR_ord : Rint < Rnat) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ((endemicEq Rint ρ).1 < Inat → Iint < (endemicEq Rnat ρ).1 →
      ∀ p r₀, ¬ IsSwitchedEndemicEquilibrium Rnat Rint Inat Iint ρ p r₀) ∧
    ((endemicEq Rint ρ).1 < Inat → (endemicEq Rnat ρ).1 < Iint →
      (∀ p r₀, IsSwitchedEndemicEquilibrium Rnat Rint Inat Iint ρ p r₀ ↔
        p = endemicEq Rnat ρ ∧ r₀ = 0) ∧
      IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rnat ρ) 0) ∧
    (Inat < (endemicEq Rint ρ).1 → Iint < (endemicEq Rnat ρ).1 →
      (∀ p r₀, IsSwitchedEndemicEquilibrium Rnat Rint Inat Iint ρ p r₀ ↔
        p = endemicEq Rint ρ ∧ r₀ = 1) ∧
      IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rint ρ) 1) ∧
    (Inat < (endemicEq Rint ρ).1 → (endemicEq Rnat ρ).1 < Iint →
      (∀ p r₀, IsSwitchedEndemicEquilibrium Rnat Rint Inat Iint ρ p r₀ ↔
        (p = endemicEq Rnat ρ ∧ r₀ = 0) ∨ (p = endemicEq Rint ρ ∧ r₀ = 1)) ∧
      IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rnat ρ) 0 ∧
      IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rint ρ) 1) := by
  have hRnat : 1 < Rnat := hRint.trans hR_ord
  have heq := fun p r₀ ↦ isSwitchedEndemicEquilibrium_iff
    (Inat := Inat) (Iint := Iint) hRint hR_ord hρ hρ1 (p := p) (r₀ := r₀)
  refine ⟨fun h1 h2 p r₀ h ↦ by
      rw [heq] at h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> linarith,
    fun h1 h2 ↦ ⟨fun p r₀ ↦ by
      rw [heq]; exact ⟨fun c ↦ c.elim (fun ⟨h, r, _⟩ ↦ ⟨h, r⟩) (fun ⟨_, _, _⟩ ↦ by linarith),
        fun ⟨h, r⟩ ↦ Or.inl ⟨h, r, h2⟩⟩,
      endemicEq_nat_isSwitchedLocallyAsymptoticallyStable hRnat hρ hρ1 h2⟩,
    fun h1 h2 ↦ ⟨fun p r₀ ↦ by
      rw [heq]; exact ⟨fun c ↦ c.elim (fun ⟨_, _, _⟩ ↦ by linarith) (fun ⟨h, r, _⟩ ↦ ⟨h, r⟩),
        fun ⟨h, r⟩ ↦ Or.inr ⟨h, r, h1⟩⟩,
      endemicEq_int_isSwitchedLocallyAsymptoticallyStable hRint hρ hρ1 h1⟩,
    fun h1 h2 ↦ ⟨fun p r₀ ↦ by
      rw [heq]; exact ⟨fun c ↦ c.elim (fun ⟨h, r, _⟩ ↦ Or.inl ⟨h, r⟩)
        (fun ⟨h, r, _⟩ ↦ Or.inr ⟨h, r⟩),
        fun c ↦ c.elim (fun ⟨h, r⟩ ↦ Or.inl ⟨h, r, h2⟩) (fun ⟨h, r⟩ ↦ Or.inr ⟨h, r, h1⟩)⟩,
      endemicEq_nat_isSwitchedLocallyAsymptoticallyStable hRnat hρ hρ1 h2,
      endemicEq_int_isSwitchedLocallyAsymptoticallyStable hRint hρ hρ1 h1⟩⟩

/-- Bistable endemic comparison: for `1 < Rint < Rnat` and `0 < ρ < 1`, `endemicEq Rint ρ` has
strictly higher susceptible density and strictly lower infected and recovered densities than
`endemicEq Rnat ρ`. -/
theorem bistable_endemic_comparison {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR_ord : Rint < Rnat) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (endemicEq Rnat ρ).2 < (endemicEq Rint ρ).2 ∧
    (endemicEq Rint ρ).1 < (endemicEq Rnat ρ).1 ∧
    recoveredDensity (endemicEq Rint ρ) < recoveredDensity (endemicEq Rnat ρ) :=
  let hinv : 1 / Rnat < 1 / Rint := one_div_lt_one_div_of_lt (by linarith) hR_ord
  ⟨hinv, by simp only [endemicEq_fst]; exact mul_lt_mul_of_pos_right (by linarith) hρ,
    by rw [recoveredDensity_endemicEq, recoveredDensity_endemicEq]
       exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hρ1)⟩

/-- Concrete intended-domain witness for the paper's benchmark parameters `ρ = 0.05`,
`Rnat = 2.38`, `Rint = 1.38`, `Inat = 0.01`, and `Iint = 0.04`, verifying the focus condition for
both modes, bistable coexistence, and saddle instability of `(0, 1)`. -/
theorem paper_benchmark_params_witness :
    let ρ : ℝ := 1 / 20
    let Rnat : ℝ := 119 / 50
    let Rint : ℝ := 69 / 50
    let Inat : ℝ := 1 / 100
    let Iint : ℝ := 1 / 25
    ρ * Rnat ^ 2 < 4 * (Rnat - 1) ∧ ρ * Rint ^ 2 < 4 * (Rint - 1) ∧
    ¬ IsSwitchedLyapunovStable Rnat Rint Inat Iint ρ infectionFreeEq 0 ∧
    IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rnat ρ) 0 ∧
    IsSwitchedLocallyAsymptoticallyStable Rnat Rint Inat Iint ρ (endemicEq Rint ρ) 1 := by
  intro ρ Rnat Rint Inat Iint
  have hp4 := (proposition_one (Rnat := Rnat) (Rint := Rint) (Inat := Inat) (Iint := Iint) (ρ := ρ)
    (by dsimp [Rint]; norm_num) (by dsimp [Rint, Rnat]; norm_num) (by dsimp [ρ]; norm_num)
    (by dsimp [ρ]; norm_num)).2.2.2
    (by dsimp [Inat, Rint, ρ]; simp; norm_num) (by dsimp [Iint, Rnat, ρ]; simp; norm_num)
  exact ⟨by dsimp [ρ, Rnat]; norm_num, by dsimp [ρ, Rint]; norm_num,
    not_isSwitchedLyapunovStable_infectionFreeEq (by dsimp [Iint]; norm_num)
      (by dsimp [Rnat]; norm_num) (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num),
    hp4.2.1, hp4.2.2⟩

/-- Explicit counterexample to the literal `R₀ < 1` condition printed on line 169 of
`Paper_copy.tex`: for `R₀ = 1 / 2` and `ρ = 1 / 2`, `(0, 1)` is locally and globally asymptotically
stable (not a saddle) and `endemicEq R₀ ρ = (-1 / 2, 2)` lies outside `closedPosQuadrant`. -/
theorem exists_counterexample_r0_lt_one_saddle_typo :
    ∃ R₀ ρ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      ODE.IsGloballyAsymptoticallyStableIn (normSIRField R₀ ρ) closedPosQuadrant infectionFreeEq ∧
      endemicEq R₀ ρ ∉ closedPosQuadrant :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    infectionFreeEq_isGloballyAsymptoticallyStableIn_closedPosQuadrant (by norm_num) (by norm_num)
      (by norm_num),
    by simp [endemicEq, closedPosQuadrant]⟩

end RelayAndSwitchedSystem

end Papers.arxiv_2103_07989

end
