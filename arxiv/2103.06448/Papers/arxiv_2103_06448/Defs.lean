module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Ho Tsai, "Prescribing Oscillation
   Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
   Average Integral", arXiv:2103.06448 (v1), https://arxiv.org/abs/2103.06448. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HeatStabilization

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Initial Data, Origin Ball Averages, Stabilization, and Oscillation Functionals

This module formalizes the foundational definitions, Cauchy heat potential properties,
stabilization theorems, radial integral and differential identities, oscillation functionals, and
introductory examples of `arXiv:2103.06448v1` (Section 1 together with the radial preservation,
spatial oscillation invariance, slow-oscillation, and radial ordinary differential equation
identities from Section 2), stated on a finite-dimensional real inner product space `E` under
standard Lean axioms:

* **Core definitions and regularity**:
  `originBallAverage` ($H(\tau)$ on $[0, \infty)$ extended continuously by $H(0) = \varphi(0)$),
  `radialInitialData` ($\varphi(x) = \varphi_0(\|x\|)$), `HasSlowOscillation`
  ($f'(\tau) = O(1/\tau)$ as $\tau \to \infty$), and the six asymptotic oscillation functionals
  `oscP`, `oscQ`, `oscAlpha`, `oscBeta`, `oscR`, and `oscS`.
* **Cauchy problem and stabilization theory**:
  Gauss–Weierstrass convolution representation, classical heat equation satisfaction, joint
  space-time continuity, initial trace, and $L^\infty$ maximum principle for continuous bounded
  initial data; pointwise and uniform stabilization equivalences (`thm_K`, `thm_K_origin`,
  `thm_K_uniform`, `rmk0_shift`, `rmk0_shift_uniform`); spatial gradient decay and compact uniform
  propagation (`grad_est`, `tendstoUniformlyOn_compact_of_tendsto_zero`).
* **Fubini representation, radial identities, slow oscillation, and 1D cosine example**:
  Fubini representation of $u(0, t)$ in terms of $H$ (`fubini_originBallAverage_eq`), the
  four-value and six-value oscillation inequality chains (`oscillation_four_chain`,
  `oscillation_strict_comparison`, `oscillation_six_chain`), radial symmetry preservation, spatial
  invariance of oscillation, slow oscillation of $H(\tau)$ and $u(0, t)$, the radial ordinary
  differential equation and its reconstruction on $[0, \infty)$, and the one-dimensional radial
  cosine example showing that $u(0, t) \to 0$ does not imply stabilization of $\varphi_0$.

## Main declarations

* `Papers.«arxiv-2103.06448».originBallAverage`, `Papers.«arxiv-2103.06448».radialInitialData`,
  `Papers.«arxiv-2103.06448».HasSlowOscillation`: origin ball-average profile $H(\tau)$, radial
  initial-data lift $\varphi_0(\|x\|)$, and slow-oscillation predicate $f'(\tau) = O(1/\tau)$.
* `Papers.«arxiv-2103.06448».oscP`, `Papers.«arxiv-2103.06448».oscQ`,
  `Papers.«arxiv-2103.06448».oscAlpha`, `Papers.«arxiv-2103.06448».oscBeta`,
  `Papers.«arxiv-2103.06448».oscR`, `Papers.«arxiv-2103.06448».oscS`: the six asymptotic
  `Filter.liminf` / `Filter.limsup` oscillation functionals.
* `Papers.«arxiv-2103.06448».thm_K`, `Papers.«arxiv-2103.06448».thm_K_origin`,
  `Papers.«arxiv-2103.06448».thm_K_uniform`, `Papers.«arxiv-2103.06448».rmk0_shift`,
  `Papers.«arxiv-2103.06448».rmk0_shift_uniform`: pointwise and uniform stabilization criteria on
  $C^0(E) \cap L^\infty(E)$.
* `Papers.«arxiv-2103.06448».grad_est`,
  `Papers.«arxiv-2103.06448».tendstoUniformlyOn_compact_of_tendsto_zero`,
  `Papers.«arxiv-2103.06448».fubini_originBallAverage_eq`,
  `Papers.«arxiv-2103.06448».oscillation_four_chain`,
  `Papers.«arxiv-2103.06448».oscillation_strict_comparison`,
  `Papers.«arxiv-2103.06448».oscillation_six_chain`: gradient estimate, compact uniform
  stabilization, Fubini representation, and four- and six-value oscillation chains.
* `Papers.«arxiv-2103.06448».hasDerivAt_originBallAverage_radial`,
  `Papers.«arxiv-2103.06448».originBallAverage_radial_eq_of_ode`,
  `Papers.«arxiv-2103.06448».hasSlowOscillation_originBallAverage`,
  `Papers.«arxiv-2103.06448».hasSlowOscillation_heatCauchyPotential`,
  `Papers.«arxiv-2103.06448».heatCauchyPotential_radial_cos_oneDim`: radial differential equation
  and reconstruction, slow oscillation of $H$ and $u(0, \cdot)$, and 1D radial cosine example.

## Source correspondence

* `arXiv:2103.06448v1`, Section 1 (lines 97–324) and Section 2 remarks/identities:
  * Eqs. (1)–(2) (lines 101–140):
    `heatCauchyPotential_eq_convolution_of_memLp`, `heatCauchyPotential_eq_gaussIntegral`,
    `hasDerivAt_heatCauchyPotential_laplacian`, `continuous_uncurry_heatCauchyPotential`,
    `heatCauchyPotential_zero_apply`, `abs_heatCauchyPotential_le_of_abs_le`.
  * Eq. (3) (lines 142–158): `originBallAverage`, `originBallAverage_const`,
    `continuousOn_originBallAverage`, `memLp_originBallAverage_top`,
    `exists_abs_originBallAverage_le`, `oscP_eq_of_eqOn_Ici`, `oscQ_eq_of_eqOn_Ici`.
  * Theorem 1, Eqs. (4)–(6) (lines 163–188):
    `thm_K`, `thm_K_origin`, `thm_K_origin_originBallAverage`, `thm_K_uniform`.
  * Remark 2 (lines 190–193): `rmk0_shift`, `rmk0_shift_ballAverage`,
    `rmk0_shift_uniform`.
  * Remark 4, Eq. (7) (lines 202–216): `grad_est`,
    `tendstoUniformlyOn_compact_of_tendsto_zero`, `tendsto_pointwise_of_tendsto_zero`.
  * Eqs. (8)–(9) (lines 218–239):
    `fubini_originBallAverage_eq`, `oscillation_four_chain`, `oscAlpha_eq_oscBeta_iff`,
    `oscAlpha_lt_oscBeta_iff`, `not_exists_tendsto_originBallAverage_iff`,
    `oscillation_strict_comparison`.
  * Radial data, 1D cosine witness, and Eqs. (10)–(12) (lines 241–293):
    `radialInitialData`, `continuous_radialInitialData`,
    `memLp_radialInitialData_top`, `heatCauchyPotential_radialInitialData_zero_eq`,
    `originBallAverage_radialInitialData_eq`,
    `originBallAverage_radialInitialData_eq_setIntegral_Ioo`, `oscillation_six_chain`,
    `tendsto_heatCauchyPotential_radial_of_tendsto`, `heatCauchyPotential_const`,
    `oscillation_const`, `oscR_const`, `oscS_const`, `heatCauchyPotential_radial_cos_oneDim`,
    `originBallAverage_radial_cos_oneDim`, `tendsto_heatCauchyPotential_radial_cos_oneDim`,
    `oscR_cos`, `oscS_cos`.
  * Remark 7 (lines 394–399):
    `heatCauchyPotential_radialInitialData_of_norm_eq`.
  * Eqs. (21)–(22) (lines 503–525):
    `hasDerivAt_originBallAverage_radial`, `deriv_originBallAverage_radial`,
    `originBallAverage_radial_eq_of_ode`.
  * Remark 13, Eq. (40) (lines 777–791): `liminf_heatCauchyPotential_eq_oscAlpha`,
    `limsup_heatCauchyPotential_eq_oscBeta`, `spatial_oscillation_invariance`.
  * Remark 14, Eq. (41) (lines 793–807): `HasSlowOscillation`,
    `hasSlowOscillation_originBallAverage`, `hasSlowOscillation_heatCauchyPotential`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped Convolution ENNReal Gradient Topology

/-! ### Radial initial data, slow oscillation, and half-line oscillation functionals -/

section RadialAndRealDefs

/-- Radial initial datum on `E` associated to a one-variable profile `φ₀ : ℝ → ℝ`, given by
`x ↦ φ₀ ‖x‖`. -/
def radialInitialData (E : Type*) [Norm E] (φ₀ : ℝ → ℝ) (x : E) : ℝ := φ₀ ‖x‖

theorem radialInitialData_def (E : Type*) [Norm E] (φ₀ : ℝ → ℝ) :
    radialInitialData E φ₀ = fun x ↦ φ₀ ‖x‖ := by rfl

@[simp, grind =]
theorem radialInitialData_apply (E : Type*) [Norm E] (φ₀ : ℝ → ℝ) (x : E) :
    radialInitialData E φ₀ x = φ₀ ‖x‖ := by rfl

/-- At the origin of a seminormed group `E`, `radialInitialData E φ₀ 0 = φ₀ 0`. -/
@[grind =]
theorem radialInitialData_zero (E : Type*) [SeminormedAddCommGroup E] (φ₀ : ℝ → ℝ) :
    radialInitialData E φ₀ 0 = φ₀ 0 := by simp

/-- If `φ₀ : ℝ → ℝ` is continuous on `[0, ∞)`, then its radial lift `radialInitialData E φ₀` is
continuous on `E`. -/
theorem continuous_radialInitialData {E : Type*} [SeminormedAddCommGroup E] {φ₀ : ℝ → ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Ici 0)) :
    Continuous (radialInitialData E φ₀) := by
  rw [radialInitialData_def]
  exact hφ₀.comp_continuous continuous_norm fun x ↦ norm_nonneg x

/-- If `φ₀ : ℝ → ℝ` is continuous on `[0, ∞)` and belongs to `L^∞([0, ∞))`, then its radial lift
`radialInitialData E φ₀` is uniformly bounded on `E`. -/
theorem exists_abs_radialInitialData_le {E : Type*} [SeminormedAddCommGroup E] {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_bdd : MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0))) :
    ∃ M ≥ 0, ∀ x : E, |radialInitialData E φ₀ x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_Ici_iff_exists_abs_le hφ₀_cont).mp hφ₀_bdd
  exact ⟨M, hM0, fun x ↦ by rw [radialInitialData_apply]; exact hM ‖x‖ (norm_nonneg x)⟩

/-- Slow-oscillation condition at infinity for a profile `f : ℝ → ℝ`: `f` is eventually
differentiable as `τ → ∞` with `|f'(τ)| ≤ C / τ` for some constant `C ≥ 0`. -/
def HasSlowOscillation (f : ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ᶠ τ in Filter.atTop, DifferentiableAt ℝ f τ ∧ |deriv f τ| ≤ C / τ

theorem hasSlowOscillation_def :
    HasSlowOscillation = fun f : ℝ → ℝ ↦
      ∃ C ≥ 0, ∀ᶠ τ in Filter.atTop, DifferentiableAt ℝ f τ ∧ |deriv f τ| ≤ C / τ := by rfl

@[simp, grind =]
theorem hasSlowOscillation_iff {f : ℝ → ℝ} :
    HasSlowOscillation f ↔
      ∃ C ≥ 0, ∀ᶠ τ in Filter.atTop, DifferentiableAt ℝ f τ ∧ |deriv f τ| ≤ C / τ := by rfl

/-- Lower asymptotic oscillation `r = liminf_{τ → ∞} φ₀(τ)` of a radial profile `φ₀ : ℝ → ℝ`. -/
def oscR (φ₀ : ℝ → ℝ) : ℝ := Filter.liminf φ₀ Filter.atTop

theorem oscR_def : oscR = fun φ₀ : ℝ → ℝ ↦ Filter.liminf φ₀ Filter.atTop := by rfl

@[simp, grind =]
theorem oscR_apply (φ₀ : ℝ → ℝ) : oscR φ₀ = Filter.liminf φ₀ Filter.atTop := by rfl

/-- Upper asymptotic oscillation `s = limsup_{τ → ∞} φ₀(τ)` of a radial profile `φ₀ : ℝ → ℝ`. -/
def oscS (φ₀ : ℝ → ℝ) : ℝ := Filter.limsup φ₀ Filter.atTop

theorem oscS_def : oscS = fun φ₀ : ℝ → ℝ ↦ Filter.limsup φ₀ Filter.atTop := by rfl

@[simp, grind =]
theorem oscS_apply (φ₀ : ℝ → ℝ) : oscS φ₀ = Filter.limsup φ₀ Filter.atTop := by rfl

/-- For a constant profile `c`, `oscR (fun _ ↦ c) = c`. -/
theorem oscR_const (c : ℝ) : oscR (fun _ : ℝ ↦ c) = c := by simp

/-- For a constant profile `c`, `oscS (fun _ ↦ c) = c`. -/
theorem oscS_const (c : ℝ) : oscS (fun _ : ℝ ↦ c) = c := by simp

end RadialAndRealDefs

/-! ### Origin ball average, spatial oscillation functionals, and general ambient properties -/

section AmbientSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `φ₀ : ℝ → ℝ` is continuous on `[0, ∞)` and belongs to `L^∞([0, ∞))`, then its radial lift
`radialInitialData E φ₀` belongs to `L^∞(E)` with respect to Lebesgue–Haar measure. -/
theorem memLp_radialInitialData_top {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_bdd : MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0))) :
    MemLp (radialInitialData E φ₀) ⊤ (volume : Measure E) :=
  (PDE.memLp_top_iff_exists_abs_le (continuous_radialInitialData hφ₀_cont)).mpr
    (exists_abs_radialInitialData_le hφ₀_cont hφ₀_bdd)

/-- Origin ball-average function `H(τ)` associated to initial data `φ : E → ℝ`, equal to the
Euclidean ball average `TauCeti.ballAverage volume τ φ 0` over `Metric.ball 0 τ` for `τ > 0` and
extended continuously to `τ ≤ 0` by `φ 0`. -/
def originBallAverage (φ : E → ℝ) (τ : ℝ) : ℝ :=
  if 0 < τ then TauCeti.ballAverage volume τ φ 0 else φ 0

theorem originBallAverage_def (φ : E → ℝ) (τ : ℝ) :
    originBallAverage φ τ = if 0 < τ then TauCeti.ballAverage volume τ φ 0 else φ 0 := by rfl

@[simp, grind =]
theorem originBallAverage_of_pos (φ : E → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    originBallAverage φ τ = TauCeti.ballAverage volume τ φ 0 := by
  rw [originBallAverage_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hτ h

@[simp, grind =]
theorem originBallAverage_of_nonpos (φ : E → ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    originBallAverage φ τ = φ 0 := by
  rw [originBallAverage_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)

/-- At `τ = 0`, the origin ball average takes the initial value `originBallAverage φ 0 = φ 0`. -/
@[grind =]
theorem originBallAverage_zero (φ : E → ℝ) : originBallAverage φ 0 = φ 0 :=
  originBallAverage_of_nonpos φ le_rfl

/-- For a constant function `c`, `originBallAverage (fun _ ↦ c) τ = c` for all `τ : ℝ`. -/
@[simp]
theorem originBallAverage_const (c τ : ℝ) : originBallAverage (fun _ : E ↦ c) τ = c := by
  rw [originBallAverage_def]
  split_ifs with hτ
  · exact TauCeti.ballAverage_const hτ c 0
  · rfl

/-- At `Filter.atTop`, `originBallAverage φ` eventually coincides with
`τ ↦ TauCeti.ballAverage volume τ φ 0`. -/
theorem originBallAverage_eventuallyEq_atTop (φ : E → ℝ) :
    originBallAverage φ =ᶠ[Filter.atTop] fun τ ↦ TauCeti.ballAverage volume τ φ 0 := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ using originBallAverage_of_pos φ hτ

@[simp]
theorem tendsto_originBallAverage_atTop_iff {φ : E → ℝ} {l : Filter ℝ} :
    Filter.Tendsto (originBallAverage φ) Filter.atTop l ↔
      Filter.Tendsto (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop l :=
  Filter.tendsto_congr' (originBallAverage_eventuallyEq_atTop φ)

@[simp]
theorem liminf_originBallAverage_atTop (φ : E → ℝ) :
    Filter.liminf (originBallAverage φ) Filter.atTop =
      Filter.liminf (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop :=
  Filter.liminf_congr (originBallAverage_eventuallyEq_atTop φ)

@[simp]
theorem limsup_originBallAverage_atTop (φ : E → ℝ) :
    Filter.limsup (originBallAverage φ) Filter.atTop =
      Filter.limsup (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop :=
  Filter.limsup_congr (originBallAverage_eventuallyEq_atTop φ)

/-- For continuous `φ : E → ℝ`, the origin ball average `originBallAverage φ` is continuous on
`[0, ∞)`. -/
theorem continuousOn_originBallAverage {φ : E → ℝ} (hφ : Continuous φ) :
    ContinuousOn (originBallAverage φ) (Set.Ici 0) := by
  have heq : originBallAverage φ =
      fun τ ↦ if 0 < τ then TauCeti.ballAverage volume τ φ 0 else φ 0 :=
    funext (originBallAverage_def φ)
  rw [heq]
  exact PDE.continuousOn_if_pos_ballAverage hφ 0

/-- Pointwise `L^∞` contraction bound for `originBallAverage`: if `φ` is measurable and bounded in
absolute value by `M ≥ 0`, then `|originBallAverage φ τ| ≤ M` for all `τ : ℝ`. -/
theorem abs_originBallAverage_le {φ : E → ℝ} {M : ℝ}
    (hφ : AEStronglyMeasurable φ volume) (hM0 : 0 ≤ M) (hM : ∀ y, |φ y| ≤ M) (τ : ℝ) :
    |originBallAverage φ τ| ≤ M := by
  rw [originBallAverage_def]
  split_ifs with hτ
  · exact PDE.abs_ballAverage_le hφ hM0 hM 0 τ
  · exact hM 0

/-- For continuous bounded initial data `φ ∈ C^0(E) ∩ L^∞(E)`, `originBallAverage φ` is uniformly
bounded on `ℝ`. -/
theorem exists_abs_originBallAverage_le {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    ∃ M ≥ 0, ∀ τ : ℝ, |originBallAverage φ τ| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact ⟨M, hM0, abs_originBallAverage_le hφ_cont.aestronglyMeasurable hM0 hM⟩

/-- For continuous bounded initial data `φ ∈ C^0(E) ∩ L^∞(E)`, `originBallAverage φ` belongs to
`L^∞([0, ∞))`. -/
theorem memLp_originBallAverage_top {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    MemLp (originBallAverage φ) ⊤ (volume.restrict (Set.Ici 0)) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_originBallAverage_le hφ_cont hφ_bdd
  exact (PDE.memLp_top_Ici_iff_exists_abs_le (continuousOn_originBallAverage hφ_cont)).mpr
    ⟨M, hM0, fun τ _ ↦ hM τ⟩

/-- Lower asymptotic oscillation `p = liminf_{τ → ∞} H(τ)` of the origin ball average of `φ`. -/
def oscP (φ : E → ℝ) : ℝ := Filter.liminf (originBallAverage φ) Filter.atTop

theorem oscP_def (φ : E → ℝ) : oscP φ = Filter.liminf (originBallAverage φ) Filter.atTop := by rfl

@[simp, grind =]
theorem oscP_apply (φ : E → ℝ) :
    oscP φ = Filter.liminf (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop := by
  rw [oscP_def]; exact liminf_originBallAverage_atTop φ

/-- Upper asymptotic oscillation `q = limsup_{τ → ∞} H(τ)` of the origin ball average of `φ`. -/
def oscQ (φ : E → ℝ) : ℝ := Filter.limsup (originBallAverage φ) Filter.atTop

theorem oscQ_def (φ : E → ℝ) : oscQ φ = Filter.limsup (originBallAverage φ) Filter.atTop := by rfl

@[simp, grind =]
theorem oscQ_apply (φ : E → ℝ) :
    oscQ φ = Filter.limsup (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop := by
  rw [oscQ_def]; exact limsup_originBallAverage_atTop φ

/-- If `originBallAverage φ` agrees with `G` on `[0, ∞)`, then `oscP φ = liminf G atTop`. -/
theorem oscP_eq_of_eqOn_Ici {φ : E → ℝ} {G : ℝ → ℝ}
    (hG : ∀ τ ≥ 0, originBallAverage φ τ = G τ) :
    oscP φ = Filter.liminf G Filter.atTop := by
  rw [oscP_def]
  exact Filter.liminf_congr ((Filter.eventually_ge_atTop (0 : ℝ)).mono hG)

/-- If `originBallAverage φ` agrees with `G` on `[0, ∞)`, then `oscQ φ = limsup G atTop`. -/
theorem oscQ_eq_of_eqOn_Ici {φ : E → ℝ} {G : ℝ → ℝ}
    (hG : ∀ τ ≥ 0, originBallAverage φ τ = G τ) :
    oscQ φ = Filter.limsup G Filter.atTop := by
  rw [oscQ_def]
  exact Filter.limsup_congr ((Filter.eventually_ge_atTop (0 : ℝ)).mono hG)

/-- Lower asymptotic oscillation `α = liminf_{t → ∞} u(0, t)` of the Cauchy heat potential of `φ`
at the origin. -/
def oscAlpha (φ : E → ℝ) : ℝ :=
  Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop

theorem oscAlpha_def :
    oscAlpha = fun (φ : E → ℝ) ↦
      Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop := by rfl

@[simp, grind =]
theorem oscAlpha_apply (φ : E → ℝ) :
    oscAlpha φ = Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop := by rfl

/-- Upper asymptotic oscillation `β = limsup_{t → ∞} u(0, t)` of the Cauchy heat potential of `φ`
at the origin. -/
def oscBeta (φ : E → ℝ) : ℝ :=
  Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop

theorem oscBeta_def :
    oscBeta = fun (φ : E → ℝ) ↦
      Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop := by rfl

@[simp, grind =]
theorem oscBeta_apply (φ : E → ℝ) :
    oscBeta φ = Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop := by rfl

/-- The Cauchy heat potential of a constant initial datum `fun _ ↦ c` equals `c` everywhere. -/
theorem heatCauchyPotential_const (c t : ℝ) (x : E) :
    TauCeti.heatCauchyPotential (fun _ : E ↦ c) t x = c := by
  rw [TauCeti.heatCauchyPotential_def]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]

/-- Oscillation values `p, q, α, β` of a constant initial datum `fun _ ↦ c` all equal `c`. -/
theorem oscillation_const (c : ℝ) :
    oscP (fun _ : E ↦ c) = c ∧ oscQ (fun _ : E ↦ c) = c ∧
      oscAlpha (fun _ : E ↦ c) = c ∧ oscBeta (fun _ : E ↦ c) = c := by
  rw [oscP_eq_of_eqOn_Ici (fun τ _ ↦ originBallAverage_const c τ),
    oscQ_eq_of_eqOn_Ici (fun τ _ ↦ originBallAverage_const c τ), oscAlpha_apply, oscBeta_apply]
  simp [heatCauchyPotential_const]

/-! ### Cauchy heat problem, gradient estimate, Fubini representation, and spatial oscillation -/

/-- For `t > 0`, `TauCeti.heatCauchyPotential φ t x` coincides with the heat-kernel convolution
`(TauCeti.heatKernel t ⋆ φ) x`. -/
theorem heatCauchyPotential_eq_convolution_of_memLp (φ : E → ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    TauCeti.heatCauchyPotential φ t x = (TauCeti.heatKernel t ⋆ φ) x :=
  TauCeti.heatCauchyPotential_eq_convolution φ ht x

/-- Explicit Gauss–Weierstrass convolution integral formula for `TauCeti.heatCauchyPotential φ t x`
at positive time `t > 0`:
`u(t, x) = (4 π t)^(-dim E / 2) * ∫_E exp(-‖x - y‖^2 / (4 t)) φ(y) dy`. -/
theorem heatCauchyPotential_eq_gaussIntegral (φ : E → ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    TauCeti.heatCauchyPotential φ t x =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ y : E, Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * φ y := by
  rw [TauCeti.heatCauchyPotential_eq_convolution φ ht x, MeasureTheory.convolution_def]
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun y : E ↦ TauCeti.heatKernel t y * φ (x - y)) volume x,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, TauCeti.heatKernel_apply, mul_assoc]

/-- Classical heat equation for bounded continuous initial data: if `φ ∈ C^0(E) ∩ L^∞(E)`, then for
every `t > 0` and `x : E`, `s ↦ TauCeti.heatCauchyPotential φ s x` has time derivative equal to the
spatial Laplacian `Δ (TauCeti.heatCauchyPotential φ t) x` at `t`. -/
theorem hasDerivAt_heatCauchyPotential_laplacian {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential φ s x)
      (Laplacian.laplacian (TauCeti.heatCauchyPotential φ t) x) t := by
  obtain ⟨M, -, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y) ht x

/-- Joint space-time continuity of the Cauchy heat potential for bounded continuous initial data
`φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem continuous_uncurry_heatCauchyPotential {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    Continuous fun p : ℝ × E ↦ TauCeti.heatCauchyPotential φ p.1 p.2 := by
  obtain ⟨M, -, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact TauCeti.continuous_heatCauchyPotential hφ_cont
    fun y ↦ by simpa [Real.norm_eq_abs] using hM y

/-- Initial-trace evaluation `TauCeti.heatCauchyPotential φ 0 x = φ x` and space-time continuity as
`(t, x) → (0, x₀)` for bounded continuous initial data `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem heatCauchyPotential_zero_apply {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (x₀ : E) :
    TauCeti.heatCauchyPotential φ 0 x₀ = φ x₀ ∧
      Filter.Tendsto (fun p : ℝ × E ↦ TauCeti.heatCauchyPotential φ p.1 p.2)
        (𝓝 (0, x₀)) (𝓝 (φ x₀)) := by
  have h0 : TauCeti.heatCauchyPotential φ 0 x₀ = φ x₀ :=
    congrFun (TauCeti.heatCauchyPotential_zero φ) x₀
  have hc := ((continuous_uncurry_heatCauchyPotential hφ_cont hφ_bdd).continuousAt
    (x := (0, x₀))).tendsto
  dsimp only at hc
  rw [h0] at hc
  exact ⟨h0, hc⟩

/-- Maximum principle for the Cauchy heat potential: if `|φ y| ≤ M` everywhere on `E`, then
`|TauCeti.heatCauchyPotential φ t x| ≤ M` for all `t : ℝ` and `x : E`. -/
theorem abs_heatCauchyPotential_le_of_abs_le {φ : E → ℝ} {M : ℝ}
    (hM : ∀ y : E, |φ y| ≤ M) (t : ℝ) (x : E) :
    |TauCeti.heatCauchyPotential φ t x| ≤ M := by
  have h := TauCeti.norm_heatCauchyPotential_le (g := φ) (M := M)
    (fun y ↦ by rw [Real.norm_eq_abs]; exact hM y) t x
  rwa [Real.norm_eq_abs] at h

/-- Guarded `BddAbove` witness for the spatial supremum of `|TauCeti.heatCauchyPotential φ t x - c|`
under `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem bddAbove_range_abs_heatCauchyPotential_sub {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (t c : ℝ) :
    BddAbove (Set.range fun x : E ↦ |TauCeti.heatCauchyPotential φ t x - c|) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.bddAbove_range_abs_heatCauchyPotential_sub hφ_cont.aestronglyMeasurable hM0 hM t c

/-- Guarded `BddAbove` witness for the spatial supremum of `|TauCeti.heatCauchyPotential φ t x|`
under `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem bddAbove_range_abs_heatCauchyPotential {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (t : ℝ) :
    BddAbove (Set.range fun x : E ↦ |TauCeti.heatCauchyPotential φ t x|) := by
  simpa only [sub_zero] using bddAbove_range_abs_heatCauchyPotential_sub hφ_cont hφ_bdd t 0

/-- Guarded `BddAbove` witness for the spatial supremum of `|TauCeti.ballAverage volume τ φ x - c|`
under `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem bddAbove_range_abs_ballAverage_sub {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (τ c : ℝ) :
    BddAbove (Set.range fun x : E ↦ |TauCeti.ballAverage volume τ φ x - c|) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.bddAbove_range_abs_ballAverage_sub hφ_cont.aestronglyMeasurable hM0 hM τ c

/-- Guarded `BddAbove` witness for the spatial supremum of `|TauCeti.ballAverage volume τ φ x|`
under `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem bddAbove_range_abs_ballAverage {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (τ : ℝ) :
    BddAbove (Set.range fun x : E ↦ |TauCeti.ballAverage volume τ φ x|) := by
  simpa only [sub_zero] using bddAbove_range_abs_ballAverage_sub hφ_cont hφ_bdd τ 0

/-- Spatial gradient estimate for the Cauchy heat potential of bounded continuous initial data:
there exists a dimensional constant `c > 0` depending only on `E` such that whenever `φ` is
continuous and bounded in absolute value by `M ≥ 0`,
`‖gradient (TauCeti.heatCauchyPotential φ t) x‖ ≤ c * M / √t` for all `t > 0` and `x : E`. -/
theorem grad_est :
    ∃ c > 0, ∀ {φ : E → ℝ} {M : ℝ},
      Continuous φ → 0 ≤ M → (∀ x : E, |φ x| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x : E,
        ‖gradient (TauCeti.heatCauchyPotential φ t) x‖ ≤ c * M / √t := by
  obtain ⟨c, hc0, hc⟩ := PDE.exists_norm_gradient_heatCauchyPotential_le (E := E)
  exact ⟨c, hc0, fun {φ M} hφ hM0 hM {t} ht x ↦ (hc hφ.aestronglyMeasurable hM0 hM ht x).2⟩

/-- Compact spatial propagation of stabilization to `c` for `φ ∈ C^0(E) ∩ L^∞(E)`: if
`TauCeti.heatCauchyPotential φ t 0 → c` as `t → ∞`, then `TauCeti.heatCauchyPotential φ t`
converges to `c` uniformly on every compact subset `K ⊆ E`. -/
theorem tendstoUniformlyOn_compact_of_tendsto {φ : E → ℝ} {c : ℝ} {K : Set E}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (hK : IsCompact K)
    (h0 : Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 c)) :
    TendstoUniformlyOn (fun t x ↦ TauCeti.heatCauchyPotential φ t x)
      (fun _ ↦ c) Filter.atTop K := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.tendstoUniformlyOn_heatCauchyPotential_of_tendsto_zero
    hφ_cont.aestronglyMeasurable hM0 hM hK h0

/-- Compact spatial propagation of zero stabilization for `φ ∈ C^0(E) ∩ L^∞(E)`: if
`TauCeti.heatCauchyPotential φ t 0 → 0` as `t → ∞`, then `TauCeti.heatCauchyPotential φ t`
converges to `0` uniformly on every compact subset `K ⊆ E`. -/
theorem tendstoUniformlyOn_compact_of_tendsto_zero {φ : E → ℝ} {K : Set E}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (hK : IsCompact K)
    (h0 : Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0)) :
    TendstoUniformlyOn (fun t x ↦ TauCeti.heatCauchyPotential φ t x) (fun _ ↦ 0) Filter.atTop K :=
  tendstoUniformlyOn_compact_of_tendsto hφ_cont hφ_bdd hK h0

/-- Pointwise spatial propagation of zero stabilization: if `φ ∈ C^0(E) ∩ L^∞(E)` and
`TauCeti.heatCauchyPotential φ t 0 → 0` as `t → ∞`, then
`TauCeti.heatCauchyPotential φ t x → 0` as `t → ∞` for every `x : E`. -/
theorem tendsto_pointwise_of_tendsto_zero {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume)
    (h0 : Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0))
    (x : E) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t x) Filter.atTop (𝓝 0) :=
  (tendstoUniformlyOn_compact_of_tendsto_zero hφ_cont hφ_bdd isCompact_singleton h0).tendsto_at
    (Set.mem_singleton x)

/-- Fubini representation of `TauCeti.heatCauchyPotential φ t 0` in terms of `originBallAverage φ`
for `φ ∈ C^0(E) ∩ L^∞(E)` and `t > 0`:
`u(0, t) = (2 ω_n / π^(n / 2)) * ∫_{0}^∞ exp(-z^2) * z^(n + 1) * H(√(4 t) * z) dz`. -/
theorem fubini_originBallAverage_eq {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) {t : ℝ} (ht : 0 < t) :
    TauCeti.heatCauchyPotential φ t 0 =
      (2 * volume.real (Metric.ball (0 : E) 1) / Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E + 1) *
            originBallAverage φ (√(4 * t) * z) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [PDE.heatCauchyPotential_eq_integral_ballAverage hφ_cont.aestronglyMeasurable hM0 hM ht 0]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  have hcz : 0 < √(4 * t) * z := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Set.mem_Ioi.mp hz)
  rw [originBallAverage_of_pos φ hcz]

/-- Four-value oscillation inequality chain `p ≤ α ≤ β ≤ q` for any bounded continuous initial
datum `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem oscillation_four_chain {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    oscP φ ≤ oscAlpha φ ∧ oscAlpha φ ≤ oscBeta φ ∧ oscBeta φ ≤ oscQ φ := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [oscP_apply, oscQ_apply, oscAlpha_apply, oscBeta_apply]
  exact PDE.oscillation_four_inequalities hφ_cont.aestronglyMeasurable hM0 hM 0

/-- Radial symmetry preservation of the Cauchy heat potential: if the initial datum is radial
`radialInitialData E φ₀`, then every time slice depends only on `‖x‖`. -/
theorem heatCauchyPotential_radialInitialData_of_norm_eq (φ₀ : ℝ → ℝ) (t : ℝ) {x₁ x₂ : E}
    (h : ‖x₁‖ = ‖x₂‖) :
    TauCeti.heatCauchyPotential (radialInitialData E φ₀) t x₁ =
      TauCeti.heatCauchyPotential (radialInitialData E φ₀) t x₂ := by
  rw [radialInitialData_def]
  exact PDE.heatCauchyPotential_radial_of_norm_eq φ₀ t h

/-- Spatial invariance of lower asymptotic heat oscillation: for `φ ∈ C^0(E) ∩ L^∞(E)` and every
`x : E`, `liminf_{t → ∞} u(x, t) = oscAlpha φ`. -/
theorem liminf_heatCauchyPotential_eq_oscAlpha {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (x : E) :
    Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential φ t x) Filter.atTop = oscAlpha φ := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [oscAlpha_apply]
  exact (PDE.liminf_and_limsup_heatCauchyPotential_eq_zero
    hφ_cont.aestronglyMeasurable hM0 hM x).1

/-- Spatial invariance of upper asymptotic heat oscillation: for `φ ∈ C^0(E) ∩ L^∞(E)` and every
`x : E`, `limsup_{t → ∞} u(x, t) = oscBeta φ`. -/
theorem limsup_heatCauchyPotential_eq_oscBeta {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (x : E) :
    Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential φ t x) Filter.atTop = oscBeta φ := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [oscBeta_apply]
  exact (PDE.liminf_and_limsup_heatCauchyPotential_eq_zero
    hφ_cont.aestronglyMeasurable hM0 hM x).2

/-- Spatial invariance of strict oscillation: if `φ ∈ C^0(E) ∩ L^∞(E)` satisfies
`oscAlpha φ < oscBeta φ`, then for every fixed `x : E` the trajectory `t ↦ u(x, t)` has the same
strict oscillation bounds `oscAlpha φ < oscBeta φ`. -/
theorem spatial_oscillation_invariance {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (hαβ : oscAlpha φ < oscBeta φ) (x : E) :
    Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential φ t x) Filter.atTop = oscAlpha φ ∧
      oscAlpha φ < oscBeta φ ∧
      Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential φ t x) Filter.atTop = oscBeta φ :=
  ⟨liminf_heatCauchyPotential_eq_oscAlpha hφ_cont hφ_bdd x, hαβ,
    limsup_heatCauchyPotential_eq_oscBeta hφ_cont hφ_bdd x⟩

/-- Slow oscillation in time of `t ↦ TauCeti.heatCauchyPotential φ t x` at any spatial point `x : E`
for bounded continuous initial data `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem hasSlowOscillation_heatCauchyPotential_at {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (x : E) :
    HasSlowOscillation (fun t ↦ TauCeti.heatCauchyPotential φ t x) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  obtain ⟨C₁, hC₁0, hC₁⟩ := PDE.exists_abs_deriv_time_heatCauchyPotential_le (E := E)
  rw [hasSlowOscillation_iff]
  refine ⟨C₁ * M, mul_nonneg hC₁0.le hM0, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact hC₁ hφ_cont.aestronglyMeasurable hM0 hM ht x

/-- Slow oscillation in time of `t ↦ TauCeti.heatCauchyPotential φ t 0` at the origin for bounded
continuous initial data `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem hasSlowOscillation_heatCauchyPotential {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    HasSlowOscillation (fun t ↦ TauCeti.heatCauchyPotential φ t 0) :=
  hasSlowOscillation_heatCauchyPotential_at hφ_cont hφ_bdd 0

/-- At `τ = 0`, the origin ball average of radial initial data satisfies
`originBallAverage (radialInitialData E φ₀) 0 = φ₀ 0`. -/
theorem originBallAverage_radialInitialData_zero (φ₀ : ℝ → ℝ) :
    originBallAverage (radialInitialData E φ₀) 0 = φ₀ 0 := by
  rw [originBallAverage_zero, radialInitialData_zero]

end AmbientSpace

/-! ### Stabilization theorems, radial formulas, radial ODE, and six-value chain (`dim E ≥ 1`) -/

section NontrivialAmbient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Pointwise stabilization criterion at the origin for `φ ∈ C^0(E) ∩ L^∞(E)`:
`TauCeti.heatCauchyPotential φ t 0 → 0` as `t → ∞` if and only if
`TauCeti.ballAverage volume τ φ 0 → 0` as `τ → ∞`. -/
theorem thm_K_origin {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.tendsto_heatCauchyPotential_atTop_zero_iff_ballAverage
    hφ_cont.aestronglyMeasurable hM0 hM 0

/-- Pointwise stabilization criterion at the origin stated in terms of `originBallAverage`:
`TauCeti.heatCauchyPotential φ t 0 → 0` as `t → ∞` if and only if
`originBallAverage φ τ → 0` as `τ → ∞`. -/
theorem thm_K_origin_originBallAverage {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (originBallAverage φ) Filter.atTop (𝓝 0) := by
  rw [tendsto_originBallAverage_atTop_iff]
  exact thm_K_origin hφ_cont hφ_bdd

/-- Uniform stabilization criterion on `E` for `φ ∈ C^0(E) ∩ L^∞(E)`:
`⨆ x, |TauCeti.heatCauchyPotential φ t x| → 0` as `t → ∞` if and only if
`⨆ x, |TauCeti.ballAverage volume τ φ x| → 0` as `τ → ∞`. -/
theorem thm_K_uniform {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    Filter.Tendsto (fun t ↦ ⨆ x : E, |TauCeti.heatCauchyPotential φ t x|) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun τ ↦ ⨆ x : E, |TauCeti.ballAverage volume τ φ x|) Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.tendsto_iSup_abs_heatCauchyPotential_atTop_iff_ballAverage
    hφ_cont.aestronglyMeasurable hM0 hM

/-- Combined pointwise-at-origin and uniform stabilization equivalences for bounded continuous
initial data `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem thm_K {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    (Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0) ↔
        Filter.Tendsto (fun τ ↦ TauCeti.ballAverage volume τ φ 0) Filter.atTop (𝓝 0)) ∧
      (Filter.Tendsto (fun t ↦ ⨆ x : E, |TauCeti.heatCauchyPotential φ t x|) Filter.atTop (𝓝 0) ↔
        Filter.Tendsto (fun τ ↦ ⨆ x : E, |TauCeti.ballAverage volume τ φ x|) Filter.atTop (𝓝 0)) :=
  ⟨thm_K_origin hφ_cont hφ_bdd, thm_K_uniform hφ_cont hφ_bdd⟩

/-- Pointwise stabilization to an arbitrary real limit `c : ℝ` at any center `x : E` for
`φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem rmk0_shift_ballAverage {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (x : E) (c : ℝ) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t x) Filter.atTop (𝓝 c) ↔
      Filter.Tendsto (fun τ ↦ TauCeti.ballAverage volume τ φ x) Filter.atTop (𝓝 c) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.tendsto_heatCauchyPotential_atTop_iff_ballAverage
    hφ_cont.aestronglyMeasurable hM0 hM x c

/-- Pointwise stabilization to an arbitrary real limit `c : ℝ` at the origin in terms of
`originBallAverage φ` for `φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem rmk0_shift {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (c : ℝ) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 c) ↔
      Filter.Tendsto (originBallAverage φ) Filter.atTop (𝓝 c) := by
  rw [tendsto_originBallAverage_atTop_iff]
  exact rmk0_shift_ballAverage hφ_cont hφ_bdd 0 c

/-- Uniform stabilization to an arbitrary real constant `c : ℝ` across `E` for
`φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem rmk0_shift_uniform {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) (c : ℝ) :
    Filter.Tendsto (fun t ↦ ⨆ x : E, |TauCeti.heatCauchyPotential φ t x - c|) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun τ ↦ ⨆ x : E, |TauCeti.ballAverage volume τ φ x - c|)
        Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  exact PDE.tendsto_iSup_abs_heatCauchyPotential_sub_atTop_iff_ballAverage
    hφ_cont.aestronglyMeasurable hM0 hM c

/-- Equivalence of non-existence of asymptotic limits: `originBallAverage φ` fails to converge as
`τ → ∞` if and only if `t ↦ TauCeti.heatCauchyPotential φ t 0` fails to converge as `t → ∞`. -/
theorem not_exists_tendsto_originBallAverage_iff {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    (¬∃ c : ℝ, Filter.Tendsto (originBallAverage φ) Filter.atTop (𝓝 c)) ↔
      (¬∃ c : ℝ, Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 c)) :=
  not_congr (exists_congr fun c ↦ (rmk0_shift hφ_cont hφ_bdd c).symm)

/-- Stabilization equivalence in terms of oscillation functionals: `oscAlpha φ = oscBeta φ` if and
only if `oscP φ = oscQ φ`. -/
theorem oscAlpha_eq_oscBeta_iff {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    oscAlpha φ = oscBeta φ ↔ oscP φ = oscQ φ := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [oscAlpha_apply, oscBeta_apply, oscP_apply, oscQ_apply]
  exact PDE.heatCauchyPotential_liminf_eq_limsup_iff_ballAverage
    hφ_cont.aestronglyMeasurable hM0 hM 0

/-- Non-stabilization equivalence in terms of oscillation functionals: `oscAlpha φ < oscBeta φ` if
and only if `oscP φ < oscQ φ`. -/
theorem oscAlpha_lt_oscBeta_iff {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    oscAlpha φ < oscBeta φ ↔ oscP φ < oscQ φ := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [oscAlpha_apply, oscBeta_apply, oscP_apply, oscQ_apply]
  exact PDE.heatCauchyPotential_liminf_lt_limsup_iff_ballAverage
    hφ_cont.aestronglyMeasurable hM0 hM 0

/-- Strict oscillation comparison `p ≤ α < β ≤ q` whenever `originBallAverage φ` has no limit as
`τ → ∞`. -/
theorem oscillation_strict_comparison {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume)
    (h_no_lim : ¬∃ c : ℝ, Filter.Tendsto (originBallAverage φ) Filter.atTop (𝓝 c)) :
    oscP φ ≤ oscAlpha φ ∧ oscAlpha φ < oscBeta φ ∧ oscBeta φ ≤ oscQ φ := by
  have h4 := oscillation_four_chain hφ_cont hφ_bdd
  refine ⟨h4.1, (oscAlpha_lt_oscBeta_iff hφ_cont hφ_bdd).mpr ?_, h4.2.2⟩
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  have hpq_le : oscP φ ≤ oscQ φ := h4.1.trans (h4.2.1.trans h4.2.2)
  refine lt_of_le_of_ne hpq_le fun hpq_eq ↦ h_no_lim ⟨oscQ φ, ?_⟩
  rw [tendsto_originBallAverage_atTop_iff]
  rw [oscP_apply] at hpq_eq
  exact tendsto_of_liminf_eq_limsup hpq_eq (oscQ_apply φ).symm
    (PDE.isBoundedUnder_le_ballAverage hφ_cont.aestronglyMeasurable hM0 hM 0)
    (PDE.isBoundedUnder_ge_ballAverage hφ_cont.aestronglyMeasurable hM0 hM 0)

/-- Slow oscillation of `originBallAverage φ` at infinity for any bounded continuous initial datum
`φ ∈ C^0(E) ∩ L^∞(E)`. -/
theorem hasSlowOscillation_originBallAverage {φ : E → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : MemLp φ ⊤ volume) :
    HasSlowOscillation (originBallAverage φ) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_iff_exists_abs_le hφ_cont).mp hφ_bdd
  rw [hasSlowOscillation_iff]
  refine ⟨2 * (Module.finrank ℝ E : ℝ) * M, by positivity, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ
  have heq : originBallAverage φ =ᶠ[𝓝 τ] fun s ↦ TauCeti.ballAverage volume s φ 0 := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs using originBallAverage_of_pos φ hs
  obtain ⟨hdiff, hderiv⟩ :=
    PDE.differentiableAt_and_abs_deriv_ballAverage_le hφ_cont hM0 hM 0 hτ
  exact ⟨heq.differentiableAt_iff.mpr hdiff, heq.deriv_eq.symm ▸ hderiv⟩

/-- Radial Gaussian integral representation of `TauCeti.heatCauchyPotential` at the origin for
radial initial data `φ₀ ∈ C^0([0, ∞)) ∩ L^∞([0, ∞))` and `t > 0`:
`u(0, t) = (dim E * ω_n / π^(dim E / 2)) * ∫_0^∞ exp(-z^2) * z^(dim E - 1) * φ₀(√(4 t) * z) dz`. -/
theorem heatCauchyPotential_radialInitialData_zero_eq {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_bdd : MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)))
    {t : ℝ} (ht : 0 < t) :
    TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0 =
      ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
          Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1) * φ₀ (√(4 * t) * z) := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_Ici_iff_exists_abs_le hφ₀_cont).mp hφ₀_bdd
  rw [radialInitialData_def]
  exact PDE.heatCauchyPotential_norm_zero_eq hφ₀_cont hM0 hM ht

/-- Radial interval-integral representation of `originBallAverage (radialInitialData E φ₀) τ` for
`φ₀` continuous on `[0, ∞)` and `τ > 0`:
`H(τ) = (dim E / τ ^ dim E) * ∫_{0..τ} φ₀(r) * r^(dim E - 1) dr`. -/
theorem originBallAverage_radialInitialData_eq {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0)) {τ : ℝ} (hτ : 0 < τ) :
    originBallAverage (radialInitialData E φ₀) τ =
      ((Module.finrank ℝ E : ℝ) / τ ^ Module.finrank ℝ E) *
        ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (Module.finrank ℝ E - 1) := by
  rw [originBallAverage_of_pos _ hτ, radialInitialData_def]
  exact PDE.ballAverage_norm_zero_eq hφ₀_cont hτ

/-- Radial `(0, τ)` set-integral representation of `originBallAverage (radialInitialData E φ₀) τ`
for `φ₀` continuous on `[0, ∞)` and `τ > 0`. -/
theorem originBallAverage_radialInitialData_eq_setIntegral_Ioo {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0)) {τ : ℝ} (hτ : 0 < τ) :
    originBallAverage (radialInitialData E φ₀) τ =
      ((Module.finrank ℝ E : ℝ) / τ ^ Module.finrank ℝ E) *
        ∫ r in Set.Ioo (0 : ℝ) τ, φ₀ r * r ^ (Module.finrank ℝ E - 1) := by
  rw [originBallAverage_radialInitialData_eq hφ₀_cont hτ, intervalIntegral.integral_of_le hτ.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Six-value oscillation inequality chain `r ≤ p ≤ α ≤ β ≤ q ≤ s` for radial initial data
`φ₀ ∈ C^0([0, ∞)) ∩ L^∞([0, ∞))`. -/
theorem oscillation_six_chain {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_bdd : MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0))) :
    oscR φ₀ ≤ oscP (radialInitialData E φ₀) ∧
      oscP (radialInitialData E φ₀) ≤ oscAlpha (radialInitialData E φ₀) ∧
      oscAlpha (radialInitialData E φ₀) ≤ oscBeta (radialInitialData E φ₀) ∧
      oscBeta (radialInitialData E φ₀) ≤ oscQ (radialInitialData E φ₀) ∧
      oscQ (radialInitialData E φ₀) ≤ oscS φ₀ := by
  obtain ⟨M, hM0, hM⟩ := (PDE.memLp_top_Ici_iff_exists_abs_le hφ₀_cont).mp hφ₀_bdd
  rw [oscR_apply, oscS_apply, oscP_apply, oscQ_apply, oscAlpha_apply, oscBeta_apply,
    radialInitialData_def]
  exact PDE.oscillation_six_inequalities (E := E) hφ₀_cont hM0 hM

/-- Forward stabilization for radial initial data: if `φ₀` is continuous on `[0, ∞)`, belongs to
`L^∞([0, ∞))`, and satisfies `φ₀(τ) → c` as `τ → ∞`, then
`TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0 → c` as `t → ∞`. -/
theorem tendsto_heatCauchyPotential_radial_of_tendsto {φ₀ : ℝ → ℝ} {c : ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_bdd : MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)))
    (hlim : Filter.Tendsto φ₀ Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0)
      Filter.atTop (𝓝 c) := by
  have h6 := oscillation_six_chain (E := E) hφ₀_cont hφ₀_bdd
  rw [oscR_apply, oscS_apply, hlim.liminf_eq, hlim.limsup_eq, oscAlpha_apply, oscBeta_apply] at h6
  obtain ⟨M, hM0, hM⟩ := exists_abs_radialInitialData_le (E := E) hφ₀_cont hφ₀_bdd
  have hmeas : AEStronglyMeasurable (radialInitialData E φ₀) (volume : Measure E) :=
    (continuous_radialInitialData (E := E) hφ₀_cont).aestronglyMeasurable
  exact tendsto_of_le_liminf_of_limsup_le (h6.1.trans h6.2.1) (h6.2.2.2.1.trans h6.2.2.2.2)
    (PDE.isBoundedUnder_le_heatCauchyPotential hmeas hM0 hM 0)
    (PDE.isBoundedUnder_ge_heatCauchyPotential hmeas hM0 hM 0)

/-- Radial ordinary differential equation for `originBallAverage (radialInitialData E φ₀)`: for
`φ₀` continuous on `[0, ∞)` and `τ > 0`,
`H'(τ) = -(dim E / τ) * H(τ) + (dim E / τ) * φ₀(τ)`. -/
theorem hasDerivAt_originBallAverage_radial {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0)) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (originBallAverage (radialInitialData E φ₀))
      (-((Module.finrank ℝ E : ℝ) / τ) * originBallAverage (radialInitialData E φ₀) τ +
        ((Module.finrank ℝ E : ℝ) / τ) * φ₀ τ) τ := by
  have heq : originBallAverage (radialInitialData E φ₀) =ᶠ[𝓝 τ]
      fun s ↦ TauCeti.ballAverage volume s (fun y : E ↦ φ₀ ‖y‖) 0 := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    rw [originBallAverage_of_pos _ hs, radialInitialData_def]
  have hd := (PDE.hasDerivAt_ballAverage_norm_zero (E := E) hφ₀_cont hτ).congr_of_eventuallyEq heq
  rwa [originBallAverage_of_pos _ hτ, radialInitialData_def]

/-- Derivative form of the radial ordinary differential equation for
`originBallAverage (radialInitialData E φ₀)` at `τ > 0`. -/
theorem deriv_originBallAverage_radial {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0)) {τ : ℝ} (hτ : 0 < τ) :
    deriv (originBallAverage (radialInitialData E φ₀)) τ =
      -((Module.finrank ℝ E : ℝ) / τ) * originBallAverage (radialInitialData E φ₀) τ +
        ((Module.finrank ℝ E : ℝ) / τ) * φ₀ τ :=
  (hasDerivAt_originBallAverage_radial hφ₀_cont hτ).deriv

/-- Radial ODE reconstruction on `[0, ∞)`: if `G` is continuous on `[0, ∞)` and differentiable on
`(0, ∞)`, and `φ₀` is continuous on `[0, ∞)` with `φ₀ 0 = G 0` and
`φ₀ r = (r / dim E) * deriv G r + G r` for all `r > 0`, then
`originBallAverage (radialInitialData E φ₀) τ = G τ` for every `τ ≥ 0`. -/
theorem originBallAverage_radial_eq_of_ode {G φ₀ : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Ici 0))
    (hG_diff : ∀ r > 0, DifferentiableAt ℝ G r)
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (h0 : φ₀ 0 = G 0)
    (hode : ∀ r > 0, φ₀ r = (r / (Module.finrank ℝ E : ℝ)) * deriv G r + G r)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    originBallAverage (radialInitialData E φ₀) τ = G τ := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [originBallAverage_radialInitialData_zero, h0]
  · rw [originBallAverage_of_pos _ hτ_pos, radialInitialData_def]
    exact PDE.ballAverage_norm_zero_eq_of_radial_ode hG_cont hG_diff hφ₀_cont hode hτ_pos

end NontrivialAmbient

/-! ### One-dimensional radial cosine example (`u(x, t) = exp(-t) cos ‖x‖`) -/

section CosineOneDimExample

private theorem norm_euclideanSpace_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private theorem memLp_cos_Ici_top :
    MemLp Real.cos ⊤ (volume.restrict (Set.Ici (0 : ℝ))) :=
  (PDE.memLp_top_Ici_iff_exists_abs_le Real.continuous_cos.continuousOn).mpr
    ⟨1, zero_le_one, fun r _ ↦ Real.abs_cos_le_one r⟩

/-- Lower asymptotic oscillation of `Real.cos` at `Filter.atTop`: `oscR Real.cos = -1`. -/
theorem oscR_cos : oscR Real.cos = -1 := by
  rw [oscR_apply]
  have hb_le : IsBoundedUnder (· ≤ ·) Filter.atTop Real.cos :=
    ⟨1, eventually_map.mpr (Filter.Eventually.of_forall Real.cos_le_one)⟩
  have hb_ge : IsBoundedUnder (· ≥ ·) Filter.atTop Real.cos :=
    ⟨-1, eventually_map.mpr (Filter.Eventually.of_forall Real.neg_one_le_cos)⟩
  refine le_antisymm ?_
    (Filter.le_liminf_of_le hb_le.isCobounded_ge (Filter.Eventually.of_forall Real.neg_one_le_cos))
  by_contra! hlt
  have hev := eventually_lt_of_lt_liminf hlt hb_ge
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (2 * Real.pi))
  have hxR : R ≤ (2 * (k : ℝ) + 1) * Real.pi := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : R < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hk
    linarith [Real.pi_pos]
  have hcos : Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
    rw [add_mul, one_mul, mul_assoc, mul_comm (k : ℝ), ← mul_assoc, Real.cos_add_pi,
      mul_comm (2 * Real.pi) (k : ℝ), Real.cos_nat_mul_two_pi]
  have h := hR ((2 * (k : ℝ) + 1) * Real.pi) hxR
  linarith

/-- Upper asymptotic oscillation of `Real.cos` at `Filter.atTop`: `oscS Real.cos = 1`. -/
theorem oscS_cos : oscS Real.cos = 1 := by
  rw [oscS_apply]
  have hb_le : IsBoundedUnder (· ≤ ·) Filter.atTop Real.cos :=
    ⟨1, eventually_map.mpr (Filter.Eventually.of_forall Real.cos_le_one)⟩
  have hb_ge : IsBoundedUnder (· ≥ ·) Filter.atTop Real.cos :=
    ⟨-1, eventually_map.mpr (Filter.Eventually.of_forall Real.neg_one_le_cos)⟩
  refine le_antisymm
    (Filter.limsup_le_of_le hb_ge.isCobounded_le (Filter.Eventually.of_forall Real.cos_le_one)) ?_
  by_contra! hlt
  have hev := eventually_lt_of_limsup_lt hlt hb_le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (2 * Real.pi))
  have hxR : R ≤ (k : ℝ) * (2 * Real.pi) :=
    ((div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk).le
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi k
  have h := hR ((k : ℝ) * (2 * Real.pi)) hxR
  linarith

/-- For one-dimensional radial cosine initial data on `EuclideanSpace ℝ (Fin 1)`, the origin ball
average equals `Real.sin τ / τ` for every `τ > 0`. -/
theorem originBallAverage_radial_cos_oneDim {τ : ℝ} (hτ : 0 < τ) :
    originBallAverage (radialInitialData (EuclideanSpace ℝ (Fin 1)) Real.cos) τ =
      Real.sin τ / τ := by
  rw [originBallAverage_radialInitialData_eq Real.continuous_cos.continuousOn hτ,
    finrank_euclideanSpace_fin]
  simp only [Nat.cast_one, pow_one, Nat.sub_self, pow_zero, mul_one, integral_cos, Real.sin_zero,
    sub_zero]
  ring

/-- Explicit heat-potential evaluation for one-dimensional radial cosine initial data on
`EuclideanSpace ℝ (Fin 1)`: for all `t ≥ 0` and `x : EuclideanSpace ℝ (Fin 1)`,
`TauCeti.heatCauchyPotential (radialInitialData (EuclideanSpace ℝ (Fin 1)) Real.cos) t x =
Real.exp (-t) * Real.cos ‖x‖`. -/
theorem heatCauchyPotential_radial_cos_oneDim {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.heatCauchyPotential (radialInitialData (EuclideanSpace ℝ (Fin 1)) Real.cos) t x =
      Real.exp (-t) * Real.cos ‖x‖ := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  set e₀ : E1 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_euclideanSpace_fin_one_eq_abs]
    simp [e₀]
  have he₀_inner : ∀ y : E1, ⟪e₀, y⟫_ℝ = y 0 := fun y ↦ by
    rw [EuclideanSpace.inner_single_left]
    simp
  set F : E1 → ℂ := fun y ↦
    Complex.exp ((x 0 : ℂ) * Complex.I) *
      Complex.exp (-(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2 + (-(Complex.I * (√t : ℂ))) * (⟪e₀, y⟫_ℝ : ℂ))
  have hb : 0 < (1 / 4 : ℂ).re := by norm_num
  have hF_int : Integrable F volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb
      (-(Complex.I * (√t : ℂ))) e₀).const_mul (Complex.exp ((x 0 : ℂ) * Complex.I))
  have hF_eval : ∫ y : E1, F y =
      (((4 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp ((x 0 : ℂ) * Complex.I) * (Real.exp (-t) : ℂ)) := by
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-(Complex.I * (√t : ℂ))) e₀,
      finrank_euclideanSpace_fin, he₀_norm, Complex.ofReal_one]
    have hdiv : (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    have hcpow : (((4 * Real.pi : ℝ) : ℂ)) ^ ((1 : ℕ) / 2 : ℂ) =
        (((4 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Nat.cast_one, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by positivity)]
    have hexp_arg : (-(Complex.I * (√t : ℂ))) ^ 2 * (1 : ℂ) ^ 2 / (4 * (1 / 4 : ℂ)) =
        ((-t : ℝ) : ℂ) := by
      have hsq : ((√t : ℂ)) ^ 2 = (t : ℂ) := by
        exact_mod_cast Real.sq_sqrt ht
      calc (-(Complex.I * (√t : ℂ))) ^ 2 * (1 : ℂ) ^ 2 / (4 * (1 / 4 : ℂ))
          = Complex.I ^ 2 * ((√t : ℂ)) ^ 2 := by ring
        _ = ((-t : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]; push_cast; ring
    rw [hdiv, hcpow, hexp_arg, Complex.ofReal_exp]
    ring
  have hre_point : ∀ y : E1,
      TauCeti.heatKernel 1 y * radialInitialData E1 Real.cos (x - √t • y) =
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (F y).re := fun y ↦ by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_one, mul_one,
      radialInitialData_apply, norm_euclideanSpace_fin_one_eq_abs (x - √t • y), Real.cos_abs]
    have hsub0 : (x - √t • y) 0 = x 0 - √t * y 0 := rfl
    rw [hsub0]
    have hF_eq : F y = ((Real.exp (-‖y‖ ^ 2 / (4 * 1)) : ℝ) : ℂ) *
        Complex.exp (((x 0 - √t * y 0 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [F]
      rw [he₀_inner, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hF_eq, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im]
    ring
  rw [TauCeti.heatCauchyPotential_def]
  simp_rw [smul_eq_mul]
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hre_point), MeasureTheory.integral_const_mul]
  have hre_int : (∫ y : E1, (F y).re) = (∫ y : E1, F y).re :=
    (RCLike.reCLM (K := ℂ)).integral_comp_comm hF_int
  rw [hre_int, hF_eval, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_mul_I, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, norm_euclideanSpace_fin_one_eq_abs x, Real.cos_abs]
  have hcancel : (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  calc (4 * Real.pi) ^ (-(1 : ℝ) / 2) * ((4 * Real.pi) ^ ((1 : ℝ) / 2) *
        ((Real.cos (x 0) + (0 - 0 * 1)) * Real.exp (-t)))
      = ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ ((1 : ℝ) / 2)) *
          (Real.exp (-t) * Real.cos (x 0)) := by ring
    _ = Real.exp (-t) * Real.cos (x 0) := by rw [hcancel, one_mul]

/-- One-dimensional radial cosine stabilization without radial initial-data stabilization: on
`EuclideanSpace ℝ (Fin 1)`, the radial cosine datum `radialInitialData _ Real.cos` satisfies
`u(0, t) → 0` as `t → ∞` (so `oscAlpha = oscBeta = oscP = oscQ = 0`), while `oscR Real.cos = -1`
and `oscS Real.cos = 1`. -/
theorem tendsto_heatCauchyPotential_radial_cos_oneDim :
    let φ := radialInitialData (EuclideanSpace ℝ (Fin 1)) Real.cos
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0) ∧
      oscAlpha φ = 0 ∧ oscBeta φ = 0 ∧ oscP φ = 0 ∧ oscQ φ = 0 ∧
      oscR Real.cos = -1 ∧ oscS Real.cos = 1 := by
  intro φ
  have hφ_cont : Continuous φ :=
    continuous_radialInitialData Real.continuous_cos.continuousOn
  have hφ_bdd : MemLp φ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    memLp_radialInitialData_top Real.continuous_cos.continuousOn memLp_cos_Ici_top
  have hH_tend : Filter.Tendsto (originBallAverage φ) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun τ : ℝ ↦ 1 / τ) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [originBallAverage_radial_cos_oneDim hτ, Real.norm_eq_abs, abs_div, abs_of_pos hτ]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one τ) hτ.le
  have hu_tend : Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential φ t 0) Filter.atTop (𝓝 0) :=
    (thm_K_origin_originBallAverage hφ_cont hφ_bdd).mpr hH_tend
  refine ⟨hu_tend, ?_, ?_, ?_, ?_, oscR_cos, oscS_cos⟩
  · rw [oscAlpha_apply, hu_tend.liminf_eq]
  · rw [oscBeta_apply, hu_tend.limsup_eq]
  · rw [oscP_def, hH_tend.liminf_eq]
  · rw [oscQ_def, hH_tend.limsup_eq]

end CosineOneDimExample

end Papers.arxiv_2103_06448

end

end
