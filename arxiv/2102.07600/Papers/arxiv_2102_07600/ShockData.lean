module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Classical Shock Front Initial Data and Classical Shock Solutions

Definitions and core structural properties of classical shock front initial data
(`IsShockFrontInitialData`), the simple initial data class, non-vacuity witnesses for `ζ = 0` and
`ζ > 0`, classical shock solutions (`IsShockSolutionOn`, `IsShockSolutionOnIco`,
`IsMaximalShockSolution`), shock front uniqueness, time-interval restriction, the `T ≤ T(ζ)`
final-time bound, and verification of the `L^∞` regularity discrepancy when `ζ > 0`.

## Main declarations

- `Papers.arxiv_2102_07600.initialShockSpeed`,
  `Papers.arxiv_2102_07600.IsShockFrontInitialData`,
  `Papers.arxiv_2102_07600.IsShockFrontInitialData.σ₀_unique`,
  `Papers.arxiv_2102_07600.simpleInitialData_isShockFrontInitialData`: classical shock front
  initial data, uniqueness of the initial shock front, simple initial data class, and non-vacuity
  witnesses `exists_isShockFrontInitialData_zeroZeta` and
  `exists_isShockFrontInitialData_posZeta`.
- `Papers.arxiv_2102_07600.not_memLp_top_of_tendsto_deriv_pos`: proof that `χ₁ ∉ L^∞([0, ∞))`
  whenever `ζ > 0`.
- `Papers.arxiv_2102_07600.IsShockSolutionOn`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco`,
  `Papers.arxiv_2102_07600.IsMaximalShockSolution`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.σ_unique`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.mono`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.le_finalTime`,
  `Papers.arxiv_2102_07600.IsShockSolutionOnIco.le_finalTime`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.contDiffOn_χ₀`,
  `Papers.arxiv_2102_07600.IsShockSolutionOn.contDiffOn_χ₁`: classical shock solutions,
  maximal solutions, uniqueness of the shock front, time-interval monotonicity, the final-time
  bound, and initial-data regularity recovery.

## Source correspondence

- Classical shock front initial data and simple data class:
  `LongMotionSLStrings2.tex`, Section 3.1, Definition 3.1
  (`d:diss_data`) and `eq:z0_g0_data`–`eq:inextdata_definition`.
- Classical shock solutions and maximal interval of existence: Definition 3.2 (`d:diss_solution`)
  and Section 3.2 (`T_+`).

## Formalization notes

- In Definition 3.1 (`d:diss_data`), `χ₁` is listed in `L^∞([0, ∞))` alongside
  `lim_{s → ∞} χ₁'(s) = ζ`. When `ζ > 0`, any `C¹` function on `[σ₀, ∞)` whose derivative tends
  to `ζ` grows linearly and cannot belong to `L^∞([0, ∞))` (`not_memLp_top_of_tendsto_deriv_pos`).
  Similarly, in Definition 3.2 (`d:diss_solution`), `∂_t χ` cannot lie in
  `L^∞([0, ∞) × [0, T])` when `ζ > 0`. Both conditions are interpreted as local boundedness
  (`L^∞_loc`), which follows from the `C¹` and `C²` regularity requirements. Also, the
  inextensible-segment conditions `χ₁ = 0` and `N₀ > N₁` (respectively `N > N₁`) hold on the
  half-open segment `[0, σ₀)` (respectively `[0, σ(t))`) rather than at the shock interface.
-/

open Filter Set Topology

namespace Papers.arxiv_2102_07600

public section

/-! ### 1. Classical Shock Front Initial Data (Definition 3.1) -/

/-- The initial shock speed `σ₁ = χ₁(σ₀⁺) / (N₁ - χ₀'(σ₀⁺))` determined by initial data
`(χ₀, χ₁)` at the initial shock front `σ₀`. -/
noncomputable def initialShockSpeed (p : StringParams) (χ₀ χ₁ : ℝ → ℝ) (σ₀ : ℝ) : ℝ :=
  χ₁ σ₀ / (p.N₁ - derivWithin χ₀ (Set.Ici σ₀) σ₀)

/-- Unfolding lemma for `initialShockSpeed`. -/
theorem initialShockSpeed_def (p : StringParams) (χ₀ χ₁ : ℝ → ℝ) (σ₀ : ℝ) :
    initialShockSpeed p χ₀ χ₁ σ₀ = χ₁ σ₀ / (p.N₁ - derivWithin χ₀ (Set.Ici σ₀) σ₀) := (rfl)

/-- Definition 3.1 (`d:diss_data`, `LongMotionSLStrings2.tex:947-971`): classical shock front
initial data `(χ₀, χ₁, N₀)` with initial shock front `σ₀ ∈ (0, ∞)` for standing parameters `p`
(normalized units `γ = E = 1`). -/
structure IsShockFrontInitialData (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ : ℝ) : Prop where
  /-- The initial shock front lies in `(0, ∞)`. -/
  hσ₀_pos : 0 < σ₀
  /-- The initial configuration `χ₀` is continuous on `[0, ∞)`. -/
  hχ₀_cont : ContinuousOn χ₀ (Set.Ici 0)
  /-- On the extensible segment `[σ₀, ∞)`, `χ₀` is `C²`. -/
  hχ₀_smooth : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)
  /-- On the extensible segment `[σ₀, ∞)`, `χ₁` is `C¹`. -/
  hχ₁_smooth : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)
  /-- On the extensible segment `[σ₀, ∞)`, `N₀` is `C¹`. -/
  hN₀_smooth : ContDiffOn ℝ 1 N₀ (Set.Ici σ₀)
  /-- Constitutive law `N₀ = χ₀'` on the extensible segment `[σ₀, ∞)`. -/
  hN₀_eq : ∀ s ∈ Set.Ici σ₀, N₀ s = derivWithin χ₀ (Set.Ici σ₀) s
  /-- Extensible-segment tension bounds `η < N₀(s) < N₁` for all `s ≥ σ₀`. -/
  hN₀_bounds : ∀ s ∈ Set.Ici σ₀, p.η < N₀ s ∧ N₀ s < p.N₁
  /-- Asymptotic tension condition `χ₀'(∞) = τ`. -/
  hχ₀'_lim : Filter.Tendsto (derivWithin χ₀ (Set.Ici σ₀)) Filter.atTop (nhds p.τ)
  /-- Asymptotic velocity-gradient condition `χ₁'(∞) = ζ`. -/
  hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds p.ζ)
  /-- Continuity compatibility `χ₀(σ₀) = N₁ σ₀`. -/
  hχ₀_at_σ₀ : χ₀ σ₀ = p.N₁ * σ₀
  /-- Generalized Lax entropy condition `σ₁ > 1`. -/
  hσ₁_gt_one : 1 < initialShockSpeed p χ₀ χ₁ σ₀
  /-- Inextensible-segment configuration `χ₀(s) = N₁ s` on `[0, σ₀]`. -/
  hχ₀_inext : ∀ s ∈ Set.Icc 0 σ₀, χ₀ s = p.N₁ * s
  /-- Inextensible-segment velocity `χ₁(s) = 0` on `[0, σ₀)`. -/
  hχ₁_inext : ∀ s ∈ Set.Ico 0 σ₀, χ₁ s = 0
  /-- Inextensible-segment Rankine–Hugoniot tension on `[0, σ₀)`. -/
  hN₀_inext : ∀ s ∈ Set.Ico 0 σ₀,
    N₀ s = N₀ σ₀ + (initialShockSpeed p χ₀ χ₁ σ₀) ^ 2 * (p.N₁ - N₀ σ₀)

namespace IsShockFrontInitialData

/-- On the inextensible segment `[0, σ₀)`, the initial tension strictly exceeds `N₁`. -/
theorem N₀_inext_gt {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    (h : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) {s : ℝ} (hs : s ∈ Set.Ico 0 σ₀) :
    p.N₁ < N₀ s := by
  rw [h.hN₀_inext s hs]
  have hlt : N₀ σ₀ < p.N₁ := (h.hN₀_bounds σ₀ Set.self_mem_Ici).2
  have hσ₁_nonneg : 0 ≤ initialShockSpeed p χ₀ χ₁ σ₀ := by linarith [h.hσ₁_gt_one]
  exact (rankineHugoniotTension_unit_gt_iff hlt hσ₁_nonneg).mpr h.hσ₁_gt_one

/-- Uniqueness of the initial shock front `σ₀`: if `(χ₀, χ₁, N₀)` satisfies
`IsShockFrontInitialData` at both `σ₀` and `σ₀'`, then `σ₀ = σ₀'`. -/
theorem σ₀_unique {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ σ₀' : ℝ}
    (h : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀)
    (h' : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀') :
    σ₀ = σ₀' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem_inext : σ₀ ∈ Set.Ico 0 σ₀' := ⟨h.hσ₀_pos.le, hlt⟩
    have hgt_N₁ : p.N₁ < N₀ σ₀ := h'.N₀_inext_gt hmem_inext
    have hlt_N₁ : N₀ σ₀ < p.N₁ := (h.hN₀_bounds σ₀ Set.self_mem_Ici).2
    linarith
  · have hmem_inext : σ₀' ∈ Set.Ico 0 σ₀ := ⟨h'.hσ₀_pos.le, hgt⟩
    have hgt_N₁ : p.N₁ < N₀ σ₀' := h.N₀_inext_gt hmem_inext
    have hlt_N₁ : N₀ σ₀' < p.N₁ := (h'.hN₀_bounds σ₀' Set.self_mem_Ici).2
    linarith

end IsShockFrontInitialData

/-- Simple initial configuration `χ₀` which equals `N₁ s` on `[0, σ₀]` and
`N₁ σ₀ + τ (s - σ₀)` on `[σ₀, ∞)`. -/
noncomputable def simpleInitialChi0 (p : StringParams) (σ₀ : ℝ) (s : ℝ) : ℝ :=
  if s ≤ σ₀ then p.N₁ * s else p.N₁ * σ₀ + p.τ * (s - σ₀)

/-- Simple initial velocity `χ₁` extended by `0` on `(-∞, σ₀)` from an extensible-segment
velocity `χ₁_ext`. -/
noncomputable def simpleInitialChi1 (σ₀ : ℝ) (χ₁_ext : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < σ₀ then 0 else χ₁_ext s

/-- Simple initial tension `N₀` equal to `τ` on `[σ₀, ∞)` and the Rankine–Hugoniot jump value on
`(-∞, σ₀)`. -/
noncomputable def simpleInitialN0 (p : StringParams) (σ₀ : ℝ) (χ₁_ext : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < σ₀ then p.τ + (χ₁_ext σ₀ / (p.N₁ - p.τ)) ^ 2 * (p.N₁ - p.τ) else p.τ

/-- Unfolding lemma for `simpleInitialChi0`. -/
theorem simpleInitialChi0_def (p : StringParams) (σ₀ s : ℝ) :
    simpleInitialChi0 p σ₀ s = if s ≤ σ₀ then p.N₁ * s else p.N₁ * σ₀ + p.τ * (s - σ₀) := (rfl)

/-- Unfolding lemma for `simpleInitialChi1`. -/
theorem simpleInitialChi1_def (σ₀ : ℝ) (χ₁_ext : ℝ → ℝ) (s : ℝ) :
    simpleInitialChi1 σ₀ χ₁_ext s = if s < σ₀ then 0 else χ₁_ext s := (rfl)

/-- Unfolding lemma for `simpleInitialN0`. -/
theorem simpleInitialN0_def (p : StringParams) (σ₀ : ℝ) (χ₁_ext : ℝ → ℝ) (s : ℝ) :
    simpleInitialN0 p σ₀ χ₁_ext s =
      if s < σ₀ then p.τ + (χ₁_ext σ₀ / (p.N₁ - p.τ)) ^ 2 * (p.N₁ - p.τ) else p.τ := (rfl)

/-- The simple initial data class constructed from `σ₀ > 0` and any `C¹` velocity `χ₁_ext` on
`[σ₀, ∞)` satisfying `χ₁_ext'(∞) = ζ` and `χ₁_ext(σ₀) > N₁ - τ` satisfies
`IsShockFrontInitialData`. -/
theorem simpleInitialData_isShockFrontInitialData (p : StringParams) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {χ₁_ext : ℝ → ℝ}
    (hχ₁_smooth : ContDiffOn ℝ 1 χ₁_ext (Set.Ici σ₀))
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁_ext (Set.Ici σ₀)) Filter.atTop (nhds p.ζ))
    (hχ₁_at_σ₀ : p.N₁ - p.τ < χ₁_ext σ₀) :
    IsShockFrontInitialData p (simpleInitialChi0 p σ₀) (simpleInitialChi1 σ₀ χ₁_ext)
      (simpleInitialN0 p σ₀ χ₁_ext) σ₀ := by
  let g0 : ℝ → ℝ := fun s ↦ p.N₁ * σ₀ + p.τ * (s - σ₀)
  have hχ₀_eq_g0 : Set.EqOn (simpleInitialChi0 p σ₀) g0 (Set.Ici σ₀) := by
    intro s hs
    rw [simpleInitialChi0_def]
    split_ifs with hle
    · have heq : s = σ₀ := le_antisymm hle hs
      subst heq
      simp [g0]
    · rfl
  have hχ₀_deriv : ∀ s ∈ Set.Ici σ₀,
      derivWithin (simpleInitialChi0 p σ₀) (Set.Ici σ₀) s = p.τ := by
    intro s hs
    have hd_g0 : HasDerivWithinAt g0 p.τ (Set.Ici σ₀) s := by
      have h1 : HasDerivWithinAt (fun x ↦ x - σ₀) 1 (Set.Ici σ₀) s :=
        (hasDerivWithinAt_id s (Set.Ici σ₀)).sub_const σ₀
      have h2 := (h1.const_mul p.τ).const_add (p.N₁ * σ₀)
      simpa [g0, mul_one] using h2
    rw [derivWithin_congr hχ₀_eq_g0 (hχ₀_eq_g0 hs)]
    exact hd_g0.derivWithin (uniqueDiffOn_Ici σ₀ s hs)
  have hχ₁_eq : Set.EqOn (simpleInitialChi1 σ₀ χ₁_ext) χ₁_ext (Set.Ici σ₀) := by
    intro s hs
    simp [simpleInitialChi1_def, not_lt.mpr hs]
  have hN₀_eq_const : Set.EqOn (simpleInitialN0 p σ₀ χ₁_ext) (fun _ ↦ p.τ) (Set.Ici σ₀) := by
    intro s hs
    simp [simpleInitialN0_def, not_lt.mpr hs]
  have hspeed : initialShockSpeed p (simpleInitialChi0 p σ₀) (simpleInitialChi1 σ₀ χ₁_ext) σ₀ =
      χ₁_ext σ₀ / (p.N₁ - p.τ) := by
    rw [initialShockSpeed_def, hχ₀_deriv σ₀ Set.self_mem_Ici, hχ₁_eq Set.self_mem_Ici]
  have hχ₀_cont : ContinuousOn (simpleInitialChi0 p σ₀) (Set.Ici 0) := by
    have hcont_all : Continuous (simpleInitialChi0 p σ₀) := by
      have h_eq : simpleInitialChi0 p σ₀ = fun s ↦
          if s ≤ σ₀ then p.N₁ * s else g0 s := by
        ext s
        exact simpleInitialChi0_def p σ₀ s
      rw [h_eq]
      refine Continuous.if_le (continuous_const.mul continuous_id)
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
        continuous_id continuous_const ?_
      intro s hs
      simp [g0, hs]
    exact hcont_all.continuousOn
  refine
    { hσ₀_pos := hσ₀
      hχ₀_cont := hχ₀_cont
      hχ₀_smooth := by
        have h_g0_smooth : ContDiffOn ℝ 2 g0 (Set.Ici σ₀) :=
          (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
        exact h_g0_smooth.congr hχ₀_eq_g0
      hχ₁_smooth := hχ₁_smooth.congr hχ₁_eq
      hN₀_smooth := contDiff_const.contDiffOn.congr hN₀_eq_const
      hN₀_eq := fun s hs ↦ by
        rw [hN₀_eq_const hs, hχ₀_deriv s hs]
      hN₀_bounds := fun s hs ↦ by
        rw [hN₀_eq_const hs]
        exact ⟨p.hη_lt_τ, p.hτ_lt_N₁⟩
      hχ₀'_lim := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
        exact (hχ₀_deriv s hs).symm
      hχ₁'_lim := by
        refine hχ₁'_lim.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
        exact (derivWithin_congr hχ₁_eq (hχ₁_eq hs)).symm
      hχ₀_at_σ₀ := by simp [simpleInitialChi0_def]
      hσ₁_gt_one := by
        rw [hspeed]
        exact (one_lt_div (sub_pos.mpr p.hτ_lt_N₁)).mpr hχ₁_at_σ₀
      hχ₀_inext := fun s hs ↦ by simp [simpleInitialChi0_def, hs.2]
      hχ₁_inext := fun s hs ↦ by simp [simpleInitialChi1_def, hs.2]
      hN₀_inext := fun s hs ↦ by
        rw [hspeed, hN₀_eq_const Set.self_mem_Ici]
        simp [simpleInitialN0_def, hs.2] }

/-- Non-vacuity witness: concrete classical shock front initial data for `ζ = 0`
(`StringParams.exampleZeroZeta`). -/
theorem exists_isShockFrontInitialData_zeroZeta :
    ∃ χ₀ χ₁ N₀ σ₀, IsShockFrontInitialData StringParams.exampleZeroZeta χ₀ χ₁ N₀ σ₀ := by
  refine ⟨simpleInitialChi0 StringParams.exampleZeroZeta 1,
    simpleInitialChi1 1 (fun _ ↦ 2),
    simpleInitialN0 StringParams.exampleZeroZeta 1 (fun _ ↦ 2), 1, ?_⟩
  apply simpleInitialData_isShockFrontInitialData StringParams.exampleZeroZeta one_pos
  · exact contDiff_const.contDiffOn
  · have hd : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ici 1) s = 0 :=
      fun s hs ↦ (hasDerivWithinAt_const s (Set.Ici 1) (2 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 1 s hs)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    rw [StringParams.exampleZeroZeta_ζ]
    exact (hd s hs).symm
  · simp only [StringParams.exampleZeroZeta_N₁, StringParams.exampleZeroZeta_τ]
    norm_num

/-- Non-vacuity witness: concrete classical shock front initial data for `ζ > 0`
(`StringParams.examplePosZeta`). -/
theorem exists_isShockFrontInitialData_posZeta :
    ∃ χ₀ χ₁ N₀ σ₀, IsShockFrontInitialData StringParams.examplePosZeta χ₀ χ₁ N₀ σ₀ := by
  let χ₁_ext : ℝ → ℝ := fun s ↦ s + 1
  refine ⟨simpleInitialChi0 StringParams.examplePosZeta 1,
    simpleInitialChi1 1 χ₁_ext,
    simpleInitialN0 StringParams.examplePosZeta 1 χ₁_ext, 1, ?_⟩
  apply simpleInitialData_isShockFrontInitialData StringParams.examplePosZeta one_pos
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · have hd : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin χ₁_ext (Set.Ici 1) s = 1 := fun s hs ↦ by
      have h := (hasDerivWithinAt_id s (Set.Ici (1 : ℝ))).add_const (1 : ℝ)
      exact h.derivWithin (uniqueDiffOn_Ici 1 s hs)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    rw [StringParams.examplePosZeta_ζ]
    exact (hd s hs).symm
  · simp only [StringParams.examplePosZeta_N₁, StringParams.examplePosZeta_τ, χ₁_ext]
    norm_num

/-- When `ζ > 0`, any `C¹` function `χ₁` on `[σ₀, ∞)` whose derivative tends to `ζ` as `s → ∞`
grows linearly and therefore cannot lie in `L^∞([0, ∞))`. -/
theorem not_memLp_top_of_tendsto_deriv_pos {σ₀ ζ : ℝ} (hσ₀ : 0 < σ₀) (hζ : 0 < ζ)
    {χ₁ : ℝ → ℝ} (hχ₁_smooth : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds ζ)) :
    ¬ MeasureTheory.MemLp χ₁ ⊤ (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) := by
  intro hmem
  have hlt_top : MeasureTheory.eLpNormEssSup χ₁
      (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) < ⊤ := by
    have h := hmem.eLpNorm_lt_top
    rwa [MeasureTheory.eLpNorm_exponent_top hmem.aestronglyMeasurable] at h
  rw [MeasureTheory.eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt_top
  rcases hlt_top with ⟨C, hC⟩
  have hC_ae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))), ‖χ₁ x‖ ≤ (C : ℝ) := by
    filter_upwards [hC] with x hx
    exact_mod_cast hx
  have hev : ∀ᶠ s in Filter.atTop, ζ / 2 < derivWithin χ₁ (Set.Ici σ₀) s :=
    hχ₁'_lim.eventually (Ioi_mem_nhds (half_lt_self hζ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max σ₀ R₀
  have hR_ge_σ₀ : σ₀ ≤ R := le_max_left σ₀ R₀
  have hR_ge_R₀ : R₀ ≤ R := le_max_right σ₀ R₀
  have hlin : ∀ s ≥ R, χ₁ R + (ζ / 2) * (s - R) ≤ χ₁ s := by
    intro s hs
    have hsub : Set.Icc R s ⊆ Set.Ici σ₀ := fun x hx ↦ le_trans hR_ge_σ₀ hx.1
    have hcont : ContinuousOn (fun x ↦ χ₁ x - (ζ / 2) * x) (Set.Icc R s) :=
      (hχ₁_smooth.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id)
    have hmono : MonotoneOn (fun x ↦ χ₁ x - (ζ / 2) * x) (Set.Icc R s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc R s) hcont
      · intro x hx
        rw [interior_Icc] at hx
        have hx_nhds : Set.Ici σ₀ ∈ 𝓝 x := Ici_mem_nhds (lt_of_le_of_lt hR_ge_σ₀ hx.1)
        have hdiff_at : DifferentiableAt ℝ χ₁ x :=
          (hχ₁_smooth.differentiableOn one_ne_zero x
            (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt hx_nhds
        exact (hdiff_at.sub (differentiableAt_id.const_mul (ζ / 2))).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_nhds : Set.Ici σ₀ ∈ 𝓝 x := Ici_mem_nhds (lt_of_le_of_lt hR_ge_σ₀ hx.1)
        have hdiff_at : DifferentiableAt ℝ χ₁ x :=
          (hχ₁_smooth.differentiableOn one_ne_zero x
            (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt hx_nhds
        have hd_eq : derivWithin χ₁ (Set.Ici σ₀) x = deriv χ₁ x :=
          derivWithin_of_mem_nhds hx_nhds
        have hd_sub : deriv (fun y ↦ χ₁ y - (ζ / 2) * y) x = deriv χ₁ x - ζ / 2 := by
          have h1 : HasDerivAt (fun y ↦ (ζ / 2) * y) (ζ / 2) x := by
            simpa using (hasDerivAt_id x).const_mul (ζ / 2)
          exact (hdiff_at.hasDerivAt.sub h1).deriv
        rw [hd_sub, ← hd_eq]
        have := hR₀ x (le_trans hR_ge_R₀ hx.1.le)
        linarith
    have hle := hmono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    linarith
  set M : ℝ := max R (R + (2 / ζ) * ((C : ℝ) + 1 - χ₁ R))
  have hM_ge_R : R ≤ M := le_max_left _ _
  have hM_nonneg : 0 ≤ M := le_trans (le_trans hσ₀.le hR_ge_σ₀) hM_ge_R
  have hIoo_sub : Set.Ioo M (M + 1) ⊆ Set.Ici (0 : ℝ) := fun x hx ↦
    le_trans hM_nonneg hx.1.le
  have hpos_meas : 0 < (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo M (M + 1)) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
    simp
  have hne_empty : ({x | x ∈ Set.Ioo M (M + 1) ∧ ‖χ₁ x‖ ≤ (C : ℝ)} : Set ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_compl : Set.Ioo M (M + 1) ⊆ {x | ¬ ‖χ₁ x‖ ≤ (C : ℝ)} := by
      intro x hx hle
      have : x ∈ ({x | x ∈ Set.Ioo M (M + 1) ∧ ‖χ₁ x‖ ≤ (C : ℝ)} : Set ℝ) := ⟨hx, hle⟩
      rw [hemp] at this
      exact this
    have hzero : (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo M (M + 1)) = 0 :=
      MeasureTheory.measure_mono_null hsub_compl hC_ae
    exact hpos_meas.ne' hzero
  rcases hne_empty with ⟨x, hx_mem, hx_bound⟩
  have hx_ge_R : R ≤ x := le_trans hM_ge_R hx_mem.1.le
  have hx_ge_M : M ≤ x := hx_mem.1.le
  have hx_lower : (C : ℝ) + 1 ≤ χ₁ x := by
    have h1 := hlin x hx_ge_R
    have h2 : (2 / ζ) * ((C : ℝ) + 1 - χ₁ R) ≤ x - R := by
      have : R + (2 / ζ) * ((C : ℝ) + 1 - χ₁ R) ≤ M := le_max_right _ _
      linarith
    have h3 : (ζ / 2) * ((2 / ζ) * ((C : ℝ) + 1 - χ₁ R)) ≤ (ζ / 2) * (x - R) :=
      mul_le_mul_of_nonneg_left h2 (half_pos hζ).le
    have hcancel : (ζ / 2) * ((2 / ζ) * ((C : ℝ) + 1 - χ₁ R)) = (C : ℝ) + 1 - χ₁ R := by
      field_simp [hζ.ne']
    linarith
  have hx_le_norm : χ₁ x ≤ ‖χ₁ x‖ := le_abs_self (χ₁ x)
  linarith

/-! ### 2. Classical Shock Solutions and Maximal Solutions (Definition 3.2) -/

/-- Definition 3.2 (`d:diss_solution`, `LongMotionSLStrings2.tex:983-1019`): a classical shock
solution `(χ, N)` with shock front `σ` on the closed time interval `[0, T]` for standing
parameters `p` and initial data `(χ₀, χ₁, N₀)` with initial shock front `σ₀`. -/
structure IsShockSolutionOn (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ T : ℝ)
    (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ) : Prop where
  /-- The time horizon `T` is strictly positive. -/
  hT_pos : 0 < T
  /-- Global continuity of the configuration `χ` on `[0, ∞) × [0, T]`. -/
  hχ_cont : ContinuousOn χ (Set.Ici 0 ×ˢ Set.Icc 0 T)
  /-- Regularity `σ ∈ C²([0, T])` of the shock front. -/
  hσ_smooth : ContDiffOn ℝ 2 σ (Set.Icc 0 T)
  /-- Initial position `σ(0) = σ₀` of the shock front. -/
  hσ_zero : σ 0 = σ₀
  /-- Lower bound `σ₀ ≤ σ(t)` on `[0, T]`. -/
  hσ_ge : ∀ t ∈ Set.Icc 0 T, σ₀ ≤ σ t
  /-- Regularity `χ ∈ C²(ℰ_σ)` on the extensible region. -/
  hχ_smooth : ContDiffOn ℝ 2 χ (extensibleRegion σ (Set.Icc 0 T))
  /-- Regularity `N ∈ C¹(ℰ_σ)` on the extensible region. -/
  hN_smooth : ContDiffOn ℝ 1 N (extensibleRegion σ (Set.Icc 0 T))
  /-- Constitutive law `N = χ_s` on the extensible region `ℰ_σ`. -/
  hN_eq : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T),
    N q = partialS (extensibleRegion σ (Set.Icc 0 T)) χ q
  /-- Extensible-region tension bounds `η < N(s, t) < N₁`. -/
  hN_bounds : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T), p.η < N q ∧ N q < p.N₁
  /-- Continuity compatibility `χ(σ(t), t) = N₁ σ(t)` along the shock front. -/
  hχ_front : ∀ t ∈ Set.Icc 0 T, χ (σ t, t) = p.N₁ * σ t
  /-- Shock front velocity law `σ'(t) = χ_t(σ(t)⁺, t) / (N₁ - N(σ(t)⁺, t))`. -/
  hσ_deriv : ∀ t ∈ Set.Icc 0 T,
    derivWithin σ (Set.Icc 0 T) t =
      partialT (extensibleRegion σ (Set.Icc 0 T)) χ (σ t, t) / (p.N₁ - N (σ t, t))
  /-- Generalized Lax entropy condition `σ'(t) > 1` on `[0, T]`. -/
  hσ_deriv_gt_one : ∀ t ∈ Set.Icc 0 T, 1 < derivWithin σ (Set.Icc 0 T) t
  /-- Inextensible-region configuration `χ(s, t) = N₁ s` on `ℐ_σ`. -/
  hχ_inext : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 (σ t), χ (s, t) = p.N₁ * s
  /-- Inextensible-region Rankine–Hugoniot tension on `0 ≤ s < σ(t)`. -/
  hN_inext : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Ico 0 (σ t),
    N (s, t) = N (σ t, t) + (derivWithin σ (Set.Icc 0 T) t) ^ 2 * (p.N₁ - N (σ t, t))
  /-- Wave equation `χ_{tt} = χ_{ss}` on the extensible region `ℰ_σ`. -/
  hwave : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T),
    partialT (extensibleRegion σ (Set.Icc 0 T))
      (partialT (extensibleRegion σ (Set.Icc 0 T)) χ) q =
    partialS (extensibleRegion σ (Set.Icc 0 T))
      (partialS (extensibleRegion σ (Set.Icc 0 T)) χ) q
  /-- Boundary condition at infinity `lim_{s → ∞} χ_s(s, t) = ζ t + τ`. -/
  hbc_inf : ∀ t ∈ Set.Icc 0 T,
    Filter.Tendsto (fun s ↦ partialS (extensibleRegion σ (Set.Icc 0 T)) χ (s, t))
      Filter.atTop (nhds (p.ζ * t + p.τ))
  /-- Initial configuration `χ(s, 0) = χ₀(s)` for `s ≥ σ₀`. -/
  hinit_χ : ∀ s ∈ Set.Ici σ₀, χ (s, 0) = χ₀ s
  /-- Initial velocity `χ_t(s, 0) = χ₁(s)` for `s ≥ σ₀`. -/
  hinit_χt : ∀ s ∈ Set.Ici σ₀,
    partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, 0) = χ₁ s

/-- A classical shock solution on the half-open time interval `[0, T)` for `T ∈ WithTop ℝ`:
`T > 0` and `(χ, N)` with shock front `σ` is a classical shock solution on `[0, t]` for every
`0 < t < T`. -/
def IsShockSolutionOnIco (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ : ℝ)
    (T : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ) : Prop :=
  (0 : WithTop ℝ) < T ∧
    ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ t χ N σ

/-- Unfolding lemma for `IsShockSolutionOnIco`. -/
theorem isShockSolutionOnIco_iff (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ : ℝ)
    (T : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ) :
    IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ ↔
      (0 : WithTop ℝ) < T ∧
        ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ t χ N σ :=
  (Iff.rfl)

/-- Constructor for `IsShockSolutionOnIco`. -/
theorem isShockSolutionOnIco_mk {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hT : (0 : WithTop ℝ) < T)
    (h : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ t χ N σ) :
    IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ :=
  ⟨hT, h⟩

/-- Positivity of the horizon `T` for a solution on `[0, T)`. -/
theorem IsShockSolutionOnIco.pos {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ) : (0 : WithTop ℝ) < T :=
  ((isShockSolutionOnIco_iff p χ₀ χ₁ N₀ σ₀ T χ N σ).mp h).1

/-- Restriction of a solution on `[0, T)` to any closed subinterval `[0, t]` with `0 < t < T`. -/
theorem IsShockSolutionOnIco.on_Icc {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ) {t : ℝ}
    (ht0 : 0 < t) (htT : (t : WithTop ℝ) < T) :
    IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ t χ N σ :=
  ((isShockSolutionOnIco_iff p χ₀ χ₁ N₀ σ₀ T χ N σ).mp h).2 t ht0 htT

/-- A maximal classical shock solution on `[0, T_+)`: a classical shock solution on `[0, T_+)`
whose horizon `T_+` dominates the existence time of any classical shock solution for the same
initial data. -/
def IsMaximalShockSolution (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ : ℝ)
    (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ) : Prop :=
  IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T_plus χ N σ ∧
    ∀ T' χ' N' σ', IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T' χ' N' σ' → T' ≤ T_plus

/-- Unfolding lemma for `IsMaximalShockSolution`. -/
theorem isMaximalShockSolution_iff (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ : ℝ)
    (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ) :
    IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ ↔
      IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T_plus χ N σ ∧
        ∀ T' χ' N' σ', IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T' χ' N' σ' → T' ≤ T_plus :=
  (Iff.rfl)

/-- Constructor for `IsMaximalShockSolution`. -/
theorem isMaximalShockSolution_mk {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T_plus χ N σ)
    (hmax : ∀ T' χ' N' σ', IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T' χ' N' σ' → T' ≤ T_plus) :
    IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ :=
  ⟨hsol, hmax⟩

/-- Underlying `[0, T_+)` solution for a maximal shock solution. -/
theorem IsMaximalShockSolution.isShockSolutionOnIco {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ) :
    IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T_plus χ N σ :=
  ((isMaximalShockSolution_iff p χ₀ χ₁ N₀ σ₀ T_plus χ N σ).mp h).1

/-- Maximality property: any shock solution on `[0, T')` satisfies `T' ≤ T_+`. -/
theorem IsMaximalShockSolution.le_of_isShockSolutionOnIco {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ)
    {T' : WithTop ℝ} {χ' N' : ℝ × ℝ → ℝ} {σ' : ℝ → ℝ}
    (h' : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T' χ' N' σ') :
    T' ≤ T_plus :=
  ((isMaximalShockSolution_iff p χ₀ χ₁ N₀ σ₀ T_plus χ N σ).mp h).2 T' χ' N' σ' h'

namespace IsShockSolutionOn

/-- The extensible region of a classical shock solution has the unique differentiability
property. -/
theorem uniqueDiffOn_extensible {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    UniqueDiffOn ℝ (extensibleRegion σ (Set.Icc 0 T)) :=
  uniqueDiffOn_extensibleRegion h.hT_pos (h.hσ_smooth.of_le (by norm_num))

/-- Initial configuration regularity `χ₀ ∈ C²([σ₀, ∞))` recovered from a classical shock
solution. -/
theorem contDiffOn_χ₀ {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀) := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (s, (0 : ℝ))) (Set.Ici σ₀)
      (extensibleRegion σ (Set.Icc 0 T)) := by
    intro s hs
    rw [mem_extensibleRegion]
    exact ⟨⟨le_rfl, h.hT_pos.le⟩, by simpa [h.hσ_zero] using hs⟩
  have hslice : ContDiff ℝ 2 (fun s : ℝ ↦ (s, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  exact (h.hχ_smooth.comp hslice.contDiffOn hmaps).congr fun s hs ↦ (h.hinit_χ s hs).symm

/-- Initial velocity regularity `χ₁ ∈ C¹([σ₀, ∞))` recovered from a classical shock
solution. -/
theorem contDiffOn_χ₁ {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀) := by
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ χ (extensibleRegion σ (Set.Icc 0 T)))
      (extensibleRegion σ (Set.Icc 0 T)) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    have hs := h.hχ_smooth
    rw [h2] at hs
    exact hs.fderivWithin h.uniqueDiffOn_extensible (by norm_num)
  have hT_c1 : ContDiffOn ℝ 1 (partialT (extensibleRegion σ (Set.Icc 0 T)) χ)
      (extensibleRegion σ (Set.Icc 0 T)) := by
    have heval : ContDiffOn ℝ 1 (fun q ↦ fderivWithin ℝ χ (extensibleRegion σ (Set.Icc 0 T)) q
        ((0 : ℝ), (1 : ℝ))) (extensibleRegion σ (Set.Icc 0 T)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hfd
    exact heval.congr fun q _ ↦ partialT_def _ _ _
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (s, (0 : ℝ))) (Set.Ici σ₀)
      (extensibleRegion σ (Set.Icc 0 T)) := by
    intro s hs
    rw [mem_extensibleRegion]
    exact ⟨⟨le_rfl, h.hT_pos.le⟩, by simpa [h.hσ_zero] using hs⟩
  have hslice : ContDiff ℝ 1 (fun s : ℝ ↦ (s, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  exact (hT_c1.comp hslice.contDiffOn hmaps).congr fun s hs ↦ (h.hinit_χt s hs).symm

/-- The shock front `σ` is strictly increasing on `[0, T]`. -/
theorem σ_strictMonoOn {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    StrictMonoOn σ (Set.Icc 0 T) := by
  have hσ_c1 : ContDiffOn ℝ 1 σ (Set.Icc 0 T) := h.hσ_smooth.of_le (by norm_num)
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) hσ_c1.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  have ht_nhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hd_eq : derivWithin σ (Set.Icc 0 T) t = deriv σ t := derivWithin_of_mem_nhds ht_nhds
  rw [← hd_eq]
  linarith [h.hσ_deriv_gt_one t (Set.Ioo_subset_Icc_self ht)]

/-- For every `t ∈ [0, T]`, `σ₀ ≤ σ(t) - t` (in fact `σ(t) - t` is strictly increasing). -/
theorem σ_sub_t_ge {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    σ₀ ≤ σ t - t := by
  have hσ_c1 : ContDiffOn ℝ 1 σ (Set.Icc 0 T) := h.hσ_smooth.of_le (by norm_num)
  have hmono : MonotoneOn (fun τ ↦ σ τ - τ) (Set.Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (hσ_c1.continuousOn.sub continuousOn_id)
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_nhds : Set.Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
      have hdiff_at : DifferentiableAt ℝ σ τ :=
        (hσ_c1.differentiableOn one_ne_zero τ
          (Set.Ioo_subset_Icc_self hτ)).differentiableAt hτ_nhds
      exact (hdiff_at.sub differentiableAt_id).differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_nhds : Set.Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
      have hdiff_at : DifferentiableAt ℝ σ τ :=
        (hσ_c1.differentiableOn one_ne_zero τ
          (Set.Ioo_subset_Icc_self hτ)).differentiableAt hτ_nhds
      have hd_eq : derivWithin σ (Set.Icc 0 T) τ = deriv σ τ := derivWithin_of_mem_nhds hτ_nhds
      have hsub_d : deriv (σ - id) τ = deriv σ τ - 1 :=
        (hdiff_at.hasDerivAt.sub (hasDerivAt_id τ)).deriv
      have h1 := h.hσ_deriv_gt_one τ (Set.Ioo_subset_Icc_self hτ)
      rw [hd_eq] at h1
      rw [hsub_d]
      linarith
  have hle := hmono ⟨le_rfl, h.hT_pos.le⟩ ht ht.1
  simpa [h.hσ_zero] using hle

/-- The extensible region of a classical shock solution is contained in the characteristic domain
`charDomain σ₀ (Icc 0 T)`. -/
theorem extensibleRegion_subset_charDomain {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    extensibleRegion σ (Set.Icc 0 T) ⊆ charDomain σ₀ (Set.Icc 0 T) := by
  rintro ⟨s, t⟩ hq
  rw [mem_extensibleRegion] at hq
  rcases hq with ⟨ht, hs⟩
  dsimp only at ht hs
  rw [mem_charDomain]
  refine ⟨ht, ?_⟩
  change σ₀ + t ≤ s
  linarith [h.σ_sub_t_ge ht]

/-- On the inextensible segment `[0, σ(t))`, the tension strictly exceeds `N₁`. -/
theorem N_inext_gt {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {s : ℝ} (hs : s ∈ Set.Ico 0 (σ t)) :
    p.N₁ < N (s, t) := by
  rw [h.hN_inext t ht s hs]
  have hlt : N (σ t, t) < p.N₁ :=
    (h.hN_bounds (σ t, t) (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)).2
  have hgt1 : 1 < derivWithin σ (Set.Icc 0 T) t := h.hσ_deriv_gt_one t ht
  exact (rankineHugoniotTension_unit_gt_iff hlt (by linarith)).mpr hgt1

/-- Uniqueness of the shock front curve `σ` for a given solution `(χ, N)` on `[0, T]` when
`0 < σ₀`. -/
theorem σ_unique {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ σ' : ℝ → ℝ} (hσ₀ : 0 < σ₀)
    (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    (h' : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    σ t = σ' t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem_inext : σ t ∈ Set.Ico 0 (σ' t) := ⟨le_trans hσ₀.le (h.hσ_ge t ht), hlt⟩
    have hgt_N₁ : p.N₁ < N (σ t, t) := h'.N_inext_gt ht hmem_inext
    have hlt_N₁ : N (σ t, t) < p.N₁ :=
      (h.hN_bounds (σ t, t) (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)).2
    linarith
  · have hmem_inext : σ' t ∈ Set.Ico 0 (σ t) := ⟨le_trans hσ₀.le (h'.hσ_ge t ht), hgt⟩
    have hgt_N₁ : p.N₁ < N (σ' t, t) := h.N_inext_gt ht hmem_inext
    have hlt_N₁ : N (σ' t, t) < p.N₁ :=
      (h'.hN_bounds (σ' t, t) (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)).2
    linarith

/-- Time-interval restriction: a classical shock solution on `[0, T₂]` restricts to a classical
shock solution on `[0, T₁]` for every `0 < T₁ ≤ T₂`. -/
theorem mono {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T₁ T₂ : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T₂ χ N σ)
    (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) :
    IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T₁ χ N σ := by
  have hIcc_sub : Set.Icc 0 T₁ ⊆ Set.Icc 0 T₂ := Set.Icc_subset_Icc_right hT₁₂
  have hE_sub : extensibleRegion σ (Set.Icc 0 T₁) ⊆ extensibleRegion σ (Set.Icc 0 T₂) := by
    intro q hq
    rw [mem_extensibleRegion] at hq ⊢
    exact ⟨hIcc_sub hq.1, hq.2⟩
  have hσ_smooth₁ : ContDiffOn ℝ 2 σ (Set.Icc 0 T₁) := h.hσ_smooth.mono hIcc_sub
  have hE_uniq₁ : UniqueDiffOn ℝ (extensibleRegion σ (Set.Icc 0 T₁)) :=
    uniqueDiffOn_extensibleRegion hT₁ (hσ_smooth₁.of_le (by norm_num))
  have hE_uniq₂ : UniqueDiffOn ℝ (extensibleRegion σ (Set.Icc 0 T₂)) :=
    h.uniqueDiffOn_extensible
  have hχ_c1 : ContDiffOn ℝ 1 χ (extensibleRegion σ (Set.Icc 0 T₂)) :=
    h.hχ_smooth.of_le (by norm_num)
  have hχ_diff₂ : DifferentiableOn ℝ χ (extensibleRegion σ (Set.Icc 0 T₂)) :=
    hχ_c1.differentiableOn one_ne_zero
  have hσ_deriv_eq : ∀ t ∈ Set.Icc 0 T₁,
      derivWithin σ (Set.Icc 0 T₁) t = derivWithin σ (Set.Icc 0 T₂) t := fun t ht ↦
    derivWithin_subset hIcc_sub (uniqueDiffOn_Icc hT₁ t ht)
      ((h.hσ_smooth.of_le (by norm_num)).differentiableOn one_ne_zero t (hIcc_sub ht))
  have hpartialS_eq : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T₁),
      partialS (extensibleRegion σ (Set.Icc 0 T₁)) χ q =
        partialS (extensibleRegion σ (Set.Icc 0 T₂)) χ q := fun q hq ↦
    partialS_mono hE_sub (hE_uniq₁ q hq) (hχ_diff₂ q (hE_sub hq))
  have hpartialT_eq : ∀ q ∈ extensibleRegion σ (Set.Icc 0 T₁),
      partialT (extensibleRegion σ (Set.Icc 0 T₁)) χ q =
        partialT (extensibleRegion σ (Set.Icc 0 T₂)) χ q := fun q hq ↦
    partialT_mono hE_sub (hE_uniq₁ q hq) (hχ_diff₂ q (hE_sub hq))
  have hfd_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ χ (extensibleRegion σ (Set.Icc 0 T₂)))
      (extensibleRegion σ (Set.Icc 0 T₂)) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    have hχ_s := h.hχ_smooth
    rw [h2] at hχ_s
    exact hχ_s.fderivWithin hE_uniq₂ (by norm_num)
  have hpartialS_diff₂ : DifferentiableOn ℝ
      (partialS (extensibleRegion σ (Set.Icc 0 T₂)) χ) (extensibleRegion σ (Set.Icc 0 T₂)) := by
    have heval : ContDiff ℝ 1 (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff
    have hc : DifferentiableOn ℝ (fun q ↦ fderivWithin ℝ χ (extensibleRegion σ (Set.Icc 0 T₂))
        q ((1 : ℝ), (0 : ℝ))) (extensibleRegion σ (Set.Icc 0 T₂)) :=
      (heval.comp_contDiffOn hfd_c1).differentiableOn one_ne_zero
    exact hc.congr fun q _ ↦ partialS_def _ _ _
  have hpartialT_diff₂ : DifferentiableOn ℝ
      (partialT (extensibleRegion σ (Set.Icc 0 T₂)) χ) (extensibleRegion σ (Set.Icc 0 T₂)) := by
    have heval : ContDiff ℝ 1 (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff
    have hc : DifferentiableOn ℝ (fun q ↦ fderivWithin ℝ χ (extensibleRegion σ (Set.Icc 0 T₂))
        q ((0 : ℝ), (1 : ℝ))) (extensibleRegion σ (Set.Icc 0 T₂)) :=
      (heval.comp_contDiffOn hfd_c1).differentiableOn one_ne_zero
    exact hc.congr fun q _ ↦ partialT_def _ _ _
  refine
    { hT_pos := hT₁
      hχ_cont := h.hχ_cont.mono (Set.prod_mono Subset.rfl hIcc_sub)
      hσ_smooth := hσ_smooth₁
      hσ_zero := h.hσ_zero
      hσ_ge := fun t ht ↦ h.hσ_ge t (hIcc_sub ht)
      hχ_smooth := h.hχ_smooth.mono hE_sub
      hN_smooth := h.hN_smooth.mono hE_sub
      hN_eq := fun q hq ↦ by
        rw [hpartialS_eq q hq]
        exact h.hN_eq q (hE_sub hq)
      hN_bounds := fun q hq ↦ h.hN_bounds q (hE_sub hq)
      hχ_front := fun t ht ↦ h.hχ_front t (hIcc_sub ht)
      hσ_deriv := fun t ht ↦ by
        rw [hσ_deriv_eq t ht,
          hpartialT_eq (σ t, t) (mem_extensibleRegion.mpr ⟨ht, le_rfl⟩)]
        exact h.hσ_deriv t (hIcc_sub ht)
      hσ_deriv_gt_one := fun t ht ↦ by
        rw [hσ_deriv_eq t ht]
        exact h.hσ_deriv_gt_one t (hIcc_sub ht)
      hχ_inext := fun t ht s hs ↦ h.hχ_inext t (hIcc_sub ht) s hs
      hN_inext := fun t ht s hs ↦ by
        rw [hσ_deriv_eq t ht]
        exact h.hN_inext t (hIcc_sub ht) s hs
      hwave := fun q hq ↦ by
        have hTT : partialT (extensibleRegion σ (Set.Icc 0 T₁))
            (partialT (extensibleRegion σ (Set.Icc 0 T₁)) χ) q =
            partialT (extensibleRegion σ (Set.Icc 0 T₂))
            (partialT (extensibleRegion σ (Set.Icc 0 T₂)) χ) q := by
          rw [partialT_congrOn hpartialT_eq hq]
          exact partialT_mono hE_sub (hE_uniq₁ q hq) (hpartialT_diff₂ q (hE_sub hq))
        have hSS : partialS (extensibleRegion σ (Set.Icc 0 T₁))
            (partialS (extensibleRegion σ (Set.Icc 0 T₁)) χ) q =
            partialS (extensibleRegion σ (Set.Icc 0 T₂))
            (partialS (extensibleRegion σ (Set.Icc 0 T₂)) χ) q := by
          rw [partialS_congrOn hpartialS_eq hq]
          exact partialS_mono hE_sub (hE_uniq₁ q hq) (hpartialS_diff₂ q (hE_sub hq))
        rw [hTT, hSS]
        exact h.hwave q (hE_sub hq)
      hbc_inf := fun t ht ↦ by
        refine (h.hbc_inf t (hIcc_sub ht)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (σ t)] with s hs
        exact (hpartialS_eq (s, t) (by rw [mem_extensibleRegion]; exact ⟨ht, hs⟩)).symm
      hinit_χ := h.hinit_χ
      hinit_χt := fun s hs ↦ by
        have hq : (s, (0 : ℝ)) ∈ extensibleRegion σ (Set.Icc 0 T₁) := by
          rw [mem_extensibleRegion]
          refine ⟨⟨le_rfl, hT₁.le⟩, ?_⟩
          simpa [h.hσ_zero] using hs
        rw [hpartialT_eq (s, 0) hq]
        exact h.hinit_χt s hs }

/-- Any classical shock solution on `[0, T]` satisfies `(T : WithTop ℝ) ≤ p.finalTime`. -/
theorem le_finalTime {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} (h : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    (T : WithTop ℝ) ≤ p.finalTime := by
  by_cases hζ : p.ζ = 0
  · rw [p.finalTime_of_ζ_eq_zero hζ]
    exact le_top
  · have hpos : 0 < p.ζ := lt_of_le_of_ne p.hζ_nonneg (Ne.symm hζ)
    rw [p.finalTime_of_ζ_pos hpos, WithTop.coe_le_coe, StringParams.blowupTime_def]
    have hT_mem : T ∈ Set.Icc 0 T := ⟨h.hT_pos.le, le_rfl⟩
    have hlim := h.hbc_inf T hT_mem
    have hle : p.ζ * T + p.τ ≤ p.N₁ := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop (σ T)] with s hs
      have hq : (s, T) ∈ extensibleRegion σ (Set.Icc 0 T) := by
        rw [mem_extensibleRegion]
        exact ⟨hT_mem, hs⟩
      rw [← h.hN_eq (s, T) hq]
      exact (h.hN_bounds (s, T) hq).2.le
    rw [le_div_iff₀ hpos]
    linarith

end IsShockSolutionOn

namespace IsShockSolutionOnIco

/-- Any classical shock solution on `[0, T)` satisfies `T ≤ p.finalTime`. -/
theorem le_finalTime {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    T ≤ p.finalTime := by
  by_cases hζ : p.ζ = 0
  · rw [p.finalTime_of_ζ_eq_zero hζ]
    exact le_top
  · have hpos : 0 < p.ζ := lt_of_le_of_ne p.hζ_nonneg (Ne.symm hζ)
    rw [p.finalTime_of_ζ_pos hpos]
    cases T with
    | top =>
      exfalso
      have hbig : 0 < p.blowupTime + 1 := by linarith [p.blowupTime_pos hpos]
      have hsol := h.on_Icc hbig (WithTop.coe_lt_top _)
      have hle := hsol.le_finalTime
      rw [p.finalTime_of_ζ_pos hpos, WithTop.coe_le_coe] at hle
      linarith
    | coe t =>
      rw [WithTop.coe_le_coe]
      by_contra hgt
      push Not at hgt
      set mid : ℝ := (p.blowupTime + t) / 2
      have hmid_pos : 0 < mid := by
        dsimp only [mid]
        linarith [p.blowupTime_pos hpos]
      have hmid_lt : (mid : WithTop ℝ) < (t : WithTop ℝ) := by
        apply WithTop.coe_lt_coe.mpr
        dsimp only [mid]
        linarith
      have hsol := h.on_Icc hmid_pos hmid_lt
      have hle := hsol.le_finalTime
      rw [p.finalTime_of_ζ_pos hpos, WithTop.coe_le_coe] at hle
      dsimp only [mid] at hle
      linarith

end IsShockSolutionOnIco

namespace IsMaximalShockSolution

/-- Any maximal classical shock solution has maximal horizon `T_+ ≤ p.finalTime`. -/
theorem le_finalTime {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ) :
    T_plus ≤ p.finalTime :=
  h.isShockSolutionOnIco.le_finalTime

/-- Uniqueness of the maximal time of existence `T_+` for given initial data `(χ₀, χ₁, N₀)`. -/
theorem unique_finalTime {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T₁ T₂ : WithTop ℝ} {χ₁' N₁' χ₂' N₂' : ℝ × ℝ → ℝ} {σ₁' σ₂' : ℝ → ℝ}
    (h₁ : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T₁ χ₁' N₁' σ₁')
    (h₂ : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T₂ χ₂' N₂' σ₂') :
    T₁ = T₂ :=
  le_antisymm (h₂.le_of_isShockSolutionOnIco h₁.isShockSolutionOnIco)
    (h₁.le_of_isShockSolutionOnIco h₂.isShockSolutionOnIco)

end IsMaximalShockSolution

end

end Papers.arxiv_2102_07600
