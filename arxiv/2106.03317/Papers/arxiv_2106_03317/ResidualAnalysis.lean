module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian B. M. Bosma, Francois P. Hamon,
   Brad T. Mallison, Hamdi A. Tchelepi, "Smooth Implicit Hybrid Upwinding for Compositional
   Multiphase Flow in Porous Media", arXiv:2106.03317 (v1), https://arxiv.org/abs/2106.03317,
   DOI: https://doi.org/10.1016/j.cma.2021.114288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03317.FluxFormulations
public import Papers.arxiv_2106_03317.GoverningEquations
public import Papers.arxiv_2106_03317.HybridUpwinding
public import Papers.arxiv_2106_03317.WeightedAveraging

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coupled WA-HU Schemes, Kink Analysis, and Continuous Newton Paths

Formalization of the coupled Weighted-Averaging Hybrid-Upwinding schemes in Total Velocity
(`WA-HU TV`) and Total Mass (`WA-HU TM`) formulations, derivative kink vs. smoothness and downwind
saturation curvature comparisons, capillary flip regularity vs. compressible/compositional kinks,
one-cell volume-balance (`u_t = 0`) vs. mass-balance (`f_t ≠ 0`) separation, continuous Newton
(Davidenko) homotopy paths, and the Section 5 one-cell water–gas benchmark from Sections 4 and 5 of
Sebastian B. M. Bosma, François P. Hamon, Brad T. Mallison, and Hamdi A. Tchelepi, *Smooth Implicit
Hybrid Upwinding for Compositional Multiphase Flow in Porous Media* (`arXiv:2106.03317v1`).

## Main declarations (`Papers.arxiv_2106_03317`)

- **Coupled `WA-HU TV` and `WA-HU TM` schemes**: `wahuTvPhaseVelocity`, `wahuTvComponentFlux`,
  `wahuTmPhaseMassFlux`, `wahuTmComponentFlux`, `sum_wahuTvPhaseVelocity_eq_waTotalVelocity`,
  `sum_wahuTmPhaseMassFlux_eq_waTotalMassFlux`, `sum_wahuTmComponentFlux_eq_waTotalMassFlux`,
  `wahuTvPhaseVelocity_skew`, `wahuTvComponentFlux_skew`, `wahuTmPhaseMassFlux_skew`,
  `wahuTmComponentFlux_skew`, `wahuTvPhaseVelocity_same_eq_standardPhaseVelocity`,
  `wahuTvComponentFlux_same_eq_standardComponentFlux`, `wahuTmPhaseMassFlux_same_eq_standard`,
  `wahuTmComponentFlux_same_eq_standardComponentFlux`.
- **PPU kinks, downwind curvature, and capillary flips**: `hasDerivWithinAt_ppuPhaseVelocity_Ici`,
  `hasDerivWithinAt_ppuPhaseVelocity_Iic`, `not_differentiableAt_ppuPhaseVelocity`,
  `not_differentiableAt_ppu_totalVelocity`, `not_differentiableAt_ppu_totalVelocity_coupled`,
  `ppu_kink_vs_wa_smooth_coupled`, `deriv_ppuMobility_downwind`, `deriv_deriv_ppuMobility_downwind`,
  `deriv_ppuMobility_downwind_of_pos`, `deriv_deriv_waMobility_half_downwind`,
  `deriv_deriv_waMobility_zero_gamma_downwind`, `hasDerivAt_upwindSelect_mul_of_eq`,
  `hasDerivAt_capillaryFlip_symm`, `differentiableAt_capillaryFlip_symm`,
  `hasDerivAt_twoPhase_huCapillaryTerm_at_eq`,
  `not_differentiableAt_twoPhase_huTmCapillaryTerm_at_eq`,
  `not_differentiableAt_twoPhase_huTmCapillaryTerm_of_rhoW_ne`,
  `not_differentiableAt_upwindSelect_mul_of_ne`, `not_differentiableAt_upwindSelect_const_mul`.
- **Volume-balance vs. mass-balance separation and continuous Newton paths**:
  `sum_phaseVelocity_eq_zero_of_incompressible_oneCell`,
  `twoPhase_totalMassFlux_ne_zero_of_volumeBalance`,
  `twoPhase_incompressible_oneCell_tv_vs_tm_separation`, `IsContinuousNewtonPathOn`,
  `isContinuousNewtonPathOn_iff`, `IsContinuousNewtonPathOn.mono`,
  `IsContinuousNewtonPathOn.residual_eq_exp_smul`, `IsContinuousNewtonPathOn.norm_residual_eq`,
  `IsContinuousNewtonPathOn.tendsto_norm_residual_atTop`.
- **Section 5 one-cell water–gas setup and joint witnesses**: `sec5RhoL`, `sec5RhoR`,
  `sec5PhaseMobility`, `sec5ScalingGamma`, `sec5GravDiff`, `sec5WaTotalVelocity`,
  `sec5PpuTotalVelocity`, `sec5OneCellResidual`, `sec5_sum_phaseMobility_pos`,
  `contDiff_sec5WaTotalVelocity`, `strictMono_sec5WaTotalVelocity`,
  `contDiffAt_sec5WaTotalVelocity_spline`, `differentiableAt_sec5WaTotalVelocity_spline`,
  `not_differentiableAt_sec5PpuTotalVelocity_waterFlip`, `sec5_oneCell_analysis_witness`,
  `curved_continuousNewtonPath_witness`.

## Source correspondence

- `4FluidPropertyTreatment.tex`
  (``, lines 4–24, ``): coupled
  `WA-HU` fractional-flow discretizations in `TV` and `TM` formulations, phase and component
  conservation, interface skew-symmetry, and homogeneous consistency with standard Darcy fluxes.
- `5Analysis.tex` (``, lines 1–72;
  ``, ``, ``): one-cell
  water–gas proxy setup, `PPU` slope kinks at phase-potential flips vs. $C^\infty$ smoothness of
  `WA`, co-current downwind linearity of `PPU` vs. arithmetic-averaging curvature, capillary-flip
  $C^1$ regularity in `TV` vs. density/composition kinks, gravity-segregation volume balance
  (`u_t = 0`) vs. `f_t ≠ 0`, and continuous Newton paths with exponential $L^2$ residual decay.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_03317

open Filter Set Topology

/-! ### 1. Coupled WA-HU Total Velocity and Total Mass Flux Schemes -/

section CoupledWAHU
variable {ιP : Type*}

/-- Coupled `WA-HU TV` phase velocity combining `waTotalVelocity` with Hybrid Upwinding. -/
def wahuTvPhaseVelocity (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) : ℝ :=
  let ut := waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ
  huTvPhaseVelocity phases T ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m))
    (huGravityMobility phases lamI lamJ gDiff) (huCapillaryMobility phases lamI lamJ pcapDiff)
    gDiff pcapDiff l
theorem wahuTvPhaseVelocity_def (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) :
    wahuTvPhaseVelocity phases T refGrav γ refCap lamI lamJ gDiff pcapDiff ΔΦ l =
      let ut := waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ
      huTvPhaseVelocity phases T ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m))
        (huGravityMobility phases lamI lamJ gDiff) (huCapillaryMobility phases lamI lamJ pcapDiff)
        gDiff pcapDiff l := rfl
@[simp, grind =] theorem wahuTvPhaseVelocity_empty (T refGrav : ℝ)
    (γ refCap lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) :
    wahuTvPhaseVelocity (∅ : Finset ιP) T refGrav γ refCap lamI lamJ gDiff pcapDiff ΔΦ l = 0 := by
  simp [wahuTvPhaseVelocity_def]
@[simp, grind =] theorem wahuTvPhaseVelocity_zero_trans (phases : Finset ιP) (refGrav : ℝ)
    (γ refCap lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) :
    wahuTvPhaseVelocity phases 0 refGrav γ refCap lamI lamJ gDiff pcapDiff ΔΦ l = 0 := by
  simp [wahuTvPhaseVelocity_def, huTvPhaseVelocity_def, huGravityTerm_def, huCapillaryTerm_def]
/-- Coupled `WA-HU TV` component flux with term-by-term upwinding driven by `waTotalVelocity`. -/
def wahuTvComponentFlux (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) : ℝ :=
  let ut := waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ
  huTvComponentFlux phases xI xJ ρI ρJ
    (huViscousTerm phases ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m)))
    (huGravityTerm phases T (huGravityMobility phases lamI lamJ gDiff) gDiff)
    (huCapillaryTerm phases T (huCapillaryMobility phases lamI lamJ pcapDiff) pcapDiff)
theorem wahuTvComponentFlux_def (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) :
    wahuTvComponentFlux phases T refGrav γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ =
      let ut := waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ
      huTvComponentFlux phases xI xJ ρI ρJ
        (huViscousTerm phases ut (fun m ↦ huViscousMobility ut (lamI m) (lamJ m)))
        (huGravityTerm phases T (huGravityMobility phases lamI lamJ gDiff) gDiff)
        (huCapillaryTerm phases T (huCapillaryMobility phases lamI lamJ pcapDiff) pcapDiff) := rfl
@[simp, grind =] theorem wahuTvComponentFlux_empty (T refGrav : ℝ)
    (γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) :
    wahuTvComponentFlux (∅ : Finset ιP) T refGrav γ refCap xI xJ ρI ρJ lamI lamJ
      gDiff pcapDiff ΔΦ = 0 := by simp [wahuTvComponentFlux_def]
@[simp, grind =] theorem wahuTvComponentFlux_zero_trans (phases : Finset ιP) (refGrav : ℝ)
    (γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) :
    wahuTvComponentFlux phases 0 refGrav γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ = 0 := by
  simp [wahuTvComponentFlux_def, huTvComponentFlux_def, huGravityTerm_def, huCapillaryTerm_def]
/-- Coupled `WA-HU TM` phase mass flux combining `waTotalMassFlux` with Hybrid Upwinding. -/
def wahuTmPhaseMassFlux (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) : ℝ :=
  let ft := waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ
  huTmPhaseMassFlux phases T ft (fun m ↦ huViscousMobility ft (ΛI m) (ΛJ m))
    (huGravityMobility phases ΛI ΛJ gDiff) (huCapillaryMobility phases ΛI ΛJ pcapDiff)
    gDiff pcapDiff l
theorem wahuTmPhaseMassFlux_def (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) :
    wahuTmPhaseMassFlux phases T refGrav γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ l =
      let ft := waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ
      huTmPhaseMassFlux phases T ft (fun m ↦ huViscousMobility ft (ΛI m) (ΛJ m))
        (huGravityMobility phases ΛI ΛJ gDiff) (huCapillaryMobility phases ΛI ΛJ pcapDiff)
        gDiff pcapDiff l := rfl
@[simp, grind =] theorem wahuTmPhaseMassFlux_empty (T refGrav : ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) :
    wahuTmPhaseMassFlux (∅ : Finset ιP) T refGrav γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ l = 0 := by
  simp [wahuTmPhaseMassFlux_def]
@[simp, grind =] theorem wahuTmPhaseMassFlux_zero_trans (phases : Finset ιP) (refGrav : ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) (l : ιP) :
    wahuTmPhaseMassFlux phases 0 refGrav γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ l = 0 := by
  simp [wahuTmPhaseMassFlux_def, huTmPhaseMassFlux_def, huTmGravityTerm_def, huTmCapillaryTerm_def]
/-- Coupled `WA-HU TM` component flux with term-by-term upwinding driven by `waTotalMassFlux`. -/
def wahuTmComponentFlux (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) : ℝ :=
  let ft := waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ
  huTmComponentFlux phases xI xJ
    (huTmViscousTerm phases ft (fun m ↦ huViscousMobility ft (ΛI m) (ΛJ m)))
    (huTmGravityTerm phases T (huGravityMobility phases ΛI ΛJ gDiff) gDiff)
    (huTmCapillaryTerm phases T (huCapillaryMobility phases ΛI ΛJ pcapDiff) pcapDiff)
theorem wahuTmComponentFlux_def (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) :
    wahuTmComponentFlux phases T refGrav γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ =
      let ft := waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ
      huTmComponentFlux phases xI xJ
        (huTmViscousTerm phases ft (fun m ↦ huViscousMobility ft (ΛI m) (ΛJ m)))
        (huTmGravityTerm phases T (huGravityMobility phases ΛI ΛJ gDiff) gDiff)
        (huTmCapillaryTerm phases T (huCapillaryMobility phases ΛI ΛJ pcapDiff) pcapDiff) := rfl
@[simp, grind =] theorem wahuTmComponentFlux_empty (T refGrav : ℝ)
    (γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) :
    wahuTmComponentFlux (∅ : Finset ιP) T refGrav γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ = 0 := by
  simp [wahuTmComponentFlux_def]
@[simp, grind =] theorem wahuTmComponentFlux_zero_trans (phases : Finset ιP) (refGrav : ℝ)
    (γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) :
    wahuTmComponentFlux phases 0 refGrav γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ = 0 := by
  simp [wahuTmComponentFlux_def, huTmComponentFlux_def, huTmGravityTerm_def, huTmCapillaryTerm_def]

/-- Total-velocity conservation for `WA-HU TV` when total viscous transport mobility is nonzero. -/
theorem sum_wahuTvPhaseVelocity_eq_waTotalVelocity (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hlamV : totalMobility phases (fun m ↦ huViscousMobility
      (waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ) (lamI m) (lamJ m)) ≠ 0) :
    ∑ l ∈ phases, wahuTvPhaseVelocity phases T refGrav γ refCap lamI lamJ gDiff pcapDiff ΔΦ l =
      waTotalVelocity phases T refGrav γ refCap lamI lamJ ΔΦ := by
  simp only [wahuTvPhaseVelocity_def]
  exact sum_huTvPhaseVelocity_eq_ut phases T _ _ _ _ gDiff pcapDiff hlamV
/-- Phase-mass-flux conservation for `WA-HU TM` when total viscous mass mobility is nonzero. -/
theorem sum_wahuTmPhaseMassFlux_eq_waTotalMassFlux (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hΛV : totalMassMobility phases (fun m ↦ huViscousMobility
      (waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ) (ΛI m) (ΛJ m)) ≠ 0) :
    ∑ l ∈ phases, wahuTmPhaseMassFlux phases T refGrav γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ l =
      waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ := by
  simp only [wahuTmPhaseMassFlux_def]
  exact sum_huTmPhaseMassFlux_eq_ft phases T _ _ _ _ gDiff pcapDiff hΛV
/-- End-to-end discrete total-mass conservation across components for `WA-HU TM` under unity
composition closures in cells $i$ and $j$ and nonzero total viscous mass mobility. -/
theorem sum_wahuTmComponentFlux_eq_waTotalMassFlux {ιC : Type*} (comps : Finset ιC)
    (phases : Finset ιP) (T refGrav : ℝ) (xI xJ : ιC → ιP → ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hxI : ∀ l ∈ phases, ∑ c ∈ comps, xI c l = 1) (hxJ : ∀ l ∈ phases, ∑ c ∈ comps, xJ c l = 1)
    (hΛV : totalMassMobility phases (fun m ↦ huViscousMobility
      (waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ) (ΛI m) (ΛJ m)) ≠ 0) :
    ∑ c ∈ comps,
      wahuTmComponentFlux phases T refGrav γ refCap (xI c) (xJ c) ΛI ΛJ gDiff pcapDiff ΔΦ =
      waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ := by
  simp only [wahuTmComponentFlux_def]
  exact sum_huTmComponentFlux_eq_ft comps phases T _ xI xJ _ _ _ gDiff pcapDiff hxI hxJ hΛV

private lemma huTmGravityTerm_eq_huGravityTerm (phases : Finset ιP) (T : ℝ)
    (ΛG gDiff : ιP → ℝ) (l : ιP) :
    huTmGravityTerm phases T ΛG gDiff l = huGravityTerm phases T ΛG gDiff l := by
  rw [huTmGravityTerm_def, huGravityTerm_def, totalMassMobility_def, totalMobility_def]
private lemma huTmCapillaryTerm_eq_huCapillaryTerm (phases : Finset ιP) (T : ℝ)
    (ΛC pcapDiff : ιP → ℝ) (l : ιP) :
    huTmCapillaryTerm phases T ΛC pcapDiff l = huCapillaryTerm phases T ΛC pcapDiff l := by
  rw [huTmCapillaryTerm_def, huCapillaryTerm_def, totalMassMobility_def, totalMobility_def]

/-- Exact interface skew-symmetry of `wahuTvPhaseVelocity` under cell reversal whenever
`huGravityParam` and `huCapillaryParam` are nonzero across `phases`. -/
theorem wahuTvPhaseVelocity_skew (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ) {l : ιP} (hl : l ∈ phases)
    (hωG : ∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0)
    (hωC : ∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0) :
    wahuTvPhaseVelocity phases T (-refGrav) γ refCap lamJ lamI
      (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) l =
      -wahuTvPhaseVelocity phases T refGrav γ refCap lamI lamJ gDiff pcapDiff ΔΦ l := by
  rw [wahuTvPhaseVelocity_def, wahuTvPhaseVelocity_def]; dsimp only; rw [waTotalVelocity_skew]
  exact huTvPhaseVelocity_skew phases T _ lamI lamJ gDiff pcapDiff hl hωG hωC
/-- Exact interface skew-symmetry of `wahuTvComponentFlux` under cell reversal whenever
`huGravityParam` and `huCapillaryParam` are nonzero across `phases`. -/
theorem wahuTvComponentFlux_skew (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hωG : ∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0)
    (hωC : ∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0) :
    wahuTvComponentFlux phases T (-refGrav) γ refCap xJ xI ρJ ρI lamJ lamI
      (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) =
      -wahuTvComponentFlux phases T refGrav γ refCap xI xJ ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ := by
  rw [wahuTvComponentFlux_def, wahuTvComponentFlux_def]; dsimp only; rw [waTotalVelocity_skew]
  exact huTvComponentFlux_hu_skew phases T _ xI xJ ρI ρJ lamI lamJ gDiff pcapDiff hωG hωC
/-- Exact interface skew-symmetry of `wahuTmPhaseMassFlux` under cell reversal whenever
mass-mobility `huGravityParam` and `huCapillaryParam` are nonzero across `phases`. -/
theorem wahuTmPhaseMassFlux_skew (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ) {l : ιP} (hl : l ∈ phases)
    (hωG : ∀ m ∈ phases, huGravityParam phases ΛI ΛJ gDiff m ≠ 0)
    (hωC : ∀ m ∈ phases, huCapillaryParam phases ΛI ΛJ pcapDiff m ≠ 0) :
    wahuTmPhaseMassFlux phases T (-refGrav) γ refCap ΛJ ΛI
      (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) l =
      -wahuTmPhaseMassFlux phases T refGrav γ refCap ΛI ΛJ gDiff pcapDiff ΔΦ l := by
  set ft := waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ
  rw [wahuTmPhaseMassFlux_def, wahuTmPhaseMassFlux_def]; dsimp only
  rw [waTotalMassFlux_skew phases T refGrav γ refCap ΛI ΛJ ΔΦ,
    huTmPhaseMassFlux_def, huTmPhaseMassFlux_def]
  simp only [huViscousMobility_def, huTmGravityTerm_eq_huGravityTerm,
    huTmCapillaryTerm_eq_huCapillaryTerm]
  rw [huTmViscousTerm_skew phases ft ΛI ΛJ l, huGravityTerm_skew phases T ΛI ΛJ gDiff hl hωG,
    huCapillaryTerm_skew phases T ΛI ΛJ pcapDiff hl hωC]; ring
/-- Exact interface skew-symmetry of `wahuTmComponentFlux` under cell reversal whenever
mass-mobility `huGravityParam` and `huCapillaryParam` are nonzero across `phases`. -/
theorem wahuTmComponentFlux_skew (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hωG : ∀ m ∈ phases, huGravityParam phases ΛI ΛJ gDiff m ≠ 0)
    (hωC : ∀ m ∈ phases, huCapillaryParam phases ΛI ΛJ pcapDiff m ≠ 0) :
    wahuTmComponentFlux phases T (-refGrav) γ refCap xJ xI ΛJ ΛI
      (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) =
      -wahuTmComponentFlux phases T refGrav γ refCap xI xJ ΛI ΛJ gDiff pcapDiff ΔΦ := by
  set ft := waTotalMassFlux phases T refGrav γ refCap ΛI ΛJ ΔΦ
  rw [wahuTmComponentFlux_def, wahuTmComponentFlux_def]; dsimp only
  rw [waTotalMassFlux_skew phases T refGrav γ refCap ΛI ΛJ ΔΦ]
  refine huTmComponentFlux_skew phases xI xJ _ _ _ _ _ _
    (fun m _ ↦ by simp only [huViscousMobility_def]; exact huTmViscousTerm_skew phases ft ΛI ΛJ m)
    (fun m hm ↦ by
      rw [huTmGravityTerm_eq_huGravityTerm]; exact huGravityTerm_skew _ _ _ _ _ hm hωG)
    (fun m hm ↦ by
      rw [huTmCapillaryTerm_eq_huCapillaryTerm]; exact huCapillaryTerm_skew _ _ _ _ _ hm hωC)
private lemma waTotalVelocity_same (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap lam ΔΦ : ιP → ℝ) :
    waTotalVelocity phases T refGrav γ refCap lam lam ΔΦ = totalVelocity phases T lam ΔΦ := by
  rw [waTotalVelocity_def]; simp only [waMobility_same]
private lemma waTotalMassFlux_same (phases : Finset ιP) (T refGrav : ℝ)
    (γ refCap Λ ΔΦ : ιP → ℝ) :
    waTotalMassFlux phases T refGrav γ refCap Λ Λ ΔΦ = discreteTotalMassFlux phases T Λ ΔΦ := by
  rw [waTotalMassFlux_def]; simp only [waMobility_same]

/-- Homogeneous consistency of `wahuTvPhaseVelocity` with `standardPhaseVelocity`. -/
theorem wahuTvPhaseVelocity_same_eq_standardPhaseVelocity (phases : Finset ιP)
    (T refGrav Δp : ℝ) (γ refCap lam gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hlam : totalMobility phases lam ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    wahuTvPhaseVelocity phases T refGrav γ refCap lam lam gDiff pcapDiff ΔΦ l =
      standardPhaseVelocity T (lam l) (ΔΦ l) := by
  rw [wahuTvPhaseVelocity_def]; dsimp only; rw [waTotalVelocity_same]
  exact huTvPhaseVelocity_same_eq_standardPhaseVelocity phases T Δp lam gDiff pcapDiff ΔΦ hlam hΦ hl
/-- Homogeneous consistency of `wahuTvComponentFlux` with `standardComponentFlux`. -/
theorem wahuTvComponentFlux_same_eq_standardComponentFlux (phases : Finset ιP)
    (T refGrav Δp : ℝ) (γ refCap x ρ lam gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hlam : totalMobility phases lam ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    wahuTvComponentFlux phases T refGrav γ refCap x x ρ ρ lam lam gDiff pcapDiff ΔΦ =
      standardComponentFlux phases T x ρ lam ΔΦ := by
  rw [wahuTvComponentFlux_def]; dsimp only; rw [waTotalVelocity_same]
  exact huTvComponentFlux_same_eq_standardComponentFlux phases T Δp x ρ lam gDiff pcapDiff ΔΦ
    hlam hΦ
/-- Homogeneous consistency of `wahuTmPhaseMassFlux` with `T * Λ l * ΔΦ l`. -/
theorem wahuTmPhaseMassFlux_same_eq_standard (phases : Finset ιP)
    (T refGrav Δp : ℝ) (γ refCap Λ gDiff pcapDiff ΔΦ : ιP → ℝ) (hΛ : totalMassMobility phases Λ ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))
    {l : ιP} (hl : l ∈ phases) :
    wahuTmPhaseMassFlux phases T refGrav γ refCap Λ Λ gDiff pcapDiff ΔΦ l = T * Λ l * ΔΦ l := by
  rw [wahuTmPhaseMassFlux_def]; dsimp only
  rw [waTotalMassFlux_same,
    show (fun m ↦ huViscousMobility (discreteTotalMassFlux phases T Λ ΔΦ) (Λ m) (Λ m)) = Λ from
      funext fun m ↦ huViscousMobility_same _ (Λ m),
    funext (huGravityMobility_same phases Λ gDiff),
    funext (huCapillaryMobility_same phases Λ pcapDiff), huTmPhaseMassFlux_eq_tmPhaseMassFlux]
  exact tmPhaseMassFlux_eq_standard phases T Δp Λ gDiff pcapDiff ΔΦ hΛ hΦ hl
/-- Homogeneous consistency of `wahuTmComponentFlux` with `standardComponentFlux`. -/
theorem wahuTmComponentFlux_same_eq_standardComponentFlux (phases : Finset ιP)
    (T refGrav Δp : ℝ) (γ refCap x ρ lam Λ gDiff pcapDiff ΔΦ : ιP → ℝ)
    (hΛ_eq : ∀ m ∈ phases, Λ m = ρ m * lam m) (hΛ : totalMassMobility phases Λ ≠ 0)
    (hΦ : ∀ m ∈ phases, ΔΦ m = capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) :
    wahuTmComponentFlux phases T refGrav γ refCap x x Λ Λ gDiff pcapDiff ΔΦ =
      standardComponentFlux phases T x ρ lam ΔΦ := by
  rw [wahuTmComponentFlux_def, standardComponentFlux_def]; dsimp only
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [upwindSelect_same]
  have hMass := wahuTmPhaseMassFlux_same_eq_standard phases T refGrav Δp γ refCap Λ gDiff pcapDiff
    ΔΦ hΛ hΦ hl
  rw [wahuTmPhaseMassFlux_def, huTmPhaseMassFlux_def] at hMass
  rw [← left_distrib, ← left_distrib, congrArg (x l * ·) hMass, hΛ_eq l hl,
    standardPhaseVelocity_def]; ring

end CoupledWAHU

/-! ### 2. Kink vs. Smoothness, Downwind Curvature, and Capillary Flip Analysis -/

section KinkAndCurvature

/-- Right-sided derivative `T * lamI` of the PPU standard Darcy phase velocity at `ΔΦ = 0`. -/
theorem hasDerivWithinAt_ppuPhaseVelocity_Ici (T lamI lamJ : ℝ) :
    HasDerivWithinAt (fun ΔΦ ↦ standardPhaseVelocity T (ppuMobility ΔΦ lamI lamJ) ΔΦ)
      (T * lamI) (Ici 0) 0 := by
  refine (by simpa only [mul_one] using
    ((hasDerivAt_id' (0 : ℝ)).const_mul (T * lamI)).hasDerivWithinAt :
      HasDerivWithinAt (fun ΔΦ : ℝ ↦ T * lamI * ΔΦ) (T * lamI) (Ici 0) 0).congr
    (fun ΔΦ hΔΦ ↦ by rw [standardPhaseVelocity_def, ppuMobility_of_nonneg hΔΦ])
    (by simp [standardPhaseVelocity_def])
/-- Left-sided derivative `T * lamJ` of the PPU standard Darcy phase velocity at `ΔΦ = 0`. -/
theorem hasDerivWithinAt_ppuPhaseVelocity_Iic (T lamI lamJ : ℝ) :
    HasDerivWithinAt (fun ΔΦ ↦ standardPhaseVelocity T (ppuMobility ΔΦ lamI lamJ) ΔΦ)
      (T * lamJ) (Iic 0) 0 := by
  refine (by simpa only [mul_one] using
    ((hasDerivAt_id' (0 : ℝ)).const_mul (T * lamJ)).hasDerivWithinAt :
      HasDerivWithinAt (fun ΔΦ : ℝ ↦ T * lamJ * ΔΦ) (T * lamJ) (Iic 0) 0).congr
    (fun ΔΦ hΔΦ ↦ ?_) (by simp [standardPhaseVelocity_def])
  rcases eq_or_lt_of_le hΔΦ with rfl | hneg
  · simp [standardPhaseVelocity_def]
  · rw [standardPhaseVelocity_def, ppuMobility_of_neg hneg]
/-- **PPU phase-flip kink theorem**: whenever `T ≠ 0` and `lamI ≠ lamJ`, the PPU phase velocity has
a slope jump and is not differentiable at `ΔΦ = 0`. -/
theorem not_differentiableAt_ppuPhaseVelocity {T lamI lamJ : ℝ}
    (hT : T ≠ 0) (hlam : lamI ≠ lamJ) :
    ¬ DifferentiableAt ℝ (fun ΔΦ ↦ standardPhaseVelocity T (ppuMobility ΔΦ lamI lamJ) ΔΦ) 0 := by
  intro hDiff
  have hR := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0)
    (hasDerivWithinAt_ppuPhaseVelocity_Ici T lamI lamJ) hDiff.hasDerivAt.hasDerivWithinAt
  have hL := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic 0)
    (hasDerivWithinAt_ppuPhaseVelocity_Iic T lamI lamJ) hDiff.hasDerivAt.hasDerivWithinAt
  exact hlam (mul_left_cancel₀ hT (hR.trans hL.symm))
private lemma differentiableAt_ppuPhaseTerm_of_ne {T c lamI lamJ Δp₀ : ℝ} (hne : Δp₀ - c ≠ 0) :
    DifferentiableAt ℝ
      (fun Δp ↦ standardPhaseVelocity T (ppuMobility (Δp - c) lamI lamJ) (Δp - c)) Δp₀ := by
  have hSubCont : ContinuousAt (fun Δp : ℝ ↦ Δp - c) Δp₀ := continuousAt_id.sub continuousAt_const
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ((differentiableAt_id.sub_const c).const_mul (T * lamJ)).congr_of_eventuallyEq ?_
    filter_upwards [hSubCont.eventually (gt_mem_nhds hneg)] with Δp hlt
    rw [standardPhaseVelocity_def, ppuMobility_of_neg hlt]; rfl
  · refine ((differentiableAt_id.sub_const c).const_mul (T * lamI)).congr_of_eventuallyEq ?_
    filter_upwards [hSubCont.eventually (lt_mem_nhds hpos)] with Δp hgt
    rw [standardPhaseVelocity_def, ppuMobility_of_nonneg hgt.le]; rfl
/-- **Multi-phase PPU `totalVelocity` kink theorem**: at an isolated phase-potential flip `Δp = c l`
(`l ∈ phases`, `c m ≠ c l` for `m ≠ l`), `T ≠ 0` and `lamI l ≠ lamJ l` give a kink at `c l`. -/
theorem not_differentiableAt_ppu_totalVelocity {ιP : Type*} {phases : Finset ιP} {l : ιP}
    (hl : l ∈ phases) {T : ℝ} (hT : T ≠ 0) {lamI lamJ c : ιP → ℝ}
    (hlam : lamI l ≠ lamJ l) (hc : ∀ m ∈ phases, m ≠ l → c m ≠ c l) :
    ¬ DifferentiableAt ℝ (fun Δp ↦ totalVelocity phases T
      (fun m ↦ ppuMobility (Δp - c m) (lamI m) (lamJ m)) (fun m ↦ Δp - c m)) (c l) := by
  classical
  intro hDiff
  let rest : ℝ → ℝ := fun Δp ↦ ∑ m ∈ phases.erase l,
    standardPhaseVelocity T (ppuMobility (Δp - c m) (lamI m) (lamJ m)) (Δp - c m)
  have hRestDiff : DifferentiableAt ℝ rest (c l) :=
    DifferentiableAt.fun_sum fun m hm ↦ differentiableAt_ppuPhaseTerm_of_ne
      (sub_ne_zero.mpr (hc m (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1).symm)
  have hSingleDiff : DifferentiableAt ℝ (fun Δp ↦ standardPhaseVelocity T
      (ppuMobility (Δp - c l) (lamI l) (lamJ l)) (Δp - c l)) (0 + c l) := by
    rw [zero_add, show (fun Δp ↦ standardPhaseVelocity T
        (ppuMobility (Δp - c l) (lamI l) (lamJ l)) (Δp - c l)) =
        fun Δp ↦ totalVelocity phases T
          (fun m ↦ ppuMobility (Δp - c m) (lamI m) (lamJ m)) (fun m ↦ Δp - c m) - rest Δp from
      funext fun Δp ↦ by
        rw [totalVelocity_eq_sum_standardPhaseVelocity, ← Finset.add_sum_erase _ _ hl]; ring]
    exact hDiff.sub hRestDiff
  exact not_differentiableAt_ppuPhaseVelocity hT hlam
    ((hSingleDiff.comp 0 ((hasDerivAt_id' (0 : ℝ)).add_const (c l)).differentiableAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun ΔΦ ↦ by simp [Function.comp_apply]))
/-- Coupled capillary-gravity form of the multi-phase PPU `totalVelocity` kink theorem at `Δp₀`. -/
theorem not_differentiableAt_ppu_totalVelocity_coupled {ιP : Type*} {phases : Finset ιP} {l : ιP}
    (hl : l ∈ phases) {T Δp₀ : ℝ} (hT : T ≠ 0) {lamI lamJ pcapDiff gDiff : ιP → ℝ}
    (hlam : lamI l ≠ lamJ l) (hFlip : capillaryPotentialDiff Δp₀ (pcapDiff l) (gDiff l) = 0)
    (hOther : ∀ m ∈ phases, m ≠ l → capillaryPotentialDiff Δp₀ (pcapDiff m) (gDiff m) ≠ 0) :
    ¬ DifferentiableAt ℝ (fun Δp ↦ totalVelocity phases T
      (fun m ↦ ppuMobility (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) (lamI m) (lamJ m))
      (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) Δp₀ := by
  have hΔp₀ : Δp₀ = pcapDiff l + gDiff l := by rw [capillaryPotentialDiff_def] at hFlip; linarith
  rw [show (fun Δp ↦ totalVelocity phases T
      (fun m ↦ ppuMobility (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) (lamI m) (lamJ m))
      (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) =
      fun Δp ↦ totalVelocity phases T
        (fun m ↦ ppuMobility (Δp - (pcapDiff m + gDiff m)) (lamI m) (lamJ m))
        (fun m ↦ Δp - (pcapDiff m + gDiff m)) from
    funext fun Δp ↦ by simp only [capillaryPotentialDiff_def, sub_sub], hΔp₀]
  refine not_differentiableAt_ppu_totalVelocity hl hT hlam fun m hm hne hEq ↦ hOther m hm hne ?_
  rw [capillaryPotentialDiff_def, hΔp₀, sub_sub, hEq, sub_self]
/-- Direct smoothness contrast between PPU (`¬ DifferentiableAt`) and WA (`ContDiff ℝ ⊤`). -/
theorem ppu_kink_vs_wa_smooth_coupled {ιP : Type*} {phases : Finset ιP} {l : ιP}
    (hl : l ∈ phases) {T Δp₀ : ℝ} (hT : T ≠ 0) (refGrav : ℝ) (γ refCap : ιP → ℝ)
    {lamI lamJ pcapDiff gDiff : ιP → ℝ} (hlam : lamI l ≠ lamJ l)
    (hFlip : capillaryPotentialDiff Δp₀ (pcapDiff l) (gDiff l) = 0)
    (hOther : ∀ m ∈ phases, m ≠ l → capillaryPotentialDiff Δp₀ (pcapDiff m) (gDiff m) ≠ 0) :
    ¬ DifferentiableAt ℝ (fun Δp ↦ totalVelocity phases T
        (fun m ↦ ppuMobility (capillaryPotentialDiff Δp (pcapDiff m) (gDiff m)) (lamI m) (lamJ m))
        (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) Δp₀ ∧
      ContDiff ℝ ⊤ (fun Δp ↦ waTotalVelocity phases T refGrav γ refCap lamI lamJ
        (fun m ↦ capillaryPotentialDiff Δp (pcapDiff m) (gDiff m))) :=
  ⟨not_differentiableAt_ppu_totalVelocity_coupled hl hT hlam hFlip hOther,
    contDiff_waTotalVelocity_coupled phases T refGrav γ refCap lamI lamJ pcapDiff gDiff⟩
/-- Zero downwind saturation sensitivity of `ppuMobility` when cell $i$ is upstream (`0 ≤ ΔΦ`). -/
theorem deriv_ppuMobility_downwind {ΔΦ : ℝ} (hΔΦ : 0 ≤ ΔΦ) (lam : ℝ → ℝ) (Si Sj : ℝ) :
    deriv (fun s ↦ ppuMobility ΔΦ (lam Si) (lam s)) Sj = 0 := by
  rw [show (fun s ↦ ppuMobility ΔΦ (lam Si) (lam s)) = fun _ ↦ lam Si from
    funext fun s ↦ ppuMobility_of_nonneg hΔΦ (lam Si) (lam s), deriv_const]
/-- Zero downwind saturation curvature of `ppuMobility` when cell $i$ is upstream (`0 ≤ ΔΦ`). -/
theorem deriv_deriv_ppuMobility_downwind {ΔΦ : ℝ} (hΔΦ : 0 ≤ ΔΦ) (lam : ℝ → ℝ) (Si Sj : ℝ) :
    deriv (deriv (fun s ↦ ppuMobility ΔΦ (lam Si) (lam s))) Sj = 0 := by
  rw [show deriv (fun s ↦ ppuMobility ΔΦ (lam Si) (lam s)) = fun _ ↦ 0 from
    funext fun s ↦ deriv_ppuMobility_downwind hΔΦ lam Si s, deriv_const]
/-- Deep in a co-current regime (`0 < ΔΦ Sj`) with continuous `ΔΦ`, downwind derivatives vanish. -/
theorem deriv_ppuMobility_downwind_of_pos {ΔΦ : ℝ → ℝ} {Sj : ℝ}
    (hCont : ContinuousAt ΔΦ Sj) (hPos : 0 < ΔΦ Sj) (lam : ℝ → ℝ) (Si : ℝ) :
    deriv (fun s ↦ ppuMobility (ΔΦ s) (lam Si) (lam s)) Sj = 0 ∧
      deriv (deriv (fun s ↦ ppuMobility (ΔΦ s) (lam Si) (lam s))) Sj = 0 := by
  have hEv : (fun s ↦ ppuMobility (ΔΦ s) (lam Si) (lam s)) =ᶠ[𝓝 Sj] fun _ ↦ lam Si := by
    filter_upwards [hCont.eventually (lt_mem_nhds hPos)] with s hs
    exact ppuMobility_of_nonneg hs.le (lam Si) (lam s)
  exact ⟨by rw [hEv.deriv_eq, deriv_const], by rw [hEv.deriv.deriv_eq, deriv_const', deriv_const]⟩
private lemma deriv_waMobility_half_downwind {lam : ℝ → ℝ} {Sj : ℝ}
    (hlam : DifferentiableAt ℝ lam Sj) (Si : ℝ) :
    deriv (fun s ↦ waMobility (1 / 2) (lam Si) (lam s)) Sj = (1 / 2) * deriv lam Sj := by
  rw [show (fun s ↦ waMobility (1 / 2) (lam Si) (lam s)) =
      fun s ↦ (1 / 2) * lam Si + (1 / 2) * lam s from funext fun s ↦ by rw [waMobility_half]; ring]
  exact ((hlam.hasDerivAt.const_mul (1 / 2)).const_add ((1 / 2) * lam Si)).deriv
/-- Downwind curvature `(1 / 2) * deriv (deriv lam) Sj` of arithmetically averaged mobility. -/
theorem deriv_deriv_waMobility_half_downwind {lam : ℝ → ℝ} {Sj : ℝ}
    (hlam₁ : ∀ᶠ s in 𝓝 Sj, DifferentiableAt ℝ lam s)
    (hlam₂ : DifferentiableAt ℝ (deriv lam) Sj) (Si : ℝ) :
    deriv (deriv (fun s ↦ waMobility (1 / 2) (lam Si) (lam s))) Sj =
      (1 / 2) * deriv (deriv lam) Sj :=
  ((hlam₂.hasDerivAt.const_mul (1 / 2)).congr_of_eventuallyEq
    (hlam₁.mono fun s hs ↦ deriv_waMobility_half_downwind (Sj := s) hs Si)).deriv
/-- At `γ = 0`, `waWeight 0 refGrav refCap (ΔΦ s) = 1 / 2` has curvature `(1 / 2) * lam''(Sj)`. -/
theorem deriv_deriv_waMobility_zero_gamma_downwind {lam : ℝ → ℝ} {Sj : ℝ}
    (hlam₁ : ∀ᶠ s in 𝓝 Sj, DifferentiableAt ℝ lam s) (hlam₂ : DifferentiableAt ℝ (deriv lam) Sj)
    (refGrav refCap : ℝ) (ΔΦ : ℝ → ℝ) (Si : ℝ) :
    deriv (deriv (fun s ↦ waMobility (waWeight 0 refGrav refCap (ΔΦ s)) (lam Si) (lam s))) Sj =
      (1 / 2) * deriv (deriv lam) Sj := by
  simp only [waWeight_zero_gamma]; exact deriv_deriv_waMobility_half_downwind hlam₁ hlam₂ Si
private lemma continuousAt_upwindSelect_of_eq (ω : ℝ → ℝ) {gL gR : ℝ → ℝ} {SR : ℝ}
    (hgL : ContinuousAt gL SR) (hgR : ContinuousAt gR SR) (hEq : gL SR = gR SR) :
    ContinuousAt (fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL)) SR := by
  rw [Metric.continuousAt_iff] at hgL hgR ⊢; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hgL (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hgR (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun SL hSL ↦ ?_⟩; rw [hEq, upwindSelect_same]
  by_cases hω : 0 ≤ ω SL
  · rw [upwindSelect_of_nonneg hω, ← hEq]
    exact (hb₁ (lt_of_lt_of_le hSL (min_le_left _ _))).trans (half_lt_self hε)
  · rw [upwindSelect_of_neg (lt_of_not_ge hω)]
    exact (hb₂ (lt_of_lt_of_le hSL (min_le_right _ _))).trans (half_lt_self hε)
/-- **General symmetric-flip differentiability theorem**: for *any* selector `ω : ℝ → ℝ`, whenever
`gL` and `gR` are continuous at `SR` with `gL SR = gR SR` and `h` vanishes at `SR` with derivative
`h'`, `fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL) * h SL` has derivative `gR SR * h'` at `SR`. -/
theorem hasDerivAt_upwindSelect_mul_of_eq (ω : ℝ → ℝ) {gL gR h : ℝ → ℝ} {SR h' : ℝ}
    (hgL : ContinuousAt gL SR) (hgR : ContinuousAt gR SR) (hEq : gL SR = gR SR)
    (hh0 : h SR = 0) (hh' : HasDerivAt h h' SR) :
    HasDerivAt (fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL) * h SL) (gR SR * h') SR := by
  let G : ℝ → ℝ := fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL)
  have hGCont : ContinuousAt G (SR + 0) := by
    rw [add_zero]; exact continuousAt_upwindSelect_of_eq ω hgL hgR hEq
  have hGSR : G (SR + 0) = gR SR := by dsimp only [G]; rw [add_zero, hEq, upwindSelect_same]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh' ⊢
  have hGShift : Tendsto (fun t : ℝ ↦ G (SR + t)) (𝓝[≠] 0) (𝓝 (gR SR)) := by
    rw [← hGSR]
    exact (hGCont.comp (continuous_const.add continuous_id').continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  refine (hGShift.mul hh').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; simp only [G, hh0, mul_zero, sub_zero, smul_eq_mul]
  ring
/-- Capillary-flip smoothness theorem: for `f` continuous at `SR` and `Δpcap` vanishing at `SR`
with `HasDerivAt Δpcap d SR`, `fun SL ↦ upwindSelect (-(Δpcap SL)) (f SL) (f SR) * Δpcap SL` has
derivative `f SR * d` at `SR`. -/
theorem hasDerivAt_capillaryFlip_symm {f Δpcap : ℝ → ℝ} {SR d : ℝ}
    (hf : ContinuousAt f SR) (hp0 : Δpcap SR = 0) (hpd : HasDerivAt Δpcap d SR) :
    HasDerivAt (fun SL ↦ upwindSelect (-(Δpcap SL)) (f SL) (f SR) * Δpcap SL) (f SR * d) SR :=
  hasDerivAt_upwindSelect_mul_of_eq (fun SL ↦ -(Δpcap SL)) hf continuousAt_const rfl hp0 hpd
/-- Differentiability at `SR` of `fun SL ↦ upwindSelect (-(Δpcap SL)) (f SL) (f SR) * Δpcap SL`. -/
theorem differentiableAt_capillaryFlip_symm {f Δpcap : ℝ → ℝ} {SR : ℝ}
    (hf : ContinuousAt f SR) (hp0 : Δpcap SR = 0) (hp : DifferentiableAt ℝ Δpcap SR) :
    DifferentiableAt ℝ (fun SL ↦ upwindSelect (-(Δpcap SL)) (f SL) (f SR) * Δpcap SL) SR :=
  (hasDerivAt_capillaryFlip_symm hf hp0 hp.hasDerivAt).differentiableAt
/-- **Two-phase TV capillary velocity smoothness at `SL = SR`**: for a two-phase water–gas system
(`Fin 2`) with continuous mobilities `lamW` at `SR` and `lamG` at `1 - SR` satisfying
`0 < lamW SR + lamG (1 - SR)` and capillary curve `pcapW` differentiable at `SR`, `huCapillaryTerm`
has exact derivative (and hence is differentiable) at `SL = SR` for both phases. -/
theorem hasDerivAt_twoPhase_huCapillaryTerm_at_eq (T : ℝ) {lamW lamG pcapW : ℝ → ℝ}
    {SR p' : ℝ} (hlamW : ContinuousAt lamW SR) (hlamG : ContinuousAt lamG (1 - SR))
    (hTotPos : 0 < lamW SR + lamG (1 - SR)) (hpcap : HasDerivAt pcapW p' SR) (l : Fin 2) :
    let lamI : ℝ → Fin 2 → ℝ := fun SL m ↦ if m = 0 then lamW SL else lamG (1 - SL)
    let lamJ : Fin 2 → ℝ := fun m ↦ if m = 0 then lamW SR else lamG (1 - SR)
    let pcapDiff : ℝ → Fin 2 → ℝ := fun SL m ↦ if m = 0 then pcapW SL - pcapW SR else 0
    HasDerivAt (fun SL ↦ huCapillaryTerm Finset.univ T
      (huCapillaryMobility Finset.univ (lamI SL) lamJ (pcapDiff SL)) (pcapDiff SL) l)
      ((if l = 0 then -1 else 1) *
        (T * (lamW SR * lamG (1 - SR) / (lamW SR + lamG (1 - SR))) * p')) SR := by
  intro lamI lamJ pcapDiff
  let lamC : ℝ → Fin 2 → ℝ :=
    fun SL m ↦ huCapillaryMobility Finset.univ (lamI SL) lamJ (pcapDiff SL) m
  have hCont (m : Fin 2) : ContinuousAt (fun SL ↦ lamC SL m) SR ∧ lamC SR m = lamJ m := by
    have hICont : ContinuousAt (fun SL ↦ lamI SL m) SR := by
      fin_cases m
      · exact hlamW
      · exact hlamG.comp (continuous_const.sub continuous_id').continuousAt
    have hEqFn : (fun SL ↦ lamC SL m) = fun SL ↦ upwindSelect
        (huCapillaryParam Finset.univ (lamI SL) lamJ (pcapDiff SL) m) (lamI SL m) (lamJ m) :=
      funext fun SL ↦ huCapillaryMobility_def Finset.univ (lamI SL) lamJ (pcapDiff SL) m
    have hEqSR : lamI SR m = lamJ m := by fin_cases m <;> rfl
    refine ⟨by rw [hEqFn]; exact continuousAt_upwindSelect_of_eq _ hICont continuousAt_const hEqSR,
      ?_⟩
    change huCapillaryMobility _ _ _ _ m = _; rw [huCapillaryMobility_def, hEqSR, upwindSelect_same]
  let pref : ℝ → ℝ := fun SL ↦ T * (lamC SL 0 * lamC SL 1 / (lamC SL 0 + lamC SL 1))
  have hPrefCont : ContinuousAt pref SR :=
    continuousAt_const.mul (((hCont 0).1.mul (hCont 1).1).div ((hCont 0).1.add (hCont 1).1)
      (by rw [(hCont 0).2, (hCont 1).2]; exact hTotPos.ne'))
  have hProd : HasDerivAt (fun SL ↦ pref SL * (pcapW SL - pcapW SR))
      (T * (lamW SR * lamG (1 - SR) / (lamW SR + lamG (1 - SR))) * p') SR := by
    rw [show (fun SL ↦ pref SL * (pcapW SL - pcapW SR)) = fun SL ↦ upwindSelect 0 (pref SL)
        (T * (lamW SR * lamG (1 - SR) / (lamW SR + lamG (1 - SR)))) * (pcapW SL - pcapW SR) from
      funext fun SL ↦ by rw [upwindSelect_of_nonneg le_rfl]]
    exact hasDerivAt_upwindSelect_mul_of_eq (fun _ ↦ 0) hPrefCont continuousAt_const
      (by dsimp only [pref]; rw [(hCont 0).2, (hCont 1).2]; rfl)
      (sub_self (pcapW SR)) (hpcap.sub_const (pcapW SR))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hEval (k : Fin 2) (SL : ℝ) : huCapillaryTerm Finset.univ T (lamC SL) (pcapDiff SL) k =
      (if k = 0 then (-1 : ℝ) else 1) * (pref SL * (pcapW SL - pcapW SR)) := by
    rw [huCapillaryTerm_def, totalMobility_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases k <;> dsimp only [pref, pcapDiff] <;>
      simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h10] <;> ring
  exact (hProd.const_mul (if l = 0 then (-1 : ℝ) else 1)).congr_of_eventuallyEq
    (Eventually.of_forall (hEval l))
private lemma huTmCapillaryTerm_fin2_eval (T : ℝ) (w pcapDiff : Fin 2 → ℝ) (h1 : pcapDiff 1 = 0)
    (l : Fin 2) :
    huTmCapillaryTerm Finset.univ T w pcapDiff l =
      (if l = 0 then (-1 : ℝ) else 1) * (T * (w 0 * w 1 / (w 0 + w 1)) * pcapDiff 0) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [huTmCapillaryTerm_def, totalMassMobility_def, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h10, h1] <;> ring
private lemma huCapillaryMobility_fin2_of_pos {wI wJ d : Fin 2 → ℝ} (hd0 : 0 < d 0) (hd1 : d 1 = 0)
    (hI1 : 0 < wI 1) (hJ0 : 0 < wJ 0) :
    huCapillaryMobility Finset.univ wI wJ d 0 = wJ 0 ∧
      huCapillaryMobility Finset.univ wI wJ d 1 = wI 1 := by
  have h0 : huCapillaryParam Finset.univ wI wJ d 0 = wI 1 * (0 - d 0) := by
    rw [huCapillaryParam_def, potentialOrderParam_def, Fin.sum_univ_two, hd1]
    simp only [lt_irrefl, hd0, not_lt_of_gt hd0, ↓reduceIte, sub_self, mul_zero, zero_add, add_zero]
  have h1 : huCapillaryParam Finset.univ wI wJ d 1 = wJ 0 * (d 0 - 0) := by
    rw [huCapillaryParam_def, potentialOrderParam_def, Fin.sum_univ_two, hd1]
    simp only [lt_irrefl, hd0, not_lt_of_gt hd0, ↓reduceIte, sub_self, mul_zero, zero_add, add_zero]
  rw [huCapillaryMobility_def, huCapillaryMobility_def, h0, h1]
  exact ⟨upwindSelect_of_neg (by nlinarith) _ _, upwindSelect_of_nonneg (by nlinarith) _ _⟩
private lemma huCapillaryMobility_fin2_of_neg {wI wJ d : Fin 2 → ℝ} (hd0 : d 0 < 0) (hd1 : d 1 = 0)
    (hI0 : 0 < wI 0) (hJ1 : 0 < wJ 1) :
    huCapillaryMobility Finset.univ wI wJ d 0 = wI 0 ∧
      huCapillaryMobility Finset.univ wI wJ d 1 = wJ 1 := by
  have h0 : huCapillaryParam Finset.univ wI wJ d 0 = wJ 1 * (0 - d 0) := by
    rw [huCapillaryParam_def, potentialOrderParam_def, Fin.sum_univ_two, hd1]
    simp only [lt_irrefl, hd0, not_lt_of_gt hd0, ↓reduceIte, sub_self, mul_zero, zero_add, add_zero]
  have h1 : huCapillaryParam Finset.univ wI wJ d 1 = wI 0 * (d 0 - 0) := by
    rw [huCapillaryParam_def, potentialOrderParam_def, Fin.sum_univ_two, hd1]
    simp only [lt_irrefl, hd0, not_lt_of_gt hd0, ↓reduceIte, sub_self, mul_zero, add_zero]
  rw [huCapillaryMobility_def, huCapillaryMobility_def, h0, h1]
  exact ⟨upwindSelect_of_nonneg (by nlinarith) _ _, upwindSelect_of_neg (by nlinarith) _ _⟩
/-- **Two-phase TM capillary-flip kink theorem**: in contrast to Total Velocity (`TV`) smoothness at
`SL = SR`, when Total Mass Flux (`TM`) mass mobilities produce distinct left and right harmonic-mean
prefactors at `SL = SR` (`hPrefNe`) and `pcapW` has nonzero derivative `p' < 0` at `SR`,
`huTmCapillaryTerm` has a slope jump across `SL = SR` and is not differentiable at `SR`. -/
theorem not_differentiableAt_twoPhase_huTmCapillaryTerm_at_eq {T ρWL ρWR ρGL ρGR : ℝ}
    {lamW lamG pcapW : ℝ → ℝ} {SR p' : ℝ} (hT : T ≠ 0)
    (hlamW : ContinuousAt lamW SR) (hlamG : ContinuousAt lamG (1 - SR))
    (hWPos : 0 < lamW SR) (hGPos : 0 < lamG (1 - SR))
    (hρWL : 0 < ρWL) (hρWR : 0 < ρWR) (hρGL : 0 < ρGL) (hρGR : 0 < ρGR)
    (hpcap : HasDerivAt pcapW p' SR) (hp' : p' < 0)
    (hPrefNe :
      (ρWR * lamW SR) * (ρGL * lamG (1 - SR)) / (ρWR * lamW SR + ρGL * lamG (1 - SR)) ≠
      (ρWL * lamW SR) * (ρGR * lamG (1 - SR)) / (ρWL * lamW SR + ρGR * lamG (1 - SR)))
    (l : Fin 2) :
    let ΛI : ℝ → Fin 2 → ℝ := fun SL m ↦ if m = 0 then ρWL * lamW SL else ρGL * lamG (1 - SL)
    let ΛJ : Fin 2 → ℝ := fun m ↦ if m = 0 then ρWR * lamW SR else ρGR * lamG (1 - SR)
    let pcapDiff : ℝ → Fin 2 → ℝ := fun SL m ↦ if m = 0 then pcapW SL - pcapW SR else 0
    ¬ DifferentiableAt ℝ (fun SL ↦ huTmCapillaryTerm Finset.univ T
      (huCapillaryMobility Finset.univ (ΛI SL) ΛJ (pcapDiff SL)) (pcapDiff SL) l) SR := by
  intro ΛI ΛJ pcapDiff hDiff
  let ΛC : ℝ → Fin 2 → ℝ :=
    fun SL m ↦ huCapillaryMobility Finset.univ (ΛI SL) ΛJ (pcapDiff SL) m
  let F : ℝ → ℝ := fun SL ↦ huTmCapillaryTerm Finset.univ T (ΛC SL) (pcapDiff SL) l
  let prefL : ℝ → ℝ := fun SL ↦
    T * ((ρWR * lamW SR) * (ρGL * lamG (1 - SL)) / (ρWR * lamW SR + ρGL * lamG (1 - SL)))
  let prefR : ℝ → ℝ := fun SL ↦
    T * ((ρWL * lamW SL) * (ρGR * lamG (1 - SR)) / (ρWL * lamW SL + ρGR * lamG (1 - SR)))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hp1 (SL : ℝ) : pcapDiff SL 1 = 0 := by dsimp only [pcapDiff]; simp [h10]
  have hp0 (SL : ℝ) : pcapDiff SL 0 = pcapW SL - pcapW SR := rfl
  have hLamGCont : ContinuousAt (fun SL ↦ ρGL * lamG (1 - SL)) SR :=
    continuousAt_const.mul (hlamG.comp (continuous_const.sub continuous_id').continuousAt)
  have hLamWCont : ContinuousAt (fun SL ↦ ρWL * lamW SL) SR := continuousAt_const.mul hlamW
  have hPrefLCont : ContinuousAt prefL SR :=
    continuousAt_const.mul ((continuousAt_const.mul hLamGCont).div
      (continuousAt_const.add hLamGCont) (add_pos (mul_pos hρWR hWPos) (mul_pos hρGL hGPos)).ne')
  have hPrefRCont : ContinuousAt prefR SR :=
    continuousAt_const.mul ((hLamWCont.mul continuousAt_const).div
      (hLamWCont.add continuousAt_const) (add_pos (mul_pos hρWL hWPos) (mul_pos hρGR hGPos)).ne')
  have hProdL : HasDerivAt (fun SL ↦ prefL SL * (pcapW SL - pcapW SR)) (prefL SR * p') SR := by
    rw [show (fun SL ↦ prefL SL * (pcapW SL - pcapW SR)) =
        fun SL ↦ upwindSelect 0 (prefL SL) (prefL SR) * (pcapW SL - pcapW SR) from
      funext fun SL ↦ by rw [upwindSelect_of_nonneg le_rfl]]
    exact hasDerivAt_upwindSelect_mul_of_eq (fun _ ↦ 0) hPrefLCont continuousAt_const rfl
      (sub_self (pcapW SR)) (hpcap.sub_const (pcapW SR))
  have hProdR : HasDerivAt (fun SL ↦ prefR SL * (pcapW SL - pcapW SR)) (prefR SR * p') SR := by
    rw [show (fun SL ↦ prefR SL * (pcapW SL - pcapW SR)) =
        fun SL ↦ upwindSelect 0 (prefR SL) (prefR SR) * (pcapW SL - pcapW SR) from
      funext fun SL ↦ by rw [upwindSelect_of_nonneg le_rfl]]
    exact hasDerivAt_upwindSelect_mul_of_eq (fun _ ↦ 0) hPrefRCont continuousAt_const rfl
      (sub_self (pcapW SR)) (hpcap.sub_const (pcapW SR))
  have hSlope : ∀ᶠ SL in 𝓝 SR, SL ≠ SR → (pcapW SL - pcapW SR) / (SL - SR) < 0 := by
    have ht := hpcap.tendsto_slope.eventually (Iio_mem_nhds hp')
    rw [eventually_nhdsWithin_iff] at ht
    filter_upwards [ht] with SL hSL hne
    simpa [slope_def_field] using hSL hne
  have hPosG : ∀ᶠ SL in 𝓝 SR, 0 < ΛI SL 1 := by
    simpa [ΛI, h10] using hLamGCont.eventually (lt_mem_nhds (mul_pos hρGL hGPos))
  have hPosW : ∀ᶠ SL in 𝓝 SR, 0 < ΛI SL 0 := by
    simpa [ΛI] using hLamWCont.eventually (lt_mem_nhds (mul_pos hρWL hWPos))
  have hLeft : HasDerivWithinAt F ((if l = 0 then (-1 : ℝ) else 1) * (prefL SR * p'))
      (Iic SR) SR := by
    refine (hProdL.const_mul (if l = 0 then (-1 : ℝ) else 1)).hasDerivWithinAt.congr_of_eventuallyEq
      ?_ (by simp [F, huTmCapillaryTerm_fin2_eval T (ΛC SR) (pcapDiff SR) (hp1 SR) l, hp0])
    filter_upwards [nhdsWithin_le_nhds (hSlope.and hPosG), self_mem_nhdsWithin] with
      SL ⟨hSlp, hI1⟩ (hSL : SL ≤ SR)
    rcases eq_or_lt_of_le hSL with rfl | hlt
    · simp [F, huTmCapillaryTerm_fin2_eval T (ΛC _) (pcapDiff _) (hp1 _) l, hp0]
    · have hSubNeg : SL - SR < 0 := sub_neg.mpr hlt
      have hpPos : 0 < pcapDiff SL 0 := by
        have hmul := mul_pos_of_neg_of_neg (hSlp hlt.ne) hSubNeg
        rw [div_mul_cancel₀ _ hSubNeg.ne] at hmul
        exact hmul
      obtain ⟨hC0, hC1⟩ := huCapillaryMobility_fin2_of_pos hpPos (hp1 SL) hI1
        (show 0 < ΛJ 0 by simpa [ΛJ] using mul_pos hρWR hWPos)
      dsimp only [F, ΛC]
      rw [huTmCapillaryTerm_fin2_eval T _ (pcapDiff SL) (hp1 SL) l, hC0, hC1, hp0]
      simp [ΛI, ΛJ, prefL, h10]
  have hRight : HasDerivWithinAt F ((if l = 0 then (-1 : ℝ) else 1) * (prefR SR * p'))
      (Ici SR) SR := by
    refine (hProdR.const_mul (if l = 0 then (-1 : ℝ) else 1)).hasDerivWithinAt.congr_of_eventuallyEq
      ?_ (by simp [F, huTmCapillaryTerm_fin2_eval T (ΛC SR) (pcapDiff SR) (hp1 SR) l, hp0])
    filter_upwards [nhdsWithin_le_nhds (hSlope.and hPosW), self_mem_nhdsWithin] with
      SL ⟨hSlp, hI0⟩ (hSL : SR ≤ SL)
    rcases eq_or_lt_of_le hSL with rfl | hgt
    · simp [F, huTmCapillaryTerm_fin2_eval T (ΛC _) (pcapDiff _) (hp1 _) l, hp0]
    · have hSubPos : 0 < SL - SR := sub_pos.mpr hgt
      have hpNeg : pcapDiff SL 0 < 0 := by
        have hmul := mul_neg_of_neg_of_pos (hSlp hgt.ne') hSubPos
        rw [div_mul_cancel₀ _ hSubPos.ne'] at hmul
        exact hmul
      obtain ⟨hC0, hC1⟩ := huCapillaryMobility_fin2_of_neg hpNeg (hp1 SL) hI0
        (show 0 < ΛJ 1 by simpa [ΛJ, h10] using mul_pos hρGR hGPos)
      dsimp only [F, ΛC]
      rw [huTmCapillaryTerm_fin2_eval T _ (pcapDiff SL) (hp1 SL) l, hC0, hC1, hp0]
      simp [ΛI, ΛJ, prefR, h10]
  have hEqDeriv : (if l = 0 then (-1 : ℝ) else 1) * (prefL SR * p') =
      (if l = 0 then (-1 : ℝ) else 1) * (prefR SR * p') :=
    (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic SR) hLeft
      hDiff.hasDerivAt.hasDerivWithinAt).trans
      (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici SR) hRight
        hDiff.hasDerivAt.hasDerivWithinAt).symm
  have hSignNe : (if l = 0 then (-1 : ℝ) else 1) ≠ 0 := by fin_cases l <;> norm_num
  have hPrefEq : prefL SR = prefR SR :=
    mul_right_cancel₀ hp'.ne (mul_left_cancel₀ hSignNe hEqDeriv)
  exact hPrefNe (mul_left_cancel₀ hT hPrefEq)
/-- **Two-phase TM capillary-flip kink under unequal water densities**: whenever `ρWL ≠ ρWR` and
`ρGL = ρGR` with positive densities and mobilities and `pcapW` has derivative `p' < 0` at `SR`,
`huTmCapillaryTerm` is not differentiable at `SR`. -/
theorem not_differentiableAt_twoPhase_huTmCapillaryTerm_of_rhoW_ne {T ρWL ρWR ρGL ρGR : ℝ}
    {lamW lamG pcapW : ℝ → ℝ} {SR p' : ℝ} (hT : T ≠ 0)
    (hlamW : ContinuousAt lamW SR) (hlamG : ContinuousAt lamG (1 - SR))
    (hWPos : 0 < lamW SR) (hGPos : 0 < lamG (1 - SR))
    (hρWL : 0 < ρWL) (hρWR : 0 < ρWR) (hρGL : 0 < ρGL)
    (hρWNe : ρWL ≠ ρWR) (hρGEq : ρGL = ρGR)
    (hpcap : HasDerivAt pcapW p' SR) (hp' : p' < 0) (l : Fin 2) :
    let ΛI : ℝ → Fin 2 → ℝ := fun SL m ↦ if m = 0 then ρWL * lamW SL else ρGL * lamG (1 - SL)
    let ΛJ : Fin 2 → ℝ := fun m ↦ if m = 0 then ρWR * lamW SR else ρGR * lamG (1 - SR)
    let pcapDiff : ℝ → Fin 2 → ℝ := fun SL m ↦ if m = 0 then pcapW SL - pcapW SR else 0
    ¬ DifferentiableAt ℝ (fun SL ↦ huTmCapillaryTerm Finset.univ T
      (huCapillaryMobility Finset.univ (ΛI SL) ΛJ (pcapDiff SL)) (pcapDiff SL) l) SR := by
  have hρGR : 0 < ρGR := hρGEq ▸ hρGL
  refine not_differentiableAt_twoPhase_huTmCapillaryTerm_at_eq hT hlamW hlamG hWPos hGPos
    hρWL hρWR hρGL hρGR hpcap hp' ?_ l
  intro hEq
  rw [← hρGEq] at hEq
  have hd1 : ρWR * lamW SR + ρGL * lamG (1 - SR) ≠ 0 :=
    (add_pos (mul_pos hρWR hWPos) (mul_pos hρGL hGPos)).ne'
  have hd2 : ρWL * lamW SR + ρGL * lamG (1 - SR) ≠ 0 :=
    (add_pos (mul_pos hρWL hWPos) (mul_pos hρGL hGPos)).ne'
  rw [div_eq_div_iff hd1 hd2] at hEq
  have hProdZero : (ρWR - ρWL) * lamW SR * (ρGL * lamG (1 - SR)) ^ 2 = 0 := by linarith
  have hProdNe : (ρWR - ρWL) * lamW SR * (ρGL * lamG (1 - SR)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hρWNe.symm) hWPos.ne')
      (pow_ne_zero 2 (mul_ne_zero hρGL.ne' hGPos.ne'))
  exact hProdNe hProdZero
/-- **Asymmetric-flip kink theorem**: when continuous left and right prefactors disagree at `SR`
(`gL SR ≠ gR SR`), `h SR = 0`, `HasDerivAt h h' SR` with `h' ≠ 0`, and `ω` flips sign across `SR`
(`0 < ω` on `Iio SR` and `ω < 0` on `Ioi SR`), `fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL) * h SL`
is not differentiable at `SR`. -/
theorem not_differentiableAt_upwindSelect_mul_of_ne {ω gL gR h : ℝ → ℝ} {SR h' : ℝ}
    (hgL : ContinuousAt gL SR) (hgR : ContinuousAt gR SR) (hNe : gL SR ≠ gR SR)
    (hh0 : h SR = 0) (hh' : HasDerivAt h h' SR) (hd : h' ≠ 0)
    (hωL : ∀ SL ∈ Iio SR, 0 < ω SL) (hωR : ∀ SL ∈ Ioi SR, ω SL < 0) :
    ¬ DifferentiableAt ℝ (fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL) * h SL) SR := by
  intro hDiff
  have hL : HasDerivWithinAt
      (fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL) * h SL) (gL SR * h') (Iic SR) SR := by
    refine (hasDerivAt_upwindSelect_mul_of_eq (fun _ ↦ 0) hgL continuousAt_const rfl hh0
      hh').hasDerivWithinAt.congr (fun SL hSL ↦ ?_) (by simp [hh0])
    rcases eq_or_lt_of_le hSL with rfl | hlt
    · simp [hh0]
    · rw [upwindSelect_of_nonneg le_rfl, upwindSelect_of_nonneg (hωL SL hlt).le]
  have hR : HasDerivWithinAt
      (fun SL ↦ upwindSelect (ω SL) (gL SL) (gR SL) * h SL) (gR SR * h') (Ici SR) SR := by
    refine (hasDerivAt_upwindSelect_mul_of_eq (fun _ ↦ (-1 : ℝ)) continuousAt_const hgR rfl hh0
      hh').hasDerivWithinAt.congr (fun SL hSL ↦ ?_) (by simp [hh0])
    rcases eq_or_lt_of_le hSL with rfl | hgt
    · simp [hh0]
    · rw [upwindSelect_of_neg (by norm_num : (-1 : ℝ) < 0), upwindSelect_of_neg (hωR SL hgt)]
  exact hNe (mul_right_cancel₀ hd
    ((UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic SR) hL
      hDiff.hasDerivAt.hasDerivWithinAt).trans
      (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici SR) hR
        hDiff.hasDerivAt.hasDerivWithinAt).symm))
/-- Constant-prefactor kink corollary (`aL ≠ aR`), modeling compressible density (`ρL ≠ ρR`) and
sharp compositional front (`xL ≠ xR`) upwind kinks across `SL = SR`. -/
theorem not_differentiableAt_upwindSelect_const_mul {ω h : ℝ → ℝ} {aL aR SR h' : ℝ}
    (ha : aL ≠ aR) (hh0 : h SR = 0) (hh' : HasDerivAt h h' SR) (hd : h' ≠ 0)
    (hωL : ∀ SL ∈ Iio SR, 0 < ω SL) (hωR : ∀ SL ∈ Ioi SR, ω SL < 0) :
    ¬ DifferentiableAt ℝ (fun SL ↦ upwindSelect (ω SL) aL aR * h SL) SR :=
  not_differentiableAt_upwindSelect_mul_of_ne continuousAt_const continuousAt_const ha hh0 hh' hd
    hωL hωR

end KinkAndCurvature

/-! ### 3. Volume Balance vs. Mass Balance and Continuous Newton Paths -/

section ResidualAndNewtonPaths

private lemma incompressible_oneCell_phaseVelocity_eq {V φ Δt ρ SNew SOld u : ℝ} (hρ : ρ ≠ 0)
    (hBal : discreteMassResidual V φ Δt (ρ * SNew) (ρ * SOld) {()} (fun _ ↦ ρ * u) 0 = 0) :
    u = -(V * φ * ((SNew - SOld) / Δt)) := by
  rw [discreteMassResidual_def, Finset.sum_singleton, mul_zero, sub_zero] at hBal
  have hFactor : ρ * (V * φ * ((SNew - SOld) / Δt) + u) = 0 := by
    rw [show (ρ * SNew - ρ * SOld) / Δt = ρ * ((SNew - SOld) / Δt) by
      rw [← mul_sub, mul_div_assoc]] at hBal; linarith
  linarith [(mul_eq_zero.mp hFactor).resolve_left hρ]
private lemma phaseVelocity_ne_zero_of_incompressible_oneCell {V φ Δt ρ SNew SOld u : ℝ}
    (hV : V ≠ 0) (hφ : φ ≠ 0) (hΔt : Δt ≠ 0) (hρ : ρ ≠ 0) (hS : SNew ≠ SOld)
    (hBal : discreteMassResidual V φ Δt (ρ * SNew) (ρ * SOld) {()} (fun _ ↦ ρ * u) 0 = 0) :
    u ≠ 0 := by
  intro hu
  have hEq : Δt * u = -(V * φ * (SNew - SOld)) := by
    rw [incompressible_oneCell_phaseVelocity_eq hρ hBal]; field_simp [hΔt]
  rw [hu, mul_zero] at hEq
  rcases mul_eq_zero.mp (by linarith : V * φ * (SNew - SOld) = 0) with hVφ | hSub
  · exact (mul_eq_zero.mp hVφ).elim hV hφ
  · exact hS (sub_eq_zero.mp hSub)

/-- **One-cell volume-balance theorem (`u_t = 0`)**: for any zero-source one-cell backward-Euler
step with constant nonzero phase densities `ρ l ≠ 0` on `phases` and saturation closures
`∑ l ∈ phases, SNew l = 1` and `∑ l ∈ phases, SOld l = 1`, `∑ l ∈ phases, u l = 0`. -/
theorem sum_phaseVelocity_eq_zero_of_incompressible_oneCell {ιP : Type*} (phases : Finset ιP)
    (V φ Δt : ℝ) {ρ SNew SOld u : ιP → ℝ} (hρ : ∀ l ∈ phases, ρ l ≠ 0)
    (hSNew : ∑ l ∈ phases, SNew l = 1) (hSOld : ∑ l ∈ phases, SOld l = 1)
    (hBal : ∀ l ∈ phases,
      discreteMassResidual V φ Δt (ρ l * SNew l) (ρ l * SOld l) {()} (fun _ ↦ ρ l * u l) 0 = 0) :
    ∑ l ∈ phases, u l = 0 := by
  have hEach : ∑ l ∈ phases, u l = ∑ l ∈ phases, -(V * φ / Δt) * (SNew l - SOld l) :=
    Finset.sum_congr rfl fun l hl ↦ by
      rw [incompressible_oneCell_phaseVelocity_eq (hρ l hl) (hBal l hl)]; ring
  rw [hEach, ← Finset.mul_sum, Finset.sum_sub_distrib, hSNew, hSOld, sub_self, mul_zero]
/-- **Volume-balance (`u_t = 0`) vs. mass-balance (`f_t ≠ 0`) separation**: for two-phase flow with
distinct phase densities (`ρ 0 ≠ ρ 1`), any active counter-current state (`u 0 + u 1 = 0`,
`u 0 ≠ 0`) satisfies `ρ 0 * u 0 + ρ 1 * u 1 = (ρ 0 - ρ 1) * u 0 ≠ 0`. -/
theorem twoPhase_totalMassFlux_ne_zero_of_volumeBalance {ρ u : Fin 2 → ℝ}
    (hu : u 0 + u 1 = 0) (hu0 : u 0 ≠ 0) (hρ : ρ 0 ≠ ρ 1) :
    ρ 0 * u 0 + ρ 1 * u 1 = (ρ 0 - ρ 1) * u 0 ∧ ρ 0 * u 0 + ρ 1 * u 1 ≠ 0 := by
  have hEq : ρ 0 * u 0 + ρ 1 * u 1 = (ρ 0 - ρ 1) * u 0 := by rw [show u 1 = -u 0 by linarith]; ring
  exact ⟨hEq, hEq.symm ▸ mul_ne_zero (sub_ne_zero.mpr hρ) hu0⟩
/-- End-to-end two-phase transient one-cell separation: a zero-source backward-Euler step with
`V ≠ 0`, `φ ≠ 0`, `Δt ≠ 0`, distinct nonzero densities, saturation closures, and `SNew 0 ≠ SOld 0`
simultaneously satisfies `u 0 + u 1 = 0` and `ρ 0 * u 0 + ρ 1 * u 1 ≠ 0`. -/
theorem twoPhase_incompressible_oneCell_tv_vs_tm_separation {V φ Δt : ℝ}
    (hV : V ≠ 0) (hφ : φ ≠ 0) (hΔt : Δt ≠ 0) {ρ SNew SOld u : Fin 2 → ℝ}
    (hρ0 : ρ 0 ≠ 0) (hρ1 : ρ 1 ≠ 0) (hρNe : ρ 0 ≠ ρ 1)
    (hSNew : SNew 0 + SNew 1 = 1) (hSOld : SOld 0 + SOld 1 = 1) (hTrans : SNew 0 ≠ SOld 0)
    (hBal : ∀ l : Fin 2,
      discreteMassResidual V φ Δt (ρ l * SNew l) (ρ l * SOld l) {()} (fun _ ↦ ρ l * u l) 0 = 0) :
    u 0 + u 1 = 0 ∧ ρ 0 * u 0 + ρ 1 * u 1 ≠ 0 := by
  have hSumZero : ∑ l ∈ (Finset.univ : Finset (Fin 2)), u l = 0 :=
    sum_phaseVelocity_eq_zero_of_incompressible_oneCell Finset.univ V φ Δt
      (fun l _ ↦ by fin_cases l <;> assumption)
      (by rwa [Fin.sum_univ_two]) (by rwa [Fin.sum_univ_two]) (fun l _ ↦ hBal l)
  rw [Fin.sum_univ_two] at hSumZero
  exact ⟨hSumZero, (twoPhase_totalMassFlux_ne_zero_of_volumeBalance hSumZero
    (phaseVelocity_ne_zero_of_incompressible_oneCell hV hφ hΔt hρ0 hTrans (hBal 0)) hρNe).2⟩

/-- Continuous Newton (Davidenko) homotopy path predicate on a real normed space `E`: on `s ⊆ ℝ`,
`R` (at `γ t`) and `γ` (at `t`) are Fréchet differentiable and satisfy
`fderiv ℝ R (γ t) (deriv γ t) = -R (γ t)`. -/
def IsContinuousNewtonPathOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E) (γ : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ R (γ t) ∧ DifferentiableAt ℝ γ t ∧
    fderiv ℝ R (γ t) (deriv γ t) = -R (γ t)
theorem isContinuousNewtonPathOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E) (γ : ℝ → E) (s : Set ℝ) :
    IsContinuousNewtonPathOn R γ s ↔ ∀ t ∈ s, DifferentiableAt ℝ R (γ t) ∧
      DifferentiableAt ℝ γ t ∧ fderiv ℝ R (γ t) (deriv γ t) = -R (γ t) := Iff.rfl
@[simp, grind =] theorem isContinuousNewtonPathOn_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → E} {γ : ℝ → E} {s : Set ℝ} :
    IsContinuousNewtonPathOn R γ s ↔ ∀ t ∈ s, DifferentiableAt ℝ R (γ t) ∧
      DifferentiableAt ℝ γ t ∧ fderiv ℝ R (γ t) (deriv γ t) = -R (γ t) := Iff.rfl
/-- Domain monotonicity for `IsContinuousNewtonPathOn`. -/
theorem IsContinuousNewtonPathOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E} {γ : ℝ → E} {s₁ s₂ : Set ℝ}
    (h : IsContinuousNewtonPathOn R γ s₂) (hs : s₁ ⊆ s₂) :
    IsContinuousNewtonPathOn R γ s₁ := fun t ht ↦ h t (hs ht)

private lemma hasDerivAt_exp_smul_residual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E} {γ : ℝ → E} {s : Set ℝ} (h : IsContinuousNewtonPathOn R γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ Real.exp τ • R (γ τ)) 0 t := by
  obtain ⟨hR, hγ, hODE⟩ := h t ht
  have hComp : HasDerivAt (fun τ ↦ R (γ τ)) (-R (γ t)) t := by
    have hc := hR.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt; rwa [hODE] at hc
  exact ((Real.hasDerivAt_exp t).smul hComp).congr_deriv (by rw [smul_neg, neg_add_cancel])

/-- **Exact residual ray scaling along a continuous Newton path**: for any continuous Newton path
on `Set.Icc 0 T` and `t ∈ Set.Icc 0 T`, `R (γ t) = Real.exp (-t) • R (γ 0)`. -/
theorem IsContinuousNewtonPathOn.residual_eq_exp_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → E} {γ : ℝ → E} {T : ℝ}
    (h : IsContinuousNewtonPathOn R γ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    R (γ t) = Real.exp (-t) • R (γ 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · let g : ℝ → E := fun τ ↦ Real.exp τ • R (γ τ)
    have hDerivW : ∀ τ ∈ Icc 0 t, HasDerivWithinAt g 0 (Icc 0 t) τ := fun τ hτ ↦
      (hasDerivAt_exp_smul_residual h (Icc_subset_Icc_right ht.2 hτ)).hasDerivWithinAt
    have hU : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc ht_pos
    have hConst : g t = g 0 :=
      (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 t)
        (fun τ hτ ↦ (hDerivW τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ by simpa using (hDerivW τ hτ).hasFDerivWithinAt.fderivWithin (hU τ hτ))
        (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le)).symm
    have hScale : Real.exp (-t) • g t = Real.exp (-t) • g 0 := congrArg (Real.exp (-t) • ·) hConst
    dsimp only [g] at hScale
    rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, one_smul] at hScale
/-- **Exponential residual-norm decay along a continuous Newton path**: for any `t ∈ Set.Icc 0 T`,
`‖R (γ t)‖ = Real.exp (-t) * ‖R (γ 0)‖`. -/
theorem IsContinuousNewtonPathOn.norm_residual_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → E} {γ : ℝ → E} {T : ℝ}
    (h : IsContinuousNewtonPathOn R γ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖R (γ t)‖ = Real.exp (-t) * ‖R (γ 0)‖ := by
  rw [h.residual_eq_exp_smul ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
/-- Global asymptotic convergence `‖R (γ t)‖ → 0` as `t → +∞` along any continuous Newton path
defined on `Set.Ici 0`. -/
theorem IsContinuousNewtonPathOn.tendsto_norm_residual_atTop {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → E} {γ : ℝ → E}
    (h : IsContinuousNewtonPathOn R γ (Ici 0)) :
    Tendsto (fun t ↦ ‖R (γ t)‖) atTop (𝓝 0) := by
  refine (by simpa only [Function.comp_def, zero_mul] using
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖R (γ 0)‖ :
      Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖R (γ 0)‖) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact ((h.mono Icc_subset_Ici_self).norm_residual_eq ⟨ht, le_rfl⟩).symm

end ResidualAndNewtonPaths

/-! ### 4. Concrete Section 5 One-Cell Water–Gas Setup and Joint Witnesses -/

section Section5OneCell

/-- Left-cell water (`618 / 100`) and gas (`206 / 100`) densities of the one-cell benchmark. -/
def sec5RhoL (l : Fin 2) : ℝ := if l = 0 then 618 / 100 else 206 / 100
theorem sec5RhoL_def (l : Fin 2) : sec5RhoL l = if l = 0 then 618 / 100 else 206 / 100 := rfl
@[simp, grind =] theorem sec5RhoL_zero : sec5RhoL 0 = 618 / 100 := rfl
@[simp, grind =] theorem sec5RhoL_one : sec5RhoL 1 = 206 / 100 := rfl
/-- Right-boundary water (`6`) and gas (`2`) densities of the one-cell benchmark. -/
def sec5RhoR (l : Fin 2) : ℝ := if l = 0 then 6 else 2
theorem sec5RhoR_def (l : Fin 2) : sec5RhoR l = if l = 0 then 6 else 2 := rfl
@[simp, grind =] theorem sec5RhoR_zero : sec5RhoR 0 = 6 := rfl
@[simp, grind =] theorem sec5RhoR_one : sec5RhoR 1 = 2 := rfl
/-- Two-phase Brooks–Corey mobilities `Sw ^ 2` (`0`) and `(1 - Sw) ^ 3` (`1`) at unit viscosity. -/
def sec5PhaseMobility (l : Fin 2) (Sw : ℝ) : ℝ :=
  if l = 0 then phaseMobility (brooksCoreyRelPerm 1 2 Sw) 1
  else phaseMobility (brooksCoreyRelPerm 1 3 (1 - Sw)) 1
theorem sec5PhaseMobility_def (l : Fin 2) (Sw : ℝ) :
    sec5PhaseMobility l Sw = if l = 0 then phaseMobility (brooksCoreyRelPerm 1 2 Sw) 1
      else phaseMobility (brooksCoreyRelPerm 1 3 (1 - Sw)) 1 := rfl
@[simp, grind =] theorem sec5PhaseMobility_zero (Sw : ℝ) :
    sec5PhaseMobility 0 Sw = phaseMobility (brooksCoreyRelPerm 1 2 Sw) 1 := rfl
@[simp, grind =] theorem sec5PhaseMobility_one (Sw : ℝ) :
    sec5PhaseMobility 1 Sw = phaseMobility (brooksCoreyRelPerm 1 3 (1 - Sw)) 1 := rfl
/-- Weighted-averaging scaling factors `γ_w` (`0`) and `γ_g` (`1`) for `Sw ^ 2` and `(1 - Sw)^3`. -/
def sec5ScalingGamma (l : Fin 2) : ℝ :=
  waScalingGamma 1 1 (if l = 0 then brooksCoreyRelPerm 1 2 else brooksCoreyRelPerm 1 3)
theorem sec5ScalingGamma_def (l : Fin 2) :
    sec5ScalingGamma l =
      waScalingGamma 1 1 (if l = 0 then brooksCoreyRelPerm 1 2 else brooksCoreyRelPerm 1 3) := rfl
@[simp, grind =] theorem sec5ScalingGamma_zero : sec5ScalingGamma 0 = 2 := by
  rw [sec5ScalingGamma_def]; simp only [↓reduceIte]
  rw [waScalingGamma_brooksCoreyRelPerm 1 zero_lt_one (by omega : 2 ≤ 2)]; norm_num
@[simp, grind =] theorem sec5ScalingGamma_one : sec5ScalingGamma 1 = 6 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [sec5ScalingGamma_def]; simp only [h10, ↓reduceIte]
  rw [waScalingGamma_brooksCoreyRelPerm 1 zero_lt_one (by omega : 2 ≤ 3)]; norm_num
/-- Two-phase water–gas saturation-weighted interface gravity head differences with right-boundary
water saturation `SwR = 1 / 5` and gravity-depth factor `g * Δz = -1`. -/
def sec5GravDiff (SwL : ℝ) (l : Fin 2) : ℝ :=
  if l = 0 then gravityHeadDiff (satWeightedDensity SwL (1 / 5) (sec5RhoL 0) (sec5RhoR 0)) 1 (-1)
  else gravityHeadDiff (satWeightedDensity (1 - SwL) (4 / 5) (sec5RhoL 1) (sec5RhoR 1)) 1 (-1)
theorem sec5GravDiff_def (SwL : ℝ) (l : Fin 2) :
    sec5GravDiff SwL l = if l = 0 then
      gravityHeadDiff (satWeightedDensity SwL (1 / 5) (sec5RhoL 0) (sec5RhoR 0)) 1 (-1) else
      gravityHeadDiff (satWeightedDensity (1 - SwL) (4 / 5) (sec5RhoL 1) (sec5RhoR 1)) 1 (-1) := rfl
@[simp, grind =] theorem sec5GravDiff_zero (SwL : ℝ) :
    sec5GravDiff SwL 0 =
      gravityHeadDiff (satWeightedDensity SwL (1 / 5) (618 / 100) 6) 1 (-1) := rfl
@[simp, grind =] theorem sec5GravDiff_one (SwL : ℝ) :
    sec5GravDiff SwL 1 =
      gravityHeadDiff (satWeightedDensity (1 - SwL) (4 / 5) (206 / 100) 2) 1 (-1) := rfl
/-- One-cell `WA` total velocity profile (`T = 1`, `SwR = 1 / 5`) for two-phase water–gas flow. -/
def sec5WaTotalVelocity (pcapW : ℝ → ℝ) (Δp SwL : ℝ) : ℝ :=
  waTotalVelocity Finset.univ 1 (refGravityDiff 6 1 (-1)) sec5ScalingGamma
    (fun l ↦ if l = 0 then refCapillaryDiff pcapW else 0)
    (fun l ↦ sec5PhaseMobility l SwL) (fun l ↦ sec5PhaseMobility l (1 / 5))
    (fun l ↦ capillaryPotentialDiff Δp (if l = 0 then pcapW SwL - pcapW (1 / 5) else 0)
      (sec5GravDiff SwL l))
theorem sec5WaTotalVelocity_def (pcapW : ℝ → ℝ) (Δp SwL : ℝ) :
    sec5WaTotalVelocity pcapW Δp SwL =
      waTotalVelocity Finset.univ 1 (refGravityDiff 6 1 (-1)) sec5ScalingGamma
        (fun l ↦ if l = 0 then refCapillaryDiff pcapW else 0)
        (fun l ↦ sec5PhaseMobility l SwL) (fun l ↦ sec5PhaseMobility l (1 / 5))
        (fun l ↦ capillaryPotentialDiff Δp (if l = 0 then pcapW SwL - pcapW (1 / 5) else 0)
          (sec5GravDiff SwL l)) := rfl
/-- One-cell `PPU` total velocity profile (`T = 1`, `SwR = 1 / 5`) for two-phase water–gas flow. -/
def sec5PpuTotalVelocity (pcapW : ℝ → ℝ) (Δp SwL : ℝ) : ℝ :=
  let ΔΦ : Fin 2 → ℝ := fun l ↦
    capillaryPotentialDiff Δp (if l = 0 then pcapW SwL - pcapW (1 / 5) else 0) (sec5GravDiff SwL l)
  totalVelocity Finset.univ 1
    (fun l ↦ ppuMobility (ΔΦ l) (sec5PhaseMobility l SwL) (sec5PhaseMobility l (1 / 5))) ΔΦ
theorem sec5PpuTotalVelocity_def (pcapW : ℝ → ℝ) (Δp SwL : ℝ) :
    sec5PpuTotalVelocity pcapW Δp SwL =
      let ΔΦ : Fin 2 → ℝ := fun l ↦ capillaryPotentialDiff Δp
        (if l = 0 then pcapW SwL - pcapW (1 / 5) else 0) (sec5GravDiff SwL l)
      totalVelocity Finset.univ 1 (fun l ↦ ppuMobility (ΔΦ l)
        (sec5PhaseMobility l SwL) (sec5PhaseMobility l (1 / 5))) ΔΦ := rfl
/-- Two-phase water–gas backward-Euler one-cell mass-balance residual in `EuclideanSpace ℝ (Fin 2)`
(`φ = 3 / 10`, `Δt = 1 / 10`, initial water saturation `2 / 5`). -/
def sec5OneCellResidual (flux : ℝ → ℝ → Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun l : Fin 2 ↦
    discreteMassResidual 1 (3 / 10) (1 / 10) (sec5RhoL l * (if l = 0 then u 1 else 1 - u 1))
      (sec5RhoL l * (if l = 0 then 2 / 5 else 3 / 5)) {()} (fun _ ↦ flux (u 0) (u 1) l) 0
theorem sec5OneCellResidual_def (flux : ℝ → ℝ → Fin 2 → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    sec5OneCellResidual flux u = WithLp.toLp 2 fun l : Fin 2 ↦
      discreteMassResidual 1 (3 / 10) (1 / 10) (sec5RhoL l * (if l = 0 then u 1 else 1 - u 1))
        (sec5RhoL l * (if l = 0 then 2 / 5 else 3 / 5)) {()} (fun _ ↦ flux (u 0) (u 1) l) 0 := rfl
@[simp, grind =] theorem sec5OneCellResidual_apply (flux : ℝ → ℝ → Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) :
    sec5OneCellResidual flux u l =
      discreteMassResidual 1 (3 / 10) (1 / 10) (sec5RhoL l * (if l = 0 then u 1 else 1 - u 1))
        (sec5RhoL l * (if l = 0 then 2 / 5 else 3 / 5)) {()} (fun _ ↦ flux (u 0) (u 1) l) 0 := rfl

/-- Strict positivity `Sw^2 + (1 - Sw)^3 > 0` across all `Sw ∈ Set.Icc 0 1`. -/
theorem sec5_sum_phaseMobility_pos {Sw : ℝ} (hSw : Sw ∈ Icc 0 1) :
    0 < sec5PhaseMobility 0 Sw + sec5PhaseMobility 1 Sw := by
  rw [sec5PhaseMobility_zero, sec5PhaseMobility_one, phaseMobility_def, phaseMobility_def,
    brooksCoreyRelPerm_def, brooksCoreyRelPerm_def]
  rcases le_or_gt Sw (1 / 2) with hle | hgt
  · nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 / 2 ≤ 1 - Sw) 3,
      sq_nonneg Sw]
  · nlinarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1 / 2) two_ne_zero,
      pow_nonneg (sub_nonneg.mpr hSw.2) 3]
/-- Global $C^\infty$ smoothness (`ContDiff ℝ ⊤`) in `Δp` of `sec5WaTotalVelocity`. -/
theorem contDiff_sec5WaTotalVelocity (pcapW : ℝ → ℝ) (SwL : ℝ) :
    ContDiff ℝ ⊤ (fun Δp ↦ sec5WaTotalVelocity pcapW Δp SwL) := by
  simp only [sec5WaTotalVelocity_def]
  exact contDiff_waTotalVelocity_coupled Finset.univ 1 _ _ _ _ _ _ _
/-- Global strict monotonicity (`StrictMono`) in `Δp` of `sec5WaTotalVelocity` on `SwL ∈ [0, 1]`. -/
theorem strictMono_sec5WaTotalVelocity (pcapW : ℝ → ℝ) {SwL : ℝ} (hSwL : SwL ∈ Icc 0 1) :
    StrictMono (fun Δp ↦ sec5WaTotalVelocity pcapW Δp SwL) := by
  simp only [sec5WaTotalVelocity_def]
  refine strictMono_waTotalVelocity_coupled zero_lt_one _ _ _ (fun m _ ↦ ?_)
    ⟨0, Finset.mem_univ 0, ?_⟩ _ _
  · fin_cases m
    · simp only [Fin.zero_eta, sec5PhaseMobility_zero, phaseMobility_def, brooksCoreyRelPerm_def]
      exact ⟨by positivity, by norm_num⟩
    · simp only [Fin.mk_one, sec5PhaseMobility_one, phaseMobility_def, brooksCoreyRelPerm_def]
      exact ⟨div_nonneg (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.mpr hSwL.2) 3)) zero_le_one,
        by norm_num⟩
  · simp only [sec5PhaseMobility_zero, phaseMobility_def, brooksCoreyRelPerm_def]
    linarith [sq_nonneg SwL]
private lemma contDiffAt_waPhaseTerm_of_contDiffAt {n : WithTop ℕ∞}
    (T γ refGrav refCap lamJ : ℝ) {lamI ΔΦ : ℝ → ℝ} {s₀ : ℝ}
    (hlamI : ContDiffAt ℝ n lamI s₀) (hΔΦ : ContDiffAt ℝ n ΔΦ s₀) :
    ContDiffAt ℝ n
      (fun s ↦ standardPhaseVelocity T
        (waMobility (waWeight γ refGrav refCap (ΔΦ s)) (lamI s) lamJ) (ΔΦ s)) s₀ := by
  have hw : ContDiffAt ℝ n (fun s ↦ waWeight γ refGrav refCap (ΔΦ s)) s₀ :=
    ((contDiff_waWeight γ refGrav refCap).contDiffAt.of_le le_top).comp s₀ hΔΦ
  have hmob : ContDiffAt ℝ n
      (fun s ↦ waMobility (waWeight γ refGrav refCap (ΔΦ s)) (lamI s) lamJ) s₀ := by
    simp only [waMobility_def]
    exact (hw.mul hlamI).add ((contDiffAt_const.sub hw).mul contDiffAt_const)
  simp only [standardPhaseVelocity_def]
  exact (contDiffAt_const.mul hmob).mul hΔΦ
/-- $C^2$ regularity (`ContDiffAt ℝ 2`) in left-cell saturation `SwL ∈ [0, 1]` of
`sec5WaTotalVelocity` when using the clamped $C^2$ cubic-spline capillary curve
`sec5CapillarySpline df₀ dfN`. -/
theorem contDiffAt_sec5WaTotalVelocity_spline (df₀ dfN Δp : ℝ) {SwL : ℝ}
    (hSwL : SwL ∈ Icc 0 1) :
    ContDiffAt ℝ 2 (fun s ↦ sec5WaTotalVelocity (sec5CapillarySpline df₀ dfN) Δp s) SwL := by
  let pcapW := sec5CapillarySpline df₀ dfN
  have hpcap : ContDiffAt ℝ 2 pcapW SwL := (contDiff_two_sec5CapillarySpline df₀ dfN).contDiffAt
  have hg0 : ContDiffAt ℝ 2 (fun s ↦ sec5GravDiff s 0) SwL := by
    have hfn : (fun s ↦ sec5GravDiff s 0) =
        fun s ↦ ((s * (618 / 100) + (1 / 5) * 6) / (s + 1 / 5)) * 1 * (-1) := by
      ext s; rw [sec5GravDiff_zero, gravityHeadDiff_def, satWeightedDensity_def]
    rw [hfn]
    have hdiv : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s * (618 / 100) + (1 / 5) * 6) / (s + 1 / 5)) SwL :=
      ((contDiffAt_id.mul contDiffAt_const).add contDiffAt_const).div
        (contDiffAt_id.add contDiffAt_const) (by linarith [hSwL.1])
    exact (hdiv.mul contDiffAt_const).mul contDiffAt_const
  have hg1 : ContDiffAt ℝ 2 (fun s ↦ sec5GravDiff s 1) SwL := by
    have hfn : (fun s ↦ sec5GravDiff s 1) =
        fun s ↦ (((1 - s) * (206 / 100) + (4 / 5) * 2) / ((1 - s) + 4 / 5)) * 1 * (-1) := by
      ext s; rw [sec5GravDiff_one, gravityHeadDiff_def, satWeightedDensity_def]
    rw [hfn]
    have hsub : ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 - s) SwL := contDiffAt_const.sub contDiffAt_id
    have hdiv : ContDiffAt ℝ 2
        (fun s : ℝ ↦ ((1 - s) * (206 / 100) + (4 / 5) * 2) / ((1 - s) + 4 / 5)) SwL :=
      ((hsub.mul contDiffAt_const).add contDiffAt_const).div
        (hsub.add contDiffAt_const) (by linarith [hSwL.2])
    exact (hdiv.mul contDiffAt_const).mul contDiffAt_const
  have hlam0 : ContDiffAt ℝ 2 (fun s ↦ sec5PhaseMobility 0 s) SwL := by
    have hfn : (fun s ↦ sec5PhaseMobility 0 s) = fun s ↦ brooksCoreyRelPerm 1 2 s / 1 := by
      ext s; rw [sec5PhaseMobility_zero, phaseMobility_def]
    rw [hfn]
    exact ((contDiff_brooksCoreyRelPerm 1 2).contDiffAt.of_le le_top).div
      contDiffAt_const one_ne_zero
  have hlam1 : ContDiffAt ℝ 2 (fun s ↦ sec5PhaseMobility 1 s) SwL := by
    have hfn : (fun s ↦ sec5PhaseMobility 1 s) = fun s ↦ brooksCoreyRelPerm 1 3 (1 - s) / 1 := by
      ext s; rw [sec5PhaseMobility_one, phaseMobility_def]
    rw [hfn]
    have hcomp : ContDiffAt ℝ 2 (fun s ↦ brooksCoreyRelPerm 1 3 (1 - s)) SwL :=
      ((contDiff_brooksCoreyRelPerm 1 3).contDiffAt.of_le le_top).comp SwL
        (contDiffAt_const.sub contDiffAt_id)
    exact hcomp.div contDiffAt_const one_ne_zero
  have hΔΦ0 : ContDiffAt ℝ 2
      (fun s ↦ capillaryPotentialDiff Δp (pcapW s - pcapW (1 / 5)) (sec5GravDiff s 0)) SwL := by
    simp only [capillaryPotentialDiff_def]
    exact (contDiffAt_const.sub (hpcap.sub contDiffAt_const)).sub hg0
  have hΔΦ1 : ContDiffAt ℝ 2 (fun s ↦ capillaryPotentialDiff Δp 0 (sec5GravDiff s 1)) SwL := by
    simp only [capillaryPotentialDiff_def]
    exact (contDiffAt_const.sub contDiffAt_const).sub hg1
  have hEq : (fun s ↦ sec5WaTotalVelocity pcapW Δp s) =
      fun s ↦
        standardPhaseVelocity 1
          (waMobility (waWeight (sec5ScalingGamma 0) (refGravityDiff 6 1 (-1))
            (refCapillaryDiff pcapW)
            (capillaryPotentialDiff Δp (pcapW s - pcapW (1 / 5)) (sec5GravDiff s 0)))
            (sec5PhaseMobility 0 s) (sec5PhaseMobility 0 (1 / 5)))
          (capillaryPotentialDiff Δp (pcapW s - pcapW (1 / 5)) (sec5GravDiff s 0)) +
        standardPhaseVelocity 1
          (waMobility (waWeight (sec5ScalingGamma 1) (refGravityDiff 6 1 (-1)) 0
            (capillaryPotentialDiff Δp 0 (sec5GravDiff s 1)))
            (sec5PhaseMobility 1 s) (sec5PhaseMobility 1 (1 / 5)))
          (capillaryPotentialDiff Δp 0 (sec5GravDiff s 1)) := by
    ext s
    rw [sec5WaTotalVelocity_def, waTotalVelocity_def, totalVelocity_eq_sum_standardPhaseVelocity,
      Fin.sum_univ_two]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
  change ContDiffAt ℝ 2 (fun s ↦ sec5WaTotalVelocity pcapW Δp s) SwL
  rw [hEq]
  exact (contDiffAt_waPhaseTerm_of_contDiffAt 1 (sec5ScalingGamma 0) (refGravityDiff 6 1 (-1))
    (refCapillaryDiff pcapW) (sec5PhaseMobility 0 (1 / 5)) hlam0 hΔΦ0).add
    (contDiffAt_waPhaseTerm_of_contDiffAt 1 (sec5ScalingGamma 1) (refGravityDiff 6 1 (-1))
      0 (sec5PhaseMobility 1 (1 / 5)) hlam1 hΔΦ1)
/-- Differentiability (`DifferentiableAt ℝ`) in left-cell saturation `SwL ∈ [0, 1]` of
`sec5WaTotalVelocity` when using the clamped $C^2$ cubic-spline capillary curve
`sec5CapillarySpline df₀ dfN`. -/
theorem differentiableAt_sec5WaTotalVelocity_spline (df₀ dfN Δp : ℝ) {SwL : ℝ}
    (hSwL : SwL ∈ Icc 0 1) :
    DifferentiableAt ℝ (fun s ↦ sec5WaTotalVelocity (sec5CapillarySpline df₀ dfN) Δp s) SwL :=
  (contDiffAt_sec5WaTotalVelocity_spline df₀ dfN Δp hSwL).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
/-- Non-differentiability (`¬ DifferentiableAt`) of `sec5PpuTotalVelocity` at the water
phase-potential flip when `SwL = 2 / 5` (`0.4 ≠ 0.2 = SwR`) and `pcapW (2 / 5) ≤ pcapW (1 / 5)`. -/
theorem not_differentiableAt_sec5PpuTotalVelocity_waterFlip {pcapW : ℝ → ℝ}
    (hpcap : pcapW (2 / 5) ≤ pcapW (1 / 5)) :
    let ΔpFlipW := (pcapW (2 / 5) - pcapW (1 / 5)) + sec5GravDiff (2 / 5) 0
    let ΔpFlipG := sec5GravDiff (2 / 5) 1
    ΔpFlipW ≠ ΔpFlipG ∧
      ¬ DifferentiableAt ℝ (fun Δp ↦ sec5PpuTotalVelocity pcapW Δp (2 / 5)) ΔpFlipW := by
  intro ΔpFlipW ΔpFlipG
  have hGravW : sec5GravDiff (2 / 5) 0 = -153 / 25 := by
    rw [sec5GravDiff_zero, gravityHeadDiff_def, satWeightedDensity_def]; norm_num
  have hGravG : sec5GravDiff (2 / 5) 1 = -709 / 350 := by
    rw [sec5GravDiff_one, gravityHeadDiff_def, satWeightedDensity_def]; norm_num
  have hFlipLt : ΔpFlipW < ΔpFlipG := by
    dsimp only [ΔpFlipW, ΔpFlipG]; rw [hGravW, hGravG]; linarith
  refine ⟨hFlipLt.ne, ?_⟩; simp only [sec5PpuTotalVelocity_def]
  refine not_differentiableAt_ppu_totalVelocity_coupled (Finset.mem_univ (0 : Fin 2))
    one_ne_zero ?_ ?_ ?_
  · rw [sec5PhaseMobility_zero, sec5PhaseMobility_zero, phaseMobility_def, phaseMobility_def,
      brooksCoreyRelPerm_def, brooksCoreyRelPerm_def]; norm_num
  · simp only [↓reduceIte, capillaryPotentialDiff_def, ΔpFlipW]; ring
  · intro m _ hm0
    have hm1 : m = 1 := by fin_cases m <;> tauto
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    subst hm1; rw [capillaryPotentialDiff_def]; simp only [h10, ↓reduceIte, sub_zero]
    exact sub_ne_zero.mpr hFlipLt.ne

private lemma potentialOrderParam_fin2_ne_zero {μI μJ potDiff : Fin 2 → ℝ}
    (hI0 : 0 < μI 0) (hJ1 : 0 < μJ 1) (hlt : potDiff 0 < potDiff 1) :
    ∀ m ∈ (Finset.univ : Finset (Fin 2)),
      potentialOrderParam Finset.univ μI μJ potDiff m ≠ 0 := fun m _ ↦ by
  rw [potentialOrderParam_def, Fin.sum_univ_two]
  have hnot : ¬ potDiff 1 < potDiff 0 := not_lt_of_ge hlt.le
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, lt_irrefl, hlt, hnot, ↓reduceIte,
    sub_self, mul_zero, zero_add, add_zero]
  · exact (mul_pos hJ1 (sub_pos.mpr hlt)).ne'
  · exact (mul_neg_of_pos_of_neg hI0 (sub_neg.mpr hlt)).ne
private lemma sum_huViscousMobility_fin2_pos (q : ℝ) {μI μJ : Fin 2 → ℝ}
    (hI : ∀ m : Fin 2, 0 < μI m) (hJ : ∀ m : Fin 2, 0 < μJ m) :
    0 < ∑ m : Fin 2, huViscousMobility q (μI m) (μJ m) := by
  rw [Fin.sum_univ_two]
  exact add_pos (by rw [huViscousMobility_def]; exact upwindSelect_pos (hI 0) (hJ 0))
    (by rw [huViscousMobility_def]; exact upwindSelect_pos (hI 1) (hJ 1))
private lemma huForceTerm_fin2_zero_pos {μ d : Fin 2 → ℝ}
    (hμ0 : 0 < μ 0) (hμ1 : 0 < μ 1) (hd : d 0 < d 1) :
    0 < (1 : ℝ) * ∑ m : Fin 2, (μ 0 * μ m / totalMobility Finset.univ μ) * (d m - d 0) := by
  rw [totalMobility_def, Fin.sum_univ_two, Fin.sum_univ_two, sub_self, mul_zero, zero_add, one_mul]
  exact mul_pos (div_pos (mul_pos hμ0 hμ1) (add_pos hμ0 hμ1)) (sub_pos.mpr hd)
private lemma wahuTvComponentFlux_fin2_water_pos (refGrav : ℝ) (γ refCap ρI ρJ lamI lamJ
    gDiff pcapDiff ΔΦ : Fin 2 → ℝ) (hρI : 0 < ρI 0) (hρJ : 0 < ρJ 0)
    (hlamI : ∀ m : Fin 2, 0 < lamI m) (hlamJ : ∀ m : Fin 2, 0 < lamJ m)
    (hg : gDiff 0 < gDiff 1) (hp : pcapDiff 0 < pcapDiff 1) (hΔΦ : ∀ m : Fin 2, 0 < ΔΦ m) :
    0 < wahuTvComponentFlux Finset.univ 1 refGrav γ refCap
      (fun l ↦ if (0 : Fin 2) = l then 1 else 0) (fun l ↦ if (0 : Fin 2) = l then 1 else 0)
      ρI ρJ lamI lamJ gDiff pcapDiff ΔΦ := by
  let ut := waTotalVelocity Finset.univ 1 refGrav γ refCap lamI lamJ ΔΦ
  have hTerm (m : Fin 2) :
      0 < waMobility (waWeight (γ m) refGrav (refCap m) (ΔΦ m)) (lamI m) (lamJ m) * ΔΦ m := by
    obtain ⟨h0, h1⟩ := waWeight_mem_Ioo (γ m) refGrav (refCap m) (ΔΦ m)
    exact mul_pos (waMobility_pos_of_add_pos h0 h1 (hlamI m).le (hlamJ m).le
      (add_pos (hlamI m) (hlamJ m))) (hΔΦ m)
  have hut : 0 < ut := by
    dsimp only [ut]; rw [waTotalVelocity_def, totalVelocity_def, one_mul, Fin.sum_univ_two]
    exact add_pos (hTerm 0) (hTerm 1)
  have hV0 : 0 < huViscousTerm Finset.univ ut
      (fun m ↦ huViscousMobility ut (lamI m) (lamJ m)) 0 := by
    rw [huViscousTerm_def, fractionalFlow_def, totalMobility_def]
    refine mul_pos (div_pos ?_ (sum_huViscousMobility_fin2_pos ut hlamI hlamJ)) hut
    rw [huViscousMobility_def]; exact upwindSelect_pos (hlamI 0) (hlamJ 0)
  have hG0 : 0 < huGravityTerm Finset.univ 1
      (huGravityMobility Finset.univ lamI lamJ gDiff) gDiff 0 := by
    rw [huGravityTerm_def]
    refine huForceTerm_fin2_zero_pos ?_ ?_ hg <;> rw [huGravityMobility_def] <;>
      exact upwindSelect_pos (hlamI _) (hlamJ _)
  have hC0 : 0 < huCapillaryTerm Finset.univ 1
      (huCapillaryMobility Finset.univ lamI lamJ pcapDiff) pcapDiff 0 := by
    rw [huCapillaryTerm_def]
    refine huForceTerm_fin2_zero_pos ?_ ?_ hp <;> rw [huCapillaryMobility_def] <;>
      exact upwindSelect_pos (hlamI _) (hlamJ _)
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  rw [wahuTvComponentFlux_def]; dsimp only; rw [huTvComponentFlux_def, Fin.sum_univ_two]
  simp only [↓reduceIte, h01, one_mul, zero_mul, upwindSelect_same, add_zero]
  exact add_pos (add_pos (mul_pos (upwindSelect_pos hρI hρJ) hV0)
    (mul_pos (upwindSelect_pos hρI hρJ) hG0)) (mul_pos (upwindSelect_pos hρI hρJ) hC0)

/-- **Two-Phase Water–Gas One-Cell `WA-HU` Benchmark Witness**: on the concrete water–gas state
(`SwL = 2 / 5`, `SwR = 1 / 5`, `Δp = 20`, capillary curve `(5 / 2) * (1 / S) ^ (1 / 4)`, diagonal
compositions), verifies `γ_w = 2`, `γ_g = 6`, global smoothness and strict monotonicity of
`sec5WaTotalVelocity`, the `sec5PpuTotalVelocity` water-flip kink, nonzero `huGravityParam` and
`huCapillaryParam` for phase and mass mobilities, conservation and skew-symmetry of
`wahuTvPhaseVelocity`, `wahuTvComponentFlux`, `wahuTmPhaseMassFlux`, and `wahuTmComponentFlux`, and
nonzero `sec5OneCellResidual` under the coupled `WA-HU TV` component flux at
`(230 + pcap5 (1 / 5), 2 / 5)` with $p_{w,R} = 210$ and $p_{g,R} = 210 + p_{cap,w}(1 / 5)$. -/
theorem sec5_oneCell_analysis_witness :
    let phases : Finset (Fin 2) := Finset.univ
    let comps : Finset (Fin 2) := Finset.univ
    let pcap5 : ℝ → ℝ := fun S ↦ (5 / 100000) * sec5CapillaryTableLaw S
    let refGrav : ℝ := refGravityDiff 6 1 (-1)
    let refCap : Fin 2 → ℝ := fun l ↦ if l = 0 then refCapillaryDiff pcap5 else 0
    let xI : Fin 2 → Fin 2 → ℝ := fun c l ↦ if c = l then 1 else 0
    let lamI : Fin 2 → ℝ := fun l ↦ sec5PhaseMobility l (2 / 5)
    let lamJ : Fin 2 → ℝ := fun l ↦ sec5PhaseMobility l (1 / 5)
    let ΛI : Fin 2 → ℝ := fun l ↦ sec5RhoL l * lamI l
    let ΛJ : Fin 2 → ℝ := fun l ↦ sec5RhoR l * lamJ l
    let gDiff : Fin 2 → ℝ := sec5GravDiff (2 / 5)
    let pcapDiff : Fin 2 → ℝ := fun l ↦ if l = 0 then pcap5 (2 / 5) - pcap5 (1 / 5) else 0
    let ΔΦ : Fin 2 → ℝ := fun l ↦ capillaryPotentialDiff 20 (pcapDiff l) (gDiff l)
    let ΔpFlipW := pcapDiff 0 + gDiff 0
    let ΔpFlipG := gDiff 1
    let fluxTv : ℝ → ℝ → Fin 2 → ℝ := fun pL SwL c ↦
      let dpCap : Fin 2 → ℝ := fun l ↦ if l = 0 then pcap5 SwL - pcap5 (1 / 5) else 0
      let dg : Fin 2 → ℝ := sec5GravDiff SwL
      wahuTvComponentFlux phases 1 refGrav sec5ScalingGamma refCap (xI c) (xI c)
        sec5RhoL sec5RhoR (fun l ↦ sec5PhaseMobility l SwL) lamJ dg dpCap
        (fun l ↦ capillaryPotentialDiff (pL - (210 + pcap5 (1 / 5))) (dpCap l) (dg l))
    let uEval : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![230 + pcap5 (1 / 5), 2 / 5]
    sec5ScalingGamma 0 = 2 ∧ sec5ScalingGamma 1 = 6 ∧
      (∀ SwL ∈ Icc (0 : ℝ) 1, 0 < sec5PhaseMobility 0 SwL + sec5PhaseMobility 1 SwL ∧
        ContDiff ℝ ⊤ (fun Δp ↦ sec5WaTotalVelocity pcap5 Δp SwL) ∧
        StrictMono (fun Δp ↦ sec5WaTotalVelocity pcap5 Δp SwL)) ∧
      ΔpFlipW ≠ ΔpFlipG ∧
      ¬ DifferentiableAt ℝ (fun Δp ↦ sec5PpuTotalVelocity pcap5 Δp (2 / 5)) ΔpFlipW ∧
      (∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0) ∧
      (∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0) ∧
      (∀ m ∈ phases, huGravityParam phases ΛI ΛJ gDiff m ≠ 0) ∧
      (∀ m ∈ phases, huCapillaryParam phases ΛI ΛJ pcapDiff m ≠ 0) ∧
      (∑ l ∈ phases, wahuTvPhaseVelocity phases 1 refGrav sec5ScalingGamma refCap
        lamI lamJ gDiff pcapDiff ΔΦ l =
        waTotalVelocity phases 1 refGrav sec5ScalingGamma refCap lamI lamJ ΔΦ) ∧
      (∑ l ∈ phases, wahuTmPhaseMassFlux phases 1 refGrav sec5ScalingGamma refCap
        ΛI ΛJ gDiff pcapDiff ΔΦ l =
        waTotalMassFlux phases 1 refGrav sec5ScalingGamma refCap ΛI ΛJ ΔΦ) ∧
      (∑ c ∈ comps, wahuTmComponentFlux phases 1 refGrav sec5ScalingGamma refCap
        (xI c) (xI c) ΛI ΛJ gDiff pcapDiff ΔΦ =
        waTotalMassFlux phases 1 refGrav sec5ScalingGamma refCap ΛI ΛJ ΔΦ) ∧
      (∀ l ∈ phases, wahuTvPhaseVelocity phases 1 (-refGrav) sec5ScalingGamma refCap lamJ lamI
        (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) l =
        -wahuTvPhaseVelocity phases 1 refGrav sec5ScalingGamma refCap lamI lamJ gDiff pcapDiff
          ΔΦ l) ∧
      (∀ c ∈ comps, wahuTvComponentFlux phases 1 (-refGrav) sec5ScalingGamma refCap (xI c) (xI c)
        sec5RhoR sec5RhoL lamJ lamI (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) =
        -wahuTvComponentFlux phases 1 refGrav sec5ScalingGamma refCap (xI c) (xI c)
          sec5RhoL sec5RhoR lamI lamJ gDiff pcapDiff ΔΦ) ∧
      (∀ l ∈ phases, wahuTmPhaseMassFlux phases 1 (-refGrav) sec5ScalingGamma refCap ΛJ ΛI
        (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) l =
        -wahuTmPhaseMassFlux phases 1 refGrav sec5ScalingGamma refCap ΛI ΛJ gDiff pcapDiff ΔΦ l) ∧
      (∀ c ∈ comps, wahuTmComponentFlux phases 1 (-refGrav) sec5ScalingGamma refCap (xI c) (xI c)
        ΛJ ΛI (fun m ↦ -gDiff m) (fun m ↦ -pcapDiff m) (fun m ↦ -ΔΦ m) =
        -wahuTmComponentFlux phases 1 refGrav sec5ScalingGamma refCap (xI c) (xI c) ΛI ΛJ
          gDiff pcapDiff ΔΦ) ∧
      sec5OneCellResidual fluxTv uEval ≠ 0 := by
  intro phases comps pcap5 refGrav refCap xI lamI lamJ ΛI ΛJ gDiff pcapDiff ΔΦ ΔpFlipW ΔpFlipG
    fluxTv uEval
  have hpcapLt : pcap5 (2 / 5) < pcap5 (1 / 5) := by
    dsimp only [pcap5]; rw [sec5CapillaryTableLaw_def, sec5CapillaryTableLaw_def]
    exact mul_lt_mul_of_pos_left (strictAntiOn_brooksCoreyCapillary (by norm_num) (by norm_num)
      (by norm_num : (1 / 5 : ℝ) ∈ Ioi 0) (by norm_num : (2 / 5 : ℝ) ∈ Ioi 0)
      (by norm_num)) (by norm_num)
  obtain ⟨hFlipNe, hNotDiff⟩ := not_differentiableAt_sec5PpuTotalVelocity_waterFlip hpcapLt.le
  have hg0 : gDiff 0 = -153 / 25 := by
    simp only [gDiff, sec5GravDiff_zero, gravityHeadDiff_def, satWeightedDensity_def]; norm_num
  have hg1 : gDiff 1 = -709 / 350 := by
    simp only [gDiff, sec5GravDiff_one, gravityHeadDiff_def, satWeightedDensity_def]; norm_num
  have hgLt : gDiff 0 < gDiff 1 := by rw [hg0, hg1]; norm_num
  have hpLt : pcapDiff 0 < pcapDiff 1 := by simpa [pcapDiff] using hpcapLt
  have hlamI (m : Fin 2) : 0 < lamI m := by
    fin_cases m <;> simp [lamI, phaseMobility_def, brooksCoreyRelPerm_def]; norm_num
  have hlamJ (m : Fin 2) : 0 < lamJ m := by
    fin_cases m <;> simp [lamJ, phaseMobility_def, brooksCoreyRelPerm_def]; norm_num
  have hΛI (m : Fin 2) : 0 < ΛI m := by fin_cases m <;> exact mul_pos (by simp) (hlamI _)
  have hΛJ (m : Fin 2) : 0 < ΛJ m := by fin_cases m <;> exact mul_pos (by simp) (hlamJ _)
  have hωG : ∀ m ∈ phases, huGravityParam phases lamI lamJ gDiff m ≠ 0 := fun m hm ↦ by
    rw [huGravityParam_def]; exact potentialOrderParam_fin2_ne_zero (hlamI 0) (hlamJ 1) hgLt m hm
  have hωC : ∀ m ∈ phases, huCapillaryParam phases lamI lamJ pcapDiff m ≠ 0 := fun m hm ↦ by
    rw [huCapillaryParam_def]; exact potentialOrderParam_fin2_ne_zero (hlamI 0) (hlamJ 1) hpLt m hm
  have hωGM : ∀ m ∈ phases, huGravityParam phases ΛI ΛJ gDiff m ≠ 0 := fun m hm ↦ by
    rw [huGravityParam_def]; exact potentialOrderParam_fin2_ne_zero (hΛI 0) (hΛJ 1) hgLt m hm
  have hωCM : ∀ m ∈ phases, huCapillaryParam phases ΛI ΛJ pcapDiff m ≠ 0 := fun m hm ↦ by
    rw [huCapillaryParam_def]; exact potentialOrderParam_fin2_ne_zero (hΛI 0) (hΛJ 1) hpLt m hm
  have hx : ∀ l ∈ phases, ∑ c ∈ comps, xI c l = 1 := fun l _ ↦ by fin_cases l <;> simp [comps, xI]
  have hΔΦPos (m : Fin 2) : 0 < ΔΦ m := by
    fin_cases m <;> simp [ΔΦ, pcapDiff, capillaryPotentialDiff_def, hg0, hg1] <;> linarith
  have hResNe : sec5OneCellResidual fluxTv uEval ≠ 0 := fun hZero ↦ by
    have hCoord0 : sec5OneCellResidual fluxTv uEval 0 = 0 := by rw [hZero]; rfl
    have hEqFlux : sec5OneCellResidual fluxTv uEval 0 = wahuTvComponentFlux phases 1 refGrav
        sec5ScalingGamma refCap (xI 0) (xI 0) sec5RhoL sec5RhoR lamI lamJ gDiff pcapDiff ΔΦ := by
      rw [sec5OneCellResidual_apply, discreteMassResidual_def]
      simp only [uEval, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, sub_self, zero_div,
        mul_zero, zero_add, Finset.sum_singleton, sub_zero]
      dsimp only [fluxTv]; congr 1; ext l
      rw [(by ring : (230 : ℝ) + pcap5 (1 / 5) - (210 + pcap5 (1 / 5)) = 20)]
    linarith [wahuTvComponentFlux_fin2_water_pos refGrav sec5ScalingGamma refCap sec5RhoL sec5RhoR
      lamI lamJ gDiff pcapDiff ΔΦ (by simp) (by simp) hlamI hlamJ hgLt hpLt hΔΦPos]
  exact ⟨sec5ScalingGamma_zero, sec5ScalingGamma_one,
    fun SwL hSwL ↦ ⟨sec5_sum_phaseMobility_pos hSwL, contDiff_sec5WaTotalVelocity pcap5 SwL,
      strictMono_sec5WaTotalVelocity pcap5 hSwL⟩,
    hFlipNe, hNotDiff, hωG, hωC, hωGM, hωCM,
    sum_wahuTvPhaseVelocity_eq_waTotalVelocity _ _ _ _ _ _ _ _ _ _
      (by rw [totalMobility_def]; exact (sum_huViscousMobility_fin2_pos _ hlamI hlamJ).ne'),
    sum_wahuTmPhaseMassFlux_eq_waTotalMassFlux _ _ _ _ _ _ _ _ _ _
      (by rw [totalMassMobility_def]; exact (sum_huViscousMobility_fin2_pos _ hΛI hΛJ).ne'),
    sum_wahuTmComponentFlux_eq_waTotalMassFlux _ _ _ _ _ _ _ _ _ _ _ _ _ hx hx
      (by rw [totalMassMobility_def]; exact (sum_huViscousMobility_fin2_pos _ hΛI hΛJ).ne'),
    fun l hl ↦ wahuTvPhaseVelocity_skew _ _ _ _ _ _ _ _ _ _ hl hωG hωC,
    fun c _ ↦ wahuTvComponentFlux_skew _ _ _ _ _ (xI c) (xI c) _ _ _ _ _ _ _ hωG hωC,
    fun l hl ↦ wahuTmPhaseMassFlux_skew _ _ _ _ _ _ _ _ _ _ hl hωGM hωCM,
    fun c _ ↦ wahuTmComponentFlux_skew _ _ _ _ _ (xI c) (xI c) _ _ _ _ _ hωGM hωCM, hResNe⟩

/-- **Curved Nonlinear 2D Continuous Newton Path Witness**: constructs the smooth nonlinear planar
residual `R u = (u 0 + (u 1) ^ 2, u 1)` on `EuclideanSpace ℝ (Fin 2)` with root `uStar = 0` and
curved trajectory `γ t = (exp (-t) - exp (-2 * t), exp (-t))`, verifying `R uStar = 0`,
`0 < ‖R (γ 0)‖`, non-constant Fréchet Jacobian (`fderiv ℝ R (γ 0) ≠ fderiv ℝ R uStar`), strict
transverse curvature (`γ 0 0 = 0`, `uStar 0 = 0`, `γ 1 0 ≠ 0`, and `∀ t > 0, 0 < γ t 0`),
`IsContinuousNewtonPathOn R γ (Set.Ici 0)`, exact exponential $L^2$ decay
`‖R (γ t)‖ = exp (-t) * ‖R (γ 0)‖` for `t ≥ 0`, and convergence `‖R (γ t)‖ → 0` as `t → +∞`. -/
theorem curved_continuousNewtonPath_witness :
    let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u 0 + (u 1) ^ 2, u 1]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![Real.exp (-t) - Real.exp (-2 * t), Real.exp (-t)]
    let uStar : EuclideanSpace ℝ (Fin 2) := 0
    R uStar = 0 ∧ 0 < ‖R (γ 0)‖ ∧ fderiv ℝ R (γ 0) ≠ fderiv ℝ R uStar ∧
      γ 0 0 = 0 ∧ uStar 0 = 0 ∧ γ 1 0 ≠ 0 ∧ (∀ t > 0, 0 < γ t 0) ∧
      IsContinuousNewtonPathOn R γ (Ici 0) ∧
      (∀ t ≥ 0, ‖R (γ t)‖ = Real.exp (-t) * ‖R (γ 0)‖) ∧
      Tendsto (fun t ↦ ‖R (γ t)‖) atTop (𝓝 0) := by
  intro R γ uStar
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let ι₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
  have hRFDeriv (u : EuclideanSpace ℝ (Fin 2)) :=
    ((ι₀.hasFDerivAt.comp u ((p₀.hasFDerivAt (x := u)).add
      ((p₁.hasFDerivAt (x := u)).mul (p₁.hasFDerivAt (x := u))))).add
      (ι₁.hasFDerivAt.comp u (p₁.hasFDerivAt (x := u)))).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ show R v = _ by
        ext i; fin_cases i <;> simp [R, ι₀, ι₁, p₀, p₁, e₀, e₁, sq])
  have hExp2 (τ : ℝ) : Real.exp (-2 * τ) = Real.exp (-τ) * Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hPath : IsContinuousNewtonPathOn R γ (Ici 0) := fun t _ ↦ by
    have hExp1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
    have hγDeriv := ((ι₀.hasFDerivAt.comp_hasDerivAt t (hExp1.sub (hExp1.mul hExp1))).add
        (ι₁.hasFDerivAt.comp_hasDerivAt t hExp1)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ show γ τ = _ by
        dsimp only [γ]; rw [hExp2 τ]; ext i; fin_cases i <;> simp [ι₀, ι₁, e₀, e₁])
    refine ⟨(hRFDeriv (γ t)).differentiableAt, hγDeriv.differentiableAt, ?_⟩
    rw [(hRFDeriv (γ t)).fderiv, hγDeriv.deriv]
    have hγt : γ t = WithLp.toLp 2 ![Real.exp (-t) - Real.exp (-t) * Real.exp (-t),
        Real.exp (-t)] := by dsimp only [γ]; rw [hExp2 t]
    rw [hγt]; ext i; fin_cases i <;> simp [R, ι₀, ι₁, p₀, p₁, e₀, e₁]; ring
  have hRuStar : R uStar = 0 := by ext i; fin_cases i <;> simp [R, uStar]
  have hRγ0Ne : R (γ 0) ≠ 0 := fun h0 ↦ by
    have h1 : R (γ 0) 1 = 0 := congrArg (· 1) h0; simp [R, γ] at h1
  have hJacNe : fderiv ℝ R (γ 0) ≠ fderiv ℝ R uStar := fun hEq ↦ by
    have hEval : fderiv ℝ R (γ 0) e₁ 0 = fderiv ℝ R uStar e₁ 0 := by rw [hEq]
    rw [(hRFDeriv (γ 0)).fderiv, (hRFDeriv uStar).fderiv] at hEval
    simp [γ, uStar, ι₀, ι₁, p₀, p₁, e₀, e₁] at hEval
  have hCurv : ∀ t > 0, 0 < γ t 0 := fun t ht ↦ by
    simp only [γ, Matrix.cons_val_zero]; exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  exact ⟨hRuStar, norm_pos_iff.mpr hRγ0Ne, hJacNe, by simp [γ], rfl, (hCurv 1 zero_lt_one).ne',
    hCurv, hPath, fun t ht ↦ (hPath.mono Icc_subset_Ici_self).norm_residual_eq ⟨ht, le_rfl⟩,
    hPath.tendsto_norm_residual_atTop⟩

end Section5OneCell

end Papers.arxiv_2106_03317

end
