module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.PermeatorPotential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crossflow Differential-Algebraic Permeator Solution and Properties P1, P2, P4

Formalization under standard Lean axioms of the single-stage crossflow differential-algebraic
equation (DAE) system, its exact forward and converse analytical solution via the crossflow state
potential, existence and uniqueness of DAE trajectories and exit states, and single-stage
enrichment properties P1, P2, and P4 in Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty,
Mohit Tawarmalani, and Rakesh Agrawal, *Optimal Design of Membrane Cascades for Gaseous and Liquid
Mixtures via MINLP* (`arXiv:2102.05226v1`).

## Main declarations

- **Forward and converse analytical crossflow solution and existence/uniqueness**:
  - `Papers.«arxiv-2102.05226».IsCrossflowSolution.hasDerivAt_crossflowPotential`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution.isAnalyticalPermeator`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution.integral_separation_of_variables`,
    `Papers.«arxiv-2102.05226».crossflowPermeateTrajectory`,
    `Papers.«arxiv-2102.05226».crossflowRetentateTrajectory`,
    `Papers.«arxiv-2102.05226».isCrossflowSolution_trajectory`,
    `Papers.«arxiv-2102.05226».existsUnique_isCrossflowSolution_on_Icc`,
    `Papers.«arxiv-2102.05226».isAnalyticalPermeator_iff_exists_isCrossflowSolution`,
    `Papers.«arxiv-2102.05226».existsUnique_analyticalPermeator_exit`.
- **Single-stage properties P1, P2, and P4 (trajectory and algebraic forms)**:
  - `Papers.«arxiv-2102.05226».IsCrossflowSolution.retentate_monotone`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution.xOut_le_xIn`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution.permeate_monotone`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution.yOut_le_yIn`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution.yPer_mem_Icc`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.permeate_eq_permeateOfRetentate`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.yOut_le_yIn`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.yOut_lt_yIn`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.xOut_le_xIn`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.xOut_lt_xIn`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.xIn_le_yPer`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator.yPer_mem_Icc`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Crossflow DAE, analytical separation-of-variables solution, and exit-state solvability
  (lines 229–262 and 1230–1244): `IsCrossflowSolution.hasDerivAt_crossflowPotential`,
  `IsCrossflowSolution.isAnalyticalPermeator`,
  `IsCrossflowSolution.integral_separation_of_variables`,
  `isCrossflowSolution_trajectory`, `existsUnique_isCrossflowSolution_on_Icc`,
  `isAnalyticalPermeator_iff_exists_isCrossflowSolution`,
  `existsUnique_analyticalPermeator_exit`.
- Single-stage properties P1, P2, and P4 (lines 326–339):
  `IsCrossflowSolution.retentate_monotone`, `IsCrossflowSolution.xOut_le_xIn`,
  `IsCrossflowSolution.permeate_monotone`, `IsCrossflowSolution.yOut_le_yIn`,
  `IsCrossflowSolution.yPer_mem_Icc`, `IsAnalyticalPermeator.xOut_le_xIn`,
  `IsAnalyticalPermeator.xIn_le_yPer`, `IsAnalyticalPermeator.yPer_mem_Icc`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Forward and converse analytical crossflow solution and existence/uniqueness -/

section AnalyticalSolution

/-- Derivative of the crossflow potential $f \mapsto V(S, k, y(f), f)$ vanishes identically on
$(f^{\mathrm{out}}, f^{\mathrm{in}})$ along every crossflow DAE solution. -/
theorem IsCrossflowSolution.hasDerivAt_crossflowPotential {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) {f : ℝ} (hf : f ∈ Set.Icc fOut fIn)
    (hopen : f ∈ interior (Set.Icc fOut fIn)) :
    HasDerivAt (fun t ↦ crossflowPotential S k (y t) t) 0 f := by
  have hS := hsol.selectivity_gt_one
  have hk := hsol.driving_pos
  have hfpos : 0 < f := lt_of_lt_of_le hsol.flow_out_pos hf.1
  have hyoo : y f ∈ Set.Ioo (0 : ℝ) 1 := hsol.permeate_mem_Ioo f hf
  have hD : 0 < S - (S - 1) * y f := by
    have : 0 ≤ (S - 1) * (1 - y f) := mul_nonneg (by linarith) (by linarith [hyoo.2])
    linarith
  have hzpos : 0 < fluxGap S k (y f) := fluxGap_pos hS hk hyoo
  have hy_deriv : HasDerivAt y (deriv y f) f := (hsol.differentiable_y f hf).hasDerivAt
  have hcomp_eq : x =ᶠ[nhds f] fun t ↦ retentateOfPermeate S k (y t) := by
    filter_upwards [isOpen_interior.mem_nhds hopen] with t ht
    exact hsol.flux_eq t (interior_subset ht)
  have hx_from_y : HasDerivAt x
      ((1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y f) ^ 2) * deriv y f) f :=
    ((hasDerivAt_retentateOfPermeate k hD.ne').comp f hy_deriv).congr_of_eventuallyEq hcomp_eq
  have hx_ode : HasDerivAt x (fluxGap S k (y f) / f) f := by
    have h1 := hsol.hasDeriv_x f hf
    have hgap : y f - x f = fluxGap S k (y f) := by
      rw [hsol.flux_eq f hf, retentateOfPermeate_apply]
      ring
    rwa [hgap] at h1
  have hdx_eq : (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y f) ^ 2) * deriv y f =
      fluxGap S k (y f) / f := hx_from_y.unique hx_ode
  have hphi_y := (hasDerivAt_crossflowStatePotential hS hk hyoo).comp f hy_deriv
  have hlog_f : HasDerivAt (fun t ↦ k * (S - 1) ^ 2 * Real.log t)
      (k * (S - 1) ^ 2 * f⁻¹) f :=
    (Real.hasDerivAt_log hfpos.ne').const_mul (k * (S - 1) ^ 2)
  have hpot := hphi_y.sub hlog_f
  have hzero :
      ((k * (S - 1) ^ 2 / fluxGap S k (y f)) *
          (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y f) ^ 2)) * deriv y f -
        k * (S - 1) ^ 2 * f⁻¹ = 0 := by
    have hmul :
        ((k * (S - 1) ^ 2 / fluxGap S k (y f)) *
            (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y f) ^ 2)) * deriv y f =
          (k * (S - 1) ^ 2 / fluxGap S k (y f)) * (fluxGap S k (y f) / f) := by
      rw [mul_assoc, hdx_eq]
    rw [hmul]
    field_simp [hzpos.ne', hfpos.ne']
    ring
  rw [hzero] at hpot
  exact hpot

/-- Forward analytical solution theorem: every differentiable crossflow DAE solution on
$[f^{\mathrm{out}}, f^{\mathrm{in}}]$ satisfies `IsAnalyticalPermeator` with stage cut
$\theta = (f^{\mathrm{in}} - f^{\mathrm{out}}) / f^{\mathrm{in}}$. -/
theorem IsCrossflowSolution.isAnalyticalPermeator {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) :
    IsAnalyticalPermeator S k (x fIn) (x fOut) (y fIn) (y fOut)
      (y fIn - x fIn) (y fOut - x fOut) ((fIn - fOut) / fIn) := by
  have hS := hsol.selectivity_gt_one
  have hk := hsol.driving_pos
  have hfIn_pos : 0 < fIn := lt_of_lt_of_le hsol.flow_out_pos hsol.flow_le
  have hmem_out : fOut ∈ Set.Icc fOut fIn := ⟨le_rfl, hsol.flow_le⟩
  have hmem_in : fIn ∈ Set.Icc fOut fIn := ⟨hsol.flow_le, le_rfl⟩
  have hgapIn : y fIn - x fIn = fluxGap S k (y fIn) := by
    rw [hsol.flux_eq fIn hmem_in, retentateOfPermeate_apply]
    ring
  have hgapOut : y fOut - x fOut = fluxGap S k (y fOut) := by
    rw [hsol.flux_eq fOut hmem_out, retentateOfPermeate_apply]
    ring
  rw [isAnalyticalPermeator_iff]
  refine ⟨?_, rfl, rfl, hgapIn, hgapOut⟩
  have hcont : ContinuousOn (fun t ↦ crossflowPotential S k (y t) t) (Set.Icc fOut fIn) := by
    intro f hf
    have hfpos : 0 < f := lt_of_lt_of_le hsol.flow_out_pos hf.1
    have hyoo : y f ∈ Set.Ioo (0 : ℝ) 1 := hsol.permeate_mem_Ioo f hf
    have hyc : ContinuousAt y f := (hsol.differentiable_y f hf).continuousAt
    have hc_phi : ContinuousAt (fun t ↦ crossflowStatePotential S k (y t)) f :=
      (hasDerivAt_crossflowStatePotential hS hk hyoo).continuousAt.comp hyc
    have hc_log : ContinuousAt (fun t ↦ k * (S - 1) ^ 2 * Real.log t) f :=
      continuousAt_const.mul (Real.continuousAt_log hfpos.ne')
    exact (hc_phi.sub hc_log).continuousWithinAt
  have hconst : crossflowPotential S k (y fOut) fOut = crossflowPotential S k (y fIn) fIn := by
    have hmono : MonotoneOn (fun t ↦ crossflowPotential S k (y t) t) (Set.Icc fOut fIn) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc fOut fIn) hcont (fun f hf ↦ ?_) (fun f hf ↦ ?_)
      · exact (hsol.hasDerivAt_crossflowPotential
          (interior_subset hf) hf).differentiableAt.differentiableWithinAt
      · rw [(hsol.hasDerivAt_crossflowPotential (interior_subset hf) hf).deriv]
    have hanti : AntitoneOn (fun t ↦ crossflowPotential S k (y t) t) (Set.Icc fOut fIn) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc fOut fIn) hcont (fun f hf ↦ ?_) (fun f hf ↦ ?_)
      · exact (hsol.hasDerivAt_crossflowPotential
          (interior_subset hf) hf).differentiableAt.differentiableWithinAt
      · rw [(hsol.hasDerivAt_crossflowPotential (interior_subset hf) hf).deriv]
    exact le_antisymm (hmono hmem_out hmem_in hsol.flow_le) (hanti hmem_out hmem_in hsol.flow_le)
  have h1mθ : 1 - (fIn - fOut) / fIn = fOut / fIn := by
    field_simp [hfIn_pos.ne']
    ring
  rw [hgapIn, hgapOut, h1mθ, Real.log_div hsol.flow_out_pos.ne' hfIn_pos.ne']
  rw [crossflowPotential_apply, crossflowPotential_apply] at hconst
  linear_combination hconst

/-- Separation-of-variables integral identity along any crossflow DAE solution:
$$\frac{1}{k (S - 1)^2} \int_{y(f^{\mathrm{in}})}^{y(f^{\mathrm{out}})}
  \left(\frac{S}{y} + \frac{1}{1 - y}\right) dy
  - \int_{y(f^{\mathrm{in}}) - x(f^{\mathrm{in}})}^{y(f^{\mathrm{out}}) - x(f^{\mathrm{out}})}
    \frac{1}{z}\,dz
  = \int_{f^{\mathrm{in}}}^{f^{\mathrm{out}}} \frac{1}{f}\,df.$$ -/
theorem IsCrossflowSolution.integral_separation_of_variables {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) :
    (1 / (k * (S - 1) ^ 2)) *
        (∫ u in y fIn..y fOut, (S / u + (1 : ℝ) / (1 - u))) -
      (∫ z in (y fIn - x fIn)..(y fOut - x fOut), ((1 : ℝ) / z)) =
      ∫ f in fIn..fOut, ((1 : ℝ) / f) := by
  have hS := hsol.selectivity_gt_one
  have hk := hsol.driving_pos
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
  have hkS1 : k * (S - 1) ^ 2 ≠ 0 := mul_ne_zero hk.ne' (pow_ne_zero 2 hS1)
  have hfIn_pos : 0 < fIn := lt_of_lt_of_le hsol.flow_out_pos hsol.flow_le
  have hyIn_oo : y fIn ∈ Set.Ioo (0 : ℝ) 1 := hsol.permeate_mem_Ioo fIn ⟨hsol.flow_le, le_rfl⟩
  have hyOut_oo : y fOut ∈ Set.Ioo (0 : ℝ) 1 := hsol.permeate_mem_Ioo fOut ⟨le_rfl, hsol.flow_le⟩
  have hanal := hsol.isAnalyticalPermeator
  rw [isAnalyticalPermeator_iff] at hanal
  obtain ⟨heq, -, -, hgapIn, hgapOut⟩ := hanal
  have hzIn_pos : 0 < y fIn - x fIn := by
    rw [hgapIn]; exact fluxGap_pos hS hk hyIn_oo
  have hzOut_pos : 0 < y fOut - x fOut := by
    rw [hgapOut]; exact fluxGap_pos hS hk hyOut_oo
  have hy_uIcc : ∀ u ∈ Set.uIcc (y fIn) (y fOut), u ∈ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨lt_of_lt_of_le (lt_min hyIn_oo.1 hyOut_oo.1) hu.1,
      lt_of_le_of_lt hu.2 (max_lt hyIn_oo.2 hyOut_oo.2)⟩
  have hz_uIcc : ∀ z ∈ Set.uIcc (y fIn - x fIn) (y fOut - x fOut), 0 < z := fun z hz ↦
    lt_of_lt_of_le (lt_min hzIn_pos hzOut_pos) hz.1
  have hf_uIcc : ∀ f ∈ Set.uIcc fIn fOut, 0 < f := fun f hf ↦
    lt_of_lt_of_le (lt_min hfIn_pos hsol.flow_out_pos) hf.1
  have hint_y : ∫ u in y fIn..y fOut, (S / u + (1 : ℝ) / (1 - u)) =
      (S * Real.log (y fOut) - Real.log (1 - y fOut)) -
        (S * Real.log (y fIn) - Real.log (1 - y fIn)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ S * Real.log u - Real.log (1 - u)) (fun u hu ↦ ?_) ?_
    · have huoo := hy_uIcc u hu
      have d1 : HasDerivAt (fun t ↦ S * Real.log t) (S / u) u := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log huoo.1.ne').const_mul S
      have d2 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-(1 : ℝ) / (1 - u)) u :=
        ((hasDerivAt_id u).const_sub 1).log (sub_pos.mpr huoo.2).ne'
      have dsub := d1.sub d2
      have hval : S / u - -(1 : ℝ) / (1 - u) = S / u + (1 : ℝ) / (1 - u) := by ring
      rwa [hval] at dsub
    · have hc : ContinuousOn (fun u : ℝ ↦ S / u + (1 : ℝ) / (1 - u))
          (Set.uIcc (y fIn) (y fOut)) := by
        refine ContinuousOn.add ?_ ?_
        · exact fun u hu ↦ (continuousAt_const.div continuousAt_id
            (hy_uIcc u hu).1.ne').continuousWithinAt
        · exact fun u hu ↦ (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
            (sub_pos.mpr (hy_uIcc u hu).2).ne').continuousWithinAt
      exact hc.intervalIntegrable
  have hint_z : ∫ z in (y fIn - x fIn)..(y fOut - x fOut), ((1 : ℝ) / z) =
      Real.log (y fOut - x fOut) - Real.log (y fIn - x fIn) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ ?_) ?_
    · simpa [one_div] using Real.hasDerivAt_log (hz_uIcc z hz).ne'
    · have hc : ContinuousOn (fun z : ℝ ↦ (1 : ℝ) / z)
          (Set.uIcc (y fIn - x fIn) (y fOut - x fOut)) :=
        fun z hz ↦ (continuousAt_const.div continuousAt_id (hz_uIcc z hz).ne').continuousWithinAt
      exact hc.intervalIntegrable
  have hint_f : ∫ f in fIn..fOut, ((1 : ℝ) / f) = Real.log fOut - Real.log fIn := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun f hf ↦ ?_) ?_
    · simpa [one_div] using Real.hasDerivAt_log (hf_uIcc f hf).ne'
    · have hc : ContinuousOn (fun f : ℝ ↦ (1 : ℝ) / f) (Set.uIcc fIn fOut) :=
        fun f hf ↦ (continuousAt_const.div continuousAt_id (hf_uIcc f hf).ne').continuousWithinAt
      exact hc.intervalIntegrable
  rw [hint_y, hint_z, hint_f]
  have h1mθ : 1 - (fIn - fOut) / fIn = fOut / fIn := by
    field_simp [hfIn_pos.ne']; ring
  rw [h1mθ, Real.log_div hsol.flow_out_pos.ne' hfIn_pos.ne'] at heq
  field_simp [hkS1]
  linear_combination heq

/-- Canonical permeate mole-fraction trajectory $y(f)$ of the crossflow DAE for $f > 0$, defined
from inlet flowrate $f^{\mathrm{in}}$ and entrance permeate composition $y^{\mathrm{in}}$ via
`invCrossflowStatePotential`. -/
noncomputable def crossflowPermeateTrajectory (S k fIn yIn f : ℝ) : ℝ :=
  invCrossflowStatePotential S k
    (crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (f / fIn))

/-- Canonical retentate mole-fraction trajectory $x(f) = \mathrm{retentateOfPermeate}(S, k, y(f))$
associated with `crossflowPermeateTrajectory`. -/
noncomputable def crossflowRetentateTrajectory (S k fIn yIn f : ℝ) : ℝ :=
  retentateOfPermeate S k (crossflowPermeateTrajectory S k fIn yIn f)

/-- Existence of a genuine differentiable crossflow DAE trajectory: for $S > 1$, $k > 0$,
$k (S - 1)^2 < S$, $0 < f^{\mathrm{out}} \le f^{\mathrm{in}}$, and $y^{\mathrm{in}} \in (0, 1)$,
the pair `(crossflowRetentateTrajectory, crossflowPermeateTrajectory)` satisfies
`IsCrossflowSolution` on $[f^{\mathrm{out}}, f^{\mathrm{in}}]$ with entrance value
`crossflowPermeateTrajectory S k fIn yIn fIn = yIn`. -/
theorem isCrossflowSolution_trajectory {S k fIn fOut yIn : ℝ}
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hfOut : 0 < fOut) (hfle : fOut ≤ fIn) (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) :
    IsCrossflowSolution S k fIn fOut
      (crossflowRetentateTrajectory S k fIn yIn)
      (crossflowPermeateTrajectory S k fIn yIn) ∧
    crossflowPermeateTrajectory S k fIn yIn fIn = yIn := by
  have hfIn : 0 < fIn := lt_of_lt_of_le hfOut hfle
  have hy_deriv_pos : ∀ f : ℝ, 0 < f →
      let y := crossflowPermeateTrajectory S k fIn yIn f
      HasDerivAt (crossflowPermeateTrajectory S k fIn yIn)
        ((((k * (S - 1) ^ 2 / fluxGap S k y) *
          (1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2))⁻¹) *
          (k * (S - 1) ^ 2 / f)) f := by
    intro f hf
    dsimp only [crossflowPermeateTrajectory]
    have hlog : HasDerivAt (fun t ↦ crossflowStatePotential S k yIn +
        k * (S - 1) ^ 2 * Real.log (t / fIn))
        (k * (S - 1) ^ 2 / f) f := by
      have hd1 : HasDerivAt (fun t ↦ t / fIn) (1 / fIn) f := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id f).div_const fIn
      have hd2 : HasDerivAt (fun t ↦ Real.log (t / fIn)) ((1 / fIn) / (f / fIn)) f :=
        hd1.log (div_pos hf hfIn).ne'
      have hd3 := (hd2.const_mul (k * (S - 1) ^ 2)).const_add (crossflowStatePotential S k yIn)
      have hval : k * (S - 1) ^ 2 * ((1 / fIn) / (f / fIn)) = k * (S - 1) ^ 2 / f := by
        field_simp [hf.ne', hfIn.ne']
      rwa [hval] at hd3
    exact (hasDerivAt_invCrossflowStatePotential hS hk hkS _).comp f hlog
  refine ⟨?_, ?_⟩
  · refine ⟨hS, hk, hfOut, hfle, ?_, ?_, ?_, ?_⟩
    · intro f _
      exact (invCrossflowStatePotential_spec hS hk hkS _).1
    · intro f _
      rfl
    · intro f hf
      have hfpos : 0 < f := lt_of_lt_of_le hfOut hf.1
      have hyd := hy_deriv_pos f hfpos
      set y := crossflowPermeateTrajectory S k fIn yIn f
      have hyoo : y ∈ Set.Ioo (0 : ℝ) 1 := (invCrossflowStatePotential_spec hS hk hkS _).1
      have hD : 0 < S - (S - 1) * y := by
        have : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith [hyoo.2])
        linarith
      have hzpos : 0 < fluxGap S k y := fluxGap_pos hS hk hyoo
      have hdxdy_pos := deriv_retentateOfPermeate_pos hS hk.le hkS ⟨hyoo.1.le, hyoo.2.le⟩
      have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
      have hcomp := (hasDerivAt_retentateOfPermeate k hD.ne').comp f hyd
      set dX := 1 - k * (S - 1) + k * S * (S - 1) / (S - (S - 1) * y) ^ 2
      have hdX_ne : dX ≠ 0 := hdxdy_pos.ne'
      have hval :
          dX * (((k * (S - 1) ^ 2 / fluxGap S k y) * dX)⁻¹ * (k * (S - 1) ^ 2 / f)) =
          (y - crossflowRetentateTrajectory S k fIn yIn f) / f := by
        have hgap : y - crossflowRetentateTrajectory S k fIn yIn f = fluxGap S k y := by
          dsimp only [crossflowRetentateTrajectory, y]
          rw [retentateOfPermeate_apply]
          ring
        rw [hgap]
        field_simp [hzpos.ne', hfpos.ne', hk.ne', hS1, hdX_ne]
      rwa [hval] at hcomp
    · intro f hf
      exact (hy_deriv_pos f (lt_of_lt_of_le hfOut hf.1)).differentiableAt
  · dsimp only [crossflowPermeateTrajectory]
    rw [div_self hfIn.ne', Real.log_one, mul_zero, add_zero]
    exact invCrossflowStatePotential_left_inv hS hk hkS hyIn

/-- Uniqueness of crossflow DAE solutions on $[f^{\mathrm{out}}, f^{\mathrm{in}}]$: any solution
`IsCrossflowSolution S k fIn fOut x y` with $k (S - 1)^2 < S$ agrees everywhere on
$[f^{\mathrm{out}}, f^{\mathrm{in}}]$ with `(crossflowRetentateTrajectory,
crossflowPermeateTrajectory)` determined by $y(f^{\mathrm{in}})$. -/
theorem existsUnique_isCrossflowSolution_on_Icc {S k fIn fOut xIn : ℝ}
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hfOut : 0 < fOut) (hfle : fOut ≤ fIn) (hxIn : xIn ∈ Set.Ioo (0 : ℝ) 1) :
    let yIn := permeateOfRetentate S k xIn
    IsCrossflowSolution S k fIn fOut
      (crossflowRetentateTrajectory S k fIn yIn)
      (crossflowPermeateTrajectory S k fIn yIn) ∧
    crossflowRetentateTrajectory S k fIn yIn fIn = xIn ∧
    ∀ (x y : ℝ → ℝ), IsCrossflowSolution S k fIn fOut x y → x fIn = xIn →
      ∀ f ∈ Set.Icc fOut fIn,
        x f = crossflowRetentateTrajectory S k fIn yIn f ∧
        y f = crossflowPermeateTrajectory S k fIn yIn f := by
  dsimp only
  set yIn := permeateOfRetentate S k xIn
  have hyIn_oo : yIn ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hS hk.le hkS hxIn
  have hyIn_spec := permeateOfRetentate_spec hS hk.le hkS ⟨hxIn.1.le, hxIn.2.le⟩
  obtain ⟨htraj, hy_fIn⟩ := isCrossflowSolution_trajectory hS hk hkS hfOut hfle hyIn_oo
  refine ⟨htraj, ?_, ?_⟩
  · dsimp only [crossflowRetentateTrajectory]
    rw [hy_fIn]
    exact hyIn_spec.2
  · intro x y hsol hx_fIn f hf
    have hfIn_pos : 0 < fIn := lt_of_lt_of_le hfOut hfle
    have hy_in_eq : y fIn = yIn := by
      have hflux_in := hsol.flux_eq fIn ⟨hfle, le_rfl⟩
      rw [hx_fIn] at hflux_in
      have hy_in_oo := hsol.permeate_mem_Ioo fIn ⟨hfle, le_rfl⟩
      exact (permeateOfRetentate_eq hS hk.le hkS ⟨hxIn.1.le, hxIn.2.le⟩
        ⟨hy_in_oo.1.le, hy_in_oo.2.le⟩ hflux_in.symm).symm
    have hsub_sol : IsCrossflowSolution S k fIn f x y :=
      { selectivity_gt_one := hS
        driving_pos := hk
        flow_out_pos := lt_of_lt_of_le hfOut hf.1
        flow_le := hf.2
        permeate_mem_Ioo := fun t ht ↦ hsol.permeate_mem_Ioo t ⟨hf.1.trans ht.1, ht.2⟩
        flux_eq := fun t ht ↦ hsol.flux_eq t ⟨hf.1.trans ht.1, ht.2⟩
        hasDeriv_x := fun t ht ↦ hsol.hasDeriv_x t ⟨hf.1.trans ht.1, ht.2⟩
        differentiable_y := fun t ht ↦ hsol.differentiable_y t ⟨hf.1.trans ht.1, ht.2⟩ }
    have hanal := hsub_sol.isAnalyticalPermeator
    rw [isAnalyticalPermeator_iff] at hanal
    obtain ⟨heq, -, -, hgapIn, hgapf⟩ := hanal
    have h1mθ : 1 - (fIn - f) / fIn = f / fIn := by
      field_simp [hfIn_pos.ne']; ring
    rw [hgapIn, hgapf, hy_in_eq, h1mθ] at heq
    have hphi_eq : crossflowStatePotential S k (y f) =
        crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (f / fIn) := by
      rw [crossflowStatePotential_apply, crossflowStatePotential_apply]
      linarith
    have hyf_eq : y f = crossflowPermeateTrajectory S k fIn yIn f := by
      dsimp only [crossflowPermeateTrajectory]
      rw [← hphi_eq, invCrossflowStatePotential_left_inv hS hk hkS (hsol.permeate_mem_Ioo f hf)]
    refine ⟨?_, hyf_eq⟩
    rw [hsol.flux_eq f hf, hyf_eq]
    rfl

/-- Forward and converse equivalence between the algebraic crossflow permeator system
`IsAnalyticalPermeator` and the existence of a differentiable crossflow DAE solution
`IsCrossflowSolution` on $[f^{\mathrm{out}}, f^{\mathrm{in}}]$ matching the inlet and exit states
when $S > 1$, $k > 0$, $k (S - 1)^2 < S$, $0 < f^{\mathrm{out}} \le f^{\mathrm{in}}$, and
$y^{\mathrm{in}}, y^{\mathrm{out}} \in (0, 1)$. -/
theorem isAnalyticalPermeator_iff_exists_isCrossflowSolution
    {S k fIn fOut xIn xOut yIn yOut zIn zOut : ℝ}
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hfOut : 0 < fOut) (hfle : fOut ≤ fIn)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1) :
    IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut ((fIn - fOut) / fIn) ↔
      zIn = yIn - xIn ∧
      zOut = yOut - xOut ∧
      ∃ (x y : ℝ → ℝ),
        IsCrossflowSolution S k fIn fOut x y ∧
        x fIn = xIn ∧ x fOut = xOut ∧ y fIn = yIn ∧ y fOut = yOut := by
  constructor
  · intro hanal
    rw [isAnalyticalPermeator_iff] at hanal
    obtain ⟨heq, hzIn, hzOut, hgapIn, hgapOut⟩ := hanal
    have hfIn : 0 < fIn := lt_of_lt_of_le hfOut hfle
    obtain ⟨htraj, hy_in⟩ := isCrossflowSolution_trajectory hS hk hkS hfOut hfle hyIn
    have h1mθ : 1 - (fIn - fOut) / fIn = fOut / fIn := by
      field_simp [hfIn.ne']; ring
    rw [hgapIn, hgapOut, h1mθ] at heq
    have hphi : crossflowStatePotential S k yOut =
        crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (fOut / fIn) := by
      rw [crossflowStatePotential_apply, crossflowStatePotential_apply]
      linarith
    have hy_out : crossflowPermeateTrajectory S k fIn yIn fOut = yOut := by
      dsimp only [crossflowPermeateTrajectory]
      rw [← hphi]
      exact invCrossflowStatePotential_left_inv hS hk hkS hyOut
    refine ⟨hzIn, hzOut, crossflowRetentateTrajectory S k fIn yIn,
      crossflowPermeateTrajectory S k fIn yIn, htraj, ?_, ?_, hy_in, hy_out⟩
    · dsimp only [crossflowRetentateTrajectory]
      rw [hy_in, retentateOfPermeate_apply, ← hgapIn, hzIn]
      ring
    · dsimp only [crossflowRetentateTrajectory]
      rw [hy_out, retentateOfPermeate_apply, ← hgapOut, hzOut]
      ring
  · rintro ⟨rfl, rfl, x, y, hsol, rfl, rfl, rfl, rfl⟩
    exact hsol.isAnalyticalPermeator

/-- Unique solvability of the analytical permeator equations for the exit state: given
$S > 1$, $k > 0$, $k (S - 1)^2 < S$, inlet mole fraction $x^{\mathrm{in}} \in (0, 1)$, and stage
cut $\theta \in [0, 1)$, there exists a unique tuple $(x^{\mathrm{out}}, y^{\mathrm{in}},
y^{\mathrm{out}}, z^{\mathrm{in}}, z^{\mathrm{out}})$ with $x^{\mathrm{out}} \in (0,
x^{\mathrm{in}}]$ and $y^{\mathrm{in}}, y^{\mathrm{out}} \in (0, 1)$ satisfying
`IsAnalyticalPermeator`. -/
theorem existsUnique_analyticalPermeator_exit {S k xIn θ : ℝ}
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hxIn : xIn ∈ Set.Ioo (0 : ℝ) 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ∃! q : ℝ × ℝ × ℝ × ℝ × ℝ,
      q.1 ∈ Set.Ioc (0 : ℝ) xIn ∧
      q.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      q.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsAnalyticalPermeator S k xIn q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 θ := by
  let yIn := permeateOfRetentate S k xIn
  have hyIn_oo : yIn ∈ Set.Ioo (0 : ℝ) 1 := permeateOfRetentate_mem_Ioo hS hk.le hkS hxIn
  have hyIn_spec := permeateOfRetentate_spec hS hk.le hkS ⟨hxIn.1.le, hxIn.2.le⟩
  let yOut := invCrossflowStatePotential S k
    (crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (1 - θ))
  have hyOut_spec := invCrossflowStatePotential_spec hS hk hkS
    (crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (1 - θ))
  let xOut := retentateOfPermeate S k yOut
  let zIn := fluxGap S k yIn
  let zOut := fluxGap S k yOut
  have hyOut_le_yIn : yOut ≤ yIn := by
    have hlog_nonpos : Real.log (1 - θ) ≤ 0 :=
      Real.log_nonpos (sub_pos.mpr hθ.2).le (by linarith [hθ.1])
    have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
    have hrhs_nonpos : k * (S - 1) ^ 2 * Real.log (1 - θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hS1).le hlog_nonpos
    have hphi_le : crossflowStatePotential S k yOut ≤ crossflowStatePotential S k yIn := by
      have hphi : crossflowStatePotential S k yOut =
          crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (1 - θ) := hyOut_spec.2
      linarith
    by_contra hgt
    push Not at hgt
    have := strictMonoOn_crossflowStatePotential hS hk hkS hyIn_oo hyOut_spec.1 hgt
    linarith
  have hxOut_ioc : xOut ∈ Set.Ioc (0 : ℝ) xIn := by
    refine ⟨?_, ?_⟩
    · dsimp only [xOut]
      rw [← retentateOfPermeate_zero S k]
      exact strictMonoOn_retentateOfPermeate hS hk.le hkS
        ⟨le_rfl, zero_le_one⟩ ⟨hyOut_spec.1.1.le, hyOut_spec.1.2.le⟩ hyOut_spec.1.1
    · dsimp only [xOut]
      rw [← hyIn_spec.2]
      exact (strictMonoOn_retentateOfPermeate hS hk.le hkS).monotoneOn
        ⟨hyOut_spec.1.1.le, hyOut_spec.1.2.le⟩ ⟨hyIn_oo.1.le, hyIn_oo.2.le⟩ hyOut_le_yIn
  refine ⟨(xOut, yIn, yOut, zIn, zOut), ⟨hxOut_ioc, hyIn_oo, hyOut_spec.1, ?_⟩, ?_⟩
  · rw [isAnalyticalPermeator_iff]
    have hzIn_eq : zIn = yIn - xIn := by
      dsimp only [zIn]
      have := hyIn_spec.2
      rw [retentateOfPermeate_apply] at this
      linarith
    have hzOut_eq : zOut = yOut - xOut := by
      dsimp only [zOut, xOut]
      rw [retentateOfPermeate_apply]
      ring
    refine ⟨?_, hzIn_eq, hzOut_eq, rfl, rfl⟩
    have hphi : crossflowStatePotential S k yOut =
        crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (1 - θ) := hyOut_spec.2
    rw [crossflowStatePotential_apply, crossflowStatePotential_apply] at hphi
    dsimp only [zIn, zOut]
    linear_combination hphi
  · rintro ⟨xOut', yIn', yOut', zIn', zOut'⟩ ⟨-, hyIn'oo, hyOut'oo, hanal⟩
    rw [isAnalyticalPermeator_iff] at hanal
    obtain ⟨heq, hzIn', hzOut', hgapIn', hgapOut'⟩ := hanal
    have hyIn_eq : yIn' = yIn := by
      have hxIn_eq : retentateOfPermeate S k yIn' = xIn := by
        rw [retentateOfPermeate_apply, ← hgapIn', hzIn']
        ring
      exact (permeateOfRetentate_eq hS hk.le hkS ⟨hxIn.1.le, hxIn.2.le⟩
        ⟨hyIn'oo.1.le, hyIn'oo.2.le⟩ hxIn_eq).symm
    subst hyIn_eq
    have hzIn_eq : zIn' = zIn := hgapIn'
    subst hzIn_eq
    have hphi_eq : crossflowStatePotential S k yOut' =
        crossflowStatePotential S k yIn + k * (S - 1) ^ 2 * Real.log (1 - θ) := by
      rw [crossflowStatePotential_apply, crossflowStatePotential_apply]
      rw [hgapOut'] at heq
      dsimp only [zIn] at heq
      linear_combination heq
    have hyOut_eq : yOut' = yOut := by
      dsimp only [yOut]
      rw [← hphi_eq]
      exact (invCrossflowStatePotential_left_inv hS hk hkS hyOut'oo).symm
    subst hyOut_eq
    have hzOut_eq : zOut' = zOut := hgapOut'
    subst hzOut_eq
    have hxOut_eq : xOut' = xOut := by
      dsimp only [xOut, zOut] at hzOut' ⊢
      rw [retentateOfPermeate_apply]
      linarith
    subst hxOut_eq
    rfl

end AnalyticalSolution

/-! ### 2. Single-stage properties P1, P2, and P4 -/

section PermeatorProperties

/-- Along a crossflow DAE solution, the retentate mole fraction $x(f)$ is monotone increasing in
the local retentate flowrate $f$ (hence decreases along the membrane module as $f$ decreases from
$f^{\mathrm{in}}$ to $f^{\mathrm{out}}$). -/
theorem IsCrossflowSolution.retentate_monotone {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) :
    MonotoneOn x (Set.Icc fOut fIn) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc fOut fIn) ?_ ?_ ?_
  · intro f hf
    exact (hsol.hasDeriv_x f hf).continuousAt.continuousWithinAt
  · intro f hf
    exact (hsol.hasDeriv_x f (interior_subset hf)).differentiableAt.differentiableWithinAt
  · intro f hf
    have hfIcc : f ∈ Set.Icc fOut fIn := interior_subset hf
    rw [(hsol.hasDeriv_x f hfIcc).deriv]
    have hgap : y f - x f = fluxGap S k (y f) := by
      rw [hsol.flux_eq f hfIcc, retentateOfPermeate_apply]
      ring
    rw [hgap]
    have hyIcc : y f ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hsol.permeate_mem_Ioo f hfIcc).1.le, (hsol.permeate_mem_Ioo f hfIcc).2.le⟩
    exact div_nonneg (fluxGap_nonneg hsol.selectivity_gt_one hsol.driving_pos.le hyIcc)
      (lt_of_lt_of_le hsol.flow_out_pos hfIcc.1).le

/-- Retentate depletion along a crossflow DAE solution (Property P1): $x(f^{\mathrm{out}}) \le
x(f^{\mathrm{in}})$. -/
theorem IsCrossflowSolution.xOut_le_xIn {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) :
    x fOut ≤ x fIn :=
  hsol.retentate_monotone ⟨le_rfl, hsol.flow_le⟩ ⟨hsol.flow_le, le_rfl⟩ hsol.flow_le

/-- Local permeate monotonicity along a crossflow DAE solution (Property P4): when
$k (S - 1)^2 < S$, $y(f)$ is monotone increasing in $f$ on $[f^{\mathrm{out}}, f^{\mathrm{in}}]$. -/
theorem IsCrossflowSolution.permeate_monotone {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) (hkS : k * (S - 1) ^ 2 < S) :
    MonotoneOn y (Set.Icc fOut fIn) := by
  intro f₁ hf₁ f₂ hf₂ hle
  have hxle : x f₁ ≤ x f₂ := hsol.retentate_monotone hf₁ hf₂ hle
  rw [hsol.flux_eq f₁ hf₁, hsol.flux_eq f₂ hf₂] at hxle
  have hy1 : y f₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hsol.permeate_mem_Ioo f₁ hf₁).1.le, (hsol.permeate_mem_Ioo f₁ hf₁).2.le⟩
  have hy2 : y f₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hsol.permeate_mem_Ioo f₂ hf₂).1.le, (hsol.permeate_mem_Ioo f₂ hf₂).2.le⟩
  by_contra hnot
  push Not at hnot
  have hlt := strictMonoOn_retentateOfPermeate hsol.selectivity_gt_one hsol.driving_pos.le hkS
    hy2 hy1 hnot
  linarith

/-- Endpoint permeate inequality along a crossflow DAE solution (Property P4):
$y(f^{\mathrm{out}}) \le y(f^{\mathrm{in}})$. -/
theorem IsCrossflowSolution.yOut_le_yIn {S k fIn fOut : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) (hkS : k * (S - 1) ^ 2 < S) :
    y fOut ≤ y fIn :=
  hsol.permeate_monotone hkS ⟨le_rfl, hsol.flow_le⟩ ⟨hsol.flow_le, le_rfl⟩ hsol.flow_le

/-- Aggregate permeate enclosure along a crossflow DAE solution (Property P4): integrating
$d(f x) = y\,df$ over $[f^{\mathrm{out}}, f^{\mathrm{in}}]$ bounds the bulk permeate composition
$y^{\mathrm{per}}$ between $y(f^{\mathrm{out}})$ and $y(f^{\mathrm{in}})$ whenever
$f^{\mathrm{out}} < f^{\mathrm{in}}$. -/
theorem IsCrossflowSolution.yPer_mem_Icc {S k fIn fOut yPer : ℝ} {x y : ℝ → ℝ}
    (hsol : IsCrossflowSolution S k fIn fOut x y) (hkS : k * (S - 1) ^ 2 < S)
    (hf_lt : fOut < fIn)
    (hbal : fIn * x fIn = fOut * x fOut + (fIn - fOut) * yPer) :
    yPer ∈ Set.Icc (y fOut) (y fIn) := by
  have hderiv_fx : ∀ f ∈ Set.uIcc fOut fIn, HasDerivAt (fun t ↦ t * x t) (y f) f := by
    intro f hf
    rw [Set.uIcc_of_le hsol.flow_le] at hf
    have hfpos : f ≠ 0 := (lt_of_lt_of_le hsol.flow_out_pos hf.1).ne'
    exact (hasDerivAt_flow_mul_iff hfpos).mpr (hsol.hasDeriv_x f hf)
  have hcont_y : ContinuousOn y (Set.Icc fOut fIn) :=
    fun f hf ↦ (hsol.differentiable_y f hf).continuousAt.continuousWithinAt
  have hint_y : IntervalIntegrable y MeasureTheory.volume fOut fIn :=
    hcont_y.intervalIntegrable_of_Icc hsol.flow_le
  have hftc : ∫ f in fOut..fIn, y f = fIn * x fIn - fOut * x fOut :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_fx hint_y
  have hmono := hsol.permeate_monotone hkS
  have hlo : ∫ _f in fOut..fIn, y fOut ≤ ∫ f in fOut..fIn, y f :=
    intervalIntegral.integral_mono_on hsol.flow_le intervalIntegrable_const hint_y
      fun f hf ↦ hmono ⟨le_rfl, hsol.flow_le⟩ hf hf.1
  have hhi : ∫ f in fOut..fIn, y f ≤ ∫ _f in fOut..fIn, y fIn :=
    intervalIntegral.integral_mono_on hsol.flow_le hint_y intervalIntegrable_const
      fun f hf ↦ hmono hf ⟨hsol.flow_le, le_rfl⟩ hf.2
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hlo hhi
  have hpos : 0 < fIn - fOut := sub_pos.mpr hf_lt
  exact ⟨by nlinarith, by nlinarith⟩

/-- Equilibrium characterization of $y^{\mathrm{in}}$ and $y^{\mathrm{out}}$ from
`IsAnalyticalPermeator`: when $S > 1$, $0 \le k$, $k (S - 1)^2 < S$, and $y^{\mathrm{in}},
y^{\mathrm{out}} \in [0, 1]$, both $x^{\mathrm{in}}, x^{\mathrm{out}} \in [0, 1]$ and
$y^{\mathrm{in}} = \mathrm{permeateOfRetentate}(S, k, x^{\mathrm{in}})$,
$y^{\mathrm{out}} = \mathrm{permeateOfRetentate}(S, k, x^{\mathrm{out}})$. -/
theorem IsAnalyticalPermeator.permeate_eq_permeateOfRetentate
    {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hS : 1 < S) (hk0 : 0 ≤ k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Icc (0 : ℝ) 1) (hyOut : yOut ∈ Set.Icc (0 : ℝ) 1) :
    xIn ∈ Set.Icc (0 : ℝ) 1 ∧ xOut ∈ Set.Icc (0 : ℝ) 1 ∧
      yIn = permeateOfRetentate S k xIn ∧ yOut = permeateOfRetentate S k xOut := by
  obtain ⟨hxIn_eq, hxOut_eq⟩ := hanal.retentate_eq
  have hmono := (strictMonoOn_retentateOfPermeate hS hk0 hkS).monotoneOn
  have hxIn_mem : xIn ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hxIn_eq, ← retentateOfPermeate_zero S k, ← retentateOfPermeate_one S k]
    exact ⟨hmono ⟨le_rfl, zero_le_one⟩ hyIn hyIn.1, hmono hyIn ⟨zero_le_one, le_rfl⟩ hyIn.2⟩
  have hxOut_mem : xOut ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hxOut_eq, ← retentateOfPermeate_zero S k, ← retentateOfPermeate_one S k]
    exact ⟨hmono ⟨le_rfl, zero_le_one⟩ hyOut hyOut.1, hmono hyOut ⟨zero_le_one, le_rfl⟩ hyOut.2⟩
  exact ⟨hxIn_mem, hxOut_mem,
    (permeateOfRetentate_eq hS hk0 hkS hxIn_mem hyIn hxIn_eq.symm).symm,
    (permeateOfRetentate_eq hS hk0 hkS hxOut_mem hyOut hxOut_eq.symm).symm⟩

/-- Direct algebraic proof of $y^{\mathrm{out}} \le y^{\mathrm{in}}$ from `IsAnalyticalPermeator`
for any $\theta \in [0, 1)$. -/
theorem IsAnalyticalPermeator.yOut_le_yIn {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    yOut ≤ yIn := by
  rw [isAnalyticalPermeator_iff] at hanal
  obtain ⟨heq, -, -, hgapIn, hgapOut⟩ := hanal
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h1mθ_le : 1 - θ ≤ 1 := by linarith [hθ.1]
  have hlog_nonpos : Real.log (1 - θ) ≤ 0 := Real.log_nonpos h1mθ_pos.le h1mθ_le
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hrhs_nonpos : (S - 1) ^ 2 * (k * Real.log (1 - θ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hS1.le (mul_nonpos_of_nonneg_of_nonpos hk.le hlog_nonpos)
  have hphi_le : crossflowStatePotential S k yOut ≤ crossflowStatePotential S k yIn := by
    rw [crossflowStatePotential_apply, crossflowStatePotential_apply]
    rw [hgapIn, hgapOut] at heq
    linarith
  by_contra hgt
  push Not at hgt
  have hphi_gt := strictMonoOn_crossflowStatePotential hS hk hkS hyIn hyOut hgt
  linarith

/-- Strict permeate decrease $y^{\mathrm{out}} < y^{\mathrm{in}}$ from `IsAnalyticalPermeator`
when $\theta \in (0, 1)$. -/
theorem IsAnalyticalPermeator.yOut_lt_yIn {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    yOut < yIn := by
  rw [isAnalyticalPermeator_iff] at hanal
  obtain ⟨heq, -, -, hgapIn, hgapOut⟩ := hanal
  have hlog_neg : Real.log (1 - θ) < 0 :=
    Real.log_neg (sub_pos.mpr hθ.2) (by linarith [hθ.1])
  have hS1 : 0 < (S - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne')
  have hrhs_neg : (S - 1) ^ 2 * (k * Real.log (1 - θ)) < 0 :=
    mul_neg_of_pos_of_neg hS1 (mul_neg_of_pos_of_neg hk hlog_neg)
  have hphi_lt : crossflowStatePotential S k yOut < crossflowStatePotential S k yIn := by
    rw [crossflowStatePotential_apply, crossflowStatePotential_apply]
    rw [hgapIn, hgapOut] at heq
    linarith
  by_contra hge
  push Not at hge
  have hphi_ge := (strictMonoOn_crossflowStatePotential hS hk hkS).monotoneOn hyIn hyOut hge
  linarith

/-- Direct algebraic proof of Property P1 ($x^{\mathrm{out}} \le x^{\mathrm{in}}$) from
`IsAnalyticalPermeator` for any $\theta \in [0, 1)$. -/
theorem IsAnalyticalPermeator.xOut_le_xIn {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    xOut ≤ xIn := by
  have hy_le := hanal.yOut_le_yIn hS hk hkS hyIn hyOut hθ
  obtain ⟨hxIn_eq, hxOut_eq⟩ := hanal.retentate_eq
  rw [hxOut_eq, hxIn_eq]
  exact (strictMonoOn_retentateOfPermeate hS hk.le hkS).monotoneOn
    ⟨hyOut.1.le, hyOut.2.le⟩ ⟨hyIn.1.le, hyIn.2.le⟩ hy_le

/-- Strict retentate depletion $x^{\mathrm{out}} < x^{\mathrm{in}}$ from `IsAnalyticalPermeator`
for active stage cuts $\theta \in (0, 1)$. -/
theorem IsAnalyticalPermeator.xOut_lt_xIn {S k xIn xOut yIn yOut zIn zOut θ : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    xOut < xIn := by
  have hy_lt := hanal.yOut_lt_yIn hS hk hkS hyIn hyOut hθ
  obtain ⟨hxIn_eq, hxOut_eq⟩ := hanal.retentate_eq
  rw [hxOut_eq, hxIn_eq]
  exact strictMonoOn_retentateOfPermeate hS hk.le hkS
    ⟨hyOut.1.le, hyOut.2.le⟩ ⟨hyIn.1.le, hyIn.2.le⟩ hy_lt

/-- Direct derivation of Property P2 ($x^{\mathrm{in}} \le y^{\mathrm{per}}$) from
`IsAnalyticalPermeator` and `IsPermeatorOverallBalance` for an active stage ($f^{\mathrm{in}} > 0$,
$\theta \in (0, 1)$). -/
theorem IsAnalyticalPermeator.xIn_le_yPer {S k fIn fOut fPer θ xIn xOut yIn yOut zIn zOut yPer : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hbal : IsPermeatorOverallBalance fIn fOut fPer θ xIn xOut yPer)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1)
    (hfIn : 0 < fIn) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    xIn ≤ yPer :=
  permeate_ge_feed_of_retentate_le hbal hfIn.ne' hθ.1 hθ.2.le
    (hanal.xOut_le_xIn hS hk hkS hyIn hyOut ⟨hθ.1.le, hθ.2⟩)

/-- Direct derivation of Property P4 ($y^{\mathrm{out}} \le y^{\mathrm{per}} \le y^{\mathrm{in}}$)
from `IsAnalyticalPermeator` and `IsPermeatorOverallBalance` for an active stage
($f^{\mathrm{in}} > 0$, $\theta \in (0, 1)$). -/
theorem IsAnalyticalPermeator.yPer_mem_Icc
    {S k fIn fOut fPer θ xIn xOut yIn yOut zIn zOut yPer : ℝ}
    (hanal : IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ)
    (hbal : IsPermeatorOverallBalance fIn fOut fPer θ xIn xOut yPer)
    (hS : 1 < S) (hk : 0 < k) (hkS : k * (S - 1) ^ 2 < S)
    (hyIn : yIn ∈ Set.Ioo (0 : ℝ) 1) (hyOut : yOut ∈ Set.Ioo (0 : ℝ) 1)
    (hfIn : 0 < fIn) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    yPer ∈ Set.Icc yOut yIn := by
  obtain ⟨hfPer, hfSum, hcmb⟩ := hbal
  have hfOut_eq : fOut = (1 - θ) * fIn := by linarith
  have hfOut_pos : 0 < fOut := by
    rw [hfOut_eq]
    exact mul_pos (sub_pos.mpr hθ.2) hfIn
  have hf_lt : fOut < fIn := by
    rw [hfOut_eq]
    nlinarith [hθ.1]
  have hθ_eq : θ = (fIn - fOut) / fIn := by
    rw [hfOut_eq]
    field_simp [hfIn.ne']
    ring
  rw [hθ_eq] at hanal
  obtain ⟨-, -, x, y, hsol, rfl, rfl, rfl, rfl⟩ :=
    (isAnalyticalPermeator_iff_exists_isCrossflowSolution
      hS hk hkS hfOut_pos hf_lt.le hyIn hyOut).mp hanal
  have hfPer_sub : fPer = fIn - fOut := by linarith
  rw [hfPer_sub] at hcmb
  exact hsol.yPer_mem_Icc hkS hf_lt hcmb

end PermeatorProperties

end Papers.arxiv_2102_05226
