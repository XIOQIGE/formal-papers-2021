module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2104_11268.CentralUpwind
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Hyperbolicity-Preserving Time Discretization, Filtering, and Velocity Desingularization

Formalizes Section 4.3 (`\label{sec:scheme}`, lines 520–634) of
`Dai_Epshteyn_Narayan_2D.tex`:

1. **Semi-discrete height evolution, forward Euler CFL lemma, and SSP-RK preservation**
   (`\eqref{eq:semidiscreteh}`–`\eqref{eq:tstep}`, Remark 4.1):
   central-upwind full and height numerical fluxes (`cuFullFluxX`, `cuFullFluxY`,
   `cuHeightFluxX`, `cuHeightFluxY`), bridge lemmas (`cuFullFluxX_eq_cuNumFluxX`,
   `cuFullFluxY_eq_cuNumFluxY`) to `CentralUpwind.lean`, semi-discrete height right-hand side
   (`cuHeightRhs`), forward-Euler height update (`feHeightStep`), CFL predicates
   (`SatisfiesHeightCFL`, `SatisfiesSignedHeightCFL`), Lemma 4.1
   (`forwardEuler_hyperbolicity_preserving`), the adaptive time step `\eqref{eq:tstep}`
   (`adaptiveTimeStep`), and multi-stage SSP-RK hyperbolicity preservation via forward-Euler
   positivity invariance on `shuOsherStages` (`shuOsherStages_hyperbolicity_preserving`,
   `shuOsherRK3_hyperbolicity_preserving`) together with conservative 2-cell periodic witnesses.
2. **Hyperbolicity-preserving PCE moment filtering** (`\label{subsubsect:filtering}`,
   `\eqref{eq:filtering}`–`\eqref{eq:filterhavg}`):
   the modal filter `filterCoeff`, convex-combination identity (`pceEval_filterCoeff`),
   minimal nonnegativity parameter `minNonnegFilterWeight` (`\mu'`), strict nodal positivity
   under `\mu = \min\{\mu' + \delta, 1\}`, the literal `min` counterexample
   (`paperMinFilterParam`, `paperMinFilterParam_not_pos_counterexample`) and repaired common
   4-edge cell filtering (`cellCommonFilterParam`, `filterCellEdges`,
   `recomputeFilteredCellAvg`), and the symmetric repair of the south-edge nonpositive
   first-moment correction (`repairedSouthCorrection`, `repairedFirstMomentCorrection`).
3. **Spectral velocity desingularization** (`\eqref{eq:invcorrected}`–`\eqref{eq:udesin}`):
   scalar eigenvalue damping `desingSingularInv`, orthogonal spectral pseudo-inverse
   `sgDesingInvMatrix`, desingularized velocities `desingVelX`/`desingVelY` and recomputed
   discharges `desingQx`/`desingQy`, exact recovery in the well-conditioned regime
   `\sigma_k \ge \epsilon`, and deterministic $K = 1$ reduction to Kurganov–Petrova (2007).

## Source correspondence

- `\eqref{eq:x-flux}`, `\eqref{eq:y-flux}`, `\eqref{eq:xfluxcu}`, `\eqref{eq:yfluxcu}`:
  `cuFullFluxX`, `cuFullFluxY`, `cuFullFluxX_eq_cuNumFluxX`, `cuFullFluxY_eq_cuNumFluxY`,
  `cuHeightFluxX`, `cuHeightFluxY`, `stateHeight_cuFullFluxX`, `stateHeight_cuFullFluxY`.
- `\eqref{eq:semidiscreteh}`, `\eqref{eq:CFL}`, Remark 4.1:
  `cuHeightFluxDiv`, `cuHeightRhs`, `feHeightStep`, `SatisfiesHeightCFL`,
  `SatisfiesSignedHeightCFL`, `forwardEuler_hyperbolicity_preserving`.
- `\eqref{eq:tstep}` and SSP-RK: `cellMaxWaveSpeed`, `adaptiveTimeStep`,
  `adaptiveTimeStep_satisfiesHeightCFL`, `shuOsherStages_hyperbolicity_preserving`,
  `shuOsherRK3_hyperbolicity_preserving`.
- `\label{subsubsect:filtering}`, `\eqref{eq:filtering}`–`\eqref{eq:filterhavg}`:
  `filterCoeff`, `pceEval_filterCoeff`, `minNonnegFilterWeight`,
  `pceEval_filterCoeff_pos`, `paperMinFilterParam`, `cellCommonFilterParam`, `filterCellEdges`,
  `recomputeFilteredCellAvg`.
- `\eqref{eq:invcorrected}`–`\eqref{eq:udesin}`: `desingSingularInv`, `sgDesingInvMatrix`,
  `desingVelX`, `desingVelY`, `desingQx`, `desingQy`, `desingVelX_finOne`, `desingVelY_finOne`.

## Formalization Notes

- `Dai_Epshteyn_Narayan_2D.tex`, Section 4.3.1 (line 586, `\eqref{eq:filterh}`): the source text
  instructs taking the **smallest** filtering parameter $\mu^n_{i,j}$ among the four cell-edge
  parameters (`paperMinFilterParam`), which evaluates to `0` and leaves negative edges unfiltered
  whenever another edge is already positive (`paperMinFilterParam_not_pos_counterexample`). The
  repaired common parameter `cellCommonFilterParam` takes the `max` over the four edges
  (smallest common weight preserving positivity on all four faces simultaneously), proving
  `filterCellEdges_pos`.
- `Dai_Epshteyn_Narayan_2D.tex`, Section 4.3.1 (lines 610–612): for `(h^S_{i,j})_1 \le 0`, the
  source text assigns `h^N_{i,j} = 0` and `h^N_{i,j} = 2 \overline{h}^n_{i,j}`, leaving
  `h^S_{i,j}` unmodified and breaking cell-average consistency
  (`paperSouthCorrection_inconsistent_counterexample`). The symmetric repair
  `repairedSouthCorrection` sets `h^S_{i,j} = 0` and `h^N_{i,j} = 2 \overline{h}^n_{i,j}`,
  restoring exact cell-average consistency (`repairedSouthCorrection_consistent`). See
  `README.md#formalization-notes`.
-/

public section

open Finset Matrix MeasureTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2104_11268

noncomputable section TimeDiscretizationAndCFL

/-- Full central-upwind $x$-numerical flux $\mathcal{F}_{i+1/2,j}$ `\eqref{eq:x-flux}`. -/
def cuFullFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g aPos aNeg : ℝ) (UE UW : Fin 3 × Fin K → ℝ) :
    Fin 3 × Fin K → ℝ :=
  (aPos - aNeg)⁻¹ •
    (aPos • sgFluxX ρ φ g UE - aNeg • sgFluxX ρ φ g UW + (aPos * aNeg) • (UW - UE))

/-- Unfolded definition of `cuFullFluxX`. -/
theorem cuFullFluxX_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g aPos aNeg : ℝ) (UE UW : Fin 3 × Fin K → ℝ) :
    cuFullFluxX ρ φ g aPos aNeg UE UW =
      (aPos - aNeg)⁻¹ •
        (aPos • sgFluxX ρ φ g UE - aNeg • sgFluxX ρ φ g UW + (aPos * aNeg) • (UW - UE)) := by
  unfold cuFullFluxX; rfl

/-- Full central-upwind $y$-numerical flux $\mathcal{G}_{i,j+1/2}$ `\eqref{eq:y-flux}`. -/
def cuFullFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g bPos bNeg : ℝ) (UN US : Fin 3 × Fin K → ℝ) :
    Fin 3 × Fin K → ℝ :=
  (bPos - bNeg)⁻¹ •
    (bPos • sgFluxY ρ φ g UN - bNeg • sgFluxY ρ φ g US + (bPos * bNeg) • (US - UN))

/-- Unfolded definition of `cuFullFluxY`. -/
theorem cuFullFluxY_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g bPos bNeg : ℝ) (UN US : Fin 3 × Fin K → ℝ) :
    cuFullFluxY ρ φ g bPos bNeg UN US =
      (bPos - bNeg)⁻¹ •
        (bPos • sgFluxY ρ φ g UN - bNeg • sgFluxY ρ φ g US + (bPos * bNeg) • (US - UN)) := by
  unfold cuFullFluxY; rfl

/-- Height-block central-upwind $x$-numerical flux $\mathcal{F}^{\widehat{h}}_{i+1/2,j}$
`\eqref{eq:xfluxcu}`. -/
def cuHeightFluxX {K : ℕ} (aPos aNeg : ℝ) (hE qxE hW qxW : Fin K → ℝ) : Fin K → ℝ :=
  (aPos - aNeg)⁻¹ • (aPos • qxE - aNeg • qxW + (aPos * aNeg) • (hW - hE))

/-- Unfolded definition of `cuHeightFluxX`. -/
theorem cuHeightFluxX_def {K : ℕ} (aPos aNeg : ℝ) (hE qxE hW qxW : Fin K → ℝ) :
    cuHeightFluxX aPos aNeg hE qxE hW qxW =
      (aPos - aNeg)⁻¹ • (aPos • qxE - aNeg • qxW + (aPos * aNeg) • (hW - hE)) := by
  unfold cuHeightFluxX; rfl

/-- Height-block central-upwind $y$-numerical flux $\mathcal{G}^{\widehat{h}}_{i,j+1/2}$
`\eqref{eq:yfluxcu}`. -/
def cuHeightFluxY {K : ℕ} (bPos bNeg : ℝ) (hN qyN hS qyS : Fin K → ℝ) : Fin K → ℝ :=
  (bPos - bNeg)⁻¹ • (bPos • qyN - bNeg • qyS + (bPos * bNeg) • (hS - hN))

/-- Unfolded definition of `cuHeightFluxY`. -/
theorem cuHeightFluxY_def {K : ℕ} (bPos bNeg : ℝ) (hN qyN hS qyS : Fin K → ℝ) :
    cuHeightFluxY bPos bNeg hN qyN hS qyS =
      (bPos - bNeg)⁻¹ • (bPos • qyN - bNeg • qyS + (bPos * bNeg) • (hS - hN)) := by
  unfold cuHeightFluxY; rfl

/-- The height block of `cuFullFluxX` coincides with `cuHeightFluxX`. -/
@[simp, grind =]
theorem stateHeight_cuFullFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g aPos aNeg : ℝ) (UE UW : Fin 3 × Fin K → ℝ) :
    stateHeight (cuFullFluxX ρ φ g aPos aNeg UE UW) =
      cuHeightFluxX aPos aNeg (stateHeight UE) (stateQx UE) (stateHeight UW) (stateQx UW) := by
  simp [cuFullFluxX_def, cuHeightFluxX_def]

/-- The height block of `cuFullFluxY` coincides with `cuHeightFluxY`. -/
@[simp, grind =]
theorem stateHeight_cuFullFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g bPos bNeg : ℝ) (UN US : Fin 3 × Fin K → ℝ) :
    stateHeight (cuFullFluxY ρ φ g bPos bNeg UN US) =
      cuHeightFluxY bPos bNeg (stateHeight UN) (stateQy UN) (stateHeight US) (stateQy US) := by
  simp [cuFullFluxY_def, cuHeightFluxY_def]

/-- `cuFullFluxX` specialized to the central-upwind propagation speeds `cuSpeedXPlus` and
`cuSpeedXMinus` coincides identically with `CentralUpwind.cuNumFluxX`. -/
theorem cuFullFluxX_eq_cuNumFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    cuFullFluxX ρ φ g (cuSpeedXPlus ρ φ g UL UR) (cuSpeedXMinus ρ φ g UL UR) UL UR =
      cuNumFluxX ρ φ g UL UR := by
  rw [cuFullFluxX_def, cuNumFluxX_def]
  ext ⟨i, k⟩
  simp [div_eq_inv_mul]
  ring

/-- `cuFullFluxY` specialized to the central-upwind propagation speeds `cuSpeedYPlus` and
`cuSpeedYMinus` coincides identically with `CentralUpwind.cuNumFluxY`. -/
theorem cuFullFluxY_eq_cuNumFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    cuFullFluxY ρ φ g (cuSpeedYPlus ρ φ g UD UU) (cuSpeedYMinus ρ φ g UD UU) UD UU =
      cuNumFluxY ρ φ g UD UU := by
  rw [cuFullFluxY_def, cuNumFluxY_def]
  ext ⟨i, k⟩
  simp [div_eq_inv_mul]
  ring

/-- Discrete flux divergence
$D_{i,j} = \frac{\mathcal{F}^{\widehat{h}}_{i+1/2,j} -
\mathcal{F}^{\widehat{h}}_{i-1/2,j}}{\Delta x} +
\frac{\mathcal{G}^{\widehat{h}}_{i,j+1/2} - \mathcal{G}^{\widehat{h}}_{i,j-1/2}}{\Delta y}$. -/
def cuHeightFluxDiv {K : ℕ} (dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) :
    Fin K → ℝ :=
  dx⁻¹ • (Fx i j - Fx (i - 1) j) + dy⁻¹ • (Gy i j - Gy i (j - 1))

/-- Unfolded definition of `cuHeightFluxDiv`. -/
theorem cuHeightFluxDiv_def {K : ℕ} (dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) :
    cuHeightFluxDiv dx dy Fx Gy i j =
      dx⁻¹ • (Fx i j - Fx (i - 1) j) + dy⁻¹ • (Gy i j - Gy i (j - 1)) := by
  unfold cuHeightFluxDiv; rfl

/-- Semi-discrete height right-hand side `-D_{i,j}` in `\eqref{eq:semidiscreteh}`. -/
def cuHeightRhs {K : ℕ} (dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) : Fin K → ℝ :=
  -(cuHeightFluxDiv dx dy Fx Gy i j)

/-- Unfolded definition of `cuHeightRhs`. -/
theorem cuHeightRhs_def {K : ℕ} (dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) :
    cuHeightRhs dx dy Fx Gy i j = -(cuHeightFluxDiv dx dy Fx Gy i j) := by
  unfold cuHeightRhs; rfl

/-- Forward Euler height update
$\overline{\boldsymbol{h}}^{n+1}_{i,j} = \overline{\boldsymbol{h}}^n_{i,j} - \Delta t\,D_{i,j}$. -/
def feHeightStep {K : ℕ} (dt dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ)
    (hbar : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) : Fin K → ℝ :=
  hbar i j + dt • cuHeightRhs dx dy Fx Gy i j

/-- Unfolded definition of `feHeightStep`. -/
theorem feHeightStep_def {K : ℕ} (dt dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ)
    (hbar : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) :
    feHeightStep dt dx dy Fx Gy hbar i j = hbar i j + dt • cuHeightRhs dx dy Fx Gy i j := by
  unfold feHeightStep; rfl

/-- `feHeightStep` is an instance of `forwardEulerStep` on the cell-average grid. -/
theorem feHeightStep_eq_forwardEulerStep {K : ℕ} (dt dx dy : ℝ)
    (Fx Gy : ℤ → ℤ → Fin K → ℝ) (hbar : ℤ → ℤ → Fin K → ℝ) :
    feHeightStep dt dx dy Fx Gy hbar =
      forwardEulerStep (fun _ ↦ cuHeightRhs dx dy Fx Gy) dt hbar := by
  ext i j k; simp [feHeightStep_def, forwardEulerStep_apply]

/-- Extracting the height block of a full-state forward Euler step recovers `feHeightStep`. -/
theorem stateHeight_forwardEulerStep_eq_feHeightStep {K : ℕ}
    (L : (ℤ → ℤ → Fin 3 × Fin K → ℝ) → (ℤ → ℤ → Fin 3 × Fin K → ℝ))
    (Fx Gy : (ℤ → ℤ → Fin 3 × Fin K → ℝ) → ℤ → ℤ → Fin K → ℝ)
    (dx dy : ℝ) (hL : ∀ U i j, stateHeight (L U i j) = cuHeightRhs dx dy (Fx U) (Gy U) i j)
    (dt : ℝ) (U : ℤ → ℤ → Fin 3 × Fin K → ℝ) (i j : ℤ) :
    stateHeight (forwardEulerStep L dt U i j) =
      feHeightStep dt dx dy (Fx U) (Gy U) (fun a b ↦ stateHeight (U a b)) i j := by
  simp [forwardEulerStep_apply, feHeightStep_def, hL]

/-- Quadrature-point identity `\eqref{eq:dtpositivity}` for `feHeightStep`. -/
theorem pceEval_feHeightStep {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ)
    (dt dx dy : ℝ) (Fx Gy hbar : ℤ → ℤ → Fin K → ℝ) (i j : ℤ) (ξ : Ω) :
    pceEval φ (feHeightStep dt dx dy Fx Gy hbar i j) ξ =
      pceEval φ (hbar i j) ξ - dt * pceEval φ (cuHeightFluxDiv dx dy Fx Gy i j) ξ := by
  rw [feHeightStep_def, cuHeightRhs_def, smul_neg, ← sub_eq_add_neg]
  simp only [pceEval_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]

/-- Hyperbolicity-preserving CFL condition `\eqref{eq:CFL}`. -/
def SatisfiesHeightCFL {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (ξ : Fin M → Ω)
    (cells : Finset (ℤ × ℤ)) (dt dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ)
    (hbar : ℤ → ℤ → Fin K → ℝ) : Prop :=
  0 ≤ dt ∧ ∀ c ∈ cells, ∀ m : Fin M,
    let dVal := pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)
    let hVal := pceEval φ (hbar c.1 c.2) (ξ m)
    dVal = 0 ∨ dt < |hVal / dVal|

/-- Unfolded definition of `SatisfiesHeightCFL`. -/
theorem satisfiesHeightCFL_def {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (ξ : Fin M → Ω)
    (cells : Finset (ℤ × ℤ)) (dt dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ)
    (hbar : ℤ → ℤ → Fin K → ℝ) :
    SatisfiesHeightCFL φ ξ cells dt dx dy Fx Gy hbar =
      (0 ≤ dt ∧ ∀ c ∈ cells, ∀ m : Fin M,
        let dVal := pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)
        let hVal := pceEval φ (hbar c.1 c.2) (ξ m)
        dVal = 0 ∨ dt < |hVal / dVal|) := by
  unfold SatisfiesHeightCFL; rfl

/-- Sign-aware relaxation of `\eqref{eq:CFL}` (Remark 4.1): nodes with nonpositive flux divergence
impose no step-size restriction when `0 ≤ dt`. -/
def SatisfiesSignedHeightCFL {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (ξ : Fin M → Ω)
    (cells : Finset (ℤ × ℤ)) (dt dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ)
    (hbar : ℤ → ℤ → Fin K → ℝ) : Prop :=
  0 ≤ dt ∧ ∀ c ∈ cells, ∀ m : Fin M,
    dt * pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m) <
      pceEval φ (hbar c.1 c.2) (ξ m)

/-- Unfolded definition of `SatisfiesSignedHeightCFL`. -/
theorem satisfiesSignedHeightCFL_def {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (ξ : Fin M → Ω)
    (cells : Finset (ℤ × ℤ)) (dt dx dy : ℝ) (Fx Gy : ℤ → ℤ → Fin K → ℝ)
    (hbar : ℤ → ℤ → Fin K → ℝ) :
    SatisfiesSignedHeightCFL φ ξ cells dt dx dy Fx Gy hbar =
      (0 ≤ dt ∧ ∀ c ∈ cells, ∀ m : Fin M,
        dt * pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m) <
          pceEval φ (hbar c.1 c.2) (ξ m)) := by
  unfold SatisfiesSignedHeightCFL; rfl

/-- Whenever nodal heights at $t^n$ are positive, `\eqref{eq:CFL}` implies the sign-aware
CFL condition of Remark 4.1. -/
theorem SatisfiesHeightCFL.to_signed {Ω : Type*} {K M : ℕ} {φ : Fin K → Ω → ℝ} {ξ : Fin M → Ω}
    {cells : Finset (ℤ × ℤ)} {dt dx dy : ℝ} {Fx Gy : ℤ → ℤ → Fin K → ℝ}
    {hbar : ℤ → ℤ → Fin K → ℝ}
    (hhpos : ∀ c ∈ cells, ∀ m : Fin M, 0 < pceEval φ (hbar c.1 c.2) (ξ m))
    (hcfl : SatisfiesHeightCFL φ ξ cells dt dx dy Fx Gy hbar) :
    SatisfiesSignedHeightCFL φ ξ cells dt dx dy Fx Gy hbar := by
  rw [satisfiesHeightCFL_def] at hcfl
  rw [satisfiesSignedHeightCFL_def]
  refine ⟨hcfl.1, fun c hc m ↦ ?_⟩
  have hpos := hhpos c hc m
  rcases hcfl.2 c hc m with hd0 | hdt
  · rw [hd0, mul_zero]; exact hpos
  · have hd_ne : pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m) ≠ 0 := by
      intro hd0; rw [hd0, div_zero, abs_zero] at hdt; linarith [hcfl.1]
    have habs_lt : dt * |pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)| <
        pceEval φ (hbar c.1 c.2) (ξ m) := by
      calc dt * |pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)|
          < |pceEval φ (hbar c.1 c.2) (ξ m) /
              pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)| *
            |pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)| :=
            mul_lt_mul_of_pos_right hdt (abs_pos.mpr hd_ne)
        _ = |pceEval φ (hbar c.1 c.2) (ξ m)| := by
            rw [← abs_mul, div_mul_cancel₀ _ hd_ne]
        _ = pceEval φ (hbar c.1 c.2) (ξ m) := abs_of_pos hpos
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hcfl.1).trans_lt habs_lt

/-- Positivity preservation of quadrature-node heights under `SatisfiesSignedHeightCFL`. -/
theorem pceEval_feHeightStep_pos_of_signedCFL {Ω : Type*} {K M : ℕ} {φ : Fin K → Ω → ℝ}
    {ξ : Fin M → Ω} {cells : Finset (ℤ × ℤ)} {dt dx dy : ℝ}
    {Fx Gy : ℤ → ℤ → Fin K → ℝ} {hbar : ℤ → ℤ → Fin K → ℝ}
    (hcfl : SatisfiesSignedHeightCFL φ ξ cells dt dx dy Fx Gy hbar)
    {c : ℤ × ℤ} (hc : c ∈ cells) (m : Fin M) :
    0 < pceEval φ (feHeightStep dt dx dy Fx Gy hbar c.1 c.2) (ξ m) := by
  rw [satisfiesSignedHeightCFL_def] at hcfl
  rw [pceEval_feHeightStep]
  exact sub_pos.mpr (hcfl.2 c hc m)

/-- Positivity preservation of quadrature-node heights under `\eqref{eq:CFL}`. -/
theorem pceEval_feHeightStep_pos_of_cfl {Ω : Type*} {K M : ℕ} {φ : Fin K → Ω → ℝ}
    {ξ : Fin M → Ω} {cells : Finset (ℤ × ℤ)} {dt dx dy : ℝ}
    {Fx Gy : ℤ → ℤ → Fin K → ℝ} {hbar : ℤ → ℤ → Fin K → ℝ}
    (hhpos : ∀ c ∈ cells, ∀ m : Fin M, 0 < pceEval φ (hbar c.1 c.2) (ξ m))
    (hcfl : SatisfiesHeightCFL φ ξ cells dt dx dy Fx Gy hbar)
    {c : ℤ × ℤ} (hc : c ∈ cells) (m : Fin M) :
    0 < pceEval φ (feHeightStep dt dx dy Fx Gy hbar c.1 c.2) (ξ m) :=
  pceEval_feHeightStep_pos_of_signedCFL (hcfl.to_signed hhpos) hc m

/-- **Lemma 4.1 — Signed CFL Version (Remark 4.1)**: under a positive
$P_\Lambda^3$-exact quadrature rule, $g > 0$, and `SatisfiesSignedHeightCFL`, the forward Euler
cell-average update preserves nodal height positivity, positive definiteness of
$\mathcal{P}(\overline{\boldsymbol{h}}^{n+1}_{i,j})$, and directional hyperbolicity of the
flux Jacobian at $\overline{\boldsymbol{U}}^{n+1}_{i,j}$. -/
theorem forwardEuler_hyperbolicity_preserving_of_signedCFL {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g)
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    {cells : Finset (ℤ × ℤ)} {dt dx dy : ℝ}
    {Fx Gy : ℤ → ℤ → Fin K → ℝ} {hbar : ℤ → ℤ → Fin K → ℝ}
    (hcfl : SatisfiesSignedHeightCFL (fun k ζ ↦ (ψ k).eval ζ) ξ cells dt dx dy Fx Gy hbar)
    {c : ℤ × ℤ} (hc : c ∈ cells) {U_next : Fin 3 × Fin K → ℝ}
    (hU : stateHeight U_next = feHeightStep dt dx dy Fx Gy hbar c.1 c.2) :
    (∀ m : Fin M, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_next) (ξ m)) ∧
      (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_next)).PosDef ∧
      ∀ nx ny : ℝ, nx ^ 2 + ny ^ 2 = 1 →
        (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_next +
          ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_next).IsRealDiagonalizable := by
  have hhpos_next : ∀ m : Fin M,
      0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_next) (ξ m) := fun m ↦ by
    rw [hU]; exact pceEval_feHeightStep_pos_of_signedCFL hcfl hc m
  have hPh : (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_next)).PosDef :=
    posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U_next) ξ τ hτ hexact hhpos_next
  exact ⟨hhpos_next, hPh, fun nx ny hn ↦ isRealDiagonalizable_directional_jac hg hPh hn⟩

/-- **Lemma 4.1**: under a positive $P_\Lambda^3$-exact quadrature rule,
$g > 0$, positive nodal heights at $t^n$, and the CFL bound `\eqref{eq:CFL}`, the forward Euler
update yields a positive-definite $\mathcal{P}(\overline{\boldsymbol{h}}^{n+1}_{i,j})$ and a
real-diagonalizable directional flux Jacobian at $\overline{\boldsymbol{U}}^{n+1}_{i,j}$. -/
theorem forwardEuler_hyperbolicity_preserving {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g)
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    {cells : Finset (ℤ × ℤ)} {dt dx dy : ℝ}
    {Fx Gy : ℤ → ℤ → Fin K → ℝ} {hbar : ℤ → ℤ → Fin K → ℝ}
    (hhpos : ∀ c ∈ cells, ∀ m : Fin M,
      0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (hbar c.1 c.2) (ξ m))
    (hcfl : SatisfiesHeightCFL (fun k ζ ↦ (ψ k).eval ζ) ξ cells dt dx dy Fx Gy hbar)
    {c : ℤ × ℤ} (hc : c ∈ cells) {U_next : Fin 3 × Fin K → ℝ}
    (hU : stateHeight U_next = feHeightStep dt dx dy Fx Gy hbar c.1 c.2) :
    (∀ m : Fin M, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_next) (ξ m)) ∧
      (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_next)).PosDef ∧
      ∀ nx ny : ℝ, nx ^ 2 + ny ^ 2 = 1 →
        (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_next +
          ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_next).IsRealDiagonalizable :=
  forwardEuler_hyperbolicity_preserving_of_signedCFL hψ hg ξ τ hτ hexact
    (hcfl.to_signed hhpos) hc hU

/-- Local maximum propagation speed $\max\{a^+_{i+1/2,j}, -a^-_{i+1/2,j}, b^+_{i,j+1/2},
-b^-_{i,j+1/2}\}$ (lines 560–563). -/
def cellMaxWaveSpeed (aPos aNeg bPos bNeg : ℝ) : ℝ :=
  max (max aPos (-aNeg)) (max bPos (-bNeg))

/-- Unfolded definition of `cellMaxWaveSpeed`. -/
theorem cellMaxWaveSpeed_def (aPos aNeg bPos bNeg : ℝ) :
    cellMaxWaveSpeed aPos aNeg bPos bNeg = max (max aPos (-aNeg)) (max bPos (-bNeg)) := by
  unfold cellMaxWaveSpeed; rfl

/-- Nonnegativity of `cellMaxWaveSpeed` under `aPos ≥ 0`, `aNeg ≤ 0`, `bPos ≥ 0`, `bNeg ≤ 0`. -/
theorem cellMaxWaveSpeed_nonneg {aPos aNeg bPos bNeg : ℝ} (haPos : 0 ≤ aPos) :
    0 ≤ cellMaxWaveSpeed aPos aNeg bPos bNeg := by
  rw [cellMaxWaveSpeed_def]; exact (haPos.trans (le_max_left _ _)).trans (le_max_left _ _)

/-- Adaptive combined CFL time step
$\Delta t^n = 0.9 \min\{\Delta t^n_h, \frac{\min\{\Delta x, \Delta y\}}{2a}\}$
`\eqref{eq:tstep}`. -/
def adaptiveTimeStep (dt_h dx dy a : ℝ) : ℝ :=
  (9 / 10 : ℝ) * min dt_h (min dx dy / (2 * a))

/-- Unfolded definition of `adaptiveTimeStep`. -/
theorem adaptiveTimeStep_def (dt_h dx dy a : ℝ) :
    adaptiveTimeStep dt_h dx dy a = (9 / 10 : ℝ) * min dt_h (min dx dy / (2 * a)) := by
  unfold adaptiveTimeStep; rfl

/-- Positivity of `adaptiveTimeStep` when `0 < dt_h`, `0 < dx`, `0 < dy`, `0 < a`. -/
theorem adaptiveTimeStep_pos {dt_h dx dy a : ℝ} (hdt : 0 < dt_h) (hdx : 0 < dx) (hdy : 0 < dy)
    (ha : 0 < a) : 0 < adaptiveTimeStep dt_h dx dy a := by
  rw [adaptiveTimeStep_def]
  exact mul_pos (by norm_num) (lt_min hdt (div_pos (lt_min hdx hdy) (mul_pos two_pos ha)))

/-- Strict inequality `adaptiveTimeStep dt_h dx dy a < dt_h` for `0 < dt_h`. -/
theorem adaptiveTimeStep_lt_left {dt_h dx dy a : ℝ} (hdt : 0 < dt_h) :
    adaptiveTimeStep dt_h dx dy a < dt_h := by
  rw [adaptiveTimeStep_def]
  have hle : min dt_h (min dx dy / (2 * a)) ≤ dt_h := min_le_left _ _
  linarith

/-- The combined adaptive time step `\eqref{eq:tstep}` satisfies `SatisfiesHeightCFL` whenever
`dt_h` lower-bounds all nodal height-to-flux-divergence ratios. -/
theorem adaptiveTimeStep_satisfiesHeightCFL {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ)
    (ξ : Fin M → Ω) (cells : Finset (ℤ × ℤ)) {dt_h dx dy a : ℝ}
    (hdt : 0 < dt_h) (hdx : 0 < dx) (hdy : 0 < dy) (ha : 0 < a)
    {Fx Gy : ℤ → ℤ → Fin K → ℝ} {hbar : ℤ → ℤ → Fin K → ℝ}
    (hbound : ∀ c ∈ cells, ∀ m : Fin M,
      pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m) ≠ 0 →
      dt_h ≤ |pceEval φ (hbar c.1 c.2) (ξ m) /
        pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m)|) :
    SatisfiesHeightCFL φ ξ cells (adaptiveTimeStep dt_h dx dy a) dx dy Fx Gy hbar := by
  rw [satisfiesHeightCFL_def]
  refine ⟨(adaptiveTimeStep_pos hdt hdx hdy ha).le, fun c hc m ↦ ?_⟩
  by_cases hd0 : pceEval φ (cuHeightFluxDiv dx dy Fx Gy c.1 c.2) (ξ m) = 0
  · exact Or.inl hd0
  · exact Or.inr ((adaptiveTimeStep_lt_left hdt).trans_le (hbound c hc m hd0))

private lemma shuOsherStages_mem_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V → V} {α β : ℕ → ℕ → ℝ} {τ_FE Δt : ℝ} {s : ℕ} {S : Set V} (hS : Convex ℝ S)
    {u₀ : V} (hu₀ : u₀ ∈ S)
    (hFE : ∀ step ∈ Set.Icc 0 τ_FE, ∀ u ∈ S, forwardEulerStep L step u ∈ S)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    ∀ s_idx ≤ s, shuOsherStages α β L Δt u₀ s_idx ∈ S := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [hu₀]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let τ : Fin (m + 1) → ℝ := fun k ↦
        if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k
      have hterm : ∀ k : Fin (m + 1),
          α (m + 1) k • shuOsherStages α β L Δt u₀ k +
              (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) =
            α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k) := fun k ↦ by
        by_cases hα0 : α (m + 1) k = 0
        · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
            (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
            (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
          simp [τ, hα0, hΔβ0]
        · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hα0]
      let v : Fin (m + 1) → V := fun k ↦
        if α (m + 1) k = 0 then u₀ else forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k)
      have hstage_eq : shuOsherStages α β L Δt u₀ (m + 1) =
          ∑ k : Fin (m + 1), α (m + 1) k • v k := by
        rw [shuOsherStages_succ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hterm k]
        dsimp only [v]
        split_ifs with hα0
        · simp [hα0]
        · rfl
      rw [hstage_eq]
      refine hS.sum_mem (fun k _ ↦ hα_nonneg (m + 1) hm1 hi k) (hα_sum (m + 1) hm1 hi) ?_
      intro k _
      dsimp only [v]
      split_ifs with hα0
      · exact hu₀
      · have hα_pos : 0 < α (m + 1) k :=
          lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hi k) (Ne.symm hα0)
        have hτ_mem : τ k ∈ Set.Icc 0 τ_FE := by
          simp only [τ, hα0, ↓reduceIte, Set.mem_Icc]
          exact ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
            (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
        have huk : shuOsherStages α β L Δt u₀ k ∈ S :=
          ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))
        exact hFE (τ k) hτ_mem _ huk

/-- **SSP-RK Hyperbolicity Preservation (Section 4.3, line 567)**: if a spatial semi-discretization
`L` keeps the convex nodal-positivity invariant cone `S` (`0 < pceEval ψ (stateHeight (U c)) (ξ m)`
on `c ∈ cells`) forward-Euler invariant for step sizes `step ∈ [0, τ_FE]`, then every stage
`0 ≤ s_idx ≤ s` of a Shu–Osher SSP-RK scheme under `0 ≤ Δt` and `Δt * β_{i,k} ≤ τ_FE * α_{i,k}`
remains in `S` and preserves strict quadrature-node positivity, positive definiteness of
$\mathcal{P}(\overline{\boldsymbol{h}})$, and directional hyperbolicity. -/
theorem shuOsherStages_hyperbolicity_preserving {d K M s : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g)
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    {L : (ℤ → ℤ → Fin 3 × Fin K → ℝ) → (ℤ → ℤ → Fin 3 × Fin K → ℝ)}
    {α β : ℕ → ℕ → ℝ} {τ_FE Δt : ℝ}
    {cells : Finset (ℤ × ℤ)} (S : Set (ℤ → ℤ → Fin 3 × Fin K → ℝ))
    (hS_conv : Convex ℝ S)
    (hS_pos : ∀ U ∈ S, ∀ c ∈ cells, ∀ m : Fin M,
      0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight (U c.1 c.2)) (ξ m))
    (U₀ : ℤ → ℤ → Fin 3 × Fin K → ℝ) (hU₀ : U₀ ∈ S)
    (hFE : ∀ step ∈ Set.Icc 0 τ_FE, ∀ U ∈ S, forwardEulerStep L step U ∈ S)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k)
    {s_idx : ℕ} (hs : s_idx ≤ s) {c : ℤ × ℤ} (hc : c ∈ cells) :
    let U_stage := shuOsherStages α β L Δt U₀ s_idx c.1 c.2
    (∀ m : Fin M, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_stage) (ξ m)) ∧
      (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_stage)).PosDef ∧
      ∀ nx ny : ℝ, nx ^ 2 + ny ^ 2 = 1 →
        (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_stage +
          ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_stage).IsRealDiagonalizable := by
  intro U_stage
  have hS_stage := shuOsherStages_mem_convex hS_conv hU₀ hFE hα_nonneg hα_sum hβ_nonneg hΔt hcfl
    s_idx hs
  have hhpos_stage : ∀ m : Fin M,
      0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_stage) (ξ m) :=
    fun m ↦ hS_pos _ hS_stage c hc m
  have hPh : (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_stage)).PosDef :=
    posDef_pceMulMatrix_of_polyQuadrature hψ (stateHeight U_stage) ξ τ hτ hexact hhpos_stage
  exact ⟨hhpos_stage, hPh, fun nx ny hn ↦ isRealDiagonalizable_directional_jac hg hPh hn⟩

/-- **3-Stage 3rd-Order SSP-RK (`shuOsherRK3Alpha`, `shuOsherRK3Beta`) Hyperbolicity
Preservation**: under forward-Euler invariance of a convex nodal-positivity set `S` on
`[0, τ_FE]` and `0 ≤ Δt ≤ τ_FE`, all three Shu–Osher stages (and in particular the updated
state at `s_idx = 3`) remain in `S` and preserve nodal height positivity and directional
hyperbolicity. -/
theorem shuOsherRK3_hyperbolicity_preserving {d K M : ℕ}
    {ρ : Measure (Fin d → ℝ)} {Λ : Finset (Fin d → ℕ)} {ψ : Fin K → MvPolynomial (Fin d) ℝ}
    (hψ : IsPcePolyBasis ρ Λ ψ) {g : ℝ} (hg : 0 < g)
    (ξ : Fin M → Fin d → ℝ) (τ : Fin M → ℝ) (hτ : ∀ m, 0 < τ m)
    (hexact : ∀ p ∈ pcePowerSubspace Λ 3, ∫ ζ, p.eval ζ ∂ρ = ∑ m : Fin M, p.eval (ξ m) * τ m)
    {L : (ℤ → ℤ → Fin 3 × Fin K → ℝ) → (ℤ → ℤ → Fin 3 × Fin K → ℝ)}
    {τ_FE Δt : ℝ} {cells : Finset (ℤ × ℤ)} (S : Set (ℤ → ℤ → Fin 3 × Fin K → ℝ))
    (hS_conv : Convex ℝ S)
    (hS_pos : ∀ U ∈ S, ∀ c ∈ cells, ∀ m : Fin M,
      0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight (U c.1 c.2)) (ξ m))
    (U₀ : ℤ → ℤ → Fin 3 × Fin K → ℝ) (hU₀ : U₀ ∈ S)
    (hFE : ∀ step ∈ Set.Icc 0 τ_FE, ∀ U ∈ S, forwardEulerStep L step U ∈ S)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE)
    {s_idx : ℕ} (hs : s_idx ≤ 3) {c : ℤ × ℤ} (hc : c ∈ cells) :
    let U_stage :=
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt U₀ s_idx c.1 c.2
    (∀ m : Fin M, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_stage) (ξ m)) ∧
      (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ) (stateHeight U_stage)).PosDef ∧
      ∀ nx ny : ℝ, nx ^ 2 + ny ^ 2 = 1 →
        (nx • sgFluxXJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_stage +
          ny • sgFluxYJac ρ (fun k ζ ↦ (ψ k).eval ζ) g U_stage).IsRealDiagonalizable := by
  have hcoeffs : ∀ i k, 0 ≤ shuOsherRK3Alpha i k ∧ 0 ≤ shuOsherRK3Beta i k ∧
      shuOsherRK3Beta i k ≤ shuOsherRK3Alpha i k := fun i k ↦ by
    match i, k with
    | 1, 0 => change (0 : ℝ) ≤ 1 ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num
    | 2, 0 => change (0 : ℝ) ≤ 3 / 4 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 3 / 4; norm_num
    | 2, 1 => change (0 : ℝ) ≤ 1 / 4 ∧ 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 / 4; norm_num
    | 3, 0 => change (0 : ℝ) ≤ 1 / 3 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 / 3; norm_num
    | 3, 1 => change (0 : ℝ) ≤ 0 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0; norm_num
    | 3, 2 => change (0 : ℝ) ≤ 2 / 3 ∧ 0 ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) ≤ 2 / 3; norm_num
    | 0, _ | 1, _ + 1 | 2, _ + 2 | 3, _ + 3 | _ + 4, _ =>
      change (0 : ℝ) ≤ 0 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0; norm_num
  have hsum : ∀ i, 1 ≤ i → i ≤ 3 → (∑ k : Fin i, shuOsherRK3Alpha i k) = 1 := fun i hi1 hi3 ↦ by
    interval_cases i
    · rw [Fin.sum_univ_one]; change (1 : ℝ) = 1; rfl
    · rw [Fin.sum_univ_two]; change (3 / 4 + 1 / 4 : ℝ) = 1; norm_num
    · rw [Fin.sum_univ_three]; change (1 / 3 + 0 + 2 / 3 : ℝ) = 1; norm_num
  exact shuOsherStages_hyperbolicity_preserving hψ hg ξ τ hτ hexact S hS_conv hS_pos U₀ hU₀ hFE
    (fun i _ _ k ↦ (hcoeffs i k).1) hsum (fun i _ _ k ↦ (hcoeffs i k).2.1) hΔt_nonneg
    (fun i _ _ k ↦ (mul_le_mul_of_nonneg_right hΔt_le (hcoeffs i k).2.1).trans
      (mul_le_mul_of_nonneg_left (hcoeffs i k).2.2 (hΔt_nonneg.trans hΔt_le)))
    hs hc

/-- Joint non-vacuity witness for Lemma 4.1 (`forwardEuler_hyperbolicity_preserving`) and
`shuOsherRK3_hyperbolicity_preserving` on a nontrivial conservative 2-cell periodic finite-volume
operator `L` with `τ_FE = 1 / 2 > 0` (`Δt = 1 / 2`) over the $K = 2$, $M = 2$ Gauss–Legendre
basis. -/
theorem shuOsherRK3_conservative_periodic_witness :
    let ρ : Measure (Fin 1 → ℝ) := jacobiMeasureOne 0 0
    let ψ : Fin 2 → MvPolynomial (Fin 1) ℝ := univariateJacobiBasis 0 0 2
    let ξ : Fin 2 → Fin 1 → ℝ := gaussJacobiProbNode 0 0 2
    let cells : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
    let Fx : (ℤ → ℤ → Fin 3 × Fin 2 → ℝ) → ℤ → ℤ → Fin 2 → ℝ := fun U i _ ↦
      if i % 2 = 0 then stateHeight (U 0 0) else stateHeight (U 1 0)
    let L : (ℤ → ℤ → Fin 3 × Fin 2 → ℝ) → (ℤ → ℤ → Fin 3 × Fin 2 → ℝ) := fun U i j ↦
      mkSgState (cuHeightRhs 1 1 (Fx U) (fun _ _ ↦ 0) i j) 0 0
    let U₀ : ℤ → ℤ → Fin 3 × Fin 2 → ℝ := fun i _ ↦
      mkSgState (if i % 2 = 0 then ![2, 0] else ![4, 0]) 0 0
    (∀ U, (∑ c ∈ cells, stateHeight (L U c.1 c.2)) = 0) ∧
      L U₀ 0 0 ≠ 0 ∧
      ((∀ m : Fin 2, 0 < pceEval (fun k ζ ↦ (ψ k).eval ζ)
          (stateHeight (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L (1 / 2) U₀ 3 0 0))
          (ξ m)) ∧
        (pceMulMatrix ρ (fun k ζ ↦ (ψ k).eval ζ)
          (stateHeight (shuOsherStages
            shuOsherRK3Alpha shuOsherRK3Beta L (1 / 2) U₀ 3 0 0))).PosDef) := by
  intro ρ ψ ξ cells Fx L U₀
  let τ : Fin 2 → ℝ := gaussJacobiProbWeight 0 0 2
  let S : Set (ℤ → ℤ → Fin 3 × Fin 2 → ℝ) := { U | ∀ c ∈ cells, ∀ m : Fin 2,
    0 < pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight (U c.1 c.2)) (ξ m) }
  have hψ := isPcePolyBasis_univariateJacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
    (K := 2) (by norm_num)
  have hS_conv : Convex ℝ S := by
    intro U hU V hV a b ha hb hab c hc m
    have hex : pceEval (fun k ζ ↦ (ψ k).eval ζ)
        (stateHeight ((a • U + b • V) c.1 c.2)) (ξ m) =
        a * pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight (U c.1 c.2)) (ξ m) +
        b * pceEval (fun k ζ ↦ (ψ k).eval ζ) (stateHeight (V c.1 c.2)) (ξ m) := by
      simp [pceEval_def, stateHeight_def]; ring
    rw [hex]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hV c hc m
    · nlinarith [hU c hc m, hV c hc m]
  have hFE : ∀ step ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ U ∈ S, forwardEulerStep L step U ∈ S := by
    intro step hstep U hU c hc m
    have hst : ∀ a b : ℤ, stateHeight (forwardEulerStep L step U a b) =
        feHeightStep step 1 1 (Fx U) (fun _ _ ↦ 0) (fun p q ↦ stateHeight (U p q)) a b :=
      fun a b ↦ stateHeight_forwardEulerStep_eq_feHeightStep L Fx (fun _ _ ↦ 0) 1 1
        (fun V p q ↦ rfl) step U a b
    rw [hst c.1 c.2, pceEval_feHeightStep]
    have h0pos := hU (0, 0) (by simp [cells]) m
    have h1pos := hU (1, 0) (by simp [cells]) m
    have hl : ∀ a b : Fin 2 → ℝ,
        pceEval (fun k ζ ↦ (ψ k).eval ζ) (a - b) (ξ m) =
          pceEval (fun k ζ ↦ (ψ k).eval ζ) a (ξ m) -
          pceEval (fun k ζ ↦ (ψ k).eval ζ) b (ξ m) := fun a b ↦ by
      simp [pceEval_def, sub_mul, Finset.sum_sub_distrib]
    rcases Finset.mem_insert.mp hc with rfl | h10
    · have hdiv : cuHeightFluxDiv 1 1 (Fx U) (fun _ _ ↦ 0) 0 0 =
          stateHeight (U 0 0) - stateHeight (U 1 0) := by
        simp [cuHeightFluxDiv_def, Fx]
      rw [hdiv, hl]
      nlinarith [hstep.1, hstep.2]
    · obtain rfl := Finset.mem_singleton.mp h10
      have hdiv : cuHeightFluxDiv 1 1 (Fx U) (fun _ _ ↦ 0) 1 0 =
          stateHeight (U 1 0) - stateHeight (U 0 0) := by
        simp [cuHeightFluxDiv_def, Fx]
      rw [hdiv, hl]
      nlinarith [hstep.1, hstep.2]
  have hU₀ : U₀ ∈ S := by
    intro c hc m
    have h00_eval : pceEval (fun k ζ ↦ (ψ k).eval ζ) ![2, 0] (ξ m) = 2 := by
      simp [pceEval_def, ψ, eval_univariateJacobiBasis,
        orthoJacobiPoly_zero (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)]
    have h10_eval : pceEval (fun k ζ ↦ (ψ k).eval ζ) ![4, 0] (ξ m) = 4 := by
      simp [pceEval_def, ψ, eval_univariateJacobiBasis,
        orthoJacobiPoly_zero (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)]
    rcases Finset.mem_insert.mp hc with rfl | h10
    · simp [U₀, h00_eval]
    · obtain rfl := Finset.mem_singleton.mp h10
      simp [U₀, h10_eval]
  have hcons : ∀ U, (∑ c ∈ cells, stateHeight (L U c.1 c.2)) = 0 := fun U ↦ by
    have h01 : ((0, 0) : ℤ × ℤ) ≠ (1, 0) := by decide
    simp [cells, Finset.sum_pair h01, L, cuHeightRhs_def, cuHeightFluxDiv_def, Fx]
  have hLnz : L U₀ 0 0 ≠ 0 := by
    intro h0
    have hk := congrArg (fun v ↦ stateHeight v 0) h0
    simp [L, cuHeightRhs_def, cuHeightFluxDiv_def, Fx, U₀] at hk
    norm_num at hk
  have hrk3 := shuOsherRK3_hyperbolicity_preserving hψ (by norm_num : (0 : ℝ) < 1) ξ τ
    (gaussJacobiProbWeight_pos (by norm_num) (by norm_num) 2)
    (fun _ hp ↦ integral_jacobiMeasureOne_eval_eq_sum_gaussJacobi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hp)
    S hS_conv (fun _ hU c hc m ↦ hU c hc m) U₀ hU₀ hFE (by norm_num) le_rfl
    le_rfl (c := (0, 0)) (by simp [cells])
  exact ⟨hcons, hLnz, hrk3.1, hrk3.2.1⟩

end TimeDiscretizationAndCFL

noncomputable section HyperbolicityFiltering

/-- Higher-order PCE modal filter `\eqref{eq:filterPCE}`: preserves the mean mode `z0` and scales
higher modes `k ≠ z0` by `1 - μ`. -/
def filterCoeff {K : ℕ} (z0 : Fin K) (μ : ℝ) (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  if k = z0 then z k else (1 - μ) * z k

/-- Unfolded definition of `filterCoeff`. -/
theorem filterCoeff_def {K : ℕ} (z0 : Fin K) (μ : ℝ) (z : Fin K → ℝ) :
    filterCoeff z0 μ z = fun k ↦ if k = z0 then z k else (1 - μ) * z k := by
  unfold filterCoeff; rfl

@[simp, grind =]
theorem filterCoeff_self {K : ℕ} (z0 : Fin K) (μ : ℝ) (z : Fin K → ℝ) :
    filterCoeff z0 μ z z0 = z z0 := by simp [filterCoeff_def]

@[simp, grind =]
theorem filterCoeff_of_ne {K : ℕ} {z0 k : Fin K} (hk : k ≠ z0) (μ : ℝ) (z : Fin K → ℝ) :
    filterCoeff z0 μ z k = (1 - μ) * z k := by simp [filterCoeff_def, hk]

@[simp, grind =]
theorem filterCoeff_zero_param {K : ℕ} (z0 : Fin K) (z : Fin K → ℝ) :
    filterCoeff z0 0 z = z := by
  ext k; by_cases hk : k = z0 <;> simp [hk]

@[simp, grind =]
theorem filterCoeff_one_param {K : ℕ} (z0 : Fin K) (z : Fin K → ℝ) :
    filterCoeff z0 1 z = Pi.single z0 (z z0) := by
  ext k; by_cases hk : k = z0 <;> simp [hk]

/-- Linear-combination identity `\eqref{eq:filtering}`:
$p_{\widehat{\mathsf{z}}}(\xi) = \mu \widehat{z}_0 + (1 - \mu) p_{\widehat{z}}(\xi)$. -/
theorem pceEval_filterCoeff {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) (μ : ℝ) (z : Fin K → ℝ) (ξ : Ω) :
    pceEval φ (filterCoeff z0 μ z) ξ = μ * z z0 + (1 - μ) * pceEval φ z ξ := by
  rw [pceEval_def, pceEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z0), filterCoeff_self, hz0 ξ, mul_one]
  have hsum : ∑ k ∈ Finset.univ.erase z0, filterCoeff z0 μ z k * φ k ξ =
      (1 - μ) * ∑ k ∈ Finset.univ.erase z0, z k * φ k ξ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [filterCoeff_of_ne (Finset.mem_erase.mp hk).1]; ring
  rw [hsum]; ring

/-- Single-node required filtering weight `max(0, -p_z(ξ_m) / (z_0 - p_z(ξ_m)))`. -/
def nodeFilterWeight {Ω : Type*} {K : ℕ} (z0 : Fin K) (φ : Fin K → Ω → ℝ)
    (z : Fin K → ℝ) (ξ_m : Ω) : ℝ :=
  if pceEval φ z ξ_m < 0 then (-pceEval φ z ξ_m) / (z z0 - pceEval φ z ξ_m) else 0

/-- Unfolded definition of `nodeFilterWeight`. -/
theorem nodeFilterWeight_def {Ω : Type*} {K : ℕ} (z0 : Fin K) (φ : Fin K → Ω → ℝ)
    (z : Fin K → ℝ) (ξ_m : Ω) :
    nodeFilterWeight z0 φ z ξ_m =
      if pceEval φ z ξ_m < 0 then (-pceEval φ z ξ_m) / (z z0 - pceEval φ z ξ_m) else 0 := by
  unfold nodeFilterWeight; rfl

/-- Minimal nonnegativity filtering parameter $\mu'$ (`\eqref{eq:filtering}`, line 576) over
quadrature nodes `ξ : Fin M → Ω`. -/
def minNonnegFilterWeight {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (z : Fin K → ℝ) (ξ : Fin M → Ω) : ℝ :=
  ↑(Finset.univ.sup fun m : Fin M ↦ Real.toNNReal (nodeFilterWeight z0 φ z (ξ m)))

/-- Unfolded definition of `minNonnegFilterWeight`. -/
theorem minNonnegFilterWeight_def {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (z : Fin K → ℝ) (ξ : Fin M → Ω) :
    minNonnegFilterWeight φ z0 z ξ =
      ↑(Finset.univ.sup fun m : Fin M ↦ Real.toNNReal (nodeFilterWeight z0 φ z (ξ m))) := by
  unfold minNonnegFilterWeight; rfl

/-- Nonnegativity `0 ≤ minNonnegFilterWeight`. -/
theorem minNonnegFilterWeight_nonneg {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (z : Fin K → ℝ) (ξ : Fin M → Ω) : 0 ≤ minNonnegFilterWeight φ z0 z ξ := by
  rw [minNonnegFilterWeight_def]; exact NNReal.coe_nonneg _

/-- Whenever the first moment `z z0` is positive, `minNonnegFilterWeight < 1`. -/
theorem minNonnegFilterWeight_lt_one {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    {z : Fin K → ℝ} (hz : 0 < z z0) (ξ : Fin M → Ω) :
    minNonnegFilterWeight φ z0 z ξ < 1 := by
  rw [minNonnegFilterWeight_def]
  have h1 : (0 : NNReal) < 1 := zero_lt_one
  exact_mod_cast (Finset.sup_lt_iff h1).mpr fun m _ ↦ by
    have hnonneg : 0 ≤ nodeFilterWeight z0 φ z (ξ m) := by
      rw [nodeFilterWeight_def]; split_ifs with hp
      · exact div_nonneg (by linarith) (by linarith)
      · exact le_rfl
    rw [Real.toNNReal_lt_iff_lt_coe hnonneg, nodeFilterWeight_def, NNReal.coe_one]
    split_ifs with hp
    · rw [div_lt_one (by linarith)]; linarith
    · exact zero_lt_one

/-- Each node's required weight is bounded above by `minNonnegFilterWeight`. -/
theorem nodeFilterWeight_le_minNonnegFilterWeight {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ)
    (z0 : Fin K) (z : Fin K → ℝ) (ξ : Fin M → Ω) (m : Fin M) :
    nodeFilterWeight z0 φ z (ξ m) ≤ minNonnegFilterWeight φ z0 z ξ := by
  rw [minNonnegFilterWeight_def]
  exact (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun j : Fin M ↦ Real.toNNReal (nodeFilterWeight z0 φ z (ξ j)))
        (Finset.mem_univ m)))

/-- Monotonicity of nodal values in the filtering parameter `μ ∈ [0, 1]` when `0 < z z0`. -/
theorem pceEval_filterCoeff_mono {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) {z : Fin K → ℝ} (hz : 0 < z z0) {μ₁ μ₂ : ℝ}
    (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ 1) (ξ : Ω)
    (hnonneg : 0 ≤ pceEval φ (filterCoeff z0 μ₁ z) ξ) :
    0 ≤ pceEval φ (filterCoeff z0 μ₂ z) ξ := by
  rw [pceEval_filterCoeff φ hz0] at hnonneg ⊢
  by_cases hp : pceEval φ z ξ ≤ z z0
  · nlinarith
  · push Not at hp
    nlinarith

/-- Strict positivity for any `μ ∈ (μ₁, 1]` once `μ₁` achieves nonnegativity at `ξ`. -/
theorem pceEval_filterCoeff_pos_of_gt {Ω : Type*} {K : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) {z : Fin K → ℝ} (hz : 0 < z z0) {μ₁ μ : ℝ}
    (hμ₁ : μ₁ < μ) (hμ₂ : μ ≤ 1) (ξ : Ω)
    (hnonneg : 0 ≤ pceEval φ (filterCoeff z0 μ₁ z) ξ) :
    0 < pceEval φ (filterCoeff z0 μ z) ξ := by
  rw [pceEval_filterCoeff φ hz0] at hnonneg ⊢
  by_cases hp : pceEval φ z ξ < z z0
  · nlinarith
  · push Not at hp
    nlinarith

/-- The minimal parameter `μ' = minNonnegFilterWeight` makes the filtered polynomial
nonnegative at every quadrature node `\eqref{eq:filtering}`. -/
theorem pceEval_filterCoeff_minNonneg {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) {z : Fin K → ℝ} (hz : 0 < z z0) (ξ : Fin M → Ω) (m : Fin M) :
    0 ≤ pceEval φ (filterCoeff z0 (minNonnegFilterWeight φ z0 z ξ) z) (ξ m) := by
  rw [pceEval_filterCoeff φ hz0]
  set μ' := minNonnegFilterWeight φ z0 z ξ
  have hμ'_nonneg : 0 ≤ μ' := minNonnegFilterWeight_nonneg φ z0 z ξ
  have hμ'_le : μ' ≤ 1 := (minNonnegFilterWeight_lt_one φ hz ξ).le
  by_cases hp : pceEval φ z (ξ m) < 0
  · have hnode : (-pceEval φ z (ξ m)) / (z z0 - pceEval φ z (ξ m)) ≤ μ' := by
      simpa [nodeFilterWeight_def, hp] using nodeFilterWeight_le_minNonnegFilterWeight φ z0 z ξ m
    have hden : 0 < z z0 - pceEval φ z (ξ m) := by linarith
    have hmul := (div_le_iff₀ hden).mp hnode
    linarith
  · push Not at hp
    nlinarith

/-- Minimality of `minNonnegFilterWeight`: any `μ ≥ 0` ensuring nodal nonnegativity
satisfies `minNonnegFilterWeight ≤ μ`. -/
theorem minNonnegFilterWeight_le_of_nonneg {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) {z : Fin K → ℝ} (hz : 0 < z z0) (ξ : Fin M → Ω) {μ : ℝ}
    (hμ_nonneg : 0 ≤ μ)
    (hnonneg : ∀ m : Fin M, 0 ≤ pceEval φ (filterCoeff z0 μ z) (ξ m)) :
    minNonnegFilterWeight φ z0 z ξ ≤ μ := by
  rw [minNonnegFilterWeight_def, ← Real.coe_toNNReal μ hμ_nonneg]
  exact_mod_cast (Finset.sup_le fun m _ ↦ Real.toNNReal_le_iff_le_coe.mpr (by
    rw [nodeFilterWeight_def, Real.coe_toNNReal μ hμ_nonneg]
    split_ifs with hp
    · have hm := hnonneg m
      rw [pceEval_filterCoeff φ hz0] at hm
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · exact hμ_nonneg))

/-- Strict nodal positivity `\eqref{eq:filterPCE}`: for `μ = min (μ' + δ) 1` with `0 < δ` and
`0 < z z0`, `0 < pceEval φ (filterCoeff z0 μ z) (ξ m)` at every quadrature node `ξ m`. -/
theorem pceEval_filterCoeff_pos {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) {z : Fin K → ℝ} (hz : 0 < z z0) (ξ : Fin M → Ω) {δ : ℝ}
    (hδ : 0 < δ) (m : Fin M) :
    0 < pceEval φ (filterCoeff z0 (min (minNonnegFilterWeight φ z0 z ξ + δ) 1) z) (ξ m) := by
  set μ' := minNonnegFilterWeight φ z0 z ξ
  have hμ'_lt : μ' < 1 := minNonnegFilterWeight_lt_one φ hz ξ
  exact pceEval_filterCoeff_pos_of_gt φ hz0 hz
    (lt_min (by linarith) hμ'_lt) (min_le_right _ _) (ξ m)
    (pceEval_filterCoeff_minNonneg φ hz0 hz ξ m)

/-- Literal common cell filtering parameter printed on line 586 of `Dai_Epshteyn_Narayan_2D.tex`:
takes the **smallest** (`min`) of the four edge filtering parameters
$\min\{\mu_W, \mu_E, \mu_N, \mu_S\}$. -/
def paperMinFilterParam {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (hW hE hN hS : Fin K → ℝ) (ξ : Fin M → Ω) (δ : ℝ) : ℝ :=
  min
    (min (min (minNonnegFilterWeight φ z0 hW ξ + δ) 1)
         (min (minNonnegFilterWeight φ z0 hE ξ + δ) 1))
    (min (min (minNonnegFilterWeight φ z0 hN ξ + δ) 1)
         (min (minNonnegFilterWeight φ z0 hS ξ + δ) 1))

/-- Unfolded definition of `paperMinFilterParam`. -/
theorem paperMinFilterParam_def {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (hW hE hN hS : Fin K → ℝ) (ξ : Fin M → Ω) (δ : ℝ) :
    paperMinFilterParam φ z0 hW hE hN hS ξ δ =
      min (min (min (minNonnegFilterWeight φ z0 hW ξ + δ) 1)
               (min (minNonnegFilterWeight φ z0 hE ξ + δ) 1))
          (min (min (minNonnegFilterWeight φ z0 hN ξ + δ) 1)
               (min (minNonnegFilterWeight φ z0 hS ξ + δ) 1)) := by
  unfold paperMinFilterParam; rfl

/-- Repaired common cell filtering parameter $\mu^n_{i,j}$ (`\eqref{eq:filterh}`, lines 586–592)
across the four reconstructed edge heights `hW, hE, hN, hS`: takes the smallest common filter
parameter ensuring positivity on all four edges simultaneously (`max` of the four minimal weights,
rather than the literal `min` printed on line 586). -/
def cellCommonFilterParam {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (hW hE hN hS : Fin K → ℝ) (ξ : Fin M → Ω) (δ : ℝ) : ℝ :=
  let μ' := max
    (max (minNonnegFilterWeight φ z0 hW ξ) (minNonnegFilterWeight φ z0 hE ξ))
    (max (minNonnegFilterWeight φ z0 hN ξ) (minNonnegFilterWeight φ z0 hS ξ))
  min (μ' + δ) 1

/-- Unfolded definition of `cellCommonFilterParam`. -/
theorem cellCommonFilterParam_def {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) (z0 : Fin K)
    (hW hE hN hS : Fin K → ℝ) (ξ : Fin M → Ω) (δ : ℝ) :
    cellCommonFilterParam φ z0 hW hE hN hS ξ δ =
      min (max (max (minNonnegFilterWeight φ z0 hW ξ) (minNonnegFilterWeight φ z0 hE ξ))
        (max (minNonnegFilterWeight φ z0 hN ξ) (minNonnegFilterWeight φ z0 hS ξ)) + δ) 1 := by
  unfold cellCommonFilterParam; rfl

/-- Simultaneous 4-edge cell filter `\eqref{eq:filterh}` with common parameter `μ`. -/
def filterCellEdges {K : ℕ} (z0 : Fin K) (μ : ℝ) (hW hE hN hS : Fin K → ℝ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) :=
  (filterCoeff z0 μ hW, filterCoeff z0 μ hE, filterCoeff z0 μ hN, filterCoeff z0 μ hS)

/-- Unfolded definition of `filterCellEdges`. -/
theorem filterCellEdges_def {K : ℕ} (z0 : Fin K) (μ : ℝ) (hW hE hN hS : Fin K → ℝ) :
    filterCellEdges z0 μ hW hE hN hS =
      (filterCoeff z0 μ hW, filterCoeff z0 μ hE, filterCoeff z0 μ hN, filterCoeff z0 μ hS) := by
  unfold filterCellEdges; rfl

/-- Counterexample refuting the literal "smallest" (`min`) edge filtering parameter rule on line
586 of `Dai_Epshteyn_Narayan_2D.tex`: on the $K = 2$, $M = 2$ Gauss–Legendre basis with
positive first moments `hW = ![1, 0]`, `hE = ![1, 2]`, `hN = hS = ![1, 0]`, and `δ = 1e-10`,
`paperMinFilterParam` equals `δ`, leaving the filtered east edge `(filterCellEdges ...).2.1`
strictly negative at the first Gauss–Legendre node `ξ 0 = -1 / √3`. -/
theorem paperMinFilterParam_not_pos_counterexample :
    let φ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun k ζ ↦ (univariateJacobiBasis 0 0 2 k).eval ζ
    let ξ : Fin 2 → Fin 1 → ℝ := gaussJacobiProbNode 0 0 2
    let hW : Fin 2 → ℝ := ![1, 0]
    let hE : Fin 2 → ℝ := ![1, 2]
    let δ : ℝ := 1e-10
    let μ_paper := paperMinFilterParam φ 0 hW hE hW hW ξ δ
    let edges := filterCellEdges 0 μ_paper hW hE hW hW
    0 < hW 0 ∧ 0 < hE 0 ∧ μ_paper = δ ∧ pceEval φ edges.2.1 (ξ 0) < 0 := by
  intro φ ξ hW hE δ μ_paper edges
  have hψ := isPcePolyBasis_univariateJacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
    (K := 2) (by norm_num)
  have hbasis := hψ.eval_isPceBasis
  have hφ0 : ∀ x, φ 0 x = 1 := hbasis.phi_zero
  have hW_pos : ∀ m : Fin 2, 0 ≤ pceEval φ hW (ξ m) := fun m ↦ by
    simp [pceEval_def, hW, hφ0 (ξ m)]
  have hwW : minNonnegFilterWeight φ 0 hW ξ = 0 :=
    le_antisymm (minNonnegFilterWeight_le_of_nonneg φ hφ0 (by simp [hW]) ξ le_rfl
      fun m ↦ by simpa using hW_pos m) (minNonnegFilterWeight_nonneg φ 0 hW ξ)
  have hμ_eq : μ_paper = δ := by
    simp only [μ_paper, paperMinFilterParam_def, hwW, zero_add]
    have hδ1 : δ ≤ 1 := by norm_num [δ]
    have hE_ge : δ ≤ min (minNonnegFilterWeight φ 0 hE ξ + δ) 1 :=
      le_min (by linarith [minNonnegFilterWeight_nonneg φ 0 hE ξ]) hδ1
    simp [min_eq_left hδ1, min_eq_left hE_ge]
  have hz0 : Polynomial.jacobiZero 0 0 2 0 < 0 ∧ Polynomial.jacobiZero 0 0 2 0 ^ 2 = 1 / 3 := by
    have hroot : (Polynomial.jacobiPoly ℝ 0 0 2).eval (Polynomial.jacobiZero 0 0 2 0) = 0 :=
      Polynomial.eval_jacobiZero (by norm_num) (by norm_num) 2 0
    have hsym := Polynomial.jacobiZero_eq_neg_jacobiZero_rev (α := 0) (β := 0)
      (by norm_num) (by norm_num) 2 0
    have hlt1 : Polynomial.jacobiZero 0 0 2 0 < Polynomial.jacobiZero 0 0 2 1 :=
      Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) 2 (by decide)
    have hneg0 : Polynomial.jacobiZero 0 0 2 0 < 0 := by
      rw [show (0 : Fin 2).rev = 1 from rfl] at hsym; linarith
    have hpoly2 : (Polynomial.jacobiPoly ℝ 0 0 2).eval (Polynomial.jacobiZero 0 0 2 0) =
        (3 / 2 : ℝ) * Polynomial.jacobiZero 0 0 2 0 ^ 2 - 1 / 2 := by
      rw [Polynomial.jacobiPoly_def]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.reduceSub, pow_zero, pow_one, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Ring.choose_natCast]
      norm_num; ring
    exact ⟨hneg0, by linarith⟩
  have hφ1_eval : φ 1 (ξ 0) = Real.sqrt 3 * Polynomial.jacobiZero 0 0 2 0 := by
    change (univariateJacobiBasis 0 0 2 1).eval (gaussJacobiProbNode 0 0 2 0) = _
    rw [eval_univariateJacobiBasis, orthoJacobiPoly_def]
    simp only [gaussJacobiProbNode_def, Fin.val_one, Polynomial.jacobiNormSq_zero_zero,
      Polynomial.jacobiPoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X]
    norm_num
  have hE_neg : pceEval φ hE (ξ 0) < -1 / 2 := by
    have hprod_sq : (Real.sqrt 3 * Polynomial.jacobiZero 0 0 2 0) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hz0.2]; norm_num
    have hprod_neg : Real.sqrt 3 * Polynomial.jacobiZero 0 0 2 0 < 0 :=
      mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) hz0.1
    have hprod : Real.sqrt 3 * Polynomial.jacobiZero 0 0 2 0 = -1 := by nlinarith
    rw [pceEval_def, Fin.sum_univ_two]
    simp only [hE, Matrix.cons_val_zero, Matrix.cons_val_one, hφ0 (ξ 0), hφ1_eval]
    linarith
  refine ⟨by norm_num [hW], by norm_num [hE], hμ_eq, ?_⟩
  rw [show edges.2.1 = filterCoeff 0 μ_paper hE from rfl, pceEval_filterCoeff φ hφ0, hμ_eq]
  have hδ_val : δ = 1e-10 := rfl
  simp only [hE, Matrix.cons_val_zero, hδ_val] at hE_neg ⊢
  nlinarith

/-- Recomputed cell average $\overline{\mathsf{h}}^n_{i,j}$ `\eqref{eq:filterhavg}`. -/
def recomputeFilteredCellAvg {K : ℕ} (hWf hEf hNf hSf : Fin K → ℝ) : Fin K → ℝ :=
  (1 / 4 : ℝ) • (hWf + hEf + hNf + hSf)

/-- Unfolded definition of `recomputeFilteredCellAvg`. -/
theorem recomputeFilteredCellAvg_def {K : ℕ} (hWf hEf hNf hSf : Fin K → ℝ) :
    recomputeFilteredCellAvg hWf hEf hNf hSf = (1 / 4 : ℝ) • (hWf + hEf + hNf + hSf) := by
  unfold recomputeFilteredCellAvg; rfl

/-- With `μ = cellCommonFilterParam ... δ` (`0 < δ`), all four filtered edge heights in
`filterCellEdges` are strictly positive at every quadrature node whenever their first moments
are positive. -/
theorem filterCellEdges_pos {Ω : Type*} {K M : ℕ} (φ : Fin K → Ω → ℝ) {z0 : Fin K}
    (hz0 : ∀ ξ, φ z0 ξ = 1) {hW hE hN hS : Fin K → ℝ}
    (hhW : 0 < hW z0) (hhE : 0 < hE z0) (hhN : 0 < hN z0) (hhS : 0 < hS z0)
    (ξ : Fin M → Ω) {δ : ℝ} (hδ : 0 < δ) (m : Fin M) :
    let μ := cellCommonFilterParam φ z0 hW hE hN hS ξ δ
    let edges := filterCellEdges z0 μ hW hE hN hS
    0 < pceEval φ edges.1 (ξ m) ∧ 0 < pceEval φ edges.2.1 (ξ m) ∧
      0 < pceEval φ edges.2.2.1 (ξ m) ∧ 0 < pceEval φ edges.2.2.2 (ξ m) := by
  intro μ edges
  set μW := minNonnegFilterWeight φ z0 hW ξ
  set μE := minNonnegFilterWeight φ z0 hE ξ
  set μN := minNonnegFilterWeight φ z0 hN ξ
  set μS := minNonnegFilterWeight φ z0 hS ξ
  have hμ_le : μ ≤ 1 := min_le_right _ _
  have hW_pos : 0 < pceEval φ (filterCoeff z0 μ hW) (ξ m) :=
    pceEval_filterCoeff_pos_of_gt φ hz0 hhW
      (lt_min (by linarith [le_max_left μW μE, le_max_left (max μW μE) (max μN μS)])
        (minNonnegFilterWeight_lt_one φ hhW ξ))
      hμ_le (ξ m) (pceEval_filterCoeff_minNonneg φ hz0 hhW ξ m)
  have hE_pos : 0 < pceEval φ (filterCoeff z0 μ hE) (ξ m) :=
    pceEval_filterCoeff_pos_of_gt φ hz0 hhE
      (lt_min (by linarith [le_max_right μW μE, le_max_left (max μW μE) (max μN μS)])
        (minNonnegFilterWeight_lt_one φ hhE ξ))
      hμ_le (ξ m) (pceEval_filterCoeff_minNonneg φ hz0 hhE ξ m)
  have hN_pos : 0 < pceEval φ (filterCoeff z0 μ hN) (ξ m) :=
    pceEval_filterCoeff_pos_of_gt φ hz0 hhN
      (lt_min (by linarith [le_max_left μN μS, le_max_right (max μW μE) (max μN μS)])
        (minNonnegFilterWeight_lt_one φ hhN ξ))
      hμ_le (ξ m) (pceEval_filterCoeff_minNonneg φ hz0 hhN ξ m)
  have hS_pos : 0 < pceEval φ (filterCoeff z0 μ hS) (ξ m) :=
    pceEval_filterCoeff_pos_of_gt φ hz0 hhS
      (lt_min (by linarith [le_max_right μN μS, le_max_right (max μW μE) (max μN μS)])
        (minNonnegFilterWeight_lt_one φ hhS ξ))
      hμ_le (ξ m) (pceEval_filterCoeff_minNonneg φ hz0 hhS ξ m)
  exact ⟨hW_pos, hE_pos, hN_pos, hS_pos⟩

/-- Recomputing the cell average `\eqref{eq:filterhavg}` after 4-edge filtering equals applying
`filterCoeff z0 μ` to the original 4-edge average. -/
theorem recomputeFilteredCellAvg_eq_filterCoeff {K : ℕ} (z0 : Fin K) (μ : ℝ)
    (hW hE hN hS : Fin K → ℝ) :
    recomputeFilteredCellAvg (filterCoeff z0 μ hW) (filterCoeff z0 μ hE)
      (filterCoeff z0 μ hN) (filterCoeff z0 μ hS) =
      filterCoeff z0 μ ((1 / 4 : ℝ) • (hW + hE + hN + hS)) := by
  ext k
  by_cases hk : k = z0
  · subst hk; simp [recomputeFilteredCellAvg_def]; ring
  · simp only [recomputeFilteredCellAvg_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      filterCoeff_of_ne hk]
    ring

/-- The mean (first-moment) water height of the cell average is conserved identically by
`\eqref{eq:filterh}`–`\eqref{eq:filterhavg}` for every `μ : ℝ`. -/
theorem recomputeFilteredCellAvg_zeroIdx {K : ℕ} (z0 : Fin K) (μ : ℝ)
    (hW hE hN hS : Fin K → ℝ) :
    recomputeFilteredCellAvg (filterCoeff z0 μ hW) (filterCoeff z0 μ hE)
      (filterCoeff z0 μ hN) (filterCoeff z0 μ hS) z0 =
      ((1 / 4 : ℝ) • (hW + hE + hN + hS)) z0 := by
  rw [recomputeFilteredCellAvg_eq_filterCoeff, filterCoeff_self]

/-- Literal south-edge correction printed on lines 610–612 of `Dai_Epshteyn_Narayan_2D.tex`:
when `(h^S)_0 ≤ 0`, it sets `h^N := 0` and then `h^N := 2 • hbar`, leaving `h^S` unchanged. -/
def paperSouthCorrection {K : ℕ} (z0 : Fin K) (hbar hW hE hN hS : Fin K → ℝ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) :=
  if hS z0 ≤ 0 then (hW, hE, (2 : ℝ) • hbar, hS) else (hW, hE, hN, hS)

/-- Unfolded definition of `paperSouthCorrection`. -/
theorem paperSouthCorrection_def {K : ℕ} (z0 : Fin K) (hbar hW hE hN hS : Fin K → ℝ) :
    paperSouthCorrection z0 hbar hW hE hN hS =
      if hS z0 ≤ 0 then (hW, hE, (2 : ℝ) • hbar, hS) else (hW, hE, hN, hS) := by
  unfold paperSouthCorrection; rfl

/-- Repaired symmetric south-edge correction for `(h^S)_0 ≤ 0`: sets `h^S := 0` and
`h^N := 2 • hbar`, mirroring the W/E/N rules on lines 601–609. -/
def repairedSouthCorrection {K : ℕ} (z0 : Fin K) (hbar hW hE hN hS : Fin K → ℝ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) :=
  if hS z0 ≤ 0 then (hW, hE, (2 : ℝ) • hbar, 0) else (hW, hE, hN, hS)

/-- Unfolded definition of `repairedSouthCorrection`. -/
theorem repairedSouthCorrection_def {K : ℕ} (z0 : Fin K) (hbar hW hE hN hS : Fin K → ℝ) :
    repairedSouthCorrection z0 hbar hW hE hN hS =
      if hS z0 ≤ 0 then (hW, hE, (2 : ℝ) • hbar, 0) else (hW, hE, hN, hS) := by
  unfold repairedSouthCorrection; rfl

/-- Counterexample demonstrating the erratum on lines 610–612: `paperSouthCorrection` breaks
cell-average consistency `(1 / 4) • (hW' + hE' + hN' + hS') = hbar` and leaves `hS' 0 ≤ 0`. -/
theorem paperSouthCorrection_inconsistent_counterexample :
    let hbar : Fin 1 → ℝ := ![1]
    let hW : Fin 1 → ℝ := ![1]
    let hE : Fin 1 → ℝ := ![1]
    let hN : Fin 1 → ℝ := ![3]
    let hS : Fin 1 → ℝ := ![-1]
    let out := paperSouthCorrection (0 : Fin 1) hbar hW hE hN hS
    (1 / 4 : ℝ) • (hW + hE + hN + hS) = hbar ∧
      (1 / 2 : ℝ) • (hW + hE) = hbar ∧
      (1 / 4 : ℝ) • (out.1 + out.2.1 + out.2.2.1 + out.2.2.2) ≠ hbar ∧
      out.2.2.2 0 ≤ 0 := by
  intro hbar hW hE hN hS out
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i; norm_num [hbar, hW, hE, hN, hS]
  · ext i; fin_cases i; norm_num [hbar, hW, hE]
  · intro heq
    have h0 := congrFun heq 0
    simp only [out, paperSouthCorrection_def, hS, Matrix.cons_val_zero, Left.neg_nonpos_iff,
      zero_le_one, ↓reduceIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hbar, hW, hE] at h0
    norm_num at h0
  · simp [out, paperSouthCorrection_def, hS]

/-- Cell-average consistency and nonnegativity of `repairedSouthCorrection` whenever
`(1 / 2) • (hW + hE) = hbar` and `(1 / 4) • (hW + hE + hN + hS) = hbar`. -/
theorem repairedSouthCorrection_consistent {K : ℕ} (z0 : Fin K)
    {hbar hW hE hN hS : Fin K → ℝ}
    (havg : (1 / 4 : ℝ) • (hW + hE + hN + hS) = hbar)
    (hWE : (1 / 2 : ℝ) • (hW + hE) = hbar) :
    let out := repairedSouthCorrection z0 hbar hW hE hN hS
    (1 / 4 : ℝ) • (out.1 + out.2.1 + out.2.2.1 + out.2.2.2) = hbar ∧
      (0 < hS z0 ∨ (out.2.2.2 = 0 ∧ out.2.2.1 = (2 : ℝ) • hbar)) := by
  intro out
  dsimp only [out]
  rw [repairedSouthCorrection_def]
  split_ifs with hS0
  · refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    ext k
    have hWEk := congrFun hWE k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_zero] at hWEk ⊢
    linarith
  · exact ⟨havg, Or.inl (lt_of_not_ge hS0)⟩

/-- Complete repaired 4-edge nonpositive first-moment correction (applying the W/E pair and the
repaired N/S pair sequentially). -/
def repairedFirstMomentCorrection {K : ℕ} (z0 : Fin K) (hbar hW hE hN hS : Fin K → ℝ) :
    (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) × (Fin K → ℝ) :=
  let (hW₁, hE₁) :=
    if hW z0 ≤ 0 then ((0 : Fin K → ℝ), (2 : ℝ) • hbar)
    else if hE z0 ≤ 0 then ((2 : ℝ) • hbar, (0 : Fin K → ℝ))
    else (hW, hE)
  let (hN₁, hS₁) :=
    if hN z0 ≤ 0 then ((0 : Fin K → ℝ), (2 : ℝ) • hbar)
    else if hS z0 ≤ 0 then ((2 : ℝ) • hbar, (0 : Fin K → ℝ))
    else (hN, hS)
  (hW₁, hE₁, hN₁, hS₁)

/-- Unfolded definition of `repairedFirstMomentCorrection`. -/
theorem repairedFirstMomentCorrection_def {K : ℕ} (z0 : Fin K)
    (hbar hW hE hN hS : Fin K → ℝ) :
    repairedFirstMomentCorrection z0 hbar hW hE hN hS =
      (let (hW₁, hE₁) :=
        if hW z0 ≤ 0 then ((0 : Fin K → ℝ), (2 : ℝ) • hbar)
        else if hE z0 ≤ 0 then ((2 : ℝ) • hbar, (0 : Fin K → ℝ))
        else (hW, hE)
      let (hN₁, hS₁) :=
        if hN z0 ≤ 0 then ((0 : Fin K → ℝ), (2 : ℝ) • hbar)
        else if hS z0 ≤ 0 then ((2 : ℝ) • hbar, (0 : Fin K → ℝ))
        else (hN, hS)
      (hW₁, hE₁, hN₁, hS₁)) := by
  unfold repairedFirstMomentCorrection; rfl

/-- `repairedFirstMomentCorrection` preserves the cell average identically and guarantees
nonnegative first moments on all four edges whenever `0 ≤ hbar z0` and the W/E and N/S pairs
average to `hbar`. -/
theorem repairedFirstMomentCorrection_consistent {K : ℕ} (z0 : Fin K)
    {hbar hW hE hN hS : Fin K → ℝ} (hhbar : 0 ≤ hbar z0)
    (hWE : (1 / 2 : ℝ) • (hW + hE) = hbar)
    (hNS : (1 / 2 : ℝ) • (hN + hS) = hbar) :
    let out := repairedFirstMomentCorrection z0 hbar hW hE hN hS
    (1 / 4 : ℝ) • (out.1 + out.2.1 + out.2.2.1 + out.2.2.2) = hbar ∧
      0 ≤ out.1 z0 ∧ 0 ≤ out.2.1 z0 ∧ 0 ≤ out.2.2.1 z0 ∧ 0 ≤ out.2.2.2 z0 := by
  intro out
  dsimp only [out]
  rw [repairedFirstMomentCorrection_def]
  have hpairWE :
      (let p := if hW z0 ≤ 0 then ((0 : Fin K → ℝ), (2 : ℝ) • hbar)
        else if hE z0 ≤ 0 then ((2 : ℝ) • hbar, (0 : Fin K → ℝ))
        else (hW, hE)
      (1 / 2 : ℝ) • (p.1 + p.2) = hbar ∧ 0 ≤ p.1 z0 ∧ 0 ≤ p.2 z0) := by
    split_ifs with hW0 hE0
    · refine ⟨?_, le_rfl, ?_⟩
      · ext k; simp [two_smul]; ring
      · simp [mul_nonneg zero_le_two hhbar]
    · refine ⟨?_, ?_, le_rfl⟩
      · ext k; simp [two_smul]; ring
      · simp [mul_nonneg zero_le_two hhbar]
    · exact ⟨hWE, (lt_of_not_ge hW0).le, (lt_of_not_ge hE0).le⟩
  have hpairNS :
      (let p := if hN z0 ≤ 0 then ((0 : Fin K → ℝ), (2 : ℝ) • hbar)
        else if hS z0 ≤ 0 then ((2 : ℝ) • hbar, (0 : Fin K → ℝ))
        else (hN, hS)
      (1 / 2 : ℝ) • (p.1 + p.2) = hbar ∧ 0 ≤ p.1 z0 ∧ 0 ≤ p.2 z0) := by
    split_ifs with hN0 hS0
    · refine ⟨?_, le_rfl, ?_⟩
      · ext k; simp [two_smul]; ring
      · simp [mul_nonneg zero_le_two hhbar]
    · refine ⟨?_, ?_, le_rfl⟩
      · ext k; simp [two_smul]; ring
      · simp [mul_nonneg zero_le_two hhbar]
    · exact ⟨hNS, (lt_of_not_ge hN0).le, (lt_of_not_ge hS0).le⟩
  refine ⟨?_, hpairWE.2.1, hpairWE.2.2, hpairNS.2.1, hpairNS.2.2⟩
  ext k
  have hk1 := congrFun hpairWE.1 k
  have hk2 := congrFun hpairNS.1 k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk1 hk2 ⊢
  linarith

end HyperbolicityFiltering

noncomputable section VelocityDesingularization

/-- Desingularized scalar reciprocal
$\sigma^{\mathrm{co}} = \frac{\sqrt{2}\,\sigma}{\sqrt{\sigma^4 + \max\{\sigma^4, \epsilon^4\}}}$
`\eqref{eq:invcorrected}`. -/
def desingSingularInv (ε σ : ℝ) : ℝ :=
  Real.sqrt 2 * σ / Real.sqrt (σ ^ 4 + max (σ ^ 4) (ε ^ 4))

/-- Unfolded definition of `desingSingularInv`. -/
theorem desingSingularInv_def (ε σ : ℝ) :
    desingSingularInv ε σ = Real.sqrt 2 * σ / Real.sqrt (σ ^ 4 + max (σ ^ 4) (ε ^ 4)) := by
  unfold desingSingularInv; rfl

/-- At $\sigma = 0$, `desingSingularInv ε 0 = 0`. -/
@[simp, grind =]
theorem desingSingularInv_zero (ε : ℝ) : desingSingularInv ε 0 = 0 := by
  simp [desingSingularInv_def]

/-- In the well-conditioned regime `0 < ε` and `ε ≤ σ`, `desingSingularInv ε σ = σ⁻¹`. -/
theorem desingSingularInv_eq_inv_of_ge {ε σ : ℝ} (hε : 0 < ε) (hσ : ε ≤ σ) :
    desingSingularInv ε σ = σ⁻¹ := by
  have hσ_pos : 0 < σ := hε.trans_le hσ
  have hpow : ε ^ 4 ≤ σ ^ 4 := pow_le_pow_left₀ hε.le hσ 4
  have hsum : σ ^ 4 + max (σ ^ 4) (ε ^ 4) = 2 * (σ ^ 2) ^ 2 := by
    rw [max_eq_left hpow]; ring
  rw [desingSingularInv_def, hsum, Real.sqrt_mul zero_le_two, Real.sqrt_sq (sq_nonneg σ)]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  field_simp [h2, hσ_ne]

/-- Uniform bound `|desingSingularInv ε σ| ≤ ε⁻¹` for all `σ : ℝ` whenever `0 < ε`. -/
theorem abs_desingSingularInv_le {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    |desingSingularInv ε σ| ≤ ε⁻¹ := by
  have hε4 : 0 < ε ^ 4 := pow_pos hε 4
  have hrad_pos : 0 < σ ^ 4 + max (σ ^ 4) (ε ^ 4) := by
    linarith [pow_nonneg (sq_nonneg σ) 2, le_max_right (σ ^ 4) (ε ^ 4),
      show (σ ^ 2) ^ 2 = σ ^ 4 by ring]
  have hD_pos : 0 < Real.sqrt (σ ^ 4 + max (σ ^ 4) (ε ^ 4)) := Real.sqrt_pos.mpr hrad_pos
  rw [desingSingularInv_def, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos hD_pos, div_le_iff₀ hD_pos, inv_mul_eq_div, le_div_iff₀ hε]
  have hsq_le : (Real.sqrt 2 * |σ| * ε) ^ 2 ≤
      (Real.sqrt (σ ^ 4 + max (σ ^ 4) (ε ^ 4))) ^ 2 := by
    rw [Real.sq_sqrt hrad_pos.le]
    have hlhs : (Real.sqrt 2 * |σ| * ε) ^ 2 = 2 * σ ^ 2 * ε ^ 2 := by
      calc (Real.sqrt 2 * |σ| * ε) ^ 2
          = Real.sqrt 2 ^ 2 * |σ| ^ 2 * ε ^ 2 := by ring
        _ = 2 * σ ^ 2 * ε ^ 2 := by rw [Real.sq_sqrt zero_le_two, sq_abs]
    rw [hlhs]
    have hmax : ε ^ 4 ≤ max (σ ^ 4) (ε ^ 4) := le_max_right _ _
    nlinarith [sq_nonneg (σ ^ 2 - ε ^ 2)]
  nlinarith [Real.sqrt_nonneg 2, abs_nonneg σ, hε.le, hD_pos.le]

/-- Spectral desingularized pseudo-inverse $Q \Sigma^{\mathrm{co}} Q^{\mathsf{T}}$ of
$\mathcal{P}(\widehat{h})$ (`\eqref{eq:invcorrected}`–`\eqref{eq:udesin}`). -/
def sgDesingInvMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (h : Fin K → ℝ) (ε : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  let hPh : (pceMulMatrix ρ φ h).IsHermitian := isSymm_pceMulMatrix ρ φ h
  let Q : Matrix (Fin K) (Fin K) ℝ := hPh.eigenvectorUnitary
  Q * Matrix.diagonal (fun k ↦ desingSingularInv ε (hPh.eigenvalues k)) * Qᵀ

/-- Unfolded definition of `sgDesingInvMatrix`. -/
theorem sgDesingInvMatrix_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (h : Fin K → ℝ) (ε : ℝ) :
    sgDesingInvMatrix ρ φ h ε =
      let hPh : (pceMulMatrix ρ φ h).IsHermitian := isSymm_pceMulMatrix ρ φ h
      let Q : Matrix (Fin K) (Fin K) ℝ := hPh.eigenvectorUnitary
      Q * Matrix.diagonal (fun k ↦ desingSingularInv ε (hPh.eigenvalues k)) * Qᵀ := by
  unfold sgDesingInvMatrix; rfl

/-- Symmetry of `sgDesingInvMatrix`. -/
theorem isSymm_sgDesingInvMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (h : Fin K → ℝ) (ε : ℝ) :
    (sgDesingInvMatrix ρ φ h ε).IsSymm := by
  rw [sgDesingInvMatrix_def]
  dsimp only
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Desingularized $x$-velocity PCE vector `\eqref{eq:udesin}`. -/
def desingVelX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ :=
  sgDesingInvMatrix ρ φ (stateHeight U) ε *ᵥ stateQx U

/-- Unfolded definition of `desingVelX`. -/
theorem desingVelX_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) :
    desingVelX ρ φ ε U = sgDesingInvMatrix ρ φ (stateHeight U) ε *ᵥ stateQx U := by
  unfold desingVelX; rfl

/-- Desingularized $y$-velocity PCE vector `\eqref{eq:udesin}`. -/
def desingVelY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ :=
  sgDesingInvMatrix ρ φ (stateHeight U) ε *ᵥ stateQy U

/-- Unfolded definition of `desingVelY`. -/
theorem desingVelY_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) :
    desingVelY ρ φ ε U = sgDesingInvMatrix ρ φ (stateHeight U) ε *ᵥ stateQy U := by
  unfold desingVelY; rfl

/-- Recomputed consistent $x$-discharge PCE vector (line 631). -/
def desingQx {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ :=
  pceMulMatrix ρ φ (stateHeight U) *ᵥ desingVelX ρ φ ε U

/-- Unfolded definition of `desingQx`. -/
theorem desingQx_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) :
    desingQx ρ φ ε U = pceMulMatrix ρ φ (stateHeight U) *ᵥ desingVelX ρ φ ε U := by
  unfold desingQx; rfl

/-- Recomputed consistent $y$-discharge PCE vector (line 632). -/
def desingQy {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) : Fin K → ℝ :=
  pceMulMatrix ρ φ (stateHeight U) *ᵥ desingVelY ρ φ ε U

/-- Unfolded definition of `desingQy`. -/
theorem desingQy_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (ε : ℝ) (U : Fin 3 × Fin K → ℝ) :
    desingQy ρ φ ε U = pceMulMatrix ρ φ (stateHeight U) *ᵥ desingVelY ρ φ ε U := by
  unfold desingQy; rfl

private lemma eigenvectorUnitary_transpose_mul_self {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigenvectorUnitary_mul_transpose_self {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma isHermitian_spectral_decomp {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.id_comp, RCLike.ofReal_real_eq_id] using h

private lemma sgDesingInvMatrix_mul_pceMulMatrix {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (h : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε)
    (heig : ∀ k : Fin K, ε ≤ Matrix.IsHermitian.eigenvalues (isSymm_pceMulMatrix ρ φ h) k) :
    sgDesingInvMatrix ρ φ h ε * pceMulMatrix ρ φ h = 1 := by
  let hPh : (pceMulMatrix ρ φ h).IsHermitian := isSymm_pceMulMatrix ρ φ h
  let Q : Matrix (Fin K) (Fin K) ℝ := hPh.eigenvectorUnitary
  have hQ_orth : Qᵀ * Q = 1 := eigenvectorUnitary_transpose_mul_self hPh
  have hQ_orth' : Q * Qᵀ = 1 := eigenvectorUnitary_mul_transpose_self hPh
  have hPh_spec : pceMulMatrix ρ φ h = Q * Matrix.diagonal hPh.eigenvalues * Qᵀ :=
    isHermitian_spectral_decomp hPh
  have hdiag_eq : Matrix.diagonal (fun k ↦ desingSingularInv ε (hPh.eigenvalues k)) =
      Matrix.diagonal (fun k ↦ (hPh.eigenvalues k)⁻¹) := by
    congr 1; funext k; exact desingSingularInv_eq_inv_of_ge hε (heig k)
  rw [sgDesingInvMatrix_def]
  dsimp only
  change (Q * Matrix.diagonal (fun k ↦ desingSingularInv ε (hPh.eigenvalues k)) * Qᵀ) *
      pceMulMatrix ρ φ h = 1
  rw [hdiag_eq]
  conv_lhs => rhs; rw [hPh_spec]
  calc (Q * Matrix.diagonal (fun k ↦ (hPh.eigenvalues k)⁻¹) * Qᵀ) *
        (Q * Matrix.diagonal hPh.eigenvalues * Qᵀ)
      = Q * (Matrix.diagonal (fun k ↦ (hPh.eigenvalues k)⁻¹) *
          ((Qᵀ * Q) * Matrix.diagonal hPh.eigenvalues)) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal (fun k ↦ (hPh.eigenvalues k)⁻¹) *
          Matrix.diagonal hPh.eigenvalues) * Qᵀ := by rw [hQ_orth, Matrix.one_mul]
    _ = Q * 1 * Qᵀ := by
        congr 2; ext i j
        rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          have hne : hPh.eigenvalues i ≠ 0 := (hε.trans_le (heig i)).ne'
          simp [inv_mul_cancel₀ hne]
        · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hQ_orth']

/-- When `0 < ε` and all eigenvalues of $\mathcal{P}(\widehat{h})$ satisfy `ε ≤ σ_k`,
`sgDesingInvMatrix` equals the exact matrix inverse $(\mathcal{P}(\widehat{h}))^{-1}$. -/
theorem sgDesingInvMatrix_eq_inv_of_eigenvalues_ge {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) {K : ℕ} (φ : Fin K → Ω → ℝ) (h : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε)
    (heig : ∀ k : Fin K, ε ≤ Matrix.IsHermitian.eigenvalues (isSymm_pceMulMatrix ρ φ h) k) :
    sgDesingInvMatrix ρ φ h ε = (pceMulMatrix ρ φ h)⁻¹ :=
  (Matrix.inv_eq_left_inv (sgDesingInvMatrix_mul_pceMulMatrix ρ φ h hε heig)).symm

/-- In the well-conditioned regime `ε ≤ σ_k`, `desingVelX`, `desingVelY`, `desingQx`, and
`desingQy` reduce identically to `sgVelX`, `sgVelY`, `stateQx`, and `stateQy` (line 629). -/
theorem desing_eq_exact_of_eigenvalues_ge {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) {ε : ℝ} (hε : 0 < ε) {U : Fin 3 × Fin K → ℝ}
    (heig : ∀ k : Fin K,
      ε ≤ Matrix.IsHermitian.eigenvalues (isSymm_pceMulMatrix ρ φ (stateHeight U)) k) :
    desingVelX ρ φ ε U = sgVelX ρ φ U ∧
      desingVelY ρ φ ε U = sgVelY ρ φ U ∧
      desingQx ρ φ ε U = stateQx U ∧
      desingQy ρ φ ε U = stateQy U := by
  have hinv := sgDesingInvMatrix_eq_inv_of_eigenvalues_ge ρ φ (stateHeight U) hε heig
  have hleft := sgDesingInvMatrix_mul_pceMulMatrix ρ φ (stateHeight U) hε heig
  have hunit : IsUnit (pceMulMatrix ρ φ (stateHeight U)).det :=
    isUnit_iff_exists_inv'.mpr ⟨(sgDesingInvMatrix ρ φ (stateHeight U) ε).det, by
      rw [← Matrix.det_mul, hleft, Matrix.det_one]⟩
  have hu : desingVelX ρ φ ε U = sgVelX ρ φ U := by
    rw [desingVelX_def, hinv, sgVelX_def, pceDivCoeff_def]
  have hv : desingVelY ρ φ ε U = sgVelY ρ φ U := by
    rw [desingVelY_def, hinv, sgVelY_def, pceDivCoeff_def]
  refine ⟨hu, hv, ?_, ?_⟩
  · rw [desingQx_def, hu]; exact pceMulMatrix_mulVec_sgVelX ρ hunit
  · rw [desingQy_def, hv]; exact pceMulMatrix_mulVec_sgVelY ρ hunit

private lemma eigenvalues_pceMulMatrix_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (h : Fin 1 → ℝ) :
    Matrix.IsHermitian.eigenvalues (isSymm_pceMulMatrix ρ φ h) 0 = h 0 := by
  let hPh : (pceMulMatrix ρ φ h).IsHermitian := isSymm_pceMulMatrix ρ φ h
  change hPh.eigenvalues 0 = h 0
  have hnorm : (hPh.eigenvectorBasis 0).ofLp 0 * (hPh.eigenvectorBasis 0).ofLp 0 = 1 := by
    have hn : ‖hPh.eigenvectorBasis 0‖ ^ 2 = 1 := by
      rw [hPh.eigenvectorBasis.orthonormal.1 0, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, sq] at hn
    exact hn
  have hmul : pceMulMatrix ρ φ h *ᵥ ⇑(hPh.eigenvectorBasis 0) =
      h 0 • ⇑(hPh.eigenvectorBasis 0) := by
    generalize (⇑(hPh.eigenvectorBasis 0) : Fin 1 → ℝ) = v
    rw [pceMulMatrix_finOne hφ h, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hPh.eigenvalues_eq 0, hmul]
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, star_trivial, Pi.smul_apply, smul_eq_mul]
  calc (hPh.eigenvectorBasis 0).ofLp 0 * (h 0 * (hPh.eigenvectorBasis 0).ofLp 0)
      = h 0 * ((hPh.eigenvectorBasis 0).ofLp 0 * (hPh.eigenvectorBasis 0).ofLp 0) := by ring
    _ = h 0 * 1 := by rw [hnorm]
    _ = h 0 := mul_one _

/-- Deterministic $K = 1$ reduction of `sgDesingInvMatrix` to scalar multiplication by
`desingSingularInv ε (h 0)`. -/
theorem sgDesingInvMatrix_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (h : Fin 1 → ℝ) (ε : ℝ) :
    sgDesingInvMatrix ρ φ h ε =
      desingSingularInv ε (h 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let hPh : (pceMulMatrix ρ φ h).IsHermitian := isSymm_pceMulMatrix ρ φ h
  let Q : Matrix (Fin 1) (Fin 1) ℝ := hPh.eigenvectorUnitary
  have heig0 : hPh.eigenvalues 0 = h 0 := eigenvalues_pceMulMatrix_finOne hφ h
  have hdiag : Matrix.diagonal (fun k : Fin 1 ↦ desingSingularInv ε (hPh.eigenvalues k)) =
      desingSingularInv ε (h 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [heig0]
  rw [sgDesingInvMatrix_def]
  dsimp only
  change Q * Matrix.diagonal (fun k : Fin 1 ↦ desingSingularInv ε (hPh.eigenvalues k)) * Qᵀ =
    desingSingularInv ε (h 0) • 1
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    eigenvectorUnitary_mul_transpose_self hPh]

/-- Deterministic $K = 1$ reduction of `desingVelX` to Kurganov–Petrova (2007) velocity
desingularization $\frac{\sqrt{2}\,h_0\,q^x_0}{\sqrt{h_0^4 + \max\{h_0^4, \epsilon^4\}}}$. -/
theorem desingVelX_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (ε : ℝ) (U : Fin 3 × Fin 1 → ℝ) :
    desingVelX ρ φ ε U = fun _ ↦
      Real.sqrt 2 * stateHeight U 0 * stateQx U 0 /
        Real.sqrt (stateHeight U 0 ^ 4 + max (stateHeight U 0 ^ 4) (ε ^ 4)) := by
  ext k; fin_cases k
  rw [desingVelX_def, sgDesingInvMatrix_finOne hφ (stateHeight U) ε, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, desingSingularInv_def]
  change (Real.sqrt 2 * stateHeight U 0 /
      Real.sqrt (stateHeight U 0 ^ 4 + max (stateHeight U 0 ^ 4) (ε ^ 4))) *
    stateQx U 0 = _
  ring

/-- Deterministic $K = 1$ reduction of `desingVelY` to Kurganov–Petrova (2007) velocity
desingularization $\frac{\sqrt{2}\,h_0\,q^y_0}{\sqrt{h_0^4 + \max\{h_0^4, \epsilon^4\}}}$. -/
theorem desingVelY_finOne {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {φ : Fin 1 → Ω → ℝ} (hφ : IsPceBasis ρ φ) (ε : ℝ) (U : Fin 3 × Fin 1 → ℝ) :
    desingVelY ρ φ ε U = fun _ ↦
      Real.sqrt 2 * stateHeight U 0 * stateQy U 0 /
        Real.sqrt (stateHeight U 0 ^ 4 + max (stateHeight U 0 ^ 4) (ε ^ 4)) := by
  ext k; fin_cases k
  rw [desingVelY_def, sgDesingInvMatrix_finOne hφ (stateHeight U) ε, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, desingSingularInv_def]
  change (Real.sqrt 2 * stateHeight U 0 /
      Real.sqrt (stateHeight U 0 ^ 4 + max (stateHeight U 0 ^ 4) (ε ^ 4))) *
    stateQy U 0 = _
  ring

end VelocityDesingularization

end Papers.arxiv_2104_11268
