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

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Papers.arxiv_2104_11268.Hyperbolicity

/-!
# Well-Balanced Central-Upwind Scheme for the 2D Stochastic Galerkin Shallow Water System

Formalizes the spatial discretization and well-balanced flux/source reconstruction for the 2D
stochastic Galerkin (SG) shallow water equations (`Dai_Epshteyn_Narayan_2D.tex`, Section 4.1
`\label{sec:scheme}` and Section 4.2):

1. **Piecewise-linear MUSCL reconstruction on uniform 2D grids**:
   three-argument generalized minmod limiter `minmod3`, componentwise slopes `sgMinmodSlopeX` and
   `sgMinmodSlopeY`, interface reconstructions `reconstructE`, `reconstructW`, `reconstructN`,
   `reconstructS`, vanishing on constant states, and cell-average midpoint identities.
2. **Local propagation speeds and semi-discrete central-upwind scheme**
   (`\eqref{eq:pspeed}`, `\eqref{eq:semidiscretewsg}`, `\eqref{eq:x-flux}`, `\eqref{eq:y-flux}`):
   `cuSpeedXMinus`, `cuSpeedXPlus`, `cuSpeedYMinus`, `cuSpeedYPlus`, sign bounds, strict speed
   separation `a⁻ < a⁺` under positive-definite $\mathcal{P}(\widehat{h})$, central-upwind
   numerical fluxes `cuNumFluxX` and `cuNumFluxY`, interface consistency, and discrete conservation
   telescoping of `cuSemiDiscreteRhs`.
3. **Continuous piecewise bilinear bottom topography and well-balanced reconstruction**
   (`\eqref{eq:bcorners}`, `\eqref{eq:piecewisebottom}`, `\eqref{eq:hreconstruction}`):
   `bottomCornerVal` ($\frac{1}{2}(\liminf + \limsup)$) with continuous reduction
   `bottomCornerVal_eq_of_continuousAt`, `bilinearBottomInterp`, edge midpoints `bottomMidE`,
   `bottomMidW`, `bottomMidN`, `bottomMidS`, inter-cell continuity, exact double-integral cell
   average `bottomCellAvg` coinciding with the cell-center value, the repaired edge-consistent
   water-height reconstructions `heightReconW`, `heightReconE`, `heightReconS`, `heightReconN`,
   and a counterexample showing that the literal swapped `x`-formulas in
   `\eqref{eq:hreconstruction}` break interface consistency and well-balancing.
4. **Well-balanced source discretization and lake-at-rest preservation** (`\label{eq:wbproperty}`,
   `\eqref{eq:sgxflux}`, `\eqref{eq:sgyflux}`, `\eqref{eq:wbsemi}`):
   `wbSource`, lake-at-rest interface flux reductions `cuNumFluxX_lakeAtRest` and
   `cuNumFluxY_lakeAtRest`, exact discrete lake-at-rest equilibrium `wellBalanced_centralUpwind`,
   and a $K = 2$ Legendre witness with non-flat bilinear topography.

## Main declarations

- `Papers.arxiv_2104_11268.minmod3`, `sgMinmodSlopeX`, `sgMinmodSlopeY`,
  `reconstructE`, `reconstructW`, `reconstructN`, `reconstructS`.
- `Papers.arxiv_2104_11268.cuSpeedXMinus`, `cuSpeedXPlus`, `cuSpeedYMinus`, `cuSpeedYPlus`,
  `cuNumFluxX`, `cuNumFluxY`, `cuSemiDiscreteRhs`, `sum_Icc_cuSemiDiscreteRhs_zero_source`.
- `Papers.arxiv_2104_11268.bottomCornerVal`,
  `bottomCornerVal_eq_of_continuousAt`, `bilinearBottomInterp`, `bilinearBottomInterpOfFun`,
  `bilinearBottomInterpOfFun_eq_of_continuous`, `bottomCornerVal_step_discontinuity_witness`,
  `bottomMidE`, `bottomMidW`, `bottomMidN`, `bottomMidS`, `bottomCellAvg`, `paperHeightReconW`,
  `paperHeightReconE`, `heightReconW`, `heightReconE`, `heightReconS`, `heightReconN`,
  `paperHeightRecon_not_wellBalanced_counterexample`.
- `Papers.arxiv_2104_11268.wbSource`, `cuNumFluxX_lakeAtRest`, `cuNumFluxY_lakeAtRest`,
  `wellBalanced_centralUpwind`, `wellBalanced_centralUpwind_of_posDef`,
  `wellBalanced_legendre_two_witness`.

## Source correspondence

- `Dai_Epshteyn_Narayan_2D.tex` (Section 4.1–4.2): `\label{sec:scheme}`, `\label{eq:wbsemi}`.

## Formalization Notes

- In `\eqref{eq:hreconstruction}`, the paper defines
  $\boldsymbol{h}^W_{i,j} \coloneqq \boldsymbol{\eta}^W_{i,j} - \boldsymbol{B}_{i+1/2,j}$ and
  $\boldsymbol{h}^E_{i,j} \coloneqq \boldsymbol{\eta}^E_{i,j} - \boldsymbol{B}_{i-1/2,j}$, swapping
  the west edge $(x_{i-1/2}, y_j)$ and east edge $(x_{i+1/2}, y_j)$ topography evaluations.
  Formalized in `paperHeightReconW`/`paperHeightReconE` vs `heightReconW`/`heightReconE` and
  refuted by `paperHeightRecon_not_wellBalanced_counterexample`.
-/

@[expose] public section

open Finset Matrix MeasureTheory NumericalAnalysis.FiniteVolume
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2104_11268

noncomputable section MusclReconstruction

/-- Three-argument generalized minmod limiter $\mathrm{minmod}(a, b, c)$. -/
def minmod3 (a b c : ℝ) : ℝ :=
  minmod a (minmod b c)

/-- Unfolded definition of `minmod3`. -/
theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmod a (minmod b c) := rfl

/-- Exact piecewise characterization of `minmod3` matching the multi-argument definition. -/
theorem minmod3_eq_piecewise (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by
  rw [minmod3_def, minmod_def, minmod_def]
  split_ifs <;> first | rfl | (exfalso; grind)

@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  simp [minmod3_def]

@[simp, grind =] theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by
  simp [minmod3_def]

@[simp, grind =] theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by
  simp [minmod3_def]

@[simp, grind =] theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by
  simp [minmod3_def]

/-- Vanishing of `minmod3` when all three arguments vanish. -/
theorem minmod3_eq_zero_of_all_zero : minmod3 0 0 0 = 0 := by
  simp

/-- Exactness of `minmod3` on equal arguments `minmod3 c c c = c`. -/
theorem minmod3_const (c : ℝ) : minmod3 c c c = c :=
  minmod3_self c

/-- Componentwise generalized minmod $x$-slope $(\boldsymbol{U}_x)_{i,j}$ on a uniform 2D grid. -/
def sgMinmodSlopeX {K : ℕ} (θ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    Fin 3 × Fin K → ℝ :=
  fun idx ↦ minmod3
    (θ * (Ubar i j idx - Ubar (i - 1) j idx) / dx)
    ((Ubar (i + 1) j idx - Ubar (i - 1) j idx) / (2 * dx))
    (θ * (Ubar (i + 1) j idx - Ubar i j idx) / dx)

/-- Unfolded definition of `sgMinmodSlopeX`. -/
theorem sgMinmodSlopeX_def {K : ℕ} (θ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    sgMinmodSlopeX θ dx Ubar i j = fun idx ↦ minmod3
      (θ * (Ubar i j idx - Ubar (i - 1) j idx) / dx)
      ((Ubar (i + 1) j idx - Ubar (i - 1) j idx) / (2 * dx))
      (θ * (Ubar (i + 1) j idx - Ubar i j idx) / dx) := rfl

/-- Componentwise generalized minmod $y$-slope $(\boldsymbol{U}_y)_{i,j}$ on a uniform 2D grid. -/
def sgMinmodSlopeY {K : ℕ} (θ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    Fin 3 × Fin K → ℝ :=
  fun idx ↦ minmod3
    (θ * (Ubar i j idx - Ubar i (j - 1) idx) / dy)
    ((Ubar i (j + 1) idx - Ubar i (j - 1) idx) / (2 * dy))
    (θ * (Ubar i (j + 1) idx - Ubar i j idx) / dy)

/-- Unfolded definition of `sgMinmodSlopeY`. -/
theorem sgMinmodSlopeY_def {K : ℕ} (θ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    sgMinmodSlopeY θ dy Ubar i j = fun idx ↦ minmod3
      (θ * (Ubar i j idx - Ubar i (j - 1) idx) / dy)
      ((Ubar i (j + 1) idx - Ubar i (j - 1) idx) / (2 * dy))
      (θ * (Ubar i (j + 1) idx - Ubar i j idx) / dy) := rfl

/-- Componentwise vanishing of `sgMinmodSlopeX` when component `idx` is spatially constant. -/
theorem sgMinmodSlopeX_apply_of_const_idx {K : ℕ} (θ dx : ℝ)
    {Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)} {idx : Fin 3 × Fin K} {c : ℝ}
    (hU : ∀ p q, Ubar p q idx = c) (i j : ℤ) :
    sgMinmodSlopeX θ dx Ubar i j idx = 0 := by
  simp [sgMinmodSlopeX_def, hU]

/-- Componentwise vanishing of `sgMinmodSlopeY` when component `idx` is spatially constant. -/
theorem sgMinmodSlopeY_apply_of_const_idx {K : ℕ} (θ dy : ℝ)
    {Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)} {idx : Fin 3 × Fin K} {c : ℝ}
    (hU : ∀ p q, Ubar p q idx = c) (i j : ℤ) :
    sgMinmodSlopeY θ dy Ubar i j idx = 0 := by
  simp [sgMinmodSlopeY_def, hU]

/-- Vanishing of `sgMinmodSlopeX` on spatially constant cell averages. -/
@[simp] theorem sgMinmodSlopeX_const {K : ℕ} (θ dx : ℝ) (c : Fin 3 × Fin K → ℝ) (i j : ℤ) :
    sgMinmodSlopeX θ dx (fun _ _ ↦ c) i j = 0 :=
  funext fun idx ↦ sgMinmodSlopeX_apply_of_const_idx θ dx (fun _ _ ↦ rfl) i j (idx := idx)

/-- Vanishing of `sgMinmodSlopeY` on spatially constant cell averages. -/
@[simp] theorem sgMinmodSlopeY_const {K : ℕ} (θ dy : ℝ) (c : Fin 3 × Fin K → ℝ) (i j : ℤ) :
    sgMinmodSlopeY θ dy (fun _ _ ↦ c) i j = 0 :=
  funext fun idx ↦ sgMinmodSlopeY_apply_of_const_idx θ dy (fun _ _ ↦ rfl) i j (idx := idx)

/-- Piecewise-linear MUSCL reconstruction $\boldsymbol{U}^E_{i,j}$ at the east interface
$(x_{i+1/2}, y_j)$ of cell $\mathcal{C}_{i,j}$. -/
def reconstructE {K : ℕ} (θ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    Fin 3 × Fin K → ℝ :=
  Ubar i j + (dx / 2) • sgMinmodSlopeX θ dx Ubar i j

/-- Piecewise-linear MUSCL reconstruction $\boldsymbol{U}^W_{i,j}$ at the west interface
$(x_{i-1/2}, y_j)$ of cell $\mathcal{C}_{i,j}$. -/
def reconstructW {K : ℕ} (θ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    Fin 3 × Fin K → ℝ :=
  Ubar i j - (dx / 2) • sgMinmodSlopeX θ dx Ubar i j

/-- Piecewise-linear MUSCL reconstruction $\boldsymbol{U}^N_{i,j}$ at the north interface
$(x_i, y_{j+1/2})$ of cell $\mathcal{C}_{i,j}$. -/
def reconstructN {K : ℕ} (θ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    Fin 3 × Fin K → ℝ :=
  Ubar i j + (dy / 2) • sgMinmodSlopeY θ dy Ubar i j

/-- Piecewise-linear MUSCL reconstruction $\boldsymbol{U}^S_{i,j}$ at the south interface
$(x_i, y_{j-1/2})$ of cell $\mathcal{C}_{i,j}$. -/
def reconstructS {K : ℕ} (θ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    Fin 3 × Fin K → ℝ :=
  Ubar i j - (dy / 2) • sgMinmodSlopeY θ dy Ubar i j

theorem reconstructE_def {K : ℕ} (θ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    reconstructE θ dx Ubar i j = Ubar i j + (dx / 2) • sgMinmodSlopeX θ dx Ubar i j := rfl
theorem reconstructW_def {K : ℕ} (θ dx : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    reconstructW θ dx Ubar i j = Ubar i j - (dx / 2) • sgMinmodSlopeX θ dx Ubar i j := rfl
theorem reconstructN_def {K : ℕ} (θ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    reconstructN θ dy Ubar i j = Ubar i j + (dy / 2) • sgMinmodSlopeY θ dy Ubar i j := rfl
theorem reconstructS_def {K : ℕ} (θ dy : ℝ) (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    reconstructS θ dy Ubar i j = Ubar i j - (dy / 2) • sgMinmodSlopeY θ dy Ubar i j := rfl

/-- Componentwise exactness of `reconstructE`, `reconstructW`, `reconstructN`, `reconstructS` on a
spatially constant coordinate `idx`. -/
theorem reconstructE_apply_of_const_idx {K : ℕ} (θ dx : ℝ)
    {Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)} {idx : Fin 3 × Fin K} {c : ℝ}
    (hU : ∀ p q, Ubar p q idx = c) (i j : ℤ) :
    reconstructE θ dx Ubar i j idx = c := by
  simp [reconstructE_def, sgMinmodSlopeX_apply_of_const_idx θ dx hU i j, hU]

theorem reconstructW_apply_of_const_idx {K : ℕ} (θ dx : ℝ)
    {Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)} {idx : Fin 3 × Fin K} {c : ℝ}
    (hU : ∀ p q, Ubar p q idx = c) (i j : ℤ) :
    reconstructW θ dx Ubar i j idx = c := by
  simp [reconstructW_def, sgMinmodSlopeX_apply_of_const_idx θ dx hU i j, hU]

theorem reconstructN_apply_of_const_idx {K : ℕ} (θ dy : ℝ)
    {Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)} {idx : Fin 3 × Fin K} {c : ℝ}
    (hU : ∀ p q, Ubar p q idx = c) (i j : ℤ) :
    reconstructN θ dy Ubar i j idx = c := by
  simp [reconstructN_def, sgMinmodSlopeY_apply_of_const_idx θ dy hU i j, hU]

theorem reconstructS_apply_of_const_idx {K : ℕ} (θ dy : ℝ)
    {Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)} {idx : Fin 3 × Fin K} {c : ℝ}
    (hU : ∀ p q, Ubar p q idx = c) (i j : ℤ) :
    reconstructS θ dy Ubar i j idx = c := by
  simp [reconstructS_def, sgMinmodSlopeY_apply_of_const_idx θ dy hU i j, hU]

@[simp] theorem reconstructE_const {K : ℕ} (θ dx : ℝ) (c : Fin 3 × Fin K → ℝ) (i j : ℤ) :
    reconstructE θ dx (fun _ _ ↦ c) i j = c := by
  simp [reconstructE_def]

@[simp] theorem reconstructW_const {K : ℕ} (θ dx : ℝ) (c : Fin 3 × Fin K → ℝ) (i j : ℤ) :
    reconstructW θ dx (fun _ _ ↦ c) i j = c := by
  simp [reconstructW_def]

@[simp] theorem reconstructN_const {K : ℕ} (θ dy : ℝ) (c : Fin 3 × Fin K → ℝ) (i j : ℤ) :
    reconstructN θ dy (fun _ _ ↦ c) i j = c := by
  simp [reconstructN_def]

@[simp] theorem reconstructS_const {K : ℕ} (θ dy : ℝ) (c : Fin 3 × Fin K → ℝ) (i j : ℤ) :
    reconstructS θ dy (fun _ _ ↦ c) i j = c := by
  simp [reconstructS_def]

/-- Cell-average midpoint conservation in $x$: $\boldsymbol{U}^E_{i,j} + \boldsymbol{U}^W_{i,j} =
2 \overline{\boldsymbol{U}}_{i,j}$. -/
theorem reconstructE_add_reconstructW {K : ℕ} (θ dx : ℝ)
    (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    reconstructE θ dx Ubar i j + reconstructW θ dx Ubar i j = (2 : ℝ) • Ubar i j := by
  rw [reconstructE_def, reconstructW_def]
  module

/-- Cell-average midpoint conservation in $y$: $\boldsymbol{U}^N_{i,j} + \boldsymbol{U}^S_{i,j} =
2 \overline{\boldsymbol{U}}_{i,j}$. -/
theorem reconstructN_add_reconstructS {K : ℕ} (θ dy : ℝ)
    (Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    reconstructN θ dy Ubar i j + reconstructS θ dy Ubar i j = (2 : ℝ) • Ubar i j := by
  rw [reconstructN_def, reconstructS_def]
  module

end MusclReconstruction

noncomputable section CentralUpwindFluxes

/-- Left-going local $x$-propagation speed $a^-_{i+1/2,j}$ `\eqref{eq:pspeed}` from left state
`UL` ($= \boldsymbol{U}^E_{i,j}$) and right state `UR` ($= \boldsymbol{U}^W_{i+1,j}$). -/
def cuSpeedXMinus {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) : ℝ :=
  min (min (minRealEigenvalue (sgFluxXJac ρ φ g UR))
    (minRealEigenvalue (sgFluxXJac ρ φ g UL))) 0

/-- Right-going local $x$-propagation speed $a^+_{i+1/2,j}$ `\eqref{eq:pspeed}` from left state
`UL` ($= \boldsymbol{U}^E_{i,j}$) and right state `UR` ($= \boldsymbol{U}^W_{i+1,j}$). -/
def cuSpeedXPlus {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) : ℝ :=
  max (max (maxRealEigenvalue (sgFluxXJac ρ φ g UR))
    (maxRealEigenvalue (sgFluxXJac ρ φ g UL))) 0

/-- Downward local $y$-propagation speed $b^-_{i,j+1/2}$ `\eqref{eq:pspeed}` from bottom state
`UD` ($= \boldsymbol{U}^N_{i,j}$) and top state `UU` ($= \boldsymbol{U}^S_{i,j+1}$). -/
def cuSpeedYMinus {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) : ℝ :=
  min (min (minRealEigenvalue (sgFluxYJac ρ φ g UU))
    (minRealEigenvalue (sgFluxYJac ρ φ g UD))) 0

/-- Upward local $y$-propagation speed $b^+_{i,j+1/2}$ `\eqref{eq:pspeed}` from bottom state
`UD` ($= \boldsymbol{U}^N_{i,j}$) and top state `UU` ($= \boldsymbol{U}^S_{i,j+1}$). -/
def cuSpeedYPlus {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) : ℝ :=
  max (max (maxRealEigenvalue (sgFluxYJac ρ φ g UU))
    (maxRealEigenvalue (sgFluxYJac ρ φ g UD))) 0

theorem cuSpeedXMinus_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    cuSpeedXMinus ρ φ g UL UR = min (min (minRealEigenvalue (sgFluxXJac ρ φ g UR))
      (minRealEigenvalue (sgFluxXJac ρ φ g UL))) 0 := rfl

theorem cuSpeedXPlus_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    cuSpeedXPlus ρ φ g UL UR = max (max (maxRealEigenvalue (sgFluxXJac ρ φ g UR))
      (maxRealEigenvalue (sgFluxXJac ρ φ g UL))) 0 := rfl

theorem cuSpeedYMinus_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    cuSpeedYMinus ρ φ g UD UU = min (min (minRealEigenvalue (sgFluxYJac ρ φ g UU))
      (minRealEigenvalue (sgFluxYJac ρ φ g UD))) 0 := rfl

theorem cuSpeedYPlus_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    cuSpeedYPlus ρ φ g UD UU = max (max (maxRealEigenvalue (sgFluxYJac ρ φ g UU))
      (maxRealEigenvalue (sgFluxYJac ρ φ g UD))) 0 := rfl

/-- Nonpositivity of $a^-_{i+1/2,j}$. -/
theorem cuSpeedXMinus_nonpos {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    cuSpeedXMinus ρ φ g UL UR ≤ 0 := min_le_right _ _

/-- Nonnegativity of $a^+_{i+1/2,j}$. -/
theorem cuSpeedXPlus_nonneg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    0 ≤ cuSpeedXPlus ρ φ g UL UR := le_max_right _ _

/-- Nonpositivity of $b^-_{i,j+1/2}$. -/
theorem cuSpeedYMinus_nonpos {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    cuSpeedYMinus ρ φ g UD UU ≤ 0 := min_le_right _ _

/-- Nonnegativity of $b^+_{i,j+1/2}$. -/
theorem cuSpeedYPlus_nonneg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    0 ≤ cuSpeedYPlus ρ φ g UD UU := le_max_right _ _

/-- Ordering $a^-_{i+1/2,j} \le a^+_{i+1/2,j}$. -/
theorem cuSpeedXMinus_le_cuSpeedXPlus {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    cuSpeedXMinus ρ φ g UL UR ≤ cuSpeedXPlus ρ φ g UL UR :=
  (cuSpeedXMinus_nonpos ρ φ g UL UR).trans (cuSpeedXPlus_nonneg ρ φ g UL UR)

/-- Ordering $b^-_{i,j+1/2} \le b^+_{i,j+1/2}$. -/
theorem cuSpeedYMinus_le_cuSpeedYPlus {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    cuSpeedYMinus ρ φ g UD UU ≤ cuSpeedYPlus ρ φ g UD UU :=
  (cuSpeedYMinus_nonpos ρ φ g UD UU).trans (cuSpeedYPlus_nonneg ρ φ g UD UU)

/-- Strict wave-speed separation $a^- < a^+$ when $K > 0$, $g > 0$, and the left interface state
satisfies $\mathcal{P}(\widehat{h}_L) > 0$. -/
theorem cuSpeedXMinus_lt_cuSpeedXPlus_of_left {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {UL UR : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hUL : (pceMulMatrix ρ φ (stateHeight UL)).PosDef) :
    cuSpeedXMinus ρ φ g UL UR < cuSpeedXPlus ρ φ g UL UR := by
  have hlo : cuSpeedXMinus ρ φ g UL UR ≤ minRealEigenvalue (sgFluxXJac ρ φ g UL) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hhi : maxRealEigenvalue (sgFluxXJac ρ φ g UL) ≤ cuSpeedXPlus ρ φ g UL UR :=
    (le_max_right _ _).trans (le_max_left _ _)
  exact hlo.trans_lt ((minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac hg hUL).trans_le hhi)

/-- Strict wave-speed separation $a^- < a^+$ when $K > 0$, $g > 0$, and the right interface state
satisfies $\mathcal{P}(\widehat{h}_R) > 0$. -/
theorem cuSpeedXMinus_lt_cuSpeedXPlus_of_right {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {UL UR : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hUR : (pceMulMatrix ρ φ (stateHeight UR)).PosDef) :
    cuSpeedXMinus ρ φ g UL UR < cuSpeedXPlus ρ φ g UL UR := by
  have hlo : cuSpeedXMinus ρ φ g UL UR ≤ minRealEigenvalue (sgFluxXJac ρ φ g UR) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hhi : maxRealEigenvalue (sgFluxXJac ρ φ g UR) ≤ cuSpeedXPlus ρ φ g UL UR :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact hlo.trans_lt ((minRealEigenvalue_lt_maxRealEigenvalue_sgFluxXJac hg hUR).trans_le hhi)

/-- Strict positivity $0 < a^+ - a^-$ when $K > 0$, $g > 0$, and $\mathcal{P}(\widehat{h}_L) > 0$.
-/
theorem cuSpeedXPlus_sub_cuSpeedXMinus_pos {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {UL UR : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hUL : (pceMulMatrix ρ φ (stateHeight UL)).PosDef) :
    0 < cuSpeedXPlus ρ φ g UL UR - cuSpeedXMinus ρ φ g UL UR :=
  sub_pos.mpr (cuSpeedXMinus_lt_cuSpeedXPlus_of_left hg hUL)

/-- Strict wave-speed separation $b^- < b^+$ when $K > 0$, $g > 0$, and the bottom interface state
satisfies $\mathcal{P}(\widehat{h}_D) > 0$. -/
theorem cuSpeedYMinus_lt_cuSpeedYPlus_of_bottom {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {UD UU : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hUD : (pceMulMatrix ρ φ (stateHeight UD)).PosDef) :
    cuSpeedYMinus ρ φ g UD UU < cuSpeedYPlus ρ φ g UD UU := by
  have hlo : cuSpeedYMinus ρ φ g UD UU ≤ minRealEigenvalue (sgFluxYJac ρ φ g UD) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hhi : maxRealEigenvalue (sgFluxYJac ρ φ g UD) ≤ cuSpeedYPlus ρ φ g UD UU :=
    (le_max_right _ _).trans (le_max_left _ _)
  exact hlo.trans_lt ((minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac hg hUD).trans_le hhi)

/-- Strict wave-speed separation $b^- < b^+$ when $K > 0$, $g > 0$, and the top interface state
satisfies $\mathcal{P}(\widehat{h}_U) > 0$. -/
theorem cuSpeedYMinus_lt_cuSpeedYPlus_of_top {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {UD UU : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hUU : (pceMulMatrix ρ φ (stateHeight UU)).PosDef) :
    cuSpeedYMinus ρ φ g UD UU < cuSpeedYPlus ρ φ g UD UU := by
  have hlo : cuSpeedYMinus ρ φ g UD UU ≤ minRealEigenvalue (sgFluxYJac ρ φ g UU) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hhi : maxRealEigenvalue (sgFluxYJac ρ φ g UU) ≤ cuSpeedYPlus ρ φ g UD UU :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact hlo.trans_lt ((minRealEigenvalue_lt_maxRealEigenvalue_sgFluxYJac hg hUU).trans_le hhi)

/-- Strict positivity $0 < b^+ - b^-$ when $K > 0$, $g > 0$, and $\mathcal{P}(\widehat{h}_D) > 0$.
-/
theorem cuSpeedYPlus_sub_cuSpeedYMinus_pos {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} [NeZero K] {φ : Fin K → Ω → ℝ} {g : ℝ} {UD UU : Fin 3 × Fin K → ℝ}
    (hg : 0 < g) (hUD : (pceMulMatrix ρ φ (stateHeight UD)).PosDef) :
    0 < cuSpeedYPlus ρ φ g UD UU - cuSpeedYMinus ρ φ g UD UU :=
  sub_pos.mpr (cuSpeedYMinus_lt_cuSpeedYPlus_of_bottom hg hUD)

/-- Central-upwind numerical flux $\mathcal{F}_{i+1/2,j}$ in the $x$-direction `\eqref{eq:x-flux}`
for left state `UL` and right state `UR`. -/
def cuNumFluxX {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) : Fin 3 × Fin K → ℝ :=
  let am := cuSpeedXMinus ρ φ g UL UR
  let ap := cuSpeedXPlus ρ φ g UL UR
  ((ap / (ap - am)) • sgFluxX ρ φ g UL - (am / (ap - am)) • sgFluxX ρ φ g UR) +
    ((ap * am) / (ap - am)) • (UR - UL)

/-- Central-upwind numerical flux $\mathcal{G}_{i,j+1/2}$ in the $y$-direction `\eqref{eq:y-flux}`
for bottom state `UD` and top state `UU`. -/
def cuNumFluxY {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) : Fin 3 × Fin K → ℝ :=
  let bm := cuSpeedYMinus ρ φ g UD UU
  let bp := cuSpeedYPlus ρ φ g UD UU
  ((bp / (bp - bm)) • sgFluxY ρ φ g UD - (bm / (bp - bm)) • sgFluxY ρ φ g UU) +
    ((bp * bm) / (bp - bm)) • (UU - UD)

theorem cuNumFluxX_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UL UR : Fin 3 × Fin K → ℝ) :
    cuNumFluxX ρ φ g UL UR =
      let am := cuSpeedXMinus ρ φ g UL UR
      let ap := cuSpeedXPlus ρ φ g UL UR
      ((ap / (ap - am)) • sgFluxX ρ φ g UL - (am / (ap - am)) • sgFluxX ρ φ g UR) +
        ((ap * am) / (ap - am)) • (UR - UL) := rfl

theorem cuNumFluxY_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (UD UU : Fin 3 × Fin K → ℝ) :
    cuNumFluxY ρ φ g UD UU =
      let bm := cuSpeedYMinus ρ φ g UD UU
      let bp := cuSpeedYPlus ρ φ g UD UU
      ((bp / (bp - bm)) • sgFluxY ρ φ g UD - (bm / (bp - bm)) • sgFluxY ρ φ g UU) +
        ((bp * bm) / (bp - bm)) • (UU - UD) := rfl

/-- Consistency of `cuNumFluxX` on equal interface states `UL = UR = U` whenever $a^- < a^+$. -/
theorem cuNumFluxX_self {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hspd : cuSpeedXMinus ρ φ g U U < cuSpeedXPlus ρ φ g U U) :
    cuNumFluxX ρ φ g U U = sgFluxX ρ φ g U := by
  have hne : cuSpeedXPlus ρ φ g U U - cuSpeedXMinus ρ φ g U U ≠ 0 := (sub_pos.mpr hspd).ne'
  rw [cuNumFluxX_def]
  dsimp only
  rw [sub_self, smul_zero, add_zero, ← sub_smul, ← sub_div, div_self hne, one_smul]

/-- Consistency of `cuNumFluxY` on equal interface states `UD = UU = U` whenever $b^- < b^+$. -/
theorem cuNumFluxY_self {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hspd : cuSpeedYMinus ρ φ g U U < cuSpeedYPlus ρ φ g U U) :
    cuNumFluxY ρ φ g U U = sgFluxY ρ φ g U := by
  have hne : cuSpeedYPlus ρ φ g U U - cuSpeedYMinus ρ φ g U U ≠ 0 := (sub_pos.mpr hspd).ne'
  rw [cuNumFluxY_def]
  dsimp only
  rw [sub_self, smul_zero, add_zero, ← sub_smul, ← sub_div, div_self hne, one_smul]

/-- Semi-discrete central-upwind right-hand side `\eqref{eq:semidiscretewsg}` on cell `(i, j)`
from $x$-interface fluxes `F_face i j` ($= \mathcal{F}_{i+1/2,j}$), $y$-interface fluxes
`G_face i j` ($= \mathcal{G}_{i,j+1/2}$), and cell source `Sbar i j`. -/
def cuSemiDiscreteRhs {K : ℕ} (dx dy : ℝ)
    (F_face G_face Sbar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) : Fin 3 × Fin K → ℝ :=
  -(dx⁻¹ • (F_face i j - F_face (i - 1) j)) -
    (dy⁻¹ • (G_face i j - G_face i (j - 1))) + Sbar i j

theorem cuSemiDiscreteRhs_def {K : ℕ} (dx dy : ℝ)
    (F_face G_face Sbar : ℤ → ℤ → (Fin 3 × Fin K → ℝ)) (i j : ℤ) :
    cuSemiDiscreteRhs dx dy F_face G_face Sbar i j =
      -(dx⁻¹ • (F_face i j - F_face (i - 1) j)) -
        (dy⁻¹ • (G_face i j - G_face i (j - 1))) + Sbar i j := rfl

/-- Exact 2D conservation telescoping of `cuSemiDiscreteRhs` with zero source over a rectangular
block $[i_{\min}, i_{\max}] \times [j_{\min}, j_{\max}]$. -/
theorem sum_Icc_cuSemiDiscreteRhs_zero_source {K : ℕ} (dx dy : ℝ)
    (F_face G_face : ℤ → ℤ → (Fin 3 × Fin K → ℝ))
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        cuSemiDiscreteRhs dx dy F_face G_face 0 p.1 p.2 =
      -(dx⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (F_face iMax j - F_face (iMin - 1) j)) -
        (dy⁻¹ • ∑ i ∈ Finset.Icc iMin iMax, (G_face i jMax - G_face i (jMin - 1))) := by
  have h1 : ∀ p : ℤ × ℤ, cuSemiDiscreteRhs dx dy F_face G_face 0 p.1 p.2 =
      -(dx⁻¹ • (F_face p.1 p.2 - F_face (p.1 - 1) p.2)) -
        (dy⁻¹ • (G_face p.1 p.2 - G_face p.1 (p.2 - 1))) := fun p ↦ by
    simp [cuSemiDiscreteRhs_def]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [Finset.sum_product, Finset.sum_comm]
  have hx : ∑ j ∈ Finset.Icc jMin jMax, ∑ i ∈ Finset.Icc iMin iMax,
      (F_face i j - F_face (i - 1) j) =
      ∑ j ∈ Finset.Icc jMin jMax, (F_face iMax j - F_face (iMin - 1) j) :=
    Finset.sum_congr rfl fun j _ ↦ sum_Icc_sub_pred_int (fun i ↦ F_face i j) hi
  rw [Finset.sum_product]
  have hy : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
      (G_face i j - G_face i (j - 1)) =
      ∑ i ∈ Finset.Icc iMin iMax, (G_face i jMax - G_face i (jMin - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ sum_Icc_sub_pred_int (fun j ↦ G_face i j) hj
  rw [hx, hy]

/-- Total discrete mass/momentum conservation over $[i_{\min}, i_{\max}] \times
[j_{\min}, j_{\max}]$ when opposite boundary numerical fluxes match. -/
theorem sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq {K : ℕ} (dx dy : ℝ)
    (F_face G_face : ℤ → ℤ → (Fin 3 × Fin K → ℝ))
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax)
    (hF : ∀ j ∈ Finset.Icc jMin jMax, F_face iMax j = F_face (iMin - 1) j)
    (hG : ∀ i ∈ Finset.Icc iMin iMax, G_face i jMax = G_face i (jMin - 1)) :
    ∑ p ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        cuSemiDiscreteRhs dx dy F_face G_face 0 p.1 p.2 = 0 := by
  rw [sum_Icc_cuSemiDiscreteRhs_zero_source dx dy F_face G_face hi hj]
  have hx0 : ∑ j ∈ Finset.Icc jMin jMax, (F_face iMax j - F_face (iMin - 1) j) = 0 :=
    Finset.sum_eq_zero fun j hj' ↦ sub_eq_zero.mpr (hF j hj')
  have hy0 : ∑ i ∈ Finset.Icc iMin iMax, (G_face i jMax - G_face i (jMin - 1)) = 0 :=
    Finset.sum_eq_zero fun i hi' ↦ sub_eq_zero.mpr (hG i hi')
  simp [hx0, hy0]

end CentralUpwindFluxes

noncomputable section BilinearBottomTopography

/-- Continuous piecewise bilinear bottom interpolant $\widetilde{\widehat{B}}(x, y)$ on cell
$\mathcal{C}_{i,j}$ built from corner PCE values `Bcorner` (`(i, j)` at $(x_{i-1/2}, y_{j-1/2})$,
`(i + 1, j)` at $(x_{i+1/2}, y_{j-1/2})$, `(i, j + 1)` at $(x_{i-1/2}, y_{j+1/2})$,
`(i + 1, j + 1)` at $(x_{i+1/2}, y_{j+1/2})$). -/
def bilinearBottomInterp {K : ℕ} (dx dy : ℝ)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) (x y : ℝ) : Fin K → ℝ :=
  let u := (x - cellLeftEdge dx i) / dx
  let v := (y - cellLeftEdge dy j) / dy
  Bcorner i j + u • (Bcorner (i + 1) j - Bcorner i j) +
    v • (Bcorner i (j + 1) - Bcorner i j) +
    (u * v) • (Bcorner (i + 1) (j + 1) - Bcorner (i + 1) j - Bcorner i (j + 1) + Bcorner i j)

theorem bilinearBottomInterp_def {K : ℕ} (dx dy : ℝ)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) (x y : ℝ) :
    bilinearBottomInterp dx dy Bcorner i j x y =
      let u := (x - cellLeftEdge dx i) / dx
      let v := (y - cellLeftEdge dy j) / dy
      Bcorner i j + u • (Bcorner (i + 1) j - Bcorner i j) +
        v • (Bcorner i (j + 1) - Bcorner i j) +
        (u * v) •
          (Bcorner (i + 1) (j + 1) - Bcorner (i + 1) j - Bcorner i (j + 1) + Bcorner i j) := rfl

/-- Corner bottom approximation `\eqref{eq:bcorners}` from a general (possibly discontinuous)
bottom topography `B : ℝ → ℝ → Fin K → ℝ`:
$\widehat{B}_{i - 1/2, j - 1/2} = \frac{1}{2}(\liminf_{(x,y)\to(x_0, y_0)} \widehat{B}(x,y) +
\limsup_{(x,y)\to(x_0, y_0)} \widehat{B}(x,y))$. -/
def bottomCornerVal {K : ℕ} (dx dy : ℝ) (B : ℝ → ℝ → (Fin K → ℝ))
    (i j : ℤ) (k : Fin K) : ℝ :=
  let pt : ℝ × ℝ := (cellLeftEdge dx i, cellLeftEdge dy j)
  (1 / 2 : ℝ) *
    (Filter.liminf (fun p : ℝ × ℝ ↦ B p.1 p.2 k) (nhds pt) +
      Filter.limsup (fun p : ℝ × ℝ ↦ B p.1 p.2 k) (nhds pt))

/-- Unfolded definition of `bottomCornerVal`. -/
theorem bottomCornerVal_def {K : ℕ} (dx dy : ℝ) (B : ℝ → ℝ → (Fin K → ℝ))
    (i j : ℤ) (k : Fin K) :
    bottomCornerVal dx dy B i j k =
      let pt : ℝ × ℝ := (cellLeftEdge dx i, cellLeftEdge dy j)
      (1 / 2 : ℝ) *
        (Filter.liminf (fun p : ℝ × ℝ ↦ B p.1 p.2 k) (nhds pt) +
          Filter.limsup (fun p : ℝ × ℝ ↦ B p.1 p.2 k) (nhds pt)) := rfl

/-- Reduction of `\eqref{eq:bcorners}` for continuous bottom topography: whenever `B` is continuous
at corner `(x_{i-1/2}, y_{j-1/2})`, `bottomCornerVal` reduces identically to
`B (cellLeftEdge dx i) (cellLeftEdge dy j)`. -/
theorem bottomCornerVal_eq_of_continuousAt {K : ℕ} (dx dy : ℝ)
    (B : ℝ → ℝ → (Fin K → ℝ)) (i j : ℤ) (k : Fin K)
    (hcont : ContinuousAt (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (cellLeftEdge dx i, cellLeftEdge dy j)) :
    bottomCornerVal dx dy B i j k = B (cellLeftEdge dx i) (cellLeftEdge dy j) k := by
  rw [bottomCornerVal_def]
  dsimp only
  have hliminf : Filter.liminf (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (nhds (cellLeftEdge dx i, cellLeftEdge dy j)) =
      B (cellLeftEdge dx i) (cellLeftEdge dy j) k :=
    Filter.Tendsto.liminf_eq hcont.tendsto
  have hlimsup : Filter.limsup (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (nhds (cellLeftEdge dx i, cellLeftEdge dy j)) =
      B (cellLeftEdge dx i) (cellLeftEdge dy j) k :=
    Filter.Tendsto.limsup_eq hcont.tendsto
  rw [hliminf, hlimsup]
  ring

/-- Bilinear bottom interpolant `\eqref{eq:piecewisebottom}` constructed directly from a general
bottom topography `B : ℝ → ℝ → (Fin K → ℝ)` via `\eqref{eq:bcorners}`. -/
def bilinearBottomInterpOfFun {K : ℕ} (dx dy : ℝ) (B : ℝ → ℝ → (Fin K → ℝ))
    (i j : ℤ) (x y : ℝ) : Fin K → ℝ :=
  bilinearBottomInterp dx dy (bottomCornerVal dx dy B) i j x y

theorem bilinearBottomInterpOfFun_def {K : ℕ} (dx dy : ℝ) (B : ℝ → ℝ → (Fin K → ℝ))
    (i j : ℤ) (x y : ℝ) :
    bilinearBottomInterpOfFun dx dy B i j x y =
      bilinearBottomInterp dx dy (bottomCornerVal dx dy B) i j x y := rfl

/-- When `B` is continuous at all four corners of cell `(i, j)`, `bilinearBottomInterpOfFun`
agrees identically with `bilinearBottomInterp` evaluated on the corner point values of `B`. -/
theorem bilinearBottomInterpOfFun_eq_of_continuous {K : ℕ} (dx dy : ℝ)
    (B : ℝ → ℝ → (Fin K → ℝ)) (i j : ℤ)
    (h00 : ∀ k, ContinuousAt (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (cellLeftEdge dx i, cellLeftEdge dy j))
    (h10 : ∀ k, ContinuousAt (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (cellLeftEdge dx (i + 1), cellLeftEdge dy j))
    (h01 : ∀ k, ContinuousAt (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (cellLeftEdge dx i, cellLeftEdge dy (j + 1)))
    (h11 : ∀ k, ContinuousAt (fun p : ℝ × ℝ ↦ B p.1 p.2 k)
      (cellLeftEdge dx (i + 1), cellLeftEdge dy (j + 1))) (x y : ℝ) :
    bilinearBottomInterpOfFun dx dy B i j x y =
      bilinearBottomInterp dx dy (fun p q ↦ B (cellLeftEdge dx p) (cellLeftEdge dy q)) i j x y := by
  have hc00 : bottomCornerVal dx dy B i j = B (cellLeftEdge dx i) (cellLeftEdge dy j) :=
    funext fun k ↦ bottomCornerVal_eq_of_continuousAt dx dy B i j k (h00 k)
  have hc10 : bottomCornerVal dx dy B (i + 1) j =
      B (cellLeftEdge dx (i + 1)) (cellLeftEdge dy j) :=
    funext fun k ↦ bottomCornerVal_eq_of_continuousAt dx dy B (i + 1) j k (h10 k)
  have hc01 : bottomCornerVal dx dy B i (j + 1) =
      B (cellLeftEdge dx i) (cellLeftEdge dy (j + 1)) :=
    funext fun k ↦ bottomCornerVal_eq_of_continuousAt dx dy B i (j + 1) k (h01 k)
  have hc11 : bottomCornerVal dx dy B (i + 1) (j + 1) =
      B (cellLeftEdge dx (i + 1)) (cellLeftEdge dy (j + 1)) :=
    funext fun k ↦ bottomCornerVal_eq_of_continuousAt dx dy B (i + 1) (j + 1) k (h11 k)
  rw [bilinearBottomInterpOfFun_def, bilinearBottomInterp_def, bilinearBottomInterp_def,
    hc00, hc10, hc01, hc11]

/-- Sharpness witness for `\eqref{eq:bcorners}`: at a step discontinuity across `x = -1/2`,
`bottomCornerVal` averages the lower limit `0` and upper limit `2` to `1`. -/
theorem bottomCornerVal_step_discontinuity_witness :
    let B : ℝ → ℝ → (Fin 1 → ℝ) := fun x _ _ ↦ if x < -1 / 2 then 0 else 2
    bottomCornerVal 1 1 B 0 0 0 = 1 := by
  intro B
  have hpt : cellLeftEdge 1 0 = -1 / 2 := by simp [cellLeftEdge_def]; ring
  have hle : (fun p : ℝ × ℝ ↦ B p.1 p.2 0) ≤ fun _ ↦ (2 : ℝ) := fun p ↦ by
    dsimp [B]; split_ifs <;> norm_num
  have hge : (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ≤ fun p ↦ B p.1 p.2 0 := fun p ↦ by
    dsimp [B]; split_ifs <;> norm_num
  have hBndAbove : Filter.IsBoundedUnder (· ≤ ·) (nhds (cellLeftEdge 1 0, cellLeftEdge 1 0))
      (fun p : ℝ × ℝ ↦ B p.1 p.2 0) := Filter.isBoundedUnder_of ⟨2, fun p ↦ hle p⟩
  have hBndBelow : Filter.IsBoundedUnder (· ≥ ·) (nhds (cellLeftEdge 1 0, cellLeftEdge 1 0))
      (fun p : ℝ × ℝ ↦ B p.1 p.2 0) := Filter.isBoundedUnder_of ⟨0, fun p ↦ hge p⟩
  have hliminf_ge := Filter.le_liminf_of_le hBndAbove.isCoboundedUnder_ge
    (Filter.Eventually.of_forall fun p ↦ hge p)
  have hlimsup_le := Filter.limsup_le_of_le hBndBelow.isCoboundedUnder_le
    (Filter.Eventually.of_forall fun p ↦ hle p)
  have hliminf_le : Filter.liminf (fun p : ℝ × ℝ ↦ B p.1 p.2 0)
      (nhds (cellLeftEdge 1 0, cellLeftEdge 1 0)) ≤ 0 := by
    refine Filter.liminf_le_of_frequently_le (Filter.frequently_iff.mpr fun {s} hs ↦ ?_) hBndBelow
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨(cellLeftEdge 1 0 - ε / 2, cellLeftEdge 1 0),
      hball (by simp [Prod.dist_eq, abs_of_pos hε]; linarith),
      by dsimp [B]; split_ifs with hlt <;> linarith⟩
  have hlimsup_ge : (2 : ℝ) ≤ Filter.limsup (fun p : ℝ × ℝ ↦ B p.1 p.2 0)
      (nhds (cellLeftEdge 1 0, cellLeftEdge 1 0)) := by
    refine Filter.le_limsup_of_frequently_le (Filter.frequently_iff.mpr fun {s} hs ↦ ?_) hBndAbove
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨(cellLeftEdge 1 0 + ε / 2, cellLeftEdge 1 0),
      hball (by simp [Prod.dist_eq, abs_of_pos hε]; linarith),
      by dsimp [B]; split_ifs with hlt <;> linarith⟩
  rw [bottomCornerVal_def]; dsimp only
  rw [le_antisymm hliminf_le hliminf_ge, le_antisymm hlimsup_le hlimsup_ge]; norm_num

/-- East edge midpoint bottom value $\boldsymbol{B}_{i+1/2,j} =
\widetilde{\widehat{B}}(x_{i+1/2}, y_j)$ `\eqref{eq:piecewisebottom}`. -/
def bottomMidE {K : ℕ} (dx dy : ℝ) (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) : Fin K → ℝ :=
  bilinearBottomInterp dx dy Bcorner i j (cellRightEdge dx i) (cellCenter dy j)

/-- West edge midpoint bottom value $\boldsymbol{B}_{i-1/2,j} =
\widetilde{\widehat{B}}(x_{i-1/2}, y_j)$ `\eqref{eq:piecewisebottom}`. -/
def bottomMidW {K : ℕ} (dx dy : ℝ) (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) : Fin K → ℝ :=
  bilinearBottomInterp dx dy Bcorner i j (cellLeftEdge dx i) (cellCenter dy j)

/-- North edge midpoint bottom value $\boldsymbol{B}_{i,j+1/2} =
\widetilde{\widehat{B}}(x_i, y_{j+1/2})$ `\eqref{eq:piecewisebottom}`. -/
def bottomMidN {K : ℕ} (dx dy : ℝ) (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) : Fin K → ℝ :=
  bilinearBottomInterp dx dy Bcorner i j (cellCenter dx i) (cellRightEdge dy j)

/-- South edge midpoint bottom value $\boldsymbol{B}_{i,j-1/2} =
\widetilde{\widehat{B}}(x_i, y_{j-1/2})$ `\eqref{eq:piecewisebottom}`. -/
def bottomMidS {K : ℕ} (dx dy : ℝ) (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) : Fin K → ℝ :=
  bilinearBottomInterp dx dy Bcorner i j (cellCenter dx i) (cellLeftEdge dy j)

private lemma cellCenter_sub_cellLeftEdge_div {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    (cellCenter dx i - cellLeftEdge dx i) / dx = 1 / 2 := by
  rw [cellCenter_def, cellLeftEdge_def]
  have h : (i : ℝ) * dx - ((i : ℝ) - 1 / 2) * dx = (1 / 2) * dx := by ring
  rw [h, mul_div_cancel_right₀ _ hdx]

private lemma cellRightEdge_sub_cellLeftEdge_div {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    (cellRightEdge dx i - cellLeftEdge dx i) / dx = 1 := by
  rw [cellRightEdge_sub_cellLeftEdge, div_self hdx]

/-- Evaluation of $\boldsymbol{B}_{i+1/2,j}$ as the average of the two east corners. -/
theorem bottomMidE_eq_avg {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomMidE dx dy Bcorner i j =
      (1 / 2 : ℝ) • (Bcorner (i + 1) j + Bcorner (i + 1) (j + 1)) := by
  rw [bottomMidE, bilinearBottomInterp_def]
  dsimp only
  rw [cellRightEdge_sub_cellLeftEdge_div hdx, cellCenter_sub_cellLeftEdge_div hdy]
  module

/-- Evaluation of $\boldsymbol{B}_{i-1/2,j}$ as the average of the two west corners. -/
theorem bottomMidW_eq_avg {K : ℕ} (dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomMidW dx dy Bcorner i j =
      (1 / 2 : ℝ) • (Bcorner i j + Bcorner i (j + 1)) := by
  rw [bottomMidW, bilinearBottomInterp_def]
  dsimp only
  rw [sub_self, zero_div, cellCenter_sub_cellLeftEdge_div hdy]
  module

/-- Evaluation of $\boldsymbol{B}_{i,j+1/2}$ as the average of the two north corners. -/
theorem bottomMidN_eq_avg {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomMidN dx dy Bcorner i j =
      (1 / 2 : ℝ) • (Bcorner i (j + 1) + Bcorner (i + 1) (j + 1)) := by
  rw [bottomMidN, bilinearBottomInterp_def]
  dsimp only
  rw [cellCenter_sub_cellLeftEdge_div hdx, cellRightEdge_sub_cellLeftEdge_div hdy]
  module

/-- Evaluation of $\boldsymbol{B}_{i,j-1/2}$ as the average of the two south corners. -/
theorem bottomMidS_eq_avg {K : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (dy : ℝ)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomMidS dx dy Bcorner i j =
      (1 / 2 : ℝ) • (Bcorner i j + Bcorner (i + 1) j) := by
  rw [bottomMidS, bilinearBottomInterp_def]
  dsimp only
  rw [cellCenter_sub_cellLeftEdge_div hdx, sub_self, zero_div]
  module

/-- Continuity of $\widetilde{\widehat{B}}$ across vertical interface $x_{i+1/2}$:
$\boldsymbol{B}^E_{i,j} = \boldsymbol{B}^W_{i+1,j}$. -/
theorem bottomMidE_eq_bottomMidW_succ {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomMidE dx dy Bcorner i j = bottomMidW dx dy Bcorner (i + 1) j := by
  rw [bottomMidE_eq_avg hdx hdy, bottomMidW_eq_avg dx hdy]

/-- Continuity of $\widetilde{\widehat{B}}$ across horizontal interface $y_{j+1/2}$:
$\boldsymbol{B}^N_{i,j} = \boldsymbol{B}^S_{i,j+1}$. -/
theorem bottomMidN_eq_bottomMidS_succ {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomMidN dx dy Bcorner i j = bottomMidS dx dy Bcorner i (j + 1) := by
  rw [bottomMidN_eq_avg hdx hdy, bottomMidS_eq_avg hdx dy]

/-- Exact cell average $\overline{\boldsymbol{B}}_{i,j} =
\frac{1}{|\mathcal{C}_{i,j}|} \iint_{\mathcal{C}_{i,j}} \widetilde{\widehat{B}}(x,y)\,dx\,dy$
over cell $\mathcal{C}_{i,j}$. -/
def bottomCellAvg {K : ℕ} (dx dy : ℝ)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) : Fin K → ℝ :=
  fun k ↦ (dx * dy)⁻¹ *
    ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
      ∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        bilinearBottomInterp dx dy Bcorner i j x y k

theorem bottomCellAvg_def {K : ℕ} (dx dy : ℝ)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomCellAvg dx dy Bcorner i j = fun k ↦ (dx * dy)⁻¹ *
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        ∫ y in cellLeftEdge dy j..cellRightEdge dy j,
          bilinearBottomInterp dx dy Bcorner i j x y k := rfl

private lemma integral_sub_leftEdge_div {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    (∫ x in cellLeftEdge dx i..cellRightEdge dx i, (x - cellLeftEdge dx i) / dx) =
      dx / 2 := by
  have hsub : (fun x : ℝ ↦ (x - cellLeftEdge dx i) / dx) =
      (fun x : ℝ ↦ dx⁻¹ * x - dx⁻¹ * cellLeftEdge dx i) := funext fun x ↦ by ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ dx⁻¹ * x) volume
      (cellLeftEdge dx i) (cellRightEdge dx i) :=
    (by fun_prop : Continuous fun x : ℝ ↦ dx⁻¹ * x).intervalIntegrable _ _
  rw [hsub, intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, cellRightEdge_sub_cellLeftEdge]
  have hsq : cellRightEdge dx i ^ 2 - cellLeftEdge dx i ^ 2 =
      dx * (cellRightEdge dx i + cellLeftEdge dx i) := by
    have hd := cellRightEdge_sub_cellLeftEdge dx i
    calc cellRightEdge dx i ^ 2 - cellLeftEdge dx i ^ 2
        = (cellRightEdge dx i - cellLeftEdge dx i) *
            (cellRightEdge dx i + cellLeftEdge dx i) := by ring
      _ = dx * (cellRightEdge dx i + cellLeftEdge dx i) := by rw [hd]
  rw [hsq]
  have hdiff : cellRightEdge dx i + cellLeftEdge dx i - 2 * cellLeftEdge dx i = dx := by
    linarith [cellRightEdge_sub_cellLeftEdge dx i]
  calc dx⁻¹ * (dx * (cellRightEdge dx i + cellLeftEdge dx i) / 2) -
        dx * (dx⁻¹ * cellLeftEdge dx i)
      = (dx⁻¹ * dx) * ((cellRightEdge dx i + cellLeftEdge dx i - 2 * cellLeftEdge dx i) / 2) := by
          ring
    _ = dx / 2 := by rw [inv_mul_cancel₀ hdx, one_mul, hdiff]

/-- Exact evaluation of `bottomCellAvg` as the four-corner arithmetic average. -/
theorem bottomCellAvg_eq_quarter_corners {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomCellAvg dx dy Bcorner i j =
      (1 / 4 : ℝ) •
        (Bcorner i j + Bcorner (i + 1) j + Bcorner i (j + 1) + Bcorner (i + 1) (j + 1)) := by
  ext k
  rw [bottomCellAvg_def]
  dsimp only
  have hinner : ∀ x : ℝ,
      (∫ y in cellLeftEdge dy j..cellRightEdge dy j,
        bilinearBottomInterp dx dy Bcorner i j x y k) =
      dy * (Bcorner i j k +
        ((x - cellLeftEdge dx i) / dx) * (Bcorner (i + 1) j k - Bcorner i j k) +
        (1 / 2) * (Bcorner i (j + 1) k - Bcorner i j k) +
        ((x - cellLeftEdge dx i) / dx) * (1 / 2) *
          (Bcorner (i + 1) (j + 1) k - Bcorner (i + 1) j k -
            Bcorner i (j + 1) k + Bcorner i j k)) := fun x ↦ by
    set u := (x - cellLeftEdge dx i) / dx
    set c₀ := Bcorner i j k + u * (Bcorner (i + 1) j k - Bcorner i j k)
    set c₁ := (Bcorner i (j + 1) k - Bcorner i j k) +
      u * (Bcorner (i + 1) (j + 1) k - Bcorner (i + 1) j k -
        Bcorner i (j + 1) k + Bcorner i j k)
    have hfun : (fun y : ℝ ↦ bilinearBottomInterp dx dy Bcorner i j x y k) =
        fun y : ℝ ↦ c₀ + ((y - cellLeftEdge dy j) / dy) * c₁ := funext fun y ↦ by
      simp only [bilinearBottomInterp_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, u, c₀, c₁]
      ring
    have hinty : IntervalIntegrable (fun y : ℝ ↦ ((y - cellLeftEdge dy j) / dy) * c₁) volume
        (cellLeftEdge dy j) (cellRightEdge dy j) :=
      (by fun_prop : Continuous fun y : ℝ ↦ ((y - cellLeftEdge dy j) / dy) * c₁).intervalIntegrable
        _ _
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hinty,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      integral_sub_leftEdge_div hdy j, smul_eq_mul, cellRightEdge_sub_cellLeftEdge]
    dsimp only [c₀, c₁]
    ring
  simp_rw [hinner]
  set A₀ := Bcorner i j k + (1 / 2) * (Bcorner i (j + 1) k - Bcorner i j k)
  set A₁ := (Bcorner (i + 1) j k - Bcorner i j k) + (1 / 2) *
    (Bcorner (i + 1) (j + 1) k - Bcorner (i + 1) j k - Bcorner i (j + 1) k + Bcorner i j k)
  have houter : (fun x : ℝ ↦ dy * (Bcorner i j k +
      ((x - cellLeftEdge dx i) / dx) * (Bcorner (i + 1) j k - Bcorner i j k) +
      (1 / 2) * (Bcorner i (j + 1) k - Bcorner i j k) +
      ((x - cellLeftEdge dx i) / dx) * (1 / 2) *
        (Bcorner (i + 1) (j + 1) k - Bcorner (i + 1) j k -
          Bcorner i (j + 1) k + Bcorner i j k))) =
      fun x : ℝ ↦ dy * (A₀ + ((x - cellLeftEdge dx i) / dx) * A₁) := funext fun x ↦ by
    dsimp only [A₀, A₁]; ring
  have hintx : IntervalIntegrable (fun x : ℝ ↦ ((x - cellLeftEdge dx i) / dx) * A₁) volume
      (cellLeftEdge dx i) (cellRightEdge dx i) :=
    (by fun_prop : Continuous fun x : ℝ ↦ ((x - cellLeftEdge dx i) / dx) * A₁).intervalIntegrable
      _ _
  rw [houter, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const hintx,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    integral_sub_leftEdge_div hdx i, smul_eq_mul, cellRightEdge_sub_cellLeftEdge]
  have hprod : (dx * dy)⁻¹ * (dy * (dx * A₀ + dx / 2 * A₁)) =
      ((dx * dy)⁻¹ * (dx * dy)) * (A₀ + A₁ / 2) := by ring
  rw [hprod, inv_mul_cancel₀ (mul_ne_zero hdx hdy), one_mul]
  simp only [A₀, A₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cell average $\overline{\boldsymbol{B}}_{i,j}$ equals the average of the four edge midpoints.
-/
theorem bottomCellAvg_eq_avg_midpoints {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomCellAvg dx dy Bcorner i j =
      (1 / 4 : ℝ) • (bottomMidE dx dy Bcorner i j + bottomMidW dx dy Bcorner i j +
        bottomMidN dx dy Bcorner i j + bottomMidS dx dy Bcorner i j) := by
  rw [bottomCellAvg_eq_quarter_corners hdx hdy, bottomMidE_eq_avg hdx hdy,
    bottomMidW_eq_avg dx hdy, bottomMidN_eq_avg hdx hdy, bottomMidS_eq_avg hdx dy]
  module

/-- Exact identity $\overline{\boldsymbol{B}}_{i,j} = \widetilde{\widehat{B}}(x_i, y_j)$: the cell
average of the bilinear interpolant equals its value at the cell center. -/
theorem bottomCellAvg_eq_center {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    bottomCellAvg dx dy Bcorner i j =
      bilinearBottomInterp dx dy Bcorner i j (cellCenter dx i) (cellCenter dy j) := by
  rw [bottomCellAvg_eq_quarter_corners hdx hdy, bilinearBottomInterp_def]
  dsimp only
  rw [cellCenter_sub_cellLeftEdge_div hdx, cellCenter_sub_cellLeftEdge_div hdy]
  module

/-- Identity $2 \overline{\boldsymbol{B}}_{i,j} = \boldsymbol{B}_{i+1/2,j} +
\boldsymbol{B}_{i-1/2,j}$ for the bilinear bottom interpolant. -/
theorem two_smul_bottomCellAvg_eq_midE_add_midW {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    (2 : ℝ) • bottomCellAvg dx dy Bcorner i j =
      bottomMidE dx dy Bcorner i j + bottomMidW dx dy Bcorner i j := by
  rw [bottomCellAvg_eq_quarter_corners hdx hdy, bottomMidE_eq_avg hdx hdy,
    bottomMidW_eq_avg dx hdy]
  module

/-- Identity $2 \overline{\boldsymbol{B}}_{i,j} = \boldsymbol{B}_{i,j+1/2} +
\boldsymbol{B}_{i,j-1/2}$ for the bilinear bottom interpolant. -/
theorem two_smul_bottomCellAvg_eq_midN_add_midS {K : ℕ} {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (i j : ℤ) :
    (2 : ℝ) • bottomCellAvg dx dy Bcorner i j =
      bottomMidN dx dy Bcorner i j + bottomMidS dx dy Bcorner i j := by
  rw [bottomCellAvg_eq_quarter_corners hdx hdy, bottomMidN_eq_avg hdx hdy,
    bottomMidS_eq_avg hdx dy]
  module

/-- Literal (erroneous) west water-height reconstruction from `\eqref{eq:hreconstruction}`:
$\boldsymbol{h}^W_{i,j} \coloneqq \boldsymbol{\eta}^W_{i,j} - \boldsymbol{B}_{i+1/2,j}$. -/
def paperHeightReconW {K : ℕ} (etaW B_E : Fin K → ℝ) : Fin K → ℝ :=
  etaW - B_E

/-- Literal (erroneous) east water-height reconstruction from `\eqref{eq:hreconstruction}`:
$\boldsymbol{h}^E_{i,j} \coloneqq \boldsymbol{\eta}^E_{i,j} - \boldsymbol{B}_{i-1/2,j}$. -/
def paperHeightReconE {K : ℕ} (etaE B_W : Fin K → ℝ) : Fin K → ℝ :=
  etaE - B_W

/-- Edge-consistent west water-height reconstruction
$\boldsymbol{h}^W_{i,j} \coloneqq \boldsymbol{\eta}^W_{i,j} - \boldsymbol{B}_{i-1/2,j}$. -/
def heightReconW {K : ℕ} (etaW B_W : Fin K → ℝ) : Fin K → ℝ :=
  etaW - B_W

/-- Edge-consistent east water-height reconstruction
$\boldsymbol{h}^E_{i,j} \coloneqq \boldsymbol{\eta}^E_{i,j} - \boldsymbol{B}_{i+1/2,j}$. -/
def heightReconE {K : ℕ} (etaE B_E : Fin K → ℝ) : Fin K → ℝ :=
  etaE - B_E

/-- Edge-consistent south water-height reconstruction
$\boldsymbol{h}^S_{i,j} \coloneqq \boldsymbol{\eta}^S_{i,j} - \boldsymbol{B}_{i,j-1/2}$
`\eqref{eq:hreconstruction}`. -/
def heightReconS {K : ℕ} (etaS B_S : Fin K → ℝ) : Fin K → ℝ :=
  etaS - B_S

/-- Edge-consistent north water-height reconstruction
$\boldsymbol{h}^N_{i,j} \coloneqq \boldsymbol{\eta}^N_{i,j} - \boldsymbol{B}_{i,j+1/2}$
`\eqref{eq:hreconstruction}`. -/
def heightReconN {K : ℕ} (etaN B_N : Fin K → ℝ) : Fin K → ℝ :=
  etaN - B_N

/-- Counterexample refuting the literal swapped $x$-formulas in `\eqref{eq:hreconstruction}`:
for a flat lake-at-rest surface $\boldsymbol{\eta}^* = (2)$ on a $K = 1$ Legendre basis over
linear bottom topography $B(x, y) = x$ ($\Delta x = \Delta y = 1$, $g = 1$), the literal
reconstructions `paperHeightReconE` and `paperHeightReconW` disagree across interface $x_{1/2}$
($\boldsymbol{B}_{-1/2,0} = -1/2 \neq 3/2 = \boldsymbol{B}_{3/2,0}$), producing a nonzero mass
flux in `cuNumFluxX` that violates `\eqref{eq:sgxflux}` and breaks well-balancing. -/
theorem paperHeightRecon_not_wellBalanced_counterexample :
    let ρ : Measure (Fin 1 → ℝ) := jacobiMeasureOne 0 0
    let φ : Fin 1 → (Fin 1 → ℝ) → ℝ := fun k ζ ↦ (univariateJacobiBasis 0 0 1 k).eval ζ
    let Bcorner : ℤ → ℤ → (Fin 1 → ℝ) := fun p _ _ ↦ (p : ℝ) - 1 / 2
    let ηstar : Fin 1 → ℝ := fun _ ↦ 2
    let hE_paper := paperHeightReconE ηstar (bottomMidW 1 1 Bcorner 0 0)
    let hW_paper := paperHeightReconW ηstar (bottomMidE 1 1 Bcorner 1 0)
    let UE_paper : Fin 3 × Fin 1 → ℝ := mkSgState hE_paper 0 0
    let UW_paper : Fin 3 × Fin 1 → ℝ := mkSgState hW_paper 0 0
    let F_half := cuNumFluxX ρ φ 1 UE_paper UW_paper
    hE_paper ≠ hW_paper ∧
      stateHeight F_half ≠ 0 ∧
      F_half ≠ mkSgState 0 (((1 / 2 : ℝ) * 1) •
        (pceMulMatrix ρ φ (ηstar - bottomMidE 1 1 Bcorner 0 0) *ᵥ
          (ηstar - bottomMidE 1 1 Bcorner 0 0))) 0 := by
  intro ρ φ Bcorner ηstar hE_paper hW_paper UE_paper UW_paper F_half
  have hBW0 : bottomMidW 1 1 Bcorner 0 0 = fun _ ↦ -1 / 2 := by
    ext k; fin_cases k
    rw [bottomMidW_eq_avg 1 one_ne_zero]
    simp only [Bcorner, Int.cast_zero, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    norm_num
  have hBE1 : bottomMidE 1 1 Bcorner 1 0 = fun _ ↦ 3 / 2 := by
    ext k; fin_cases k
    rw [bottomMidE_eq_avg one_ne_zero one_ne_zero]
    simp only [Bcorner, Int.cast_add, Int.cast_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    norm_num
  have hhE : hE_paper = fun _ ↦ 5 / 2 := by
    ext k; fin_cases k; simp [hE_paper, paperHeightReconE, ηstar, hBW0]; norm_num
  have hhW : hW_paper = fun _ ↦ 1 / 2 := by
    ext k; fin_cases k; simp [hW_paper, paperHeightReconW, ηstar, hBE1]; norm_num
  have hne_h : hE_paper ≠ hW_paper := by
    intro heq
    have h0 := congrFun heq 0
    rw [hhE, hhW] at h0
    norm_num at h0
  have hφ : IsPceBasis ρ φ :=
    (isPcePolyBasis_univariateJacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
      (K := 1) one_pos).eval_isPceBasis
  have hsingle : (fun _ : Fin 1 ↦ (1 : ℝ)) = Pi.single (zeroIdx hφ) 1 := by
    ext k; rw [Subsingleton.elim (zeroIdx hφ) k]; simp
  have hPhE : (pceMulMatrix ρ φ (stateHeight UE_paper)).PosDef := by
    rw [show stateHeight UE_paper = hE_paper from rfl, hhE,
      show (fun _ : Fin 1 ↦ (5 / 2 : ℝ)) = (5 / 2 : ℝ) • (fun _ ↦ 1) by ext; simp,
      pceMulMatrix_smul, hsingle, pceMulMatrix_single_zero hφ, one_smul]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hspd : cuSpeedXMinus ρ φ 1 UE_paper UW_paper < cuSpeedXPlus ρ φ 1 UE_paper UW_paper :=
    cuSpeedXMinus_lt_cuSpeedXPlus_of_left one_pos hPhE
  have hspd_ne : cuSpeedXPlus ρ φ 1 UE_paper UW_paper -
      cuSpeedXMinus ρ φ 1 UE_paper UW_paper ≠ 0 := (sub_pos.mpr hspd).ne'
  have hhE_pos : 0 < stateHeight UE_paper 0 := by simp [UE_paper, hhE]
  have hJ := hypSymmJ_finOne hφ one_pos (U := UE_paper) hhE_pos 1 0
  have hconj := hypSymmetrizer_conj_sgFluxXJac one_pos hPhE
  have hunit := isUnit_hypSymmetrizer_det one_pos hPhE (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)
  have ham_neg : cuSpeedXMinus ρ φ 1 UE_paper UW_paper < 0 := by
    have hmin_lt : minRealEigenvalue (sgFluxXJac ρ φ 1 UE_paper) < 0 := by
      rw [minRealEigenvalue_eq_iInf_of_diag hunit (hconj.trans hJ)]
      refine (ciInf_le (Set.finite_range _).bddBelow (2, 0)).trans_lt ?_
      simp only [UE_paper, stateQx_mkSgState, stateHeight_mkSgState, hhE]
      norm_num
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt hmin_lt
  have hap_pos : 0 < cuSpeedXPlus ρ φ 1 UE_paper UW_paper := by
    have hmax_pos : 0 < maxRealEigenvalue (sgFluxXJac ρ φ 1 UE_paper) := by
      rw [maxRealEigenvalue_eq_iSup_of_diag hunit (hconj.trans hJ)]
      refine lt_of_lt_of_le ?_ (le_ciSup (Set.finite_range _).bddAbove (0, 0))
      simp only [UE_paper, stateQx_mkSgState, stateHeight_mkSgState, hhE]
      norm_num
    exact hmax_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hmass : stateHeight F_half ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    have hFL : stateHeight (sgFluxX ρ φ 1 UE_paper) = 0 := by simp [UE_paper]
    have hFR : stateHeight (sgFluxX ρ φ 1 UW_paper) = 0 := by simp [UW_paper]
    simp only [F_half, cuNumFluxX_def, stateHeight_add, stateHeight_sub, stateHeight_smul,
      hFL, hFR, smul_zero, sub_zero, zero_add, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.zero_apply] at h0'
    have hdiff : stateHeight UW_paper 0 - stateHeight UE_paper 0 = -2 := by
      simp [UE_paper, UW_paper, hhE, hhW]; norm_num
    rw [hdiff, div_mul_eq_mul_div, div_eq_zero_iff] at h0'
    rcases h0' with hmul | hden
    · nlinarith
    · exact hspd_ne hden
  refine ⟨hne_h, hmass, fun hflux ↦ hmass ?_⟩
  simpa using congrArg stateHeight hflux

end BilinearBottomTopography

noncomputable section WellBalancedProperty

/-- Well-balanced source discretization $\overline{\boldsymbol{S}}_{i,j}$ `\eqref{eq:wbproperty}`
built from cell-average height `hbar`, edge-midpoint bottoms `BW`, `BE`, `BS`, `BN`, and mesh
widths `dx`, `dy`. -/
def wbSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (hbar BW BE BS BN : Fin K → ℝ) (dx dy : ℝ) :
    Fin 3 × Fin K → ℝ :=
  mkSgState 0
    ((-g) • (pceMulMatrix ρ φ hbar *ᵥ (dx⁻¹ • (BE - BW))))
    ((-g) • (pceMulMatrix ρ φ hbar *ᵥ (dy⁻¹ • (BN - BS))))

theorem wbSource_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (hbar BW BE BS BN : Fin K → ℝ) (dx dy : ℝ) :
    wbSource ρ φ g hbar BW BE BS BN dx dy = mkSgState 0
      ((-g) • (pceMulMatrix ρ φ hbar *ᵥ (dx⁻¹ • (BE - BW))))
      ((-g) • (pceMulMatrix ρ φ hbar *ᵥ (dy⁻¹ • (BN - BS)))) := rfl

@[simp, grind =] theorem stateHeight_wbSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (hbar BW BE BS BN : Fin K → ℝ) (dx dy : ℝ) :
    stateHeight (wbSource ρ φ g hbar BW BE BS BN dx dy) = 0 := rfl

@[simp, grind =] theorem stateQx_wbSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (hbar BW BE BS BN : Fin K → ℝ) (dx dy : ℝ) :
    stateQx (wbSource ρ φ g hbar BW BE BS BN dx dy) =
      (-g) • (pceMulMatrix ρ φ hbar *ᵥ (dx⁻¹ • (BE - BW))) := rfl

@[simp, grind =] theorem stateQy_wbSource {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} (φ : Fin K → Ω → ℝ) (g : ℝ) (hbar BW BE BS BN : Fin K → ℝ) (dx dy : ℝ) :
    stateQy (wbSource ρ φ g hbar BW BE BS BN dx dy) =
      (-g) • (pceMulMatrix ρ φ hbar *ᵥ (dy⁻¹ • (BN - BS))) := rfl

/-- Lake-at-rest $x$-interface numerical flux `\eqref{eq:sgxflux}`: when both reconstructed states
at $(x_{i+1/2}, y_j)$ have surface $\boldsymbol{\eta}^*$, zero discharge, and edge-consistent
height $\boldsymbol{\eta}^* - \boldsymbol{B}_{i+1/2,j}$ with $a^- < a^+$, `cuNumFluxX` reduces
to $(0, \frac{g}{2}\mathcal{P}(\boldsymbol{\eta}^* - \boldsymbol{B}_{i+1/2,j})
(\boldsymbol{\eta}^* - \boldsymbol{B}_{i+1/2,j}), 0)^\top$. -/
theorem cuNumFluxX_lakeAtRest {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (ηstar B_half : Fin K → ℝ)
    (hspd : cuSpeedXMinus ρ φ g (mkSgState (heightReconE ηstar B_half) 0 0)
      (mkSgState (heightReconW ηstar B_half) 0 0) <
      cuSpeedXPlus ρ φ g (mkSgState (heightReconE ηstar B_half) 0 0)
        (mkSgState (heightReconW ηstar B_half) 0 0)) :
    cuNumFluxX ρ φ g (mkSgState (heightReconE ηstar B_half) 0 0)
      (mkSgState (heightReconW ηstar B_half) 0 0) =
      mkSgState 0
        (((1 / 2 : ℝ) * g) •
          (pceMulMatrix ρ φ (ηstar - B_half) *ᵥ (ηstar - B_half))) 0 := by
  have heq : mkSgState (heightReconW ηstar B_half) (0 : Fin K → ℝ) 0 =
      mkSgState (heightReconE ηstar B_half) 0 0 := rfl
  rw [heq] at hspd ⊢
  rw [cuNumFluxX_self ρ φ g _ hspd, sgFluxX_lakeAtRest ρ φ g rfl]
  rfl

/-- Lake-at-rest $y$-interface numerical flux `\eqref{eq:sgyflux}`: when both reconstructed states
at $(x_i, y_{j+1/2})$ have surface $\boldsymbol{\eta}^*$, zero discharge, and edge-consistent
height $\boldsymbol{\eta}^* - \boldsymbol{B}_{i,j+1/2}$ with $b^- < b^+$, `cuNumFluxY` reduces
to $(0, 0, \frac{g}{2}\mathcal{P}(\boldsymbol{\eta}^* - \boldsymbol{B}_{i,j+1/2})
(\boldsymbol{\eta}^* - \boldsymbol{B}_{i,j+1/2}))^\top$. -/
theorem cuNumFluxY_lakeAtRest {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g : ℝ) (ηstar B_half : Fin K → ℝ)
    (hspd : cuSpeedYMinus ρ φ g (mkSgState (heightReconN ηstar B_half) 0 0)
      (mkSgState (heightReconS ηstar B_half) 0 0) <
      cuSpeedYPlus ρ φ g (mkSgState (heightReconN ηstar B_half) 0 0)
        (mkSgState (heightReconS ηstar B_half) 0 0)) :
    cuNumFluxY ρ φ g (mkSgState (heightReconN ηstar B_half) 0 0)
      (mkSgState (heightReconS ηstar B_half) 0 0) =
      mkSgState 0 0
        (((1 / 2 : ℝ) * g) •
          (pceMulMatrix ρ φ (ηstar - B_half) *ᵥ (ηstar - B_half))) := by
  have heq : mkSgState (heightReconS ηstar B_half) (0 : Fin K → ℝ) 0 =
      mkSgState (heightReconN ηstar B_half) 0 0 := rfl
  rw [heq] at hspd ⊢
  rw [cuNumFluxY_self ρ φ g _ hspd, sgFluxY_lakeAtRest ρ φ g rfl]
  rfl

private lemma pceMulMatrix_sq_sub_sq {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (u v : Fin K → ℝ) :
    pceMulMatrix ρ φ u *ᵥ u - pceMulMatrix ρ φ v *ᵥ v =
      pceMulMatrix ρ φ (u + v) *ᵥ (u - v) := by
  calc pceMulMatrix ρ φ u *ᵥ u - pceMulMatrix ρ φ v *ᵥ v
      = (pceMulMatrix ρ φ u *ᵥ u - pceMulMatrix ρ φ u *ᵥ v) +
          (pceMulMatrix ρ φ u *ᵥ v - pceMulMatrix ρ φ v *ᵥ v) := by abel
    _ = pceMulMatrix ρ φ u *ᵥ (u - v) + pceMulMatrix ρ φ (u - v) *ᵥ v := by
          rw [Matrix.mulVec_sub, pceMulMatrix_sub, Matrix.sub_mulVec]
    _ = pceMulMatrix ρ φ u *ᵥ (u - v) + pceMulMatrix ρ φ v *ᵥ (u - v) := by
          rw [pceMulMatrix_mulVec_comm ρ φ (u - v) v]
    _ = pceMulMatrix ρ φ (u + v) *ᵥ (u - v) := by
          rw [pceMulMatrix_add, Matrix.add_mulVec]

/-- Proposition 4.1 (`\label{eq:wbproperty}`, `\eqref{eq:wbsemi}`): under the stochastic
lake-at-rest state $\overline{\boldsymbol{\eta}}_{i,j} = \boldsymbol{\eta}^*$,
$\overline{\boldsymbol{q}^x}_{i,j} = \overline{\boldsymbol{q}^y}_{i,j} = \boldsymbol{0}$, and
$\overline{\boldsymbol{h}}_{i,j} = \boldsymbol{\eta}^* - \overline{\boldsymbol{B}}_{i,j}$ on a
continuous piecewise bilinear bottom topography with strict wave-speed separation at the four
edges of cell $\mathcal{C}_{i,j}$, the semi-discrete central-upwind residual with `wbSource`
vanishes identically. -/
theorem wellBalanced_centralUpwind {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) {K : ℕ}
    (φ : Fin K → Ω → ℝ) (g θ dx dy : ℝ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (ηstar : Fin K → ℝ)
    (etabar qxbar qybar : ℤ → ℤ → (Fin K → ℝ))
    (hetabar : ∀ p q, etabar p q = ηstar)
    (hqxbar : ∀ p q, qxbar p q = 0)
    (hqybar : ∀ p q, qybar p q = 0) (i j : ℤ) :
    let hbar : ℤ → ℤ → (Fin K → ℝ) := fun p q ↦ ηstar - bottomCellAvg dx dy Bcorner p q
    let Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ mkSgState (hbar p q) (qxbar p q) (qybar p q)
    let EtaBar : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ mkSgState (etabar p q) 0 0
    let UE : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconE (stateHeight (reconstructE θ dx EtaBar p q))
          (bottomMidE dx dy Bcorner p q))
        (stateQx (reconstructE θ dx Ubar p q)) (stateQy (reconstructE θ dx Ubar p q))
    let UW : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconW (stateHeight (reconstructW θ dx EtaBar p q))
          (bottomMidW dx dy Bcorner p q))
        (stateQx (reconstructW θ dx Ubar p q)) (stateQy (reconstructW θ dx Ubar p q))
    let UN : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconN (stateHeight (reconstructN θ dy EtaBar p q))
          (bottomMidN dx dy Bcorner p q))
        (stateQx (reconstructN θ dy Ubar p q)) (stateQy (reconstructN θ dy Ubar p q))
    let US : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconS (stateHeight (reconstructS θ dy EtaBar p q))
          (bottomMidS dx dy Bcorner p q))
        (stateQx (reconstructS θ dy Ubar p q)) (stateQy (reconstructS θ dy Ubar p q))
    let F_face : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ cuNumFluxX ρ φ g (UE p q) (UW (p + 1) q)
    let G_face : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ cuNumFluxY ρ φ g (UN p q) (US p (q + 1))
    let Sbar : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      wbSource ρ φ g (hbar p q) (bottomMidW dx dy Bcorner p q) (bottomMidE dx dy Bcorner p q)
        (bottomMidS dx dy Bcorner p q) (bottomMidN dx dy Bcorner p q) dx dy
    cuSpeedXMinus ρ φ g (UE i j) (UW (i + 1) j) <
        cuSpeedXPlus ρ φ g (UE i j) (UW (i + 1) j) →
      cuSpeedXMinus ρ φ g (UE (i - 1) j) (UW i j) <
        cuSpeedXPlus ρ φ g (UE (i - 1) j) (UW i j) →
      cuSpeedYMinus ρ φ g (UN i j) (US i (j + 1)) <
        cuSpeedYPlus ρ φ g (UN i j) (US i (j + 1)) →
      cuSpeedYMinus ρ φ g (UN i (j - 1)) (US i j) <
        cuSpeedYPlus ρ φ g (UN i (j - 1)) (US i j) →
      cuSemiDiscreteRhs dx dy F_face G_face Sbar i j = 0 := by
  intro hbar Ubar EtaBar UE UW UN US F_face G_face Sbar hxR hxL hyT hyB
  have hEtaE : ∀ p q, stateHeight (reconstructE θ dx EtaBar p q) = ηstar := fun p q ↦
    funext fun k ↦ reconstructE_apply_of_const_idx θ dx (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) p q
  have hEtaW : ∀ p q, stateHeight (reconstructW θ dx EtaBar p q) = ηstar := fun p q ↦
    funext fun k ↦ reconstructW_apply_of_const_idx θ dx (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) p q
  have hEtaN : ∀ p q, stateHeight (reconstructN θ dy EtaBar p q) = ηstar := fun p q ↦
    funext fun k ↦ reconstructN_apply_of_const_idx θ dy (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) p q
  have hEtaS : ∀ p q, stateHeight (reconstructS θ dy EtaBar p q) = ηstar := fun p q ↦
    funext fun k ↦ reconstructS_apply_of_const_idx θ dy (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) p q
  have hUE_eq : ∀ p q, UE p q =
      mkSgState (heightReconE ηstar (bottomMidE dx dy Bcorner p q)) 0 0 := fun p q ↦ by
    refine sgState_ext ?_ ?_ ?_
    · simp [UE, hEtaE]
    · ext k
      exact reconstructE_apply_of_const_idx θ dx (idx := (1, k))
        (fun r s ↦ by simp [Ubar, hqxbar]) p q
    · ext k
      exact reconstructE_apply_of_const_idx θ dx (idx := (2, k))
        (fun r s ↦ by simp [Ubar, hqybar]) p q
  have hUW_eq : ∀ p q, UW p q =
      mkSgState (heightReconW ηstar (bottomMidW dx dy Bcorner p q)) 0 0 := fun p q ↦ by
    refine sgState_ext ?_ ?_ ?_
    · simp [UW, hEtaW]
    · ext k
      exact reconstructW_apply_of_const_idx θ dx (idx := (1, k))
        (fun r s ↦ by simp [Ubar, hqxbar]) p q
    · ext k
      exact reconstructW_apply_of_const_idx θ dx (idx := (2, k))
        (fun r s ↦ by simp [Ubar, hqybar]) p q
  have hUN_eq : ∀ p q, UN p q =
      mkSgState (heightReconN ηstar (bottomMidN dx dy Bcorner p q)) 0 0 := fun p q ↦ by
    refine sgState_ext ?_ ?_ ?_
    · simp [UN, hEtaN]
    · ext k
      exact reconstructN_apply_of_const_idx θ dy (idx := (1, k))
        (fun r s ↦ by simp [Ubar, hqxbar]) p q
    · ext k
      exact reconstructN_apply_of_const_idx θ dy (idx := (2, k))
        (fun r s ↦ by simp [Ubar, hqybar]) p q
  have hUS_eq : ∀ p q, US p q =
      mkSgState (heightReconS ηstar (bottomMidS dx dy Bcorner p q)) 0 0 := fun p q ↦ by
    refine sgState_ext ?_ ?_ ?_
    · simp [US, hEtaS]
    · ext k
      exact reconstructS_apply_of_const_idx θ dy (idx := (1, k))
        (fun r s ↦ by simp [Ubar, hqxbar]) p q
    · ext k
      exact reconstructS_apply_of_const_idx θ dy (idx := (2, k))
        (fun r s ↦ by simp [Ubar, hqybar]) p q
  have hFR : F_face i j = mkSgState 0 (((1 / 2 : ℝ) * g) •
      (pceMulMatrix ρ φ (ηstar - bottomMidE dx dy Bcorner i j) *ᵥ
        (ηstar - bottomMidE dx dy Bcorner i j))) 0 := by
    have hspd' : cuSpeedXMinus ρ φ g
        (mkSgState (heightReconE ηstar (bottomMidE dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconW ηstar (bottomMidE dx dy Bcorner i j)) 0 0) <
        cuSpeedXPlus ρ φ g
        (mkSgState (heightReconE ηstar (bottomMidE dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconW ηstar (bottomMidE dx dy Bcorner i j)) 0 0) := by
      simpa only [hUE_eq, hUW_eq, bottomMidE_eq_bottomMidW_succ hdx hdy] using hxR
    simpa only [F_face, hUE_eq, hUW_eq, bottomMidE_eq_bottomMidW_succ hdx hdy] using
      cuNumFluxX_lakeAtRest ρ φ g ηstar (bottomMidE dx dy Bcorner i j) hspd'
  have hFL : F_face (i - 1) j = mkSgState 0 (((1 / 2 : ℝ) * g) •
      (pceMulMatrix ρ φ (ηstar - bottomMidW dx dy Bcorner i j) *ᵥ
        (ηstar - bottomMidW dx dy Bcorner i j))) 0 := by
    have hcont : bottomMidE dx dy Bcorner (i - 1) j = bottomMidW dx dy Bcorner i j := by
      simpa using bottomMidE_eq_bottomMidW_succ hdx hdy Bcorner (i - 1) j
    have hspd' : cuSpeedXMinus ρ φ g
        (mkSgState (heightReconE ηstar (bottomMidW dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconW ηstar (bottomMidW dx dy Bcorner i j)) 0 0) <
        cuSpeedXPlus ρ φ g
        (mkSgState (heightReconE ηstar (bottomMidW dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconW ηstar (bottomMidW dx dy Bcorner i j)) 0 0) := by
      simpa only [hUE_eq, hUW_eq, sub_add_cancel, hcont] using hxL
    simpa only [F_face, hUE_eq, hUW_eq, sub_add_cancel, hcont] using
      cuNumFluxX_lakeAtRest ρ φ g ηstar (bottomMidW dx dy Bcorner i j) hspd'
  have hGT : G_face i j = mkSgState 0 0 (((1 / 2 : ℝ) * g) •
      (pceMulMatrix ρ φ (ηstar - bottomMidN dx dy Bcorner i j) *ᵥ
        (ηstar - bottomMidN dx dy Bcorner i j))) := by
    have hspd' : cuSpeedYMinus ρ φ g
        (mkSgState (heightReconN ηstar (bottomMidN dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconS ηstar (bottomMidN dx dy Bcorner i j)) 0 0) <
        cuSpeedYPlus ρ φ g
        (mkSgState (heightReconN ηstar (bottomMidN dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconS ηstar (bottomMidN dx dy Bcorner i j)) 0 0) := by
      simpa only [hUN_eq, hUS_eq, bottomMidN_eq_bottomMidS_succ hdx hdy] using hyT
    simpa only [G_face, hUN_eq, hUS_eq, bottomMidN_eq_bottomMidS_succ hdx hdy] using
      cuNumFluxY_lakeAtRest ρ φ g ηstar (bottomMidN dx dy Bcorner i j) hspd'
  have hGB : G_face i (j - 1) = mkSgState 0 0 (((1 / 2 : ℝ) * g) •
      (pceMulMatrix ρ φ (ηstar - bottomMidS dx dy Bcorner i j) *ᵥ
        (ηstar - bottomMidS dx dy Bcorner i j))) := by
    have hcont : bottomMidN dx dy Bcorner i (j - 1) = bottomMidS dx dy Bcorner i j := by
      simpa using bottomMidN_eq_bottomMidS_succ hdx hdy Bcorner i (j - 1)
    have hspd' : cuSpeedYMinus ρ φ g
        (mkSgState (heightReconN ηstar (bottomMidS dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconS ηstar (bottomMidS dx dy Bcorner i j)) 0 0) <
        cuSpeedYPlus ρ φ g
        (mkSgState (heightReconN ηstar (bottomMidS dx dy Bcorner i j)) 0 0)
        (mkSgState (heightReconS ηstar (bottomMidS dx dy Bcorner i j)) 0 0) := by
      simpa only [hUN_eq, hUS_eq, sub_add_cancel, hcont] using hyB
    simpa only [G_face, hUN_eq, hUS_eq, sub_add_cancel, hcont] using
      cuNumFluxY_lakeAtRest ρ φ g ηstar (bottomMidS dx dy Bcorner i j) hspd'
  set BE := bottomMidE dx dy Bcorner i j
  set BW := bottomMidW dx dy Bcorner i j
  set BN := bottomMidN dx dy Bcorner i j
  set BS := bottomMidS dx dy Bcorner i j
  have hsumX : (ηstar - BE) + (ηstar - BW) = (2 : ℝ) • hbar i j := by
    have hB := two_smul_bottomCellAvg_eq_midE_add_midW hdx hdy Bcorner i j
    dsimp only [hbar, BE, BW]
    rw [smul_sub, hB]
    module
  have hsubX : (ηstar - BE) - (ηstar - BW) = -(BE - BW) := by module
  have hsumY : (ηstar - BN) + (ηstar - BS) = (2 : ℝ) • hbar i j := by
    have hB := two_smul_bottomCellAvg_eq_midN_add_midS hdx hdy Bcorner i j
    dsimp only [hbar, BN, BS]
    rw [smul_sub, hB]
    module
  have hsubY : (ηstar - BN) - (ηstar - BS) = -(BN - BS) := by module
  have hbalX : -(dx⁻¹ • (((1 / 2 : ℝ) * g) •
      (pceMulMatrix ρ φ (ηstar - BE) *ᵥ (ηstar - BE)) -
      ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (ηstar - BW) *ᵥ (ηstar - BW)))) +
      (-g) • (pceMulMatrix ρ φ (hbar i j) *ᵥ (dx⁻¹ • (BE - BW))) = 0 := by
    rw [← smul_sub, pceMulMatrix_sq_sub_sq, hsumX, hsubX, pceMulMatrix_smul,
      Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg, Matrix.mulVec_smul,
      smul_neg, smul_smul, smul_smul, smul_neg, neg_neg, smul_smul]
    have hsc : dx⁻¹ * (1 / 2 * g * (2 : ℝ)) = g * dx⁻¹ := by ring
    rw [hsc]
    module
  have hbalY : -(dy⁻¹ • (((1 / 2 : ℝ) * g) •
      (pceMulMatrix ρ φ (ηstar - BN) *ᵥ (ηstar - BN)) -
      ((1 / 2 : ℝ) * g) • (pceMulMatrix ρ φ (ηstar - BS) *ᵥ (ηstar - BS)))) +
      (-g) • (pceMulMatrix ρ φ (hbar i j) *ᵥ (dy⁻¹ • (BN - BS))) = 0 := by
    rw [← smul_sub, pceMulMatrix_sq_sub_sq, hsumY, hsubY, pceMulMatrix_smul,
      Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg, Matrix.mulVec_smul,
      smul_neg, smul_smul, smul_smul, smul_neg, neg_neg, smul_smul]
    have hsc : dy⁻¹ * (1 / 2 * g * (2 : ℝ)) = g * dy⁻¹ := by ring
    rw [hsc]
    module
  rw [cuSemiDiscreteRhs_def, hFR, hFL, hGT, hGB]
  dsimp only [Sbar, wbSource_def]
  refine sgState_ext (by simp) ?_ ?_ <;>
    simp only [stateQx_add, stateQx_sub, stateQx_neg, stateQx_smul,
      stateQy_add, stateQy_sub, stateQy_neg, stateQy_smul,
      stateQx_mkSgState, stateQy_mkSgState,
      smul_zero, sub_self, neg_zero, sub_zero, zero_sub]
  · exact hbalX
  · exact hbalY

/-- Well-balanced lake-at-rest equilibrium deduced directly from `0 < g`, `K > 0`, and positive
definiteness of $\mathcal{P}(\boldsymbol{\eta}^* - \boldsymbol{B})$ at the four edge midpoints of
cell $\mathcal{C}_{i,j}$. -/
theorem wellBalanced_centralUpwind_of_posDef {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    {K : ℕ} [NeZero K] (φ : Fin K → Ω → ℝ) {g : ℝ} (hg : 0 < g)
    {θ dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Bcorner : ℤ → ℤ → (Fin K → ℝ)) (ηstar : Fin K → ℝ)
    (etabar qxbar qybar : ℤ → ℤ → (Fin K → ℝ))
    (hetabar : ∀ p q, etabar p q = ηstar)
    (hqxbar : ∀ p q, qxbar p q = 0)
    (hqybar : ∀ p q, qybar p q = 0) (i j : ℤ)
    (hPhE : (pceMulMatrix ρ φ (ηstar - bottomMidE dx dy Bcorner i j)).PosDef)
    (hPhW : (pceMulMatrix ρ φ (ηstar - bottomMidW dx dy Bcorner i j)).PosDef)
    (hPhN : (pceMulMatrix ρ φ (ηstar - bottomMidN dx dy Bcorner i j)).PosDef)
    (hPhS : (pceMulMatrix ρ φ (ηstar - bottomMidS dx dy Bcorner i j)).PosDef) :
    let hbar : ℤ → ℤ → (Fin K → ℝ) := fun p q ↦ ηstar - bottomCellAvg dx dy Bcorner p q
    let Ubar : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ mkSgState (hbar p q) (qxbar p q) (qybar p q)
    let EtaBar : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ mkSgState (etabar p q) 0 0
    let UE : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconE (stateHeight (reconstructE θ dx EtaBar p q))
          (bottomMidE dx dy Bcorner p q))
        (stateQx (reconstructE θ dx Ubar p q)) (stateQy (reconstructE θ dx Ubar p q))
    let UW : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconW (stateHeight (reconstructW θ dx EtaBar p q))
          (bottomMidW dx dy Bcorner p q))
        (stateQx (reconstructW θ dx Ubar p q)) (stateQy (reconstructW θ dx Ubar p q))
    let UN : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconN (stateHeight (reconstructN θ dy EtaBar p q))
          (bottomMidN dx dy Bcorner p q))
        (stateQx (reconstructN θ dy Ubar p q)) (stateQy (reconstructN θ dy Ubar p q))
    let US : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      mkSgState (heightReconS (stateHeight (reconstructS θ dy EtaBar p q))
          (bottomMidS dx dy Bcorner p q))
        (stateQx (reconstructS θ dy Ubar p q)) (stateQy (reconstructS θ dy Ubar p q))
    let F_face : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ cuNumFluxX ρ φ g (UE p q) (UW (p + 1) q)
    let G_face : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦ cuNumFluxY ρ φ g (UN p q) (US p (q + 1))
    let Sbar : ℤ → ℤ → (Fin 3 × Fin K → ℝ) := fun p q ↦
      wbSource ρ φ g (hbar p q) (bottomMidW dx dy Bcorner p q) (bottomMidE dx dy Bcorner p q)
        (bottomMidS dx dy Bcorner p q) (bottomMidN dx dy Bcorner p q) dx dy
    cuSemiDiscreteRhs dx dy F_face G_face Sbar i j = 0 := by
  intro hbar Ubar EtaBar UE UW UN US F_face G_face Sbar
  have hEtaE : stateHeight (reconstructE θ dx EtaBar i j) = ηstar :=
    funext fun k ↦ reconstructE_apply_of_const_idx θ dx (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) i j
  have hEtaW : stateHeight (reconstructW θ dx EtaBar i j) = ηstar :=
    funext fun k ↦ reconstructW_apply_of_const_idx θ dx (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) i j
  have hEtaN : stateHeight (reconstructN θ dy EtaBar i j) = ηstar :=
    funext fun k ↦ reconstructN_apply_of_const_idx θ dy (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) i j
  have hEtaS : stateHeight (reconstructS θ dy EtaBar i j) = ηstar :=
    funext fun k ↦ reconstructS_apply_of_const_idx θ dy (idx := (0, k))
      (fun r s ↦ by simp [EtaBar, hetabar]) i j
  have hUE_ij : stateHeight (UE i j) = ηstar - bottomMidE dx dy Bcorner i j := by
    simp [UE, hEtaE, heightReconE]
  have hUW_ij : stateHeight (UW i j) = ηstar - bottomMidW dx dy Bcorner i j := by
    simp [UW, hEtaW, heightReconW]
  have hUN_ij : stateHeight (UN i j) = ηstar - bottomMidN dx dy Bcorner i j := by
    simp [UN, hEtaN, heightReconN]
  have hUS_ij : stateHeight (US i j) = ηstar - bottomMidS dx dy Bcorner i j := by
    simp [US, hEtaS, heightReconS]
  exact wellBalanced_centralUpwind ρ φ g θ dx dy hdx hdy Bcorner ηstar etabar qxbar qybar
    hetabar hqxbar hqybar i j
    (cuSpeedXMinus_lt_cuSpeedXPlus_of_left hg (hUE_ij ▸ hPhE))
    (cuSpeedXMinus_lt_cuSpeedXPlus_of_right hg (hUW_ij ▸ hPhW))
    (cuSpeedYMinus_lt_cuSpeedYPlus_of_bottom hg (hUN_ij ▸ hPhN))
    (cuSpeedYMinus_lt_cuSpeedYPlus_of_top hg (hUS_ij ▸ hPhS))

private lemma posDef_pceMulMatrix_legendre_two_seven_fourths :
    (pceMulMatrix (jacobiMeasureOne 0 0)
      (fun k ζ ↦ (univariateJacobiBasis 0 0 2 k).eval ζ) ![7 / 4, 1 / 2]).PosDef := by
  refine posDef_pceMulMatrix_of_gaussJacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
    (K := 2) (M := 2) (by norm_num) (by norm_num) ![7 / 4, 1 / 2] fun m ↦ ?_
  have hx : Polynomial.jacobiZero 0 0 2 m ∈ Set.Ioo (-1 : ℝ) 1 :=
    Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) 2 m
  have hp0 : (orthoJacobiPoly 0 0 0).eval (Polynomial.jacobiZero 0 0 2 m) = 1 := by
    simp [orthoJacobiPoly_zero (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0)]
  have hp1 : (orthoJacobiPoly 0 0 1).eval (Polynomial.jacobiZero 0 0 2 m) =
      Real.sqrt 3 * Polynomial.jacobiZero 0 0 2 m := by
    rw [orthoJacobiPoly_def, Polynomial.jacobiNormSq_zero_zero 0,
      Polynomial.jacobiNormSq_zero_zero 1, Polynomial.jacobiPoly_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    norm_num
  have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hp0, hp1, mul_one]
  nlinarith [hx.1, hx.2, hsq, Real.sqrt_nonneg 3]

/-- Non-vacuity witness on a genuine $K = 2$ Legendre state with non-flat bilinear topography:
for $\boldsymbol{\eta}^* = (2, 3/4)^\top$ and corner bottom topography
$B_{0,0} = (1/2, 1/4)^\top$ vs $B_{p,q} = (0, 1/4)^\top$ elsewhere ($\Delta x = \Delta y = 1$,
$g = 1$, $\theta = 1$), the bottom topography is non-flat across cell $(0, 0)$
($\boldsymbol{B}_{-1/2,0} \neq \boldsymbol{B}_{1/2,0}$ and
$\boldsymbol{B}_{0,-1/2} \neq \boldsymbol{B}_{0,1/2}$), yet `cuSemiDiscreteRhs` with `wbSource`
vanishes identically at $(0, 0)$. -/
theorem wellBalanced_legendre_two_witness :
    let ρ : Measure (Fin 1 → ℝ) := jacobiMeasureOne 0 0
    let φ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun k ζ ↦ (univariateJacobiBasis 0 0 2 k).eval ζ
    let Bcorner : ℤ → ℤ → (Fin 2 → ℝ) := fun p q ↦
      ![if p = 0 ∧ q = 0 then (1 / 2 : ℝ) else 0, 1 / 4]
    let ηstar : Fin 2 → ℝ := ![2, 3 / 4]
    let hbar : ℤ → ℤ → (Fin 2 → ℝ) := fun p q ↦ ηstar - bottomCellAvg 1 1 Bcorner p q
    let Ubar : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦ mkSgState (hbar p q) 0 0
    let EtaBar : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun _ _ ↦ mkSgState ηstar 0 0
    let UE : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦
      mkSgState (heightReconE (stateHeight (reconstructE 1 1 EtaBar p q))
          (bottomMidE 1 1 Bcorner p q))
        (stateQx (reconstructE 1 1 Ubar p q)) (stateQy (reconstructE 1 1 Ubar p q))
    let UW : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦
      mkSgState (heightReconW (stateHeight (reconstructW 1 1 EtaBar p q))
          (bottomMidW 1 1 Bcorner p q))
        (stateQx (reconstructW 1 1 Ubar p q)) (stateQy (reconstructW 1 1 Ubar p q))
    let UN : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦
      mkSgState (heightReconN (stateHeight (reconstructN 1 1 EtaBar p q))
          (bottomMidN 1 1 Bcorner p q))
        (stateQx (reconstructN 1 1 Ubar p q)) (stateQy (reconstructN 1 1 Ubar p q))
    let US : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦
      mkSgState (heightReconS (stateHeight (reconstructS 1 1 EtaBar p q))
          (bottomMidS 1 1 Bcorner p q))
        (stateQx (reconstructS 1 1 Ubar p q)) (stateQy (reconstructS 1 1 Ubar p q))
    let F_face : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦ cuNumFluxX ρ φ 1 (UE p q) (UW (p + 1) q)
    let G_face : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦ cuNumFluxY ρ φ 1 (UN p q) (US p (q + 1))
    let Sbar : ℤ → ℤ → (Fin 3 × Fin 2 → ℝ) := fun p q ↦
      wbSource ρ φ 1 (hbar p q) (bottomMidW 1 1 Bcorner p q) (bottomMidE 1 1 Bcorner p q)
        (bottomMidS 1 1 Bcorner p q) (bottomMidN 1 1 Bcorner p q) 1 1
    bottomMidW 1 1 Bcorner 0 0 ≠ bottomMidE 1 1 Bcorner 0 0 ∧
      bottomMidS 1 1 Bcorner 0 0 ≠ bottomMidN 1 1 Bcorner 0 0 ∧
      cuSemiDiscreteRhs 1 1 F_face G_face Sbar 0 0 = 0 := by
  intro ρ φ Bcorner ηstar hbar Ubar EtaBar UE UW UN US F_face G_face Sbar
  have hBE : bottomMidE 1 1 Bcorner 0 0 = ![0, 1 / 4] := by
    ext k; fin_cases k <;>
      simp [bottomMidE_eq_avg one_ne_zero one_ne_zero, Bcorner]; norm_num
  have hBW : bottomMidW 1 1 Bcorner 0 0 = ![1 / 4, 1 / 4] := by
    ext k; fin_cases k <;>
      simp [bottomMidW_eq_avg 1 one_ne_zero, Bcorner] <;> norm_num
  have hBN : bottomMidN 1 1 Bcorner 0 0 = ![0, 1 / 4] := by
    ext k; fin_cases k <;>
      simp [bottomMidN_eq_avg one_ne_zero one_ne_zero, Bcorner]; norm_num
  have hBS : bottomMidS 1 1 Bcorner 0 0 = ![1 / 4, 1 / 4] := by
    ext k; fin_cases k <;>
      simp [bottomMidS_eq_avg one_ne_zero 1, Bcorner] <;> norm_num
  have hEW_ne : bottomMidW 1 1 Bcorner 0 0 ≠ bottomMidE 1 1 Bcorner 0 0 := by
    intro h; have h0 := congrFun h 0; rw [hBW, hBE] at h0; norm_num at h0
  have hSN_ne : bottomMidS 1 1 Bcorner 0 0 ≠ bottomMidN 1 1 Bcorner 0 0 := by
    intro h; have h0 := congrFun h 0; rw [hBS, hBN] at h0; norm_num at h0
  have hhE : ηstar - bottomMidE 1 1 Bcorner 0 0 = ![2, 1 / 2] := by
    ext k; fin_cases k <;> simp [ηstar, hBE]; norm_num
  have hhW : ηstar - bottomMidW 1 1 Bcorner 0 0 = ![7 / 4, 1 / 2] := by
    ext k; fin_cases k <;> simp [ηstar, hBW] <;> norm_num
  have hhN : ηstar - bottomMidN 1 1 Bcorner 0 0 = ![2, 1 / 2] := by
    ext k; fin_cases k <;> simp [ηstar, hBN]; norm_num
  have hhS : ηstar - bottomMidS 1 1 Bcorner 0 0 = ![7 / 4, 1 / 2] := by
    ext k; fin_cases k <;> simp [ηstar, hBS] <;> norm_num
  have hPhE : (pceMulMatrix ρ φ (ηstar - bottomMidE 1 1 Bcorner 0 0)).PosDef := by
    rw [hhE]; exact posDef_pceMulMatrix_legendre_two_witness
  have hPhW : (pceMulMatrix ρ φ (ηstar - bottomMidW 1 1 Bcorner 0 0)).PosDef := by
    rw [hhW]; exact posDef_pceMulMatrix_legendre_two_seven_fourths
  have hPhN : (pceMulMatrix ρ φ (ηstar - bottomMidN 1 1 Bcorner 0 0)).PosDef := by
    rw [hhN]; exact posDef_pceMulMatrix_legendre_two_witness
  have hPhS : (pceMulMatrix ρ φ (ηstar - bottomMidS 1 1 Bcorner 0 0)).PosDef := by
    rw [hhS]; exact posDef_pceMulMatrix_legendre_two_seven_fourths
  exact ⟨hEW_ne, hSN_ne, wellBalanced_centralUpwind_of_posDef ρ φ one_pos one_ne_zero one_ne_zero
    Bcorner ηstar (fun _ _ ↦ ηstar) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 0 hPhE hPhW hPhN hPhS⟩

end WellBalancedProperty

end Papers.arxiv_2104_11268
