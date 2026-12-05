module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ling Zou, "Understand Slope Limiter - Graphically", arXiv:2102.04435,
https://arxiv.org/abs/2102.04435 (source dated 2021-02-08). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2102_04435.FiniteVolumeREA
public import Papers.arxiv_2102_04435.NonuniformMesh
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Taylor

/-!
# Non-Uniform REA Stability, $C^2$ Taylor Accuracy, and Joint Non-Vacuity Witness

Formalization of non-uniform piecewise linear finite-volume reconstruction, the 3-step
Reconstruct-Evolve-Average (REA) scheme on arbitrary non-uniform meshes, unconditional Harten
total-variation-diminishing (TVD) stability and discrete maximum principle (DMP) for
`IsNonuniformTVD` and `IsNonuniformHighResTVD` slope limiters, smooth $C^2$ Taylor truncation and
second-order pointwise reconstruction bounds on non-uniform meshes, and a concrete joint
non-vacuity witness on `nonuniformTwoStepGrid` using `repairedBergerVanLeer`.

## Main declarations

- **Non-uniform cell average, piecewise linear reconstruction, and 3-step REA**:
  `nonuniformCellAverageInt`, `nonuniformCellAverageInt_def`, `nonuniformCellAverageInt_const`,
  `nonuniformCellAverageInt_affine`, `nonuniformCellAverageInt_cellLeftEdge`,
  `nonuniformPiecewiseLinear`, `nonuniformPiecewiseLinear_def`,
  `nonuniformPiecewiseLinear_eq_on_Ico`, `nonuniformPiecewiseLinear_cellCenter`,
  `nonuniformPiecewiseLinear_zero_slope`, `nonuniformPiecewiseLinear_const`,
  `nonuniformPiecewiseLinear_affine`, `nonuniformPiecewiseLinear_cellLeftEdge`,
  `nonuniformCellAverageInt_nonuniformPiecewiseLinear`, `nonuniformREAStep`,
  `nonuniformREAStep_def`, `nonuniformREAStep_cellLeftEdge`, `nonuniformREAStep_eq`,
  `nonuniformREAStep_zero_slope`, `nonuniformREAStep_const`, `nonuniformREAStep_affine`.
- **Non-uniform Harten TVD, discrete maximum principle, and affine exactness**:
  `hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformTVD`,
  `discreteTotalVariation_nonuniformREAStep_le`,
  `nonuniformREAStep_mem_Icc_of_isNonuniformTVD`,
  `hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformHighResTVD`,
  `discreteTotalVariation_nonuniformREAStep_le_of_isNonuniformHighResTVD`,
  `nonuniformREAStep_mem_Icc_of_isNonuniformHighResTVD`,
  `nonuniformREAStep_limitedSlopeNonuniform_affine`, and cellwise family counterparts
  `hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformTVD_local`,
  `discreteTotalVariation_nonuniformREAStep_le_local`,
  `nonuniformREAStep_mem_Icc_of_isNonuniformTVD_local`,
  `hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformHighResTVD_local`,
  `discreteTotalVariation_nonuniformREAStep_le_of_isNonuniformHighResTVD_local`,
  `nonuniformREAStep_mem_Icc_of_isNonuniformHighResTVD_local`,
  `nonuniformREAStep_limitedSlopeNonuniform_affine_local`.
- **Smooth $C^2$ Taylor accuracy on arbitrary non-uniform meshes**:
  `nonuniformCellAverageInt_sub_cellCenter_le`, `abs_nonuniformRefSlope_sub_deriv_le`,
  `abs_nonuniformSlopeMinus_sub_deriv_le`, `abs_nonuniformSlopePlus_sub_deriv_le`,
  `abs_nonuniformReconstruction_sub_le`, `abs_nonuniformRefSlope_reconstruction_sub_le`,
  `limitedSlopeNonuniform_mem_uIcc_of_isNonuniformHighResTVD`,
  `abs_limitedSlopeNonuniform_sub_deriv_le`,
  `abs_nonuniformPiecewiseLinear_limitedSlopeNonuniform_sub_le`.
- **Joint non-vacuity witness**:
  `one_le_nonuniformCellWidth_nonuniformTwoStepGrid`,
  `hasBoundedDiscreteTV_nonuniformREAStep_twoStepGrid_repairedBergerVanLeer`,
  `discreteTotalVariation_nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_le`,
  `nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_mem_Icc`,
  `nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_affine`,
  `discreteTotalVariation_nonuniformREAStep_twoStepGrid_unitStep_le`.

## Source correspondence

- `slope-limiter-arxiv.tex` (`arXiv:2102.04435`, Sections 2--4):
  extends the uniform-mesh REA algorithm, local mass conservation, Harten TVD/DMP bounds, affine
  exactness, and $C^2$ smoothness estimates to general strictly increasing non-uniform grids
  `xEdge : ℤ → ℝ` and Conjecture 1 high-resolution TVD limiters, instantiated jointly on
  `nonuniformTwoStepGrid` with `repairedBergerVanLeer`.

## Formalization Notes

None. For rigorous formalization: (1) single-cell non-uniform REA uses positive-advection CFL
bounds $0 \le a\,\Delta t \le \Delta x_k$; (2) cellwise limiter theorems take either a uniform
`φ : ℝ → ℝ` or a cell-indexed family `φ : ℤ → ℝ → ℝ` (needed for stretching-dependent limiters
such as `repairedBergerVanLeer`); and (3) for any `IsNonuniformHighResTVD` limiter, the limited
slope lies in `Set.uIcc (nonuniformSlopeMinus xEdge U i) (nonuniformSlopePlus xEdge U i)` across
all stencils without needing `locIndicator U i ∈ [f_1, f_3]`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04435

open NumericalAnalysis.FiniteVolume

/-! ### Non-Uniform Cell Average, Piecewise Linear Reconstruction, and 3-Step REA -/

section NonuniformREA

private lemma integral_const_add_mul_sub (a b x₀ c m : ℝ) :
    ∫ x in a..b, (c + m * (x - x₀)) =
      c * (b - a) + m * (b - a) * ((a + b) / 2 - x₀) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ c * y + m * (y - x₀) ^ 2 / 2) (c + m * (x - x₀)) x := by
    intro x _
    have h1 : HasDerivAt (fun y ↦ c * y) c x :=
      ((hasDerivAt_id x).const_mul c).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ m * (y - x₀) ^ 2 / 2) (m * (x - x₀)) x := by
      have hsub : HasDerivAt (fun y ↦ y - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hsq : HasDerivAt (fun y ↦ (y - x₀) ^ 2) (2 * (x - x₀)) x :=
        ((hsub.mul hsub).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ sq (y - x₀))).congr_deriv (by ring)
      exact ((hsq.const_mul m).div_const 2).congr_deriv (by ring)
    exact h1.add h2
  have hint : IntervalIntegrable (fun x ↦ c + m * (x - x₀)) MeasureTheory.volume a b :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

/-- Exact cell average
$\frac{1}{\Delta x_j}\int_{x_{j-1/2}}^{x_{j+1/2}} u(x)\,dx$ on non-uniform grid `xEdge`. -/
noncomputable def nonuniformCellAverageInt (xEdge : ℤ → ℝ) (u : ℝ → ℝ) (j : ℤ) : ℝ :=
  (nonuniformCellWidth xEdge j)⁻¹ * ∫ x in xEdge j..xEdge (j + 1), u x

theorem nonuniformCellAverageInt_def (xEdge : ℤ → ℝ) (u : ℝ → ℝ) (j : ℤ) :
    nonuniformCellAverageInt xEdge u j =
      (nonuniformCellWidth xEdge j)⁻¹ * ∫ x in xEdge j..xEdge (j + 1), u x := rfl

@[simp]
theorem nonuniformCellAverageInt_const {xEdge : ℤ → ℝ} {j : ℤ}
    (hw : nonuniformCellWidth xEdge j ≠ 0) (c : ℝ) :
    nonuniformCellAverageInt xEdge (fun _ ↦ c) j = c := by
  rw [nonuniformCellAverageInt_def, intervalIntegral.integral_const, smul_eq_mul,
    ← nonuniformCellWidth_def, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- Exact cell average of an affine function $x \mapsto m x + c$ on cell $j$ when
$\Delta x_j \neq 0$. -/
theorem nonuniformCellAverageInt_affine {xEdge : ℤ → ℝ} {j : ℤ}
    (hw : nonuniformCellWidth xEdge j ≠ 0) (m c : ℝ) :
    nonuniformCellAverageInt xEdge (fun x ↦ m * x + c) j =
      m * nonuniformCellCenter xEdge j + c := by
  rw [nonuniformCellAverageInt_def]
  have hint :
      ∫ x in xEdge j..xEdge (j + 1), (m * x + c) =
        ∫ x in xEdge j..xEdge (j + 1), (c + m * (x - 0)) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hint, integral_const_add_mul_sub, ← nonuniformCellWidth_def, ← nonuniformCellCenter_def,
    sub_zero]
  field_simp [hw]
  ring

@[simp]
theorem nonuniformCellAverageInt_cellLeftEdge (dx : ℝ) (u : ℝ → ℝ) (j : ℤ) :
    nonuniformCellAverageInt (cellLeftEdge dx) u j = cellAverageInt dx u j := by
  rw [nonuniformCellAverageInt_def, nonuniformCellWidth_cellLeftEdge, cellAverageInt_def,
    smul_eq_mul, cellRightEdge_eq_succ_cellLeftEdge]

/-- Non-uniform piecewise linear reconstruction
$\tilde{u}(x) = U_j + s_j (x - x_j)$ on cell $j = \mathrm{nonuniformCellIndex}(x_{\mathrm{edge}},
x)$ containing $x$. -/
noncomputable def nonuniformPiecewiseLinear (xEdge : ℤ → ℝ) (U s : ℤ → ℝ) (x : ℝ) : ℝ :=
  U (nonuniformCellIndex xEdge x) +
    s (nonuniformCellIndex xEdge x) *
      (x - nonuniformCellCenter xEdge (nonuniformCellIndex xEdge x))

theorem nonuniformPiecewiseLinear_def (xEdge : ℤ → ℝ) (U s : ℤ → ℝ) (x : ℝ) :
    nonuniformPiecewiseLinear xEdge U s x =
      U (nonuniformCellIndex xEdge x) +
        s (nonuniformCellIndex xEdge x) *
          (x - nonuniformCellCenter xEdge (nonuniformCellIndex xEdge x)) := rfl

/-- On each half-open cell $[x_{j-1/2}, x_{j+1/2})$ for strictly increasing edges,
`nonuniformPiecewiseLinear` reduces to the affine branch $U_j + s_j (x - x_j)$. -/
theorem nonuniformPiecewiseLinear_eq_on_Ico {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (U s : ℤ → ℝ) {j : ℤ} {x : ℝ} (hx : x ∈ Set.Ico (xEdge j) (xEdge (j + 1))) :
    nonuniformPiecewiseLinear xEdge U s x = U j + s j * (x - nonuniformCellCenter xEdge j) := by
  have hj : j = nonuniformCellIndex xEdge x :=
    eq_nonuniformCellIndex_of_isNonuniformCellIndex hmono
      ((isNonuniformCellIndex_mem_Ico xEdge x j).mpr hx)
  rw [nonuniformPiecewiseLinear_def, ← hj]

/-- For strictly increasing edges, `nonuniformPiecewiseLinear` evaluates to $U_j$ at cell center
$x_j$. -/
@[simp, grind =]
theorem nonuniformPiecewiseLinear_cellCenter {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (U s : ℤ → ℝ) (j : ℤ) :
    nonuniformPiecewiseLinear xEdge U s (nonuniformCellCenter xEdge j) = U j := by
  rw [nonuniformPiecewiseLinear_def, nonuniformCellIndex_cellCenter hmono j, sub_self, mul_zero,
    add_zero]

/-- With zero slopes `s = 0`, `nonuniformPiecewiseLinear` reduces to the piecewise constant state.
-/
@[simp, grind =]
theorem nonuniformPiecewiseLinear_zero_slope (xEdge : ℤ → ℝ) (U : ℤ → ℝ) (x : ℝ) :
    nonuniformPiecewiseLinear xEdge U 0 x = U (nonuniformCellIndex xEdge x) := by
  rw [nonuniformPiecewiseLinear_def, Pi.zero_apply, zero_mul, add_zero]

/-- On a strictly increasing bi-unbounded grid, reconstructing a constant profile `U = fun _ ↦ c`
with zero slopes yields `c` everywhere. -/
theorem nonuniformPiecewiseLinear_const {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    (htop : Filter.Tendsto xEdge Filter.atTop Filter.atTop)
    (hbot : Filter.Tendsto xEdge Filter.atBot Filter.atBot) (c x : ℝ) :
    nonuniformPiecewiseLinear xEdge (fun _ ↦ c) 0 x = c := by
  rw [nonuniformPiecewiseLinear_eq_on_Ico hmono (fun _ ↦ c) 0
      (isNonuniformCellIndex_nonuniformCellIndex hmono htop hbot x),
    Pi.zero_apply, zero_mul, add_zero]

/-- Reconstructing an affine cell-average profile $U_j = m x_j + c$ with slope $s_j = m$
recovers $m x + c$ everywhere. -/
theorem nonuniformPiecewiseLinear_affine {xEdge : ℤ → ℝ} {m c : ℝ} {U s : ℤ → ℝ}
    (hU : ∀ j, U j = m * nonuniformCellCenter xEdge j + c) (hs : ∀ j, s j = m) (x : ℝ) :
    nonuniformPiecewiseLinear xEdge U s x = m * x + c := by
  rw [nonuniformPiecewiseLinear_def, hU, hs]
  ring

@[simp]
theorem nonuniformPiecewiseLinear_cellLeftEdge {dx : ℝ} (hdx : 0 < dx) (U s : ℤ → ℝ) (x : ℝ) :
    nonuniformPiecewiseLinear (cellLeftEdge dx) U s x = uniformPiecewiseLinear dx U s x := by
  rw [nonuniformPiecewiseLinear_def, uniformPiecewiseLinear_def,
    nonuniformCellIndex_cellLeftEdge hdx, nonuniformCellCenter_cellLeftEdge]

/-- Local mass conservation: for strictly increasing edges, the cell average of
`nonuniformPiecewiseLinear` over cell $i$ equals $U_i$. -/
theorem nonuniformCellAverageInt_nonuniformPiecewiseLinear {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) (U s : ℤ → ℝ) (i : ℤ) :
    nonuniformCellAverageInt xEdge (nonuniformPiecewiseLinear xEdge U s) i = U i := by
  have hle : xEdge i ≤ xEdge (i + 1) := (hmono (lt_add_one i)).le
  have hcongr :
      ∫ x in xEdge i..xEdge (i + 1), nonuniformPiecewiseLinear xEdge U s x =
        ∫ x in xEdge i..xEdge (i + 1), (U i + s i * (x - nonuniformCellCenter xEdge i)) :=
    intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦
      nonuniformPiecewiseLinear_eq_on_Ico hmono U s (Set.Ioo_subset_Ico_self hx)
  have hw0 : nonuniformCellWidth xEdge i ≠ 0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  rw [nonuniformCellAverageInt_def, hcongr, integral_const_add_mul_sub, ← nonuniformCellWidth_def,
    ← nonuniformCellCenter_def, sub_self, mul_zero, add_zero]
  field_simp [hw0]

/-- One step of the exact 3-step Reconstruct-Evolve-Average (REA) algorithm for $u_t + a\,u_x = 0$
on a non-uniform mesh `xEdge`. -/
noncomputable def nonuniformREAStep (xEdge : ℤ → ℝ) (dt a : ℝ) (U s : ℤ → ℝ) (i : ℤ) : ℝ :=
  nonuniformCellAverageInt xEdge (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - a * dt)) i

theorem nonuniformREAStep_def (xEdge : ℤ → ℝ) (dt a : ℝ) (U s : ℤ → ℝ) (i : ℤ) :
    nonuniformREAStep xEdge dt a U s i =
      nonuniformCellAverageInt xEdge
        (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - a * dt)) i := rfl

@[simp]
theorem nonuniformREAStep_cellLeftEdge {dx : ℝ} (hdx : 0 < dx) (dt a : ℝ) (U s : ℤ → ℝ)
    (i : ℤ) :
    nonuniformREAStep (cellLeftEdge dx) dt a U s i = uniformREAStep dx dt a U s i := by
  rw [nonuniformREAStep_def, nonuniformCellAverageInt_cellLeftEdge, uniformREAStep_def]
  simp_rw [nonuniformPiecewiseLinear_cellLeftEdge hdx]

/-- Exact closed-form evaluation of `nonuniformREAStep` in the positive-advection CFL regime
$0 \le a\,\Delta t \le \min(\Delta x_{i-1}, \Delta x_i)$ on strictly increasing edges `xEdge`. -/
theorem nonuniformREAStep_eq {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) {dt a : ℝ}
    (h0 : 0 ≤ a * dt) (U s : ℤ → ℝ) {i : ℤ}
    (h1_prev : a * dt ≤ nonuniformCellWidth xEdge (i - 1))
    (h1_curr : a * dt ≤ nonuniformCellWidth xEdge i) :
    let νCurr := a * dt / nonuniformCellWidth xEdge i
    let νPrev := a * dt / nonuniformCellWidth xEdge (i - 1)
    nonuniformREAStep xEdge dt a U s i =
      U i - νCurr * (U i - U (i - 1)) -
        (νCurr * (1 - νCurr) / 2) * nonuniformCellWidth xEdge i * s i +
        (νCurr / 2) * (1 - νPrev) * nonuniformCellWidth xEdge (i - 1) * s (i - 1) := by
  intro νCurr νPrev
  let L := xEdge i
  let R := xEdge (i + 1)
  let d := a * dt
  let M := L + d
  have hLM : L ≤ M := by dsimp [M, d]; linarith
  have hMR : M ≤ R := by
    dsimp [M, L, R, d]
    linarith [nonuniformCellWidth_def xEdge i]
  let g₁ : ℝ → ℝ :=
    fun x ↦ U (i - 1) + s (i - 1) * (x - (nonuniformCellCenter xEdge (i - 1) + d))
  let g₂ : ℝ → ℝ := fun x ↦ U i + s i * (x - (nonuniformCellCenter xEdge i + d))
  have heq₁ : Set.EqOn (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - d)) g₁ (Set.Ioo L M) := by
    intro x hx
    have hsucc : xEdge (i - 1 + 1) = L := by dsimp [L]; rw [sub_add_cancel]
    have hmem : x - d ∈ Set.Ico (xEdge (i - 1)) (xEdge (i - 1 + 1)) := by
      rw [Set.mem_Ico, hsucc]
      have hwprev : L - xEdge (i - 1) = nonuniformCellWidth xEdge (i - 1) := by
        dsimp [L]; rw [nonuniformCellWidth_def, sub_add_cancel]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only
    rw [nonuniformPiecewiseLinear_eq_on_Ico hmono U s hmem]
    dsimp [g₁]
    ring
  have heq₂ : Set.EqOn (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - d)) g₂ (Set.Ioo M R) := by
    intro x hx
    have hmem : x - d ∈ Set.Ico (xEdge i) (xEdge (i + 1)) :=
      ⟨by change L ≤ x - d; linarith [hx.1], by change x - d < R; linarith [hx.2]⟩
    dsimp only
    rw [nonuniformPiecewiseLinear_eq_on_Ico hmono U s hmem]
    dsimp [g₂]
    ring
  have hg₁_cont : Continuous g₁ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hg₂_cont : Continuous g₂ :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hint₁ : IntervalIntegrable (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - d))
      MeasureTheory.volume L M :=
    (hg₁_cont.intervalIntegrable L M).congr_uIoo (Set.uIoo_of_le hLM ▸ heq₁.symm)
  have hint₂ : IntervalIntegrable (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - d))
      MeasureTheory.volume M R :=
    (hg₂_cont.intervalIntegrable M R).congr_uIoo (Set.uIoo_of_le hMR ▸ heq₂.symm)
  have hsplit :
      ∫ x in L..R, nonuniformPiecewiseLinear xEdge U s (x - d) =
        (∫ x in L..M, g₁ x) + ∫ x in M..R, g₂ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
      intervalIntegral.integral_congr_Ioo_of_le hLM heq₁,
      intervalIntegral.integral_congr_Ioo_of_le hMR heq₂]
  have hint_g₁ : ∫ x in L..M, g₁ x =
      U (i - 1) * (M - L) +
        s (i - 1) * (M - L) * ((L + M) / 2 - (nonuniformCellCenter xEdge (i - 1) + d)) :=
    integral_const_add_mul_sub L M (nonuniformCellCenter xEdge (i - 1) + d) (U (i - 1)) (s (i - 1))
  have hint_g₂ : ∫ x in M..R, g₂ x =
      U i * (R - M) + s i * (R - M) * ((M + R) / 2 - (nonuniformCellCenter xEdge i + d)) :=
    integral_const_add_mul_sub M R (nonuniformCellCenter xEdge i + d) (U i) (s i)
  have hw0 : nonuniformCellWidth xEdge i ≠ 0 := (nonuniformCellWidth_pos_of_strictMono hmono i).ne'
  have hw_prev0 : nonuniformCellWidth xEdge (i - 1) ≠ 0 :=
    (nonuniformCellWidth_pos_of_strictMono hmono (i - 1)).ne'
  rw [nonuniformREAStep_def, nonuniformCellAverageInt_def]
  change (nonuniformCellWidth xEdge i)⁻¹ *
      ∫ x in L..R, nonuniformPiecewiseLinear xEdge U s (x - d) = _
  rw [hsplit, hint_g₁, hint_g₂]
  dsimp [νCurr, νPrev, M, L, R, d]
  simp only [nonuniformCellWidth_def, nonuniformCellCenter_def, sub_add_cancel] at hw0 hw_prev0 ⊢
  field_simp [hw0, hw_prev0]
  ring

/-- With zero slopes `s = 0`, `nonuniformREAStep` reduces to the non-uniform donor-cell upwind
formula $U_i - \nu_i (U_i - U_{i-1})$. -/
theorem nonuniformREAStep_zero_slope {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) {dt a : ℝ}
    (h0 : 0 ≤ a * dt) (U : ℤ → ℝ) {i : ℤ}
    (h1_prev : a * dt ≤ nonuniformCellWidth xEdge (i - 1))
    (h1_curr : a * dt ≤ nonuniformCellWidth xEdge i) :
    nonuniformREAStep xEdge dt a U 0 i =
      U i - (a * dt / nonuniformCellWidth xEdge i) * (U i - U (i - 1)) := by
  rw [nonuniformREAStep_eq hmono h0 U 0 h1_prev h1_curr]
  simp only [Pi.zero_apply, mul_zero, sub_zero, add_zero]

/-- Constant-state preservation of `nonuniformREAStep` whenever $\Delta x_i \neq 0$. -/
theorem nonuniformREAStep_const {xEdge : ℤ → ℝ} {i : ℤ}
    (hw : nonuniformCellWidth xEdge i ≠ 0) (dt a c : ℝ) :
    nonuniformREAStep xEdge dt a (fun _ ↦ c) 0 i = c := by
  rw [nonuniformREAStep_def]
  simp_rw [nonuniformPiecewiseLinear_zero_slope]
  exact nonuniformCellAverageInt_const hw c

/-- Affine exactness of `nonuniformREAStep`: given $U_j = m x_j + c$ and $s_j = m$ with
$\Delta x_i \neq 0$, `nonuniformREAStep` returns $m (x_i - a\,\Delta t) + c$. -/
theorem nonuniformREAStep_affine {xEdge : ℤ → ℝ} {i : ℤ}
    (hw : nonuniformCellWidth xEdge i ≠ 0) (dt a : ℝ) {m c : ℝ} {U s : ℤ → ℝ}
    (hU : ∀ j, U j = m * nonuniformCellCenter xEdge j + c) (hs : ∀ j, s j = m) :
    nonuniformREAStep xEdge dt a U s i = m * (nonuniformCellCenter xEdge i - a * dt) + c := by
  rw [nonuniformREAStep_def]
  have heq : (fun x ↦ nonuniformPiecewiseLinear xEdge U s (x - a * dt)) =
      fun x ↦ m * x + (c - m * (a * dt)) := by
    ext x
    rw [nonuniformPiecewiseLinear_affine hU hs]
    ring
  rw [heq, nonuniformCellAverageInt_affine hw]
  ring

end NonuniformREA

/-! ### Unconditional Non-Uniform Harten TVD and Discrete Maximum Principle -/

section NonuniformHartenTVD

private lemma nonuniformREAStep_harten_coeffs {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {dt a : ℝ} (h0 : 0 ≤ a * dt) (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k)
    {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    (U : ℤ → ℝ) :
    let s : ℤ → ℝ := fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k
    ∃ D : ℤ → ℝ,
      (∀ j : ℤ, nonuniformREAStep xEdge dt a U s j =
        U j + (0 : ℝ) * (U (j + 1) - U j) - D (j - 1) * (U j - U (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ D j) ∧ (∀ j : ℤ, D j ≤ 1) := by
  intro s
  let w : ℤ → ℝ := nonuniformCellWidth xEdge
  let ν : ℤ → ℝ := fun k ↦ a * dt / w k
  let D : ℤ → ℝ := fun k ↦
    if U (k + 1) = U k then ν (k + 1)
    else ν (k + 1) * (1 + ((1 - ν (k + 1)) * (s (k + 1) * w (k + 1) / (U (k + 1) - U k)) -
      (1 - ν k) * (s k * w k / (U (k + 1) - U k))) / 2)
  have hw : ∀ m : ℤ, 0 < w m := fun m ↦ nonuniformCellWidth_pos_of_strictMono hmono m
  have hν0 : ∀ m : ℤ, 0 ≤ ν m := fun m ↦ div_nonneg h0 (hw m).le
  have hν1 : ∀ m : ℤ, ν m ≤ 1 := fun m ↦ (div_le_one (hw m)).mpr (hcfl m)
  have hD_bounds : ∀ k : ℤ, 0 ≤ D k ∧ D k ≤ 1 := by
    intro k
    dsimp only [D]
    split_ifs with heq
    · exact ⟨hν0 (k + 1), hν1 (k + 1)⟩
    · have hΔ : U (k + 1) - U k ≠ 0 := sub_ne_zero.mpr heq
      obtain ⟨α, hα, hα_eq⟩ := (limitedSlopeNonuniform_factor_bounds hmono (hφ (k + 1)) U).1
      obtain ⟨β, hβ, hβ_eq⟩ := (limitedSlopeNonuniform_factor_bounds hmono (hφ k) U).2
      rw [diffMinus_def, add_sub_cancel_right] at hα_eq
      rw [diffPlus_def] at hβ_eq
      have hq1 : s (k + 1) * w (k + 1) / (U (k + 1) - U k) = α := by
        change limitedSlopeNonuniform xEdge (φ (k + 1)) U (k + 1) *
            nonuniformCellWidth xEdge (k + 1) / (U (k + 1) - U k) = α
        rw [hα_eq]
        field_simp [hΔ]
      have hq0 : s k * w k / (U (k + 1) - U k) = β := by
        change limitedSlopeNonuniform xEdge (φ k) U k *
            nonuniformCellWidth xEdge k / (U (k + 1) - U k) = β
        rw [hβ_eq]
        field_simp [hΔ]
      rw [hq1, hq0]
      rw [Set.mem_Icc] at hα hβ
      have hνk0 := hν0 k
      have hνk1 := hν1 k
      have hνkp0 := hν0 (k + 1)
      have hνkp1 := hν1 (k + 1)
      have hterm1_nn : 0 ≤ (1 - ν (k + 1)) * α := mul_nonneg (sub_nonneg.mpr hνkp1) hα.1
      have hterm1_ub : (1 - ν (k + 1)) * α ≤ (1 - ν (k + 1)) * 2 :=
        mul_le_mul_of_nonneg_left hα.2 (sub_nonneg.mpr hνkp1)
      have hterm0_nn : 0 ≤ (1 - ν k) * β := mul_nonneg (sub_nonneg.mpr hνk1) hβ.1
      have hterm0_ub : (1 - ν k) * β ≤ (1 - ν k) * 2 :=
        mul_le_mul_of_nonneg_left hβ.2 (sub_nonneg.mpr hνk1)
      have hfac0 : 0 ≤ 1 + ((1 - ν (k + 1)) * α - (1 - ν k) * β) / 2 := by linarith
      have hfac_ub : 1 + ((1 - ν (k + 1)) * α - (1 - ν k) * β) / 2 ≤ 2 - ν (k + 1) := by linarith
      refine ⟨mul_nonneg hνkp0 hfac0, ?_⟩
      calc ν (k + 1) * (1 + ((1 - ν (k + 1)) * α - (1 - ν k) * β) / 2)
          ≤ ν (k + 1) * (2 - ν (k + 1)) := mul_le_mul_of_nonneg_left hfac_ub hνkp0
        _ = 1 - (1 - ν (k + 1)) ^ 2 := by ring
        _ ≤ 1 := by linarith [sq_nonneg (1 - ν (k + 1))]
  refine ⟨D, ?_, fun k ↦ (hD_bounds k).1, fun k ↦ (hD_bounds k).2⟩
  intro j
  rw [nonuniformREAStep_eq hmono h0 U s (hcfl (j - 1)) (hcfl j)]
  by_cases h : U j = U (j - 1)
  · have hmul_j : diffMinus U j * diffPlus U j ≤ 0 := by
      rw [diffMinus_def, h, sub_self, zero_mul]
    have hmul_jm1 : diffMinus U (j - 1) * diffPlus U (j - 1) ≤ 0 := by
      rw [diffPlus_def, sub_add_cancel, h, sub_self, mul_zero]
    have hsj : s j = 0 := limitedSlopeNonuniform_eq_zero_of_mul_nonpos xEdge (φ j) hmul_j
    have hsjm1 : s (j - 1) = 0 :=
      limitedSlopeNonuniform_eq_zero_of_mul_nonpos xEdge (φ (j - 1)) hmul_jm1
    rw [hsj, hsjm1, h, sub_self]
    ring
  · have hΔ : U j - U (j - 1) ≠ 0 := sub_ne_zero.mpr h
    have hD : D (j - 1) =
        ν j * (1 + ((1 - ν j) * (s j * w j / (U j - U (j - 1))) -
          (1 - ν (j - 1)) * (s (j - 1) * w (j - 1) / (U j - U (j - 1)))) / 2) := by
      dsimp only [D]
      rw [sub_add_cancel]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h
    rw [hD]
    dsimp only [ν, w]
    field_simp [(hw j).ne', (hw (j - 1)).ne', hΔ]
    ring

/-- Bounded-variation preservation for the non-uniform piecewise-linear REA scheme with any
cellwise family of non-uniform TVD slope limiters under the global positive CFL condition
$0 \le a\,\Delta t \le \Delta x_k$. -/
theorem hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformTVD_local {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV
      (nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k)) := by
  obtain ⟨D, h_inc, hD0, hD1⟩ := nonuniformREAStep_harten_coeffs hmono h0 hcfl hφ U
  exact hasBoundedDiscreteTV_of_hartenIncremental hU h_inc (fun _ ↦ le_rfl) hD0
    (fun j ↦ by simpa only [zero_add] using hD1 j)

/-- Bounded-variation preservation for the non-uniform piecewise-linear REA scheme with a fixed
non-uniform TVD slope limiter under the global positive CFL condition
$0 \le a\,\Delta t \le \Delta x_k$. -/
theorem hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformTVD {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) φ)
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U)) :=
  hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformTVD_local hmono h0 hcfl hφ hU

/-- Harten TVD contraction for the non-uniform piecewise-linear REA scheme with a cellwise family
of non-uniform TVD slope limiters under $0 \le a\,\Delta t \le \Delta x_k$. -/
theorem discreteTotalVariation_nonuniformREAStep_le_local {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation
        (nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k)) ≤
      discreteTotalVariation U := by
  obtain ⟨D, h_inc, hD0, hD1⟩ := nonuniformREAStep_harten_coeffs hmono h0 hcfl hφ U
  exact discreteTotalVariation_le_of_hartenIncremental hU h_inc (fun _ ↦ le_rfl) hD0
    (fun j ↦ by simpa only [zero_add] using hD1 j)

/-- Harten TVD contraction for the non-uniform piecewise-linear REA scheme with a fixed
non-uniform TVD slope limiter under $0 \le a\,\Delta t \le \Delta x_k$. -/
theorem discreteTotalVariation_nonuniformREAStep_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {dt a : ℝ} (h0 : 0 ≤ a * dt) (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k)
    {φ : ℝ → ℝ} (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) φ)
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U)) ≤
      discreteTotalVariation U :=
  discreteTotalVariation_nonuniformREAStep_le_local hmono h0 hcfl hφ hU

/-- Discrete maximum principle for the non-uniform piecewise-linear REA scheme with a cellwise
family of non-uniform TVD slope limiters under $0 \le a\,\Delta t \le \Delta x_k$. -/
theorem nonuniformREAStep_mem_Icc_of_isNonuniformTVD_local {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a m M : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    {U : ℤ → ℝ} (hU : ∀ k, m ≤ U k ∧ U k ≤ M) (i : ℤ) :
    m ≤ nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k) i ∧
      nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k) i ≤ M := by
  obtain ⟨D, h_inc, hD0, hD1⟩ := nonuniformREAStep_harten_coeffs hmono h0 hcfl hφ U
  exact mem_Icc_of_hartenIncremental h_inc (fun _ ↦ le_rfl) hD0
    (fun j ↦ by simpa only [zero_add] using hD1 (j - 1)) hU i

/-- Discrete maximum principle for the non-uniform piecewise-linear REA scheme with a fixed
non-uniform TVD slope limiter under $0 \le a\,\Delta t \le \Delta x_k$. -/
theorem nonuniformREAStep_mem_Icc_of_isNonuniformTVD {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {dt a m M : ℝ} (h0 : 0 ≤ a * dt) (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k)
    {φ : ℝ → ℝ} (hφ : ∀ k : ℤ, IsNonuniformTVD (stretchLeft xEdge k) (stretchRight xEdge k) φ)
    {U : ℤ → ℝ} (hU : ∀ k, m ≤ U k ∧ U k ≤ M) (i : ℤ) :
    m ≤ nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U) i ∧
      nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U) i ≤ M :=
  nonuniformREAStep_mem_Icc_of_isNonuniformTVD_local hmono h0 hcfl hφ hU i

/-- Bounded-variation preservation for a cellwise family of non-uniform high-resolution TVD
limiters. -/
theorem hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformHighResTVD_local {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformHighResTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV
      (nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k)) :=
  hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformTVD_local hmono h0 hcfl
    (fun k ↦ (hφ k).isNonuniformTVD (stretchLeft_pos hmono k) (stretchRight_pos hmono k)) hU

/-- Bounded-variation preservation for a fixed non-uniform high-resolution TVD limiter. -/
theorem hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformHighResTVD {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformHighResTVD (stretchLeft xEdge k) (stretchRight xEdge k) φ)
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV (nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U)) :=
  hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformHighResTVD_local hmono h0 hcfl hφ hU

/-- Harten TVD contraction for a cellwise family of non-uniform high-resolution TVD limiters. -/
theorem discreteTotalVariation_nonuniformREAStep_le_of_isNonuniformHighResTVD_local
    {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformHighResTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation
        (nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k)) ≤
      discreteTotalVariation U :=
  discreteTotalVariation_nonuniformREAStep_le_local hmono h0 hcfl
    (fun k ↦ (hφ k).isNonuniformTVD (stretchLeft_pos hmono k) (stretchRight_pos hmono k)) hU

/-- Harten TVD contraction for a fixed non-uniform high-resolution TVD limiter. -/
theorem discreteTotalVariation_nonuniformREAStep_le_of_isNonuniformHighResTVD {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformHighResTVD (stretchLeft xEdge k) (stretchRight xEdge k) φ)
    {U : ℤ → ℝ} (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation (nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U)) ≤
      discreteTotalVariation U :=
  discreteTotalVariation_nonuniformREAStep_le_of_isNonuniformHighResTVD_local hmono h0 hcfl hφ hU

/-- Discrete maximum principle for a cellwise family of non-uniform high-resolution TVD limiters.
-/
theorem nonuniformREAStep_mem_Icc_of_isNonuniformHighResTVD_local {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a m M : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℤ → ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformHighResTVD (stretchLeft xEdge k) (stretchRight xEdge k) (φ k))
    {U : ℤ → ℝ} (hU : ∀ k, m ≤ U k ∧ U k ≤ M) (i : ℤ) :
    m ≤ nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k) i ∧
      nonuniformREAStep xEdge dt a U (fun k ↦ limitedSlopeNonuniform xEdge (φ k) U k) i ≤ M :=
  nonuniformREAStep_mem_Icc_of_isNonuniformTVD_local hmono h0 hcfl
    (fun k ↦ (hφ k).isNonuniformTVD (stretchLeft_pos hmono k) (stretchRight_pos hmono k)) hU i

/-- Discrete maximum principle for a fixed non-uniform high-resolution TVD limiter. -/
theorem nonuniformREAStep_mem_Icc_of_isNonuniformHighResTVD {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {dt a m M : ℝ} (h0 : 0 ≤ a * dt)
    (hcfl : ∀ k : ℤ, a * dt ≤ nonuniformCellWidth xEdge k) {φ : ℝ → ℝ}
    (hφ : ∀ k : ℤ, IsNonuniformHighResTVD (stretchLeft xEdge k) (stretchRight xEdge k) φ)
    {U : ℤ → ℝ} (hU : ∀ k, m ≤ U k ∧ U k ≤ M) (i : ℤ) :
    m ≤ nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U) i ∧
      nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U) i ≤ M :=
  nonuniformREAStep_mem_Icc_of_isNonuniformHighResTVD_local hmono h0 hcfl hφ hU i

/-- Exact affine transport for `nonuniformREAStep` with a cellwise family of limited slopes
satisfying $\phi_j(f_2(a_j, b_j)) = 1$. -/
theorem nonuniformREAStep_limitedSlopeNonuniform_affine_local {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {φ : ℤ → ℝ → ℝ}
    (hf2 : ∀ j, φ j (nonuniformF2 (stretchLeft xEdge j) (stretchRight xEdge j)) = 1)
    (dt a : ℝ) {m c : ℝ} {U : ℤ → ℝ}
    (hU : ∀ j, U j = m * nonuniformCellCenter xEdge j + c) (i : ℤ) :
    nonuniformREAStep xEdge dt a U (fun j ↦ limitedSlopeNonuniform xEdge (φ j) U j) i =
      m * (nonuniformCellCenter xEdge i - a * dt) + c := by
  have hs : ∀ j, limitedSlopeNonuniform xEdge (φ j) U j = m := by
    intro j
    have hfun : U = fun k ↦ m * nonuniformCellCenter xEdge k + c := funext hU
    rw [hfun]
    exact limitedSlopeNonuniform_affine_of_apply_f2 hmono j (hf2 j) m c
  exact nonuniformREAStep_affine (nonuniformCellWidth_pos_of_strictMono hmono i).ne' dt a hU hs

/-- Exact affine transport for `nonuniformREAStep` with a fixed limited slope satisfying
$\phi(f_2(a_j, b_j)) = 1$ at every cell. -/
theorem nonuniformREAStep_limitedSlopeNonuniform_affine {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {φ : ℝ → ℝ}
    (hf2 : ∀ j, φ (nonuniformF2 (stretchLeft xEdge j) (stretchRight xEdge j)) = 1)
    (dt a : ℝ) {m c : ℝ} {U : ℤ → ℝ}
    (hU : ∀ j, U j = m * nonuniformCellCenter xEdge j + c) (i : ℤ) :
    nonuniformREAStep xEdge dt a U (limitedSlopeNonuniform xEdge φ U) i =
      m * (nonuniformCellCenter xEdge i - a * dt) + c :=
  nonuniformREAStep_limitedSlopeNonuniform_affine_local hmono hf2 dt a hU i

end NonuniformHartenTVD

/-! ### Smooth $C^2$ Taylor Accuracy on Arbitrary Non-Uniform Meshes -/

section SmoothTaylorAccuracy

private lemma abs_sub_taylor1_le {u : ℝ → ℝ} {A B M x₀ x : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ y ∈ Set.Icc A B, |iteratedDeriv 2 u y| ≤ M)
    (hx₀ : x₀ ∈ Set.Ioo A B) (hx : x ∈ Set.Icc A B) :
    |u x - (u x₀ + deriv u x₀ * (x - x₀))| ≤ (M / 2) * (x - x₀) ^ 2 := by
  rcases eq_or_ne x₀ x with rfl | hne
  · simp
  · have hx₀_Icc : x₀ ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hx₀
    have hsub : Set.uIcc x₀ x ⊆ Set.Icc A B := Set.uIcc_subset_Icc hx₀_Icc hx
    have hu_uIcc : ContDiffOn ℝ ((1 : ℕ) + 1 : ℕ) u (Set.uIcc x₀ x) :=
      (hu.mono hsub).of_le (by norm_num)
    obtain ⟨x', hx', hrem⟩ :=
      @taylor_mean_remainder_lagrange_iteratedDeriv u x x₀ 1 hne hu_uIcc
    have htay : taylorWithinEval u 1 (Set.uIcc x₀ x) x₀ x = u x₀ + deriv u x₀ * (x - x₀) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one,
        iteratedDerivWithin_one, smul_eq_mul]
      have hd : DifferentiableAt ℝ u x₀ :=
        (hu.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds hx₀.1 hx₀.2)
      have hdw : derivWithin u (Set.uIcc x₀ x) x₀ = deriv u x₀ :=
        hd.hasDerivAt.hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_uIcc hne) x₀ Set.left_mem_uIcc)
      rw [hdw]
      ring
    rw [htay] at hrem
    have hx'_mem : x' ∈ Set.Icc A B := hsub (Set.Ioo_subset_Icc_self hx')
    have hfac : ((Nat.factorial (1 + 1)) : ℝ) = 2 := by norm_num
    rw [hrem, hfac, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (x - x₀)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hbd := mul_le_mul_of_nonneg_right (hM x' hx'_mem) (sq_nonneg (x - x₀))
    linarith

private lemma nonuniformCellCenter_mem_Ioo_of_subset {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {A B : ℝ} {j : ℤ} (hA : A ≤ xEdge j) (hB : xEdge (j + 1) ≤ B) :
    nonuniformCellCenter xEdge j ∈ Set.Ioo A B := by
  have hlt := hmono (lt_add_one j)
  rw [Set.mem_Ioo, nonuniformCellCenter_def]
  exact ⟨by linarith, by linarith⟩

/-- Cell-average truncation error on a non-uniform cell for $u \in C^2([A, B])$:
$|\bar{u}_j - u(x_j)| \le \frac{M}{8} (\Delta x_j)^2$. -/
theorem nonuniformCellAverageInt_sub_cellCenter_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {j : ℤ}
    (hA : A ≤ xEdge j) (hB : xEdge (j + 1) ≤ B) :
    |nonuniformCellAverageInt xEdge u j - u (nonuniformCellCenter xEdge j)| ≤
      (M / 8) * (nonuniformCellWidth xEdge j) ^ 2 := by
  let L := xEdge j
  let R := xEdge (j + 1)
  let c := nonuniformCellCenter xEdge j
  let w := nonuniformCellWidth xEdge j
  have hLR : L < R := hmono (lt_add_one j)
  have hw_pos : 0 < w := nonuniformCellWidth_pos_of_strictMono hmono j
  have hc_Ioo : c ∈ Set.Ioo A B := nonuniformCellCenter_mem_Ioo_of_subset hmono hA hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c (Set.Ioo_subset_Icc_self hc_Ioo))
  have hu_cont : ContinuousOn u (Set.uIcc L R) := by
    rw [Set.uIcc_of_le hLR.le]
    exact hu.continuousOn.mono (Set.Icc_subset_Icc hA hB)
  have hu_int : IntervalIntegrable u MeasureTheory.volume L R := hu_cont.intervalIntegrable
  have htay_int : IntervalIntegrable (fun x ↦ u c + deriv u c * (x - c))
      MeasureTheory.volume L R :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable L R
  have htay_val : ∫ x in L..R, (u c + deriv u c * (x - c)) = w * u c := by
    rw [integral_const_add_mul_sub]
    have hmid : (L + R) / 2 - c = 0 := by
      dsimp [L, R, c]
      rw [nonuniformCellCenter_def, sub_self]
    rw [hmid, mul_zero, add_zero]
    dsimp [L, R, w]
    rw [nonuniformCellWidth_def]
    ring
  have hdiff : nonuniformCellAverageInt xEdge u j - u c =
      w⁻¹ * ∫ x in L..R, (u x - (u c + deriv u c * (x - c))) := by
    rw [intervalIntegral.integral_sub hu_int htay_int, htay_val, nonuniformCellAverageInt_def]
    change w⁻¹ * (∫ x in L..R, u x) - u c = _
    field_simp [hw_pos.ne']
  have hpt : ∀ x ∈ Set.uIoc L R, ‖u x - (u c + deriv u c * (x - c))‖ ≤ (M / 8) * w ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le hLR.le, Set.mem_Ioc] at hx
    have hx_Icc : x ∈ Set.Icc A B := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxc : |x - c| ≤ w / 2 := by
      rw [abs_le]
      have hl : c - L = w / 2 := nonuniformCellCenter_sub_left xEdge j
      have hr : R - c = w / 2 := right_sub_nonuniformCellCenter xEdge j
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq : (x - c) ^ 2 ≤ (w / 2) ^ 2 := by
      rw [← sq_abs (x - c)]
      exact sq_le_sq' (by linarith [abs_nonneg (x - c)]) hxc
    rw [Real.norm_eq_abs]
    calc |u x - (u c + deriv u c * (x - c))|
        ≤ (M / 2) * (x - c) ^ 2 := abs_sub_taylor1_le hu hM hc_Ioo hx_Icc
      _ ≤ (M / 2) * (w / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (M / 8) * w ^ 2 := by ring
  have hint_bd : ‖∫ x in L..R, (u x - (u c + deriv u c * (x - c)))‖ ≤ ((M / 8) * w ^ 2) * w := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hw_abs : |R - L| = w := abs_of_pos (sub_pos.mpr hLR)
    rwa [hw_abs] at h1
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
  calc w⁻¹ * |∫ x in L..R, (u x - (u c + deriv u c * (x - c)))|
      ≤ w⁻¹ * (((M / 8) * w ^ 2) * w) := by
        rw [← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hw_pos.le)
    _ = (M / 8) * w ^ 2 := by field_simp [hw_pos.ne']

private lemma abs_secant_cellAvg_sub_deriv_le {D M hMax d₁ d₂ w₁ w₂ u₁ u₂ u₀ d₀ v₁ v₂ : ℝ}
    (hD : 0 < D) (hM0 : 0 ≤ M)
    (hd1_nn : 0 ≤ d₁) (hd2_nn : 0 ≤ d₂) (hd_sum : d₁ + d₂ = D)
    (hd1_le : d₁ ≤ hMax) (hd2_le : d₂ ≤ hMax)
    (hw1_nn : 0 ≤ w₁) (hw2_nn : 0 ≤ w₂)
    (hw1_le : w₁ ≤ hMax) (hw2_le : w₂ ≤ hMax)
    (hw_sum : w₁ + w₂ ≤ 2 * D)
    (hu1 : |u₁ - v₁| ≤ (M / 8) * w₁ ^ 2)
    (hu2 : |u₂ - v₂| ≤ (M / 8) * w₂ ^ 2)
    (ht1 : |v₁ - (u₀ - d₀ * d₁)| ≤ (M / 2) * d₁ ^ 2)
    (ht2 : |v₂ - (u₀ + d₀ * d₂)| ≤ (M / 2) * d₂ ^ 2) :
    |(u₂ - u₁) / D - d₀| ≤ (3 / 4) * M * hMax := by
  have hw_sq : w₁ ^ 2 + w₂ ^ 2 ≤ 2 * D * hMax := by
    have h1 : w₁ ^ 2 ≤ w₁ * hMax := by nlinarith
    have h2 : w₂ ^ 2 ≤ w₂ * hMax := by nlinarith
    have h3 : (w₁ + w₂) * hMax ≤ (2 * D) * hMax :=
      mul_le_mul_of_nonneg_right hw_sum (le_trans hw1_nn hw1_le)
    linarith
  have hd_sq : d₁ ^ 2 + d₂ ^ 2 ≤ D * hMax := by
    have h1 : d₁ ^ 2 ≤ d₁ * hMax := by nlinarith
    have h2 : d₂ ^ 2 ≤ d₂ * hMax := by nlinarith
    nlinarith
  have hnum_eq : u₂ - u₁ - d₀ * D =
      (u₂ - v₂) - (u₁ - v₁) + (v₂ - (u₀ + d₀ * d₂)) - (v₁ - (u₀ - d₀ * d₁)) := by
    have : d₀ * (d₁ + d₂) = d₀ * D := by rw [hd_sum]
    linarith
  have hnum_abs : |u₂ - u₁ - d₀ * D| ≤ (3 / 4) * M * hMax * D := by
    have htri1 := abs_sub ((u₂ - v₂) - (u₁ - v₁) + (v₂ - (u₀ + d₀ * d₂))) (v₁ - (u₀ - d₀ * d₁))
    rw [← hnum_eq] at htri1
    have htri2 := abs_add_le ((u₂ - v₂) - (u₁ - v₁)) (v₂ - (u₀ + d₀ * d₂))
    have htri3 := abs_sub (u₂ - v₂) (u₁ - v₁)
    have hdist : (M / 8) * (w₁ ^ 2 + w₂ ^ 2) + (M / 2) * (d₁ ^ 2 + d₂ ^ 2) =
        (M / 8) * w₁ ^ 2 + (M / 8) * w₂ ^ 2 + (M / 2) * d₁ ^ 2 + (M / 2) * d₂ ^ 2 := by ring
    have hcomb : |u₂ - u₁ - d₀ * D| ≤
        (M / 8) * w₁ ^ 2 + (M / 8) * w₂ ^ 2 + (M / 2) * d₁ ^ 2 + (M / 2) * d₂ ^ 2 := by
      linarith
    rw [← hdist] at hcomb
    have hbd1 : (M / 8) * (w₁ ^ 2 + w₂ ^ 2) ≤ (M / 8) * (2 * D * hMax) :=
      mul_le_mul_of_nonneg_left hw_sq (by positivity)
    have hbd2 : (M / 2) * (d₁ ^ 2 + d₂ ^ 2) ≤ (M / 2) * (D * hMax) :=
      mul_le_mul_of_nonneg_left hd_sq (by positivity)
    linarith
  have hquot : (u₂ - u₁) / D - d₀ = (u₂ - u₁ - d₀ * D) / D := by
    field_simp [hD.ne']
  rw [hquot, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  exact hnum_abs

/-- Reference-slope derivative approximation on an arbitrary non-uniform mesh: for
$u \in C^2([A, B])$ with $|u''| \le M$,
$|s_R - u'(x_i)| \le \frac{3}{4} M h_{\max}$. -/
theorem abs_nonuniformRefSlope_sub_deriv_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M hMax : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge (i - 1)) (hB : xEdge (i + 2) ≤ B)
    (hw_prev : nonuniformCellWidth xEdge (i - 1) ≤ hMax)
    (hw_curr : nonuniformCellWidth xEdge i ≤ hMax)
    (hw_next : nonuniformCellWidth xEdge (i + 1) ≤ hMax) :
    |nonuniformRefSlope xEdge (nonuniformCellAverageInt xEdge u) i -
        deriv u (nonuniformCellCenter xEdge i)| ≤
      (3 / 4) * M * hMax := by
  have hcm := nonuniformCellCenter_strictMono hmono
  have hc_prev_lt : nonuniformCellCenter xEdge (i - 1) < nonuniformCellCenter xEdge i :=
    hcm (sub_lt_self i one_pos)
  have hc_lt_next : nonuniformCellCenter xEdge i < nonuniformCellCenter xEdge (i + 1) :=
    hcm (lt_add_one i)
  have hD_pos : 0 < nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge (i - 1) :=
    by linarith
  have hi_Ioo : nonuniformCellCenter xEdge i ∈ Set.Ioo A B :=
    nonuniformCellCenter_mem_Ioo_of_subset hmono
      (hA.trans (hmono.monotone (by omega)))
      (hB.trans' (hmono.monotone (by omega)))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (Set.Ioo_subset_Icc_self hi_Ioo))
  have hm_Icc : nonuniformCellCenter xEdge (i - 1) ∈ Set.Icc A B :=
    Set.Ioo_subset_Icc_self (nonuniformCellCenter_mem_Ioo_of_subset hmono hA
      (hB.trans' (hmono.monotone (by omega))))
  have hp_Icc : nonuniformCellCenter xEdge (i + 1) ∈ Set.Icc A B :=
    Set.Ioo_subset_Icc_self (nonuniformCellCenter_mem_Ioo_of_subset hmono
      (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega))))
  have hw_prev_pos := nonuniformCellWidth_pos_of_strictMono hmono (i - 1)
  have hw_curr_pos := nonuniformCellWidth_pos_of_strictMono hmono i
  have hw_next_pos := nonuniformCellWidth_pos_of_strictMono hmono (i + 1)
  have hd1_eq : nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) =
      (nonuniformCellWidth xEdge (i - 1) + nonuniformCellWidth xEdge i) / 2 := by
    rw [nonuniformCellCenter_def, nonuniformCellCenter_def, nonuniformCellWidth_def,
      nonuniformCellWidth_def, sub_add_cancel]
    ring
  have hd2_eq : nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i =
      (nonuniformCellWidth xEdge i + nonuniformCellWidth xEdge (i + 1)) / 2 := by
    rw [nonuniformCellCenter_def, nonuniformCellCenter_def, nonuniformCellWidth_def,
      nonuniformCellWidth_def]
    ring
  have hu1 := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM (j := i - 1) hA
    (hB.trans' (hmono.monotone (by omega)))
  have hu2 := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM (j := i + 1)
    (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega)))
  have ht1 := abs_sub_taylor1_le hu hM hi_Ioo hm_Icc
  have ht2 := abs_sub_taylor1_le hu hM hi_Ioo hp_Icc
  rw [show nonuniformCellCenter xEdge (i - 1) - nonuniformCellCenter xEdge i =
      -(nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1)) by ring,
    mul_neg, ← sub_eq_add_neg, neg_sq] at ht1
  rw [nonuniformRefSlope_def]
  exact abs_secant_cellAvg_sub_deriv_le hD_pos hM0
    (sub_nonneg.mpr hc_prev_lt.le) (sub_nonneg.mpr hc_lt_next.le) (by ring)
    (by linarith [hd1_eq]) (by linarith [hd2_eq])
    hw_prev_pos.le hw_next_pos.le hw_prev hw_next (by linarith [hd1_eq, hd2_eq])
    hu1 hu2 ht1 ht2

/-- Left one-sided slope derivative approximation on an arbitrary non-uniform mesh: for
$u \in C^2([A, B])$ with $|u''| \le M$,
$|s_- - u'(x_i)| \le \frac{3}{4} M h_{\max}$. -/
theorem abs_nonuniformSlopeMinus_sub_deriv_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M hMax : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge (i - 1)) (hB : xEdge (i + 1) ≤ B)
    (hw_prev : nonuniformCellWidth xEdge (i - 1) ≤ hMax)
    (hw_curr : nonuniformCellWidth xEdge i ≤ hMax) :
    |nonuniformSlopeMinus xEdge (nonuniformCellAverageInt xEdge u) i -
        deriv u (nonuniformCellCenter xEdge i)| ≤
      (3 / 4) * M * hMax := by
  have hcm := nonuniformCellCenter_strictMono hmono
  have hD_pos : 0 < nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) :=
    sub_pos.mpr (hcm (sub_lt_self i one_pos))
  have hi_Ioo : nonuniformCellCenter xEdge i ∈ Set.Ioo A B :=
    nonuniformCellCenter_mem_Ioo_of_subset hmono
      (hA.trans (hmono.monotone (by omega))) hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (Set.Ioo_subset_Icc_self hi_Ioo))
  have hm_Icc : nonuniformCellCenter xEdge (i - 1) ∈ Set.Icc A B :=
    Set.Ioo_subset_Icc_self (nonuniformCellCenter_mem_Ioo_of_subset hmono hA
      (hB.trans' (hmono.monotone (by omega))))
  have hw_prev_pos := nonuniformCellWidth_pos_of_strictMono hmono (i - 1)
  have hw_curr_pos := nonuniformCellWidth_pos_of_strictMono hmono i
  have hd_eq : nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) =
      (nonuniformCellWidth xEdge (i - 1) + nonuniformCellWidth xEdge i) / 2 := by
    rw [nonuniformCellCenter_def, nonuniformCellCenter_def, nonuniformCellWidth_def,
      nonuniformCellWidth_def, sub_add_cancel]
    ring
  have hu1 := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM hA
    (hB.trans' (hmono.monotone (by omega)))
  have hu2 := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM
    (hA.trans (hmono.monotone (by omega))) hB
  have ht1 := abs_sub_taylor1_le hu hM hi_Ioo hm_Icc
  rw [show nonuniformCellCenter xEdge (i - 1) - nonuniformCellCenter xEdge i =
      -(nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1)) by ring,
    mul_neg, ← sub_eq_add_neg, neg_sq] at ht1
  have ht2 : |u (nonuniformCellCenter xEdge i) -
      (u (nonuniformCellCenter xEdge i) + deriv u (nonuniformCellCenter xEdge i) * 0)| ≤
      (M / 2) * 0 ^ 2 := by
    simp
  rw [nonuniformSlopeMinus_def]
  exact abs_secant_cellAvg_sub_deriv_le hD_pos hM0
    hD_pos.le le_rfl (add_zero _) (by linarith [hd_eq]) (le_trans hw_curr_pos.le hw_curr)
    hw_prev_pos.le hw_curr_pos.le hw_prev hw_curr (by linarith [hd_eq])
    hu1 hu2 ht1 ht2

/-- Right one-sided slope derivative approximation on an arbitrary non-uniform mesh: for
$u \in C^2([A, B])$ with $|u''| \le M$,
$|s_+ - u'(x_i)| \le \frac{3}{4} M h_{\max}$. -/
theorem abs_nonuniformSlopePlus_sub_deriv_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M hMax : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge i) (hB : xEdge (i + 2) ≤ B)
    (hw_curr : nonuniformCellWidth xEdge i ≤ hMax)
    (hw_next : nonuniformCellWidth xEdge (i + 1) ≤ hMax) :
    |nonuniformSlopePlus xEdge (nonuniformCellAverageInt xEdge u) i -
        deriv u (nonuniformCellCenter xEdge i)| ≤
      (3 / 4) * M * hMax := by
  have hcm := nonuniformCellCenter_strictMono hmono
  have hD_pos : 0 < nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i :=
    sub_pos.mpr (hcm (lt_add_one i))
  have hi_Ioo : nonuniformCellCenter xEdge i ∈ Set.Ioo A B :=
    nonuniformCellCenter_mem_Ioo_of_subset hmono hA
      (hB.trans' (hmono.monotone (by omega)))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (Set.Ioo_subset_Icc_self hi_Ioo))
  have hp_Icc : nonuniformCellCenter xEdge (i + 1) ∈ Set.Icc A B :=
    Set.Ioo_subset_Icc_self (nonuniformCellCenter_mem_Ioo_of_subset hmono
      (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega))))
  have hw_curr_pos := nonuniformCellWidth_pos_of_strictMono hmono i
  have hw_next_pos := nonuniformCellWidth_pos_of_strictMono hmono (i + 1)
  have hd_eq : nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i =
      (nonuniformCellWidth xEdge i + nonuniformCellWidth xEdge (i + 1)) / 2 := by
    rw [nonuniformCellCenter_def, nonuniformCellCenter_def, nonuniformCellWidth_def,
      nonuniformCellWidth_def]
    ring
  have hu1 := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM (j := i) hA
    (hB.trans' (hmono.monotone (by omega)))
  have hu2 := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM (j := i + 1)
    (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega)))
  have ht1 : |u (nonuniformCellCenter xEdge i) -
      (u (nonuniformCellCenter xEdge i) - deriv u (nonuniformCellCenter xEdge i) * 0)| ≤
      (M / 2) * 0 ^ 2 := by
    simp
  have ht2 := abs_sub_taylor1_le hu hM hi_Ioo hp_Icc
  rw [nonuniformSlopePlus_def]
  exact abs_secant_cellAvg_sub_deriv_le hD_pos hM0
    le_rfl hD_pos.le (zero_add _) (le_trans hw_curr_pos.le hw_curr) (by linarith [hd_eq])
    hw_curr_pos.le hw_next_pos.le hw_curr hw_next (by linarith [hd_eq])
    hu1 hu2 ht1 ht2

/-- Pointwise cell-reconstruction error bound for an arbitrary slope `s : ℝ` on cell $i$:
$|\bar{u}_i + s(x - x_i) - u(x)| \le
  \frac{M}{4}(\Delta x_i)^2 + |s - u'(x_i)| \frac{\Delta x_i}{2}$. -/
theorem abs_nonuniformReconstruction_sub_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge i) (hB : xEdge (i + 1) ≤ B) (s : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (xEdge i) (xEdge (i + 1))) :
    |nonuniformCellAverageInt xEdge u i + s * (x - nonuniformCellCenter xEdge i) - u x| ≤
      (M / 4) * (nonuniformCellWidth xEdge i) ^ 2 +
        |s - deriv u (nonuniformCellCenter xEdge i)| * (nonuniformCellWidth xEdge i / 2) := by
  let c := nonuniformCellCenter xEdge i
  let w := nonuniformCellWidth xEdge i
  have hc_Ioo : c ∈ Set.Ioo A B := nonuniformCellCenter_mem_Ioo_of_subset hmono hA hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c (Set.Ioo_subset_Icc_self hc_Ioo))
  have hx_Icc : x ∈ Set.Icc A B := ⟨hA.trans hx.1, hx.2.trans hB⟩
  have hxc : |x - c| ≤ w / 2 := by
    rw [abs_le]
    have hl : c - xEdge i = w / 2 := nonuniformCellCenter_sub_left xEdge i
    have hr : xEdge (i + 1) - c = w / 2 := right_sub_nonuniformCellCenter xEdge i
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsq : (x - c) ^ 2 ≤ (w / 2) ^ 2 := by
    rw [← sq_abs (x - c)]
    exact sq_le_sq' (by linarith [abs_nonneg (x - c)]) hxc
  have havg := nonuniformCellAverageInt_sub_cellCenter_le hmono hu hM hA hB
  have htay := abs_sub_taylor1_le hu hM hc_Ioo hx_Icc
  have hid : nonuniformCellAverageInt xEdge u i + s * (x - c) - u x =
      (nonuniformCellAverageInt xEdge u i - u c) +
        (s - deriv u c) * (x - c) - (u x - (u c + deriv u c * (x - c))) := by
    ring
  rw [hid]
  have htri1 := abs_sub ((nonuniformCellAverageInt xEdge u i - u c) + (s - deriv u c) * (x - c))
    (u x - (u c + deriv u c * (x - c)))
  have htri2 := abs_add_le (nonuniformCellAverageInt xEdge u i - u c) ((s - deriv u c) * (x - c))
  have hslope_bd : |(s - deriv u c) * (x - c)| ≤ |s - deriv u c| * (w / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hxc (abs_nonneg _)
  have htay_bd : |u x - (u c + deriv u c * (x - c))| ≤ (M / 8) * w ^ 2 := by
    calc |u x - (u c + deriv u c * (x - c))|
        ≤ (M / 2) * (x - c) ^ 2 := htay
      _ ≤ (M / 2) * (w / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (M / 8) * w ^ 2 := by ring
  linarith

private lemma reconstruction_bound_of_slope_bound {w M hMax err : ℝ}
    (hw0 : 0 ≤ w) (hw : w ≤ hMax) (hM0 : 0 ≤ M) (herr : err ≤ (3 / 4) * M * hMax) :
    (M / 4) * w ^ 2 + err * (w / 2) ≤ (5 / 8) * M * hMax ^ 2 := by
  have hhMax0 : 0 ≤ hMax := hw0.trans hw
  have hw_sq : w ^ 2 ≤ hMax ^ 2 := sq_le_sq' (by linarith) hw
  have h1 : (M / 4) * w ^ 2 ≤ (M / 4) * hMax ^ 2 :=
    mul_le_mul_of_nonneg_left hw_sq (by positivity)
  have h2 : err * (w / 2) ≤ ((3 / 4) * M * hMax) * (hMax / 2) :=
    mul_le_mul herr (by linarith) (div_nonneg hw0 zero_le_two)
      (mul_nonneg (mul_nonneg (by norm_num) hM0) hhMax0)
  linarith

/-- Second-order $O(h_{\max}^2)$ pointwise reconstruction error using the reference slope
$s_R$: $|\bar{u}_i + s_R (x - x_i) - u(x)| \le \frac{5}{8} M h_{\max}^2$. -/
theorem abs_nonuniformRefSlope_reconstruction_sub_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M hMax : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge (i - 1)) (hB : xEdge (i + 2) ≤ B)
    (hw_prev : nonuniformCellWidth xEdge (i - 1) ≤ hMax)
    (hw_curr : nonuniformCellWidth xEdge i ≤ hMax)
    (hw_next : nonuniformCellWidth xEdge (i + 1) ≤ hMax)
    {x : ℝ} (hx : x ∈ Set.Icc (xEdge i) (xEdge (i + 1))) :
    |nonuniformCellAverageInt xEdge u i +
          nonuniformRefSlope xEdge (nonuniformCellAverageInt xEdge u) i *
            (x - nonuniformCellCenter xEdge i) - u x| ≤
      (5 / 8) * M * hMax ^ 2 := by
  have hi_Ioo : nonuniformCellCenter xEdge i ∈ Set.Ioo A B :=
    nonuniformCellCenter_mem_Ioo_of_subset hmono
      (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega)))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (Set.Ioo_subset_Icc_self hi_Ioo))
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).le
  have hrec := abs_nonuniformReconstruction_sub_le hmono hu hM
    (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega)))
    (nonuniformRefSlope xEdge (nonuniformCellAverageInt xEdge u) i) hx
  have href := abs_nonuniformRefSlope_sub_deriv_le hmono hu hM hA hB hw_prev hw_curr hw_next
  exact hrec.trans (reconstruction_bound_of_slope_bound hw0 hw_curr hM0 href)

/-- Any non-uniform high-resolution TVD slope `limitedSlopeNonuniform xEdge φ U i` lies in
`Set.uIcc (nonuniformSlopeMinus xEdge U i) (nonuniformSlopePlus xEdge U i)` for arbitrary cell
averages `U`. -/
theorem limitedSlopeNonuniform_mem_uIcc_of_isNonuniformHighResTVD {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {φ : ℝ → ℝ} (U : ℤ → ℝ) {i : ℤ}
    (hφ : IsNonuniformHighResTVD (stretchLeft xEdge i) (stretchRight xEdge i) φ) :
    limitedSlopeNonuniform xEdge φ U i ∈
      Set.uIcc (nonuniformSlopeMinus xEdge U i) (nonuniformSlopePlus xEdge U i) := by
  have hcm := nonuniformCellCenter_strictMono hmono
  have hdm_pos : 0 < nonuniformCellCenter xEdge i - nonuniformCellCenter xEdge (i - 1) :=
    sub_pos.mpr (hcm (sub_lt_self i one_pos))
  have hdp_pos : 0 < nonuniformCellCenter xEdge (i + 1) - nonuniformCellCenter xEdge i :=
    sub_pos.mpr (hcm (lt_add_one i))
  by_cases hmul : diffMinus U i * diffPlus U i ≤ 0
  · rw [limitedSlopeNonuniform_eq_zero_of_mul_nonpos xEdge φ hmul]
    have hs_prod : nonuniformSlopeMinus xEdge U i * nonuniformSlopePlus xEdge U i ≤ 0 := by
      rw [nonuniformSlopeMinus_def, nonuniformSlopePlus_def, div_mul_div_comm]
      exact div_nonpos_of_nonpos_of_nonneg hmul (mul_pos hdm_pos hdp_pos).le
    rw [Set.mem_uIcc]
    rcases le_total 0 (nonuniformSlopeMinus xEdge U i) with hm0 | hm0 <;>
      rcases le_total 0 (nonuniformSlopePlus xEdge U i) with hp0 | hp0
    · have hp_zero : nonuniformSlopeMinus xEdge U i * nonuniformSlopePlus xEdge U i = 0 :=
        le_antisymm hs_prod (mul_nonneg hm0 hp0)
      rcases mul_eq_zero.mp hp_zero with hmz | hpz
      · exact Or.inl ⟨hmz.le, hp0⟩
      · exact Or.inr ⟨hpz.le, hm0⟩
    · exact Or.inr ⟨hp0, hm0⟩
    · exact Or.inl ⟨hm0, hp0⟩
    · have hp_zero : nonuniformSlopeMinus xEdge U i * nonuniformSlopePlus xEdge U i = 0 :=
        le_antisymm hs_prod (mul_nonneg_of_nonpos_of_nonpos hm0 hp0)
      rcases mul_eq_zero.mp hp_zero with hmz | hpz
      · exact Or.inr ⟨hp0, hmz.symm.le⟩
      · exact Or.inl ⟨hm0, hpz.symm.le⟩
  · have hmul_pos : 0 < diffMinus U i * diffPlus U i := lt_of_not_ge hmul
    obtain ⟨hdt, hf_oo⟩ := (diffMinus_mul_diffPlus_pos_iff U i).mp hmul_pos
    have hf_cc : locIndicator U i ∈ Set.Icc (0 : ℝ) 1 := ⟨hf_oo.1.le, hf_oo.2.le⟩
    obtain ⟨hlo, hhi⟩ := hφ.1 (locIndicator U i) hf_cc
    rw [nonuniformHighResLower_def] at hlo
    rw [nonuniformHighResUpper_def] at hhi
    have hphi_lo :
        min (nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i))
            (nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i)) ≤
          φ (locIndicator U i) := hlo
    have hphi_hi : φ (locIndicator U i) ≤
        max (nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i))
            (nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i)) :=
      hhi.trans (max_le ((min_le_right _ _).trans (le_max_right _ _))
        ((min_le_left _ _).trans (le_max_left _ _)))
    have ha := stretchLeft_pos hmono i
    have hb := stretchRight_pos hmono i
    have hw := nonuniformCellWidth_pos_of_strictMono hmono i
    have href_ne : nonuniformRefSlope xEdge U i ≠ 0 := by
      rw [nonuniformRefSlope_eq_diffTotal_div hmono]
      exact div_ne_zero (mul_ne_zero two_ne_zero hdt) (mul_ne_zero (by linarith) hw.ne')
    have hm_eq : nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i)
        (locIndicator U i) * nonuniformRefSlope xEdge U i = nonuniformSlopeMinus xEdge U i := by
      rw [← nonuniformSlopeMinus_div_refSlope hmono hdt, div_mul_cancel₀ _ href_ne]
    have hp_eq : nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i)
        (locIndicator U i) * nonuniformRefSlope xEdge U i = nonuniformSlopePlus xEdge U i := by
      rw [← nonuniformSlopePlus_div_refSlope hmono hdt, div_mul_cancel₀ _ href_ne]
    have hs_eq : limitedSlopeNonuniform xEdge φ U i =
        φ (locIndicator U i) * nonuniformRefSlope xEdge U i := by
      rw [limitedSlopeNonuniform_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hmul
    rw [hs_eq, ← hm_eq, ← hp_eq, Set.mem_uIcc]
    have hmem_uIcc :
        φ (locIndicator U i) ∈ Set.uIcc
          (nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i))
          (nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i)) := by
      rw [Set.mem_uIcc]
      rcases le_total
          (nonuniformPhiMinus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i))
          (nonuniformPhiPlus (stretchLeft xEdge i) (stretchRight xEdge i) (locIndicator U i)) with
        hle | hle
      · rw [min_eq_left hle] at hphi_lo
        rw [max_eq_right hle] at hphi_hi
        exact Or.inl ⟨hphi_lo, hphi_hi⟩
      · rw [min_eq_right hle] at hphi_lo
        rw [max_eq_left hle] at hphi_hi
        exact Or.inr ⟨hphi_lo, hphi_hi⟩
    rw [Set.mem_uIcc] at hmem_uIcc
    rcases le_total 0 (nonuniformRefSlope xEdge U i) with hc | hc
    · rcases hmem_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨mul_le_mul_of_nonneg_right h1 hc, mul_le_mul_of_nonneg_right h2 hc⟩
      · exact Or.inr ⟨mul_le_mul_of_nonneg_right h1 hc, mul_le_mul_of_nonneg_right h2 hc⟩
    · rcases hmem_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨mul_le_mul_of_nonpos_right h2 hc, mul_le_mul_of_nonpos_right h1 hc⟩
      · exact Or.inl ⟨mul_le_mul_of_nonpos_right h2 hc, mul_le_mul_of_nonpos_right h1 hc⟩

/-- First-order $O(h_{\max})$ slope accuracy for any non-uniform high-resolution TVD slope limiter
on $u \in C^2([A, B])$ with $|u''| \le M$:
$|s_i^{\mathrm{lim}} - u'(x_i)| \le \frac{3}{4} M h_{\max}$. -/
theorem abs_limitedSlopeNonuniform_sub_deriv_le {xEdge : ℤ → ℝ} (hmono : StrictMono xEdge)
    {u : ℝ → ℝ} {A B M hMax : ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge (i - 1)) (hB : xEdge (i + 2) ≤ B)
    (hw_prev : nonuniformCellWidth xEdge (i - 1) ≤ hMax)
    (hw_curr : nonuniformCellWidth xEdge i ≤ hMax)
    (hw_next : nonuniformCellWidth xEdge (i + 1) ≤ hMax)
    {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD (stretchLeft xEdge i) (stretchRight xEdge i) φ) :
    |limitedSlopeNonuniform xEdge φ (nonuniformCellAverageInt xEdge u) i -
        deriv u (nonuniformCellCenter xEdge i)| ≤
      (3 / 4) * M * hMax := by
  let U := nonuniformCellAverageInt xEdge u
  have hmem := limitedSlopeNonuniform_mem_uIcc_of_isNonuniformHighResTVD hmono U hφ
  have hm := abs_nonuniformSlopeMinus_sub_deriv_le hmono hu hM hA
    (hB.trans' (hmono.monotone (by omega))) hw_prev hw_curr
  have hp := abs_nonuniformSlopePlus_sub_deriv_le hmono hu hM
    (hA.trans (hmono.monotone (by omega))) hB hw_curr hw_next
  rw [Set.mem_uIcc] at hmem
  rw [abs_le] at hm hp ⊢
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Second-order $O(h_{\max}^2)$ pointwise accuracy of `nonuniformPiecewiseLinear` with any
non-uniform high-resolution TVD slope limiter on cell $[x_{i-1/2}, x_{i+1/2})$:
$|\tilde{u}(x) - u(x)| \le \frac{5}{8} M h_{\max}^2$. -/
theorem abs_nonuniformPiecewiseLinear_limitedSlopeNonuniform_sub_le {xEdge : ℤ → ℝ}
    (hmono : StrictMono xEdge) {u : ℝ → ℝ} {A B M hMax : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc A B))
    (hM : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 u x| ≤ M) {i : ℤ}
    (hA : A ≤ xEdge (i - 1)) (hB : xEdge (i + 2) ≤ B)
    (hw_prev : nonuniformCellWidth xEdge (i - 1) ≤ hMax)
    (hw_curr : nonuniformCellWidth xEdge i ≤ hMax)
    (hw_next : nonuniformCellWidth xEdge (i + 1) ≤ hMax)
    {φ : ℝ → ℝ}
    (hφ : IsNonuniformHighResTVD (stretchLeft xEdge i) (stretchRight xEdge i) φ)
    {x : ℝ} (hx : x ∈ Set.Ico (xEdge i) (xEdge (i + 1))) :
    |nonuniformPiecewiseLinear xEdge (nonuniformCellAverageInt xEdge u)
        (limitedSlopeNonuniform xEdge φ (nonuniformCellAverageInt xEdge u)) x - u x| ≤
      (5 / 8) * M * hMax ^ 2 := by
  have hi_Ioo : nonuniformCellCenter xEdge i ∈ Set.Ioo A B :=
    nonuniformCellCenter_mem_Ioo_of_subset hmono
      (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega)))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (Set.Ioo_subset_Icc_self hi_Ioo))
  have hw0 := (nonuniformCellWidth_pos_of_strictMono hmono i).le
  rw [nonuniformPiecewiseLinear_eq_on_Ico hmono _ _ hx]
  have hrec := abs_nonuniformReconstruction_sub_le hmono hu hM
    (hA.trans (hmono.monotone (by omega))) (hB.trans' (hmono.monotone (by omega)))
    (limitedSlopeNonuniform xEdge φ (nonuniformCellAverageInt xEdge u) i)
    (Set.Ico_subset_Icc_self hx)
  have hsl := abs_limitedSlopeNonuniform_sub_deriv_le hmono hu hM hA hB hw_prev hw_curr hw_next hφ
  exact hrec.trans (reconstruction_bound_of_slope_bound hw0 hw_curr hM0 hsl)

end SmoothTaylorAccuracy

/-! ### Joint Non-Vacuity Witness on `nonuniformTwoStepGrid` with `repairedBergerVanLeer` -/

section JointNonVacuityWitness

/-- Every cell of `nonuniformTwoStepGrid` has width at least `1`, so $a\,\Delta t = 1/2$ satisfies
the global CFL bound $1/2 \le \Delta x_k$ across the entire mesh. -/
theorem one_le_nonuniformCellWidth_nonuniformTwoStepGrid (k : ℤ) :
    1 ≤ nonuniformCellWidth nonuniformTwoStepGrid k := by
  rw [nonuniformCellWidth_def, nonuniformTwoStepGrid_def, nonuniformTwoStepGrid_def]
  split_ifs with h1 h2
  · push_cast
    linarith
  · omega
  · have hk : k = 0 := by omega
    subst hk
    norm_num
  · push_cast
    linarith

/-- Joint non-vacuity TVD bounded-variation witness: `nonuniformREAStep` on `nonuniformTwoStepGrid`
with `repairedBergerVanLeer`, `dt = 1 / 2`, and `a = 1` preserves `HasBoundedDiscreteTV`. -/
theorem hasBoundedDiscreteTV_nonuniformREAStep_twoStepGrid_repairedBergerVanLeer {U : ℤ → ℝ}
    (hU : HasBoundedDiscreteTV U) :
    HasBoundedDiscreteTV
      (nonuniformREAStep nonuniformTwoStepGrid (1 / 2) 1 U
        (fun k ↦ limitedSlopeNonuniform nonuniformTwoStepGrid
          (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid k)
            (stretchRight nonuniformTwoStepGrid k)) U k)) :=
  hasBoundedDiscreteTV_nonuniformREAStep_of_isNonuniformHighResTVD_local
    strictMono_nonuniformTwoStepGrid (by norm_num)
    (fun k ↦ by linarith [one_le_nonuniformCellWidth_nonuniformTwoStepGrid k])
    isNonuniformHighResTVD_repairedBergerVanLeer_twoStepGrid hU

/-- Joint non-vacuity TV contraction witness: `nonuniformREAStep` on `nonuniformTwoStepGrid` with
`repairedBergerVanLeer`, `dt = 1 / 2`, and `a = 1` is total-variation diminishing. -/
theorem discreteTotalVariation_nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_le {U : ℤ → ℝ}
    (hU : HasBoundedDiscreteTV U) :
    discreteTotalVariation
        (nonuniformREAStep nonuniformTwoStepGrid (1 / 2) 1 U
          (fun k ↦ limitedSlopeNonuniform nonuniformTwoStepGrid
            (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid k)
              (stretchRight nonuniformTwoStepGrid k)) U k)) ≤
      discreteTotalVariation U :=
  discreteTotalVariation_nonuniformREAStep_le_of_isNonuniformHighResTVD_local
    strictMono_nonuniformTwoStepGrid (by norm_num)
    (fun k ↦ by linarith [one_le_nonuniformCellWidth_nonuniformTwoStepGrid k])
    isNonuniformHighResTVD_repairedBergerVanLeer_twoStepGrid hU

/-- Joint non-vacuity discrete maximum principle witness: `nonuniformREAStep` on
`nonuniformTwoStepGrid` with `repairedBergerVanLeer`, `dt = 1 / 2`, and `a = 1` preserves global
bounds $[m, M]$. -/
theorem nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_mem_Icc {m M : ℝ} {U : ℤ → ℝ}
    (hU : ∀ k, m ≤ U k ∧ U k ≤ M) (i : ℤ) :
    m ≤ nonuniformREAStep nonuniformTwoStepGrid (1 / 2) 1 U
        (fun k ↦ limitedSlopeNonuniform nonuniformTwoStepGrid
          (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid k)
            (stretchRight nonuniformTwoStepGrid k)) U k) i ∧
      nonuniformREAStep nonuniformTwoStepGrid (1 / 2) 1 U
        (fun k ↦ limitedSlopeNonuniform nonuniformTwoStepGrid
          (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid k)
            (stretchRight nonuniformTwoStepGrid k)) U k) i ≤ M :=
  nonuniformREAStep_mem_Icc_of_isNonuniformHighResTVD_local
    strictMono_nonuniformTwoStepGrid (by norm_num)
    (fun k ↦ by linarith [one_le_nonuniformCellWidth_nonuniformTwoStepGrid k])
    isNonuniformHighResTVD_repairedBergerVanLeer_twoStepGrid hU i

/-- Joint non-vacuity affine-exactness witness: `nonuniformREAStep` on `nonuniformTwoStepGrid` with
`repairedBergerVanLeer`, `dt = 1 / 2`, and `a = 1` transports any affine profile $m x_j + c$
exactly. -/
theorem nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_affine {m c : ℝ} {U : ℤ → ℝ}
    (hU : ∀ j, U j = m * nonuniformCellCenter nonuniformTwoStepGrid j + c) (i : ℤ) :
    nonuniformREAStep nonuniformTwoStepGrid (1 / 2) 1 U
        (fun k ↦ limitedSlopeNonuniform nonuniformTwoStepGrid
          (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid k)
            (stretchRight nonuniformTwoStepGrid k)) U k) i =
      m * (nonuniformCellCenter nonuniformTwoStepGrid i - 1 * (1 / 2)) + c :=
  nonuniformREAStep_limitedSlopeNonuniform_affine_local strictMono_nonuniformTwoStepGrid
    (fun j ↦ (isNonuniformHighResTVD_repairedBergerVanLeer_twoStepGrid j).apply_f2
      (stretchLeft_pos strictMono_nonuniformTwoStepGrid j)
      (stretchRight_pos strictMono_nonuniformTwoStepGrid j))
    (1 / 2) 1 hU i

/-- Grounded unit-step TV contraction witness on `nonuniformTwoStepGrid` with
`repairedBergerVanLeer` at `dt = 1 / 2` and `a = 1`: the updated discrete Heaviside step has
discrete total variation at most `1`. -/
theorem discreteTotalVariation_nonuniformREAStep_twoStepGrid_unitStep_le :
    discreteTotalVariation
        (nonuniformREAStep nonuniformTwoStepGrid (1 / 2) 1
          (fun j : ℤ ↦ if 0 ≤ j then (1 : ℝ) else 0)
          (fun k ↦ limitedSlopeNonuniform nonuniformTwoStepGrid
            (repairedBergerVanLeer (stretchLeft nonuniformTwoStepGrid k)
              (stretchRight nonuniformTwoStepGrid k))
            (fun j : ℤ ↦ if 0 ≤ j then (1 : ℝ) else 0) k)) ≤ 1 := by
  calc discreteTotalVariation _
      ≤ discreteTotalVariation (fun j : ℤ ↦ if 0 ≤ j then (1 : ℝ) else 0) :=
        discreteTotalVariation_nonuniformREAStep_twoStepGrid_repairedBergerVanLeer_le
          hasBoundedDiscreteTV_unitStep
    _ = 1 := discreteTotalVariation_unitStep

end JointNonVacuityWitness

end Papers.arxiv_2102_04435
