module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2109_03338.NullSpaceIPM

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Barrier Lagrangian Calculus, 4-Block KKT Jacobian, and Line Search

This module formalizes the differential calculus, full 4-block KKT Newton linearization, duality
measure, and fraction-to-the-boundary line search from Section 3 (``) and
Algorithm 1 (``) of Kai Pfeiffer and Ludovic Righetti (`arXiv:2109.03338`):

1. **Log-barrier objective and Lagrangian**: `barrierObj` and `barrierLagrangian` over arbitrary
   finite index types `n`, `m_e`, `m_i`, together with residual identities linking
   `barrierLagrangian` to `kktK2` and `kktK3`.
2. **Null-space duality measure**: `nipmDualityMeasure` ($\mu = \lambda_i^\top w_i / (n_z + m_i)$,
   guarded against zero denominator), coinciding at $n_z = 0$ with
   `Optimization.InteriorPoint.compMeasure`, with nonnegativity, strict positivity, and exact
   complementarity vanishing characterization.
3. **Fréchet stationarity equivalence ($\nabla_q \mathcal{L} = 0 \iff K = 0$)**: genuine
   `HasFDerivAt` derivatives of `barrierLagrangian` with respect to `y`, `lamE`, `lamI`, `wI` (and
   with respect to the stacked vector `q`), proving that stationarity of `barrierLagrangian` holds
   if and only if `IsKKTZero` holds.
4. **Stacked 4-block KKT map $K(q)$ and Jacobian $\nabla_q K$**: `KKTVarIdx`, `packKKTVar`,
   `kktResidualVec`, and `kktJacobianMat`, with `hasFDerivAt_kktResidualVec` proving that the
   Fréchet derivative of `kktResidualVec` is multiplication by `kktJacobianMat` and
   `kktJacobianMat_mulVec_packKKTVar_eq_neg_iff` bridging $\nabla_q K \Delta q = -K$ to
   `IsLinearizedKKTStep`.
5. **Dual/slack fraction-to-the-boundary line search**: `nipmMaxStep` and `nipmStepSize` built on
   `Optimization.InteriorPoint.stepToBoundary` (capped at the full Newton step `1`), proving strict
   interior positivity preservation for $\tau \in [0, 1)$, nonnegativity preservation for
   $\tau \in [0, 1]$, and a concrete `Fin 2` non-vacuity witness.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- **Barrier objective & Lagrangian**: `barrierObj`, `barrierObj_def`, `barrierObj_zero_sigMu`,
  `barrierLagrangian`, `barrierLagrangian_def`, `barrierLagrangian_eq_add_kktK2_kktK3`,
  `barrierLagrangian_eq_barrierObj_of_kktK2_kktK3`.
- **Duality measure**: `nipmDualityMeasure`, `nipmDualityMeasure_def`, `nipmDualityMeasure_eq_div`,
  `nipmDualityMeasure_zero_eq_compMeasure`, `nipmDualityMeasure_nonneg`, `nipmDualityMeasure_pos`,
  `nipmDualityMeasure_eq_zero_iff`.
- **Continuous linear maps & Fréchet stationarity**: `dotProductCLM`, `matrixMulVecCLM`,
  `hasFDerivAt_barrierLagrangian_y`, `hasFDerivAt_barrierLagrangian_lamE`,
  `hasFDerivAt_barrierLagrangian_lamI`, `hasFDerivAt_barrierLagrangian_wI`,
  `barrierLagrangian_stationary_iff_isKKTZero`.
- **4-block KKT vector & Jacobian**: `KKTVarIdx`, `packKKTVar`, `kktVarY`, `kktVarLamE`,
  `kktVarLamI`, `kktVarWI`, `kktResidualVec`, `kktJacobianMat`,
  `hasFDerivAt_barrierLagrangian_packed`, `fderiv_barrierLagrangian_packed_eq_zero_iff_isKKTZero`,
  `hasFDerivAt_kktResidualVec`, `kktJacobianMat_mulVec_packKKTVar`,
  `kktJacobianMat_mulVec_packKKTVar_eq_neg_iff`.
- **Fraction-to-the-boundary line search & witness**: `nipmMaxStep`, `nipmStepSize`,
  `nipmMaxStep_le_one`, `nipmMaxStep_pos`, `nipmStepSize_pos`, `nipmStepSize_preserves_pos`,
  `nipmStepSize_preserves_feas`, `exists_barrierCalculus_witness_fin_two`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`):
- Barrier problem and Lagrangian (Section 3, lines 193–208): `barrierObj`, `barrierLagrangian`.
- Duality measure $\mu = \lambda_i^\top w_i / (n_z + m_i)$ (Section 3, lines 211–215):
  `nipmDualityMeasure`, `nipmDualityMeasure_zero_eq_compMeasure`, `nipmDualityMeasure_eq_zero_iff`.
- Lagrangian stationarity $\nabla_q \mathcal{L} = 0 \iff K = 0$ (Section 3, lines 218–240,
  ``): `hasFDerivAt_barrierLagrangian_y`, `hasFDerivAt_barrierLagrangian_lamE`,
  `hasFDerivAt_barrierLagrangian_lamI`, `hasFDerivAt_barrierLagrangian_wI`,
  `barrierLagrangian_stationary_iff_isKKTZero`, `hasFDerivAt_barrierLagrangian_packed`,
  `fderiv_barrierLagrangian_packed_eq_zero_iff_isKKTZero`.
- Newton linearization $K(q) + \nabla_q K \Delta q = 0$ (Section 3, lines 250–263):
  `KKTVarIdx`, `packKKTVar`, `kktResidualVec`, `kktJacobianMat`, `hasFDerivAt_kktResidualVec`,
  `kktJacobianMat_mulVec_packKKTVar_eq_neg_iff`.
- Line search preserving `` (Section 3 lines 246–247, 266; Algorithm 1 lines
  647, 651): `nipmMaxStep`, `nipmStepSize`, `nipmStepSize_preserves_pos`,
  `nipmStepSize_preserves_feas`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Log-Barrier Objective and Lagrangian -/

section BarrierObjectiveAndLagrangian

variable {n m_e m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]

/-- Log-barrier objective `(1 / 2) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y - sigMu * ∑ j, Real.log (wI j)`
for primal vector `y`, slack vector `wI`, and barrier parameter `sigMu = σ * μ`. Strictly positive
slacks `∀ j, 0 < wI j` form the intended interior domain; outside `wI j > 0`, `Real.log` takes
Mathlib's totalized real logarithm values. -/
noncomputable def barrierObj (H : Matrix n n ℝ) (g : n → ℝ) (sigMu : ℝ) (y : n → ℝ)
    (wI : m_i → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y - sigMu * ∑ j, Real.log (wI j)

/-- Definitional unfolding of `barrierObj`. -/
theorem barrierObj_def (H : Matrix n n ℝ) (g : n → ℝ) (sigMu : ℝ) (y : n → ℝ) (wI : m_i → ℝ) :
    barrierObj H g sigMu y wI =
      (1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y - sigMu * ∑ j, Real.log (wI j) := by rfl

/-- At zero barrier parameter `sigMu = 0`, `barrierObj` reduces to the quadratic objective
`(1 / 2) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y`. -/
@[simp, grind =]
theorem barrierObj_zero_sigMu (H : Matrix n n ℝ) (g : n → ℝ) (y : n → ℝ) (wI : m_i → ℝ) :
    barrierObj H g 0 y wI = (1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y := by
  simp [barrierObj_def]

/-- At unit slacks `wI = fun _ ↦ 1`, the logarithmic barrier sum vanishes. -/
@[simp, grind =]
theorem barrierObj_ones_wI (H : Matrix n n ℝ) (g : n → ℝ) (sigMu : ℝ) (y : n → ℝ) :
    barrierObj H g sigMu y (fun _ : m_i ↦ 1) = (1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y := by
  simp [barrierObj_def]

/-- Log-barrier Lagrangian
`barrierObj H g sigMu y wI - lamE ⬝ᵥ (A_e *ᵥ y - b_e) - lamI ⬝ᵥ (A_i *ᵥ y - b_i - wI)`
associating multipliers `lamE` with `A_e y - b_e = 0` and `lamI` with `A_i y - b_i - wI = 0`.
Strictly positive slacks `∀ j, 0 < wI j` form the intended barrier domain. -/
noncomputable def barrierLagrangian (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ) (y : n → ℝ)
    (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) : ℝ :=
  barrierObj H g sigMu y wI - lamE ⬝ᵥ (A_e *ᵥ y - b_e) - lamI ⬝ᵥ (A_i *ᵥ y - b_i - wI)

/-- Definitional unfolding of `barrierLagrangian`. -/
theorem barrierLagrangian_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ) (y : n → ℝ)
    (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI wI =
      barrierObj H g sigMu y wI - lamE ⬝ᵥ (A_e *ᵥ y - b_e) -
        lamI ⬝ᵥ (A_i *ᵥ y - b_i - wI) := by rfl

/-- At zero multipliers `lamE = 0` and `lamI = 0`, `barrierLagrangian` reduces to `barrierObj`. -/
@[simp, grind =]
theorem barrierLagrangian_zero_multipliers (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ) (y : n → ℝ)
    (wI : m_i → ℝ) :
    barrierLagrangian H g A_e b_e A_i b_i sigMu y 0 0 wI = barrierObj H g sigMu y wI := by
  simp [barrierLagrangian_def]

/-- Decomposition of `barrierLagrangian` in terms of `kktK2` and `kktK3`. -/
theorem barrierLagrangian_eq_add_kktK2_kktK3 (H : Matrix n n ℝ) (g : n → ℝ)
    (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI wI =
      barrierObj H g sigMu y wI + kktK2 A_e b_e y ⬝ᵥ lamE + kktK3 A_i b_i y wI ⬝ᵥ lamI := by
  have he : A_e *ᵥ y - b_e = -(kktK2 A_e b_e y) := by
    ext i; simp [kktK2_apply]
  have hi : A_i *ᵥ y - b_i - wI = -(kktK3 A_i b_i y wI) := by
    ext j; simp [kktK3_apply]; ring
  rw [barrierLagrangian_def, he, hi, dotProduct_neg, dotProduct_neg,
    dotProduct_comm lamE (kktK2 A_e b_e y), dotProduct_comm lamI (kktK3 A_i b_i y wI)]
  ring

/-- Whenever equality and slack constraints `kktK2 = 0` and `kktK3 = 0` hold, `barrierLagrangian`
equals `barrierObj`. -/
theorem barrierLagrangian_eq_barrierObj_of_kktK2_kktK3 {H : Matrix n n ℝ} {g : n → ℝ}
    {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ}
    {sigMu : ℝ} {y : n → ℝ} {lamE : m_e → ℝ} {lamI wI : m_i → ℝ}
    (hk2 : kktK2 A_e b_e y = 0) (hk3 : kktK3 A_i b_i y wI = 0) :
    barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI wI = barrierObj H g sigMu y wI := by
  rw [barrierLagrangian_eq_add_kktK2_kktK3, hk2, hk3, zero_dotProduct, zero_dotProduct,
    add_zero, add_zero]

end BarrierObjectiveAndLagrangian

/-! ### 2. Null-Space Duality Measure -/

section DualityMeasure

variable {m_i : Type*} [Fintype m_i]

/-- Primal–dual barrier duality measure `(lamI ⬝ᵥ wI) / (n_z + card m_i)` parameterized by the
null-space dimension `n_z`, guarded to `0` when `n_z + Fintype.card m_i = 0`. -/
noncomputable def nipmDualityMeasure (n_z : ℕ) (lamI wI : m_i → ℝ) : ℝ :=
  if n_z + Fintype.card m_i = 0 then 0
  else (lamI ⬝ᵥ wI) / ((n_z + Fintype.card m_i : ℕ) : ℝ)

/-- Definitional unfolding of `nipmDualityMeasure`. -/
theorem nipmDualityMeasure_def (n_z : ℕ) (lamI wI : m_i → ℝ) :
    nipmDualityMeasure n_z lamI wI =
      if n_z + Fintype.card m_i = 0 then 0
      else (lamI ⬝ᵥ wI) / ((n_z + Fintype.card m_i : ℕ) : ℝ) := by rfl

/-- When `0 < n_z + Fintype.card m_i`, `nipmDualityMeasure` equals
`(lamI ⬝ᵥ wI) / ((n_z + Fintype.card m_i : ℕ) : ℝ)`. -/
theorem nipmDualityMeasure_eq_div {n_z : ℕ} (hpos : 0 < n_z + Fintype.card m_i)
    (lamI wI : m_i → ℝ) :
    nipmDualityMeasure n_z lamI wI = (lamI ⬝ᵥ wI) / ((n_z + Fintype.card m_i : ℕ) : ℝ) := by
  rw [nipmDualityMeasure_def, ite_eq_right_iff]
  intro h
  exact absurd h hpos.ne'

@[simp, grind =]
theorem nipmDualityMeasure_zero_left (n_z : ℕ) (wI : m_i → ℝ) :
    nipmDualityMeasure n_z 0 wI = 0 := by
  simp [nipmDualityMeasure_def]

@[simp, grind =]
theorem nipmDualityMeasure_zero_right (n_z : ℕ) (lamI : m_i → ℝ) :
    nipmDualityMeasure n_z lamI 0 = 0 := by
  simp [nipmDualityMeasure_def]

/-- `nipmDualityMeasure` is symmetric in `lamI` and `wI`. -/
theorem nipmDualityMeasure_comm (n_z : ℕ) (lamI wI : m_i → ℝ) :
    nipmDualityMeasure n_z lamI wI = nipmDualityMeasure n_z wI lamI := by
  simp only [nipmDualityMeasure_def, dotProduct_comm]

/-- At `n_z = 0`, `nipmDualityMeasure 0 lamI wI` coincides with
`Optimization.InteriorPoint.compMeasure lamI wI`. -/
@[simp, grind =]
theorem nipmDualityMeasure_zero_eq_compMeasure (lamI wI : m_i → ℝ) :
    nipmDualityMeasure 0 lamI wI = Optimization.InteriorPoint.compMeasure lamI wI := by
  simp [nipmDualityMeasure_def, Optimization.InteriorPoint.compMeasure_def]

/-- Under inequality nonnegativity `IsInequalityFeas lamI wI`, `nipmDualityMeasure` is
nonnegative. -/
theorem nipmDualityMeasure_nonneg (n_z : ℕ) {lamI wI : m_i → ℝ}
    (hfeas : IsInequalityFeas lamI wI) :
    0 ≤ nipmDualityMeasure n_z lamI wI := by
  rw [nipmDualityMeasure_def]
  split_ifs with hz
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hfeas.lamI_nonneg j)
      (hfeas.wI_nonneg j)) (Nat.cast_nonneg _)

/-- On a nonempty inequality index type with strictly positive slacks and multipliers,
`nipmDualityMeasure` is strictly positive. -/
theorem nipmDualityMeasure_pos [Nonempty m_i] (n_z : ℕ) {lamI wI : m_i → ℝ}
    (hw : ∀ j, 0 < wI j) (hlam : ∀ j, 0 < lamI j) :
    0 < nipmDualityMeasure n_z lamI wI := by
  have hcard : 0 < n_z + Fintype.card m_i :=
    Nat.add_pos_right n_z Fintype.card_pos
  rw [nipmDualityMeasure_eq_div hcard]
  have hsum : 0 < lamI ⬝ᵥ wI :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hlam j) (hw j)) Finset.univ_nonempty
  exact div_pos hsum (Nat.cast_pos.mpr hcard)

/-- Under `IsInequalityFeas lamI wI` and `0 < n_z + Fintype.card m_i`, `nipmDualityMeasure`
vanishes if and only if pairwise complementarity `lamI j * wI j = 0` holds for every `j`. -/
theorem nipmDualityMeasure_eq_zero_iff {n_z : ℕ} {lamI wI : m_i → ℝ}
    (hfeas : IsInequalityFeas lamI wI) (hpos : 0 < n_z + Fintype.card m_i) :
    nipmDualityMeasure n_z lamI wI = 0 ↔ ∀ j, lamI j * wI j = 0 := by
  have hden : ((n_z + Fintype.card m_i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [nipmDualityMeasure_eq_div hpos, div_eq_zero_iff, or_iff_left hden]
  change (∑ j : m_i, lamI j * wI j) = 0 ↔ ∀ j, lamI j * wI j = 0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hfeas.lamI_nonneg j)
    (hfeas.wI_nonneg j))]
  simp

end DualityMeasure

/-! ### 3. Continuous Linear Maps and Fréchet Stationarity of the Barrier Lagrangian -/

section ContinuousLinearMapsAndStationarity

/-- Continuous linear functional `d ↦ v ⬝ᵥ d` on `ι → ℝ`. -/
noncomputable def dotProductCLM {ι : Type*} [Fintype ι] (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    dotProductCLM v =
      ∑ i : ι, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i := by rfl

@[simp, grind =]
theorem dotProductCLM_apply {ι : Type*} [Fintype ι] (v d : ι → ℝ) :
    dotProductCLM v d = v ⬝ᵥ d := by
  simp [dotProductCLM_def, dotProduct]

@[simp, grind =]
theorem dotProductCLM_zero {ι : Type*} [Fintype ι] :
    dotProductCLM (0 : ι → ℝ) = 0 := by
  ext d; simp

@[simp, grind =]
theorem dotProductCLM_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    dotProductCLM v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro h
    ext i
    have hi := ContinuousLinearMap.ext_iff.mp h (Pi.single i 1)
    simpa [dotProductCLM_apply] using hi
  · rintro rfl
    exact dotProductCLM_zero

/-- Continuous linear map `d ↦ M *ᵥ d` induced by a matrix `M : Matrix α β ℝ`. -/
noncomputable def matrixMulVecCLM {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    (β → ℝ) →L[ℝ] (α → ℝ) :=
  ContinuousLinearMap.pi fun i : α ↦ dotProductCLM (M i)

/-- Definitional unfolding of `matrixMulVecCLM`. -/
theorem matrixMulVecCLM_def {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    matrixMulVecCLM M = ContinuousLinearMap.pi fun i : α ↦ dotProductCLM (M i) := by rfl

@[simp, grind =]
theorem matrixMulVecCLM_apply {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (d : β → ℝ) :
    matrixMulVecCLM M d = M *ᵥ d := by
  ext i
  simp [matrixMulVecCLM_def, Matrix.mulVec]

/-- Underlying linear map of `matrixMulVecCLM M` is `M.mulVecLin`. -/
@[simp, grind =]
theorem matrixMulVecCLM_toLinearMap {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    (matrixMulVecCLM M).toLinearMap = M.mulVecLin := by
  ext d i
  simp

private lemma hasFDerivAt_dotProduct_right {ι : Type*} [Fintype ι] (v y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ v ⬝ᵥ x) (dotProductCLM v) y := by
  have heq : (fun x : ι → ℝ ↦ v ⬝ᵥ x) = dotProductCLM v := by
    ext x; simp
  rw [heq]
  exact (dotProductCLM v).hasFDerivAt

private lemma hasFDerivAt_half_quadForm {n : Type*} [Fintype n] {H : Matrix n n ℝ}
    (hH : H.IsSymm) (y : n → ℝ) :
    HasFDerivAt (fun x : n → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)))
      (dotProductCLM (H *ᵥ y)) y := by
  have hquad : (fun x : n → ℝ ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x))) =
      fun x : n → ℝ ↦ (1 / 2 : ℝ) * ∑ i : n, ∑ j : n, x i * (H i j * x j) := by
    ext x
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]
  have hraw : HasFDerivAt (fun x : n → ℝ ↦ ∑ i : n, ∑ j : n, x i * (H i j * x j))
      (∑ i : n, ∑ j : n,
        (y i • (H i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j) +
          (H i j * y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i)) y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hi := hasFDerivAt_apply (𝕜 := ℝ) i y
    have hj := (hasFDerivAt_apply (𝕜 := ℝ) j y).const_mul (H i j)
    exact hi.fun_mul hj
  rw [hquad]
  convert hraw.const_mul (1 / 2 : ℝ) using 1
  ext d
  simp only [dotProductCLM_apply, dotProduct, Matrix.mulVec, FunLike.coe_smul,
    Pi.smul_apply, sum_apply, add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  have hswap : (∑ x : n, ∑ x_1 : n, y x * (H x x_1 * d x_1)) =
      ∑ i : n, ∑ j : n, H i j * y j * d i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH.apply j i]
    ring
  rw [hswap]
  have h1 : (∑ i : n, ∑ j : n, H i j * y j * d i) = ∑ i : n, (∑ j : n, H i j * y j) * d i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h1]
  ring

private lemma hasFDerivAt_sum_log {m_i : Type*} [Fintype m_i] {wI : m_i → ℝ}
    (hw : ∀ j, wI j ≠ 0) :
    HasFDerivAt (fun w : m_i → ℝ ↦ ∑ j : m_i, Real.log (w j))
      (dotProductCLM fun j ↦ (wI j)⁻¹) wI := by
  rw [dotProductCLM_def]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  exact (Real.hasDerivAt_log (hw j)).comp_hasFDerivAt wI (hasFDerivAt_apply (𝕜 := ℝ) j wI)

section PartialDerivatives

variable {n m_e m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]

/-- Partial Fréchet derivative of `barrierLagrangian` with respect to the primal variable `y`:
when `H.IsSymm`, the derivative is `dotProductCLM (kktK1 H g A_e A_i y lamE lamI)`. -/
theorem hasFDerivAt_barrierLagrangian_y {H : Matrix n n ℝ} (hH : H.IsSymm) (g : n → ℝ)
    (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    HasFDerivAt
      (fun y' : n → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y' lamE lamI wI)
      (dotProductCLM (kktK1 H g A_e A_i y lamE lamI)) y := by
  have hrewrite :
      (fun y' : n → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y' lamE lamI wI) =
      fun y' : n → ℝ ↦
        ((1 / 2 : ℝ) * (y' ⬝ᵥ (H *ᵥ y')) +
          (g - A_eᵀ *ᵥ lamE - A_iᵀ *ᵥ lamI) ⬝ᵥ y') +
          (-sigMu * ∑ j, Real.log (wI j) + lamE ⬝ᵥ b_e + lamI ⬝ᵥ (b_i + wI)) := by
    ext y'
    have he : lamE ⬝ᵥ (A_e *ᵥ y') = (A_eᵀ *ᵥ lamE) ⬝ᵥ y' := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have hi : lamI ⬝ᵥ (A_i *ᵥ y') = (A_iᵀ *ᵥ lamI) ⬝ᵥ y' := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    have he_sub : lamE ⬝ᵥ (A_e *ᵥ y' - b_e) = (A_eᵀ *ᵥ lamE) ⬝ᵥ y' - lamE ⬝ᵥ b_e := by
      rw [dotProduct_sub, he]
    have hi_sub : lamI ⬝ᵥ (A_i *ᵥ y' - b_i - wI) =
        (A_iᵀ *ᵥ lamI) ⬝ᵥ y' - lamI ⬝ᵥ (b_i + wI) := by
      have hsub : A_i *ᵥ y' - b_i - wI = A_i *ᵥ y' - (b_i + wI) := by
        ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hsub, dotProduct_sub, hi]
    rw [barrierLagrangian_def, barrierObj_def, he_sub, hi_sub, sub_dotProduct, sub_dotProduct]
    ring
  rw [hrewrite]
  have hq := hasFDerivAt_half_quadForm hH y
  have hl := hasFDerivAt_dotProduct_right (g - A_eᵀ *ᵥ lamE - A_iᵀ *ᵥ lamI) y
  have hsum := (hq.fun_add hl).add_const
    (-sigMu * ∑ j, Real.log (wI j) + lamE ⬝ᵥ b_e + lamI ⬝ᵥ (b_i + wI))
  convert hsum using 1
  ext dy
  simp only [dotProductCLM_apply, add_apply, kktK1_def, add_dotProduct, sub_dotProduct]
  ring

/-- Partial Fréchet derivative of `barrierLagrangian` with respect to the equality multiplier
`lamE`: the derivative is `dotProductCLM (kktK2 A_e b_e y)`. -/
theorem hasFDerivAt_barrierLagrangian_lamE (H : Matrix n n ℝ) (g : n → ℝ)
    (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    HasFDerivAt
      (fun lamE' : m_e → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE' lamI wI)
      (dotProductCLM (kktK2 A_e b_e y)) lamE := by
  have hrewrite :
      (fun lamE' : m_e → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE' lamI wI) =
      fun lamE' : m_e → ℝ ↦
        kktK2 A_e b_e y ⬝ᵥ lamE' + (barrierObj H g sigMu y wI + kktK3 A_i b_i y wI ⬝ᵥ lamI) := by
    ext lamE'
    rw [barrierLagrangian_eq_add_kktK2_kktK3]
    ring
  rw [hrewrite]
  exact (hasFDerivAt_dotProduct_right (kktK2 A_e b_e y) lamE).add_const _

/-- Partial Fréchet derivative of `barrierLagrangian` with respect to the inequality multiplier
`lamI`: the derivative is `dotProductCLM (kktK3 A_i b_i y wI)`. -/
theorem hasFDerivAt_barrierLagrangian_lamI (H : Matrix n n ℝ) (g : n → ℝ)
    (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    HasFDerivAt
      (fun lamI' : m_i → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI' wI)
      (dotProductCLM (kktK3 A_i b_i y wI)) lamI := by
  have hrewrite :
      (fun lamI' : m_i → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI' wI) =
      fun lamI' : m_i → ℝ ↦
        (barrierObj H g sigMu y wI + kktK2 A_e b_e y ⬝ᵥ lamE) + kktK3 A_i b_i y wI ⬝ᵥ lamI' := by
    ext lamI'
    rw [barrierLagrangian_eq_add_kktK2_kktK3]
  rw [hrewrite]
  exact (hasFDerivAt_dotProduct_right (kktK3 A_i b_i y wI) lamI).const_add _

/-- Partial Fréchet derivative of `barrierLagrangian` with respect to the slack vector `wI`:
when `∀ j, wI j ≠ 0`, the derivative is `dotProductCLM (fun j ↦ lamI j - sigMu / wI j)`. -/
theorem hasFDerivAt_barrierLagrangian_wI (H : Matrix n n ℝ) (g : n → ℝ)
    (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI : m_i → ℝ) {wI : m_i → ℝ}
    (hw : ∀ j, wI j ≠ 0) :
    HasFDerivAt
      (fun wI' : m_i → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI wI')
      (dotProductCLM fun j ↦ lamI j - sigMu / wI j) wI := by
  have hrewrite :
      (fun wI' : m_i → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI wI') =
      fun wI' : m_i → ℝ ↦
        ((1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y + kktK2 A_e b_e y ⬝ᵥ lamE +
            (b_i - A_i *ᵥ y) ⬝ᵥ lamI) +
          (lamI ⬝ᵥ wI' - sigMu * ∑ j, Real.log (wI' j)) := by
    ext wI'
    rw [barrierLagrangian_eq_add_kktK2_kktK3, barrierObj_def, kktK3_def, add_dotProduct,
      dotProduct_comm wI' lamI]
    ring
  rw [hrewrite]
  have hl := hasFDerivAt_dotProduct_right lamI wI
  have hlog := (hasFDerivAt_sum_log hw).const_mul sigMu
  convert (hl.fun_sub hlog).const_add
    ((1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)) + g ⬝ᵥ y + kktK2 A_e b_e y ⬝ᵥ lamE +
      (b_i - A_i *ᵥ y) ⬝ᵥ lamI) using 1
  ext dWI
  simp only [dotProductCLM_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    dotProduct, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- **Lagrangian stationarity equivalence**: when `H.IsSymm` and `∀ j, 0 < wI j`, all four partial
Fréchet derivatives of `barrierLagrangian` at `(y, lamE, lamI, wI)` vanish in `(· → ℝ) →L[ℝ] ℝ`
if and only if `IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu` holds. -/
theorem barrierLagrangian_stationary_iff_isKKTZero {H : Matrix n n ℝ} (hH : H.IsSymm)
    (g : n → ℝ) (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI : m_i → ℝ) {wI : m_i → ℝ}
    (hw : ∀ j, 0 < wI j) :
    (HasFDerivAt
        (fun y' : n → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y' lamE lamI wI)
        (0 : (n → ℝ) →L[ℝ] ℝ) y ∧
      HasFDerivAt
        (fun lamE' : m_e → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE' lamI wI)
        (0 : (m_e → ℝ) →L[ℝ] ℝ) lamE ∧
      HasFDerivAt
        (fun lamI' : m_i → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI' wI)
        (0 : (m_i → ℝ) →L[ℝ] ℝ) lamI ∧
      HasFDerivAt
        (fun wI' : m_i → ℝ ↦ barrierLagrangian H g A_e b_e A_i b_i sigMu y lamE lamI wI')
        (0 : (m_i → ℝ) →L[ℝ] ℝ) wI) ↔
      IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu := by
  have hy := hasFDerivAt_barrierLagrangian_y hH g A_e b_e A_i b_i sigMu y lamE lamI wI
  have hle := hasFDerivAt_barrierLagrangian_lamE H g A_e b_e A_i b_i sigMu y lamE lamI wI
  have hli := hasFDerivAt_barrierLagrangian_lamI H g A_e b_e A_i b_i sigMu y lamE lamI wI
  have hwi := hasFDerivAt_barrierLagrangian_wI H g A_e b_e A_i b_i sigMu y lamE lamI
    (fun j ↦ (hw j).ne')
  have hw_iff : (fun j ↦ lamI j - sigMu / wI j) = 0 ↔ kktK4 lamI wI sigMu = 0 := by
    rw [kktK4_eq_zero_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hwj : wI j ≠ 0 := (hw j).ne'
    simp only [Pi.zero_apply, sub_eq_zero]
    constructor <;> intro hj
    · rw [hj, div_mul_cancel₀ _ hwj]
    · rw [← hj, mul_div_cancel_right₀ _ hwj]
  rw [isKKTZero_iff]
  constructor
  · rintro ⟨hy0, hle0, hli0, hwi0⟩
    exact ⟨dotProductCLM_eq_zero_iff.mp (hy.unique hy0),
      dotProductCLM_eq_zero_iff.mp (hle.unique hle0),
      dotProductCLM_eq_zero_iff.mp (hli.unique hli0),
      hw_iff.mp (dotProductCLM_eq_zero_iff.mp (hwi.unique hwi0))⟩
  · rintro ⟨hk1, hk2, hk3, hk4⟩
    have hw0 : (fun j ↦ lamI j - sigMu / wI j) = 0 := hw_iff.mpr hk4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hk1] using hy
    · simpa [hk2] using hle
    · simpa [hk3] using hli
    · simpa [hw0] using hwi

end PartialDerivatives

end ContinuousLinearMapsAndStationarity

/-! ### 4. Stacked 4-Block KKT Residual Vector `K(q)` and Jacobian `∇_q K` -/

section FourBlockKKT

/-- Stacked 4-block KKT variable index `(n ⊕ m_e) ⊕ (m_i ⊕ m_i)` representing
`q = (y, lamE, lamI, wI)`. -/
abbrev KKTVarIdx (n m_e m_i : Type*) := (n ⊕ m_e) ⊕ (m_i ⊕ m_i)

section Packing

variable {n m_e m_i : Type*}

/-- Pack `(y, lamE, lamI, wI)` into a single vector on `KKTVarIdx n m_e m_i`. -/
def packKKTVar (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) : KKTVarIdx n m_e m_i → ℝ :=
  Sum.elim (Sum.elim y lamE) (Sum.elim lamI wI)

/-- Definitional unfolding of `packKKTVar`. -/
theorem packKKTVar_def (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    packKKTVar y lamE lamI wI = Sum.elim (Sum.elim y lamE) (Sum.elim lamI wI) := by rfl

@[simp, grind =]
theorem packKKTVar_inl_inl (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) (i : n) :
    packKKTVar y lamE lamI wI (Sum.inl (Sum.inl i)) = y i := by rfl

@[simp, grind =]
theorem packKKTVar_inl_inr (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) (i : m_e) :
    packKKTVar y lamE lamI wI (Sum.inl (Sum.inr i)) = lamE i := by rfl

@[simp, grind =]
theorem packKKTVar_inr_inl (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) (j : m_i) :
    packKKTVar y lamE lamI wI (Sum.inr (Sum.inl j)) = lamI j := by rfl

@[simp, grind =]
theorem packKKTVar_inr_inr (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) (j : m_i) :
    packKKTVar y lamE lamI wI (Sum.inr (Sum.inr j)) = wI j := by rfl

/-- Extract the primal block `y` from `q : KKTVarIdx n m_e m_i → ℝ`. -/
def kktVarY (q : KKTVarIdx n m_e m_i → ℝ) : n → ℝ := fun i ↦ q (Sum.inl (Sum.inl i))

/-- Definitional unfolding of `kktVarY`. -/
theorem kktVarY_def (q : KKTVarIdx n m_e m_i → ℝ) :
    kktVarY q = fun i ↦ q (Sum.inl (Sum.inl i)) := by rfl

@[simp, grind =]
theorem kktVarY_apply (q : KKTVarIdx n m_e m_i → ℝ) (i : n) :
    kktVarY q i = q (Sum.inl (Sum.inl i)) := by rfl

/-- Extract the equality-multiplier block `lamE` from `q : KKTVarIdx n m_e m_i → ℝ`. -/
def kktVarLamE (q : KKTVarIdx n m_e m_i → ℝ) : m_e → ℝ := fun i ↦ q (Sum.inl (Sum.inr i))

/-- Definitional unfolding of `kktVarLamE`. -/
theorem kktVarLamE_def (q : KKTVarIdx n m_e m_i → ℝ) :
    kktVarLamE q = fun i ↦ q (Sum.inl (Sum.inr i)) := by rfl

@[simp, grind =]
theorem kktVarLamE_apply (q : KKTVarIdx n m_e m_i → ℝ) (i : m_e) :
    kktVarLamE q i = q (Sum.inl (Sum.inr i)) := by rfl

/-- Extract the inequality-multiplier block `lamI` from `q : KKTVarIdx n m_e m_i → ℝ`. -/
def kktVarLamI (q : KKTVarIdx n m_e m_i → ℝ) : m_i → ℝ := fun j ↦ q (Sum.inr (Sum.inl j))

/-- Definitional unfolding of `kktVarLamI`. -/
theorem kktVarLamI_def (q : KKTVarIdx n m_e m_i → ℝ) :
    kktVarLamI q = fun j ↦ q (Sum.inr (Sum.inl j)) := by rfl

@[simp, grind =]
theorem kktVarLamI_apply (q : KKTVarIdx n m_e m_i → ℝ) (j : m_i) :
    kktVarLamI q j = q (Sum.inr (Sum.inl j)) := by rfl

/-- Extract the inequality-slack block `wI` from `q : KKTVarIdx n m_e m_i → ℝ`. -/
def kktVarWI (q : KKTVarIdx n m_e m_i → ℝ) : m_i → ℝ := fun j ↦ q (Sum.inr (Sum.inr j))

/-- Definitional unfolding of `kktVarWI`. -/
theorem kktVarWI_def (q : KKTVarIdx n m_e m_i → ℝ) :
    kktVarWI q = fun j ↦ q (Sum.inr (Sum.inr j)) := by rfl

@[simp, grind =]
theorem kktVarWI_apply (q : KKTVarIdx n m_e m_i → ℝ) (j : m_i) :
    kktVarWI q j = q (Sum.inr (Sum.inr j)) := by rfl

@[simp, grind =]
theorem kktVarY_packKKTVar (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    kktVarY (packKKTVar y lamE lamI wI) = y := by rfl

@[simp, grind =]
theorem kktVarLamE_packKKTVar (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    kktVarLamE (packKKTVar y lamE lamI wI) = lamE := by rfl

@[simp, grind =]
theorem kktVarLamI_packKKTVar (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    kktVarLamI (packKKTVar y lamE lamI wI) = lamI := by rfl

@[simp, grind =]
theorem kktVarWI_packKKTVar (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    kktVarWI (packKKTVar y lamE lamI wI) = wI := by rfl

@[simp, grind =]
theorem packKKTVar_unpack (q : KKTVarIdx n m_e m_i → ℝ) :
    packKKTVar (kktVarY q) (kktVarLamE q) (kktVarLamI q) (kktVarWI q) = q := by
  ext ((i | i) | (j | j)) <;> rfl

@[simp, grind =]
theorem packKKTVar_zero : packKKTVar (0 : n → ℝ) (0 : m_e → ℝ) (0 : m_i → ℝ) 0 = 0 := by
  ext ((i | i) | (j | j)) <;> rfl

theorem packKKTVar_neg (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    -(packKKTVar y lamE lamI wI) = packKKTVar (-y) (-lamE) (-lamI) (-wI) := by
  ext ((i | i) | (j | j)) <;> rfl

@[simp, grind =]
theorem packKKTVar_eq_iff {y₁ y₂ : n → ℝ} {lamE₁ lamE₂ : m_e → ℝ}
    {lamI₁ lamI₂ wI₁ wI₂ : m_i → ℝ} :
    packKKTVar y₁ lamE₁ lamI₁ wI₁ = packKKTVar y₂ lamE₂ lamI₂ wI₂ ↔
      y₁ = y₂ ∧ lamE₁ = lamE₂ ∧ lamI₁ = lamI₂ ∧ wI₁ = wI₂ := by
  constructor
  · intro h
    exact ⟨congrArg kktVarY h, congrArg kktVarLamE h,
      congrArg kktVarLamI h, congrArg kktVarWI h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp, grind =]
theorem packKKTVar_eq_zero_iff {y : n → ℝ} {lamE : m_e → ℝ} {lamI wI : m_i → ℝ} :
    packKKTVar y lamE lamI wI = 0 ↔ y = 0 ∧ lamE = 0 ∧ lamI = 0 ∧ wI = 0 := by
  rw [← packKKTVar_zero, packKKTVar_eq_iff]

end Packing

section ResidualAndJacobian

variable {n m_e m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i]

/-- Stacked 4-block KKT residual map `K(q) = (k_1, k_2, k_3, k_4)` on `KKTVarIdx n m_e m_i → ℝ`. -/
noncomputable def kktResidualVec (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ)
    (q : KKTVarIdx n m_e m_i → ℝ) : KKTVarIdx n m_e m_i → ℝ :=
  packKKTVar
    (kktK1 H g A_e A_i (kktVarY q) (kktVarLamE q) (kktVarLamI q))
    (kktK2 A_e b_e (kktVarY q))
    (kktK3 A_i b_i (kktVarY q) (kktVarWI q))
    (kktK4 (kktVarLamI q) (kktVarWI q) sigMu)

/-- Definitional unfolding of `kktResidualVec`. -/
theorem kktResidualVec_def (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ)
    (q : KKTVarIdx n m_e m_i → ℝ) :
    kktResidualVec H g A_e b_e A_i b_i sigMu q =
      packKKTVar
        (kktK1 H g A_e A_i (kktVarY q) (kktVarLamE q) (kktVarLamI q))
        (kktK2 A_e b_e (kktVarY q))
        (kktK3 A_i b_i (kktVarY q) (kktVarWI q))
        (kktK4 (kktVarLamI q) (kktVarWI q) sigMu) := by rfl

@[simp, grind =]
theorem kktResidualVec_packKKTVar (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ)
    (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI : m_i → ℝ) :
    kktResidualVec H g A_e b_e A_i b_i sigMu (packKKTVar y lamE lamI wI) =
      packKKTVar (kktK1 H g A_e A_i y lamE lamI) (kktK2 A_e b_e y) (kktK3 A_i b_i y wI)
        (kktK4 lamI wI sigMu) := by rfl

/-- `kktResidualVec` vanishes at `packKKTVar y lamE lamI wI` if and only if `IsKKTZero` holds. -/
theorem kktResidualVec_packKKTVar_eq_zero_iff {H : Matrix n n ℝ} {g : n → ℝ}
    {A_e : Matrix m_e n ℝ} {b_e : m_e → ℝ} {A_i : Matrix m_i n ℝ} {b_i : m_i → ℝ}
    {sigMu : ℝ} {y : n → ℝ} {lamE : m_e → ℝ} {lamI wI : m_i → ℝ} :
    kktResidualVec H g A_e b_e A_i b_i sigMu (packKKTVar y lamE lamI wI) = 0 ↔
      IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu := by
  rw [kktResidualVec_packKKTVar, packKKTVar_eq_zero_iff, isKKTZero_iff]

/-- Joint Fréchet derivative of `barrierLagrangian` with respect to the stacked vector
`q = (y, lamE, lamI, wI)` on `KKTVarIdx n m_e m_i → ℝ`. -/
theorem hasFDerivAt_barrierLagrangian_packed {H : Matrix n n ℝ} (hH : H.IsSymm)
    (g : n → ℝ) (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) {q : KKTVarIdx n m_e m_i → ℝ} (hw : ∀ j, kktVarWI q j ≠ 0) :
    HasFDerivAt
      (fun q' : KKTVarIdx n m_e m_i → ℝ ↦
        barrierLagrangian H g A_e b_e A_i b_i sigMu
          (kktVarY q') (kktVarLamE q') (kktVarLamI q') (kktVarWI q'))
      (dotProductCLM
        (packKKTVar
          (kktK1 H g A_e A_i (kktVarY q) (kktVarLamE q) (kktVarLamI q))
          (kktK2 A_e b_e (kktVarY q))
          (kktK3 A_i b_i (kktVarY q) (kktVarWI q))
          (fun j ↦ kktVarLamI q j - sigMu / kktVarWI q j))) q := by
  let pY : (KKTVarIdx n m_e m_i → ℝ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Sum.inl (Sum.inl i))
  let pW : (KKTVarIdx n m_e m_i → ℝ) →L[ℝ] (m_i → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Sum.inr (Sum.inr j))
  have hpY : HasFDerivAt kktVarY pY q := pY.hasFDerivAt
  have hpW : HasFDerivAt kktVarWI pW q := pW.hasFDerivAt
  have h1 : HasFDerivAt
      (fun q' ↦ (1 / 2 : ℝ) * (kktVarY q' ⬝ᵥ (H *ᵥ kktVarY q')) + g ⬝ᵥ kktVarY q' -
        sigMu * ∑ j, Real.log (kktVarWI q' j))
      ((dotProductCLM (H *ᵥ kktVarY q) + dotProductCLM g).comp pY -
        sigMu • (dotProductCLM fun j ↦ (kktVarWI q j)⁻¹).comp pW) q := by
    have hq := (hasFDerivAt_half_quadForm hH (kktVarY q)).comp q hpY
    have hg := (hasFDerivAt_dotProduct_right g (kktVarY q)).comp q hpY
    have hlog := ((hasFDerivAt_sum_log hw).comp q hpW).const_mul sigMu
    have h1' : HasFDerivAt
        (fun q' ↦ (1 / 2 : ℝ) * (kktVarY q' ⬝ᵥ (H *ᵥ kktVarY q')) + g ⬝ᵥ kktVarY q' -
          sigMu * ∑ j, Real.log (kktVarWI q' j))
        ((dotProductCLM (H *ᵥ kktVarY q)).comp pY + (dotProductCLM g).comp pY -
          sigMu • (dotProductCLM fun j ↦ (kktVarWI q j)⁻¹).comp pW) q :=
      (hq.fun_add hg).fun_sub hlog
    rw [ContinuousLinearMap.add_comp]
    exact h1'
  have h2 : HasFDerivAt (fun q' ↦ kktK2 A_e b_e (kktVarY q') ⬝ᵥ kktVarLamE q')
      (∑ i : m_e, (kktVarLamE q i • (dotProductCLM (-A_e i)).comp pY +
        kktK2 A_e b_e (kktVarY q) i • ContinuousLinearMap.proj (Sum.inl (Sum.inr i)))) q := by
    change HasFDerivAt
      (fun q' ↦ ∑ i : m_e, (b_e i - (A_e *ᵥ kktVarY q') i) * kktVarLamE q' i) _ q
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hki : HasFDerivAt (fun q' ↦ b_e i - (A_e *ᵥ kktVarY q') i)
        ((dotProductCLM (-A_e i)).comp pY) q := by
      have hlin : HasFDerivAt (fun y' : n → ℝ ↦ b_e i - (A_e *ᵥ y') i)
          (dotProductCLM (-A_e i)) (kktVarY q) := by
        have heq : (fun y' : n → ℝ ↦ b_e i - (A_e *ᵥ y') i) =
            fun y' ↦ b_e i + (-A_e i) ⬝ᵥ y' := by
          ext y'; simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
        rw [heq]
        exact (hasFDerivAt_dotProduct_right (-A_e i) (kktVarY q)).const_add (b_e i)
      exact hlin.comp q hpY
    have hli := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl (Sum.inr i)) q
    simpa [kktK2_apply, kktVarLamE_apply, add_comm] using hki.fun_mul hli
  have h3 : HasFDerivAt
      (fun q' ↦ kktK3 A_i b_i (kktVarY q') (kktVarWI q') ⬝ᵥ kktVarLamI q')
      (∑ j : m_i, (kktVarLamI q j • ((dotProductCLM (-A_i j)).comp pY +
          ContinuousLinearMap.proj (Sum.inr (Sum.inr j))) +
        kktK3 A_i b_i (kktVarY q) (kktVarWI q) j •
          ContinuousLinearMap.proj (Sum.inr (Sum.inl j)))) q := by
    change HasFDerivAt
      (fun q' ↦ ∑ j : m_i, (b_i j - (A_i *ᵥ kktVarY q') j + kktVarWI q' j) * kktVarLamI q' j) _ q
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hkj : HasFDerivAt (fun q' ↦ b_i j - (A_i *ᵥ kktVarY q') j + kktVarWI q' j)
        ((dotProductCLM (-A_i j)).comp pY + ContinuousLinearMap.proj (Sum.inr (Sum.inr j))) q := by
      have hlin : HasFDerivAt (fun y' : n → ℝ ↦ b_i j - (A_i *ᵥ y') j)
          (dotProductCLM (-A_i j)) (kktVarY q) := by
        have heq : (fun y' : n → ℝ ↦ b_i j - (A_i *ᵥ y') j) =
            fun y' ↦ b_i j + (-A_i j) ⬝ᵥ y' := by
          ext y'; simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
        rw [heq]
        exact (hasFDerivAt_dotProduct_right (-A_i j) (kktVarY q)).const_add (b_i j)
      exact (hlin.comp q hpY).fun_add (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr (Sum.inr j)) q)
    have hlj := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr (Sum.inl j)) q
    simpa [kktK3_apply, kktVarLamI_apply, add_comm] using hkj.fun_mul hlj
  have hrew :
      (fun q' : KKTVarIdx n m_e m_i → ℝ ↦
        barrierLagrangian H g A_e b_e A_i b_i sigMu
          (kktVarY q') (kktVarLamE q') (kktVarLamI q') (kktVarWI q')) =
      fun q' ↦ ((1 / 2 : ℝ) * (kktVarY q' ⬝ᵥ (H *ᵥ kktVarY q')) + g ⬝ᵥ kktVarY q' -
          sigMu * ∑ j, Real.log (kktVarWI q' j)) +
        kktK2 A_e b_e (kktVarY q') ⬝ᵥ kktVarLamE q' +
        kktK3 A_i b_i (kktVarY q') (kktVarWI q') ⬝ᵥ kktVarLamI q' := by
    ext q'
    rw [barrierLagrangian_eq_add_kktK2_kktK3, barrierObj_def]
  rw [hrew]
  convert (h1.fun_add h2).fun_add h3 using 1
  ext dq
  simp only [dotProductCLM_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, sum_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul]
  have hpY_eq : pY dq = kktVarY dq := rfl
  have hpW_eq : pW dq = kktVarWI dq := rfl
  rw [hpY_eq, hpW_eq]
  have hsum_pack :
      packKKTVar
        (kktK1 H g A_e A_i (kktVarY q) (kktVarLamE q) (kktVarLamI q))
        (kktK2 A_e b_e (kktVarY q))
        (kktK3 A_i b_i (kktVarY q) (kktVarWI q))
        (fun j ↦ kktVarLamI q j - sigMu / kktVarWI q j) ⬝ᵥ dq =
      kktK1 H g A_e A_i (kktVarY q) (kktVarLamE q) (kktVarLamI q) ⬝ᵥ kktVarY dq +
        kktK2 A_e b_e (kktVarY q) ⬝ᵥ kktVarLamE dq +
        kktK3 A_i b_i (kktVarY q) (kktVarWI q) ⬝ᵥ kktVarLamI dq +
        (fun j ↦ kktVarLamI q j - sigMu / kktVarWI q j) ⬝ᵥ kktVarWI dq := by
    simp only [dotProduct, Fintype.sum_sum_type, packKKTVar_inl_inl, packKKTVar_inl_inr,
      packKKTVar_inr_inl, packKKTVar_inr_inr, kktVarY_apply, kktVarLamE_apply, kktVarLamI_apply,
      kktVarWI_apply]
    ring
  rw [hsum_pack]
  have hAe : (∑ i : m_e, kktVarLamE q i * ((-A_e i) ⬝ᵥ kktVarY dq)) =
      -((A_eᵀ *ᵥ kktVarLamE q) ⬝ᵥ kktVarY dq) := by
    have hdot : (A_eᵀ *ᵥ kktVarLamE q) ⬝ᵥ kktVarY dq = kktVarLamE q ⬝ᵥ (A_e *ᵥ kktVarY dq) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hdot]
    simp only [dotProduct, Matrix.mulVec, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have hAi : (∑ j : m_i, kktVarLamI q j * ((-A_i j) ⬝ᵥ kktVarY dq)) =
      -((A_iᵀ *ᵥ kktVarLamI q) ⬝ᵥ kktVarY dq) := by
    have hdot : (A_iᵀ *ᵥ kktVarLamI q) ⬝ᵥ kktVarY dq = kktVarLamI q ⬝ᵥ (A_i *ᵥ kktVarY dq) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hdot]
    simp only [dotProduct, Matrix.mulVec, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have hk1_dot : kktK1 H g A_e A_i (kktVarY q) (kktVarLamE q) (kktVarLamI q) ⬝ᵥ kktVarY dq =
      (H *ᵥ kktVarY q) ⬝ᵥ kktVarY dq + g ⬝ᵥ kktVarY dq -
        (A_eᵀ *ᵥ kktVarLamE q) ⬝ᵥ kktVarY dq - (A_iᵀ *ᵥ kktVarLamI q) ⬝ᵥ kktVarY dq := by
    rw [kktK1_def, sub_dotProduct, sub_dotProduct, add_dotProduct]
  have hw_dot : (fun j ↦ kktVarLamI q j - sigMu / kktVarWI q j) ⬝ᵥ kktVarWI dq =
      kktVarLamI q ⬝ᵥ kktVarWI dq - sigMu * ((fun j ↦ (kktVarWI q j)⁻¹) ⬝ᵥ kktVarWI dq) := by
    simp only [dotProduct, div_eq_mul_inv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2a : (∑ x : m_e,
      (kktVarLamE q x * ((-A_e x) ⬝ᵥ kktVarY dq) +
        kktK2 A_e b_e (kktVarY q) x * dq (Sum.inl (Sum.inr x)))) =
      -((A_eᵀ *ᵥ kktVarLamE q) ⬝ᵥ kktVarY dq) + kktK2 A_e b_e (kktVarY q) ⬝ᵥ kktVarLamE dq := by
    rw [Finset.sum_add_distrib, hAe]; rfl
  have h3a : (∑ x : m_i,
      (kktVarLamI q x * ((-A_i x) ⬝ᵥ kktVarY dq + dq (Sum.inr (Sum.inr x))) +
        kktK3 A_i b_i (kktVarY q) (kktVarWI q) x * dq (Sum.inr (Sum.inl x)))) =
      -((A_iᵀ *ᵥ kktVarLamI q) ⬝ᵥ kktVarY dq) + kktVarLamI q ⬝ᵥ kktVarWI dq +
        kktK3 A_i b_i (kktVarY q) (kktVarWI q) ⬝ᵥ kktVarLamI dq := by
    have hexp : ∀ x : m_i,
        kktVarLamI q x * ((-A_i x) ⬝ᵥ kktVarY dq + dq (Sum.inr (Sum.inr x))) =
          kktVarLamI q x * ((-A_i x) ⬝ᵥ kktVarY dq) +
            kktVarLamI q x * dq (Sum.inr (Sum.inr x)) := fun x ↦ mul_add _ _ _
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hAi]; rfl
  rw [hk1_dot, hw_dot, h2a, h3a]
  ring

/-- Vanishing of the stacked Fréchet derivative of `barrierLagrangian` at
`packKKTVar y lamE lamI wI` is equivalent to `IsKKTZero`, when `H.IsSymm` and `∀ j, 0 < wI j`. -/
theorem fderiv_barrierLagrangian_packed_eq_zero_iff_isKKTZero {H : Matrix n n ℝ} (hH : H.IsSymm)
    (g : n → ℝ) (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (sigMu : ℝ) (y : n → ℝ) (lamE : m_e → ℝ) (lamI : m_i → ℝ) {wI : m_i → ℝ}
    (hw : ∀ j, 0 < wI j) :
    HasFDerivAt
      (fun q' : KKTVarIdx n m_e m_i → ℝ ↦
        barrierLagrangian H g A_e b_e A_i b_i sigMu
          (kktVarY q') (kktVarLamE q') (kktVarLamI q') (kktVarWI q'))
      (0 : (KKTVarIdx n m_e m_i → ℝ) →L[ℝ] ℝ) (packKKTVar y lamE lamI wI) ↔
      IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu := by
  have hd := hasFDerivAt_barrierLagrangian_packed hH g A_e b_e A_i b_i sigMu
    (q := packKKTVar y lamE lamI wI) (fun j ↦ (hw j).ne')
  have hw_iff : (fun j ↦ lamI j - sigMu / wI j) = 0 ↔ kktK4 lamI wI sigMu = 0 := by
    rw [kktK4_eq_zero_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    have hwj : wI j ≠ 0 := (hw j).ne'
    simp only [Pi.zero_apply, sub_eq_zero]
    constructor <;> intro hj
    · rw [hj, div_mul_cancel₀ _ hwj]
    · rw [← hj, mul_div_cancel_right₀ _ hwj]
  constructor
  · intro h0
    have heq := dotProductCLM_eq_zero_iff.mp (hd.unique h0)
    simp only [kktVarY_packKKTVar, kktVarLamE_packKKTVar, kktVarLamI_packKKTVar,
      kktVarWI_packKKTVar, packKKTVar_eq_zero_iff] at heq
    exact isKKTZero_iff.mpr ⟨heq.1, heq.2.1, heq.2.2.1, hw_iff.mp heq.2.2.2⟩
  · intro hkkt
    rcases isKKTZero_iff.mp hkkt with ⟨hk1, hk2, hk3, hk4⟩
    have hw0 : (fun j ↦ lamI j - sigMu / wI j) = 0 := hw_iff.mpr hk4
    simpa [hk1, hk2, hk3, hw0] using hd

end ResidualAndJacobian

section JacobianDef

variable {n m_e m_i : Type*} [DecidableEq m_i]

/-- 4×4 block KKT Jacobian matrix
`[[H, -A_eᵀ, -A_iᵀ, 0], [-A_e, 0, 0, 0], [-A_i, 0, 0, I], [0, 0, diag(wI), diag(lamI)]]`
indexed by `KKTVarIdx n m_e m_i`. -/
def kktJacobianMat (H : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (A_i : Matrix m_i n ℝ)
    (lamI wI : m_i → ℝ) : Matrix (KKTVarIdx n m_e m_i) (KKTVarIdx n m_e m_i) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks H (-A_eᵀ) (-A_e) 0)
    (Matrix.fromBlocks (-A_iᵀ) 0 0 0)
    (Matrix.fromBlocks (-A_i) 0 0 0)
    (Matrix.fromBlocks 0 (1 : Matrix m_i m_i ℝ) (Matrix.diagonal wI) (Matrix.diagonal lamI))

/-- Definitional unfolding of `kktJacobianMat`. -/
theorem kktJacobianMat_def (H : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (A_i : Matrix m_i n ℝ)
    (lamI wI : m_i → ℝ) :
    kktJacobianMat H A_e A_i lamI wI =
      Matrix.fromBlocks
        (Matrix.fromBlocks H (-A_eᵀ) (-A_e) 0)
        (Matrix.fromBlocks (-A_iᵀ) 0 0 0)
        (Matrix.fromBlocks (-A_i) 0 0 0)
        (Matrix.fromBlocks 0 (1 : Matrix m_i m_i ℝ)
          (Matrix.diagonal wI) (Matrix.diagonal lamI)) := by rfl

/-- Top-left 2×2 subblock of `kktJacobianMat` is `ipmAugmentedMat H A_e`. -/
@[simp, grind =]
theorem kktJacobianMat_inl_inl (H : Matrix n n ℝ) (A_e : Matrix m_e n ℝ) (A_i : Matrix m_i n ℝ)
    (lamI wI : m_i → ℝ) (r c : n ⊕ m_e) :
    kktJacobianMat H A_e A_i lamI wI (Sum.inl r) (Sum.inl c) = ipmAugmentedMat H A_e r c := by rfl

end JacobianDef

section JacobianCalculus

variable {n m_e m_i : Type*} [Fintype n] [Fintype m_e] [Fintype m_i] [DecidableEq m_i]

/-- Action of `kktJacobianMat` on a packed step `packKKTVar dX dLamE dLamI dWI`. -/
theorem kktJacobianMat_mulVec_packKKTVar (H : Matrix n n ℝ) (A_e : Matrix m_e n ℝ)
    (A_i : Matrix m_i n ℝ) (lamI wI : m_i → ℝ)
    (dX : n → ℝ) (dLamE : m_e → ℝ) (dLamI dWI : m_i → ℝ) :
    kktJacobianMat H A_e A_i lamI wI *ᵥ packKKTVar dX dLamE dLamI dWI =
      packKKTVar
        (H *ᵥ dX - A_eᵀ *ᵥ dLamE - A_iᵀ *ᵥ dLamI)
        ((-A_e) *ᵥ dX)
        ((-A_i) *ᵥ dX + dWI)
        (fun j ↦ wI j * dLamI j + lamI j * dWI j) := by
  have hcomp_l : packKKTVar dX dLamE dLamI dWI ∘ Sum.inl = Sum.elim dX dLamE := rfl
  have hcomp_r : packKKTVar dX dLamE dLamI dWI ∘ Sum.inr = Sum.elim dLamI dWI := rfl
  have h_elim_l1 : Sum.elim dX dLamE ∘ Sum.inl = dX := rfl
  have h_elim_l2 : Sum.elim dX dLamE ∘ Sum.inr = dLamE := rfl
  have h_elim_r1 : Sum.elim dLamI dWI ∘ Sum.inl = dLamI := rfl
  have h_elim_r2 : Sum.elim dLamI dWI ∘ Sum.inr = dWI := rfl
  rw [kktJacobianMat_def, Matrix.fromBlocks_mulVec, hcomp_l, hcomp_r,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    h_elim_l1, h_elim_l2, h_elim_r1, h_elim_r2]
  ext ((i | i) | (j | j))
  · simp only [Sum.elim_inl, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.zero_mulVec,
      add_zero, packKKTVar_inl_inl, Pi.sub_apply]
    ring
  · simp [Sum.elim_inr, packKKTVar_inl_inr]
  · simp [Sum.elim_inl, packKKTVar_inr_inl]
  · simp [Sum.elim_inr, packKKTVar_inr_inr, Matrix.mulVec_diagonal]

/-- Exact equivalence between the 4-block matrix Newton equation
`kktJacobianMat H A_e A_i lamI wI *ᵥ packKKTVar dX dLamE dLamI dWI = -packKKTVar k1 k2 k3 k4rhs`
and `IsLinearizedKKTStep`. -/
theorem kktJacobianMat_mulVec_packKKTVar_eq_neg_iff (H : Matrix n n ℝ) (g : n → ℝ)
    (A_e : Matrix m_e n ℝ) (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ)
    (y : n → ℝ) (lamE : m_e → ℝ) (lamI wI k4rhs : m_i → ℝ)
    (dX : n → ℝ) (dLamE : m_e → ℝ) (dLamI dWI : m_i → ℝ) :
    kktJacobianMat H A_e A_i lamI wI *ᵥ packKKTVar dX dLamE dLamI dWI =
        -(packKKTVar (kktK1 H g A_e A_i y lamE lamI) (kktK2 A_e b_e y) (kktK3 A_i b_i y wI)
            k4rhs) ↔
      IsLinearizedKKTStep H g A_e b_e A_i b_i y lamE lamI wI k4rhs dX dLamE dLamI dWI := by
  rw [kktJacobianMat_mulVec_packKKTVar, packKKTVar_neg, packKKTVar_eq_iff, isLinearizedKKTStep_iff]

/-- **Fréchet derivative of the 4-block KKT residual vector**: `kktResidualVec` has Fréchet
derivative `matrixMulVecCLM (kktJacobianMat H A_e A_i (kktVarLamI q) (kktVarWI q))` at every
point `q : KKTVarIdx n m_e m_i → ℝ`. -/
theorem hasFDerivAt_kktResidualVec (H : Matrix n n ℝ) (g : n → ℝ) (A_e : Matrix m_e n ℝ)
    (b_e : m_e → ℝ) (A_i : Matrix m_i n ℝ) (b_i : m_i → ℝ) (sigMu : ℝ)
    (q : KKTVarIdx n m_e m_i → ℝ) :
    HasFDerivAt (kktResidualVec H g A_e b_e A_i b_i sigMu)
      (matrixMulVecCLM (kktJacobianMat H A_e A_i (kktVarLamI q) (kktVarWI q))) q := by
  set J := kktJacobianMat H A_e A_i (kktVarLamI q) (kktVarWI q)
  rw [hasFDerivAt_pi']
  have hproj_comp : ∀ idx : KKTVarIdx n m_e m_i,
      (ContinuousLinearMap.proj idx).comp (matrixMulVecCLM J) = dotProductCLM (J idx) := by
    intro idx; ext dq
    simp [ContinuousLinearMap.comp_apply, matrixMulVecCLM_apply, Matrix.mulVec]
  rintro ((i | i) | (j | j))
  · rw [hproj_comp]
    have hrow : ∀ dq : KKTVarIdx n m_e m_i → ℝ,
        dotProductCLM (J (Sum.inl (Sum.inl i))) dq =
          (H *ᵥ kktVarY dq - A_eᵀ *ᵥ kktVarLamE dq - A_iᵀ *ᵥ kktVarLamI dq) i := by
      intro dq
      have hm := congrFun (kktJacobianMat_mulVec_packKKTVar H A_e A_i (kktVarLamI q) (kktVarWI q)
        (kktVarY dq) (kktVarLamE dq) (kktVarLamI dq) (kktVarWI dq)) (Sum.inl (Sum.inl i))
      rw [packKKTVar_unpack] at hm
      simpa [dotProductCLM_apply, Matrix.mulVec, J] using hm
    have hfun : (fun x : KKTVarIdx n m_e m_i → ℝ ↦
        kktResidualVec H g A_e b_e A_i b_i sigMu x (Sum.inl (Sum.inl i))) =
        fun x ↦ g i + dotProductCLM (J (Sum.inl (Sum.inl i))) x := by
      ext x; rw [hrow x]; simp [kktResidualVec_def, kktK1_apply]; ring
    rw [hfun]
    exact (dotProductCLM (J (Sum.inl (Sum.inl i)))).hasFDerivAt.const_add (g i)
  · rw [hproj_comp]
    have hrow : ∀ dq : KKTVarIdx n m_e m_i → ℝ,
        dotProductCLM (J (Sum.inl (Sum.inr i))) dq = -((A_e *ᵥ kktVarY dq) i) := by
      intro dq
      have hm := congrFun (kktJacobianMat_mulVec_packKKTVar H A_e A_i (kktVarLamI q) (kktVarWI q)
        (kktVarY dq) (kktVarLamE dq) (kktVarLamI dq) (kktVarWI dq)) (Sum.inl (Sum.inr i))
      rw [packKKTVar_unpack, packKKTVar_inl_inr, Matrix.neg_mulVec, Pi.neg_apply] at hm
      simpa [dotProductCLM_apply, Matrix.mulVec, J] using hm
    have hfun : (fun x : KKTVarIdx n m_e m_i → ℝ ↦
        kktResidualVec H g A_e b_e A_i b_i sigMu x (Sum.inl (Sum.inr i))) =
        fun x ↦ b_e i + dotProductCLM (J (Sum.inl (Sum.inr i))) x := by
      ext x; rw [hrow x]; simp [kktResidualVec_def, kktK2_apply, sub_eq_add_neg]
    rw [hfun]
    exact (dotProductCLM (J (Sum.inl (Sum.inr i)))).hasFDerivAt.const_add (b_e i)
  · rw [hproj_comp]
    have hrow : ∀ dq : KKTVarIdx n m_e m_i → ℝ,
        dotProductCLM (J (Sum.inr (Sum.inl j))) dq =
          -((A_i *ᵥ kktVarY dq) j) + kktVarWI dq j := by
      intro dq
      have hm := congrFun (kktJacobianMat_mulVec_packKKTVar H A_e A_i (kktVarLamI q) (kktVarWI q)
        (kktVarY dq) (kktVarLamE dq) (kktVarLamI dq) (kktVarWI dq)) (Sum.inr (Sum.inl j))
      rw [packKKTVar_unpack, packKKTVar_inr_inl, Pi.add_apply, Matrix.neg_mulVec,
        Pi.neg_apply] at hm
      simpa [dotProductCLM_apply, Matrix.mulVec, J] using hm
    have hfun : (fun x : KKTVarIdx n m_e m_i → ℝ ↦
        kktResidualVec H g A_e b_e A_i b_i sigMu x (Sum.inr (Sum.inl j))) =
        fun x ↦ b_i j + dotProductCLM (J (Sum.inr (Sum.inl j))) x := by
      ext x; rw [hrow x]; simp [kktResidualVec_def, kktK3_apply]; ring
    rw [hfun]
    exact (dotProductCLM (J (Sum.inr (Sum.inl j)))).hasFDerivAt.const_add (b_i j)
  · rw [hproj_comp]
    have hrow : ∀ dq : KKTVarIdx n m_e m_i → ℝ,
        dotProductCLM (J (Sum.inr (Sum.inr j))) dq =
          kktVarWI q j * kktVarLamI dq j + kktVarLamI q j * kktVarWI dq j := by
      intro dq
      have hm := congrFun (kktJacobianMat_mulVec_packKKTVar H A_e A_i (kktVarLamI q) (kktVarWI q)
        (kktVarY dq) (kktVarLamE dq) (kktVarLamI dq) (kktVarWI dq)) (Sum.inr (Sum.inr j))
      rw [packKKTVar_unpack] at hm
      simpa [dotProductCLM_apply, Matrix.mulVec, J] using hm
    have hfun : (fun x : KKTVarIdx n m_e m_i → ℝ ↦
        kktResidualVec H g A_e b_e A_i b_i sigMu x (Sum.inr (Sum.inr j))) =
        fun x ↦ x (Sum.inr (Sum.inl j)) * x (Sum.inr (Sum.inr j)) - sigMu := rfl
    rw [hfun]
    have hmul := ((hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr (Sum.inl j)) q).fun_mul
      (hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr (Sum.inr j)) q)).sub_const sigMu
    convert hmul using 1
    ext dq
    rw [hrow dq]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, kktVarLamI_apply, kktVarWI_apply]
    ring

end JacobianCalculus

end FourBlockKKT

/-! ### 5. Fraction-to-the-Boundary Line Search and Concrete `Fin 2` Witness -/

section LineSearch

variable {m_i : Type*} [Fintype m_i]

/-- Joint maximum primal-slack and dual-multiplier step size to the boundary of the nonnegative
orthant, capped at the full Newton step `1`:
`min 1 (min (stepToBoundary wI dWI) (stepToBoundary lamI dLamI))`. -/
noncomputable def nipmMaxStep (wI dWI lamI dLamI : m_i → ℝ) : ℝ :=
  min 1 (min (Optimization.InteriorPoint.stepToBoundary wI dWI)
    (Optimization.InteriorPoint.stepToBoundary lamI dLamI))

/-- Definitional unfolding of `nipmMaxStep`. -/
theorem nipmMaxStep_def (wI dWI lamI dLamI : m_i → ℝ) :
    nipmMaxStep wI dWI lamI dLamI =
      min 1 (min (Optimization.InteriorPoint.stepToBoundary wI dWI)
        (Optimization.InteriorPoint.stepToBoundary lamI dLamI)) := by rfl

/-- Fraction-to-the-boundary line-search step size `τ * nipmMaxStep wI dWI lamI dLamI`. -/
noncomputable def nipmStepSize (τ : ℝ) (wI dWI lamI dLamI : m_i → ℝ) : ℝ :=
  τ * nipmMaxStep wI dWI lamI dLamI

/-- Definitional unfolding of `nipmStepSize`. -/
theorem nipmStepSize_def (τ : ℝ) (wI dWI lamI dLamI : m_i → ℝ) :
    nipmStepSize τ wI dWI lamI dLamI = τ * nipmMaxStep wI dWI lamI dLamI := by rfl

/-- `nipmMaxStep` never exceeds the full Newton step `1`. -/
theorem nipmMaxStep_le_one (wI dWI lamI dLamI : m_i → ℝ) :
    nipmMaxStep wI dWI lamI dLamI ≤ 1 :=
  min_le_left _ _

/-- `nipmMaxStep` is bounded above by `stepToBoundary wI dWI`. -/
theorem nipmMaxStep_le_stepToBoundary_wI (wI dWI lamI dLamI : m_i → ℝ) :
    nipmMaxStep wI dWI lamI dLamI ≤ Optimization.InteriorPoint.stepToBoundary wI dWI :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- `nipmMaxStep` is bounded above by `stepToBoundary lamI dLamI`. -/
theorem nipmMaxStep_le_stepToBoundary_lamI (wI dWI lamI dLamI : m_i → ℝ) :
    nipmMaxStep wI dWI lamI dLamI ≤ Optimization.InteriorPoint.stepToBoundary lamI dLamI :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- When both direction vectors are coordinatewise nonnegative, `nipmMaxStep` equals `1`. -/
@[simp, grind =]
theorem nipmMaxStep_of_nonneg {wI dWI lamI dLamI : m_i → ℝ}
    (hdw : ∀ j, 0 ≤ dWI j) (hdl : ∀ j, 0 ≤ dLamI j) :
    nipmMaxStep wI dWI lamI dLamI = 1 := by
  rw [nipmMaxStep_def, Optimization.InteriorPoint.stepToBoundary_of_nonneg hdw,
    Optimization.InteriorPoint.stepToBoundary_of_nonneg hdl, min_self, min_self]

private lemma stepToBoundary_nonneg_of_nonneg {x dx : m_i → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ Optimization.InteriorPoint.stepToBoundary x dx := by
  by_cases h : ∃ j, dx j < 0
  · simp only [Optimization.InteriorPoint.stepToBoundary_def, h, ↓reduceDIte,
      Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    exact div_nonneg_of_nonpos (neg_nonpos.mpr (hx j)) hj.le
  · simp [Optimization.InteriorPoint.stepToBoundary_def, h]

/-- Under inequality nonnegativity `IsInequalityFeas lamI wI`, `nipmMaxStep` is nonnegative. -/
theorem nipmMaxStep_nonneg {wI lamI : m_i → ℝ} (dWI dLamI : m_i → ℝ)
    (hfeas : IsInequalityFeas lamI wI) :
    0 ≤ nipmMaxStep wI dWI lamI dLamI :=
  le_min zero_le_one (le_min (stepToBoundary_nonneg_of_nonneg hfeas.wI_nonneg)
    (stepToBoundary_nonneg_of_nonneg hfeas.lamI_nonneg))

/-- When `wI > 0` and `lamI > 0` coordinatewise, `nipmMaxStep` is strictly positive. -/
theorem nipmMaxStep_pos {wI lamI : m_i → ℝ} (dWI dLamI : m_i → ℝ)
    (hpos : ∀ j, 0 < wI j ∧ 0 < lamI j) :
    0 < nipmMaxStep wI dWI lamI dLamI :=
  lt_min zero_lt_one (lt_min
    (Optimization.InteriorPoint.stepToBoundary_pos fun j ↦ (hpos j).1)
    (Optimization.InteriorPoint.stepToBoundary_pos fun j ↦ (hpos j).2))

/-- When `0 < τ` and `∀ j, 0 < wI j ∧ 0 < lamI j`, `nipmStepSize` is strictly positive. -/
theorem nipmStepSize_pos {τ : ℝ} (hτ : 0 < τ) {wI lamI : m_i → ℝ} (dWI dLamI : m_i → ℝ)
    (hpos : ∀ j, 0 < wI j ∧ 0 < lamI j) :
    0 < nipmStepSize τ wI dWI lamI dLamI :=
  mul_pos hτ (nipmMaxStep_pos dWI dLamI hpos)

/-- For `0 ≤ τ` and `τ ≤ 1` under `IsInequalityFeas lamI wI`, `nipmStepSize` lies in `[0, 1]`. -/
theorem nipmStepSize_mem_Icc {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {wI lamI : m_i → ℝ} (dWI dLamI : m_i → ℝ) (hfeas : IsInequalityFeas lamI wI) :
    0 ≤ nipmStepSize τ wI dWI lamI dLamI ∧ nipmStepSize τ wI dWI lamI dLamI ≤ 1 := by
  have hm0 := nipmMaxStep_nonneg dWI dLamI hfeas
  have hm1 := nipmMaxStep_le_one wI dWI lamI dLamI
  exact ⟨mul_nonneg hτ0 hm0,
    (mul_le_mul_of_nonneg_right hτ1 hm0).trans (by simpa only [one_mul] using hm1)⟩

/-- **Strict interior positivity preservation**: for any fraction-to-the-boundary parameter
`0 ≤ τ < 1` and strictly positive `(wI, lamI)`, taking step `nipmStepSize τ wI dWI lamI dLamI`
preserves strict coordinatewise positivity of both `wI` and `lamI`. -/
theorem nipmStepSize_preserves_pos {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {wI lamI : m_i → ℝ} (dWI dLamI : m_i → ℝ) (hpos : ∀ j, 0 < wI j ∧ 0 < lamI j) (j : m_i) :
    0 < wI j + nipmStepSize τ wI dWI lamI dLamI * dWI j ∧
      0 < lamI j + nipmStepSize τ wI dWI lamI dLamI * dLamI j := by
  have hm_pos : 0 < nipmMaxStep wI dWI lamI dLamI := nipmMaxStep_pos dWI dLamI hpos
  have hα0 : 0 ≤ nipmStepSize τ wI dWI lamI dLamI := mul_nonneg hτ0 hm_pos.le
  have hα_lt : nipmStepSize τ wI dWI lamI dLamI < nipmMaxStep wI dWI lamI dLamI := by
    rw [nipmStepSize_def]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hτ1 hm_pos
  exact ⟨Optimization.InteriorPoint.add_smul_pos_of_lt_stepToBoundary (fun i ↦ (hpos i).1) hα0
      (hα_lt.trans_le (nipmMaxStep_le_stepToBoundary_wI wI dWI lamI dLamI)) j,
    Optimization.InteriorPoint.add_smul_pos_of_lt_stepToBoundary (fun i ↦ (hpos i).2) hα0
      (hα_lt.trans_le (nipmMaxStep_le_stepToBoundary_lamI wI dWI lamI dLamI)) j⟩

private lemma add_smul_nonneg_of_le_stepToBoundary {x dx : m_i → ℝ} (hx : ∀ j, 0 ≤ x j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ Optimization.InteriorPoint.stepToBoundary x dx) (j : m_i) :
    0 ≤ x j + α * dx j := by
  by_cases hj : dx j < 0
  · have hbound : α ≤ -x j / dx j :=
      hα.trans (Optimization.InteriorPoint.stepToBoundary_le_neg_div hj)
    have hmul : α * (-dx j) ≤ (-x j / dx j) * (-dx j) :=
      mul_le_mul_of_nonneg_right hbound (neg_pos.mpr hj).le
    have hsimp : (-x j / dx j) * (-dx j) = x j := by
      have hne : dx j ≠ 0 := hj.ne
      field_simp
    linarith
  · exact add_nonneg (hx j) (mul_nonneg hα0 (le_of_not_gt hj))

/-- **Nonnegativity feasibility preservation**: for any `0 ≤ τ ≤ 1` and feasible `(lamI, wI)`,
updating by `nipmStepSize τ wI dWI lamI dLamI` preserves `IsInequalityFeas`. -/
theorem nipmStepSize_preserves_feas {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {wI lamI : m_i → ℝ} (dWI dLamI : m_i → ℝ) (hfeas : IsInequalityFeas lamI wI) :
    IsInequalityFeas
      (lamI + nipmStepSize τ wI dWI lamI dLamI • dLamI)
      (wI + nipmStepSize τ wI dWI lamI dLamI • dWI) := by
  have hm0 : 0 ≤ nipmMaxStep wI dWI lamI dLamI := nipmMaxStep_nonneg dWI dLamI hfeas
  have hα0 : 0 ≤ nipmStepSize τ wI dWI lamI dLamI := mul_nonneg hτ0 hm0
  have hα_le : nipmStepSize τ wI dWI lamI dLamI ≤ nipmMaxStep wI dWI lamI dLamI := by
    rw [nipmStepSize_def]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ1 hm0
  rw [isInequalityFeas_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_smul_nonneg_of_le_stepToBoundary hfeas.wI_nonneg hα0
        (hα_le.trans (nipmMaxStep_le_stepToBoundary_wI wI dWI lamI dLamI)) j
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_smul_nonneg_of_le_stepToBoundary hfeas.lamI_nonneg hα0
        (hα_le.trans (nipmMaxStep_le_stepToBoundary_lamI wI dWI lamI dLamI)) j

end LineSearch

section Witness

/-- Concrete `Fin 2` non-vacuity witness jointly inhabiting `barrierLagrangian` Fréchet
stationarity (`IsKKTZero`), the 4-block Jacobian `kktJacobianMat` and Fréchet derivative of
`kktResidualVec`, positive duality measure `nipmDualityMeasure`, and fraction-to-the-boundary step
size `nipmStepSize` with active step clipping (`nipmMaxStep < 1`) preserving strict positivity. -/
theorem exists_barrierCalculus_witness_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (A_e : Matrix (Fin 1) (Fin 2) ℝ) (b_e : Fin 1 → ℝ)
      (A_i : Matrix (Fin 2) (Fin 2) ℝ) (b_i : Fin 2 → ℝ)
      (y : Fin 2 → ℝ) (lamE : Fin 1 → ℝ) (lamI wI dWI dLamI : Fin 2 → ℝ) (sigMu : ℝ),
      H.PosDef ∧ H.IsSymm ∧ (∀ j, 0 < wI j ∧ 0 < lamI j) ∧
      0 < nipmDualityMeasure 1 lamI wI ∧
      IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu ∧
      HasFDerivAt
        (fun q' : KKTVarIdx (Fin 2) (Fin 1) (Fin 2) → ℝ ↦
          barrierLagrangian H g A_e b_e A_i b_i sigMu
            (kktVarY q') (kktVarLamE q') (kktVarLamI q') (kktVarWI q'))
        (0 : (KKTVarIdx (Fin 2) (Fin 1) (Fin 2) → ℝ) →L[ℝ] ℝ) (packKKTVar y lamE lamI wI) ∧
      HasFDerivAt (kktResidualVec H g A_e b_e A_i b_i sigMu)
        (matrixMulVecCLM (kktJacobianMat H A_e A_i lamI wI))
        (packKKTVar y lamE lamI wI) ∧
      nipmMaxStep wI dWI lamI dLamI < 1 ∧
      0 < nipmStepSize (9 / 10 : ℝ) wI dWI lamI dLamI ∧
      (∀ j, 0 < wI j + nipmStepSize (9 / 10 : ℝ) wI dWI lamI dLamI * dWI j ∧
        0 < lamI j + nipmStepSize (9 / 10 : ℝ) wI dWI lamI dLamI * dLamI j) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g : Fin 2 → ℝ := 0
  let A_e : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1
  let b_e : Fin 1 → ℝ := 0
  let A_i : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b_i : Fin 2 → ℝ := 0
  let y : Fin 2 → ℝ := ![1, 1]
  let lamE : Fin 1 → ℝ := 0
  let lamI : Fin 2 → ℝ := ![1, 1]
  let wI : Fin 2 → ℝ := ![1, 1]
  let dWI : Fin 2 → ℝ := ![-2, 1]
  let dLamI : Fin 2 → ℝ := ![1, -4]
  let sigMu : ℝ := 1
  have hH_pd : H.PosDef := Matrix.PosDef.one
  have hH_symm : H.IsSymm := Matrix.isSymm_one
  have hpos : ∀ j : Fin 2, 0 < wI j ∧ 0 < lamI j := fun j ↦ by
    fin_cases j <;> simp [wI, lamI]
  have hmu : 0 < nipmDualityMeasure 1 lamI wI :=
    nipmDualityMeasure_pos 1 (fun j ↦ (hpos j).1) (fun j ↦ (hpos j).2)
  have hkkt : IsKKTZero H g A_e b_e A_i b_i y lamE lamI wI sigMu := by
    rw [isKKTZero_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [kktK1_apply, H, g, A_e, A_i, y, lamE, lamI,
        Matrix.mulVec, dotProduct]
    · ext i; fin_cases i
      simp [kktK2_apply, A_e, b_e, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [kktK3_apply, A_i, b_i, y, wI]
    · ext j; fin_cases j <;> simp [kktK4_apply, lamI, wI, sigMu]
  have hstat := (fderiv_barrierLagrangian_packed_eq_zero_iff_isKKTZero hH_symm g A_e b_e A_i b_i
    sigMu y lamE lamI (fun j ↦ (hpos j).1)).mpr hkkt
  have hjac := hasFDerivAt_kktResidualVec H g A_e b_e A_i b_i sigMu (packKKTVar y lamE lamI wI)
  have hmax_lt : nipmMaxStep wI dWI lamI dLamI < 1 := by
    have hd0 : dWI 0 < 0 := by simp [dWI]
    have hle := (nipmMaxStep_le_stepToBoundary_wI wI dWI lamI dLamI).trans
      (Optimization.InteriorPoint.stepToBoundary_le_neg_div hd0)
    have hval : -wI 0 / dWI 0 = (1 / 2 : ℝ) := by norm_num [wI, dWI]
    linarith
  refine ⟨H, g, A_e, b_e, A_i, b_i, y, lamE, lamI, wI, dWI, dLamI, sigMu,
    hH_pd, hH_symm, hpos, hmu, hkkt, hstat, hjac, hmax_lt,
    nipmStepSize_pos (by norm_num) dWI dLamI hpos,
    nipmStepSize_preserves_pos (by norm_num) (by norm_num) dWI dLamI hpos⟩

end Witness

end Papers.arxiv_2109_03338
