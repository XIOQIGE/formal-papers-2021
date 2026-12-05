module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.SystemModel

import Mathlib.Analysis.Matrix.Order

/-!
# Exact Infinite-Horizon LQG Control Cost Increase under Physical Watermarking

Lean 4 formalization of the closed-loop control-cost Lyapunov matrix $\Sigma_L$, the watermark
cost-sensitivity matrix $H = B^\top \Sigma_L B + U$, the exact infinite-horizon LQG control cost
increase $\Delta\mathrm{LQG} = \mathrm{tr}(H \Sigma_e)$ (both single-epoch stationary and
symmetric Cesàro limit forms), and a concrete `Fin 2` non-vacuity witness from
`arXiv:2101.01466v1`, proved under standard Lean axioms.

## Main declarations

- **Closed-Loop Control-Cost Lyapunov Matrix & Watermark Weight**: `lqgCostLyapunov`,
  `steinLinearMap_lqgCostLyapunov`, `lqgCostLyapunov_eq_zero`, `eq_lqgCostLyapunov_of_lyapunov`,
  `isSymm_lqgCostLyapunov`, `posSemidef_lqgCostLyapunov`, `posDef_lqgCostLyapunov`,
  `lqgCostLyapunov_watermarkLqrGain`, `lqgWatermarkWeight`, `isSymm_lqgWatermarkWeight`,
  `posSemidef_lqgWatermarkWeight`, `posDef_lqgWatermarkWeight`,
  `lqgWatermarkWeight_watermarkLqrGain`.
- **Exact LQG Cost Increase ($\Delta\mathrm{LQG}$)**: `deltaLQG`, `deltaLQG_zero`, `deltaLQG_add`,
  `deltaLQG_smul`, `deltaLQG_vecMulVec`, `deltaLQG_nonneg`, `trace_mul_steinSeries_transpose`,
  `integral_watermarkedStageCost_sub_eq_deltaLQG`, `cesaroWatermarkedStageCost_sub_eq_deltaLQG`,
  `tendsto_cesaroWatermarkedStageCost_sub`, `tendsto_integral_cesaroWatermarkedStageCost_sub`.
- **Concrete Non-Vacuity Witness**: `exists_isStabilizingFilterDARE_and_deltaLQG_pos_fin_two`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{eqn:cost_fun_J}`, `\label{th:deltaLQG}`, `\label{eqn:deltaLQG}`, `\label{eqn:H}`,
  `\label{eqn:Sigma_L}`: `lqgCostLyapunov`, `lqgCostLyapunov_eq_zero`,
  `eq_lqgCostLyapunov_of_lyapunov`, `lqgCostLyapunov_watermarkLqrGain`, `lqgWatermarkWeight`,
  `posDef_lqgWatermarkWeight`, `deltaLQG`, `deltaLQG_nonneg`,
  `integral_watermarkedStageCost_sub_eq_deltaLQG`, `cesaroWatermarkedStageCost_sub_eq_deltaLQG`,
  `tendsto_cesaroWatermarkedStageCost_sub`, `tendsto_integral_cesaroWatermarkedStageCost_sub`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

open scoped MatrixOrder in
private lemma trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {H Se : Matrix n n ℝ} (hH : H.PosSemidef) (hSe : Se.PosSemidef) : 0 ≤ (H * Se).trace := by
  classical
  let S : Matrix n n ℝ := CFC.sqrt Se
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Se)).isHermitian.isSymm
  have hS_sq : S * S = Se := CFC.sqrt_mul_sqrt_self Se (Matrix.nonneg_iff_posSemidef.mpr hSe)
  have htr : (H * Se).trace = (Sᵀ * H * S).trace := by
    rw [← hS_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, hS_symm.eq, Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ ↦ (posSemidef_transpose_mul_mul S hH).diag_nonneg

private lemma integrable_dotProduct_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (Q : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) : Integrable (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) μ := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (Q *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, Q i j * (X ω j * X ω i) := by
    ext ω
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (((hX j).integrable_mul (hX i)).const_mul (Q i j))

end PrivateHelpers

/-! ### Exact LQG Control Cost Increase ($\Delta\mathrm{LQG}$) -/

section LqgCostIncrease
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- Closed-loop control-cost Lyapunov matrix $\Sigma_L = \sum_{k=0}^\infty ((A + B L)^\top)^k
(W + L^\top U L) (A + B L)^k$, defined via `Matrix.steinSeries`. -/
noncomputable def lqgCostLyapunov (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) : Matrix nx nx ℝ :=
  Matrix.steinSeries (A + B * L) (W + Lᵀ * U * L)

/-- Definitional unfolding of `lqgCostLyapunov`. -/
theorem lqgCostLyapunov_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) :
    lqgCostLyapunov A B L W U = Matrix.steinSeries (A + B * L) (W + Lᵀ * U * L) := by rfl

/-- Entry `(i, j)` of `lqgCostLyapunov`. -/
@[simp, grind =] lemma lqgCostLyapunov_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) (i j : nx) :
    lqgCostLyapunov A B L W U i j = Matrix.steinSeries (A + B * L) (W + Lᵀ * U * L) i j := by rfl

/-- Stein operator evaluation `steinLinearMap (A + B * L) (lqgCostLyapunov A B L W U) =
W + Lᵀ * U * L` when `A + B * L` is Schur stable. -/
theorem steinLinearMap_lqgCostLyapunov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {L : Matrix np nx ℝ} (hABL : (A + B * L).IsSchurStable)
    (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) :
    Matrix.steinLinearMap (A + B * L) (lqgCostLyapunov A B L W U) = W + Lᵀ * U * L := by
  rw [lqgCostLyapunov_def]
  exact hABL.steinLinearMap_steinSeries (W + Lᵀ * U * L)

/-- Closed-loop discrete Lyapunov equation
$(A + B L)^\top \Sigma_L (A + B L) - \Sigma_L + L^\top U L + W = 0$ for `lqgCostLyapunov`. -/
theorem lqgCostLyapunov_eq_zero {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {L : Matrix np nx ℝ} (hABL : (A + B * L).IsSchurStable)
    (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) :
    (A + B * L)ᵀ * lqgCostLyapunov A B L W U * (A + B * L) -
        lqgCostLyapunov A B L W U + Lᵀ * U * L + W = 0 := by
  have h := steinLinearMap_lqgCostLyapunov hABL W U
  rw [Matrix.steinLinearMap_apply] at h
  rw [← neg_eq_zero]
  convert sub_eq_zero.mpr h using 1
  abel

/-- Uniqueness of the control-cost Lyapunov matrix under `(A + B * L).IsSchurStable`. -/
theorem eq_lqgCostLyapunov_of_lyapunov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {L : Matrix np nx ℝ} {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} {SL : Matrix nx nx ℝ}
    (hABL : (A + B * L).IsSchurStable)
    (hSL : (A + B * L)ᵀ * SL * (A + B * L) - SL + Lᵀ * U * L + W = 0) :
    SL = lqgCostLyapunov A B L W U := by
  rw [lqgCostLyapunov_def]
  refine hABL.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply]
  refine sub_eq_iff_eq_add.mpr ?_
  have h0 : SL - ((W + Lᵀ * U * L) + (A + B * L)ᵀ * SL * (A + B * L)) =
      -((A + B * L)ᵀ * SL * (A + B * L) - SL + Lᵀ * U * L + W) := by abel
  exact sub_eq_zero.mp (by rw [h0, hSL, neg_zero])

/-- Symmetry of `lqgCostLyapunov A B L W U` when `A + B * L` is Schur stable and `W, U` are
symmetric. -/
theorem isSymm_lqgCostLyapunov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} (hABL : (A + B * L).IsSchurStable)
    (hW : W.IsSymm) (hU : U.IsSymm) : (lqgCostLyapunov A B L W U).IsSymm := by
  rw [lqgCostLyapunov_def]
  exact hABL.isSymm_steinSeries (hW.add (isSymm_transpose_mul_mul L hU))

/-- Positive semidefiniteness of `lqgCostLyapunov` when `A + B * L` is Schur stable and
`W, U ≥ 0`. -/
theorem posSemidef_lqgCostLyapunov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} (hABL : (A + B * L).IsSchurStable)
    (hW : W.PosSemidef) (hU : U.PosSemidef) : (lqgCostLyapunov A B L W U).PosSemidef := by
  rw [lqgCostLyapunov_def]
  exact hABL.posSemidef_steinSeries (hW.add (posSemidef_transpose_mul_mul L hU))

/-- Strict positive definiteness of `lqgCostLyapunov` when `A + B * L` is Schur stable, `W > 0`,
and `U ≥ 0`. -/
theorem posDef_lqgCostLyapunov {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} (hABL : (A + B * L).IsSchurStable)
    (hW : W.PosDef) (hU : U.PosSemidef) : (lqgCostLyapunov A B L W U).PosDef := by
  rw [lqgCostLyapunov_def]
  exact hABL.posDef_steinSeries (hW.add_posSemidef (posSemidef_transpose_mul_mul L hU))

/-- **Optimal LQR specialization**: when `S` solves `Matrix.IsStabilizingDARE A B W U S` with
`W ≥ 0` and `U > 0`, `lqgCostLyapunov A B (watermarkLqrGain A B U S) W U = S`. -/
theorem lqgCostLyapunov_watermarkLqrGain [DecidableEq np] {A : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} {S : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hU : U.PosDef) (hS : Matrix.IsStabilizingDARE A B W U S) :
    lqgCostLyapunov A B (watermarkLqrGain A B U S) W U = S := by
  obtain ⟨hS_psd, hdare, hstab⟩ := Matrix.isStabilizingDARE_iff.mp hS
  have hquad : (watermarkLqrGain A B U S)ᵀ * U * watermarkLqrGain A B U S =
      (Matrix.lqrGain A B U S)ᵀ * U * Matrix.lqrGain A B U S := by
    simp only [watermarkLqrGain_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [lqgCostLyapunov_def, add_mul_watermarkLqrGain, hquad]
  exact (hstab.eq_steinSeries_of_steinLinearMap_eq
    (Matrix.steinLinearMap_of_dare hW hU hS_psd hdare)).symm

/-- Watermark cost-sensitivity matrix $H = B^\top \Sigma_L B + U$. -/
noncomputable def lqgWatermarkWeight (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) : Matrix np np ℝ :=
  Bᵀ * lqgCostLyapunov A B L W U * B + U

/-- Definitional unfolding of `lqgWatermarkWeight`. -/
theorem lqgWatermarkWeight_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) :
    lqgWatermarkWeight A B L W U = Bᵀ * lqgCostLyapunov A B L W U * B + U := by rfl

/-- Entry `(i, j)` of `lqgWatermarkWeight`. -/
@[simp, grind =] lemma lqgWatermarkWeight_apply (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) (i j : np) :
    lqgWatermarkWeight A B L W U i j = (Bᵀ * lqgCostLyapunov A B L W U * B) i j + U i j := by rfl

/-- Symmetry of `lqgWatermarkWeight` when `A + B * L` is Schur stable and `W, U` are symmetric. -/
theorem isSymm_lqgWatermarkWeight {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} (hABL : (A + B * L).IsSchurStable)
    (hW : W.IsSymm) (hU : U.IsSymm) : (lqgWatermarkWeight A B L W U).IsSymm := by
  rw [lqgWatermarkWeight_def]
  exact (isSymm_transpose_mul_mul B (isSymm_lqgCostLyapunov hABL hW hU)).add hU

/-- Positive semidefiniteness of `lqgWatermarkWeight` when `A + B * L` is Schur stable and
`W, U ≥ 0`. -/
theorem posSemidef_lqgWatermarkWeight {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {L : Matrix np nx ℝ} {W : Matrix nx nx ℝ} {U : Matrix np np ℝ}
    (hABL : (A + B * L).IsSchurStable) (hW : W.PosSemidef) (hU : U.PosSemidef) :
    (lqgWatermarkWeight A B L W U).PosSemidef := by
  rw [lqgWatermarkWeight_def]
  exact (posSemidef_transpose_mul_mul B (posSemidef_lqgCostLyapunov hABL hW hU)).add hU

/-- Strict positive definiteness of `lqgWatermarkWeight` when `A + B * L` is Schur stable,
`W ≥ 0`, and `U > 0`. -/
theorem posDef_lqgWatermarkWeight {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ}
    {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} (hABL : (A + B * L).IsSchurStable)
    (hW : W.PosSemidef) (hU : U.PosDef) : (lqgWatermarkWeight A B L W U).PosDef := by
  rw [lqgWatermarkWeight_def]
  exact hU.posSemidef_add (posSemidef_transpose_mul_mul B
    (posSemidef_lqgCostLyapunov hABL hW hU.posSemidef))

/-- At the optimal LQR gain `watermarkLqrGain A B U S`, `lqgWatermarkWeight` coincides with
`Matrix.lqrControlHessian B U S`. -/
theorem lqgWatermarkWeight_watermarkLqrGain [DecidableEq np] {A : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {W : Matrix nx nx ℝ} {U : Matrix np np ℝ} {S : Matrix nx nx ℝ}
    (hW : W.PosSemidef) (hU : U.PosDef) (hS : Matrix.IsStabilizingDARE A B W U S) :
    lqgWatermarkWeight A B (watermarkLqrGain A B U S) W U = Matrix.lqrControlHessian B U S := by
  rw [lqgWatermarkWeight_def, lqgCostLyapunov_watermarkLqrGain hW hU hS,
    Matrix.lqrControlHessian_def, add_comm]

/-- Steady-state LQG control cost increase $\Delta\mathrm{LQG} = \mathrm{tr}(H \Sigma_e)$ induced
by an i.i.d. physical watermark of covariance `Se`. -/
noncomputable def deltaLQG (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U Se : Matrix np np ℝ) : ℝ :=
  (lqgWatermarkWeight A B L W U * Se).trace

/-- Definitional unfolding of `deltaLQG`. -/
theorem deltaLQG_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U Se : Matrix np np ℝ) :
    deltaLQG A B L W U Se = (lqgWatermarkWeight A B L W U * Se).trace := by rfl

/-- Zero watermark covariance yields `deltaLQG ... 0 = 0`. -/
@[simp, grind =] lemma deltaLQG_zero (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) :
    deltaLQG A B L W U 0 = 0 := by
  simp [deltaLQG_def]

/-- Additivity of `deltaLQG` in the watermark covariance matrix. -/
theorem deltaLQG_add (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U S₁ S₂ : Matrix np np ℝ) :
    deltaLQG A B L W U (S₁ + S₂) = deltaLQG A B L W U S₁ + deltaLQG A B L W U S₂ := by
  rw [deltaLQG_def, deltaLQG_def, deltaLQG_def, Matrix.mul_add, Matrix.trace_add]

/-- Scalar homogeneity of `deltaLQG` in the watermark covariance matrix. -/
theorem deltaLQG_smul (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) (c : ℝ)
    (Se : Matrix np np ℝ) :
    deltaLQG A B L W U (c • Se) = c * deltaLQG A B L W U Se := by
  rw [deltaLQG_def, deltaLQG_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- For a rank-one watermark covariance $\Sigma_e = v v^\top$, `deltaLQG` equals $v^\top H v$. -/
theorem deltaLQG_vecMulVec (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (L : Matrix np nx ℝ) (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) (v : np → ℝ) :
    deltaLQG A B L W U (Matrix.vecMulVec v v) = v ⬝ᵥ (lqgWatermarkWeight A B L W U *ᵥ v) := by
  rw [deltaLQG_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity $\Delta\mathrm{LQG} \ge 0$ for `Se.PosSemidef` when `A + B * L` is Schur stable
and `W, U ≥ 0`. -/
theorem deltaLQG_nonneg {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ}
    {L : Matrix np nx ℝ} {W : Matrix nx nx ℝ} {U Se : Matrix np np ℝ}
    (hABL : (A + B * L).IsSchurStable) (hW : W.PosSemidef) (hU : U.PosSemidef)
    (hSe : Se.PosSemidef) : 0 ≤ deltaLQG A B L W U Se := by
  rw [deltaLQG_def]
  exact trace_mul_nonneg_of_posSemidef (posSemidef_lqgWatermarkWeight hABL hW hU) hSe

/-- **Trace-adjoint duality for `Matrix.steinSeries`**: for any Schur-stable `F : Matrix nx nx ℝ`,
$\mathrm{tr}(M\,\mathrm{steinSeries}(F^\top, N)) =
\mathrm{tr}(\mathrm{steinSeries}(F, M)\,N)$. -/
theorem trace_mul_steinSeries_transpose {F : Matrix nx nx ℝ} (hF : F.IsSchurStable)
    (M N : Matrix nx nx ℝ) :
    (M * Matrix.steinSeries Fᵀ N).trace = (Matrix.steinSeries F M * N).trace := by
  have hL : Tendsto (fun K : ℕ ↦ (M * ∑ k ∈ Finset.range K, ((Fᵀ)ᵀ ^ k) * N * (Fᵀ ^ k)).trace)
      atTop (𝓝 ((M * Matrix.steinSeries Fᵀ N).trace)) :=
    ((by fun_prop : Continuous fun X : Matrix nx nx ℝ ↦ (M * X).trace).tendsto _).comp
      (hF.transpose.hasSum_steinSeries N).tendsto_sum_nat
  have hR : Tendsto (fun K : ℕ ↦ ((∑ k ∈ Finset.range K, (Fᵀ ^ k) * M * (F ^ k)) * N).trace)
      atTop (𝓝 ((Matrix.steinSeries F M * N).trace)) :=
    ((by fun_prop : Continuous fun X : Matrix nx nx ℝ ↦ (X * N).trace).tendsto _).comp
      (hF.hasSum_steinSeries M).tendsto_sum_nat
  refine tendsto_nhds_unique hL (hR.congr fun K ↦ ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_transpose]
  calc (((Fᵀ ^ k) * M * (F ^ k)) * N).trace
      = ((Fᵀ ^ k) * (M * ((F ^ k) * N))).trace := by simp only [Matrix.mul_assoc]
    _ = ((M * ((F ^ k) * N)) * (Fᵀ ^ k)).trace :=
        Matrix.trace_mul_comm (Fᵀ ^ k) (M * ((F ^ k) * N))
    _ = (M * ((F ^ k) * N * (Fᵀ ^ k))).trace := by simp only [Matrix.mul_assoc]

section StochasticDeltaLQG
variable {Ω : Type*} [MeasurableSpace Ω] [Fintype nm] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Stochastic LQG cost-increase identity (single-epoch stationary form)**: on $(\Omega, \mu)$,
for zero-mean $L^2(\mu)$ steady-state filtered estimates, estimation errors (with equal error
covariance $\mathrm{Cov}(\tilde{x}) = \mathrm{Cov}(\tilde{x}_0)$), and watermark $e$ of covariance
`Se`, the expected stage-cost increase equals `deltaLQG A B L W U Se`. -/
theorem integral_watermarkedStageCost_sub_eq_deltaLQG
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ} {K : Matrix nx nm ℝ}
    (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) {Se : Matrix np np ℝ} {Sγ : Matrix nm nm ℝ}
    {xhat xtilde xhat₀ xtilde₀ : Ω → nx → ℝ} {e : Ω → np → ℝ}
    (hxhat : ∀ i, MemLp (fun ω ↦ xhat ω i) 2 μ) (hxtilde : ∀ i, MemLp (fun ω ↦ xtilde ω i) 2 μ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ) (hxhat₀ : ∀ i, MemLp (fun ω ↦ xhat₀ ω i) 2 μ)
    (hxtilde₀ : ∀ i, MemLp (fun ω ↦ xtilde₀ ω i) 2 μ)
    (hxhat_mean : vecMean μ xhat = 0) (hxtilde_mean : vecMean μ xtilde = 0)
    (he_mean : vecMean μ e = 0)
    (hxhat₀_mean : vecMean μ xhat₀ = 0) (hxtilde₀_mean : vecMean μ xtilde₀ = 0)
    (hxhat_xtilde : IsVecUncorrelated μ xhat xtilde) (hxhat_e : IsVecUncorrelated μ xhat e)
    (hxhat₀_xtilde₀ : IsVecUncorrelated μ xhat₀ xtilde₀)
    (hxtilde_cov : vecCov μ xtilde = vecCov μ xtilde₀) (he_cov : vecCov μ e = Se)
    (hABL : (A + B * L).IsSchurStable)
    (hxhat_lyap : (A + B * L) * vecCov μ xhat * (A + B * L)ᵀ - vecCov μ xhat +
      B * Se * Bᵀ + K * Sγ * Kᵀ = 0)
    (hxhat₀_lyap : (A + B * L) * vecCov μ xhat₀ * (A + B * L)ᵀ - vecCov μ xhat₀ +
      K * Sγ * Kᵀ = 0) :
    (∫ ω, ((xhat ω + xtilde ω) ⬝ᵥ (W *ᵥ (xhat ω + xtilde ω)) +
        watermarkedControl L (xhat ω) (e ω) ⬝ᵥ
          (U *ᵥ watermarkedControl L (xhat ω) (e ω))) ∂μ) -
      (∫ ω, ((xhat₀ ω + xtilde₀ ω) ⬝ᵥ (W *ᵥ (xhat₀ ω + xtilde₀ ω)) +
        (L *ᵥ xhat₀ ω) ⬝ᵥ (U *ᵥ (L *ᵥ xhat₀ ω))) ∂μ) = deltaLQG A B L W U Se := by
  have hx_lp : ∀ i, MemLp (fun ω ↦ (xhat ω + xtilde ω) i) 2 μ := fun i ↦ (hxhat i).add (hxtilde i)
  have hx₀_lp : ∀ i, MemLp (fun ω ↦ (xhat₀ ω + xtilde₀ ω) i) 2 μ :=
    fun i ↦ (hxhat₀ i).add (hxtilde₀ i)
  have hu_lp : ∀ i, MemLp (fun ω ↦ watermarkedControl L (xhat ω) (e ω) i) 2 μ := fun i ↦ by
    simp only [watermarkedControl_apply]
    exact (memLp_mulVec L hxhat i).add (he i)
  have hu₀_lp : ∀ i, MemLp (fun ω ↦ (L *ᵥ xhat₀ ω) i) 2 μ := memLp_mulVec L hxhat₀
  have hx_mean : vecMean μ (fun ω ↦ xhat ω + xtilde ω) = 0 := by
    rw [vecMean_add (fun i ↦ (hxhat i).integrable one_le_two)
      (fun i ↦ (hxtilde i).integrable one_le_two), hxhat_mean, hxtilde_mean, add_zero]
  have hx₀_mean : vecMean μ (fun ω ↦ xhat₀ ω + xtilde₀ ω) = 0 := by
    rw [vecMean_add (fun i ↦ (hxhat₀ i).integrable one_le_two)
      (fun i ↦ (hxtilde₀ i).integrable one_le_two), hxhat₀_mean, hxtilde₀_mean, add_zero]
  have hu_mean : vecMean μ (fun ω ↦ watermarkedControl L (xhat ω) (e ω)) = 0 := by
    simp_rw [watermarkedControl_def]
    rw [vecMean_add (fun i ↦ (memLp_mulVec L hxhat i).integrable one_le_two)
        (fun i ↦ (he i).integrable one_le_two),
      vecMean_mulVec L (fun i ↦ (hxhat i).integrable one_le_two),
      hxhat_mean, he_mean, Matrix.mulVec_zero, add_zero]
  have hu₀_mean : vecMean μ (fun ω ↦ L *ᵥ xhat₀ ω) = 0 := by
    rw [vecMean_mulVec L (fun i ↦ (hxhat₀ i).integrable one_le_two), hxhat₀_mean,
      Matrix.mulVec_zero]
  rw [integral_add (integrable_dotProduct_mulVec W hx_lp) (integrable_dotProduct_mulVec U hu_lp),
    integral_add (integrable_dotProduct_mulVec W hx₀_lp) (integrable_dotProduct_mulVec U hu₀_lp),
    integral_dotProduct_mulVec_eq_trace_add W hx_lp,
    integral_dotProduct_mulVec_eq_trace_add U hu_lp,
    integral_dotProduct_mulVec_eq_trace_add W hx₀_lp,
    integral_dotProduct_mulVec_eq_trace_add U hu₀_lp, hx_mean, hx₀_mean, hu_mean, hu₀_mean]
  simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
  have hu_cov : vecCov μ (fun ω ↦ watermarkedControl L (xhat ω) (e ω)) =
      L * vecCov μ xhat * Lᵀ + Se := by
    simp_rw [watermarkedControl_def]
    rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec L hxhat) he
        (isVecUncorrelated_mulVec_left hxhat he hxhat_e L), vecCov_mulVec L hxhat, he_cov]
  rw [vecCov_add_of_isVecUncorrelated hxhat hxtilde hxhat_xtilde,
    vecCov_add_of_isVecUncorrelated hxhat₀ hxtilde₀ hxhat₀_xtilde₀,
    hu_cov, vecCov_mulVec L hxhat₀, hxtilde_cov]
  set dP : Matrix nx nx ℝ := vecCov μ xhat - vecCov μ xhat₀
  have hdP_stein : Matrix.steinLinearMap (A + B * L)ᵀ dP = B * Se * Bᵀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    have hdiff : dP - (A + B * L) * dP * (A + B * L)ᵀ - B * Se * Bᵀ =
        ((A + B * L) * vecCov μ xhat₀ * (A + B * L)ᵀ - vecCov μ xhat₀ + K * Sγ * Kᵀ) -
          ((A + B * L) * vecCov μ xhat * (A + B * L)ᵀ - vecCov μ xhat +
            B * Se * Bᵀ + K * Sγ * Kᵀ) := by
      dsimp only [dP]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    exact sub_eq_zero.mp (by rw [hdiff, hxhat_lyap, hxhat₀_lyap, sub_self])
  have hdP_eq : dP = Matrix.steinSeries (A + B * L)ᵀ (B * Se * Bᵀ) :=
    hABL.transpose.eq_steinSeries_of_steinLinearMap_eq hdP_stein
  have hUL : ∀ X : Matrix nx nx ℝ, (U * (L * X * Lᵀ)).trace = ((Lᵀ * U * L) * X).trace :=
    fun X ↦ by
      rw [← Matrix.mul_assoc U (L * X) Lᵀ, Matrix.trace_mul_comm (U * (L * X)) Lᵀ]
      simp only [Matrix.mul_assoc]
  have hcost_diff :
      ((W * (vecCov μ xhat + vecCov μ xtilde₀)).trace +
          (U * (L * vecCov μ xhat * Lᵀ + Se)).trace) -
        ((W * (vecCov μ xhat₀ + vecCov μ xtilde₀)).trace +
          (U * (L * vecCov μ xhat₀ * Lᵀ)).trace) =
      ((W + Lᵀ * U * L) * dP).trace + (U * Se).trace := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, hUL (vecCov μ xhat), hUL (vecCov μ xhat₀), Matrix.add_mul,
      Matrix.trace_add]
    dsimp only [dP]
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    ring
  rw [hcost_diff, hdP_eq, trace_mul_steinSeries_transpose hABL, ← lqgCostLyapunov_def]
  have hBtr : (lqgCostLyapunov A B L W U * (B * Se * Bᵀ)).trace =
      ((Bᵀ * lqgCostLyapunov A B L W U * B) * Se).trace := by
    rw [← Matrix.mul_assoc _ (B * Se) Bᵀ, Matrix.trace_mul_comm _ Bᵀ]
    simp only [Matrix.mul_assoc]
  rw [hBtr, ← Matrix.trace_add, ← Matrix.add_mul, ← lqgWatermarkWeight_def, ← deltaLQG_def]

section StationaryCesaro
variable {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {L : Matrix np nx ℝ} {K : Matrix nx nm ℝ}
  (W : Matrix nx nx ℝ) (U : Matrix np np ℝ) {Se : Matrix np np ℝ} {Sγ : Matrix nm nm ℝ}
  {xhat xtilde xhat₀ xtilde₀ : ℤ → Ω → nx → ℝ} {e : ℤ → Ω → np → ℝ}
  (hxhat : ∀ k i, MemLp (fun ω ↦ xhat k ω i) 2 μ)
  (hxtilde : ∀ k i, MemLp (fun ω ↦ xtilde k ω i) 2 μ)
  (he : ∀ k i, MemLp (fun ω ↦ e k ω i) 2 μ) (hxhat₀ : ∀ k i, MemLp (fun ω ↦ xhat₀ k ω i) 2 μ)
  (hxtilde₀ : ∀ k i, MemLp (fun ω ↦ xtilde₀ k ω i) 2 μ)
  (hxhat_mean : ∀ k, vecMean μ (xhat k) = 0) (hxtilde_mean : ∀ k, vecMean μ (xtilde k) = 0)
  (he_mean : ∀ k, vecMean μ (e k) = 0)
  (hxhat₀_mean : ∀ k, vecMean μ (xhat₀ k) = 0) (hxtilde₀_mean : ∀ k, vecMean μ (xtilde₀ k) = 0)
  (hxhat_xtilde : ∀ k, IsVecUncorrelated μ (xhat k) (xtilde k))
  (hxhat_e : ∀ k, IsVecUncorrelated μ (xhat k) (e k))
  (hxhat₀_xtilde₀ : ∀ k, IsVecUncorrelated μ (xhat₀ k) (xtilde₀ k))
  (hxtilde_cov : ∀ k, vecCov μ (xtilde k) = vecCov μ (xtilde₀ k))
  (he_cov : ∀ k, vecCov μ (e k) = Se) (hABL : (A + B * L).IsSchurStable)
  (hxhat_lyap : ∀ k, (A + B * L) * vecCov μ (xhat k) * (A + B * L)ᵀ - vecCov μ (xhat k) +
    B * Se * Bᵀ + K * Sγ * Kᵀ = 0)
  (hxhat₀_lyap : ∀ k, (A + B * L) * vecCov μ (xhat₀ k) * (A + B * L)ᵀ - vecCov μ (xhat₀ k) +
    K * Sγ * Kᵀ = 0)
include hxhat hxtilde he hxhat₀ hxtilde₀ hxhat_mean hxtilde_mean he_mean hxhat₀_mean
  hxtilde₀_mean hxhat_xtilde hxhat_e hxhat₀_xtilde₀ hxtilde_cov he_cov hABL hxhat_lyap hxhat₀_lyap

/-- Exact horizon-$T$ symmetric Cesàro stage-cost difference identity for a stationary
$\mathbb{Z}$-indexed family of watermarked and unwatermarked closed-loop LQG processes. -/
theorem cesaroWatermarkedStageCost_sub_eq_deltaLQG (T : ℕ) :
    ((2 * (T : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        ∫ ω, ((xhat k ω + xtilde k ω) ⬝ᵥ (W *ᵥ (xhat k ω + xtilde k ω)) +
          watermarkedControl L (xhat k ω) (e k ω) ⬝ᵥ
            (U *ᵥ watermarkedControl L (xhat k ω) (e k ω))) ∂μ) -
      ((2 * (T : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
        ∫ ω, ((xhat₀ k ω + xtilde₀ k ω) ⬝ᵥ (W *ᵥ (xhat₀ k ω + xtilde₀ k ω)) +
          (L *ᵥ xhat₀ k ω) ⬝ᵥ (U *ᵥ (L *ᵥ xhat₀ k ω))) ∂μ) = deltaLQG A B L W U Se := by
  have hstep := fun k : ℤ ↦
    integral_watermarkedStageCost_sub_eq_deltaLQG W U (hxhat k) (hxtilde k)
      (he k) (hxhat₀ k) (hxtilde₀ k) (hxhat_mean k) (hxtilde_mean k) (he_mean k)
      (hxhat₀_mean k) (hxtilde₀_mean k) (hxhat_xtilde k) (hxhat_e k) (hxhat₀_xtilde₀ k)
      (hxtilde_cov k) (he_cov k) hABL (hxhat_lyap k) (hxhat₀_lyap k)
  have hcard : ((Finset.Icc (-(T : ℤ)) (T : ℤ)).card : ℝ) = 2 * (T : ℝ) + 1 := by
    rw [Int.card_Icc, show ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 by omega]
    push_cast
    ring
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hstep]
  rw [Finset.sum_const, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ (by positivity)]

/-- **Infinite-horizon symmetric Cesàro limit form of $\Delta\mathrm{LQG}$** (sum of stage
expectations over $\{-T, \dots, T\}$). -/
theorem tendsto_cesaroWatermarkedStageCost_sub :
    Tendsto
      (fun T : ℕ ↦
        ((2 * (T : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ∫ ω, ((xhat k ω + xtilde k ω) ⬝ᵥ (W *ᵥ (xhat k ω + xtilde k ω)) +
              watermarkedControl L (xhat k ω) (e k ω) ⬝ᵥ
                (U *ᵥ watermarkedControl L (xhat k ω) (e k ω))) ∂μ) -
          ((2 * (T : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ∫ ω, ((xhat₀ k ω + xtilde₀ k ω) ⬝ᵥ (W *ᵥ (xhat₀ k ω + xtilde₀ k ω)) +
              (L *ᵥ xhat₀ k ω) ⬝ᵥ (U *ᵥ (L *ᵥ xhat₀ k ω))) ∂μ))
      atTop (𝓝 (deltaLQG A B L W U Se)) :=
  tendsto_const_nhds.congr fun T ↦
    (cesaroWatermarkedStageCost_sub_eq_deltaLQG W U hxhat hxtilde he hxhat₀ hxtilde₀ hxhat_mean
      hxtilde_mean he_mean hxhat₀_mean hxtilde₀_mean hxhat_xtilde hxhat_e hxhat₀_xtilde₀
      hxtilde_cov he_cov hABL hxhat_lyap hxhat₀_lyap T).symm

/-- **Infinite-horizon symmetric Cesàro limit form of $\Delta\mathrm{LQG}$** (expectation of
sample-path Cesàro averages $\mathbb{E}[\frac{1}{2T+1}\sum_{k=-T}^T (x_k^\top W x_k +
u_k^\top U u_k)]$). -/
theorem tendsto_integral_cesaroWatermarkedStageCost_sub :
    Tendsto
      (fun T : ℕ ↦
        (∫ ω, (2 * (T : ℝ) + 1)⁻¹ * (∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ((xhat k ω + xtilde k ω) ⬝ᵥ (W *ᵥ (xhat k ω + xtilde k ω)) +
              watermarkedControl L (xhat k ω) (e k ω) ⬝ᵥ
                (U *ᵥ watermarkedControl L (xhat k ω) (e k ω)))) ∂μ) -
          (∫ ω, (2 * (T : ℝ) + 1)⁻¹ * (∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ((xhat₀ k ω + xtilde₀ k ω) ⬝ᵥ (W *ᵥ (xhat₀ k ω + xtilde₀ k ω)) +
              (L *ᵥ xhat₀ k ω) ⬝ᵥ (U *ᵥ (L *ᵥ xhat₀ k ω)))) ∂μ))
      atTop (𝓝 (deltaLQG A B L W U Se)) := by
  refine (tendsto_cesaroWatermarkedStageCost_sub W U hxhat hxtilde he hxhat₀ hxtilde₀ hxhat_mean
    hxtilde_mean he_mean hxhat₀_mean hxtilde₀_mean hxhat_xtilde hxhat_e hxhat₀_xtilde₀
    hxtilde_cov he_cov hABL hxhat_lyap hxhat₀_lyap).congr fun T ↦ ?_
  have hu_lp : ∀ k i, MemLp (fun ω ↦ watermarkedControl L (xhat k ω) (e k ω) i) 2 μ :=
    fun k i ↦ by
      simp only [watermarkedControl_apply]
      exact (memLp_mulVec L (hxhat k) i).add (he k i)
  have hint : ∀ k : ℤ, Integrable
      (fun ω ↦ (xhat k ω + xtilde k ω) ⬝ᵥ (W *ᵥ (xhat k ω + xtilde k ω)) +
        watermarkedControl L (xhat k ω) (e k ω) ⬝ᵥ
          (U *ᵥ watermarkedControl L (xhat k ω) (e k ω))) μ := fun k ↦
    (integrable_dotProduct_mulVec W fun i ↦ (hxhat k i).add (hxtilde k i)).add
      (integrable_dotProduct_mulVec U (hu_lp k))
  have hint₀ : ∀ k : ℤ, Integrable
      (fun ω ↦ (xhat₀ k ω + xtilde₀ k ω) ⬝ᵥ (W *ᵥ (xhat₀ k ω + xtilde₀ k ω)) +
        (L *ᵥ xhat₀ k ω) ⬝ᵥ (U *ᵥ (L *ᵥ xhat₀ k ω))) μ := fun k ↦
    (integrable_dotProduct_mulVec W fun i ↦ (hxhat₀ k i).add (hxtilde₀ k i)).add
      (integrable_dotProduct_mulVec U (memLp_mulVec L (hxhat₀ k)))
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ hint k, integral_finsetSum _ fun k _ ↦ hint₀ k]

end StationaryCesaro
end StochasticDeltaLQG
end LqgCostIncrease

/-! ### Concrete `Fin 2` Non-Vacuity Witness -/

section FinTwoNonVacuity

/-- Concrete `Fin 2` witness demonstrating simultaneous inhabitation of
`IsStabilizingFilterDARE`, `watermarkLqrGain` Schur stability, and strictly positive
`deltaLQG > 0` on an open-loop non-Schur-stable plant (`A = 1`). -/
theorem exists_isStabilizingFilterDARE_and_deltaLQG_pos_fin_two :
    ∃ (A B C Q R W U Se P S : Matrix (Fin 2) (Fin 2) ℝ),
      IsStabilizingFilterDARE A C Q R P ∧
        Matrix.IsStabilizingDARE A B W U S ∧
        (A + B * watermarkLqrGain A B U S).IsSchurStable ∧
        0 < deltaLQG A B (watermarkLqrGain A B U S) W U Se := by
  let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Pstar : Matrix (Fin 2) (Fin 2) ℝ := ((1 + √5) / 2 : ℝ) • One2
  have hS : Matrix.IsStabilizingDARE One2 One2 One2 One2 Pstar :=
    Matrix.isStabilizingDARE_goldenRatio_smul_one_fin_two
  have hP : IsStabilizingFilterDARE One2 One2 One2 One2 Pstar := by
    rw [isStabilizingFilterDARE_iff_isStabilizingDARE_transpose Matrix.isSymm_one]
    simpa [One2] using hS
  refine ⟨One2, One2, One2, One2, One2, One2, One2, One2, Pstar, Pstar, hP, hS,
    isSchurStable_add_mul_watermarkLqrGain hS, ?_⟩
  rw [deltaLQG_def, lqgWatermarkWeight_watermarkLqrGain Matrix.PosDef.one.posSemidef
    Matrix.PosDef.one hS, Matrix.mul_one, Matrix.lqrControlHessian_def]
  have hsqrt_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  simp only [One2, Pstar, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  linarith

end FinTwoNonVacuity

end Papers.arxiv_2101_01466

end
