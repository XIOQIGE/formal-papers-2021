module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A note on using the
   mass matrix as a preconditioner for the Poisson equation", arXiv:2111.03191 (v1),
   https://arxiv.org/abs/2111.03191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2111_03191.ConditionRatio

/-!
# Conjugate Gradient Convergence Rate, Iteration-Count Ratio, and Spectral Bounds

Formalization of the Conjugate Gradient convergence analysis (`mass_CG.tex:290-306`) and the
analytical verification of the spectral clustering and
grid/ratio parameters in Section 3 (`\label{sec:numerical}`, `mass_CG.tex:312-363`) of Greif and
He (`arXiv:2111.03191v1`).

## Main declarations

* `Papers.arxiv_2111_03191.cgRateFactor`: standard Conjugate Gradient contraction factor
  `(√κ - 1) / (√κ + 1)` (`mass_CG.tex:294`).
* `Papers.arxiv_2111_03191.energyNorm_cgIterate_laplacian1D_sub_le`,
  `Papers.arxiv_2111_03191.energyNorm_cgIterate_laplacian2D_sub_le`,
  `Papers.arxiv_2111_03191.energyNorm_cgIterate_laplacian3D_sub_le`,
  `Papers.arxiv_2111_03191.energyNorm_cgIterate_precondLaplacian1D_sub_le`,
  `Papers.arxiv_2111_03191.energyNorm_cgIterate_precondLaplacian2D_sub_le`,
  `Papers.arxiv_2111_03191.energyNorm_cgIterate_precondLaplacian3D_sub_le`:
  energy-norm CG error bounds `‖x - x_k‖_X ≤ 2 ((√κ - 1)/(√κ + 1))^k ‖x - x_0‖_X` for the
  unpreconditioned Laplacians `A_d` and preconditioned operators `T_d` (`d = 1, 2, 3`).
* `Papers.arxiv_2111_03191.cgTheoreticalIter`,
  `Papers.arxiv_2111_03191.cgTheoreticalIter_div`:
  asymptotic CG iteration estimate `(1/2) log(2/ε) √κ` (`mass_CG.tex:299`) and exact iteration-count
  ratio `k / k_p = √(κ / κ_p) = √r` (`\label{eq:theoretical-itn-ratio}`, `mass_CG.tex:304`).
* `Papers.arxiv_2111_03191.tendsto_sqrt_trueRatio1`,
  `Papers.arxiv_2111_03191.tendsto_sqrt_trueRatio2`,
  `Papers.arxiv_2111_03191.tendsto_sqrt_trueRatio3`:
  asymptotic CG iteration-count speedup limits `√(8/3) ≈ 1.63`, `√(9/2) ≈ 2.12 > 2`, and
  `√(2⁹ / 3⁴) ≈ 2.51 > 2` (`mass_CG.tex:62, 362-363`).
* `Papers.arxiv_2111_03191.precondLaplacian2DEig_thirtyTwo_mem_Ioc`:
  2D `n = 32` (`1,024 × 1,024`) spectral clustering `λ(T₂) ∈ (0, 16/9]` vs `λ_max(A₂) > 8,600`
  (`\label{fig:eigenvalues-2d-cg}`, `mass_CG.tex:314-320`).

## Source correspondence

* `mass_CG.tex`, `\label{sec:convergence}` and
  `\label{sec:numerical}`:
  * CG energy-norm convergence bound (`mass_CG.tex:292-295`): `cgRateFactor`,
    `energyNorm_cgIterate_laplacian1D_sub_le`, `energyNorm_cgIterate_precondLaplacian1D_sub_le`
    (and 2D/3D counterparts).
  * Theoretical iteration estimate (`mass_CG.tex:297-300`): `cgTheoreticalIter`,
    `two_mul_cgRateFactor_pow_le_of_log_ratio`.
  * Theoretical iteration ratio (`\label{eq:theoretical-itn-ratio}`, `mass_CG.tex:302-305`):
    `cgTheoreticalIter_div`, `tendsto_sqrt_trueRatio1`, `tendsto_sqrt_trueRatio2`,
    `tendsto_sqrt_trueRatio3`, `sqrt_ratio2_bounds`, `sqrt_ratio3_bounds`.
  * Section 3 spectral clustering and grid dimensions (`mass_CG.tex:314-363`):
    `precondLaplacian2DEig_thirtyTwo_mem_Ioc`, `table1_paperIndex_values`,
    `table2_system_cardinalities`.

## Formalization Notes

* `mass_CG.tex:299`: writes `k ≈ (1/2) log(ε/2) √κ`, which is negative for `0 < ε < 2`; the positive
  iteration estimate is `cgTheoreticalIter κ ε = (1/2) log(2/ε) √κ = -(1/2) log(ε/2) √κ` (the
  signs cancel in `k / k_p = √(κ / κ_p)` at `\label{eq:theoretical-itn-ratio}`, `mass_CG.tex:304`).
-/

public section

open scoped Topology
open Filter

namespace Papers.arxiv_2111_03191

/-! ### Conjugate Gradient Convergence Rate (`mass_CG.tex:292-295`) -/

section CGRate

/-- Standard Conjugate Gradient spectral contraction factor `(√κ - 1) / (√κ + 1)`
(`mass_CG.tex:294`). -/
noncomputable def cgRateFactor (κ : ℝ) : ℝ :=
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- Definitional unfolding of `cgRateFactor`. -/
theorem cgRateFactor_def (κ : ℝ) :
    cgRateFactor κ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
  unfold cgRateFactor; rfl

/-- Evaluation lemma for `cgRateFactor`. -/
@[simp, grind =]
theorem cgRateFactor_apply (κ : ℝ) :
    cgRateFactor κ = (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
  unfold cgRateFactor; rfl

/-- Nonnegativity `0 ≤ cgRateFactor κ` for `1 ≤ κ`. -/
theorem cgRateFactor_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ cgRateFactor κ := by
  rw [cgRateFactor_apply]
  have h1 : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ
  have hnum : 0 ≤ Real.sqrt κ - 1 := sub_nonneg.mpr h1
  have hden : 0 < Real.sqrt κ + 1 := by linarith
  exact div_nonneg hnum hden.le

/-- Strict bound `cgRateFactor κ < 1` for all `κ : ℝ`. -/
theorem cgRateFactor_lt_one (κ : ℝ) : cgRateFactor κ < 1 := by
  rw [cgRateFactor_apply]
  have hsq : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  rw [div_lt_one (by linarith)]
  linarith

/-- Strict monotonicity of `cgRateFactor κ` for `0 ≤ κ₁ < κ₂`. -/
theorem cgRateFactor_strictMono {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hlt : κ₁ < κ₂) :
    cgRateFactor κ₁ < cgRateFactor κ₂ := by
  rw [cgRateFactor_apply, cgRateFactor_apply]
  have hs1 : 0 ≤ Real.sqrt κ₁ := Real.sqrt_nonneg κ₁
  have hs2 : 0 ≤ Real.sqrt κ₂ := Real.sqrt_nonneg κ₂
  have hslt : Real.sqrt κ₁ < Real.sqrt κ₂ := Real.sqrt_lt_sqrt hκ₁ hlt
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Unpreconditioned 1D CG energy-norm convergence bound (`mass_CG.tex:294`):
`‖x - x_k‖_{A₁} ≤ 2 ((√κ₂(A₁) - 1) / (√κ₂(A₁) + 1))^k ‖x - x_0‖_{A₁}`. -/
theorem energyNorm_cgIterate_laplacian1D_sub_le {n : ℕ} (hn : 1 ≤ n)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x_star := (laplacian1D n)⁻¹.toEuclideanLin b
    (laplacian1D n).energyNorm ((laplacian1D n).cgIterate b x₀ k - x_star) ≤
      2 * (cgRateFactor (laplacian1D n).l2CondNumber) ^ k *
        (laplacian1D n).energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [cgRateFactor_apply] using
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (l2CondNumber_laplacian1D hn).1 b x₀ k

/-- Unpreconditioned 2D CG energy-norm convergence bound (`mass_CG.tex:294`):
`‖x - x_k‖_{A₂} ≤ 2 ((√κ₂(A₂) - 1) / (√κ₂(A₂) + 1))^k ‖x - x_0‖_{A₂}`. -/
theorem energyNorm_cgIterate_laplacian2D_sub_le {n : ℕ} (hn : 1 ≤ n)
    (b x₀ : EuclideanSpace ℝ (Fin n × Fin n)) (k : ℕ) :
    let x_star := (laplacian2D n)⁻¹.toEuclideanLin b
    (laplacian2D n).energyNorm ((laplacian2D n).cgIterate b x₀ k - x_star) ≤
      2 * (cgRateFactor (laplacian2D n).l2CondNumber) ^ k *
        (laplacian2D n).energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  simpa only [cgRateFactor_apply] using
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (l2CondNumber_laplacian2D hn).1 b x₀ k

/-- Unpreconditioned 3D CG energy-norm convergence bound (`mass_CG.tex:294`):
`‖x - x_k‖_{A₃} ≤ 2 ((√κ₂(A₃) - 1) / (√κ₂(A₃) + 1))^k ‖x - x_0‖_{A₃}`. -/
theorem energyNorm_cgIterate_laplacian3D_sub_le {n : ℕ} (hn : 1 ≤ n)
    (b x₀ : EuclideanSpace ℝ ((Fin n × Fin n) × Fin n)) (k : ℕ) :
    let x_star := (laplacian3D n)⁻¹.toEuclideanLin b
    (laplacian3D n).energyNorm ((laplacian3D n).cgIterate b x₀ k - x_star) ≤
      2 * (cgRateFactor (laplacian3D n).l2CondNumber) ^ k *
        (laplacian3D n).energyNorm (x₀ - x_star) := by
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn⟩, ⟨0, hn⟩), ⟨0, hn⟩)⟩
  simpa only [cgRateFactor_apply] using
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber (l2CondNumber_laplacian3D hn).1 b x₀ k

/-- Preconditioned 1D CG energy-norm convergence bound (`mass_CG.tex:140, 294`) for
`T₁ = M₁ A₁ = M₁^{1/2} A₁ M₁^{1/2}`. -/
theorem energyNorm_cgIterate_precondLaplacian1D_sub_le {n : ℕ} (hn : 1 ≤ n)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x_star := (precondLaplacian1D n)⁻¹.toEuclideanLin b
    (precondLaplacian1D n).energyNorm ((precondLaplacian1D n).cgIterate b x₀ k - x_star) ≤
      2 * (cgRateFactor (precondLaplacian1D n).l2CondNumber) ^ k *
        (precondLaplacian1D n).energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [cgRateFactor_apply] using
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
      (l2CondNumber_precondLaplacian1D_eq_ratio hn).1 b x₀ k

/-- Preconditioned 2D CG energy-norm convergence bound (`mass_CG.tex:140, 294`) for
`T₂ = M₂ A₂ = M₂^{1/2} A₂ M₂^{1/2}`. -/
theorem energyNorm_cgIterate_precondLaplacian2D_sub_le {n : ℕ} (hn : 1 ≤ n)
    (b x₀ : EuclideanSpace ℝ (Fin n × Fin n)) (k : ℕ) :
    let x_star := (precondLaplacian2D n)⁻¹.toEuclideanLin b
    (precondLaplacian2D n).energyNorm ((precondLaplacian2D n).cgIterate b x₀ k - x_star) ≤
      2 * (cgRateFactor (precondLaplacian2D n).l2CondNumber) ^ k *
        (precondLaplacian2D n).energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  simpa only [cgRateFactor_apply] using
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
      (l2CondNumber_precondLaplacian2D_eq_ratio hn).1 b x₀ k

/-- Preconditioned 3D CG energy-norm convergence bound (`mass_CG.tex:140, 294`) for
`T₃ = M₃ A₃ = M₃^{1/2} A₃ M₃^{1/2}`. -/
theorem energyNorm_cgIterate_precondLaplacian3D_sub_le {n : ℕ} (hn : 1 ≤ n)
    (b x₀ : EuclideanSpace ℝ ((Fin n × Fin n) × Fin n)) (k : ℕ) :
    let x_star := (precondLaplacian3D n)⁻¹.toEuclideanLin b
    (precondLaplacian3D n).energyNorm ((precondLaplacian3D n).cgIterate b x₀ k - x_star) ≤
      2 * (cgRateFactor (precondLaplacian3D n).l2CondNumber) ^ k *
        (precondLaplacian3D n).energyNorm (x₀ - x_star) := by
  have : Nonempty ((Fin n × Fin n) × Fin n) := ⟨((⟨0, hn⟩, ⟨0, hn⟩), ⟨0, hn⟩)⟩
  simpa only [cgRateFactor_apply] using
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
      (l2CondNumber_precondLaplacian3D_eq_ratio hn).1 b x₀ k

end CGRate

/-! ### Theoretical Iteration-Count Ratio (`mass_CG.tex:297-305`) -/

section TheoreticalIterationRatio

/-- Asymptotic CG iteration count `(1/2) log(2 / ε) √κ` required to reduce the relative energy
norm error below `ε ∈ (0, 2)` (`mass_CG.tex:299`, sign-corrected from `log(ε / 2)`). -/
noncomputable def cgTheoreticalIter (κ ε : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 / ε) * Real.sqrt κ

/-- Definitional unfolding of `cgTheoreticalIter`. -/
theorem cgTheoreticalIter_def (κ ε : ℝ) :
    cgTheoreticalIter κ ε = (1 / 2) * Real.log (2 / ε) * Real.sqrt κ := by
  unfold cgTheoreticalIter; rfl

/-- Evaluation lemma for `cgTheoreticalIter`. -/
@[simp, grind =]
theorem cgTheoreticalIter_apply (κ ε : ℝ) :
    cgTheoreticalIter κ ε = (1 / 2) * Real.log (2 / ε) * Real.sqrt κ := by
  unfold cgTheoreticalIter; rfl

/-- Exact iteration threshold from the Chebyshev CG bound: for `1 < κ` and `0 < ε < 2`,
whenever `log(2 / ε) / log((√κ + 1) / (√κ - 1)) ≤ k`, `2 ((√κ - 1) / (√κ + 1))^k ≤ ε`. -/
theorem two_mul_cgRateFactor_pow_le_of_log_ratio {κ ε : ℝ} (hκ : 1 < κ)
    (hε0 : 0 < ε) (hε2 : ε < 2) {k : ℕ}
    (hk : Real.log (2 / ε) / Real.log ((Real.sqrt κ + 1) / (Real.sqrt κ - 1)) ≤ (k : ℝ)) :
    2 * (cgRateFactor κ) ^ k ≤ ε := by
  have hsq1 : 1 < Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ
  have hnum_pos : 0 < Real.sqrt κ - 1 := sub_pos.mpr hsq1
  have hden_pos : 0 < Real.sqrt κ + 1 := by linarith
  have hbase_pos : 0 < cgRateFactor κ := by
    rw [cgRateFactor_apply]; exact div_pos hnum_pos hden_pos
  have hinv_gt1 : 1 < (Real.sqrt κ + 1) / (Real.sqrt κ - 1) :=
    (one_lt_div hnum_pos).mpr (by linarith)
  have hlog_inv_pos : 0 < Real.log ((Real.sqrt κ + 1) / (Real.sqrt κ - 1)) :=
    Real.log_pos hinv_gt1
  have h2ε_gt1 : 1 < 2 / ε := (one_lt_div hε0).mpr hε2
  have hmul : Real.log (2 / ε) ≤ (k : ℝ) * Real.log ((Real.sqrt κ + 1) / (Real.sqrt κ - 1)) :=
    (div_le_iff₀ hlog_inv_pos).mp hk
  have hinv_eq : (Real.sqrt κ + 1) / (Real.sqrt κ - 1) = (cgRateFactor κ)⁻¹ := by
    rw [cgRateFactor_apply, inv_div]
  have hlog_neg : (k : ℝ) * Real.log (cgRateFactor κ) ≤ Real.log (ε / 2) := by
    rw [hinv_eq, Real.log_inv] at hmul
    have hlog_ε2 : Real.log (ε / 2) = -Real.log (2 / ε) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hpow_le : (cgRateFactor κ) ^ k ≤ ε / 2 := by
    rw [← Real.log_le_log_iff (pow_pos hbase_pos k) (by positivity), Real.log_pow]
    exact hlog_neg
  linarith

/-- **Theoretical iteration-count ratio** (`\label{eq:theoretical-itn-ratio}`, `mass_CG.tex:304`):
for any tolerance `0 < ε` (`ε ≠ 2`) and condition numbers `0 ≤ κ`, `0 < κ_p`,
`k / k_p = √(κ / κ_p)`. -/
theorem cgTheoreticalIter_div {κ κ_p ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≠ 2)
    (hκ : 0 ≤ κ) (hκp : 0 < κ_p) :
    cgTheoreticalIter κ ε / cgTheoreticalIter κ_p ε = Real.sqrt (κ / κ_p) := by
  have hlog_ne : Real.log (2 / ε) ≠ 0 := by
    intro hzero
    rcases Real.log_eq_zero.mp hzero with h | h | h
    · exact (div_pos two_pos hε0).ne' h
    · exact hε2 ((div_eq_one_iff_eq hε0.ne').mp h).symm
    · linarith [div_pos two_pos hε0]
  have hsqp_ne : Real.sqrt κ_p ≠ 0 := (Real.sqrt_pos.mpr hκp).ne'
  rw [cgTheoreticalIter_apply, cgTheoreticalIter_apply, Real.sqrt_div hκ]
  field_simp [hlog_ne, hsqp_ne]

/-- Asymptotic 1D CG iteration-count speedup limit: `lim_{n → ∞} √(κ₂(A₁) / κ₂(T₁)) = √(8 / 3)`. -/
theorem tendsto_sqrt_trueRatio1 :
    Tendsto (fun n ↦ Real.sqrt (trueRatio1 n)) atTop (nhds (Real.sqrt (8 / 3))) :=
  (Real.continuous_sqrt.tendsto (8 / 3)).comp tendsto_trueRatio1

/-- Asymptotic 2D CG iteration-count speedup limit: `lim_{n → ∞} √(κ₂(A₂) / κ₂(T₂)) = √(9 / 2)`. -/
theorem tendsto_sqrt_trueRatio2 :
    Tendsto (fun n ↦ Real.sqrt (trueRatio2 n)) atTop (nhds (Real.sqrt (9 / 2))) :=
  (Real.continuous_sqrt.tendsto (9 / 2)).comp tendsto_trueRatio2

/-- Asymptotic 3D CG iteration-count speedup limit:
`lim_{n → ∞} √(κ₂(A₃) / κ₂(T₃)) = √(2⁹ / 3⁴)`. -/
theorem tendsto_sqrt_trueRatio3 :
    Tendsto (fun n ↦ Real.sqrt (trueRatio3 n)) atTop (nhds (Real.sqrt (2 ^ 9 / 3 ^ 4))) :=
  (Real.continuous_sqrt.tendsto (2 ^ 9 / 3 ^ 4)).comp tendsto_trueRatio3

/-- Numerical bounds on the 1D asymptotic iteration ratio `√(8 / 3) ∈ (1.6, 1.64)`
(`mass_CG.tex:62, 266`). -/
theorem sqrt_ratio1_bounds :
    (16 / 10 : ℝ) < Real.sqrt (8 / 3) ∧ Real.sqrt (8 / 3) < 164 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 164 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Numerical bounds on the 2D asymptotic iteration ratio `√(9 / 2) ∈ (2.12, 2.13)`, confirming
`2 < √(9 / 2)` (more than halving CG iterations, `mass_CG.tex:62, 362`). -/
theorem sqrt_ratio2_bounds :
    (2 : ℝ) < Real.sqrt (9 / 2) ∧
      (212 / 100 : ℝ) < Real.sqrt (9 / 2) ∧ Real.sqrt (9 / 2) < 213 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (9 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 212 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 213 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Numerical bounds on the 3D asymptotic iteration ratio `√(2⁹ / 3⁴) ∈ (2.51, 2.52)`, confirming
`2 < √(2⁹ / 3⁴)` (more than halving CG iterations, `mass_CG.tex:62, 363`). -/
theorem sqrt_ratio3_bounds :
    (2 : ℝ) < Real.sqrt (2 ^ 9 / 3 ^ 4) ∧
      (251 / 100 : ℝ) < Real.sqrt (2 ^ 9 / 3 ^ 4) ∧ Real.sqrt (2 ^ 9 / 3 ^ 4) < 252 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (2 ^ 9 / 3 ^ 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 251 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 252 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end TheoreticalIterationRatio

/-! ### Section 3 Spectral Clustering & Benchmark Parameter Checks (`mass_CG.tex:314-363`) -/

section NumericalBenchmarkChecks

/-- **Figure 1 spectral clustering (`\label{fig:eigenvalues-2d-cg}`, `mass_CG.tex:314-320`)**:
for the `n = 32` 2D problem (`1,024 × 1,024` matrix), every eigenvalue of `T₂(32)` lies in
`(0, 16 / 9]`, whereas the largest eigenvalue of `A₂(32)` exceeds `8,600`. -/
theorem precondLaplacian2DEig_thirtyTwo_mem_Ioc :
    Fintype.card (Fin 32 × Fin 32) = 1024 ∧
      (∀ k : Fin 32 × Fin 32,
        0 < precondLaplacian2DEig 32 k ∧ precondLaplacian2DEig 32 k ≤ 16 / 9) ∧
      8600 < laplacian2DEig 32 (⟨31, by omega⟩, ⟨31, by omega⟩) := by
  refine ⟨by simp, fun k ↦ ⟨precondLaplacian2DEig_pos 32 k, ?_⟩, ?_⟩
  · rw [precondLaplacian2DEig_apply]
    have h2d := poly2D_le_eight (neg_one_lt_modeCos 32 k.1).le (modeCos_lt_one 32 k.1).le
      (neg_one_lt_modeCos 32 k.2).le (modeCos_lt_one 32 k.2).le
    rw [poly2D_apply] at h2d
    have hid : ((2 + modeCos 32 k.1) * (2 + modeCos 32 k.2)) *
        ((1 - modeCos 32 k.1) + (1 - modeCos 32 k.2)) =
        (2 + modeCos 32 k.1) * (2 + modeCos 32 k.2) *
          (2 - modeCos 32 k.1 - modeCos 32 k.2) := by ring
    rw [hid]
    nlinarith
  · rw [laplacian2DEig_apply, modeCos_def]
    dsimp only
    norm_num only [Nat.cast_ofNat]
    rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, cos_pi_mul_meshStep_mul_nat]
    have hh : (2 / meshStep 32 ^ 2) = 2178 := by rw [meshStep_def]; norm_num
    rw [hh]
    generalize hc : Real.cos (Real.pi * meshStep 32) = c
    have hcos_lb : (127 / 128 : ℝ) ≤ c := by
      rw [← hc]
      have hpos : 0 ≤ Real.pi * meshStep 32 := mul_nonneg Real.pi_pos.le (meshStep_pos 32).le
      have hlt : Real.pi * meshStep 32 ≤ 1 / 8 := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        calc Real.pi * meshStep 32 = Real.pi / 33 := by rw [meshStep_def]; norm_num; ring
          _ ≤ 1 / 8 := by linarith
      have hsq : (Real.pi * meshStep 32) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
      linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * meshStep 32)]
    linarith

/-- Exact floor-rounded peak mode indices for Table 1 (`\label{tab:ratio}`, `n ∈ {8, 16, 32}`)
in 1D and 2D (`mass_CG.tex:324-339`). -/
theorem table1_paperIndex_values :
    paperIndex1D 8 = 6 ∧ paperIndex1D 16 = 11 ∧ paperIndex1D 32 = 22 ∧
      paperIndex2D 8 = 4 ∧ paperIndex2D 16 = 8 ∧ paperIndex2D 32 = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [paperIndex1D_def]
    have : 2 / (3 * meshStep 8) = 6 := by rw [meshStep_def]; norm_num
    rw [this]; exact Nat.floor_natCast 6
  · rw [paperIndex1D_def]
    have : 2 / (3 * meshStep 16) = 34 / 3 := by rw [meshStep_def]; norm_num
    rw [this, Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [paperIndex1D_def]
    have : 2 / (3 * meshStep 32) = 22 := by rw [meshStep_def]; norm_num
    rw [this]; exact Nat.floor_natCast 22
  · rw [paperIndex2D_def]
    have : 1 / (2 * meshStep 8) = 9 / 2 := by rw [meshStep_def]; norm_num
    rw [this, Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [paperIndex2D_def]
    have : 1 / (2 * meshStep 16) = 17 / 2 := by rw [meshStep_def]; norm_num
    rw [this, Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [paperIndex2D_def]
    have : 1 / (2 * meshStep 32) = 33 / 2 := by rw [meshStep_def]; norm_num
    rw [this, Nat.floor_eq_iff (by norm_num)]; norm_num

/-- Exact matrix dimensions (number of interior degrees of freedom `n^d`) for all 2D and 3D
experiments in Table 2 (`\label{tab:iterations}`, `mass_CG.tex:342-359`). -/
theorem table2_system_cardinalities :
    Fintype.card (Fin 32 × Fin 32) = 1024 ∧
      Fintype.card (Fin 64 × Fin 64) = 4096 ∧
      Fintype.card (Fin 128 × Fin 128) = 16384 ∧
      Fintype.card (Fin 256 × Fin 256) = 65536 ∧
      Fintype.card ((Fin 32 × Fin 32) × Fin 32) = 32768 ∧
      Fintype.card ((Fin 64 × Fin 64) × Fin 64) = 262144 ∧
      Fintype.card ((Fin 96 × Fin 96) × Fin 96) = 884736 ∧
      Fintype.card ((Fin 128 × Fin 128) × Fin 128) = 2097152 := by
  simp

end NumericalBenchmarkChecks

end Papers.arxiv_2111_03191
