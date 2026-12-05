module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11396.Grover

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-2 Approximate Grover Search and Convergence Analysis

Formalizes Section 6 (`alg:grover_approximate`) and Appendix B (`thm:grover_approximate`,
`eq:approx_G`) of `arXiv:2104.11396v1` on `QuantumInformation.QubitSpace n` inside
`namespace Papers.arxiv_2104_11396` under standard Lean axioms.

## Main declarations

- `groverIter_ket_of_mem`, `groverComplVec`, `groverRank2Mat`, `groverBasisChangeMat`,
  `groverBasisChangeInvMat`, `groverSingleRotMat`, `groverRank2PerturbMat`,
  `groverBasisChangeMat_mul_inv`, `groverBasisChange_conj_eq_rot_add_perturb`,
  `grover_eqB8_matrices_ne_eqB9`, `groverRank2LinearOp`, `groverRank2LinearOp_ket`,
  `groverRank2LinearOp_uniformSuperposition`, `groverRank2Unnorm`, `groverRank2Trajectory`,
  `cpRank_groverRank2Trajectory_le_two`, `thm_grover_approximate`,
  `thm_grover_approximate_witness`.

## Source correspondence

- `search.tex`: `groverRank2Trajectory`,
  `cpRank_groverRank2Trajectory_le_two`.
- `appendix.tex`: `groverIter_ket_of_mem`, `groverComplVec`, `groverRank2Mat`,
  `groverBasisChangeMat`, `groverBasisChangeInvMat`, `groverSingleRotMat`, `groverRank2PerturbMat`,
  `groverBasisChangeMat_mul_inv`, `groverBasisChange_conj_eq_rot_add_perturb`,
  `groverRank2LinearOp`, `groverRank2LinearOp_ket`, `groverRank2LinearOp_uniformSuperposition`,
  `thm_grover_approximate`, `thm_grover_approximate_witness`.

## Formalization Notes

- `appendix.tex` eq. (B.8) prints squared change-of-basis entries instead of square-root entries
  needed for eq. (B.9); although those printed matrices are mutually inverse, they differ from
  `groverBasisChangeMat` and do not conjugate `groverRank2Mat` to `R + E`
  (`grover_eqB8_matrices_ne_eqB9`).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

private lemma norm_ket_eq_one {n : ℕ} (x : Fin n → Bool) : ‖(ket x : QubitSpace n)‖ = 1 := by
  rw [ket_def, PiLp.norm_single, norm_one]

private lemma cpRank_le_two_of_mem_span_pair {n : ℕ} [NeZero n] {u v ψ : QubitSpace n}
    (hu : cpRank u ≤ 1) (hv : cpRank v ≤ 1)
    (hψ : ψ ∈ Submodule.span ℂ ({u, v} : Set (QubitSpace n))) : cpRank ψ ≤ 2 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hψ
  exact (cpRank_add_le _ _).trans
    (Nat.add_le_add ((cpRank_smul_le α u).trans hu) ((cpRank_smul_le β v).trans hv))

/-- Exact action $U^{(g)}|y_0\rangle = |y_0\rangle - \frac{2}{\sqrt{2^n}}|h\rangle$ for
$y_0 \in A$. -/
theorem groverIter_ket_of_mem {n : ℕ} {A : Finset (Fin n → Bool)} {y₀ : Fin n → Bool}
    (hy₀ : y₀ ∈ A) :
    groverIter A (ket y₀) =
      ket y₀ - ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n := by
  rw [groverIter_apply, groverOracle_ket, ite_eq_left_iff.mpr (fun h ↦ (h hy₀).elim), map_neg,
    groverDiffuser_apply, inner_uniformSuperposition_ket, neg_sub]
  rw [show (2 : ℂ) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) =
    ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) by rw [div_eq_mul_inv]; push_cast; rfl]

/-- Complementary unit vector $|b\rangle = \frac{\sqrt{2^n}|h\rangle - |y_0\rangle}{\sqrt{2^n - 1}}$
orthogonal to $|y_0\rangle$ in $\mathrm{span}\{|y_0\rangle, |h\rangle\}$. -/
noncomputable def groverComplVec {n : ℕ} (y₀ : Fin n → Bool) : QubitSpace n :=
  unmarkedSuperposition {y₀}

theorem groverComplVec_def {n : ℕ} (y₀ : Fin n → Bool) :
    groverComplVec y₀ = unmarkedSuperposition {y₀} := by
  rw [groverComplVec]

theorem groverComplVec_eq_sub {n : ℕ} [NeZero n] (y₀ : Fin n → Bool) :
    groverComplVec y₀ = (((Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
      (((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n - ket y₀) := by
  have h1 : (1 : ℕ) < 2 ^ n := Nat.one_lt_two_pow (NeZero.ne n)
  have hmark : markedSuperposition ({y₀} : Finset (Fin n → Bool)) = ket y₀ := by
    simp [markedSuperposition_def]
  rw [groverComplVec_def, unmarkedSuperposition_eq_sub (by simpa using h1), hmark]; simp

private lemma norm_groverComplVec {n : ℕ} [NeZero n] (y₀ : Fin n → Bool) :
    ‖groverComplVec y₀‖ = 1 := by
  rw [groverComplVec_def]
  exact (isNormalizedState_unmarkedSuperposition
    (by simpa using Nat.one_lt_two_pow (NeZero.ne n))).norm_eq_one

private lemma inner_ket_groverComplVec {n : ℕ} (y₀ : Fin n → Bool) :
    ⟪ket y₀, groverComplVec y₀⟫_ℂ = 0 := by
  rw [inner_ket_left, groverComplVec_def, unmarkedSuperposition_def, markedSuperposition_apply]
  simp

/-- Rank-2 approximate Grover matrix $G'$ in the $\{|y_0\rangle, |h\rangle\}$ basis. -/
noncomputable def groverRank2Mat (N a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 2 / Real.sqrt N | 1, 0 => -(2 / Real.sqrt N) | 1, 1 => 1 - 4 * a / N

/-- Basis-change matrix $P$ from $\{|y_0\rangle, |h\rangle\}$ to $\{|y_0\rangle, |b\rangle\}$. -/
noncomputable def groverBasisChangeMat (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 / Real.sqrt N | 1, 0 => 0 | 1, 1 => Real.sqrt ((N - 1) / N)

/-- Inverse basis-change matrix $P^{-1}$. -/
noncomputable def groverBasisChangeInvMat (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -(1 / Real.sqrt (N - 1)) | 1, 0 => 0 | 1, 1 => Real.sqrt (N / (N - 1))

/-- Exact 1-marked Grover rotation matrix $R$ in the orthonormal $\{|y_0\rangle, |b\rangle\}$
basis. -/
noncomputable def groverSingleRotMat (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - 2 / N | 0, 1 => 2 * Real.sqrt (N - 1) / N
    | 1, 0 => -(2 * Real.sqrt (N - 1) / N) | 1, 1 => 1 - 2 / N

/-- Perturbation matrix $E$ from $|A| > 1$ and rank-2 truncation. -/
noncomputable def groverRank2PerturbMat (N a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => (4 - 4 * a) / N * (1 / Real.sqrt (N - 1))
    | 1, 0 => 0 | 1, 1 => (4 - 4 * a) / N

/-- Exact inverse identity $P P^{-1} = I_2$ for $N > 1$. -/
theorem groverBasisChangeMat_mul_inv {N : ℝ} (hN : 1 < N) :
    groverBasisChangeMat N * groverBasisChangeInvMat N = 1 := by
  have hsN : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hsN1 : Real.sqrt (N - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [groverBasisChangeMat, groverBasisChangeInvMat, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sqrt_div (by linarith : 0 ≤ N - 1), Real.sqrt_div (by linarith : 0 ≤ N)]
  · field_simp [hsN, hsN1]; ring
  · field_simp [hsN, hsN1]

/-- Exact basis-change conjugation $P G' P^{-1} = R + E$ for every $N > 1$ and
$a \in \mathbb{R}$. -/
theorem groverBasisChange_conj_eq_rot_add_perturb {N : ℝ} (hN : 1 < N) (a : ℝ) :
    groverBasisChangeMat N * groverRank2Mat N a * groverBasisChangeInvMat N =
      groverSingleRotMat N + groverRank2PerturbMat N a := by
  have hsN : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hsN1 : Real.sqrt (N - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hsqN1 : Real.sqrt (N - 1) ^ 2 = N - 1 := Real.sq_sqrt (by linarith)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [groverBasisChangeMat, groverRank2Mat, groverBasisChangeInvMat, groverSingleRotMat,
      groverRank2PerturbMat, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_two,
      Real.sqrt_div (by linarith : 0 ≤ N - 1), Real.sqrt_div (by linarith : 0 ≤ N)]
  · field_simp [hsN]; rw [hsqN]; ring
  · field_simp [hsN, hsN1]; rw [hsqN, hsqN1]; ring
  · field_simp [hsN, hsN1]; rw [hsqN]; ring
  · field_simp [hsN, hsN1]; rw [hsqN]; ring

/-- Witness at $N = 4, a = 1$ showing that although the squared-entry matrices in eq. (B.8) are
mutually inverse, they differ from `groverBasisChangeMat` and do not conjugate $G'$ to
$R + E$. -/
theorem grover_eqB8_matrices_ne_eqB9 :
    let Pbad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 1 / 4 | 1, 0 => 0 | 1, 1 => 3 / 4
    let Qbad : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => -(1 / 3) | 1, 0 => 0 | 1, 1 => 4 / 3
    Pbad * Qbad = 1 ∧ Pbad ≠ groverBasisChangeMat 4 ∧
      Pbad * groverRank2Mat 4 1 * Qbad ≠ groverSingleRotMat 4 + groverRank2PerturbMat 4 1 := by
  intro Pbad Qbad
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pbad, Qbad, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · have h01 := congr_fun (congr_fun h 0) 1
    simp only [Pbad, groverBasisChangeMat, Matrix.of_apply] at h01
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h01
    norm_num at h01
  · have h10 := congr_fun (congr_fun h 1) 0
    simp only [Pbad, Qbad, groverRank2Mat, groverSingleRotMat, groverRank2PerturbMat,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.of_apply,
      Fin.isValue] at h10
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h10
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]

/-- Rank-2 truncated Grover linear operator $G'$ preserving $\mathrm{span}\{|y_0\rangle,
|h\rangle\}$. -/
noncomputable def groverRank2LinearOp {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ :=
    let M := groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) (A.card : ℝ)
    (((M 0 0 : ℝ) : ℂ) * ⟪ket y₀, ψ⟫_ℂ + ((M 0 1 : ℝ) : ℂ) * ⟪groverComplVec y₀, ψ⟫_ℂ) • ket y₀ +
      (((M 1 0 : ℝ) : ℂ) * ⟪ket y₀, ψ⟫_ℂ + ((M 1 1 : ℝ) : ℂ) * ⟪groverComplVec y₀, ψ⟫_ℂ) •
        groverComplVec y₀
  map_add' ψ φ := by simp only [inner_add_right]; module
  map_smul' r ψ := by simp only [inner_smul_right, RingHom.id_apply]; module

theorem groverRank2LinearOp_apply {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool)
    (ψ : QubitSpace n) :
    let M := groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) (A.card : ℝ)
    groverRank2LinearOp A y₀ ψ =
      (((M 0 0 : ℝ) : ℂ) * ⟪ket y₀, ψ⟫_ℂ + ((M 0 1 : ℝ) : ℂ) * ⟪groverComplVec y₀, ψ⟫_ℂ) •
        ket y₀ +
      (((M 1 0 : ℝ) : ℂ) * ⟪ket y₀, ψ⟫_ℂ + ((M 1 1 : ℝ) : ℂ) * ⟪groverComplVec y₀, ψ⟫_ℂ) •
        groverComplVec y₀ := by
  rw [groverRank2LinearOp]; rfl

private lemma h_decomp_single {n : ℕ} (y₀ : Fin n → Bool) :
    uniformSuperposition n = ((1 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • ket y₀ +
      ((Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) • groverComplVec y₀ := by
  have hu := uniformSuperposition_eq_marked_add_unmarked ({y₀} : Finset (Fin n → Bool))
  have hmark : markedSuperposition ({y₀} : Finset (Fin n → Bool)) = ket y₀ := by
    simp [markedSuperposition_def]
  have hsub : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
  rw [hmark, Finset.card_singleton, Nat.cast_one, hsub, Real.sqrt_div zero_le_one,
    Real.sqrt_one, ← groverComplVec_def] at hu
  exact hu

/-- On $|y_0\rangle$, `groverRank2LinearOp A y₀` matches `groverIter A (ket y₀)` for $y_0 \in A$. -/
theorem groverRank2LinearOp_ket {n : ℕ} [NeZero n] {A : Finset (Fin n → Bool)}
    {y₀ : Fin n → Bool} (hy₀ : y₀ ∈ A) :
    groverRank2LinearOp A y₀ (ket y₀) =
      ket y₀ - ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n ∧
    groverRank2LinearOp A y₀ (ket y₀) = groverIter A (ket y₀) := by
  have h1 : (1 : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.one_lt_two_pow (NeZero.ne n)
  have h00 : ⟪ket y₀, ket y₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_ket_eq_one]; simp
  have h10 : ⟪groverComplVec y₀, ket y₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_ket_groverComplVec, map_zero]
  have hsub : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
  have heq : groverRank2LinearOp A y₀ (ket y₀) =
      ket y₀ - ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n := by
    have hbase : groverRank2LinearOp A y₀ (ket y₀) =
        ((1 - 2 / (2 ^ n : ℝ) : ℝ) : ℂ) • ket y₀ +
          ((-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) • groverComplVec y₀ := by
      rw [groverRank2LinearOp_apply, h00, h10]
      simp [Matrix.add_apply, groverSingleRotMat, groverRank2PerturbMat]
    rw [hbase, groverComplVec_eq_sub, hsub]
    have hsN := Real.sqrt_ne_zero'.mpr (by linarith : (0 : ℝ) < 2 ^ n)
    have hsN1 := Real.sqrt_ne_zero'.mpr (by linarith : (0 : ℝ) < (2 ^ n : ℝ) - 1)
    have h1c : (((1 - 2 / (2 ^ n : ℝ) : ℝ) : ℂ) -
        ((-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
          (((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ)) = 1 := by
      exact_mod_cast (show (1 - 2 / (2 ^ n : ℝ)) -
        (-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ))) *
          (Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ = 1 by field_simp [hsN1]; ring)
    have h2c : (((-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
        ((((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ))) =
        -((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      refine congr_arg Complex.ofReal ?_
      have hsqN : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt (by positivity)
      field_simp [hsN, hsN1]; rw [hsqN]
    calc ((1 - 2 / (2 ^ n : ℝ) : ℝ) : ℂ) • ket y₀ +
          ((-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) •
            (((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
              (((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n - ket y₀)
        = (((1 - 2 / (2 ^ n : ℝ) : ℝ) : ℂ) -
            ((-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
              (((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ)) • ket y₀ +
          (((-(2 * Real.sqrt ((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
            ((((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ))) •
            uniformSuperposition n := by module
      _ = ket y₀ - ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n := by
            rw [h1c, h2c, one_smul, neg_smul, ← sub_eq_add_neg]
  exact ⟨heq, heq.trans (groverIter_ket_of_mem hy₀).symm⟩

/-- On $|h\rangle$, `groverRank2LinearOp A y₀` produces $(1 - \frac{4|A|}{2^n})|h\rangle +
\frac{2}{\sqrt{2^n}}|y_0\rangle$. -/
theorem groverRank2LinearOp_uniformSuperposition {n : ℕ} [NeZero n]
    (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool) :
    groverRank2LinearOp A y₀ (uniformSuperposition n) =
      ((1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) • uniformSuperposition n +
        ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) • ket y₀ := by
  have h1 : (1 : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.one_lt_two_pow (NeZero.ne n)
  have hih1 : ⟪groverComplVec y₀, uniformSuperposition n⟫_ℂ =
      ((Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) := by
    rw [h_decomp_single y₀, inner_add_right, inner_smul_right, inner_smul_right,
      show ⟪groverComplVec y₀, ket y₀⟫_ℂ = 0 by
        rw [← inner_conj_symm, inner_ket_groverComplVec, map_zero],
      inner_self_eq_norm_sq_to_K, norm_groverComplVec]; simp
  have hM : (groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) A.card) *ᵥ
      ![1 / Real.sqrt (2 ^ n : ℝ), Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ))] =
      groverBasisChangeMat (2 ^ n : ℝ) *ᵥ
        ![2 / Real.sqrt (2 ^ n : ℝ), 1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ)] := by
    have hvec : (![1 / Real.sqrt (2 ^ n : ℝ), Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ))] :
        Fin 2 → ℝ) = groverBasisChangeMat (2 ^ n : ℝ) *ᵥ ![0, 1] := by
      ext i; fin_cases i <;> simp [groverBasisChangeMat, Matrix.mulVec, dotProduct]
    rw [← groverBasisChange_conj_eq_rot_add_perturb h1 (A.card : ℝ), hvec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, mul_eq_one_comm.mp (groverBasisChangeMat_mul_inv h1), Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    congr 1; ext i; fin_cases i <;> simp [groverRank2Mat, Matrix.mulVec, dotProduct]
  have hM0 := congr_fun hM 0; have hM1 := congr_fun hM 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, groverBasisChangeMat, Matrix.of_apply, one_mul, zero_mul, zero_add]
    at hM0 hM1
  have h0c :
      (((groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) A.card) 0 0 : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) +
      (((groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) A.card) 0 1 : ℝ) : ℂ) *
        ((Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) =
      ((2 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) + ((1 / Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ) *
        ((1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, one_div] using congr_arg Complex.ofReal hM0
  have h1c :
      (((groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) A.card) 1 0 : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) +
      (((groverSingleRotMat (2 ^ n : ℝ) + groverRank2PerturbMat (2 ^ n : ℝ) A.card) 1 1 : ℝ) : ℂ) *
        ((Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) =
      ((Real.sqrt (((2 ^ n : ℝ) - 1) / (2 ^ n : ℝ)) : ℝ) : ℂ) *
        ((1 - 4 * (A.card : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, one_div] using congr_arg Complex.ofReal hM1
  rw [groverRank2LinearOp_apply, inner_ket_uniformSuperposition, hih1, h0c, h1c, h_decomp_single y₀]
  module

/-- Unnormalized $t$-step rank-2 trajectory `(groverRank2LinearOp A y₀)^[t] |h⟩`. -/
noncomputable def groverRank2Unnorm {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool)
    (t : ℕ) : QubitSpace n := (groverRank2LinearOp A y₀)^[t] (uniformSuperposition n)

theorem groverRank2Unnorm_def {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool)
    (t : ℕ) :
    groverRank2Unnorm A y₀ t = (groverRank2LinearOp A y₀)^[t] (uniformSuperposition n) := by
  rw [groverRank2Unnorm]

/-- Normalized rank-2 Grover trajectory (Algorithm 4 with $r_{\max} = 2$). -/
noncomputable def groverRank2Trajectory {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool) :
    ℕ → QubitSpace n
  | 0 => uniformSuperposition n
  | t + 1 =>
      let w := groverRank2LinearOp A y₀ (groverRank2Trajectory A y₀ t)
      if w = 0 then 0 else ((‖w‖⁻¹ : ℝ) : ℂ) • w

@[simp]
theorem groverRank2Trajectory_zero {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool) :
    groverRank2Trajectory A y₀ 0 = uniformSuperposition n := by
  rw [groverRank2Trajectory]

theorem groverRank2Trajectory_succ {n : ℕ} (A : Finset (Fin n → Bool)) (y₀ : Fin n → Bool)
    (t : ℕ) :
    groverRank2Trajectory A y₀ (t + 1) =
      let w := groverRank2LinearOp A y₀ (groverRank2Trajectory A y₀ t)
      if w = 0 then 0 else ((‖w‖⁻¹ : ℝ) : ℂ) • w := by
  rw [groverRank2Trajectory]

private lemma groverRank2Unnorm_eq_mat_pow {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool))
    (y₀ : Fin n → Bool) (t : ℕ) :
    let N : ℝ := (2 ^ n : ℝ)
    let M := groverSingleRotMat N + groverRank2PerturbMat N (A.card : ℝ)
    let v₀ : Fin 2 → ℝ := ![1 / Real.sqrt N, Real.sqrt ((N - 1) / N)]
    groverRank2Unnorm A y₀ t =
      (((M ^ t *ᵥ v₀) 0 : ℝ) : ℂ) • ket y₀ +
        (((M ^ t *ᵥ v₀) 1 : ℝ) : ℂ) • groverComplVec y₀ := by
  intro N M v₀
  have h00 : ⟪ket y₀, ket y₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_ket_eq_one]; simp
  have h11 : ⟪groverComplVec y₀, groverComplVec y₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_groverComplVec]; simp
  have h10 : ⟪groverComplVec y₀, ket y₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_ket_groverComplVec, map_zero]
  induction t with
  | zero => simpa [groverRank2Unnorm_def, v₀, N] using h_decomp_single (n := n) y₀
  | succ t ih =>
    rw [groverRank2Unnorm_def, Function.iterate_succ_apply', ← groverRank2Unnorm_def, ih,
      groverRank2LinearOp_apply]
    simp only [inner_add_right, inner_smul_right, h00, h11, inner_ket_groverComplVec, h10,
      mul_one, mul_zero, add_zero, zero_add]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    congr 1 <;> congr 1 <;>
      simp [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma groverRank2Trajectory_eq_norm_unnorm {n : ℕ} (A : Finset (Fin n → Bool))
    (y₀ : Fin n → Bool) :
    ∀ t : ℕ, (∀ k ≤ t, groverRank2Unnorm A y₀ k ≠ 0) →
      groverRank2Trajectory A y₀ t =
        ((‖groverRank2Unnorm A y₀ t‖⁻¹ : ℝ) : ℂ) • groverRank2Unnorm A y₀ t
  | 0, _ => by simp [groverRank2Trajectory_zero, groverRank2Unnorm_def]
  | t + 1, hne => by
    have ih := groverRank2Trajectory_eq_norm_unnorm A y₀ t (fun k hk ↦ hne k (Nat.le_succ_of_le hk))
    have ht_ne : groverRank2Unnorm A y₀ t ≠ 0 := hne t (Nat.le_succ t)
    have ht1_ne : groverRank2Unnorm A y₀ (t + 1) ≠ 0 := hne (t + 1) le_rfl
    have hnorm_pos : (0 : ℝ) < ‖groverRank2Unnorm A y₀ t‖ := norm_pos_iff.mpr ht_ne
    have hstep : groverRank2LinearOp A y₀ (groverRank2Trajectory A y₀ t) =
        ((‖groverRank2Unnorm A y₀ t‖⁻¹ : ℝ) : ℂ) • groverRank2Unnorm A y₀ (t + 1) := by
      rw [ih, map_smul]; congr 1
      rw [groverRank2Unnorm_def, groverRank2Unnorm_def]
      exact (Function.iterate_succ_apply' _ t _).symm
    have hw_ne : groverRank2LinearOp A y₀ (groverRank2Trajectory A y₀ t) ≠ 0 := by
      rw [hstep]; exact smul_ne_zero (by exact_mod_cast inv_ne_zero hnorm_pos.ne') ht1_ne
    rw [groverRank2Trajectory_succ, ite_eq_right_iff.mpr (fun h ↦ (hw_ne h).elim), hstep,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), mul_inv,
      inv_inv, smul_smul]
    congr 1
    exact_mod_cast (show ‖groverRank2Unnorm A y₀ t‖ * ‖groverRank2Unnorm A y₀ (t + 1)‖⁻¹ *
      ‖groverRank2Unnorm A y₀ t‖⁻¹ = ‖groverRank2Unnorm A y₀ (t + 1)‖⁻¹ by
      field_simp [hnorm_pos.ne'])

/-- Every state of `groverRank2Trajectory A y₀` lies in $\mathrm{span}\{|y_0\rangle, |h\rangle\}$
and has `cpRank ≤ 2`. -/
theorem cpRank_groverRank2Trajectory_le_two {n : ℕ} [NeZero n] (A : Finset (Fin n → Bool))
    (y₀ : Fin n → Bool) (t : ℕ) :
    groverRank2Trajectory A y₀ t ∈
        Submodule.span ℂ ({ket y₀, uniformSuperposition n} : Set (QubitSpace n)) ∧
      cpRank (groverRank2Trajectory A y₀ t) ≤ 2 := by
  have hmem : ∀ k : ℕ, groverRank2Trajectory A y₀ k ∈
      Submodule.span ℂ ({ket y₀, uniformSuperposition n} : Set (QubitSpace n)) := fun k ↦ by
    cases k with
    | zero =>
      rw [groverRank2Trajectory_zero]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    | succ k =>
      rw [groverRank2Trajectory_succ]; dsimp only
      split_ifs
      · exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        have hcomp : groverComplVec y₀ ∈
            Submodule.span ℂ ({ket y₀, uniformSuperposition n} : Set (QubitSpace n)) := by
          rw [groverComplVec_eq_sub, Submodule.mem_span_pair]
          exact ⟨-(((Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ),
            (((Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
              ((Real.sqrt (2 ^ n : ℝ) : ℝ) : ℂ), by module⟩
        rw [groverRank2LinearOp_apply]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ hcomp)
  exact ⟨hmem t, cpRank_le_two_of_mem_span_pair (by rw [cpRank_ket])
    (by rw [cpRank_uniformSuperposition]) (hmem t)⟩

private lemma vec2_norm_sq_rot {N : ℝ} (hN : 1 < N) (v : Fin 2 → ℝ) :
    ((groverSingleRotMat N *ᵥ v) 0) ^ 2 + ((groverSingleRotMat N *ᵥ v) 1) ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 := by
  have hsq : Real.sqrt (N - 1) ^ 2 = N - 1 := Real.sq_sqrt (by linarith)
  simp only [groverSingleRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  field_simp [(by linarith : N ≠ 0)]; nlinarith [hsq]

private lemma vec2_norm_perturb {N a : ℝ} (hN : 2 ≤ N) (ha : 1 ≤ a) (v : Fin 2 → ℝ) :
    Real.sqrt (((groverRank2PerturbMat N a *ᵥ v) 0) ^ 2 +
      ((groverRank2PerturbMat N a *ᵥ v) 1) ^ 2) ≤
      (6 * (a - 1) / N) * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  have hsq : Real.sqrt (N - 1) ^ 2 = N - 1 := Real.sq_sqrt (by linarith)
  have hs : Real.sqrt (N - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  simp only [groverRank2PerturbMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    zero_mul, zero_add]
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have h1 : ((4 - 4 * a) / N * (1 / Real.sqrt (N - 1)) * v 1) ^ 2 +
      ((4 - 4 * a) / N * v 1) ^ 2 = ((4 * (a - 1) / N) ^ 2 * (1 + (N - 1)⁻¹)) * v 1 ^ 2 := by
    field_simp [hs, (by linarith : N ≠ 0), (by linarith : N - 1 ≠ 0)]
    rw [hsq]; ring
  have hrhs : (6 * (a - 1) / N * Real.sqrt (v 0 ^ 2 + v 1 ^ 2)) ^ 2 =
      (6 * (a - 1) / N) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [h1, hrhs]
  have hinv : (N - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hfac : (4 * (a - 1) / N) ^ 2 * (1 + (N - 1)⁻¹) ≤ (6 * (a - 1) / N) ^ 2 := by
    have hsq_nn : 0 ≤ ((a - 1) / N) ^ 2 := sq_nonneg _
    nlinarith [show (4 * (a - 1) / N) ^ 2 = 16 * ((a - 1) / N) ^ 2 by ring,
      show (6 * (a - 1) / N) ^ 2 = 36 * ((a - 1) / N) ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_right hfac (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v 0)]) (sq_nonneg _))

private lemma vec2_norm_add_le (u w : Fin 2 → ℝ) :
    Real.sqrt ((u 0 + w 0) ^ 2 + (u 1 + w 1) ^ 2) ≤
      Real.sqrt (u 0 ^ 2 + u 1 ^ 2) + Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  have hu : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
  have hw : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hcs : u 0 * w 0 + u 1 * w 1 ≤
      Real.sqrt (u 0 ^ 2 + u 1 ^ 2) * Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
    rw [← Real.sqrt_mul hu]
    refine (le_abs_self _).trans (Real.le_sqrt_of_sq_le ?_)
    rw [sq_abs]; nlinarith [sq_nonneg (u 0 * w 1 - u 1 * w 0)]
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hw]

private lemma vec2_pow_perturb {R E : Matrix (Fin 2) (Fin 2) ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hR : ∀ v : Fin 2 → ℝ, ((R *ᵥ v) 0) ^ 2 + ((R *ᵥ v) 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2)
    (hE : ∀ v : Fin 2 → ℝ, Real.sqrt (((E *ᵥ v) 0) ^ 2 + ((E *ᵥ v) 1) ^ 2) ≤
      η * Real.sqrt (v 0 ^ 2 + v 1 ^ 2))
    (v₀ : Fin 2 → ℝ) (hv₀ : v₀ 0 ^ 2 + v₀ 1 ^ 2 = 1) :
    ∀ t : ℕ, Real.sqrt ((((R + E) ^ t *ᵥ v₀ - R ^ t *ᵥ v₀) 0) ^ 2 +
      (((R + E) ^ t *ᵥ v₀ - R ^ t *ᵥ v₀) 1) ^ 2) ≤ (1 + η) ^ t - 1 := by
  have hRn : ∀ v : Fin 2 → ℝ, Real.sqrt (((R *ᵥ v) 0) ^ 2 + ((R *ᵥ v) 1) ^ 2) =
      Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := fun v ↦ congr_arg Real.sqrt (hR v)
  have hMpow : ∀ k : ℕ, Real.sqrt ((((R + E) ^ k *ᵥ v₀) 0) ^ 2 +
      (((R + E) ^ k *ᵥ v₀) 1) ^ 2) ≤ (1 + η) ^ k := fun k ↦ by
    induction k with
    | zero => simp [hv₀]
    | succ k ih =>
      have hmul : (R + E) ^ (k + 1) *ᵥ v₀ =
          R *ᵥ ((R + E) ^ k *ᵥ v₀) + E *ᵥ ((R + E) ^ k *ᵥ v₀) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
      rw [hmul]
      calc Real.sqrt (((R *ᵥ ((R + E) ^ k *ᵥ v₀) + E *ᵥ ((R + E) ^ k *ᵥ v₀)) 0) ^ 2 +
            ((R *ᵥ ((R + E) ^ k *ᵥ v₀) + E *ᵥ ((R + E) ^ k *ᵥ v₀)) 1) ^ 2)
          ≤ Real.sqrt (((R *ᵥ ((R + E) ^ k *ᵥ v₀)) 0) ^ 2 +
              ((R *ᵥ ((R + E) ^ k *ᵥ v₀)) 1) ^ 2) +
            Real.sqrt (((E *ᵥ ((R + E) ^ k *ᵥ v₀)) 0) ^ 2 +
              ((E *ᵥ ((R + E) ^ k *ᵥ v₀)) 1) ^ 2) := vec2_norm_add_le _ _
        _ ≤ (1 + η) * Real.sqrt ((((R + E) ^ k *ᵥ v₀) 0) ^ 2 +
              (((R + E) ^ k *ᵥ v₀) 1) ^ 2) := by rw [hRn]; linarith [hE ((R + E) ^ k *ᵥ v₀)]
        _ ≤ (1 + η) * (1 + η) ^ k := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 + η) ^ (k + 1) := (pow_succ' (1 + η) k).symm
  intro t; induction t with
  | zero => simp
  | succ k ih =>
    have hsplit : (R + E) ^ (k + 1) *ᵥ v₀ - R ^ (k + 1) *ᵥ v₀ =
        R *ᵥ ((R + E) ^ k *ᵥ v₀ - R ^ k *ᵥ v₀) + E *ᵥ ((R + E) ^ k *ᵥ v₀) := by
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
        Matrix.mulVec_sub]; abel
    rw [hsplit]
    calc Real.sqrt (((R *ᵥ ((R + E) ^ k *ᵥ v₀ - R ^ k *ᵥ v₀) + E *ᵥ ((R + E) ^ k *ᵥ v₀)) 0) ^ 2 +
          ((R *ᵥ ((R + E) ^ k *ᵥ v₀ - R ^ k *ᵥ v₀) + E *ᵥ ((R + E) ^ k *ᵥ v₀)) 1) ^ 2)
        ≤ Real.sqrt (((R *ᵥ ((R + E) ^ k *ᵥ v₀ - R ^ k *ᵥ v₀)) 0) ^ 2 +
            ((R *ᵥ ((R + E) ^ k *ᵥ v₀ - R ^ k *ᵥ v₀)) 1) ^ 2) +
          Real.sqrt (((E *ᵥ ((R + E) ^ k *ᵥ v₀)) 0) ^ 2 +
            ((E *ᵥ ((R + E) ^ k *ᵥ v₀)) 1) ^ 2) := vec2_norm_add_le _ _
      _ ≤ ((1 + η) ^ k - 1) + η * (1 + η) ^ k := by
          rw [hRn]; exact add_le_add ih ((hE _).trans (mul_le_mul_of_nonneg_left (hMpow k) hη))
      _ = (1 + η) ^ (k + 1) - 1 := by rw [pow_succ']; ring

private lemma groverSingleRotMat_pow_v0 {N : ℝ} (hN : 1 < N) :
    let θ := Real.arcsin (1 / Real.sqrt N)
    let v₀ : Fin 2 → ℝ := ![1 / Real.sqrt N, Real.sqrt ((N - 1) / N)]
    ∀ t : ℕ, groverSingleRotMat N ^ t *ᵥ v₀ =
      ![Real.sin ((2 * (t : ℝ) + 1) * θ), Real.cos ((2 * (t : ℝ) + 1) * θ)] := by
  intro θ v₀
  have hN0 : 0 < N := by linarith
  have hsinθ : Real.sin θ = 1 / Real.sqrt N := by
    refine Real.sin_arcsin (by linarith [show 0 < 1 / Real.sqrt N by positivity]) ?_
    rw [div_le_one (Real.sqrt_pos.mpr hN0), Real.le_sqrt (by norm_num) hN0.le]; linarith
  have hcosθ : Real.cos θ = Real.sqrt ((N - 1) / N) := by
    rw [Real.cos_arcsin]; congr 1
    rw [div_pow, one_pow, Real.sq_sqrt hN0.le]; field_simp [hN0.ne']
  have hcos2 : Real.cos (2 * θ) = 1 - 2 / N := by
    rw [Real.cos_two_mul', hcosθ, hsinθ, Real.sq_sqrt (by positivity), div_pow, one_pow,
      Real.sq_sqrt hN0.le]; field_simp [hN0.ne']; ring
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sqrt (N - 1) / N := by
    rw [Real.sin_two_mul, hsinθ, hcosθ, Real.sqrt_div (by linarith : 0 ≤ N - 1)]
    have hsq := Real.sq_sqrt hN0.le; field_simp [Real.sqrt_ne_zero'.mpr hN0]; nlinarith [hsq]
  intro t; induction t with
  | zero => ext i; fin_cases i <;> simp [v₀, hsinθ, hcosθ]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i; fin_cases i <;>
      simp only [groverSingleRotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ← hcos2, ← hsin2]
    · have h := Real.sin_add ((2 * (k : ℝ) + 1) * θ) (2 * θ)
      rw [show (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ by
        push_cast; ring] at h
      trans Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ)
      · linarith
      · rfl
    · have h := Real.cos_add ((2 * (k : ℝ) + 1) * θ) (2 * θ)
      rw [show (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ by
        push_cast; ring] at h
      trans Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ)
      · linarith
      · rfl

private lemma sin_grover_angle_ge {N : ℝ} (hN16 : 16 ≤ N) :
    let T : ℕ := Nat.floor (Real.pi / 4 * Real.sqrt N)
    let θ : ℝ := Real.arcsin (1 / Real.sqrt N)
    1 - 2 / N ≤ Real.sin ((2 * (T : ℝ) + 1) * θ) := by
  intro T θ
  have hN0 : 0 < N := by linarith
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsN_ge4 : 4 ≤ Real.sqrt N := by rw [Real.le_sqrt (by norm_num) hN0.le]; linarith
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsinθ : Real.sin θ = 1 / Real.sqrt N :=
    Real.sin_arcsin (by linarith [show 0 < 1 / Real.sqrt N by positivity])
      (by rw [div_le_one hsN_pos]; linarith)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (by positivity)
  have hθ_ge : 1 / Real.sqrt N ≤ θ := by have h := Real.sin_le hθ0.le; rwa [hsinθ] at h
  have hθ_le : θ ≤ 1 / Real.sqrt N + 1 / (2 * N * Real.sqrt N) := by
    have hθ_le1 : θ ≤ 1 / 2 := by
      by_contra hgt; push Not at hgt
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
        (Real.arcsin_mem_Icc _).2 hgt.le
      have h2 := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
      have h3 : 1 / Real.sqrt N ≤ 1 / 4 := by rw [div_le_div_iff₀ hsN_pos (by norm_num)]; linarith
      linarith
    have hcube := Real.sin_gt_sub_cube hθ0; rw [hsinθ] at hcube
    have h11 : θ ≤ 11 / (10 * Real.sqrt N) := by
      have h1 : θ * (1 - θ ^ 2 / 6) < 1 / Real.sqrt N := by linarith
      have h2 : (10 / 11 : ℝ) ≤ 1 - θ ^ 2 / 6 := by nlinarith
      have h3 : (10 / 11 : ℝ) * θ ≤ 1 / Real.sqrt N := by nlinarith
      rw [le_div_iff₀ (by positivity)]; have h4 := (le_div_iff₀ hsN_pos).mp h3; linarith
    have hpow11 : (11 / (10 * Real.sqrt N)) ^ 3 / 6 = 1331 / (6000 * (N * Real.sqrt N)) := by
      field_simp [hsN_pos.ne']; nlinarith [hsqN]
    have hle11 : θ ^ 3 / 6 ≤ 1 / (2 * N * Real.sqrt N) := by
      calc θ ^ 3 / 6 ≤ (11 / (10 * Real.sqrt N)) ^ 3 / 6 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hθ0.le h11 3) (by norm_num)
        _ = 1331 / (6000 * (N * Real.sqrt N)) := hpow11
        _ ≤ 1 / (2 * N * Real.sqrt N) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hN0 hsN_pos]
    linarith
  have hT_le : (T : ℝ) ≤ Real.pi / 4 * Real.sqrt N := Nat.floor_le (by positivity)
  have hT_gt : Real.pi / 4 * Real.sqrt N - 1 < (T : ℝ) := by
    have := Nat.lt_floor_add_one (Real.pi / 4 * Real.sqrt N); linarith
  have hangle : |(2 * (T : ℝ) + 1) * θ - Real.pi / 2| ≤ 2 / Real.sqrt N := by
    have hlow : Real.pi / 2 - 2 / Real.sqrt N ≤ (2 * (T : ℝ) + 1) * θ := by
      have h2 := mul_le_mul (by linarith : Real.pi / 2 * Real.sqrt N - 1 ≤ 2 * (T : ℝ) + 1)
        hθ_ge (by positivity) (by nlinarith [Real.pi_gt_three])
      have h3 : (Real.pi / 2 * Real.sqrt N - 1) * (1 / Real.sqrt N) =
          Real.pi / 2 - 1 / Real.sqrt N := by field_simp [hsN_pos.ne']
      have h12 : 1 / Real.sqrt N ≤ 2 / Real.sqrt N :=
        div_le_div_of_nonneg_right (by norm_num) hsN_pos.le
      linarith
    have hhigh : (2 * (T : ℝ) + 1) * θ ≤ Real.pi / 2 + 2 / Real.sqrt N := by
      have h2 := mul_le_mul (by linarith : 2 * (T : ℝ) + 1 ≤ Real.pi / 2 * Real.sqrt N + 1)
        hθ_le hθ0.le (by positivity)
      have h3 : (Real.pi / 2 * Real.sqrt N + 1) * (1 / Real.sqrt N + 1 / (2 * N * Real.sqrt N)) =
          Real.pi / 2 + (1 + Real.pi / (4 * Real.sqrt N) + 1 / (2 * N)) / Real.sqrt N := by
        field_simp [hsN_pos.ne', hN0.ne']
        ring_nf; simp only [hsqN]; ring
      have h4 : Real.pi / (4 * Real.sqrt N) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_lt_four]
      have h5 : 1 / (2 * N) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h6 := div_le_div_of_nonneg_right (by linarith :
        1 + Real.pi / (4 * Real.sqrt N) + 1 / (2 * N) ≤ 2) hsN_pos.le
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set φ := (2 * (T : ℝ) + 1) * θ - Real.pi / 2
  rw [show (2 * (T : ℝ) + 1) * θ = φ + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have habs2 : φ ^ 2 ≤ 4 / N := by
    have h := pow_le_pow_left₀ (abs_nonneg φ) hangle 2
    rw [sq_abs, div_pow, hsqN] at h; norm_num at h; exact h
  have hdiv : φ ^ 2 / 2 ≤ 2 / N := by linarith [habs2, show (4 / N) / 2 = 2 / N by ring]
  linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]

/-- Quantitative rank-2 approximate Grover search convergence: for nonempty $A \subseteq \{0,1\}^n$
($n \ge 1$) with $y_0 \in A$ and $\delta \in (0, 1)$, if $2^n \ge \max(16, 400 (|A| / \delta)^2)$,
then after $T = \lfloor \frac{\pi}{4}\sqrt{2^n} \rfloor$ normalized rank-2 steps, every
intermediate state is normalized with `cpRank ≤ 2` and the marked measurement probability is at
least $1 - \delta$. -/
theorem thm_grover_approximate {n : ℕ} [NeZero n] {A : Finset (Fin n → Bool)}
    {y₀ : Fin n → Bool} (hy₀ : y₀ ∈ A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN16 : (16 : ℝ) ≤ (2 ^ n : ℝ)) (hNδ : 400 * ((A.card : ℝ) / δ) ^ 2 ≤ (2 ^ n : ℝ)) :
    let T : ℕ := Nat.floor (Real.pi / 4 * Real.sqrt (2 ^ n : ℝ))
    (∀ t ≤ T, cpRank (groverRank2Trajectory A y₀ t) ≤ 2 ∧
      IsNormalizedState (groverRank2Trajectory A y₀ t)) ∧
    1 - δ ≤ ∑ y ∈ A, ‖⟪ket y, groverRank2Trajectory A y₀ T⟫_ℂ‖ ^ 2 := by
  intro T
  set N : ℝ := (2 ^ n : ℝ); set a : ℝ := (A.card : ℝ)
  have ha1 : 1 ≤ a := by
    have h1 : 1 ≤ A.card := Finset.one_le_card.mpr ⟨y₀, hy₀⟩
    simpa [a] using (Nat.cast_le (α := ℝ)).mpr h1
  have hN0 : 0 < N := by linarith
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have h20a : 20 * a / δ ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) hN0.le]
    nlinarith [show (20 * a / δ) ^ 2 = 400 * (a / δ) ^ 2 by ring]
  set η : ℝ := 6 * (a - 1) / N
  have hη0 : 0 ≤ η := by positivity
  set xT : ℝ := (T : ℝ) * η
  have hxT0 : 0 ≤ xT := by positivity
  have hxT_le : xT ≤ (6 / 25 : ℝ) * δ := by
    have hT_le : (T : ℝ) ≤ Real.pi / 4 * Real.sqrt N := Nat.floor_le (by positivity)
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
    have hstep1 : (T : ℝ) * η ≤ (Real.pi / 4 * Real.sqrt N) * (6 * (a - 1) / N) :=
      mul_le_mul_of_nonneg_right hT_le hη0
    have hpi : (Real.pi / 4 * Real.sqrt N) * (6 * (a - 1) / N) =
        (3 * Real.pi / 2) * ((a - 1) / Real.sqrt N) := by
      field_simp [hsN_pos.ne', hN0.ne']; rw [hsq]; ring
    have hpi_le : 3 * Real.pi / 2 ≤ 24 / 5 := by linarith [Real.pi_lt_d2]
    have ha_le : (a - 1) / Real.sqrt N ≤ a / Real.sqrt N :=
      div_le_div_of_nonneg_right (by linarith) hsN_pos.le
    have hstep2 : (3 * Real.pi / 2) * ((a - 1) / Real.sqrt N) ≤ (24 / 5) * (a / Real.sqrt N) :=
      mul_le_mul hpi_le ha_le (by positivity) (by norm_num)
    have h20' : a / Real.sqrt N ≤ δ / 20 := by
      rw [div_le_div_iff₀ hsN_pos (by norm_num)]
      have h20b : 20 * a ≤ Real.sqrt N * δ := (div_le_iff₀ hδ0).mp h20a
      linarith [mul_comm (Real.sqrt N) δ]
    have hstep3 : (24 / 5) * (a / Real.sqrt N) ≤ (6 / 25) * δ := by
      calc (24 / 5 : ℝ) * (a / Real.sqrt N) ≤ (24 / 5) * (δ / 20) :=
            mul_le_mul_of_nonneg_left h20' (by norm_num)
        _ = (6 / 25) * δ := by ring
    exact hstep1.trans (hpi.le.trans (hstep2.trans hstep3))
  set u : ℝ := xT + (3 / 4 : ℝ) * xT ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu_le : u ≤ 177 / 625 := by
    have hx1 : xT ≤ 6 / 25 := by linarith
    dsimp [u]; nlinarith
  have hpert : ∀ t ≤ T, (1 + η) ^ t - 1 ≤ u := fun t ht ↦ by
    have ht_le : (t : ℝ) * η ≤ xT := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hη0
    have htx0 : 0 ≤ (t : ℝ) * η := by positivity
    have hexp : (1 + η) ^ t ≤ Real.exp ((t : ℝ) * η) := by
      rw [add_comm 1 η, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp η) t
    have hle1 : (t : ℝ) * η ≤ 1 := by linarith
    have hbd := Real.exp_bound (x := (t : ℝ) * η) (n := 2)
      (by rw [abs_of_nonneg htx0]; exact hle1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hbd
    have habs : Real.exp ((t : ℝ) * η) - (1 + (t : ℝ) * η) ≤ ((t : ℝ) * η) ^ 2 * (3 / 4) := by
      have h2 := (abs_le.mp hbd).2
      rw [abs_of_nonneg htx0] at h2
      norm_num at h2 ⊢; linarith
    have hsq_le : ((t : ℝ) * η) ^ 2 ≤ xT ^ 2 := pow_le_pow_left₀ htx0 ht_le 2
    dsimp [u]; linarith
  let M := groverSingleRotMat N + groverRank2PerturbMat N a
  let R := groverSingleRotMat N
  let v₀ : Fin 2 → ℝ := ![1 / Real.sqrt N, Real.sqrt ((N - 1) / N)]
  have hv₀ : v₀ 0 ^ 2 + v₀ 1 ^ 2 = 1 := by
    have hN1_nn : 0 ≤ (N - 1) / N := div_nonneg (by linarith) hN0.le
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, one_pow,
      Real.sq_sqrt hN0.le, Real.sq_sqrt hN1_nn]
    field_simp [hN0.ne']; ring
  have hdiff_bound : ∀ t ≤ T, Real.sqrt ((((M ^ t *ᵥ v₀) - (R ^ t *ᵥ v₀)) 0) ^ 2 +
      (((M ^ t *ᵥ v₀) - (R ^ t *ᵥ v₀)) 1) ^ 2) ≤ u := fun t ht ↦
    (vec2_pow_perturb hη0 (vec2_norm_sq_rot (by linarith))
      (vec2_norm_perturb (by linarith) ha1) v₀ hv₀ t).trans (hpert t ht)
  have hnorm_unnorm : ∀ t : ℕ, ‖groverRank2Unnorm A y₀ t‖ =
      Real.sqrt (((M ^ t *ᵥ v₀) 0) ^ 2 + ((M ^ t *ᵥ v₀) 1) ^ 2) := fun t ↦ by
    have h00 : ⟪ket y₀, ket y₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_ket_eq_one]; simp
    have h11 : ⟪groverComplVec y₀, groverComplVec y₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_groverComplVec]; simp
    have h10 : ⟪groverComplVec y₀, ket y₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_ket_groverComplVec, map_zero]
    have hsq : ‖groverRank2Unnorm A y₀ t‖ ^ 2 = ((M ^ t *ᵥ v₀) 0) ^ 2 + ((M ^ t *ᵥ v₀) 1) ^ 2 := by
      apply Complex.ofReal_injective
      have hunn : groverRank2Unnorm A y₀ t =
          (((M ^ t *ᵥ v₀) 0 : ℝ) : ℂ) • ket y₀ +
            (((M ^ t *ᵥ v₀) 1 : ℝ) : ℂ) • groverComplVec y₀ :=
        groverRank2Unnorm_eq_mat_pow A y₀ t
      rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, hunn]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, h00, h11, inner_ket_groverComplVec, h10, mul_one, mul_zero,
        add_zero, zero_add, ← sq]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      rfl
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hRpow1 : ∀ t : ℕ, Real.sqrt (((R ^ t *ᵥ v₀) 0) ^ 2 + ((R ^ t *ᵥ v₀) 1) ^ 2) = 1 := fun t ↦ by
    rw [groverSingleRotMat_pow_v0 (by linarith : 1 < N) t]; simp [Real.sin_sq_add_cos_sq]
  have hunnorm_norm : ∀ t ≤ T, 1 - u ≤ ‖groverRank2Unnorm A y₀ t‖ ∧
      ‖groverRank2Unnorm A y₀ t‖ ≤ 1 + u := fun t ht ↦ by
    have hd := hdiff_bound t ht; rw [hnorm_unnorm t]
    have htri1 := vec2_norm_add_le (M ^ t *ᵥ v₀) (R ^ t *ᵥ v₀ - M ^ t *ᵥ v₀)
    have hsum1 : ∀ i, (M ^ t *ᵥ v₀) i + (R ^ t *ᵥ v₀ - M ^ t *ᵥ v₀) i = (R ^ t *ᵥ v₀) i :=
      fun _ ↦ by simp only [Pi.sub_apply]; ring
    have hneg : Real.sqrt (((R ^ t *ᵥ v₀ - M ^ t *ᵥ v₀) 0) ^ 2 +
        ((R ^ t *ᵥ v₀ - M ^ t *ᵥ v₀) 1) ^ 2) =
        Real.sqrt (((M ^ t *ᵥ v₀ - R ^ t *ᵥ v₀) 0) ^ 2 +
          ((M ^ t *ᵥ v₀ - R ^ t *ᵥ v₀) 1) ^ 2) := by
      congr 1; simp only [Pi.sub_apply]; ring
    rw [hsum1 0, hsum1 1, hRpow1 t, hneg] at htri1
    have htri2 := vec2_norm_add_le (R ^ t *ᵥ v₀) (M ^ t *ᵥ v₀ - R ^ t *ᵥ v₀)
    have hsum2 : ∀ i, (R ^ t *ᵥ v₀) i + (M ^ t *ᵥ v₀ - R ^ t *ᵥ v₀) i = (M ^ t *ᵥ v₀) i :=
      fun _ ↦ by simp only [Pi.sub_apply]; ring
    rw [hsum2 0, hsum2 1, hRpow1 t] at htri2
    exact ⟨by linarith, by linarith⟩
  have hunnorm_ne : ∀ t ≤ T, groverRank2Unnorm A y₀ t ≠ 0 := fun t ht h0 ↦ by
    have := (hunnorm_norm t ht).1; rw [h0, norm_zero] at this; linarith
  refine ⟨fun t ht ↦ ⟨(cpRank_groverRank2Trajectory_le_two A y₀ t).2, ?_⟩, ?_⟩
  · rw [groverRank2Trajectory_eq_norm_unnorm A y₀ t (fun k hk ↦ hunnorm_ne k (hk.trans ht)),
      isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_self_eq_norm_sq_to_K, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hunnorm_ne t ht))]; simp
  · refine le_trans ?_ (Finset.single_le_sum
      (f := fun y ↦ ‖⟪ket y, groverRank2Trajectory A y₀ T⟫_ℂ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hy₀)
    rw [groverRank2Trajectory_eq_norm_unnorm A y₀ T hunnorm_ne, inner_smul_right]
    have hinner_y0 : ⟪ket y₀, groverRank2Unnorm A y₀ T⟫_ℂ = (((M ^ T *ᵥ v₀) 0 : ℝ) : ℂ) := by
      have hunn : groverRank2Unnorm A y₀ T =
          (((M ^ T *ᵥ v₀) 0 : ℝ) : ℂ) • ket y₀ +
            (((M ^ T *ᵥ v₀) 1 : ℝ) : ℂ) • groverComplVec y₀ :=
        groverRank2Unnorm_eq_mat_pow A y₀ T
      rw [hunn, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_ket_eq_one, inner_ket_groverComplVec]
      simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero]
    rw [hinner_y0, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hR0 : (R ^ T *ᵥ v₀) 0 =
        Real.sin ((2 * (T : ℝ) + 1) * Real.arcsin (1 / Real.sqrt N)) := by
      rw [groverSingleRotMat_pow_v0 (by linarith : 1 < N) T]; rfl
    have hM0_diff : |(M ^ T *ᵥ v₀) 0 - (R ^ T *ᵥ v₀) 0| ≤ u := by
      refine (Real.le_sqrt_of_sq_le ?_).trans (hdiff_bound T le_rfl)
      rw [sq_abs]; simp only [Pi.sub_apply]
      linarith [sq_nonneg ((M ^ T *ᵥ v₀) 1 - (R ^ T *ᵥ v₀) 1)]
    set d : ℝ := δ ^ 2 / 200
    have h2N : 2 / N ≤ d := by
      have h400 : 400 / δ ^ 2 ≤ N := by
        have h20_le : (20 / δ : ℝ) ≤ 20 * a / δ :=
          div_le_div_of_nonneg_right (by linarith : 20 ≤ 20 * a) hδ0.le
        have h := pow_le_pow_left₀ (by positivity) (h20_le.trans h20a) 2
        rwa [div_pow, Real.sq_sqrt hN0.le, show (20 : ℝ) ^ 2 = 400 by norm_num] at h
      have h' := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp h400
      rw [div_le_div_iff₀ hN0 (by norm_num)]
      linarith
    have hM0_ge : 1 - (u + d) ≤ (M ^ T *ᵥ v₀) 0 := by
      have h1 := (abs_le.mp hM0_diff).1; rw [hR0] at h1
      linarith [sin_grover_angle_ge hN16]
    have h1ud_nn : 0 ≤ 1 - (u + d) := by
      have hd_le : d ≤ 1 / 200 := by
        have hδsq : δ ^ 2 ≤ 1 := by nlinarith
        dsimp [d]; linarith
      linarith
    have hkey : (1 - δ) * (1 + u) ^ 2 ≤ (1 - (u + d)) ^ 2 := by
      have hpoly : (1 - (u + d)) ^ 2 - (1 - δ) * (1 + u) ^ 2 =
          (δ - 4 * xT - 2 * d * (1 - u)) + xT * (2 * δ - 3 * xT) +
            (3 / 2) * δ * xT ^ 2 + δ * u ^ 2 + d ^ 2 := by
        dsimp [u]; ring
      have hd_le_δ : 2 * d ≤ δ / 100 := by
        have : δ ^ 2 ≤ δ := by nlinarith
        dsimp [d]; linarith
      have hterm1 : 0 ≤ δ - 4 * xT - 2 * d * (1 - u) := by
        have hd_nn : 0 ≤ 2 * d := by positivity
        have h1u : 2 * d * (1 - u) ≤ 2 * d := mul_le_of_le_one_right hd_nn (by linarith)
        linarith
      have hterm2 : 0 ≤ xT * (2 * δ - 3 * xT) := mul_nonneg hxT0 (by linarith)
      have hterm3 : 0 ≤ (3 / 2) * δ * xT ^ 2 := by positivity
      have hterm4 : 0 ≤ δ * u ^ 2 := by positivity
      have hterm5 : 0 ≤ d ^ 2 := by positivity
      linarith
    have hnorm_pos : 0 < ‖groverRank2Unnorm A y₀ T‖ := norm_pos_iff.mpr (hunnorm_ne T le_rfl)
    have hnum_sq : (1 - (u + d)) ^ 2 ≤ ((M ^ T *ᵥ v₀) 0) ^ 2 :=
      pow_le_pow_left₀ h1ud_nn hM0_ge 2
    have hden_sq : ‖groverRank2Unnorm A y₀ T‖ ^ 2 ≤ (1 + u) ^ 2 :=
      pow_le_pow_left₀ hnorm_pos.le (hunnorm_norm T le_rfl).2 2
    have hmul : (1 - δ) * ‖groverRank2Unnorm A y₀ T‖ ^ 2 ≤ ((M ^ T *ᵥ v₀) 0) ^ 2 :=
      (mul_le_mul_of_nonneg_left hden_sq (by linarith)).trans (hkey.trans hnum_sq)
    have hdiv : 1 - δ ≤ ((M ^ T *ᵥ v₀) 0) ^ 2 / ‖groverRank2Unnorm A y₀ T‖ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hnorm_pos)).mpr hmul
    rwa [show (‖groverRank2Unnorm A y₀ T‖⁻¹ * (M ^ T *ᵥ v₀) 0) ^ 2 =
        ((M ^ T *ᵥ v₀) 0) ^ 2 / ‖groverRank2Unnorm A y₀ T‖ ^ 2 by ring]

/-- Non-vacuity witness for `thm_grover_approximate`: on $n = 13$ qubits ($N = 8192$) with $a = 2$
marked items and $\delta = 1/2$, all hypotheses hold and marked measurement probability is at least
$1/2$. -/
theorem thm_grover_approximate_witness :
    let x0 : Fin 13 → Bool := fun _ ↦ false
    let x1 : Fin 13 → Bool := fun _ ↦ true
    let A : Finset (Fin 13 → Bool) := {x0, x1}
    let T : ℕ := Nat.floor (Real.pi / 4 * Real.sqrt (2 ^ 13 : ℝ))
    1 - (1 / 2 : ℝ) ≤ ∑ y ∈ A, ‖⟪ket y, groverRank2Trajectory A x0 T⟫_ℂ‖ ^ 2 := by
  intro x0 x1 A T
  have hne : x0 ≠ x1 := fun h ↦ by have := congr_fun h 0; simp [x0, x1] at this
  have hcard : A.card = 2 := Finset.card_pair hne
  exact (thm_grover_approximate (n := 13) (A := A) (y₀ := x0) (by simp [A])
    (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by rw [hcard]; norm_num)).2

end Papers.arxiv_2104_11396
