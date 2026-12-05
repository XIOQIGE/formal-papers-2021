module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Papers.arxiv_2107_00384.ForwardModel

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Variational `ℓ₂–ℓ_q` Regularization for Nonlinear FDEM Inversion

This module formalizes the Frobenius matrix norms, discrete two-dimensional Dirichlet Laplacian
regularization operator `fdemLaplacianVec`, `\ell_q^q` penalty functional `rpowSum`, noisy
variational objective `fdemNoisyObj`, existence of global minimizers, and convergence of regularized
solutions as the noise level vanishes for A. Buccini and P. Díaz de Alba, *A variational
non-linear constrained model for the inversion of FDEM data*
(`paper.tex`, Sections 1 and 3).

## Main declarations

* **Frobenius norms**: `frobeniusNormSq`, `complexFrobeniusNormSq`,
  `sqrt_complexFrobeniusNormSq_sub_le`.
* **Discrete Dirichlet Laplacian operator**: `fdemLaplacianVec`,
  `fdemLaplacianVec_eq_vec_add`, `fdemLaplacianVec_injective`,
  `exists_coercive_const_fdemLaplacianVec`.
* **`\ell_q^q` functional and norm bound**: `rpowSum`, `rpowSum_two`,
  `tendsto_rpowSum_atTop_of_tendsto_euclidNormSq`,
  `euclidNormSq_bdd_of_rpowSum_bdd`.
* **Variational objective and existence**: `fdemNoisyEnergy`,
  `fdemNoisyObj`, `lowerSemicontinuous_fdemNoisyObj`,
  `frobeniusNormSq_le_of_fdemNoisyEnergy_le`,
  `fdemNoisyEnergy_coercive`, `exists_isMin_fdemNoisyObj`.
* **Regularization convergence and joint witness**:
  `exists_feasible_min_rpowSum`,
  `exists_subseq_tendsto_isMin_fdemNoisyObj`,
  `exists_reg_convergence_witness`.

## Source correspondence

* `paper.tex`:
  - `\label{eq:model}` (Section 1): `frobeniusNormSq`,
    `complexFrobeniusNormSq`, `fdemLaplacianVec`,
    `rpowSum`.
  - `\label{eq:modelnoise}`, `\label{eq:J}` (Section 3): `fdemNoisyEnergy`,
    `fdemNoisyObj`.
  - `\label{lemma:bound}`: `euclidNormSq_bdd_of_rpowSum_bdd`.
  - `\label{prop:existence}`: `exists_isMin_fdemNoisyObj`.
  - `\label{sect:reg}` (main regularization theorem):
    `exists_feasible_min_rpowSum`,
    `exists_subseq_tendsto_isMin_fdemNoisyObj`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Frobenius norm helpers -/

section FrobeniusNorms

/-- Squared real Frobenius norm `‖S‖_F² = ∑ i, ∑ j, (S i j)²`. -/
def frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (S : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, S i j ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (S : Matrix ι κ ℝ) :
    frobeniusNormSq S = ∑ i, ∑ j, S i j ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (S : Matrix ι κ ℝ) :
    0 ≤ frobeniusNormSq S := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Value of `frobeniusNormSq` at zero. -/
@[simp, grind =]
theorem frobeniusNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobeniusNormSq (0 : Matrix ι κ ℝ) = 0 := by
  simp [frobeniusNormSq_def]

/-- `frobeniusNormSq S` equals the sum of columnwise squared Euclidean norms. -/
theorem frobeniusNormSq_eq_sum_euclidNormSq_realMatCol {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) : frobeniusNormSq S = ∑ j, euclidNormSq (realMatCol S j) := by
  rw [frobeniusNormSq_def, sum_euclidNormSq_realMatCol]

/-- `frobeniusNormSq S` equals `euclidNormSq S.vec`. -/
theorem frobeniusNormSq_eq_euclidNormSq_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) : frobeniusNormSq S = euclidNormSq S.vec := by
  rw [frobeniusNormSq_def, euclidNormSq_def, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.vec]

/-- `frobeniusNormSq S = 0` iff `S = 0`. -/
theorem frobeniusNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Matrix ι κ ℝ} : frobeniusNormSq S = 0 ↔ S = 0 := by
  rw [frobeniusNormSq_eq_euclidNormSq_vec, euclidNormSq_eq_zero_iff, Matrix.vec_eq_zero_iff]

/-- Real scaling rule for `frobeniusNormSq`. -/
theorem frobeniusNormSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ)
    (S : Matrix ι κ ℝ) : frobeniusNormSq (c • S) = c ^ 2 * frobeniusNormSq S := by
  simp [frobeniusNormSq_def, mul_pow, Finset.mul_sum]

/-- Symmetry `frobeniusNormSq (S - T) = frobeniusNormSq (T - S)`. -/
theorem frobeniusNormSq_sub_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S T : Matrix ι κ ℝ) : frobeniusNormSq (S - T) = frobeniusNormSq (T - S) := by
  simp only [frobeniusNormSq_def, Matrix.sub_apply, sub_sq_comm]

/-- Continuity of `frobeniusNormSq`. -/
@[fun_prop]
theorem continuous_frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (frobeniusNormSq : Matrix ι κ ℝ → ℝ) := by
  have hrew : (frobeniusNormSq : Matrix ι κ ℝ → ℝ) = fun S ↦ ∑ i, ∑ j, S i j ^ 2 := by
    ext S; rw [frobeniusNormSq_def]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply j).comp (continuous_apply i)).pow 2

private lemma entry_sq_le_frobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℝ) (i : ι) (j : κ) : S i j ^ 2 ≤ frobeniusNormSq S := by
  rw [frobeniusNormSq_def]
  have hcol : S i j ^ 2 ≤ ∑ j', S i j' ^ 2 :=
    Finset.single_le_sum (fun j' _ ↦ sq_nonneg (S i j')) (Finset.mem_univ j)
  have hrow : ∑ j', S i j' ^ 2 ≤ ∑ i', ∑ j', S i' j' ^ 2 :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact hcol.trans hrow

/-- Squared complex Frobenius norm `‖B‖_F² = ∑ i, ∑ j, Complex.normSq (B i j)`. -/
def complexFrobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (B i j)

/-- Definitional unfolding of `complexFrobeniusNormSq`. -/
theorem complexFrobeniusNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) :
    complexFrobeniusNormSq B = ∑ i, ∑ j, Complex.normSq (B i j) := rfl

/-- Nonnegativity of `complexFrobeniusNormSq`. -/
theorem complexFrobeniusNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℂ) : 0 ≤ complexFrobeniusNormSq B := by
  rw [complexFrobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Value of `complexFrobeniusNormSq` at zero. -/
@[simp, grind =]
theorem complexFrobeniusNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    complexFrobeniusNormSq (0 : Matrix ι κ ℂ) = 0 := by
  simp [complexFrobeniusNormSq_def]

/-- `complexFrobeniusNormSq B` equals the sum of columnwise squared Euclidean norms. -/
theorem complexFrobeniusNormSq_eq_sum_complexEuclidNormSq_matCol {ι κ : Type*}
    [Fintype ι] [Fintype κ] (B : Matrix ι κ ℂ) :
    complexFrobeniusNormSq B = ∑ j, complexEuclidNormSq (matCol B j) := by
  rw [complexFrobeniusNormSq_def, sum_complexEuclidNormSq_matCol]

/-- `complexFrobeniusNormSq B = 0` iff `B = 0`. -/
theorem complexFrobeniusNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix ι κ ℂ} : complexFrobeniusNormSq B = 0 ↔ B = 0 := by
  rw [complexFrobeniusNormSq_eq_sum_complexEuclidNormSq_matCol,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ complexEuclidNormSq_nonneg _]
  simp only [Finset.mem_univ, forall_const, complexEuclidNormSq_eq_zero_iff, funext_iff,
    matCol_apply, Pi.zero_apply]
  rw [forall_comm]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩

/-- Complex scaling rule for `complexFrobeniusNormSq`. -/
theorem complexFrobeniusNormSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ)
    (B : Matrix ι κ ℂ) :
    complexFrobeniusNormSq (c • B) = Complex.normSq c * complexFrobeniusNormSq B := by
  simp [complexFrobeniusNormSq_def, map_mul, Finset.mul_sum]

/-- Symmetry `complexFrobeniusNormSq (A - B) = complexFrobeniusNormSq (B - A)`. -/
theorem complexFrobeniusNormSq_sub_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) :
    complexFrobeniusNormSq (A - B) = complexFrobeniusNormSq (B - A) := by
  simp only [complexFrobeniusNormSq_def, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub (B i j) (A i j), Complex.normSq_neg]

/-- Expression of `complexFrobeniusNormSq B` as `∑ i, ∑ j, ‖B i j‖ ^ 2`. -/
theorem complexFrobeniusNormSq_eq_sum_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℂ) : complexFrobeniusNormSq B = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  simp [complexFrobeniusNormSq_def, Complex.normSq_eq_norm_sq]

/-- Continuity of `complexFrobeniusNormSq`. -/
@[fun_prop]
theorem continuous_complexFrobeniusNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (complexFrobeniusNormSq : Matrix ι κ ℂ → ℝ) := by
  have hrew : (complexFrobeniusNormSq : Matrix ι κ ℂ → ℝ) = fun B ↦ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    ext B; rw [complexFrobeniusNormSq_eq_sum_norm_sq]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply j).comp (continuous_apply i)).norm.pow 2

private lemma complexFrobeniusNormSq_eq_norm_sq_toLp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℂ) :
    complexFrobeniusNormSq B = ‖WithLp.toLp 2 (fun p : ι × κ ↦ B p.1 p.2)‖ ^ 2 := by
  rw [complexFrobeniusNormSq_eq_sum_norm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]

/-- Frobenius norm triangle inequality for matrix differences:
`‖A - B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem sqrt_complexFrobeniusNormSq_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℂ) :
    Real.sqrt (complexFrobeniusNormSq (A - B)) ≤
      Real.sqrt (complexFrobeniusNormSq A) + Real.sqrt (complexFrobeniusNormSq B) := by
  rw [complexFrobeniusNormSq_eq_norm_sq_toLp (A - B), complexFrobeniusNormSq_eq_norm_sq_toLp A,
    complexFrobeniusNormSq_eq_norm_sq_toLp B, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_sub_le (WithLp.toLp 2 (fun p : ι × κ ↦ A p.1 p.2))
    (WithLp.toLp 2 (fun p : ι × κ ↦ B p.1 p.2))

end FrobeniusNorms

/-! ### Section 2: Discrete Dirichlet Laplacian regularization operator -/

section LaplacianOperator

/-- Discrete two-dimensional Dirichlet Laplacian regularization operator
`\mathbf{D}(Σ) = D \, \mathrm{vec}(Σ) = (T_N ⊕ T_n) \mathrm{vec}(Σ)`. -/
def fdemLaplacianVec (n N : ℕ) (S : Matrix (Fin n) (Fin N) ℝ) : Fin N × Fin n → ℝ :=
  NumericalAnalysis.dirichletLaplacian2DMatrix N n 1 1 *ᵥ S.vec

/-- Definitional unfolding of `fdemLaplacianVec`. -/
theorem fdemLaplacianVec_def (n N : ℕ) (S : Matrix (Fin n) (Fin N) ℝ) :
    fdemLaplacianVec n N S =
      NumericalAnalysis.dirichletLaplacian2DMatrix N n 1 1 *ᵥ S.vec := rfl

/-- Vectorized matrix-sum representation `\mathbf{D}(Σ) = \mathrm{vec}(T_n Σ + Σ T_Nᵀ)`. -/
theorem fdemLaplacianVec_eq_vec_add (n N : ℕ) (S : Matrix (Fin n) (Fin N) ℝ) :
    fdemLaplacianVec n N S =
      (Matrix.poissonTridiag n * S + S * (Matrix.poissonTridiag N)ᵀ).vec := by
  have h1 : ∀ m, Matrix.dirichletLaplacian1D m 1 = Matrix.poissonTridiag m := fun m ↦ by
    rw [Matrix.dirichletLaplacian1D_def]; simp
  rw [fdemLaplacianVec_def, NumericalAnalysis.dirichletLaplacian2DMatrix_def, h1, h1,
    ← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec]

/-- Value of `fdemLaplacianVec` at zero. -/
@[simp, grind =]
theorem fdemLaplacianVec_zero (n N : ℕ) :
    fdemLaplacianVec n N (0 : Matrix (Fin n) (Fin N) ℝ) = 0 := by
  simp [fdemLaplacianVec_def]

/-- Additivity of `fdemLaplacianVec`. -/
theorem fdemLaplacianVec_add (n N : ℕ) (S T : Matrix (Fin n) (Fin N) ℝ) :
    fdemLaplacianVec n N (S + T) = fdemLaplacianVec n N S + fdemLaplacianVec n N T := by
  simp [fdemLaplacianVec_def, Matrix.mulVec_add]

/-- Subtraction rule for `fdemLaplacianVec`. -/
theorem fdemLaplacianVec_sub (n N : ℕ) (S T : Matrix (Fin n) (Fin N) ℝ) :
    fdemLaplacianVec n N (S - T) = fdemLaplacianVec n N S - fdemLaplacianVec n N T := by
  simp [fdemLaplacianVec_def, Matrix.mulVec_sub]

/-- Scalar multiplication rule for `fdemLaplacianVec`. -/
theorem fdemLaplacianVec_smul (n N : ℕ) (c : ℝ) (S : Matrix (Fin n) (Fin N) ℝ) :
    fdemLaplacianVec n N (c • S) = c • fdemLaplacianVec n N S := by
  simp [fdemLaplacianVec_def, Matrix.mulVec_smul]

/-- Full rank `N * n` of the 2D Dirichlet Laplacian matrix `D` (`paper.tex:118`). -/
theorem rank_dirichletLaplacian2DMatrix_one_one (N n : ℕ) :
    (NumericalAnalysis.dirichletLaplacian2DMatrix N n 1 1).rank = N * n := by
  have hinj :=
    (NumericalAnalysis.posDef_dirichletLaplacian2DMatrix N n one_ne_zero
      one_ne_zero).mulVec_injective
  have h := (Matrix.rank_eq_card_iff_mulVec_injective
    (NumericalAnalysis.dirichletLaplacian2DMatrix N n 1 1)).mpr hinj
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Injectivity of `fdemLaplacianVec n N`, reflecting full rank `n * N` of `D`. -/
theorem fdemLaplacianVec_injective (n N : ℕ) : Function.Injective (fdemLaplacianVec n N) := by
  intro S T hST
  rw [fdemLaplacianVec_def, fdemLaplacianVec_def] at hST
  exact Matrix.vec_inj.mp
    ((NumericalAnalysis.posDef_dirichletLaplacian2DMatrix N n one_ne_zero
      one_ne_zero).mulVec_injective hST)

/-- Global continuity of `fdemLaplacianVec n N`. -/
@[fun_prop]
theorem continuous_fdemLaplacianVec (n N : ℕ) : Continuous (fdemLaplacianVec n N) := by
  have hrew : fdemLaplacianVec n N =
      fun S p ↦ ∑ q : Fin N × Fin n,
        NumericalAnalysis.dirichletLaplacian2DMatrix N n 1 1 p q * S q.2 q.1 := by
    ext S p
    simp [fdemLaplacianVec_def, Matrix.mulVec, dotProduct]
  rw [hrew]
  refine continuous_pi fun p ↦ continuous_finsetSum _ fun q _ ↦ ?_
  exact continuous_const.mul ((continuous_apply q.1).comp (continuous_apply q.2))

/-- Coercivity of the discrete 2D Dirichlet Laplacian: there exists `c > 0` such that
`c * ‖S‖_F² ≤ ‖\mathbf{D}(S)‖_2²` for all `S : Matrix (Fin n) (Fin N) ℝ`. -/
theorem exists_coercive_const_fdemLaplacianVec (n N : ℕ) :
    ∃ c > 0, ∀ S : Matrix (Fin n) (Fin N) ℝ,
      c * frobeniusNormSq S ≤ euclidNormSq (fdemLaplacianVec n N S) := by
  by_cases hnN : n = 0 ∨ N = 0
  · refine ⟨1, zero_lt_one, fun S ↦ ?_⟩
    have hS : S = 0 := by
      ext i j
      rcases hnN with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    subst hS
    simp
  · push Not at hnN
    obtain ⟨hn, hN⟩ := hnN
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    let E := WithLp 2 (Fin n × Fin N → ℝ)
    let toMat : E → Matrix (Fin n) (Fin N) ℝ := fun v ↦ Matrix.of fun i j ↦ v (i, j)
    let f : E → ℝ := fun v ↦ euclidNormSq (fdemLaplacianVec n N (toMat v))
    have htoMat_cont : Continuous toMat := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (PiLp.continuous_apply 2 (fun _ : Fin n × Fin N ↦ ℝ) (i, j))
    have hf_cont : Continuous f := by
      have heuq : Continuous (euclidNormSq : (Fin N × Fin n → ℝ) → ℝ) := by
        have hrew : (euclidNormSq : (Fin N × Fin n → ℝ) → ℝ) = fun x ↦ ∑ p, x p ^ 2 := by
          ext x; rw [euclidNormSq_def]
        rw [hrew]
        exact continuous_finsetSum _ fun p _ ↦ (continuous_apply p).pow 2
      exact heuq.comp ((continuous_fdemLaplacianVec n N).comp htoMat_cont)
    have hnorm_sq : ∀ v : E, frobeniusNormSq (toMat v) = ‖v‖ ^ 2 := by
      intro v
      rw [frobeniusNormSq_def, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp [toMat, Real.norm_eq_abs, sq_abs]
    let v₀ : E := WithLp.toLp 2 (Pi.single (⟨0, hn_pos⟩, ⟨0, hN_pos⟩) (1 : ℝ))
    have hv₀_mem : v₀ ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        rw [← hnorm_sq v₀, frobeniusNormSq_def]
        rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
        · rw [Finset.sum_eq_single ⟨0, hN_pos⟩]
          · simp [toMat, v₀]
          · intro j _ hj
            simp [toMat, v₀, hj]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [toMat, v₀, hi]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      nlinarith [norm_nonneg v₀]
    obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨v₀, hv₀_mem⟩ hf_cont.continuousOn
    have hvmin_norm : ‖vmin‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvmin_mem
    have hSmin_ne : toMat vmin ≠ 0 := by
      intro h0
      have h1 : ‖vmin‖ ^ 2 = 0 := by
        rw [← hnorm_sq vmin, h0, frobeniusNormSq_zero]
      rw [hvmin_norm, one_pow] at h1
      norm_num at h1
    have hc_pos : 0 < f vmin := by
      refine lt_of_le_of_ne (euclidNormSq_nonneg _) ?_
      intro h0
      have hD0 : fdemLaplacianVec n N (toMat vmin) = 0 := euclidNormSq_eq_zero_iff.mp h0.symm
      rw [← fdemLaplacianVec_zero n N] at hD0
      exact hSmin_ne (fdemLaplacianVec_injective n N hD0)
    refine ⟨f vmin, hc_pos, fun S ↦ ?_⟩
    by_cases hS : S = 0
    · subst hS; simp
    · have hS_pos : 0 < frobeniusNormSq S :=
        lt_of_le_of_ne (frobeniusNormSq_nonneg S)
          (fun h0 ↦ hS (frobeniusNormSq_eq_zero_iff.mp h0.symm))
      set r : ℝ := Real.sqrt (frobeniusNormSq S)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
      have hr_sq : r ^ 2 = frobeniusNormSq S := Real.sq_sqrt hS_pos.le
      let v : E := WithLp.toLp 2 (fun p : Fin n × Fin N ↦ r⁻¹ * S p.1 p.2)
      have hv_toMat : toMat v = r⁻¹ • S := by
        ext i j; simp [toMat, v]
      have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
        rw [← hnorm_sq v, hv_toMat, frobeniusNormSq_smul, ← hr_sq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      have hv_mem : v ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        nlinarith [norm_nonneg v]
      have hmin_le : f vmin ≤ f v := hvmin_min hv_mem
      have hfv : f v = (r⁻¹) ^ 2 * euclidNormSq (fdemLaplacianVec n N S) := by
        simp only [f, hv_toMat, fdemLaplacianVec_smul, euclidNormSq_smul]
      rw [hfv] at hmin_le
      rw [← hr_sq]
      have hmul := mul_le_mul_of_nonneg_left hmin_le (sq_nonneg r)
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      calc f vmin * r ^ 2 = r ^ 2 * f vmin := mul_comm _ _
        _ ≤ r ^ 2 * ((r⁻¹) ^ 2 * euclidNormSq (fdemLaplacianVec n N S)) := hmul
        _ = euclidNormSq (fdemLaplacianVec n N S) := by
          rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hr2_ne, one_mul]

end LaplacianOperator

/-! ### Section 3: `\ell_q^q` functional and `lemma:bound` -/

section RpowSumAndBound

/-- Sum of `q`-th powers of absolute values `‖x‖_q^q = ∑ i, |x i| ^ q`. -/
def rpowSum {ι : Type*} [Fintype ι] (q : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, |x i| ^ q

/-- Definitional unfolding of `rpowSum`. -/
theorem rpowSum_def {ι : Type*} [Fintype ι] (q : ℝ) (x : ι → ℝ) :
    rpowSum q x = ∑ i, |x i| ^ q := rfl

/-- Nonnegativity of `rpowSum q x` for every `q : ℝ`. -/
theorem rpowSum_nonneg {ι : Type*} [Fintype ι] (q : ℝ) (x : ι → ℝ) : 0 ≤ rpowSum q x := by
  rw [rpowSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- Value of `rpowSum q 0` when `q ≠ 0` (guarding against `0 ^ 0 = 1`). -/
theorem rpowSum_zero_of_ne_zero {ι : Type*} [Fintype ι] {q : ℝ} (hq : q ≠ 0) :
    rpowSum q (0 : ι → ℝ) = 0 := by
  simp [rpowSum_def, Real.zero_rpow hq]

/-- `rpowSum q x = 0` iff `x = 0` for `0 < q`. -/
theorem rpowSum_eq_zero_iff {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q) {x : ι → ℝ} :
    rpowSum q x = 0 ↔ x = 0 := by
  rw [rpowSum_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q]
  simp [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), hq.ne', funext_iff]

/-- At `q = 2`, `rpowSum 2 x` coincides with `euclidNormSq x`. -/
theorem rpowSum_two {ι : Type*} [Fintype ι] (x : ι → ℝ) : rpowSum 2 x = euclidNormSq x := by
  simp [rpowSum_def, euclidNormSq_def, sq_abs]

/-- Continuity of `x ↦ rpowSum q x` whenever `0 ≤ q`. -/
@[fun_prop]
theorem continuous_rpowSum {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 ≤ q) :
    Continuous (rpowSum q : (ι → ℝ) → ℝ) := by
  have hrew : (rpowSum q : (ι → ℝ) → ℝ) = fun x ↦ ∑ i, |x i| ^ q := by
    ext x; rw [rpowSum_def]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr hq

private lemma euclidNormSq_le_of_rpowSum_le {ι : Type*} [Fintype ι] {q c : ℝ} (hq : 0 < q)
    {x : ι → ℝ} (hx : rpowSum q x ≤ c) :
    euclidNormSq x ≤ (Fintype.card ι : ℝ) * (c ^ (1 / q)) ^ 2 := by
  rw [euclidNormSq_def]
  have hterm : ∀ i : ι, x i ^ 2 ≤ (c ^ (1 / q)) ^ 2 := by
    intro i
    have hle_sum : |x i| ^ q ≤ rpowSum q x :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) q) (Finset.mem_univ i)
    have hle_c : |x i| ^ q ≤ c := hle_sum.trans hx
    have hpow : (|x i| ^ q) ^ (1 / q) ≤ c ^ (1 / q) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) hle_c (by positivity)
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hpow 2
  calc ∑ i : ι, x i ^ 2 ≤ ∑ _ : ι, (c ^ (1 / q)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card ι : ℝ) * (c ^ (1 / q)) ^ 2 := by simp

/-- Divergence transfer: if `euclidNormSq (f a) → ∞`, then `rpowSum q (f a) → ∞` for `0 < q`. -/
theorem tendsto_rpowSum_atTop_of_tendsto_euclidNormSq {ι α : Type*} [Fintype ι] {l : Filter α}
    {q : ℝ} (hq : 0 < q) {f : α → ι → ℝ}
    (hf : Tendsto (fun a ↦ euclidNormSq (f a)) l atTop) :
    Tendsto (fun a ↦ rpowSum q (f a)) l atTop := by
  rw [tendsto_atTop] at hf ⊢
  intro b
  set c : ℝ := max b 0
  set M : ℝ := (Fintype.card ι : ℝ) * (c ^ (1 / q)) ^ 2 + 1
  filter_upwards [hf M] with a ha
  by_contra hlt
  push Not at hlt
  have hle : rpowSum q (f a) ≤ c := hlt.le.trans (le_max_left b 0)
  have hbound := euclidNormSq_le_of_rpowSum_le hq hle
  linarith

/-- Uniform `ℓ₂²` boundedness from uniform `ℓ_q^q` boundedness (`0 < q`). -/
theorem euclidNormSq_bdd_of_rpowSum_bdd {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    {c : ℝ} {x : ℕ → ι → ℝ} (hx : ∀ j, rpowSum q (x j) ≤ c) :
    ∃ M ≥ 0, ∀ j, euclidNormSq (x j) ≤ M := by
  refine ⟨(Fintype.card ι : ℝ) * ((max c 0) ^ (1 / q)) ^ 2, by positivity, fun j ↦ ?_⟩
  exact euclidNormSq_le_of_rpowSum_le hq ((hx j).trans (le_max_left c 0))

end RpowSumAndBound

/-! ### Section 4: Variational objective and existence of global minimizers -/

section ObjectiveAndExistence

/-- Real-valued regularized nonlinear least-squares energy
`J_0(Σ) = (1 / 2) ‖\mathbf{M}(Σ) - \mathbf{B}^δ‖_F² + (γ / q) ‖\mathbf{D}(Σ)‖_q^q`. -/
def fdemNoisyEnergy (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N S)

/-- Definitional unfolding of `fdemNoisyEnergy`. -/
theorem fdemNoisyEnergy_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemNoisyEnergy cfg N Bδ γ q S =
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
        (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N S) := rfl

/-- Nonnegativity of `fdemNoisyEnergy` for `0 ≤ γ` and `0 < q`. -/
theorem fdemNoisyEnergy_nonneg (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 < q)
    (S : Matrix (Fin cfg.n) (Fin N) ℝ) : 0 ≤ fdemNoisyEnergy cfg N Bδ γ q S := by
  rw [fdemNoisyEnergy_def]
  exact add_nonneg (mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _))
    (mul_nonneg (div_nonneg hγ hq.le) (rpowSum_nonneg _ _))

/-- Continuity of `fdemNoisyEnergy` whenever `0 ≤ q`. -/
@[fun_prop]
theorem continuous_fdemNoisyEnergy (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fdemNoisyEnergy cfg N Bδ γ q) := by
  have hrew : fdemNoisyEnergy cfg N Bδ γ q = fun S ↦
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
        (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N S) := by
    ext S; rw [fdemNoisyEnergy_def]
  rw [hrew]
  refine Continuous.add ?_ ?_
  · exact continuous_const.mul (continuous_complexFrobeniusNormSq.comp
      ((continuous_fdemDataMat cfg N).sub continuous_const))
  · exact continuous_const.mul ((continuous_rpowSum hq).comp (continuous_fdemLaplacianVec cfg.n N))

/-- Extended-real constrained variational functional `\mathcal{J}(Σ)`:
`(1 / 2) ‖\mathbf{M}(Σ) - \mathbf{B}^δ‖_F² + (γ / q) ‖\mathbf{D}(Σ)‖_q^q + ι₀(Σ)`. -/
def fdemNoisyObj (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) : EReal :=
  (fdemNoisyEnergy cfg N Bδ γ q S : EReal) + indicatorEReal (nonnegMatCone cfg.n N) S

/-- Definitional unfolding of `fdemNoisyObj`. -/
theorem fdemNoisyObj_def (cfg : FDEMDevice) (N : ℕ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ)
    (γ q : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemNoisyObj cfg N Bδ γ q S =
      (fdemNoisyEnergy cfg N Bδ γ q S : EReal) + indicatorEReal (nonnegMatCone cfg.n N) S := rfl

/-- Evaluation of `fdemNoisyObj` inside `nonnegMatCone`. -/
@[simp]
theorem fdemNoisyObj_of_mem {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q : ℝ} {S : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS : S ∈ nonnegMatCone cfg.n N) :
    fdemNoisyObj cfg N Bδ γ q S = (fdemNoisyEnergy cfg N Bδ γ q S : EReal) := by
  rw [fdemNoisyObj_def, indicatorEReal_of_mem hS, add_zero]

/-- Evaluation of `fdemNoisyObj` outside `nonnegMatCone`. -/
@[simp]
theorem fdemNoisyObj_of_notMem {cfg : FDEMDevice} {N : ℕ}
    {Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ} {γ q : ℝ} {S : Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS : S ∉ nonnegMatCone cfg.n N) :
    fdemNoisyObj cfg N Bδ γ q S = ⊤ := by
  rw [fdemNoisyObj_def, indicatorEReal_of_notMem hS, EReal.coe_add_top]

/-- Nonnegativity of `fdemNoisyObj` for `0 ≤ γ` and `0 < q`. -/
theorem fdemNoisyObj_nonneg (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 < q)
    (S : Matrix (Fin cfg.n) (Fin N) ℝ) : 0 ≤ fdemNoisyObj cfg N Bδ γ q S := by
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · rw [fdemNoisyObj_of_mem hS]
    exact EReal.coe_nonneg.mpr (fdemNoisyEnergy_nonneg cfg N Bδ hγ hq S)
  · rw [fdemNoisyObj_of_notMem hS]
    exact le_top

/-- Finiteness characterization:
`fdemNoisyObj cfg N Bδ γ q S < ⊤` iff `S ∈ nonnegMatCone cfg.n N`. -/
theorem fdemNoisyObj_lt_top_iff (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ q : ℝ) (S : Matrix (Fin cfg.n) (Fin N) ℝ) :
    fdemNoisyObj cfg N Bδ γ q S < ⊤ ↔ S ∈ nonnegMatCone cfg.n N := by
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · simp [hS, EReal.coe_lt_top]
  · simp [hS]

/-- Lower semicontinuity of `fdemNoisyObj` whenever `0 ≤ q`. -/
theorem lowerSemicontinuous_fdemNoisyObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    LowerSemicontinuous (fdemNoisyObj cfg N Bδ γ q) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  cases y using EReal.rec with
  | bot =>
    have hempty : fdemNoisyObj cfg N Bδ γ q ⁻¹' Iic ⊥ = ∅ := by
      ext S
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      by_cases hS : S ∈ nonnegMatCone cfg.n N
      · simp [hS, EReal.coe_ne_bot]
      · simp [hS]
    rw [hempty]
    exact isClosed_empty
  | top =>
    have huniv : fdemNoisyObj cfg N Bδ γ q ⁻¹' Iic ⊤ = Set.univ := by
      ext S; simp
    rw [huniv]
    exact isClosed_univ
  | coe r =>
    have hpre : fdemNoisyObj cfg N Bδ γ q ⁻¹' Iic (r : EReal) =
        nonnegMatCone cfg.n N ∩ {S | fdemNoisyEnergy cfg N Bδ γ q S ≤ r} := by
      ext S
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hS : S ∈ nonnegMatCone cfg.n N
      · simp [hS, EReal.coe_le_coe_iff]
      · simp [hS]
    rw [hpre]
    exact (isClosed_nonnegMatCone cfg.n N).inter
      (isClosed_le (continuous_fdemNoisyEnergy cfg N Bδ γ hq) continuous_const)

private lemma isCompact_of_isClosed_frobeniusNormSq_le {n N : ℕ}
    {K : Set (Matrix (Fin n) (Fin N) ℝ)} (hK : IsClosed K) {C : ℝ}
    (hC : ∀ S ∈ K, frobeniusNormSq S ≤ C) : IsCompact K := by
  let B : Set (Matrix (Fin n) (Fin N) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-Real.sqrt C) (Real.sqrt C)
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hB_compact.of_isClosed_subset hK fun S hS i _ j _ ↦ ?_
  have hsq : S i j ^ 2 ≤ C := (entry_sq_le_frobeniusNormSq S i j).trans (hC S hS)
  have hle : |S i j| ≤ Real.sqrt C := (Real.abs_le_sqrt hsq)
  exact abs_le.mp hle

/-- Uniform Frobenius norm bound on sublevel sets of `fdemNoisyEnergy` for `0 < γ` and `0 < q`. -/
theorem frobeniusNormSq_le_of_fdemNoisyEnergy_le (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q) (M : ℝ) :
    ∃ C ≥ 0, ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
      fdemNoisyEnergy cfg N Bδ γ q S ≤ M → frobeniusNormSq S ≤ C := by
  obtain ⟨c, hc_pos, hcoer⟩ := exists_coercive_const_fdemLaplacianVec cfg.n N
  set M₀ : ℝ := max (q / γ * M) 0
  set K : ℝ := (Fintype.card (Fin N × Fin cfg.n) : ℝ) * (M₀ ^ (1 / q)) ^ 2
  refine ⟨K / c, div_nonneg (by positivity) hc_pos.le, fun S hS ↦ ?_⟩
  rw [fdemNoisyEnergy_def] at hS
  have hdata_nn : 0 ≤ (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) :=
    mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _)
  have hrpow_le : (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N S) ≤ M := by linarith
  have hγq_pos : 0 < γ / q := div_pos hγ hq
  have hrpow_le' : rpowSum q (fdemLaplacianVec cfg.n N S) ≤ q / γ * M := by
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (inv_pos.mpr hγq_pos).le
    have heq1 : (γ / q)⁻¹ * ((γ / q) * rpowSum q (fdemLaplacianVec cfg.n N S)) =
        rpowSum q (fdemLaplacianVec cfg.n N S) := by field_simp [hγ.ne', hq.ne']
    have heq2 : (γ / q)⁻¹ * M = q / γ * M := by field_simp [hγ.ne', hq.ne']
    rwa [heq1, heq2] at hmul
  have heuc_le : euclidNormSq (fdemLaplacianVec cfg.n N S) ≤ K :=
    euclidNormSq_le_of_rpowSum_le hq (hrpow_le'.trans (le_max_left _ 0))
  exact (le_div_iff₀' hc_pos).mpr ((hcoer S).trans heuc_le)

/-- Coercivity of `fdemNoisyEnergy`: if `‖S a‖_F² → ∞`, then `fdemNoisyEnergy ... (S a) → ∞`. -/
theorem fdemNoisyEnergy_coercive (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    {α : Type*} {l : Filter α} {S : α → Matrix (Fin cfg.n) (Fin N) ℝ}
    (hS : Tendsto (fun a ↦ frobeniusNormSq (S a)) l atTop) :
    Tendsto (fun a ↦ fdemNoisyEnergy cfg N Bδ γ q (S a)) l atTop := by
  rw [tendsto_atTop] at hS ⊢
  intro M
  obtain ⟨C, _, hC⟩ := frobeniusNormSq_le_of_fdemNoisyEnergy_le cfg N Bδ hγ hq M
  filter_upwards [hS (C + 1)] with a ha
  by_contra hlt
  push Not at hlt
  have hle := hC (S a) hlt.le
  linarith

/-- Global existence of a nonnegative minimizer for `fdemNoisyObj` whenever `0 < γ` and `0 < q`. -/
theorem exists_isMin_fdemNoisyObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {γ q : ℝ} (hγ : 0 < γ) (hq : 0 < q) :
    ∃ Sstar ∈ nonnegMatCone cfg.n N, ∀ S,
      fdemNoisyObj cfg N Bδ γ q Sstar ≤ fdemNoisyObj cfg N Bδ γ q S := by
  let M : ℝ := fdemNoisyEnergy cfg N Bδ γ q 0
  let K : Set (Matrix (Fin cfg.n) (Fin N) ℝ) :=
    nonnegMatCone cfg.n N ∩ {S | fdemNoisyEnergy cfg N Bδ γ q S ≤ M}
  have h0_mem : (0 : Matrix (Fin cfg.n) (Fin N) ℝ) ∈ K :=
    ⟨zero_mem_nonnegMatCone cfg.n N, show fdemNoisyEnergy cfg N Bδ γ q 0 ≤ M from le_rfl⟩
  have hK_closed : IsClosed K :=
    (isClosed_nonnegMatCone cfg.n N).inter
      (isClosed_le (continuous_fdemNoisyEnergy cfg N Bδ γ hq.le) continuous_const)
  obtain ⟨C, _, hC⟩ := frobeniusNormSq_le_of_fdemNoisyEnergy_le cfg N Bδ hγ hq M
  have hK_compact : IsCompact K :=
    isCompact_of_isClosed_frobeniusNormSq_le hK_closed fun S hS ↦ hC S hS.2
  obtain ⟨Sstar, hSstar_mem, hSstar_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_mem⟩
    (continuous_fdemNoisyEnergy cfg N Bδ γ hq.le).continuousOn
  refine ⟨Sstar, hSstar_mem.1, fun S ↦ ?_⟩
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · rw [fdemNoisyObj_of_mem hSstar_mem.1, fdemNoisyObj_of_mem hS, EReal.coe_le_coe_iff]
    by_cases hSM : fdemNoisyEnergy cfg N Bδ γ q S ≤ M
    · exact hSstar_min ⟨hS, hSM⟩
    · push Not at hSM
      exact (hSstar_min h0_mem).trans hSM.le
  · rw [fdemNoisyObj_of_notMem hS]
    exact le_top

end ObjectiveAndExistence

/-! ### Section 5: Main regularization theorem and joint witness -/

section RegularizationTheorem

/-- Existence of a minimum-`ℓ_q^q`-Laplacian feasible nonnegative conductivity profile
satisfying `fdemDataMat cfg Sdag = B` whenever the feasible set is nonempty (`0 < q`). -/
theorem exists_feasible_min_rpowSum (cfg : FDEMDevice) (N : ℕ)
    (B : Matrix (MeasIdx cfg) (Fin N) ℂ) {q : ℝ} (hq : 0 < q)
    (hfeas : ∃ S₀ ∈ nonnegMatCone cfg.n N, fdemDataMat cfg S₀ = B) :
    ∃ Sdag ∈ nonnegMatCone cfg.n N, fdemDataMat cfg Sdag = B ∧
      ∀ S ∈ nonnegMatCone cfg.n N, fdemDataMat cfg S = B →
        rpowSum q (fdemLaplacianVec cfg.n N Sdag) ≤ rpowSum q (fdemLaplacianVec cfg.n N S) := by
  obtain ⟨S₀, hS₀_cone, hS₀_eq⟩ := hfeas
  let M : ℝ := rpowSum q (fdemLaplacianVec cfg.n N S₀)
  let K : Set (Matrix (Fin cfg.n) (Fin N) ℝ) :=
    nonnegMatCone cfg.n N ∩ {S | fdemDataMat cfg S = B} ∩
      {S | rpowSum q (fdemLaplacianVec cfg.n N S) ≤ M}
  have hS₀_mem : S₀ ∈ K :=
    ⟨⟨hS₀_cone, hS₀_eq⟩, show rpowSum q (fdemLaplacianVec cfg.n N S₀) ≤ M from le_rfl⟩
  have hobj_cont : Continuous (fun S : Matrix (Fin cfg.n) (Fin N) ℝ ↦
      rpowSum q (fdemLaplacianVec cfg.n N S)) :=
    (continuous_rpowSum hq.le).comp (continuous_fdemLaplacianVec cfg.n N)
  have hK_closed : IsClosed K :=
    ((isClosed_nonnegMatCone cfg.n N).inter
      (isClosed_eq (continuous_fdemDataMat cfg N) continuous_const)).inter
      (isClosed_le hobj_cont continuous_const)
  obtain ⟨c, hc_pos, hcoer⟩ := exists_coercive_const_fdemLaplacianVec cfg.n N
  let C : ℝ := ((Fintype.card (Fin N × Fin cfg.n) : ℝ) * (M ^ (1 / q)) ^ 2) / c
  have hK_compact : IsCompact K := by
    refine isCompact_of_isClosed_frobeniusNormSq_le hK_closed (C := C) fun S hS ↦ ?_
    have heuc := euclidNormSq_le_of_rpowSum_le hq hS.2
    exact (le_div_iff₀' hc_pos).mpr ((hcoer S).trans heuc)
  obtain ⟨Sdag, hSdag_mem, hSdag_min⟩ := hK_compact.exists_isMinOn ⟨S₀, hS₀_mem⟩
    hobj_cont.continuousOn
  refine ⟨Sdag, hSdag_mem.1.1, hSdag_mem.1.2, fun S hS_cone hS_eq ↦ ?_⟩
  by_cases hSM : rpowSum q (fdemLaplacianVec cfg.n N S) ≤ M
  · exact hSdag_min ⟨⟨hS_cone, hS_eq⟩, hSM⟩
  · push Not at hSM
    exact (hSdag_min hS₀_mem).trans hSM.le

/-- **Main Regularization Convergence Theorem**: for any `q > 0`, noisy measurements
`‖B - B^{δ_j}‖_F ≤ δ_j → 0`, and parameter schedule `0 < γ_j → 0` with `δ_j² / γ_j → 0`,
any sequence `Sseq j` of global minimizers of `fdemNoisyObj cfg N (Bseq j) (γ j) q` admits a
convergent subsequence converging to a constrained minimum-`ℓ_q^q`-Laplacian solution
`Sstar ∈ nonnegMatCone cfg.n N` with `fdemDataMat cfg Sstar = B`, provided the feasible set is
nonempty. -/
theorem exists_subseq_tendsto_isMin_fdemNoisyObj
    (cfg : FDEMDevice) (N : ℕ) (B : Matrix (MeasIdx cfg) (Fin N) ℂ) {q : ℝ} (hq : 0 < q)
    (Bseq : ℕ → Matrix (MeasIdx cfg) (Fin N) ℂ) (δ γ : ℕ → ℝ)
    (hnoise : ∀ j, Real.sqrt (complexFrobeniusNormSq (B - Bseq j)) ≤ δ j)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hγ_pos : ∀ j, 0 < γ j)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hδγ : Tendsto (fun j ↦ δ j ^ 2 / γ j) atTop (𝓝 0))
    (Sseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ)
    (hmin : ∀ j S,
      fdemNoisyObj cfg N (Bseq j) (γ j) q (Sseq j) ≤
        fdemNoisyObj cfg N (Bseq j) (γ j) q S)
    (hfeas : ∃ S₀ ∈ nonnegMatCone cfg.n N, fdemDataMat cfg S₀ = B) :
    ∃ (φ : ℕ → ℕ) (Sstar : Matrix (Fin cfg.n) (Fin N) ℝ),
      StrictMono φ ∧ Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) ∧
      Sstar ∈ nonnegMatCone cfg.n N ∧ fdemDataMat cfg Sstar = B ∧
      ∀ S ∈ nonnegMatCone cfg.n N, fdemDataMat cfg S = B →
        rpowSum q (fdemLaplacianVec cfg.n N Sstar) ≤
          rpowSum q (fdemLaplacianVec cfg.n N S) := by
  obtain ⟨Sdag, hSdag_cone, hSdag_eq, hSdag_min⟩ :=
    exists_feasible_min_rpowSum cfg N B hq hfeas
  let Rdag : ℝ := rpowSum q (fdemLaplacianVec cfg.n N Sdag)
  have hSseq_cone : ∀ j, Sseq j ∈ nonnegMatCone cfg.n N := fun j ↦ by
    have hlt : fdemNoisyObj cfg N (Bseq j) (γ j) q (Sseq j) < ⊤ :=
      lt_of_le_of_lt (hmin j Sdag)
        ((fdemNoisyObj_lt_top_iff cfg N (Bseq j) (γ j) q Sdag).mpr hSdag_cone)
    exact (fdemNoisyObj_lt_top_iff cfg N (Bseq j) (γ j) q (Sseq j)).mp hlt
  have hnoise_sq : ∀ j, complexFrobeniusNormSq (B - Bseq j) ≤ δ j ^ 2 := fun j ↦ by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hnoise j) 2
    rwa [Real.sq_sqrt (complexFrobeniusNormSq_nonneg _)] at hsq
  have henergy_le : ∀ j,
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq j) - Bseq j) +
        (γ j / q) * rpowSum q (fdemLaplacianVec cfg.n N (Sseq j)) ≤
      (1 / 2 : ℝ) * δ j ^ 2 + (γ j / q) * Rdag := fun j ↦ by
    have hle := hmin j Sdag
    rw [fdemNoisyObj_of_mem (hSseq_cone j), fdemNoisyObj_of_mem hSdag_cone,
      EReal.coe_le_coe_iff, fdemNoisyEnergy_def, fdemNoisyEnergy_def, hSdag_eq] at hle
    have h1 := hnoise_sq j
    linarith
  have hrpow_le : ∀ j,
      rpowSum q (fdemLaplacianVec cfg.n N (Sseq j)) ≤ (q / 2) * (δ j ^ 2 / γ j) + Rdag :=
    fun j ↦ by
      have hdata_nn :
          0 ≤ (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq j) - Bseq j) :=
        mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _)
      have hγq_le : (γ j / q) * rpowSum q (fdemLaplacianVec cfg.n N (Sseq j)) ≤
          (1 / 2 : ℝ) * δ j ^ 2 + (γ j / q) * Rdag := by linarith [henergy_le j]
      have hmul := mul_le_mul_of_nonneg_left hγq_le (div_pos hq (hγ_pos j)).le
      have heq1 : (q / γ j) * ((γ j / q) * rpowSum q (fdemLaplacianVec cfg.n N (Sseq j))) =
          rpowSum q (fdemLaplacianVec cfg.n N (Sseq j)) := by
        field_simp [(hγ_pos j).ne', hq.ne']
      have heq2 : (q / γ j) * ((1 / 2 : ℝ) * δ j ^ 2 + (γ j / q) * Rdag) =
          (q / 2) * (δ j ^ 2 / γ j) + Rdag := by
        field_simp [(hγ_pos j).ne', hq.ne']
      rwa [heq1, heq2] at hmul
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_range_of_tendsto _ hδγ).exists_norm_le
  have hrpow_bdd : ∀ j, rpowSum q (fdemLaplacianVec cfg.n N (Sseq j)) ≤ (q / 2) * M₀ + Rdag :=
    fun j ↦ (hrpow_le j).trans (by
      have hle : δ j ^ 2 / γ j ≤ M₀ := (le_abs_self _).trans (hM₀ (δ j ^ 2 / γ j) ⟨j, rfl⟩)
      have hq2_nn : 0 ≤ q / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hle hq2_nn])
  obtain ⟨M₁, _, hM₁⟩ := euclidNormSq_bdd_of_rpowSum_bdd hq hrpow_bdd
  obtain ⟨c, hc_pos, hcoer⟩ := exists_coercive_const_fdemLaplacianVec cfg.n N
  let C : ℝ := M₁ / c
  let K : Set (Fin cfg.n → Fin N → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-Real.sqrt C) (Real.sqrt C)
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSseq_mem : ∀ j, (Sseq j : Fin cfg.n → Fin N → ℝ) ∈ K := fun j i _ l _ ↦ by
    have hfrob : frobeniusNormSq (Sseq j) ≤ C :=
      (le_div_iff₀' hc_pos).mpr ((hcoer (Sseq j)).trans (hM₁ j))
    exact abs_le.mp (Real.abs_le_sqrt ((entry_sq_le_frobeniusNormSq (Sseq j) i l).trans hfrob))
  obtain ⟨Sstar_pi, _, φ, hφ_mono, hφ_tendsto_pi⟩ := hK_compact.tendsto_subseq hSseq_mem
  let Sstar : Matrix (Fin cfg.n) (Fin N) ℝ := Matrix.of Sstar_pi
  have hφ_tendsto : Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) := hφ_tendsto_pi
  have hSstar_cone : Sstar ∈ nonnegMatCone cfg.n N :=
    (isClosed_nonnegMatCone cfg.n N).mem_of_tendsto hφ_tendsto
      (Eventually.of_forall fun k ↦ hSseq_cone (φ k))
  have hSstar_eq : fdemDataMat cfg Sstar = B := by
    have hdata_sq_le : ∀ k,
        complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k)) ≤
          δ (φ k) ^ 2 + (2 * γ (φ k) / q) * Rdag := fun k ↦ by
      have hrpow_nn : 0 ≤ (γ (φ k) / q) * rpowSum q (fdemLaplacianVec cfg.n N (Sseq (φ k))) :=
        mul_nonneg (div_nonneg (hγ_pos (φ k)).le hq.le) (rpowSum_nonneg _ _)
      have h1 : (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k)) ≤
          (1 / 2 : ℝ) * δ (φ k) ^ 2 + (γ (φ k) / q) * Rdag := by
        linarith [henergy_le (φ k)]
      nlinarith [show (2 : ℝ) * ((γ (φ k) / q) * Rdag) = (2 * γ (φ k) / q) * Rdag by ring]
    have hbound_tendsto :
        Tendsto (fun k ↦ δ (φ k) ^ 2 + (2 * γ (φ k) / q) * Rdag) atTop (𝓝 0) := by
      have hδφ := hδ.comp hφ_mono.tendsto_atTop
      have hγφ := hγ.comp hφ_mono.tendsto_atTop
      have h0 : Tendsto (fun k ↦ δ (φ k) ^ 2 + (2 * γ (φ k) / q) * Rdag) atTop
          (𝓝 (0 ^ 2 + (2 * 0 / q) * Rdag)) :=
        (hδφ.pow 2).add (((tendsto_const_nhds.mul hγφ).div_const q).mul_const Rdag)
      simpa using h0
    have hdata_sq_tendsto :
        Tendsto (fun k ↦ complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k)))
          atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
        (fun k ↦ complexFrobeniusNormSq_nonneg _) hdata_sq_le
    have hdata_sqrt_tendsto :
        Tendsto
          (fun k ↦ Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k))))
          atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hdata_sq_tendsto
    have hnoise_tendsto :
        Tendsto (fun k ↦ Real.sqrt (complexFrobeniusNormSq (B - Bseq (φ k)))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hδ.comp hφ_mono.tendsto_atTop)
        (fun k ↦ Real.sqrt_nonneg _) (fun k ↦ hnoise (φ k))
    have htri : ∀ k,
        Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - B)) ≤
          Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k))) +
            Real.sqrt (complexFrobeniusNormSq (B - Bseq (φ k))) := fun k ↦ by
      have hrew : fdemDataMat cfg (Sseq (φ k)) - B =
          (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k)) - (B - Bseq (φ k)) := by abel
      rw [hrew]
      exact sqrt_complexFrobeniusNormSq_sub_le _ _
    have hlim_seq :
        Tendsto (fun k ↦ Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - B)))
          atTop (𝓝 (Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg Sstar - B)))) :=
      (Real.continuous_sqrt.comp (continuous_complexFrobeniusNormSq.comp
        ((continuous_fdemDataMat cfg N).sub continuous_const))).continuousAt.tendsto.comp
        hφ_tendsto
    have hsum_tendsto :
        Tendsto (fun k ↦
          Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg (Sseq (φ k)) - Bseq (φ k))) +
            Real.sqrt (complexFrobeniusNormSq (B - Bseq (φ k)))) atTop (𝓝 0) := by
      simpa using hdata_sqrt_tendsto.add hnoise_tendsto
    have hle0 : Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg Sstar - B)) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_seq hsum_tendsto (Eventually.of_forall htri)
    have hsq0 : complexFrobeniusNormSq (fdemDataMat cfg Sstar - B) = 0 := by
      have hsqrt0 : Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg Sstar - B)) = 0 :=
        le_antisymm hle0 (Real.sqrt_nonneg _)
      have hsq := congrArg (· ^ 2) hsqrt0
      rwa [Real.sq_sqrt (complexFrobeniusNormSq_nonneg _), zero_pow two_ne_zero] at hsq
    exact sub_eq_zero.mp (complexFrobeniusNormSq_eq_zero_iff.mp hsq0)
  have hSstar_opt : rpowSum q (fdemLaplacianVec cfg.n N Sstar) ≤ Rdag := by
    have hrpow_tendsto :
        Tendsto (fun k ↦ rpowSum q (fdemLaplacianVec cfg.n N (Sseq (φ k))))
          atTop (𝓝 (rpowSum q (fdemLaplacianVec cfg.n N Sstar))) :=
      ((continuous_rpowSum hq.le).comp
        (continuous_fdemLaplacianVec cfg.n N)).continuousAt.tendsto.comp hφ_tendsto
    have hrhs_tendsto :
        Tendsto (fun k ↦ (q / 2) * (δ (φ k) ^ 2 / γ (φ k)) + Rdag) atTop (𝓝 Rdag) := by
      have h0 := ((tendsto_const_nhds (x := q / 2)).mul (hδγ.comp hφ_mono.tendsto_atTop)).add
        (tendsto_const_nhds (x := Rdag))
      simpa using h0
    exact le_of_tendsto_of_tendsto hrpow_tendsto hrhs_tendsto
      (Eventually.of_forall fun k ↦ hrpow_le (φ k))
  exact ⟨φ, Sstar, hφ_mono, hφ_tendsto, hSstar_cone, hSstar_eq,
    fun S hS_cone hS_eq ↦ hSstar_opt.trans (hSdag_min S hS_cone hS_eq)⟩

/-- Joint intended-domain non-vacuity witness for `exists_subseq_tendsto_isMin_fdemNoisyObj`:
a genuine `2 × 2` physical `FDEMDevice` (`n = 2`, `μ₀ = vacuumPermeability`), nonzero ground-truth
conductivity matrix `S_true`, genuinely noisy observations `Bseq j ≠ B` with `δ j = (j + 1)⁻²`
and `γ j = (j + 1)⁻¹` (`q = 1`), and variational minimizers `Sseq j` whose convergent subsequence
recovers a constrained minimum-TV solution. -/
theorem exists_reg_convergence_witness :
    ∃ (cfg : FDEMDevice) (B : Matrix (MeasIdx cfg) (Fin 2) ℂ)
      (Bseq : ℕ → Matrix (MeasIdx cfg) (Fin 2) ℂ) (δ γ : ℕ → ℝ)
      (Sseq : ℕ → Matrix (Fin cfg.n) (Fin 2) ℝ)
      (φ : ℕ → ℕ) (Sstar : Matrix (Fin cfg.n) (Fin 2) ℝ),
      cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      (∃ S_true ∈ nonnegMatCone cfg.n 2, S_true ≠ 0 ∧ B = fdemDataMat cfg S_true) ∧
      (∀ j, Bseq j ≠ B) ∧
      (∀ j, Real.sqrt (complexFrobeniusNormSq (B - Bseq j)) ≤ δ j) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ j, 0 < γ j) ∧ Tendsto γ atTop (𝓝 0) ∧
      Tendsto (fun j ↦ δ j ^ 2 / γ j) atTop (𝓝 0) ∧
      (∀ j S,
        fdemNoisyObj cfg 2 (Bseq j) (γ j) 1 (Sseq j) ≤
          fdemNoisyObj cfg 2 (Bseq j) (γ j) 1 S) ∧
      StrictMono φ ∧ Tendsto (Sseq ∘ φ) atTop (𝓝 Sstar) ∧
      Sstar ∈ nonnegMatCone cfg.n 2 ∧ fdemDataMat cfg Sstar = B ∧
      ∀ S ∈ nonnegMatCone cfg.n 2, fdemDataMat cfg S = B →
        rpowSum 1 (fdemLaplacianVec cfg.n 2 Sstar) ≤
          rpowSum 1 (fdemLaplacianVec cfg.n 2 S) := by
  let cfg : FDEMDevice :=
    { n := 2
      hn := by norm_num
      mρ := 1
      mh := 1
      mω := 1
      d := fun _ ↦ 1
      hd := fun _ ↦ zero_lt_one
      μ₀ := vacuumPermeability
      hμ₀ := vacuumPermeability_pos
      ρ := fun _ ↦ 1
      hρ := fun _ ↦ zero_lt_one
      h := fun _ ↦ 1
      hh := fun _ ↦ zero_lt_one
      ω := fun _ ↦ 1
      hω := fun _ ↦ zero_lt_one }
  let S_true : Matrix (Fin cfg.n) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ ((2 * i.1 + j.1 + 1 : ℕ) : ℝ)
  have hS_true_cone : S_true ∈ nonnegMatCone cfg.n 2 := fun i j ↦ by
    dsimp [S_true]; positivity
  have hS_true_ne : S_true ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : Matrix (Fin cfg.n) (Fin 2) ℝ ↦ M ⟨0, by norm_num⟩ 0) h0
    simp [S_true] at hval
  let B : Matrix (MeasIdx cfg) (Fin 2) ℂ := fdemDataMat cfg S_true
  let δ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) ^ 2
  let γ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  let p₀ : MeasIdx cfg := (0, 0, 0, 0)
  let Bseq : ℕ → Matrix (MeasIdx cfg) (Fin 2) ℂ :=
    fun j ↦ B + Matrix.of fun p k ↦ if p = p₀ ∧ k = 0 then (δ j : ℂ) else 0
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ by dsimp [δ]; positivity
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ by dsimp [γ]; positivity
  have hBseq_ne : ∀ j, Bseq j ≠ B := fun j h0 ↦ by
    have hval := congrArg (fun M : Matrix (MeasIdx cfg) (Fin 2) ℂ ↦ M p₀ 0) h0
    simp only [Bseq, Matrix.add_apply, Matrix.of_apply, and_self, ↓reduceIte,
      add_eq_left, Complex.ofReal_eq_zero] at hval
    exact (hδ_pos j).ne' hval
  have hnoise : ∀ j, Real.sqrt (complexFrobeniusNormSq (B - Bseq j)) ≤ δ j := fun j ↦ by
    have hsq : complexFrobeniusNormSq (B - Bseq j) = δ j ^ 2 := by
      rw [complexFrobeniusNormSq_def]
      have hsub : ∀ p k, (B - Bseq j) p k = if p = p₀ ∧ k = 0 then -(δ j : ℂ) else 0 := by
        intro p k
        simp only [Bseq, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
        split_ifs <;> ring
      simp_rw [hsub]
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single (0 : Fin 2)]
        · simp [Complex.normSq_ofReal, sq]
        · intro k _ hk; simp [hk]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro p _ hp
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hp]
      · intro hp; exact (hp (Finset.mem_univ _)).elim
    rw [hsq, Real.sqrt_sq (hδ_pos j).le]
  have hnat_add_one : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hγ : Tendsto γ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat_add_one
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hrew : δ = fun j ↦ γ j ^ 2 := by ext j; dsimp [δ, γ]; field_simp
    rw [hrew]
    simpa using hγ.pow 2
  have hδγ : Tendsto (fun j ↦ δ j ^ 2 / γ j) atTop (𝓝 0) := by
    have hrew : (fun j ↦ δ j ^ 2 / γ j) = fun j ↦ γ j ^ 3 := by
      ext j
      dsimp [δ, γ]
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hrew]
    simpa using hγ.pow 3
  choose Sseq _ hmin using fun j ↦ exists_isMin_fdemNoisyObj cfg 2 (Bseq j) (hγ_pos j) zero_lt_one
  obtain ⟨φ, Sstar, hφ_mono, hφ_tendsto, hSstar_cone, hSstar_eq, hSstar_opt⟩ :=
    exists_subseq_tendsto_isMin_fdemNoisyObj cfg 2 B zero_lt_one Bseq δ γ
      hnoise hδ hγ_pos hγ hδγ Sseq hmin ⟨S_true, hS_true_cone, rfl⟩
  exact ⟨cfg, B, Bseq, δ, γ, Sseq, φ, Sstar, rfl, rfl,
    ⟨S_true, hS_true_cone, hS_true_ne, rfl⟩, hBseq_ne, hnoise, hδ, hγ_pos, hγ, hδγ,
    hmin, hφ_mono, hφ_tendsto, hSstar_cone, hSstar_eq, hSstar_opt⟩

end RegularizationTheorem

end Papers.arxiv_2107_00384

end

end
