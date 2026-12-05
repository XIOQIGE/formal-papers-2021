module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Joel A. Tropp, Madeleine
   Udell, "Randomized Nyström Preconditioning", arXiv:2110.02820,
   https://arxiv.org/abs/2110.02820, DOI: https://doi.org/10.1137/21m1466244. Original paper
   copyright (c) 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Papers.arxiv_2110_02820.Defs

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basis-Free Nyström Preconditioner and Split-Preconditioned Operator

Basis-free formalization of the randomized Nyström preconditioner `nystromPrecond`, its factored
and inverse formulas, positive definiteness and Loewner bounds, spectral bounds for the
preconditioned surrogate `P⁻¹/² (Ahat + μ I) P⁻¹/²`, and split symmetric preconditioning
`symmPrecond` with Borel measurability and condition-number bridges.

## Main declarations

- **Ordered eigenvalue functional**: `Papers.arxiv_2110_02820.eigValOrZero`,
  `Papers.arxiv_2110_02820.eigValOrZero_def`, `Papers.arxiv_2110_02820.eigValOrZero_zero`,
  `Papers.arxiv_2110_02820.eigValOrZero_eq_zero_of_lt`,
  `Papers.arxiv_2110_02820.eigValOrZero_of_isHermitian`,
  `Papers.arxiv_2110_02820.eigValOrZero_eq_nthEig`,
  `Papers.arxiv_2110_02820.eigValOrZero_succ_eq_nthEig`,
  `Papers.arxiv_2110_02820.continuous_eigValOrZero`,
  `Papers.arxiv_2110_02820.measurable_eigValOrZero`,
  `Papers.arxiv_2110_02820.eigValOrZero_nonneg`,
  `Papers.arxiv_2110_02820.eigValOrZero_le_of_le`,
  `Papers.arxiv_2110_02820.eigValOrZero_antitone`,
  `Papers.arxiv_2110_02820.eigValOrZero_card_eq_minEigenvalue`.
- **Basis-free Nyström preconditioner and surrogate spectral bounds**:
  `Papers.arxiv_2110_02820.nystromPrecond`, `Papers.arxiv_2110_02820.nystromPrecond_def`,
  `Papers.arxiv_2110_02820.measurable_nystromPrecond`,
  `Papers.arxiv_2110_02820.nystromPrecond_eq_factored`,
  `Papers.arxiv_2110_02820.nystromPrecond_inv_eq_factored`,
  `Papers.arxiv_2110_02820.posDef_nystromPrecond`,
  `Papers.arxiv_2110_02820.one_le_nystromPrecond`,
  `Papers.arxiv_2110_02820.nystromPrecond_inv_le_one`,
  `Papers.arxiv_2110_02820.inv_sqrt_mul_add_mul_inv_sqrt_bounds`.
- **Split symmetric preconditioning and condition-number measurability**:
  `Papers.arxiv_2110_02820.symmPrecond`, `Papers.arxiv_2110_02820.symmPrecond_def`,
  `Papers.arxiv_2110_02820.symmPrecond_eq_pcgPrecondMatrix`,
  `Papers.arxiv_2110_02820.symmPrecond_eq_inv_sqrt_mul`,
  `Papers.arxiv_2110_02820.posDef_symmPrecond`,
  `Papers.arxiv_2110_02820.spectralCond_eq_l2CondNumber`,
  `Papers.arxiv_2110_02820.measurable_l2CondNumber`,
  `Papers.arxiv_2110_02820.measurable_symmPrecond`,
  `Papers.arxiv_2110_02820.measurable_l2CondNumber_symmPrecond`.

## Source correspondence

Adapted from `arXiv:2110.02820`:
- `` (`introduction.tex`) and `` (`NystromPCG.tex`):
  `Papers.arxiv_2110_02820.nystromPrecond`,
  `Papers.arxiv_2110_02820.nystromPrecond_eq_factored`,
  `Papers.arxiv_2110_02820.nystromPrecond_inv_eq_factored`,
  `Papers.arxiv_2110_02820.posDef_nystromPrecond`.
- Surrogate spectral sandwich supporting `` (`NystromPCG.tex`, `Appendix.tex`):
  `Papers.arxiv_2110_02820.one_le_nystromPrecond`,
  `Papers.arxiv_2110_02820.nystromPrecond_inv_le_one`,
  `Papers.arxiv_2110_02820.inv_sqrt_mul_add_mul_inv_sqrt_bounds`,
  `Papers.arxiv_2110_02820.symmPrecond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02820

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

/-! ### Private matrix and spectral helpers -/

section Helpers

private lemma isHermitian_symmPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_add_transpose_self M).smul (IsSelfAdjoint.all (1 / 2 : ℝ))

private lemma symmPart_eq_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (1 / 2 : ℝ) • (M + Mᵀ) = M := by
  have hMT : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [hMT, ← two_smul ℝ M, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

private lemma mem_unitaryGroup_of_transpose_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    {V : Matrix I I ℝ} (hV : Vᵀ * V = 1) : V ∈ Matrix.unitaryGroup I ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hV

private lemma mul_transpose_eq_one_of_transpose_mul {I : Type*} [Fintype I] [DecidableEq I]
    {V : Matrix I I ℝ} (hV : Vᵀ * V = 1) : V * Vᵀ = 1 :=
  _root_.mul_eq_one_comm.mp hV

private lemma isHermitian_orthogonal_mul_diagonal {m n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix m n ℝ) (d : n → ℝ) :
    (V * Matrix.diagonal d * Vᵀ).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_mul_mul_conjTranspose V (Matrix.isHermitian_diagonal d)

private lemma posSemidef_orthogonal_mul_diagonal {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (V : Matrix m n ℝ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (V * Matrix.diagonal d * Vᵀ).PosSemidef := by
  cases nonempty_fintype m
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same V

private lemma posDef_orthogonal_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (V * Matrix.diagonal d * Vᵀ).PosDef := by
  have hVV : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  have hdet : Vᵀ.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hVV
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hinj : Function.Injective Vᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiag : (Matrix.diagonal d).PosDef := Matrix.posDef_diagonal_iff.mpr hd
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same (B := Vᴴ) (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hinj)

private lemma cfcSqrt_orthogonal_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (V * Matrix.diagonal d * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ := by
  refine CFC.sqrt_unique ?_
    (posSemidef_orthogonal_mul_diagonal V (fun i ↦ Real.sqrt_nonneg _)).nonneg
  calc
    (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ) *
        (V * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Vᵀ)
      = V * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * (Vᵀ * V) *
          Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i))) * Vᵀ := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = V * Matrix.diagonal d * Vᵀ := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp [Real.mul_self_sqrt (hd i)]
        · simp [hij]

private lemma inv_orthogonal_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (V * Matrix.diagonal d * Vᵀ)⁻¹ = V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
  have hVV : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  refine Matrix.inv_eq_right_inv ?_
  calc
    (V * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ)
      = V * (Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Vᵀ := by
        rw [hV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = V * (1 : Matrix n n ℝ) * Vᵀ := by
        congr 2; rw [← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd i)
    _ = 1 := by rw [Matrix.mul_one, hVV]

private lemma eigenvalues₀_orthogonal_mul_diagonal {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) {d : Fin n → ℝ} (hd : Antitone d)
    (hH : (V * Matrix.diagonal d * Vᵀ).IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    hH.eigenvalues₀ k =
      d ⟨k.val, by simpa only [Fintype.card_fin] using k.isLt⟩ := by
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin n) ℝ := mem_unitaryGroup_of_transpose_mul_self hV
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV_mem⟩
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).map L
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (V * Matrix.diagonal d * Vᵀ).toEuclideanLin
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hTb : ∀ i : Fin n, T (b i) = d i • b i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    have hbi : (b i).ofLp = V *ᵥ Pi.single i (1 : ℝ) := by
      simp [b, L, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, EuclideanSpace.basisFun_apply]
    change (V * Matrix.diagonal d * Vᵀ) *ᵥ (b i).ofLp = d i • (b i).ofLp
    rw [hbi]
    calc
      (V * Matrix.diagonal d * Vᵀ) *ᵥ (V *ᵥ Pi.single i (1 : ℝ))
        = (V * Matrix.diagonal d * (Vᵀ * V)) *ᵥ Pi.single i (1 : ℝ) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = V *ᵥ (Matrix.diagonal d *ᵥ Pi.single i (1 : ℝ)) := by
          rw [hV, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = V *ᵥ (d i • Pi.single i (1 : ℝ)) := by
          rw [Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
      _ = d i • (V *ᵥ Pi.single i (1 : ℝ)) := Matrix.mulVec_smul V (d i) _
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [_root_.finrank_euclideanSpace, Fintype.card_fin]
  have heq := hT_symm.eigenvalues_eq_of_eigenbasis hdim b hd hTb
  have hk_lt : (k : ℕ) < n := by simpa only [Fintype.card_fin] using k.isLt
  have hcast := congrFun heq ⟨k.val, hk_lt⟩
  have hcast_eig := LinearMap.IsSymmetric.eigenvalues_cast hT_symm
    _root_.finrank_euclideanSpace hdim (Fintype.card_fin n) k
  change hH.eigenvalues₀ k = d ⟨k.val, hk_lt⟩
  simpa only [Matrix.IsHermitian.eigenvalues₀, Fin.cast_mk] using hcast_eig.trans hcast

private lemma exists_orthogonal_diagonal_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ Antitone d ∧ A = V * Matrix.diagonal d * Vᵀ ∧
      ∀ j : Fin n, d j = hA.eigenvalues₀ ⟨j.val, by rw [Fintype.card_fin]; exact j.isLt⟩ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let e' : Fin n ≃ Fin n := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans e
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U.submatrix id e'
  let d : Fin n → ℝ := fun j ↦ hA.eigenvalues₀ ⟨j.val, by rw [Fintype.card_fin]; exact j.isLt⟩
  have hU_mul : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV_mul : Vᵀ * V = 1 := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    have hUij := congrFun (congrFun hU_mul (e' i)) (e' j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e'.apply_eq_iff_eq]
      using hUij
  have hVV : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV_mul
  have hd : Antitone d := fun i j hij ↦
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hA.spectral_theorem
  have hA_eq : A = V * Matrix.diagonal d * Vᵀ := by
    rw [hspec]
    ext i k
    simp only [V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, id_eq,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine (Equiv.sum_comp e' (fun m ↦ U i m * hA.eigenvalues m * U k m)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig : hA.eigenvalues (e' j) = d j := by
      rw [Matrix.IsHermitian.eigenvalues]
      dsimp only [e', e, d, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [heig]
  exact ⟨V, d, hV_mul, hVV, hd, hA_eq, fun _ ↦ rfl⟩

private lemma maxEigenvalue_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma maxEigenvalue_orthogonal_mul_diagonal {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) {d : Fin n → ℝ} {c : ℝ}
    (hSym : (V * Matrix.diagonal d * Vᵀ).IsSymm)
    (hle : ∀ i, d i ≤ c) (hatt : ∃ i, d i = c) :
    hSym.maxEigenvalue = c := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hVV : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  refine le_antisymm ?_ ?_
  · refine hSym.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    let y : Fin n → ℝ := Vᵀ *ᵥ x
    have hxy : dotProduct x ((V * Matrix.diagonal d * Vᵀ) *ᵥ x) =
        ∑ i : Fin n, d i * (y i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [y, Matrix.mulVec_diagonal, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hyy : dotProduct y y = dotProduct x x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
    rw [hxy, ← hyy]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      d i * y i ^ 2 ≤ c * y i ^ 2 := mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
      _ = c * (y i * y i) := by rw [sq]
  · obtain ⟨i₀, hi₀⟩ := hatt
    let v : Fin n → ℝ := V *ᵥ Pi.single i₀ (1 : ℝ)
    have hv_norm : dotProduct v v = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hV,
        Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
    have heig : (V * Matrix.diagonal d * Vᵀ) *ᵥ v = c • v := by
      calc
        (V * Matrix.diagonal d * Vᵀ) *ᵥ (V *ᵥ Pi.single i₀ (1 : ℝ))
          = (V * Matrix.diagonal d * (Vᵀ * V)) *ᵥ Pi.single i₀ (1 : ℝ) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ (Matrix.diagonal d *ᵥ Pi.single i₀ (1 : ℝ)) := by
            rw [hV, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = V *ᵥ (d i₀ • Pi.single i₀ (1 : ℝ)) := by
            rw [Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
        _ = c • v := by rw [hi₀, Matrix.mulVec_smul]
    exact (hSym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2

private lemma pinv_orthogonal_mul_diagonal {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) (d : Fin n → ℝ) :
    (V * Matrix.diagonal d * Vᵀ).pinv =
      V * Matrix.diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) * Vᵀ := by
  let d' : Fin n → ℝ := fun i ↦ if d i = 0 then 0 else (d i)⁻¹
  let A := V * Matrix.diagonal d * Vᵀ
  let G := V * Matrix.diagonal d' * Vᵀ
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hd1 : Matrix.diagonal d * Matrix.diagonal d' * Matrix.diagonal d = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; dsimp [d']; split_ifs with h <;> simp [h]
  have hd2 : Matrix.diagonal d' * Matrix.diagonal d * Matrix.diagonal d' = Matrix.diagonal d' := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; dsimp [d']; split_ifs with h <;> simp [h]
  have hAG : A * G = V * (Matrix.diagonal d * Matrix.diagonal d') * Vᵀ := by
    calc
      A * G = V * (Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal d') * Vᵀ := by
          simp only [A, G, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal d * Matrix.diagonal d') * Vᵀ := by rw [hV, Matrix.mul_one]
  have hGA : G * A = V * (Matrix.diagonal d' * Matrix.diagonal d) * Vᵀ := by
    calc
      G * A = V * (Matrix.diagonal d' * (Vᵀ * V) * Matrix.diagonal d) * Vᵀ := by
          simp only [A, G, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal d' * Matrix.diagonal d) * Vᵀ := by rw [hV, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      A * G * A =
          V * (Matrix.diagonal d * Matrix.diagonal d' * (Vᵀ * V) * Matrix.diagonal d) * Vᵀ := by
          rw [hAG]; simp only [A, Matrix.mul_assoc]
      _ = A := by rw [hV, Matrix.mul_one, hd1]
  · calc
      G * A * G =
          V * (Matrix.diagonal d' * Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal d') * Vᵀ := by
          rw [hGA]; simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hV, Matrix.mul_one, hd2]
  · rw [hAG, Matrix.diagonal_mul_diagonal]
    exact isHermitian_orthogonal_mul_diagonal V _
  · rw [hGA, Matrix.diagonal_mul_diagonal]
    exact isHermitian_orthogonal_mul_diagonal V _

end Helpers

/-! ### Ordered eigenvalue functional `eigValOrZero` -/

section EigValOrZero

/-- The `l`-th largest eigenvalue (1-indexed, corresponding to 0-indexed `l - 1`) of the symmetric
part `(1 / 2 : ℝ) • (M + Mᵀ)` of `M : Matrix (Fin n) (Fin n) ℝ`, returning `0` when `l = 0` or
`n < l`. -/
noncomputable def eigValOrZero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ l ≤ n then
    (isHermitian_symmPart M).eigenvalues₀ ⟨l - 1, by rw [Fintype.card_fin]; omega⟩
  else 0

/-- Definitional expansion of `eigValOrZero`. -/
theorem eigValOrZero_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) :
    eigValOrZero M l =
      if h : 1 ≤ l ∧ l ≤ n then
        (by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.isHermitian_add_transpose_self M).smul
              (IsSelfAdjoint.all (1 / 2 : ℝ)) :
            ((1 / 2 : ℝ) • (M + Mᵀ)).IsHermitian).eigenvalues₀
          ⟨l - 1, by rw [Fintype.card_fin]; omega⟩
      else 0 := by
  rfl

/-- Out-of-range evaluation at `l = 0` gives `eigValOrZero M 0 = 0`. -/
@[simp, grind =]
theorem eigValOrZero_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : eigValOrZero M 0 = 0 := by
  rw [eigValOrZero_def, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Out-of-range evaluation for `n < l` gives `eigValOrZero M l = 0`. -/
theorem eigValOrZero_eq_zero_of_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {l : ℕ} (hl : n < l) :
    eigValOrZero M l = 0 := by
  rw [eigValOrZero_def, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- On any Hermitian matrix `M`, `eigValOrZero M l` equals the `(l - 1)`-th entry of
`Matrix.IsHermitian.eigenvalues₀` whenever `1 ≤ l` and `l ≤ n`. -/
theorem eigValOrZero_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    eigValOrZero M l = hM.eigenvalues₀ ⟨l - 1, by rw [Fintype.card_fin]; omega⟩ := by
  rw [eigValOrZero_def, dite_eq_left_of_eq_true (eq_true ⟨hl1, hln⟩)]
  have hsym : (1 / 2 : ℝ) • (M + Mᵀ) = M := symmPart_eq_self hM
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
    (congrArg Matrix.toEuclideanLin hsym)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart M))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) _root_.finrank_euclideanSpace
  simpa only [Matrix.IsHermitian.eigenvalues₀] using
    congrFun hcongr ⟨l - 1, by rw [Fintype.card_fin]; omega⟩

/-- For a Hermitian matrix `M` and any 1-based index `1 ≤ l`, `eigValOrZero M l` agrees with the
0-based zero-padded sorted eigenvalue `nthEig hM (l - 1)`. -/
theorem eigValOrZero_eq_nthEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {l : ℕ} (hl : 1 ≤ l) :
    eigValOrZero M l = nthEig hM (l - 1) := by
  by_cases hln : l ≤ n
  · rw [eigValOrZero_of_isHermitian hM hl hln, nthEig_of_lt hM (by omega)]
  · rw [eigValOrZero_eq_zero_of_lt M (not_le.mp hln), nthEig_of_ge hM (by omega)]

/-- For a Hermitian matrix `M` and any 0-based index `j : ℕ`, `eigValOrZero M (j + 1)` equals
`nthEig hM j`. -/
theorem eigValOrZero_succ_eq_nthEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (j : ℕ) :
    eigValOrZero M (j + 1) = nthEig hM j := by
  simpa only [Nat.add_sub_cancel] using eigValOrZero_eq_nthEig hM (l := j + 1) (by omega)

private lemma eigValOrZero_zero_matrix (n l : ℕ) :
    eigValOrZero (0 : Matrix (Fin n) (Fin n) ℝ) l = 0 := by
  by_cases h : 1 ≤ l ∧ l ≤ n
  · rw [eigValOrZero_of_isHermitian Matrix.isHermitian_zero h.1 h.2]
    have h0 := (Matrix.isHermitian_zero :
      (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).eigenvalues_eq_zero_iff.mpr rfl
    have he := congrFun h0 (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      ⟨l - 1, by rw [Fintype.card_fin]; omega⟩)
    simpa only [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, Pi.zero_apply] using he
  · rw [eigValOrZero_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Continuity of `M ↦ eigValOrZero M l` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem continuous_eigValOrZero {n : ℕ} (l : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ eigValOrZero M l) := by
  by_cases h : 1 ≤ l ∧ l ≤ n
  · have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ eigValOrZero M l) =
        fun M ↦ (isHermitian_symmPart M).eigenvalues₀
          ⟨l - 1, by rw [Fintype.card_fin]; omega⟩ := by
      funext M; rw [eigValOrZero_def, dite_eq_left_of_eq_true (eq_true h)]
    rw [hfun]
    have htr : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    have hsym_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ) • (M + Mᵀ)) :=
      (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add htr)
    have hmap : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (⟨(1 / 2 : ℝ) • (M + Mᵀ), isHermitian_symmPart M⟩ :
          {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian})) :=
      Continuous.subtype_mk hsym_cont _
    exact ((continuous_apply ⟨l - 1, by rw [Fintype.card_fin]; omega⟩).comp
      Matrix.continuous_eigenvalues₀).comp hmap
  · have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ eigValOrZero M l) = fun _ ↦ 0 := by
      funext M; rw [eigValOrZero_def, dite_eq_right_of_eq_false (eq_false h)]
    rw [hfun]
    exact continuous_const

/-- Borel measurability of `M ↦ eigValOrZero M l` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop]
theorem measurable_eigValOrZero {n : ℕ} (l : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ eigValOrZero M l) :=
  (continuous_eigValOrZero l).measurable

/-- Nonnegativity of `eigValOrZero M l` for any positive semidefinite matrix `M`. -/
theorem eigValOrZero_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (l : ℕ) : 0 ≤ eigValOrZero M l := by
  by_cases h : 1 ≤ l ∧ l ≤ n
  · rw [eigValOrZero_of_isHermitian hM.isHermitian h.1 h.2]
    exact hM.eigenvalues₀_nonneg _
  · rw [eigValOrZero_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Loewner monotonicity of `eigValOrZero`: if `A ≤ B`, then
`eigValOrZero A l ≤ eigValOrZero B l`. -/
theorem eigValOrZero_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A ≤ B) (l : ℕ) : eigValOrZero A l ≤ eigValOrZero B l := by
  by_cases h : 1 ≤ l ∧ l ≤ n
  · rw [eigValOrZero_def A l, dite_eq_left_of_eq_true (eq_true h),
      eigValOrZero_def B l, dite_eq_left_of_eq_true (eq_true h)]
    have hBA_psd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
    have hdiff : (1 / 2 : ℝ) • (B + Bᵀ) - (1 / 2 : ℝ) • (A + Aᵀ) = B - A := by
      have hsym : (B - A)ᵀ = B - A := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hBA_psd.isHermitian.eq
      rw [← smul_sub, show B + Bᵀ - (A + Aᵀ) = (B - A) + (B - A)ᵀ by
        rw [Matrix.transpose_sub]; abel, hsym, ← two_smul ℝ (B - A), smul_smul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    have hray : ∀ x : EuclideanSpace ℝ (Fin n),
        RCLike.re ⟪((1 / 2 : ℝ) • (A + Aᵀ)).toEuclideanLin x, x⟫_ℝ ≤
          RCLike.re ⟪((1 / 2 : ℝ) • (B + Bᵀ)).toEuclideanLin x, x⟫_ℝ := fun x ↦ by
      have h0 : 0 ≤ RCLike.re ⟪(B - A).toEuclideanLin x, x⟫_ℝ := by
        rw [RCLike.re_to_real, real_inner_comm]
        have hdot := hBA_psd.re_dotProduct_nonneg x.ofLp
        simpa only [RCLike.re_to_real, star_trivial,
          EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
          using hdot
      rw [← hdiff, Matrix.toEuclideanLin, map_sub, LinearMap.sub_apply, inner_sub_left,
        map_sub, sub_nonneg] at h0
      exact h0
    exact LinearMap.IsSymmetric.eigenvalue_mono
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart A))
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_symmPart B))
      _root_.finrank_euclideanSpace hray ⟨l - 1, by rw [Fintype.card_fin]; omega⟩
  · rw [eigValOrZero_def A l, dite_eq_right_of_eq_false (eq_false h),
      eigValOrZero_def B l, dite_eq_right_of_eq_false (eq_false h)]

/-- Antitonicity of `eigValOrZero M` on valid 1-based indices `1 ≤ l₁ ≤ l₂ ≤ n`. -/
theorem eigValOrZero_antitone {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {l₁ l₂ : ℕ} (h1 : 1 ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ ≤ n) :
    eigValOrZero M l₂ ≤ eigValOrZero M l₁ := by
  rw [eigValOrZero_def M l₂, dite_eq_left_of_eq_true (eq_true ⟨by omega, h2⟩),
    eigValOrZero_def M l₁, dite_eq_left_of_eq_true (eq_true ⟨h1, h12.trans h2⟩)]
  exact (isHermitian_symmPart M).eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))

/-- For a Hermitian matrix `M` of positive size `0 < n`, `eigValOrZero M n` equals
`hM.isSymm.minEigenvalue`. -/
theorem eigValOrZero_card_eq_minEigenvalue {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    eigValOrZero M n = hM.isSymm.minEigenvalue := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [eigValOrZero_of_isHermitian hM hn le_rfl]
  obtain ⟨V, d, hVtV, hVVt, hd_anti, hM_eq, hd_val⟩ :=
    exists_orthogonal_diagonal_of_isHermitian hM
  have hmin_ge : d ⟨n - 1, by omega⟩ ≤ hM.isSymm.minEigenvalue := by
    refine hM.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    let y : Fin n → ℝ := Vᵀ *ᵥ x
    have hxy : dotProduct x (M *ᵥ x) = ∑ i : Fin n, d i * (y i) ^ 2 := by
      rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [y, Matrix.mulVec_diagonal, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hyy : dotProduct y y = dotProduct x x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
    rw [hxy, ← hyy]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : d ⟨n - 1, by omega⟩ ≤ d i := hd_anti (Fin.mk_le_mk.mpr (by omega))
    calc
      d ⟨n - 1, by omega⟩ * (y i * y i) = d ⟨n - 1, by omega⟩ * y i ^ 2 := by rw [sq]
      _ ≤ d i * y i ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hmin_le : hM.isSymm.minEigenvalue ≤ d ⟨n - 1, by omega⟩ := by
    let v : Fin n → ℝ := V *ᵥ Pi.single ⟨n - 1, by omega⟩ (1 : ℝ)
    have hv_norm : dotProduct v v = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVtV,
        Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
    have heig : M *ᵥ v = d ⟨n - 1, by omega⟩ • v := by
      rw [hM_eq]
      calc
        (V * Matrix.diagonal d * Vᵀ) *ᵥ (V *ᵥ Pi.single ⟨n - 1, by omega⟩ (1 : ℝ))
          = (V * Matrix.diagonal d * (Vᵀ * V)) *ᵥ Pi.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ (Matrix.diagonal d *ᵥ Pi.single ⟨n - 1, by omega⟩ (1 : ℝ)) := by
            rw [hVtV, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = V *ᵥ (d ⟨n - 1, by omega⟩ • Pi.single ⟨n - 1, by omega⟩ (1 : ℝ)) := by
            rw [Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul]
            simp
        _ = d ⟨n - 1, by omega⟩ • v := Matrix.mulVec_smul V _ _
    exact (hM.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).1
  rw [← hd_val ⟨n - 1, by omega⟩]
  exact le_antisymm hmin_ge hmin_le

end EigValOrZero

/-! ### Canonical, basis-free Nyström preconditioner `nystromPrecond` -/

section NystromPrecond

/-- The canonical, basis-free **Nyström preconditioner** for regularization parameter `μ` and
sketch rank `l`:
`P = (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • Ahat.rangeProjector`, where
`σ = eigValOrZero Ahat l` is the `l`-th largest eigenvalue of `(1 / 2 : ℝ) • (Ahat + Ahatᵀ)`. -/
noncomputable def nystromPrecond {n : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ)
    (l : ℕ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let σ := eigValOrZero Ahat l
  (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • Ahat.rangeProjector

/-- Definitional expansion of `nystromPrecond`. -/
theorem nystromPrecond_def {n : ℕ} (Ahat : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) (μ : ℝ) :
    nystromPrecond Ahat l μ =
      let σ := eigValOrZero Ahat l
      (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • Ahat.rangeProjector := by
  rfl

/-- Borel measurability of `Ahat ↦ nystromPrecond Ahat l μ`. -/
@[fun_prop]
theorem measurable_nystromPrecond {n : ℕ} (l : ℕ) (μ : ℝ) :
    Measurable (fun Ahat : Matrix (Fin n) (Fin n) ℝ ↦ nystromPrecond Ahat l μ) := by
  have hfun : (fun Ahat : Matrix (Fin n) (Fin n) ℝ ↦ nystromPrecond Ahat l μ) =
      fun Ahat ↦ (eigValOrZero Ahat l + μ)⁻¹ • Ahat + 1 -
        (eigValOrZero Ahat l / (eigValOrZero Ahat l + μ)) • Ahat.rangeProjector :=
    funext fun _ ↦ nystromPrecond_def _ _ _
  rw [hfun, Matrix.measurable_iff]
  intro i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hσ : Measurable (fun Ahat : Matrix (Fin n) (Fin n) ℝ ↦ eigValOrZero Ahat l) :=
    measurable_eigValOrZero l
  have h1 : Measurable (fun Ahat : Matrix (Fin n) (Fin n) ℝ ↦
      (eigValOrZero Ahat l + μ)⁻¹ * Ahat i j + if i = j then 1 else 0) :=
    (((hσ.add measurable_const).inv).mul Matrix.measurable_apply).add measurable_const
  have h2 : Measurable (fun Ahat : Matrix (Fin n) (Fin n) ℝ ↦
      (eigValOrZero Ahat l / (eigValOrZero Ahat l + μ)) * Ahat.rangeProjector i j) :=
    (hσ.div (hσ.add measurable_const)).mul
      (Matrix.measurable_apply.comp Matrix.measurable_rangeProjector)
  exact h1.sub h2

private lemma eigValOrZero_of_factored {n l : ℕ} (hln : l ≤ n)
    {U : Matrix (Fin n) (Fin l) ℝ} (hU : Uᵀ * U = 1)
    {d : Fin l → ℝ} (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i) :
    (∀ k : ℕ, (hk1 : 1 ≤ k) → (hkl : k ≤ l) →
      eigValOrZero (U * Matrix.diagonal d * Uᵀ) k = d ⟨k - 1, by omega⟩) ∧
    (l = 0 → eigValOrZero (U * Matrix.diagonal d * Uᵀ) l = 0) := by
  obtain ⟨Q, hQQ, hQsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq
    (V := Uᵀ) (e := Fin.castLE hln) (Fin.castLE_injective hln) (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose] using hU)
  let W : Matrix (Fin n) (Fin n) ℝ := Qᵀ
  have hWWt : W * Wᵀ = 1 := by
    simpa only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      _root_.mul_eq_one_comm.mp hQQ
  have hWtW : Wᵀ * W = 1 := _root_.mul_eq_one_comm.mp hWWt
  have hW_sub : W.submatrix id (Fin.castLE hln) = U := by
    ext i j
    have hij := congrFun (congrFun hQsub j) i
    simpa only [W, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] using hij
  let d' : Fin n → ℝ := fun k ↦ if hk : (k : ℕ) < l then d ⟨k, hk⟩ else 0
  have hd' : Antitone d' := by
    intro a b hab
    by_cases ha : (a : ℕ) < l <;> by_cases hb : (b : ℕ) < l <;> simp only [d', ha, hb, ↓reduceDIte]
    · exact hd (Fin.mk_le_mk.mpr hab)
    · exact hd0 ⟨a, ha⟩
    · omega
    · exact le_rfl
  have hA_eq : U * Matrix.diagonal d * Uᵀ = W * Matrix.diagonal d' * Wᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit : (∑ k : Fin n, W i k * d' k * W j k) =
        ∑ k : Fin l, W i (Fin.castLE hln k) * d k * W j (Fin.castLE hln k) := by
      have hcast : ∀ k : Fin n,
          (if hk : (k : ℕ) < l then W i k * d ⟨k, hk⟩ * W j k else 0) =
            W i k * d' k * W j k := fun k ↦ by
        dsimp [d']; split_ifs <;> ring
      simp_rw [← hcast]
      symm
      refine Finset.sum_bij_ne_zero (fun k _ _ ↦ Fin.castLE hln k) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro a b _ _ _ _ hab; exact Fin.castLE_injective hln hab
      · intro k _ hk_ne
        have hlt : (k : ℕ) < l := by
          by_contra hge
          simp [hge] at hk_ne
        refine ⟨⟨k, hlt⟩, Finset.mem_univ _, by simpa [hlt] using hk_ne, Fin.ext rfl⟩
      · intro k _ _
        simp only [Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (congrFun hW_sub i) k
    have hk' := congrFun (congrFun hW_sub j) k
    simp only [Matrix.submatrix_apply, id_eq] at hk hk'
    rw [hk, hk']
  have hH : (W * Matrix.diagonal d' * Wᵀ).IsHermitian :=
    isHermitian_orthogonal_mul_diagonal W d'
  refine ⟨fun k hk1 hkl ↦ ?_, fun hl0 ↦ ?_⟩
  · rw [hA_eq, eigValOrZero_of_isHermitian hH hk1 (hkl.trans hln),
      eigenvalues₀_orthogonal_mul_diagonal hWtW hd' hH]
    simp only [d', show k - 1 < l by omega, ↓reduceDIte]
  · subst hl0; exact eigValOrZero_zero _

/-- Factored form of the Nyström preconditioner (``): for any orthonormal
eigendecomposition `Ahat = U * Matrix.diagonal d * Uᵀ` with `Uᵀ * U = 1`, antitone nonnegative
`d`, and `l ≤ n`,
`nystromPrecond Ahat l μ = (σ + μ)⁻¹ • (U * (Matrix.diagonal d + μ • 1) * Uᵀ) + (1 - U * Uᵀ)`. -/
theorem nystromPrecond_eq_factored {n l : ℕ} (hln : l ≤ n)
    {Ahat : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin l) ℝ} {d : Fin l → ℝ}
    (hAhat : Ahat = U * Matrix.diagonal d * Uᵀ) (hU : Uᵀ * U = 1)
    (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i) {μ : ℝ}
    (hσμ : eigValOrZero Ahat l + μ ≠ 0) :
    let σ := eigValOrZero Ahat l
    nystromPrecond Ahat l μ =
      (σ + μ)⁻¹ • (U * (Matrix.diagonal d + μ • 1) * Uᵀ) + (1 - U * Uᵀ) := by
  intro σ
  have hσ_spec := eigValOrZero_of_factored hln hU hd hd0
  have hrhs_expand :
      (σ + μ)⁻¹ • (U * (Matrix.diagonal d + μ • 1) * Uᵀ) + (1 - U * Uᵀ) =
        (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • (U * Uᵀ) := by
    have hcoeff : (σ + μ)⁻¹ * μ - 1 = -(σ / (σ + μ)) := by
      have hσμ' : σ + μ ≠ 0 := hσμ
      field_simp [hσμ']; ring
    rw [hAhat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_add, smul_smul, ← add_sub_assoc]
    calc
      (σ + μ)⁻¹ • (U * Matrix.diagonal d * Uᵀ) + ((σ + μ)⁻¹ * μ) • (U * Uᵀ) + 1 - U * Uᵀ
        = (σ + μ)⁻¹ • (U * Matrix.diagonal d * Uᵀ) + 1 +
            ((σ + μ)⁻¹ * μ - 1) • (U * Uᵀ) := by rw [sub_smul, one_smul]; abel
      _ = (σ + μ)⁻¹ • (U * Matrix.diagonal d * Uᵀ) + 1 - (σ / (σ + μ)) • (U * Uᵀ) := by
          rw [hcoeff, neg_smul, sub_eq_add_neg]
  rw [nystromPrecond_def, hrhs_expand]
  change (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • Ahat.rangeProjector =
    (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • (U * Uᵀ)
  by_cases hσ0 : σ = 0
  · simp [hσ0]
  · have hl_ne : l ≠ 0 := fun hl0 ↦ hσ0 (by dsimp [σ]; rw [hAhat]; exact hσ_spec.2 hl0)
    have hσ_val : σ = d ⟨l - 1, by omega⟩ := by
      dsimp [σ]; rw [hAhat]; exact hσ_spec.1 l (by omega) le_rfl
    have hσ_pos : 0 < σ := by
      have hnn := hd0 ⟨l - 1, by omega⟩
      rw [← hσ_val] at hnn
      exact lt_of_le_of_ne hnn (Ne.symm hσ0)
    have hd_pos : ∀ i : Fin l, 0 < d i := fun i ↦ by
      have hi : i ≤ ⟨l - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hle : d ⟨l - 1, by omega⟩ ≤ d i := hd hi
      exact lt_of_lt_of_le (hσ_val ▸ hσ_pos) hle
    have hdiag_unit : IsUnit (Matrix.diagonal d) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by
        rw [Matrix.det_diagonal]
        exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne').isUnit)
    have hU_inj : Function.Injective U.mulVec := by
      intro x y hxy
      have := congrArg (Uᵀ *ᵥ ·) hxy
      simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using this
    have hU_rank : U.rank = Fintype.card (Fin l) :=
      (Matrix.rank_eq_card_iff_mulVec_injective U).mpr hU_inj
    have hRU_rank : (Matrix.diagonal d * Uᵀ).rank = Fintype.card (Fin l) := by
      have hdet : IsUnit (Matrix.diagonal d * Uᵀ * (Matrix.diagonal d * Uᵀ)ᴴ).det := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.diagonal_transpose]
        have hprod : Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal d) =
            Matrix.diagonal d * Matrix.diagonal d := by
          rw [Matrix.mul_assoc (Matrix.diagonal d) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hU,
            Matrix.one_mul]
        rw [hprod]
        exact (Matrix.isUnit_iff_isUnit_det _).mp (hdiag_unit.mul hdiag_unit)
      exact (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card _).mp
        ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
    have hMP := Matrix.isMoorePenroseInverse_of_full_rank_mul
      (show Ahat = U * (Matrix.diagonal d * Uᵀ) by rw [hAhat, Matrix.mul_assoc]) hU_rank hRU_rank
    have hpinv : Ahat.pinv = (Matrix.diagonal d * Uᵀ)ᵀ *
        ((Matrix.diagonal d * Uᵀ) * (Matrix.diagonal d * Uᵀ)ᵀ)⁻¹ * (Uᵀ * U)⁻¹ * Uᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hMP.eq_pinv.symm
    have hproj : Ahat.rangeProjector = U * Uᵀ := by
      rw [Matrix.rangeProjector_def, hpinv, hAhat, hU, inv_one, Matrix.mul_one]
      have hprod : Matrix.diagonal d * Uᵀ * (U * Matrix.diagonal d) =
          Matrix.diagonal d * Matrix.diagonal d := by
        rw [Matrix.mul_assoc (Matrix.diagonal d) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
      have hR_unit : IsUnit (Matrix.diagonal d * Matrix.diagonal d) := hdiag_unit.mul hdiag_unit
      have hR_det : IsUnit (Matrix.diagonal d * Matrix.diagonal d).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hR_unit
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, hprod,
        Matrix.mul_assoc U (Matrix.diagonal d) Uᵀ]
      calc
        U * (Matrix.diagonal d * Uᵀ) *
            (U * Matrix.diagonal d * (Matrix.diagonal d * Matrix.diagonal d)⁻¹ * Uᵀ)
          = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d *
              (Matrix.diagonal d * Matrix.diagonal d)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * ((Matrix.diagonal d * Matrix.diagonal d) *
              (Matrix.diagonal d * Matrix.diagonal d)⁻¹) * Uᵀ := by
            rw [hU, Matrix.mul_one]
        _ = U * Uᵀ := by rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]
    rw [hproj]

/-- Factored inverse formula for the Nyström preconditioner (``): under the
hypotheses of `nystromPrecond_eq_factored` with `0 < σ + μ` and `∀ i, 0 < d i + μ`,
`(nystromPrecond Ahat l μ)⁻¹ = (σ + μ) • (U * (Matrix.diagonal d + μ • 1)⁻¹ * Uᵀ) + (1 - U * Uᵀ)`.
-/
theorem nystromPrecond_inv_eq_factored {n l : ℕ} (hln : l ≤ n)
    {Ahat : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin l) ℝ} {d : Fin l → ℝ}
    (hAhat : Ahat = U * Matrix.diagonal d * Uᵀ) (hU : Uᵀ * U = 1)
    (hd : Antitone d) (hd0 : ∀ i, 0 ≤ d i) {μ : ℝ}
    (hσμ : 0 < eigValOrZero Ahat l + μ) (hdμ : ∀ i, 0 < d i + μ) :
    let σ := eigValOrZero Ahat l
    (nystromPrecond Ahat l μ)⁻¹ =
      (σ + μ) • (U * (Matrix.diagonal d + μ • 1)⁻¹ * Uᵀ) + (1 - U * Uᵀ) := by
  intro σ
  rw [nystromPrecond_eq_factored hln hAhat hU hd hd0 hσμ.ne']
  have hD_diag : Matrix.diagonal d + μ • (1 : Matrix (Fin l) (Fin l) ℝ) =
      Matrix.diagonal (fun i ↦ d i + μ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hD_det : IsUnit (Matrix.diagonal d + μ • (1 : Matrix (Fin l) (Fin l) ℝ)).det := by
    rw [hD_diag, Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdμ i).ne').isUnit
  have hD_inv := Matrix.mul_nonsing_inv _ hD_det
  set D : Matrix (Fin l) (Fin l) ℝ := Matrix.diagonal d + μ • (1 : Matrix (Fin l) (Fin l) ℝ)
  have h11 : ((σ + μ)⁻¹ • (U * D * Uᵀ)) * ((σ + μ) • (U * D⁻¹ * Uᵀ)) = U * Uᵀ := by
    calc
      ((σ + μ)⁻¹ • (U * D * Uᵀ)) * ((σ + μ) • (U * D⁻¹ * Uᵀ))
        = ((σ + μ)⁻¹ * (σ + μ)) • (U * (D * (Uᵀ * U) * D⁻¹) * Uᵀ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by
          rw [inv_mul_cancel₀ hσμ.ne', one_smul, hU, Matrix.mul_one, hD_inv, Matrix.mul_one]
  have h12 : ((σ + μ)⁻¹ • (U * D * Uᵀ)) * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one]
    have hmul : U * D * Uᵀ * (U * Uᵀ) = U * D * Uᵀ := by
      calc
        U * D * Uᵀ * (U * Uᵀ) = U * D * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * D * Uᵀ := by rw [hU, Matrix.mul_one]
    rw [hmul, sub_self, smul_zero]
  have h21 : (1 - U * Uᵀ) * ((σ + μ) • (U * D⁻¹ * Uᵀ)) = 0 := by
    rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul]
    have hmul : U * Uᵀ * (U * D⁻¹ * Uᵀ) = U * D⁻¹ * Uᵀ := by
      calc
        U * Uᵀ * (U * D⁻¹ * Uᵀ) = U * (Uᵀ * U) * D⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * D⁻¹ * Uᵀ := by rw [hU, Matrix.mul_one]
    rw [hmul, sub_self, smul_zero]
  have h22 : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    have hmul : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by
      calc
        U * Uᵀ * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
    rw [hmul, sub_self, sub_zero]
  refine Matrix.inv_eq_right_inv ?_
  calc
    ((σ + μ)⁻¹ • (U * D * Uᵀ) + (1 - U * Uᵀ)) * ((σ + μ) • (U * D⁻¹ * Uᵀ) + (1 - U * Uᵀ))
      = ((σ + μ)⁻¹ • (U * D * Uᵀ)) * ((σ + μ) • (U * D⁻¹ * Uᵀ)) +
          ((σ + μ)⁻¹ • (U * D * Uᵀ)) * (1 - U * Uᵀ) +
          (1 - U * Uᵀ) * ((σ + μ) • (U * D⁻¹ * Uᵀ)) +
          (1 - U * Uᵀ) * (1 - U * Uᵀ) := by
        simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = U * Uᵀ + 0 + 0 + (1 - U * Uᵀ) := by rw [h11, h12, h21, h22]
    _ = 1 := by abel

private lemma nystromPrecond_diagonal_form {n l : ℕ}
    {Ahat : Matrix (Fin n) (Fin n) ℝ} (hAhat : Ahat.PosSemidef) (hRank : Ahat.rank ≤ l)
    {μ : ℝ} (hμ : 0 ≤ μ) (hσμ : 0 < eigValOrZero Ahat l + μ) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (d p q : Fin n → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      Antitone d ∧ (∀ i, 0 ≤ d i) ∧
      Ahat = V * Matrix.diagonal d * Vᵀ ∧
      nystromPrecond Ahat l μ = V * Matrix.diagonal p * Vᵀ ∧
      (∀ i, 1 ≤ p i) ∧
      (∀ i, q i = (d i + μ) / p i) ∧
      (∀ i, q i = if d i = 0 then μ else eigValOrZero Ahat l + μ) := by
  obtain ⟨V, d, hVtV, hVVt, hd_anti, hA_eq, hd_val⟩ :=
    exists_orthogonal_diagonal_of_isHermitian hAhat.isHermitian
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    rw [hd_val]; exact hAhat.eigenvalues₀_nonneg _
  have hσ_eq : eigValOrZero Ahat l =
      if h : 1 ≤ l ∧ l ≤ n then d ⟨l - 1, by omega⟩ else 0 := by
    split_ifs with h
    · rw [eigValOrZero_of_isHermitian hAhat.isHermitian h.1 h.2, hd_val]
    · rw [eigValOrZero_def, dite_eq_right_of_eq_false (eq_false h)]
  let σ := eigValOrZero Ahat l
  let p : Fin n → ℝ := fun i ↦ if d i = 0 then 1 else (d i + μ) / (σ + μ)
  let q : Fin n → ℝ := fun i ↦ (d i + μ) / p i
  have hproj : Ahat.rangeProjector =
      V * Matrix.diagonal (fun i ↦ if d i = 0 then (0 : ℝ) else 1) * Vᵀ := by
    rw [Matrix.rangeProjector_def, hA_eq, pinv_orthogonal_mul_diagonal hVtV d]
    calc
      (V * Matrix.diagonal d * Vᵀ) *
          (V * Matrix.diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹) * Vᵀ)
        = V * (Matrix.diagonal d * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ if d i = 0 then 0 else (d i)⁻¹)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ if d i = 0 then (0 : ℝ) else 1) * Vᵀ := by
          rw [hVtV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs with h0 <;> simp [h0]
          · simp [hij]
  have hP_eq : nystromPrecond Ahat l μ = V * Matrix.diagonal p * Vᵀ := by
    rw [nystromPrecond_def]
    change (σ + μ)⁻¹ • Ahat + 1 - (σ / (σ + μ)) • Ahat.rangeProjector =
      V * Matrix.diagonal p * Vᵀ
    rw [hproj, hA_eq]
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    rw [Matrix.diagonal_add, Matrix.diagonal_sub]
    congr 1; ext i
    dsimp [p]
    split_ifs with h0
    · simp [h0]
    · have hσμ' : σ + μ ≠ 0 := hσμ.ne'
      field_simp [hσμ']; ring
  have hp_ge : ∀ i, 1 ≤ p i := fun i ↦ by
    dsimp [p]
    split_ifs with h0
    · exact le_rfl
    · rw [one_le_div hσμ]
      have hi_lt : (i : ℕ) < l := by
        by_contra hge
        push Not at hge
        have hzero := hAhat.eigenvalues₀_eq_zero_of_rank_le hRank
          ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩ hge
        exact h0 (by rw [hd_val]; exact hzero)
      have hσ_le : σ ≤ d i := by
        dsimp [σ]; rw [hσ_eq]
        split_ifs with h
        · exact hd_anti (Fin.mk_le_mk.mpr (by omega))
        · exact hd_nn i
      linarith
  have hq_eq : ∀ i, q i = if d i = 0 then μ else σ + μ := fun i ↦ by
    dsimp [q, p]
    split_ifs with h0
    · simp [h0]
    · have hdi_pos : 0 < d i := lt_of_le_of_ne (hd_nn i) (Ne.symm h0)
      have hdiμ_ne : d i + μ ≠ 0 := (add_pos_of_pos_of_nonneg hdi_pos hμ).ne'
      field_simp [hdiμ_ne, hσμ.ne']
  exact ⟨V, d, p, q, hVtV, hVVt, hd_anti, hd_nn, hA_eq, hP_eq, hp_ge, fun _ ↦ rfl, hq_eq⟩

/-- For `Ahat.PosSemidef`, `Ahat.rank ≤ l`, `0 ≤ μ`, and `0 < eigValOrZero Ahat l + μ`,
the Nyström preconditioner `nystromPrecond Ahat l μ` is symmetric positive definite. -/
theorem posDef_nystromPrecond {n l : ℕ} {Ahat : Matrix (Fin n) (Fin n) ℝ}
    (hAhat : Ahat.PosSemidef) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) :
    (nystromPrecond Ahat l μ).PosDef := by
  obtain ⟨V, _, p, _, hVtV, _, _, _, _, hP_eq, hp_ge, _, _⟩ :=
    nystromPrecond_diagonal_form hAhat hRank hμ hσμ
  rw [hP_eq]
  exact posDef_orthogonal_mul_diagonal hVtV fun i ↦ zero_lt_one.trans_le (hp_ge i)

/-- Under the hypotheses of `posDef_nystromPrecond`, `1 ≤ nystromPrecond Ahat l μ` in the
Loewner order. -/
theorem one_le_nystromPrecond {n l : ℕ} {Ahat : Matrix (Fin n) (Fin n) ℝ}
    (hAhat : Ahat.PosSemidef) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ nystromPrecond Ahat l μ := by
  obtain ⟨V, _, p, _, _, hVVt, _, _, _, hP_eq, hp_ge, _, _⟩ :=
    nystromPrecond_diagonal_form hAhat hRank hμ hσμ
  rw [Matrix.le_iff, hP_eq, show (1 : Matrix (Fin n) (Fin n) ℝ) =
      V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ by rw [Matrix.diagonal_one, Matrix.mul_one, hVVt],
    ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  exact posSemidef_orthogonal_mul_diagonal V fun i ↦ sub_nonneg.mpr (hp_ge i)

/-- Under the hypotheses of `posDef_nystromPrecond`, `(nystromPrecond Ahat l μ)⁻¹ ≤ 1` in the
Loewner order. -/
theorem nystromPrecond_inv_le_one {n l : ℕ} {Ahat : Matrix (Fin n) (Fin n) ℝ}
    (hAhat : Ahat.PosSemidef) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) :
    (nystromPrecond Ahat l μ)⁻¹ ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv
    (one_le_nystromPrecond hAhat hRank hμ hσμ)

/-- Spectral sandwich for the preconditioned surrogate `S * (Ahat + μ • 1) * S` where
`S = CFC.sqrt (nystromPrecond Ahat l μ)⁻¹`: it is symmetric, bounded in the Loewner order
between `μ • 1` and `(eigValOrZero Ahat l + μ) • 1`, and for `0 < n` its maximum eigenvalue
equals `eigValOrZero Ahat l + μ`. -/
theorem inv_sqrt_mul_add_mul_inv_sqrt_bounds {n l : ℕ} {Ahat : Matrix (Fin n) (Fin n) ℝ}
    (hAhat : Ahat.PosSemidef) (hRank : Ahat.rank ≤ l) {μ : ℝ} (hμ : 0 ≤ μ)
    (hσμ : 0 < eigValOrZero Ahat l + μ) :
    let P := nystromPrecond Ahat l μ
    let S := CFC.sqrt P⁻¹
    let M₀ := S * (Ahat + μ • 1) * S
    M₀.IsSymm ∧
      μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M₀ ∧
      M₀ ≤ (eigValOrZero Ahat l + μ) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (0 < n → ∀ hSym : M₀.IsSymm, hSym.maxEigenvalue = eigValOrZero Ahat l + μ) := by
  intro P S M₀
  obtain ⟨V, d, p, q, hVtV, hVVt, hd_anti, hd_nn, hA_eq, hP_eq, hp_ge, hq_def, hq_cases⟩ :=
    nystromPrecond_diagonal_form hAhat hRank hμ hσμ
  have hp_pos : ∀ i, 0 < p i := fun i ↦ zero_lt_one.trans_le (hp_ge i)
  have hPinv : P⁻¹ = V * Matrix.diagonal (fun i ↦ (p i)⁻¹) * Vᵀ := by
    dsimp [P]; rw [hP_eq]
    exact inv_orthogonal_mul_diagonal hVtV fun i ↦ (hp_pos i).ne'
  have hS_eq : S = V * Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹) * Vᵀ := by
    dsimp [S]; rw [hPinv]
    exact cfcSqrt_orthogonal_mul_diagonal hVtV fun i ↦ inv_nonneg.mpr (hp_pos i).le
  have hAμ_eq : Ahat + μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      V * Matrix.diagonal (fun i ↦ d i + μ) * Vᵀ := by
    rw [hA_eq, show (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ by
      rw [Matrix.diagonal_one, Matrix.mul_one, hVVt],
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
      ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 2; ext i; simp
  have hM₀_eq : M₀ = V * Matrix.diagonal q * Vᵀ := by
    dsimp [M₀]; rw [hS_eq, hAμ_eq]
    calc
      (V * Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹) * Vᵀ) *
          (V * Matrix.diagonal (fun i ↦ d i + μ) * Vᵀ) *
          (V * Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹) * Vᵀ)
        = V * (Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹) * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ d i + μ) * (Vᵀ * V) *
            Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹) * Matrix.diagonal (fun i ↦ d i + μ) *
            Matrix.diagonal (fun i ↦ Real.sqrt (p i)⁻¹)) * Vᵀ := by
          simp only [hVtV, Matrix.mul_one]
      _ = V * Matrix.diagonal q * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            rw [hq_def]
            calc
              Real.sqrt (p i)⁻¹ * (d i + μ) * Real.sqrt (p i)⁻¹
                = (d i + μ) * (Real.sqrt (p i)⁻¹ * Real.sqrt (p i)⁻¹) := by ring
              _ = (d i + μ) * (p i)⁻¹ := by
                  rw [Real.mul_self_sqrt (inv_nonneg.mpr (hp_pos i).le)]
              _ = (d i + μ) / p i := (div_eq_mul_inv _ _).symm
          · simp [hij]
  have hSym : M₀.IsSymm := by
    rw [hM₀_eq]; exact (isHermitian_orthogonal_mul_diagonal V q).isSymm
  have hσ_nn : 0 ≤ eigValOrZero Ahat l := eigValOrZero_nonneg hAhat l
  have hq_lo : ∀ i, μ ≤ q i := fun i ↦ by
    rw [hq_cases]; split_ifs
    · exact le_rfl
    · linarith
  have hq_hi : ∀ i, q i ≤ eigValOrZero Ahat l + μ := fun i ↦ by
    rw [hq_cases]; split_ifs
    · linarith
    · exact le_rfl
  refine ⟨hSym, ?_, ?_, fun hn hSym' ↦ ?_⟩
  · have hμ1 : μ • (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ μ) * Vᵀ := by
      rw [show (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ by
        rw [Matrix.diagonal_one, Matrix.mul_one, hVVt],
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [Matrix.le_iff, hM₀_eq, hμ1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    exact posSemidef_orthogonal_mul_diagonal V fun i ↦ sub_nonneg.mpr (hq_lo i)
  · have hσμ1 : (eigValOrZero Ahat l + μ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        V * Matrix.diagonal (fun _ ↦ eigValOrZero Ahat l + μ) * Vᵀ := by
      rw [show (1 : Matrix (Fin n) (Fin n) ℝ) = V * Matrix.diagonal (fun _ ↦ 1) * Vᵀ by
        rw [Matrix.diagonal_one, Matrix.mul_one, hVVt],
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [Matrix.le_iff, hM₀_eq, hσμ1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    exact posSemidef_orthogonal_mul_diagonal V fun i ↦ sub_nonneg.mpr (hq_hi i)
  · have hσ0 : d ⟨0, hn⟩ = 0 → eigValOrZero Ahat l = 0 := fun hd0 ↦ by
      have hA0 : Ahat = 0 := by
        rw [hA_eq]
        have hdiag0 : Matrix.diagonal d = 0 := by
          ext i j; by_cases hij : i = j
          · subst hij
            have hle0 : d i ≤ d ⟨0, hn⟩ := hd_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
            simp [le_antisymm (hle0.trans_eq hd0) (hd_nn i)]
          · simp [hij]
        rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hA0]
      exact eigValOrZero_zero_matrix n l
    have hatt : ∃ i, q i = eigValOrZero Ahat l + μ := ⟨⟨0, hn⟩, by
      rw [hq_cases]; split_ifs with h0
      · rw [hσ0 h0, zero_add]
      · rfl⟩
    have hSymV : (V * Matrix.diagonal q * Vᵀ).IsSymm := hM₀_eq ▸ hSym
    rw [maxEigenvalue_congr hSym' hSymV hM₀_eq]
    exact maxEigenvalue_orthogonal_mul_diagonal hn hVtV hSymV hq_hi hatt

/-- Split symmetric preconditioning `P⁻¹/² * M * P⁻¹/²` using `CFC.sqrt P⁻¹`. -/
noncomputable def symmPrecond {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt P⁻¹ * M * CFC.sqrt P⁻¹

/-- Definitional expansion of `symmPrecond`. -/
theorem symmPrecond_def {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℝ) :
    symmPrecond P M = CFC.sqrt P⁻¹ * M * CFC.sqrt P⁻¹ := by
  rfl

/-- Agreement of `symmPrecond P M` with `Matrix.pcgPrecondMatrix M P⁻¹`. -/
theorem symmPrecond_eq_pcgPrecondMatrix {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℝ) :
    symmPrecond P M = M.pcgPrecondMatrix P⁻¹ := by
  rw [symmPrecond_def, Matrix.pcgPrecondMatrix_def]

/-- Agreement of `symmPrecond P M` with `(CFC.sqrt P)⁻¹ * M * (CFC.sqrt P)⁻¹` when `P` is
positive semidefinite. -/
theorem symmPrecond_eq_inv_sqrt_mul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (M : Matrix (Fin n) (Fin n) ℝ) :
    symmPrecond P M = (CFC.sqrt P)⁻¹ * M * (CFC.sqrt P)⁻¹ := by
  rw [symmPrecond_def, hP.inv_sqrt]

/-- Positive definiteness of `symmPrecond P M` when `P` and `M` are positive definite. -/
theorem posDef_symmPrecond {n : ℕ} {P M : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hM : M.PosDef) : (symmPrecond P M).PosDef := by
  rw [symmPrecond_eq_pcgPrecondMatrix]
  exact Matrix.posDef_pcgPrecondMatrix hM hP.inv

/-- Equality of `Matrix.PosDef.spectralCond` and `Matrix.l2CondNumber` for every real positive
definite matrix. -/
theorem spectralCond_eq_l2CondNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    hM.spectralCond = M.l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  by_cases hne : Nonempty ι
  · have hnormM : hM.isHermitian.isSymm.maxEigenvalue = ‖M‖ :=
      hM.posSemidef.maxEigenvalue_eq_l2_opNorm
    have hnormMinv : hM.inv.isHermitian.isSymm.maxEigenvalue = ‖M⁻¹‖ :=
      hM.inv.posSemidef.maxEigenvalue_eq_l2_opNorm
    rw [Matrix.PosDef.spectralCond_def, Matrix.l2CondNumber_def, ← hnormM, ← hnormMinv,
      hM.maxEigenvalue_inv, div_eq_mul_inv]
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hM0 : M = 0 := Subsingleton.elim M 0
    subst hM0
    rw [Matrix.l2CondNumber_zero, Matrix.PosDef.spectralCond_def,
      Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty, div_zero]

/-- Borel measurability of `M ↦ M.l2CondNumber` on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem measurable_l2CondNumber {n : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.l2CondNumber) := by
  open scoped Matrix.Norms.L2Operator in
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.l2CondNumber) =
      fun M ↦ ‖M‖ * ‖M⁻¹‖ := funext fun _ ↦ Matrix.l2CondNumber_def _
  rw [hfun]
  have hnorm : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) := by
    have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) =
        fun M ↦ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ := by
      funext M; rw [Matrix.l2_opNorm_toEuclideanCLM]
    rw [heq]
    exact continuous_norm.comp Matrix.continuous_toEuclideanCLM
  exact hnorm.measurable.mul (hnorm.measurable.comp TauCeti.measurable_matrix_inv)

private lemma measurable_cfcSqrt_real {n : ℕ} :
    Measurable (CFC.sqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  classical
  let f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    cfc (fun x : ℝ ↦ ((NNReal.sqrt x.toNNReal : NNReal) : ℝ))
  have hpiece : (CFC.sqrt : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef}.piecewise f 0 := by
    funext A
    by_cases hA : A.PosSemidef
    · rw [Set.piecewise_eq_of_mem _ _ _ hA]
      dsimp [f]
      rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA.nonneg]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hA, Pi.zero_apply]
      have hnot : ¬ (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A := fun hle ↦
        hA (Matrix.nonneg_iff_posSemidef.mp hle)
      rw [CFC.sqrt_eq_cfc, cfc_apply_of_not_predicate A hnot]
  rw [hpiece]
  have hf : Measurable f := TauCeti.measurable_matrix_cfc
    (NNReal.continuous_coe.comp (NNReal.continuous_sqrt.comp continuous_real_toNNReal))
  exact hf.piecewise isClosed_setOfPred_posSemidef.measurableSet measurable_const

/-- Joint Borel measurability of `(P, M) ↦ symmPrecond P M`. -/
@[fun_prop]
theorem measurable_symmPrecond {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      symmPrecond p.1 p.2) := by
  have hfun : (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      symmPrecond p.1 p.2) =
      fun p ↦ CFC.sqrt p.1⁻¹ * p.2 * CFC.sqrt p.1⁻¹ :=
    funext fun _ ↦ symmPrecond_def _ _
  rw [hfun]
  have hS : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      CFC.sqrt p.1⁻¹) :=
    measurable_cfcSqrt_real.comp (TauCeti.measurable_matrix_inv.comp measurable_fst)
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_mul.comp (hS.prodMk measurable_snd)).prodMk hS)

/-- Borel measurability of `P ↦ (symmPrecond P M).l2CondNumber` for any fixed matrix `M`. -/
theorem measurable_l2CondNumber_symmPrecond {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun P : Matrix (Fin n) (Fin n) ℝ ↦ (symmPrecond P M).l2CondNumber) := by
  have hS : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ ↦ CFC.sqrt P⁻¹) :=
    measurable_cfcSqrt_real.comp TauCeti.measurable_matrix_inv
  have hmul : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ ↦ symmPrecond P M) := by
    have hfun : (fun P : Matrix (Fin n) (Fin n) ℝ ↦ symmPrecond P M) =
        fun P ↦ CFC.sqrt P⁻¹ * M * CFC.sqrt P⁻¹ := funext fun _ ↦ symmPrecond_def _ _
    rw [hfun]
    exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hS.prodMk measurable_const)).prodMk hS)
  exact measurable_l2CondNumber.comp hmul

end NystromPrecond

end Papers.arxiv_2110_02820
