module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2102_08048.Defs
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Exterior Point Optimization Model, Postprocessing, and Normal-Cone Transversality

This module formalizes the exterior point optimization model for completely positive
factorization, its distance and singular-value representations, Procrustes postprocessing error
bounds, and normal-cone transversality theory from Zhenyue Zhang and Bingjie Li, *Exterior Point
Method for Completely Positive Factorization* (`arXiv:2102.08048v1`), under standard Lean axioms.

## Main declarations

- `mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet`, `rank_eq_card_iff_mulVec_injective`,
  `eq_mul_transpose_self_iff_exists_rowOrthonormal`,
  `existsUnique_rowOrthonormal_of_eq_mul_transpose_self`, `isCPFFactor_iff_exists_rowOrthonormal`,
  `nonempty_rowOrthonormal_inter_nonnegImage_of_cpRank_le`.
- `infDist_rowOrthonormalSet_sq_eq_sum_singularValue`, `infDist_nonneg_eq_norm_negPart`,
  `div_spectralNorm_le_infDist_nonnegImageSet`, `frobenius_norm_mul_transpose_sub_one_sq`,
  `rowNormalizedFactor`, `one_div_spectralNorm_rowNormalizedFactor_sq_le`, `epmObj_eq_zero_iff`,
  `isMinOn_epmObj_univ_iff`.
- `mul_transpose_mem_metricProjSet_rowOrthonormalSet`, `postprocessing_residual_eq`,
  `norm_sub_posPart_mul_transpose_le`,
  `norm_sub_posPart_mul_transpose_le_of_mem_rowOrthonormalSet`, `maxAbsEntry`, `walsh64Matrix`,
  `not_postprocessing_bound_maxAbsEntry_walsh64`.
- `innerFrechetNormalCone_rowOrthonormalSet`, `innerLimitingNormalCone_rowOrthonormalSet`,
  `innerFrechetNormalCone_nonnegImageSet`, `innerLimitingNormalCone_nonnegImageSet`,
  `IntersectsTransversallyAt`, `prop_QP_iff_rectangular`, `prop_QP_iff_square`,
  `not_prop_QP_iff_rectangular_fin2_fin3`, `sec1_nonTransversality_instance`.

## Formalization Notes

- **Section 3.4 postprocessing bound**: proved with `Matrix.spectralNorm N`
  (`N = negPart (W * X)`) and refuted for `maxAbsEntry N` on `Fin 6 → ZMod 2`
  (`not_postprocessing_bound_maxAbsEntry_walsh64`).
- **Appendix A (Proposition 4, `\label{prop:QP}`)**: for $r < r_+$, $S Q = W^T Y$ requires both
  $S = W^T Y Q^T$
  and $W^T Y Q^T Q = W^T Y$ (`prop_QP_iff_rectangular`, `not_prop_QP_iff_rectangular_fin2_fin3`).
-/

public section

namespace Papers.arxiv_2102_08048

open Filter Matrix Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix Pointwise

/-! ### Orthogonal Transformation of Symmetric and Completely Positive Factorizations -/

section OrthogonalFactorization
/-- Membership in `rowOrthonormalSet r rPlus` is equivalent to `Qᵀ ∈ stiefelMatrixSet rPlus r`. -/
theorem mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet
    {r rPlus : Type*} [DecidableEq r] [Fintype rPlus] {Q : Matrix r rPlus ℝ} :
    Q ∈ rowOrthonormalSet r rPlus ↔ Qᵀ ∈ Matrix.stiefelMatrixSet rPlus r := by
  rw [mem_rowOrthonormalSet_iff_isOrthonormalCols, Matrix.mem_stiefelMatrixSet_iff]
/-- Full column rank `W.rank = Fintype.card r` is equivalent to injectivity of `W.mulVec`. -/
theorem rank_eq_card_iff_mulVec_injective {n r : Type*} [Fintype r] (W : Matrix n r ℝ) :
    W.rank = Fintype.card r ↔ Function.Injective W.mulVec := by
  classical
  rw [Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot, LinearMap.ker_eq_bot]
  refine ⟨fun hinj x y hxy ↦ congrArg WithLp.ofLp (hinj (by ext i; exact congr_fun hxy i)),
    fun hinj x y hxy ↦ ?_⟩
  have hv : W *ᵥ x.ofLp = W *ᵥ y.ofLp := by ext i; exact congr_fun (congrArg WithLp.ofLp hxy) i
  ext j; exact congr_fun (hinj hv) j
private lemma dotProduct_mulVec_transpose {n r : Type*} [Fintype n] [Fintype r]
    (v : r → ℝ) (W : Matrix n r ℝ) (u : n → ℝ) : (W *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (Wᵀ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma mul_left_cancel_of_mulVec_injective {n r k : Type*} [Fintype r]
    {W : Matrix n r ℝ} (hW : Function.Injective W.mulVec) {M₁ M₂ : Matrix r k ℝ}
    (h : W * M₁ = W * M₂) : M₁ = M₂ := by
  ext i j
  have hj : W *ᵥ (fun i' ↦ M₁ i' j) = W *ᵥ (fun i' ↦ M₂ i' j) := by
    ext l; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun h l) j
  exact congr_fun (hW hj) i
private lemma mul_transpose_right_cancel_of_mulVec_injective {n r k : Type*} [Fintype r]
    {W : Matrix n r ℝ} (hW : Function.Injective W.mulVec) {M₁ M₂ : Matrix k r ℝ}
    (h : M₁ * Wᵀ = M₂ * Wᵀ) : M₁ = M₂ := by
  have ht : W * M₁ᵀ = W * M₂ᵀ := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h
  simpa using congrArg Matrix.transpose (mul_left_cancel_of_mulVec_injective hW ht)
private lemma mulVec_transpose_mul_self_bijective_of_injective {n r : Type*} [Fintype n]
    [Fintype r] {W : Matrix n r ℝ} (hW : Function.Injective W.mulVec) :
    Function.Bijective (Wᵀ * W).mulVec := by
  have hinj : Function.Injective (Wᵀ * W).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv0 : (Wᵀ * W) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    have hdot : (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = 0 := by
      rw [dotProduct_mulVec_transpose v W (W *ᵥ v), Matrix.mulVec_mulVec, hv0, dotProduct_zero]
    exact hW (by simpa using dotProduct_self_eq_zero.mp hdot)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Full-column-rank symmetric factorization equivalence (in terms of `Function.Injective`). -/
theorem eq_mul_transpose_self_iff_exists_rowOrthonormal_of_injective
    {n r rPlus : Type*} [Finite n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {A : Matrix n n ℝ} {W : Matrix n r ℝ} (hA : A = W * Wᵀ) (hW : Function.Injective W.mulVec)
    (B : Matrix n rPlus ℝ) : A = B * Bᵀ ↔ ∃ Q ∈ rowOrthonormalSet r rPlus, B = W * Q := by
  cases nonempty_fintype n
  constructor
  · intro hB
    have hBB : B * Bᵀ = W * Wᵀ := hB.symm.trans hA
    have hker : ∀ x : n → ℝ, Wᵀ *ᵥ x = 0 → Bᵀ *ᵥ x = 0 := fun x hx ↦
      dotProduct_self_eq_zero.mp <| by
        rw [dotProduct_mulVec_transpose x Bᵀ (Bᵀ *ᵥ x), Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hBB, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
          dotProduct_zero]
    choose q hq using fun j : rPlus ↦
      (mulVec_transpose_mul_self_bijective_of_injective hW).2 (Wᵀ *ᵥ B.col j)
    let Q : Matrix r rPlus ℝ := Matrix.of fun i j ↦ q j i
    have hsub : ∀ j : rPlus, (W * Q - B).col j = W *ᵥ q j - B.col j := fun j ↦ by
      ext l; simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hWtE : ∀ j : rPlus, Wᵀ *ᵥ (W * Q - B).col j = 0 := fun j ↦ by
      rw [hsub j, Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero]; exact hq j
    have hBWQ : B = W * Q := by
      symm; rw [← sub_eq_zero]; ext i j
      let e : n → ℝ := (W * Q - B).col j
      have hWq : (W *ᵥ q j) ⬝ᵥ e = 0 := by
        rw [dotProduct_mulVec_transpose (q j) W e, hWtE j, dotProduct_zero]
      have hBj : B.col j ⬝ᵥ e = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun (hker e (hWtE j)) j
      have he0 : e ⬝ᵥ e = 0 := by
        calc e ⬝ᵥ e = (W *ᵥ q j - B.col j) ⬝ᵥ e := by
              change (W * Q - B).col j ⬝ᵥ e = _; rw [hsub j]
          _ = 0 := by rw [sub_dotProduct, hWq, hBj, sub_zero]
      exact congr_fun (dotProduct_self_eq_zero.mp he0) i
    have h1 : (W * (Q * Qᵀ)) * Wᵀ = (W * (1 : Matrix r r ℝ)) * Wᵀ := by
      calc (W * (Q * Qᵀ)) * Wᵀ = (W * Q) * (W * Q)ᵀ := by
            rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (W * (1 : Matrix r r ℝ)) * Wᵀ := by rw [← hBWQ, hBB, Matrix.mul_one]
    exact ⟨Q, mem_rowOrthonormalSet_iff.mpr (mul_left_cancel_of_mulVec_injective hW
      (mul_transpose_right_cancel_of_mulVec_injective hW h1)), hBWQ⟩
  · rintro ⟨Q, hQ, rfl⟩
    rw [hA, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      mem_rowOrthonormalSet_iff.mp hQ, Matrix.one_mul]

/-- Full-column-rank symmetric factorization equivalence. -/
theorem eq_mul_transpose_self_iff_exists_rowOrthonormal
    {n r rPlus : Type*} [Finite n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {A : Matrix n n ℝ} {W : Matrix n r ℝ} (hA : A = W * Wᵀ) (hW : W.rank = Fintype.card r)
    (B : Matrix n rPlus ℝ) : A = B * Bᵀ ↔ ∃ Q ∈ rowOrthonormalSet r rPlus, B = W * Q :=
  eq_mul_transpose_self_iff_exists_rowOrthonormal_of_injective hA
    ((rank_eq_card_iff_mulVec_injective W).mp hW) B

/-- Uniqueness of the row-orthonormal transformation `Q` satisfying `B = W * Q`. -/
theorem existsUnique_rowOrthonormal_of_eq_mul_transpose_self
    {n r rPlus : Type*} [Finite n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {A : Matrix n n ℝ} {W : Matrix n r ℝ} {B : Matrix n rPlus ℝ}
    (hA : A = W * Wᵀ) (hW : W.rank = Fintype.card r) (hB : A = B * Bᵀ) :
    ∃! Q : Matrix r rPlus ℝ, Q ∈ rowOrthonormalSet r rPlus ∧ B = W * Q := by
  have hinj := (rank_eq_card_iff_mulVec_injective W).mp hW
  obtain ⟨Q, hQ, hBQ⟩ := (eq_mul_transpose_self_iff_exists_rowOrthonormal hA hW B).mp hB
  exact ⟨Q, ⟨hQ, hBQ⟩, fun Q' ⟨_, hBQ'⟩ ↦
    mul_left_cancel_of_mulVec_injective hinj (hBQ'.symm.trans hBQ)⟩

/-- Row-orthonormal characterization of `IsCPFFactor A B` from a full-column-rank factor `W`. -/
theorem isCPFFactor_iff_exists_rowOrthonormal
    {n r rPlus : Type*} [Finite n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {A : Matrix n n ℝ} {W : Matrix n r ℝ} (hA : A = W * Wᵀ) (hW : W.rank = Fintype.card r)
    (B : Matrix n rPlus ℝ) :
    IsCPFFactor A B ↔ ∃ Q ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W, B = W * Q := by
  rw [isCPFFactor_iff, eq_mul_transpose_self_iff_exists_rowOrthonormal hA hW B]
  exact ⟨fun ⟨hBnn, Q, hQ, hBQ⟩ ↦ ⟨Q, ⟨hQ, mem_nonnegImageSet_iff.mpr (hBQ ▸ hBnn)⟩, hBQ⟩,
    fun ⟨Q, ⟨hQ, hP⟩, hBQ⟩ ↦ ⟨hBQ.symm ▸ mem_nonnegImageSet_iff.mp hP, Q, hQ, hBQ⟩⟩

/-- Existence of an `rPlus`-column CPF factor when `A.completelyPositiveRank ≤ |rPlus|`. -/
theorem exists_isCPFFactor_of_cpRank_le {n rPlus : Type*} [Fintype rPlus]
    {A : Matrix n n ℝ} (hcp : A.IsCompletelyPositiveMatrix)
    (hr : A.completelyPositiveRank ≤ Fintype.card rPlus) :
    ∃ B : Matrix n rPlus ℝ, IsCPFFactor A B := by
  obtain ⟨B₀, hB₀nn, hB₀A⟩ := (Matrix.completelyPositiveRank_le_iff hcp).mp hr
  let e : rPlus ≃ Fin (Fintype.card rPlus) := Fintype.equivFin rPlus
  refine ⟨B₀.submatrix id e, isCPFFactor_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.isEntrywiseNonneg_iff] at hB₀nn ⊢; exact fun i j ↦ hB₀nn i (e j)
  · rw [hB₀A]; ext i l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact (Equiv.sum_comp e fun j ↦ B₀ i j * B₀ l j).symm

/-- Nonemptiness of `rowOrthonormalSet ∩ nonnegImageSet` when `cpRank(A) ≤ |rPlus|`. -/
theorem nonempty_rowOrthonormal_inter_nonnegImage_of_cpRank_le
    {n r rPlus : Type*} [Finite n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {A : Matrix n n ℝ} {W : Matrix n r ℝ} (hcp : A.IsCompletelyPositiveMatrix)
    (hA : A = W * Wᵀ) (hW : W.rank = Fintype.card r)
    (hr : A.completelyPositiveRank ≤ Fintype.card rPlus) :
    (rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W).Nonempty := by
  obtain ⟨B, hB⟩ := exists_isCPFFactor_of_cpRank_le (rPlus := rPlus) hcp hr
  obtain ⟨Q, hQ, _⟩ := (isCPFFactor_iff_exists_rowOrthonormal hA hW B).mp hB; exact ⟨Q, hQ⟩
end OrthogonalFactorization

/-! ### Distances, Singular-Value Identities, Row Normalization, and Zero Set -/

section DistancesAndObjective
private noncomputable def transposeLIE (r rPlus : Type*) [Fintype r] [Fintype rPlus] :
    Matrix r rPlus ℝ ≃ₗᵢ[ℝ] Matrix rPlus r ℝ :=
  { Matrix.transposeLinearEquiv r rPlus ℝ ℝ with
    norm_map' := fun X ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]; exact Finset.sum_comm) }
@[simp] private lemma transposeLIE_apply {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (X : Matrix r rPlus ℝ) : transposeLIE r rPlus X = Xᵀ := rfl
@[simp] private lemma transposeLIE_symm_apply {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (Y : Matrix rPlus r ℝ) : (transposeLIE r rPlus).symm Y = Yᵀ := rfl
private lemma transposeLIE_preimage_stiefel (r rPlus : Type*) [Fintype r] [DecidableEq r]
    [Fintype rPlus] :
    (transposeLIE r rPlus) ⁻¹' Matrix.stiefelMatrixSet rPlus r = rowOrthonormalSet r rPlus :=
  Set.ext fun _ ↦ mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet.symm
private lemma transposeLIE_image_rowOrthonormalSet (r rPlus : Type*) [Fintype r] [DecidableEq r]
    [Fintype rPlus] :
    (transposeLIE r rPlus) '' rowOrthonormalSet r rPlus = Matrix.stiefelMatrixSet rPlus r := by
  ext B; simp only [Set.mem_image, transposeLIE_apply]
  refine ⟨fun ⟨Q, hQ, hBQ⟩ ↦ hBQ ▸ mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet.mp hQ,
    fun hB ↦ ⟨Bᵀ, ?_, Matrix.transpose_transpose B⟩⟩
  rwa [mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet, Matrix.transpose_transpose]

/-- `rowOrthonormalSet r rPlus` is nonempty iff `Fintype.card r ≤ Fintype.card rPlus`. -/
theorem rowOrthonormalSet_nonempty_iff (r rPlus : Type*) [Fintype r] [DecidableEq r]
    [Fintype rPlus] :
    (rowOrthonormalSet r rPlus).Nonempty ↔ Fintype.card r ≤ Fintype.card rPlus := by
  rw [← Matrix.stiefelMatrixSet_nonempty_iff rPlus r,
    ← transposeLIE_image_rowOrthonormalSet r rPlus, Set.image_nonempty]

/-- `rowOrthonormalSet r rPlus` is closed in the Frobenius norm topology. -/
theorem isClosed_rowOrthonormalSet (r rPlus : Type*) [Finite r] [DecidableEq r] [Fintype rPlus] :
    IsClosed (rowOrthonormalSet r rPlus) := by
  cases nonempty_fintype r; rw [← transposeLIE_preimage_stiefel r rPlus]
  exact (Matrix.isClosed_stiefelMatrixSet rPlus r).preimage (transposeLIE r rPlus).continuous

/-- `rowOrthonormalSet r rPlus` is compact in the Frobenius norm topology. -/
theorem isCompact_rowOrthonormalSet (r rPlus : Type*) [Finite r] [DecidableEq r] [Fintype rPlus] :
    IsCompact (rowOrthonormalSet r rPlus) := by
  cases nonempty_fintype r
  have heq : rowOrthonormalSet r rPlus =
      (transposeLIE r rPlus).symm '' Matrix.stiefelMatrixSet rPlus r := by
    ext Q; refine ⟨fun hQ ↦ ⟨Qᵀ, mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet.mp hQ,
      (transposeLIE_symm_apply Qᵀ).trans (Matrix.transpose_transpose Q)⟩, ?_⟩
    rintro ⟨B, hB, rfl⟩
    rwa [transposeLIE_symm_apply, mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet,
      Matrix.transpose_transpose]
  exact heq ▸ (Matrix.isCompact_stiefelMatrixSet rPlus r).image
    (transposeLIE r rPlus).symm.continuous

/-- The zero matrix belongs to `nonnegImageSet rPlus W`. -/
theorem zero_mem_nonnegImageSet {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ) :
    (0 : Matrix r rPlus ℝ) ∈ nonnegImageSet rPlus W := by
  rw [mem_nonnegImageSet_iff, Matrix.mul_zero, Matrix.isEntrywiseNonneg_iff]
  exact fun _ _ ↦ le_rfl
/-- `nonnegImageSet rPlus W` is always nonempty. -/
theorem nonnegImageSet_nonempty {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ) :
    (nonnegImageSet rPlus W).Nonempty := ⟨0, zero_mem_nonnegImageSet W⟩
/-- `nonnegImageSet rPlus W` is convex. -/
theorem convex_nonnegImageSet {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ) :
    Convex ℝ (nonnegImageSet rPlus W) := by
  intro P₁ h₁ P₂ h₂ a b ha hb _
  rw [mem_nonnegImageSet_iff, Matrix.isEntrywiseNonneg_iff] at h₁ h₂ ⊢
  intro i j
  rw [show (W * (a • P₁ + b • P₂)) i j = a * (W * P₁) i j + b * (W * P₂) i j by
    simp [Matrix.mul_add, Matrix.mul_smul]]
  exact add_nonneg (mul_nonneg ha (h₁ i j)) (mul_nonneg hb (h₂ i j))
/-- `nonnegImageSet rPlus W` is closed in the product / Frobenius topology. -/
theorem isClosed_nonnegImageSet {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ) :
    IsClosed (nonnegImageSet rPlus W) := by
  rw [show nonnegImageSet rPlus W =
      ⋂ i : n, ⋂ j : rPlus, {P : Matrix r rPlus ℝ | 0 ≤ ∑ l : r, W i l * P l j} by
    ext P; simp [mem_nonnegImageSet_iff, Matrix.isEntrywiseNonneg_iff, Matrix.mul_apply]]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
private lemma mem_metricProjSet_rowOrthonormalSet_iff_transpose
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus] {X Q : Matrix r rPlus ℝ} :
    Q ∈ NormedSpace.metricProjSet (rowOrthonormalSet r rPlus) X ↔
      Qᵀ ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet rPlus r) Xᵀ := by
  rw [NormedSpace.mem_metricProjSet_iff, NormedSpace.mem_metricProjSet_iff,
    mem_rowOrthonormalSet_iff_transpose_mem_stiefelMatrixSet,
    ← transposeLIE_image_rowOrthonormalSet r rPlus]
  have hiso : Isometry (transposeLIE r rPlus) := (transposeLIE r rPlus).isometry
  have hd : dist Xᵀ Qᵀ = dist X Q := hiso.dist_eq X Q
  have hinf : Metric.infDist (transposeLIE r rPlus X)
      (transposeLIE r rPlus '' rowOrthonormalSet r rPlus) =
      Metric.infDist X (rowOrthonormalSet r rPlus) := Metric.infDist_image hiso
  rw [transposeLIE_apply] at hinf; rw [hd, hinf]
/-- Attainment of `Metric.infDist X (rowOrthonormalSet r rPlus)` when `|r| ≤ |rPlus|`. -/
theorem metricProjSet_rowOrthonormalSet_nonempty
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus]
    (hcard : Fintype.card r ≤ Fintype.card rPlus) (X : Matrix r rPlus ℝ) :
    (NormedSpace.metricProjSet (rowOrthonormalSet r rPlus) X).Nonempty := by
  obtain ⟨B, hB⟩ := Matrix.metricProjSet_stiefelMatrixSet_nonempty hcard Xᵀ
  refine ⟨Bᵀ, ?_⟩
  rwa [mem_metricProjSet_rowOrthonormalSet_iff_transpose, Matrix.transpose_transpose]

/-- `nonnegImageSet rPlus W` is a Chebyshev set in the Frobenius norm. -/
theorem isChebyshev_nonnegImageSet {n r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (W : Matrix n r ℝ) : NormedSpace.IsChebyshev (nonnegImageSet rPlus W) := by
  rw [NormedSpace.isChebyshev_iff_isProximinal_and_subsingleton]
  refine ⟨(isClosed_nonnegImageSet W).isProximinal (nonnegImageSet_nonempty W),
    fun X P₁ h₁ P₂ h₂ ↦ ?_⟩
  obtain ⟨hP₁, hd₁⟩ := NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp h₁
  obtain ⟨hP₂, hd₂⟩ := NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp h₂
  have hmid_mem : (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂ ∈ nonnegImageSet rPlus W :=
    convex_nonnegImageSet (rPlus := rPlus) W hP₁ hP₂ (by positivity) (by positivity) (by norm_num)
  have hmid_le : Metric.infDist X (nonnegImageSet rPlus W) ≤
      ‖X - ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂)‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hmid_mem
  have hsum : (X - P₁) + (X - P₂) = (2 : ℝ) • (X - ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂)) := by
    ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  have hdiff : (X - P₁) - (X - P₂) = P₂ - P₁ := by abel
  have hpar : ‖(X - P₁) + (X - P₂)‖ ^ 2 + ‖(X - P₁) - (X - P₂)‖ ^ 2 =
      2 * (‖X - P₁‖ ^ 2 + ‖X - P₂‖ ^ 2) := by
    linarith [norm_add_sq_real (X - P₁) (X - P₂), norm_sub_sq_real (X - P₁) (X - P₂)]
  rw [hsum, norm_smul, Real.norm_of_nonneg (by positivity), hdiff, hd₁, hd₂] at hpar
  have hsq_mid := (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr hmid_le
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by nlinarith) (sq_nonneg _))))).symm

/-- Attainment of `Metric.infDist X (nonnegImageSet rPlus W)` via `NormedSpace.metricProjSet`. -/
theorem metricProjSet_nonnegImageSet_nonempty {n r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) :
    (NormedSpace.metricProjSet (nonnegImageSet rPlus W) X).Nonempty :=
  (isChebyshev_nonnegImageSet W).isProximinal X

/-- Exact singular-value formula $d^2(X, \mathbb{Q}) = \sum_{k=1}^r (1 - \sigma_k(X))^2$. -/
theorem infDist_rowOrthonormalSet_sq_eq_sum_singularValue
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus]
    (hcard : Fintype.card r ≤ Fintype.card rPlus) (X : Matrix r rPlus ℝ) :
    Metric.infDist X (rowOrthonormalSet r rPlus) ^ 2 =
      ∑ k : Fin (Fintype.card r), (1 - X.singularValue k) ^ 2 := by
  obtain ⟨U, V, hU, hV, hVVt, hXt, _⟩ := Matrix.exists_thinSVD_of_card_le hcard Xᵀ
  let σ : Fin (Fintype.card r) → ℝ := fun k ↦ Xᵀ.toEuclideanLin.singularValues k
  have hproj : U * Vᵀ ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet rPlus r) Xᵀ :=
    Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
      (fun k ↦ Xᵀ.toEuclideanLin.singularValues_nonneg k) hXt
  have hQproj : (U * Vᵀ)ᵀ ∈ NormedSpace.metricProjSet (rowOrthonormalSet r rPlus) X := by
    rwa [mem_metricProjSet_rowOrthonormalSet_iff_transpose, Matrix.transpose_transpose]
  rw [← (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hQproj).2]
  have hnorm_tr : ‖X - (U * Vᵀ)ᵀ‖ = ‖Xᵀ - U * Vᵀ‖ := by
    have h := ((transposeLIE r rPlus).norm_map (X - (U * Vᵀ)ᵀ)).symm
    rwa [transposeLIE_apply, Matrix.transpose_sub, Matrix.transpose_transpose] at h
  have hdiff : Xᵀ - U * Vᵀ = U * Matrix.diagonal (fun k ↦ σ k - 1) * Vᵀ := by
    conv_lhs => rw [hXt]
    conv_lhs => rhs; rw [show U * Vᵀ =
      U * Matrix.diagonal (fun _ : Fin (Fintype.card r) ↦ (1 : ℝ)) * Vᵀ by
        rw [Matrix.diagonal_one, Matrix.mul_one]]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hnorm_tr, hdiff, hV.frobenius_norm_mul_transpose_right, hU.frobenius_norm_mul_left_eq,
    frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Matrix.diagonal_apply_ne' _ hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.diagonal_apply_eq,
    show σ k = X.singularValue k by
      rw [← Matrix.singularValue_transpose X k, Matrix.singularValue_def]]
  ring

/-- The Frobenius distance between `M` and `posPart M` equals `‖negPart M‖`. -/
@[simp] theorem norm_posPart_sub_self {n rPlus : Type*} [Fintype n] [Fintype rPlus]
    (M : Matrix n rPlus ℝ) : ‖posPart M - M‖ = ‖negPart M‖ := by
  have h : posPart M - M = -negPart M := by
    calc posPart M - M = posPart M - (posPart M + negPart M) := by rw [posPart_add_negPart]
      _ = -negPart M := by abel
  rw [h, norm_neg]

private lemma norm_sub_posPart_sq_add_negPart_sq_le {n rPlus : Type*} [Fintype n] [Fintype rPlus]
    (M : Matrix n rPlus ℝ) {B : Matrix n rPlus ℝ} (hB : B.IsEntrywiseNonneg) :
    ‖B - posPart M‖ ^ 2 + ‖negPart M‖ ^ 2 ≤ ‖B - M‖ ^ 2 := by
  rw [Matrix.isEntrywiseNonneg_iff] at hB
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, posPart_apply, negPart_apply]
  rcases le_total (M i j) 0 with hm | hm
  · rw [max_eq_right hm, min_eq_left hm, sub_zero]; nlinarith [hB i j]
  · rw [max_eq_left hm, min_eq_right hm]; linarith

/-- Every entrywise nonnegative matrix `B` satisfies `‖negPart M‖ ≤ ‖B - M‖`. -/
theorem norm_negPart_le_norm_sub_of_nonneg {n rPlus : Type*} [Fintype n] [Fintype rPlus]
    (M : Matrix n rPlus ℝ) {B : Matrix n rPlus ℝ} (hB : B.IsEntrywiseNonneg) :
    ‖negPart M‖ ≤ ‖B - M‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [norm_sub_posPart_sq_add_negPart_sq_le M hB, sq_nonneg ‖B - posPart M‖])

/-- `posPart M` is the unique Frobenius metric projection of `M` onto nonneg matrices. -/
theorem metricProjSet_nonneg_eq_singleton_posPart {n rPlus : Type*} [Fintype n] [Fintype rPlus]
    (M : Matrix n rPlus ℝ) :
    NormedSpace.metricProjSet {B : Matrix n rPlus ℝ | B.IsEntrywiseNonneg} M = {posPart M} := by
  have hne : ({B : Matrix n rPlus ℝ | B.IsEntrywiseNonneg}).Nonempty :=
    ⟨posPart M, isEntrywiseNonneg_posPart M⟩
  ext B; rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne, Set.mem_singleton_iff]
  refine ⟨fun ⟨hB, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ‖M - B‖ ≤ ‖negPart M‖ := by
      simpa [norm_sub_rev M (posPart M), norm_posPart_sub_self] using
        hle (posPart M) (isEntrywiseNonneg_posPart M)
    have hsq := norm_sub_posPart_sq_add_negPart_sq_le M hB; rw [norm_sub_rev B M] at hsq
    have hsq1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith) (sq_nonneg _))))
  · subst h; refine ⟨isEntrywiseNonneg_posPart M, fun Z hZ ↦ ?_⟩
    rw [norm_sub_rev M (posPart M), norm_posPart_sub_self, norm_sub_rev M Z]
    exact norm_negPart_le_norm_sub_of_nonneg M hZ

/-- The Frobenius distance from `M` to `{B | B.IsEntrywiseNonneg}` equals `‖negPart M‖`. -/
theorem infDist_nonneg_eq_norm_negPart {n rPlus : Type*} [Fintype n] [Fintype rPlus]
    (M : Matrix n rPlus ℝ) :
    Metric.infDist M {B : Matrix n rPlus ℝ | B.IsEntrywiseNonneg} = ‖negPart M‖ := by
  have hmem : posPart M ∈
      NormedSpace.metricProjSet {B : Matrix n rPlus ℝ | B.IsEntrywiseNonneg} M := by
    rw [metricProjSet_nonneg_eq_singleton_posPart]; exact Set.mem_singleton _
  rw [← (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hmem).2,
    norm_sub_rev M (posPart M), norm_posPart_sub_self]

/-- Multiplicative lower bound for `d(X, \mathbb{P})`. -/
theorem norm_negPart_mul_le_spectralNorm_mul_infDist
    {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) :
    ‖negPart (W * X)‖ ≤ Matrix.spectralNorm W * Metric.infDist X (nonnegImageSet rPlus W) := by
  obtain ⟨P, hP⟩ := metricProjSet_nonnegImageSet_nonempty W X
  obtain ⟨hPmem, hPdist⟩ := NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hP
  rw [← hPdist, norm_sub_rev X P]
  exact (norm_negPart_le_norm_sub_of_nonneg (W * X) (mem_nonnegImageSet_iff.mp hPmem)).trans
    (Matrix.mul_sub W P X ▸ Matrix.frobenius_norm_mul_le_spectralNorm_mul W (P - X))

/-- Distance lower bound $d(X, \mathbb{P}) \ge \|(W X)_-\|_F / \|W\|_2$ when $\|W\|_2 > 0$. -/
theorem div_spectralNorm_le_infDist_nonnegImageSet
    {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {W : Matrix n r ℝ} (hW : 0 < Matrix.spectralNorm W) (X : Matrix r rPlus ℝ) :
    ‖negPart (W * X)‖ / Matrix.spectralNorm W ≤ Metric.infDist X (nonnegImageSet rPlus W) :=
  (div_le_iff₀ hW).mpr (by rw [mul_comm]; exact norm_negPart_mul_le_spectralNorm_mul_infDist W X)

/-- Quartic singular-value identity $\|X X^T - I_r\|_F^2 = \sum_{i=1}^r (1 - \sigma_i(X)^2)^2$. -/
theorem frobenius_norm_mul_transpose_sub_one_sq
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus]
    (X : Matrix r rPlus ℝ) :
    ‖X * Xᵀ - 1‖ ^ 2 = ∑ i : Fin (Fintype.card r), (1 - X.singularValue i ^ 2) ^ 2 := by
  let T := Xᵀ.toEuclideanLin
  let e := T.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  let U : Matrix r (Fin (Fintype.card r)) ℝ := Matrix.of fun j i ↦ (e i).ofLp j
  have hU : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| Matrix.ext fun i₁ i₂ ↦ by
    have h := (orthonormal_iff_ite.mp e.orthonormal) i₁ i₂; rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, RCLike.inner_apply, mul_comm] using h
  have hUUt : U * Uᵀ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    have h := e.sum_inner_mul_inner (EuclideanSpace.single j₁ (1 : ℝ))
      (EuclideanSpace.single j₂ (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.single_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, U, mul_comm, eq_comm] using h
  have he_eq : ∀ i : Fin (Fintype.card r),
      e i = T.rightSingularBasis ⟨i.1, by simp [finrank_euclideanSpace]⟩ := fun i ↦ by
    simp only [e, OrthonormalBasis.reindex_apply, finCongr_symm]
    exact congrArg T.rightSingularBasis (Fin.ext rfl)
  have hadj : LinearMap.adjoint T ∘ₗ T = (X * Xᵀ).toEuclideanLin := by
    have h1 : LinearMap.adjoint T = X.toEuclideanLin := LinearMap.ext fun y ↦
      ext_inner_left ℝ fun z ↦ by
        rw [LinearMap.adjoint_inner_right]
        simp only [T, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        change y.ofLp ⬝ᵥ (Xᵀ *ᵥ z.ofLp) = (X *ᵥ y.ofLp) ⬝ᵥ z.ofLp
        rw [dotProduct_comm, dotProduct_mulVec_transpose z.ofLp Xᵀ y.ofLp,
          Matrix.transpose_transpose, dotProduct_comm]
    ext v j; rw [LinearMap.comp_apply, h1]
    change (X *ᵥ (Xᵀ *ᵥ v.ofLp)) j = ((X * Xᵀ) *ᵥ v.ofLp) j; rw [Matrix.mulVec_mulVec]
  let d : Fin (Fintype.card r) → ℝ := fun i ↦ T.singularValues i ^ 2 - 1
  let M : Matrix r r ℝ := X * Xᵀ - 1
  have hdiag : M * U = U * Matrix.diagonal d := Matrix.ext fun j i ↦ by
    have hi := T.adjoint_comp_self_rightSingularBasis ⟨i.1, by simp [finrank_euclideanSpace]⟩
    rw [← he_eq i, hadj] at hi
    have hj : ((X * Xᵀ) *ᵥ (e i).ofLp) j = T.singularValues i ^ 2 * (e i).ofLp j :=
      congr_fun (congrArg WithLp.ofLp hi) j
    have hmul : (M * U) j i = ((X * Xᵀ) *ᵥ (e i).ofLp) j - (e i).ofLp j := by
      dsimp [M]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]; rfl
    rw [hmul, hj, show (U * Matrix.diagonal d) j i = d i * (e i).ofLp j by
      simp [Matrix.mul_diagonal, U, mul_comm]]
    dsimp [d]; ring
  have hdecomp : X * Xᵀ - 1 = U * Matrix.diagonal d * Uᵀ := by
    rw [← hdiag, Matrix.mul_assoc, hUUt, Matrix.mul_one]
  rw [hdecomp, hU.frobenius_norm_mul_transpose_right, hU.frobenius_norm_mul_left_eq,
    frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [Matrix.diagonal_apply_ne' _ hli])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
  have hσ : T.singularValues i = X.singularValue i := by
    rw [← Matrix.singularValue_transpose X i, Matrix.singularValue_def]
  dsimp [d]; rw [hσ]; ring

/-- Quartic singular-value sum factorization
$(1 - \sigma_i^2)^2 = (1 - \sigma_i)^2(1 + \sigma_i)^2$. -/
theorem sum_one_sub_singularValue_sq_sq
    {r rPlus : Type*} [Fintype r] [Fintype rPlus] [DecidableEq rPlus] (X : Matrix r rPlus ℝ) :
    ∑ i : Fin (Fintype.card r), (1 - X.singularValue i ^ 2) ^ 2 =
      ∑ i : Fin (Fintype.card r), (1 - X.singularValue i) ^ 2 * (1 + X.singularValue i) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Row-normalized factor $\tilde{W} = \mathrm{diag}(\|w_1\|_2^{-1}, \dots, \|w_n\|_2^{-1}) W$. -/
noncomputable def rowNormalizedFactor {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (W : Matrix n r ℝ) : Matrix n r ℝ :=
  Matrix.diagonal (fun i ↦ (‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ r)‖)⁻¹) * W
theorem rowNormalizedFactor_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (W : Matrix n r ℝ) : rowNormalizedFactor W =
      Matrix.diagonal (fun i ↦ (‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ r)‖)⁻¹) * W := by rfl
@[simp, grind =]
theorem rowNormalizedFactor_apply {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (W : Matrix n r ℝ) (i : n) (j : r) :
    rowNormalizedFactor W i j = (‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ r)‖)⁻¹ * W i j := by
  rw [rowNormalizedFactor_def, Matrix.diagonal_mul]
/-- If every row of `W` is nonzero, `‖rowNormalizedFactor W‖ ^ 2 = Fintype.card n`. -/
theorem frobenius_norm_rowNormalizedFactor_sq
    {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] {W : Matrix n r ℝ}
    (hW : ∀ i : n, W i ≠ 0) : ‖rowNormalizedFactor W‖ ^ 2 = Fintype.card n := by
  rw [frobenius_norm_sq_eq_sum_sq]
  have hrow : ∀ i : n, ∑ j : r, rowNormalizedFactor W i j ^ 2 = 1 := fun i ↦ by
    let v : EuclideanSpace ℝ r := WithLp.toLp 2 (W i)
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hW i (congrArg WithLp.ofLp h)
    have hsum : ∑ j : r, W i j ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
    calc ∑ j : r, rowNormalizedFactor W i j ^ 2 = (‖v‖⁻¹) ^ 2 * ‖v‖ ^ 2 := by
          rw [← hsum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [rowNormalizedFactor_apply]; ring
      _ = 1 := by field_simp
  simp_rw [hrow]; simp
private lemma frobenius_norm_sq_le_card_mul_spectralNorm_sq
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r] (M : Matrix n r ℝ) :
    ‖M‖ ^ 2 ≤ Fintype.card r * Matrix.spectralNorm M ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  have hcol : ∀ j : r, ∑ i : n, M i j ^ 2 ≤ Matrix.spectralNorm M ^ 2 := fun j ↦ by
    let ej : EuclideanSpace ℝ r := EuclideanSpace.single j 1
    have hsq := (sq_le_sq₀ (norm_nonneg _) (Matrix.spectralNorm_nonneg M)).mpr
      (by simpa [ej] using Matrix.norm_toEuclideanLin_le_spectralNorm M ej)
    have hnorm : ‖M.toEuclideanLin ej‖ ^ 2 = ∑ i : n, M i j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happ : (M.toEuclideanLin ej).ofLp i = M i j := by
        change (M *ᵥ Pi.single j (1 : ℝ)) i = M i j
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j (fun k _ hkj ↦ by
          simp [Pi.single_eq_of_ne hkj]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
      rw [happ, Real.norm_eq_abs, sq_abs]
    rwa [← hnorm]
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)
/-- For row-nonzero `W`, `Fintype.card n ≤ Fintype.card r * Matrix.spectralNorm W̃ ^ 2`. -/
theorem card_le_card_mul_spectralNorm_rowNormalizedFactor_sq
    {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {W : Matrix n r ℝ} (hW : ∀ i : n, W i ≠ 0) :
    (Fintype.card n : ℝ) ≤ Fintype.card r * Matrix.spectralNorm (rowNormalizedFactor W) ^ 2 :=
  frobenius_norm_rowNormalizedFactor_sq hW ▸
    frobenius_norm_sq_le_card_mul_spectralNorm_sq (rowNormalizedFactor W)
/-- Reciprocal spectral-norm bound $1 / \|\tilde{W}\|_2^2 \le r / n$ for row-normalized `W̃`. -/
theorem one_div_spectralNorm_rowNormalizedFactor_sq_le
    {n r : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype r] [DecidableEq r]
    {W : Matrix n r ℝ} (hW : ∀ i : n, W i ≠ 0) :
    1 / Matrix.spectralNorm (rowNormalizedFactor W) ^ 2 ≤
      (Fintype.card r : ℝ) / Fintype.card n := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hle := card_le_card_mul_spectralNorm_rowNormalizedFactor_sq hW
  have hspec_pos : 0 < Matrix.spectralNorm (rowNormalizedFactor W) ^ 2 := by
    by_contra h; rw [le_antisymm (not_lt.mp h) (sq_nonneg _), mul_zero] at hle; linarith
  rw [div_le_div_iff₀ hspec_pos hn]; linarith
/-- Exact zero-set characterization of `epmObj` for `0 < lam`. -/
theorem epmObj_eq_zero_iff {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 < lam) (X : Matrix r rPlus ℝ) :
    epmObj W lam X = 0 ↔ X ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hQ, hP⟩ ↦ epmObj_eq_zero_of_mem_inter hQ hP⟩
  rw [epmObj_def] at h0
  have h1_nn : 0 ≤ (1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 := by positivity
  have h2_nn : 0 ≤ (lam / 2) * ‖negPart (W * X)‖ ^ 2 := by positivity
  exact ⟨mem_rowOrthonormalSet_iff.mpr
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))),
    mem_nonnegImageSet_iff.mpr
      (negPart_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))))⟩
/-- Global minimizers of `epmObj W lam` when `rowOrthonormalSet ∩ nonnegImageSet` is nonempty. -/
theorem isMinOn_epmObj_univ_iff {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hne : (rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W).Nonempty) (X : Matrix r rPlus ℝ) :
    IsMinOn (epmObj W lam) Set.univ X ↔
      X ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W := by
  obtain ⟨Q₀, hQ₀, hP₀⟩ := hne; rw [isMinOn_iff, ← epmObj_eq_zero_iff hlam X]
  refine ⟨fun hmin ↦ le_antisymm ?_ (epmObj_nonneg hlam.le X),
    fun h0 Y _ ↦ h0 ▸ epmObj_nonneg hlam.le Y⟩
  simpa [epmObj_eq_zero_of_mem_inter hQ₀ hP₀] using hmin Q₀ (Set.mem_univ Q₀)
end DistancesAndObjective

/-! ### Procrustes Postprocessing and Walsh–Hadamard Counterexample -/

section Postprocessing
/-- Procrustes metric projection onto `rowOrthonormalSet` from `X = U * diagonal σ * Vᵀ`. -/
theorem mul_transpose_mem_metricProjSet_rowOrthonormalSet
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus]
    {X : Matrix r rPlus ℝ} {U : Matrix r r ℝ} {V : Matrix rPlus r ℝ} {σ : r → ℝ}
    (hU : U ∈ rowOrthonormalSet r r) (hV : V.IsOrthonormalCols) (hσ : ∀ k, 0 ≤ σ k)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) :
    U * Vᵀ ∈ NormedSpace.metricProjSet (rowOrthonormalSet r rPlus) X := by
  have hUUt : U * Uᵀ = 1 := mem_rowOrthonormalSet_iff.mp hU
  have hU_orth : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (mul_eq_one_comm.mp hUUt)
  have hXt : Xᵀ = V * Matrix.diagonal σ * Uᵀ := by
    rw [hX, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [mem_metricProjSet_rowOrthonormalSet_iff_transpose]
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
    Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hV hU_orth hUUt hσ hXt

/-- Exact algebraic decomposition of the truncated CPF residual $A - (W X)_+ (W X)_+^T$. -/
theorem postprocessing_residual_eq {n r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (A : Matrix n n ℝ) (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) :
    A - posPart (W * X) * (posPart (W * X))ᵀ =
      A - (W * X) * (W * X)ᵀ + (W * X) * (negPart (W * X))ᵀ +
        negPart (W * X) * (W * X)ᵀ - negPart (W * X) * (negPart (W * X))ᵀ := by
  rw [eq_sub_of_add_eq (posPart_add_negPart (W * X)), Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub]; abel

/-- Repaired general Frobenius postprocessing error bound with `Matrix.spectralNorm`. -/
theorem norm_sub_posPart_mul_transpose_le
    {n r rPlus : Type*} [Fintype n] [Fintype r] [Fintype rPlus] [DecidableEq rPlus]
    (A : Matrix n n ℝ) (W : Matrix n r ℝ) (X : Matrix r rPlus ℝ) :
    ‖A - posPart (W * X) * (posPart (W * X))ᵀ‖ ≤ ‖A - (W * X) * (W * X)ᵀ‖ +
      (2 * Matrix.spectralNorm (W * X) + Matrix.spectralNorm (negPart (W * X))) *
        ‖negPart (W * X)‖ := by
  classical
  let N := negPart (W * X)
  have hNt : ‖Nᵀ‖ = ‖N‖ := (transposeLIE n rPlus).norm_map N
  have h1 : ‖(W * X) * Nᵀ‖ ≤ Matrix.spectralNorm (W * X) * ‖N‖ :=
    hNt ▸ Matrix.frobenius_norm_mul_le_spectralNorm_mul (W * X) Nᵀ
  have h2 : ‖N * (W * X)ᵀ‖ ≤ Matrix.spectralNorm (W * X) * ‖N‖ :=
    (Matrix.frobenius_norm_mul_le_mul_spectralNorm N (W * X)ᵀ).trans_eq
      (by rw [Matrix.spectralNorm_transpose, mul_comm])
  have h3 : ‖N * Nᵀ‖ ≤ Matrix.spectralNorm N * ‖N‖ :=
    hNt ▸ Matrix.frobenius_norm_mul_le_spectralNorm_mul N Nᵀ
  rw [postprocessing_residual_eq A W X]
  linarith [norm_sub_le (A - (W * X) * (W * X)ᵀ + (W * X) * Nᵀ + N * (W * X)ᵀ) (N * Nᵀ),
    norm_add_le (A - (W * X) * (W * X)ᵀ + (W * X) * Nᵀ) (N * (W * X)ᵀ),
    norm_add_le (A - (W * X) * (W * X)ᵀ) ((W * X) * Nᵀ)]

/-- Repaired row-orthonormal postprocessing error bound when `A = W * Wᵀ` and `Q ∈ Q_r`. -/
theorem norm_sub_posPart_mul_transpose_le_of_mem_rowOrthonormalSet
    {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] [DecidableEq rPlus] {A : Matrix n n ℝ} {W : Matrix n r ℝ}
    {Q : Matrix r rPlus ℝ} (hA : A = W * Wᵀ) (hQ : Q ∈ rowOrthonormalSet r rPlus) :
    ‖A - posPart (W * Q) * (posPart (W * Q))ᵀ‖ ≤
      (2 * Real.sqrt (Matrix.spectralNorm A) + Matrix.spectralNorm (negPart (W * Q))) *
        ‖negPart (W * Q)‖ := by
  have hAWQ : A = (W * Q) * (W * Q)ᵀ := by
    rw [hA, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      mem_rowOrthonormalSet_iff.mp hQ, Matrix.one_mul]
  have hWQ_spec : Matrix.spectralNorm (W * Q) = Matrix.spectralNorm W := by
    simpa [Matrix.transpose_transpose] using
      (mem_rowOrthonormalSet_iff_isOrthonormalCols.mp hQ).spectralNorm_mul_transpose_right W
  have hW_sqrt : Matrix.spectralNorm W = Real.sqrt (Matrix.spectralNorm A) := by
    rw [hA, Matrix.spectralNorm_mul_transpose_self, Real.sqrt_sq (Matrix.spectralNorm_nonneg W)]
  have hgen := norm_sub_posPart_mul_transpose_le A W Q
  rwa [← hAWQ, sub_self, norm_zero, zero_add, hWQ_spec, hW_sqrt] at hgen

/-- Entrywise maximum absolute value $\|M\|_\infty = \max_{i, j} |M_{i j}|$. -/
def maxAbsEntry {m k : Type*} [Fintype m] [Nonempty m] [Fintype k] [Nonempty k]
    (M : Matrix m k ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : m × k ↦ |M p.1 p.2|
theorem maxAbsEntry_def {m k : Type*} [Fintype m] [Nonempty m] [Fintype k] [Nonempty k]
    (M : Matrix m k ℝ) :
    maxAbsEntry M = Finset.univ.sup' Finset.univ_nonempty fun p : m × k ↦ |M p.1 p.2| := by rfl
theorem abs_apply_le_maxAbsEntry {m k : Type*} [Fintype m] [Nonempty m] [Fintype k] [Nonempty k]
    (M : Matrix m k ℝ) (i : m) (j : k) : |M i j| ≤ maxAbsEntry M :=
  Finset.le_sup' (fun p : m × k ↦ |M p.1 p.2|) (Finset.mem_univ (i, j))
@[simp, grind =]
theorem maxAbsEntry_le_iff {m k : Type*} [Fintype m] [Nonempty m] [Fintype k] [Nonempty k]
    {M : Matrix m k ℝ} {c : ℝ} : maxAbsEntry M ≤ c ↔ ∀ i j, |M i j| ≤ c := by
  rw [maxAbsEntry_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩
theorem maxAbsEntry_nonneg {m k : Type*} [Fintype m] [Nonempty m] [Fintype k] [Nonempty k]
    (M : Matrix m k ℝ) : 0 ≤ maxAbsEntry M := by
  obtain ⟨i⟩ := ‹Nonempty m›; obtain ⟨j⟩ := ‹Nonempty k›
  exact (abs_nonneg (M i j)).trans (abs_apply_le_maxAbsEntry M i j)
/-- The $64 \times 64$ Walsh–Hadamard matrix indexed by `Fin 6 → ZMod 2`. -/
def walsh64Matrix : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ :=
  Matrix.of fun x y ↦ (-1 : ℝ) ^ (∑ k : Fin 6, (x k * y k).val)
theorem walsh64Matrix_def :
    walsh64Matrix = Matrix.of fun x y ↦ (-1 : ℝ) ^ (∑ k : Fin 6, (x k * y k).val) := by rfl
@[simp, grind =]
theorem walsh64Matrix_apply (x y : Fin 6 → ZMod 2) :
    walsh64Matrix x y = (-1 : ℝ) ^ (∑ k : Fin 6, (x k * y k).val) := by rfl
private lemma neg_one_pow_sum_eq_prod {α : Type*} (s : Finset α) (f : α → ℕ) :
    (-1 : ℝ) ^ (∑ k ∈ s, f k) = ∏ k ∈ s, (-1 : ℝ) ^ f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, pow_add, Finset.prod_insert ha, ih]
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
private lemma zmod2_char_mul (a b c : ZMod 2) :
    (-1 : ℝ) ^ (a * c).val * (-1 : ℝ) ^ (b * c).val = (-1 : ℝ) ^ ((a + b) * c).val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 by decide, ZMod.val_zero, ZMod.val_one]
private lemma zmod2_char_sum (a : ZMod 2) :
    ∑ b : ZMod 2, (-1 : ℝ) ^ (a * b).val = if a = 0 then 2 else 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rcases zmod2_cases a with rfl | rfl
  · simp [ZMod.val_zero]; norm_num
  · simp [ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) ≠ 0 by decide]
private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
private lemma walsh64_char_sum (u : Fin 6 → ZMod 2) :
    (∑ z : Fin 6 → ZMod 2, (-1 : ℝ) ^ (∑ k : Fin 6, (u k * z k).val)) =
      if u = 0 then 64 else 0 := by
  simp_rw [neg_one_pow_sum_eq_prod]
  rw [← Fintype.prod_sum (fun (k : Fin 6) (b : ZMod 2) ↦ (-1 : ℝ) ^ (u k * b).val)]
  simp_rw [zmod2_char_sum]
  by_cases hu : u = 0
  · subst hu; simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    have hex : ∃ k : Fin 6, u k ≠ 0 := by by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨k, hk⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
private lemma walsh64_card : Fintype.card (Fin 6 → ZMod 2) = 64 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
private lemma walsh64Matrix_transpose : walsh64Matrixᵀ = walsh64Matrix := by
  ext x y; simp [mul_comm]
private lemma walsh64Matrix_mul_transpose :
    walsh64Matrix * walsh64Matrixᵀ = (64 : ℝ) • (1 : Matrix (Fin 6 → ZMod 2) _ ℝ) := by
  ext x y; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hterm : ∀ z : Fin 6 → ZMod 2, walsh64Matrix x z * walsh64Matrixᵀ z y =
      (-1 : ℝ) ^ (∑ k : Fin 6, (((x + y) k) * z k).val) := fun z ↦ by
    rw [Matrix.transpose_apply, walsh64Matrix_apply, walsh64Matrix_apply,
      neg_one_pow_sum_eq_prod, neg_one_pow_sum_eq_prod, neg_one_pow_sum_eq_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ zmod2_char_mul (x k) (y k) (z k)
  simp_rw [hterm]; rw [walsh64_char_sum]
  have hxy : x + y = 0 ↔ x = y := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, zmod2_add_eq_zero_iff]
  split_ifs with h1 h2 h2
  · norm_num
  · exact absurd (hxy.mp h1) h2
  · exact absurd (hxy.mpr h2) h1
  · norm_num
/-- Algebraic $64 \times 64$ Walsh–Hadamard counterexample on `Fin 6 → ZMod 2` refuting the
postprocessing bound when `Matrix.spectralNorm N` is replaced by `maxAbsEntry N`. -/
theorem not_postprocessing_bound_maxAbsEntry_walsh64 :
    let W : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := 1
    let A : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := 1
    let Q : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := (-1 / 8 : ℝ) • walsh64Matrix
    let J : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := Matrix.of fun _ _ ↦ 1
    A = W * Wᵀ ∧ A.IsCompletelyPositiveMatrix ∧ W.rank = Fintype.card (Fin 6 → ZMod 2) ∧
      Q ∈ rowOrthonormalSet (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ∧
      posPart (W * Q) = (1 / 16 : ℝ) • (J - walsh64Matrix) ∧
      (2 * Real.sqrt (Matrix.spectralNorm A) + maxAbsEntry (negPart (W * Q))) *
          ‖negPart (W * Q)‖ < ‖A - posPart (W * Q) * (posPart (W * Q))ᵀ‖ := by
  let W : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := 1
  let A : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := 1
  let Q : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := (-1 / 8 : ℝ) • walsh64Matrix
  let J : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hAW : A = W * Wᵀ := by simp [A, W]
  have hQ : Q ∈ rowOrthonormalSet (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) := by
    rw [mem_rowOrthonormalSet_iff]; dsimp [Q]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, walsh64Matrix_mul_transpose, smul_smul]
    ext x y; simp; norm_num
  have hWQ : W * Q = Q := Matrix.one_mul Q
  have hHpm : ∀ x y : Fin 6 → ZMod 2, walsh64Matrix x y = 1 ∨ walsh64Matrix x y = -1 := fun x y ↦
    neg_one_pow_eq_or ℝ (∑ k : Fin 6, (x k * y k).val)
  have hpos : posPart (W * Q) = (1 / 16 : ℝ) • (J - walsh64Matrix) := Matrix.ext fun x y ↦ by
    rw [hWQ]; simp only [posPart_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      smul_eq_mul, Q, J]; rcases hHpm x y with h1 | h1 <;> rw [h1] <;> norm_num
  have hneg : negPart (W * Q) = (-1 / 16 : ℝ) • (J + walsh64Matrix) := Matrix.ext fun x y ↦ by
    rw [hWQ]; simp only [negPart_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
      smul_eq_mul, Q, J]; rcases hHpm x y with h1 | h1 <;> rw [h1] <;> norm_num
  have hmax : maxAbsEntry (negPart (W * Q)) = 1 / 8 := by
    refine le_antisymm (maxAbsEntry_le_iff.mpr fun x y ↦ ?_) ?_
    · rw [hneg]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, J]
      rcases hHpm x y with h1 | h1 <;> rw [h1] <;> norm_num
    · have h00 := abs_apply_le_maxAbsEntry (negPart (W * Q)) 0 0
      have hH00 : walsh64Matrix 0 0 = 1 := by simp [walsh64Matrix_apply]
      have hN00 : |negPart (W * Q) 0 0| = 1 / 8 := by
        rw [hneg]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
          J, hH00]; norm_num
      linarith
  have hAspec : Matrix.spectralNorm A = 1 := by
    refine le_antisymm (Matrix.isOrthonormalCols_iff.mpr (by simp [A])).spectralNorm_le_one ?_
    let e0 : EuclideanSpace ℝ (Fin 6 → ZMod 2) := EuclideanSpace.single 0 1
    have hAe0 : A.toEuclideanLin e0 = e0 := by
      ext x; change ((1 : Matrix _ _ ℝ) *ᵥ e0.ofLp) x = e0.ofLp x; rw [Matrix.one_mulVec]
    have h := Matrix.norm_toEuclideanLin_le_spectralNorm A e0
    rwa [hAe0, show ‖e0‖ = 1 by simp [e0], mul_one] at h
  have hsum_1 : ∑ _x : Fin 6 → ZMod 2, (1 : ℝ) = 64 := by
    rw [Finset.sum_const, Finset.card_univ, walsh64_card]; norm_num
  have hNsq : ‖negPart (W * Q)‖ ^ 2 = 65 / 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, hneg]
    have hterm : ∀ x y : Fin 6 → ZMod 2, (((-1 / 16 : ℝ) • (J + walsh64Matrix)) x y) ^ 2 =
        (1 / 128 : ℝ) * (1 + walsh64Matrix x y) := fun x y ↦ by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, J]
      rcases hHpm x y with h1 | h1 <;> rw [h1] <;> norm_num
    simp_rw [hterm, ← Finset.mul_sum]
    have hrow : ∀ x : Fin 6 → ZMod 2,
        ∑ y : Fin 6 → ZMod 2, (1 + walsh64Matrix x y) = 64 + if x = 0 then 64 else 0 := fun x ↦ by
      rw [Finset.sum_add_distrib, hsum_1]; simp_rw [walsh64Matrix_apply]; rw [walsh64_char_sum]
    simp_rw [hrow]; rw [Finset.sum_add_distrib]
    rw [show ∑ _x : Fin 6 → ZMod 2, (64 : ℝ) = 4096 by
          rw [Finset.sum_const, Finset.card_univ, walsh64_card]; norm_num,
      show (∑ x : Fin 6 → ZMod 2, if x = 0 then (64 : ℝ) else 0) = 64 by simp]; norm_num
  have hE : ∀ x y : Fin 6 → ZMod 2, (A - posPart (W * Q) * (posPart (W * Q))ᵀ) x y =
      (1 / 4 : ℝ) * (3 * (if x = y then 1 else 0) +
        (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) - 1) := fun x y ↦ by
    have hPt : (posPart (W * Q))ᵀ = posPart (W * Q) := by
      rw [hpos, Matrix.transpose_smul, Matrix.transpose_sub, walsh64Matrix_transpose]; rfl
    have hPP : (posPart (W * Q) * (posPart (W * Q))ᵀ) x y =
        (1 / 4 : ℝ) * (1 - (if y = 0 then 1 else 0) - (if x = 0 then 1 else 0) +
          (if x = y then 1 else 0)) := by
      rw [hPt, hpos, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have hJJ : (J * J) x y = 64 := by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]; exact hsum_1
      have hHJ : (walsh64Matrix * J) x y = if x = 0 then 64 else 0 := by
        rw [show (walsh64Matrix * J) x y = ∑ z, walsh64Matrix x z by simp [Matrix.mul_apply, J]]
        simp_rw [walsh64Matrix_apply]; exact walsh64_char_sum x
      have hJH : (J * walsh64Matrix) x y = if y = 0 then 64 else 0 := by
        rw [show (J * walsh64Matrix) x y = ∑ z, walsh64Matrix y z by
          simp [Matrix.mul_apply, J, mul_comm]]
        simp_rw [walsh64Matrix_apply]; exact walsh64_char_sum y
      have hHH : (walsh64Matrix * walsh64Matrix) x y = if x = y then 64 else 0 := by
        have h := congr_fun (congr_fun walsh64Matrix_mul_transpose x) y
        rw [walsh64Matrix_transpose] at h; simpa [Matrix.smul_apply, Matrix.one_apply] using h
      simp only [Matrix.sub_apply, hJJ, hHJ, hJH, hHH]; split_ifs <;> norm_num
    rw [Matrix.sub_apply, show A x y = if x = y then 1 else 0 by simp [A, Matrix.one_apply], hPP]
    ring
  have hLHSsq : ‖A - posPart (W * Q) * (posPart (W * Q))ᵀ‖ ^ 2 = 2087 / 8 := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp_rw [hE]
    let f : (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) → ℝ := fun x y ↦
      ((1 / 4 : ℝ) * (3 * (if x = y then 1 else 0) +
        (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) - 1)) ^ 2
    change ∑ x, ∑ y, f x y = 2087 / 8
    have hc_er0 : (Finset.univ.erase (0 : Fin 6 → ZMod 2)).card = 63 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, walsh64_card]
    have hrow0 : ∑ y : Fin 6 → ZMod 2, f 0 y = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      have h00 : f 0 0 = 1 := by simp only [f, ↓reduceIte]; norm_num
      have h0y : ∑ y ∈ Finset.univ.erase 0, f 0 y = 0 := Finset.sum_eq_zero fun y hy ↦ by
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        simp only [f, hy0, hy0.symm, ↓reduceIte]; norm_num
      rw [h00, h0y, add_zero]
    have hrowx : ∀ x ∈ Finset.univ.erase (0 : Fin 6 → ZMod 2),
        ∑ y : Fin 6 → ZMod 2, f x y = 33 / 8 := fun x hx ↦ by
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)]
      have hx_zero : f x 0 = 0 := by simp only [f, hx0, ↓reduceIte]; norm_num
      have hx_diag : f x x = 1 / 4 := by simp only [f, hx0, ↓reduceIte]; norm_num
      have hx_rest : ∑ y ∈ (Finset.univ.erase 0).erase x, f x y = 62 * (1 / 16 : ℝ) := by
        have hconst : ∀ y ∈ (Finset.univ.erase 0).erase x, f x y = 1 / 16 := fun y hy ↦ by
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          simp only [f, hx0, hy0, hyx.symm, ↓reduceIte]; norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩), hc_er0]
        norm_num
      rw [hx_zero, hx_diag, hx_rest]; norm_num
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hrow0, Finset.sum_congr rfl hrowx,
      Finset.sum_const, hc_er0]; norm_num
  have hRHSsq : ((2 * Real.sqrt (Matrix.spectralNorm A) + maxAbsEntry (negPart (W * Q))) *
      ‖negPart (W * Q)‖) ^ 2 = 18785 / 128 := by
    rw [hAspec, Real.sqrt_one, hmax, mul_pow, hNsq]; norm_num
  have hlt : (2 * Real.sqrt (Matrix.spectralNorm A) + maxAbsEntry (negPart (W * Q))) *
      ‖negPart (W * Q)‖ < ‖A - posPart (W * Q) * (posPart (W * Q))ᵀ‖ := by
    have hnn1 : 0 ≤ (2 * Real.sqrt (Matrix.spectralNorm A) + maxAbsEntry (negPart (W * Q))) *
        ‖negPart (W * Q)‖ :=
      mul_nonneg (add_nonneg (by positivity) (maxAbsEntry_nonneg _)) (norm_nonneg _)
    nlinarith [norm_nonneg (A - posPart (W * Q) * (posPart (W * Q))ᵀ),
      sq_nonneg (‖A - posPart (W * Q) * (posPart (W * Q))ᵀ‖ -
        (2 * Real.sqrt (Matrix.spectralNorm A) + maxAbsEntry (negPart (W * Q))) *
          ‖negPart (W * Q)‖)]
  exact ⟨hAW, Matrix.isCompletelyPositiveMatrix_one, Matrix.rank_one, hQ, hpos, hlt⟩
end Postprocessing

/-! ### Normal Cones and Transversal Intersection -/

section NormalConesAndTransversality

private lemma frobenius_real_inner_eq_trace {m k : Type*} [Fintype m] [Fintype k]
    (A B : Matrix m k ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
private lemma frobenius_inner_smul_right {m k : Type*} [Fintype m] [Fintype k]
    (c : ℝ) (A B : Matrix m k ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
private lemma frobenius_inner_mul_left_adj {m r k : Type*} [Fintype m] [Fintype r] [Fintype k]
    (W : Matrix m r ℝ) (Y : Matrix m k ℝ) (P : Matrix r k ℝ) : ⟪Wᵀ * Y, P⟫_ℝ = ⟪Y, W * P⟫_ℝ := by
  rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Exact Hilbert-space Fréchet normal cone of `rowOrthonormalSet r rPlus` at `Q`. -/
theorem innerFrechetNormalCone_rowOrthonormalSet
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus]
    {Q : Matrix r rPlus ℝ} (hQ : Q ∈ rowOrthonormalSet r rPlus) :
    VariationalAnalysis.innerFrechetNormalCone (rowOrthonormalSet r rPlus) Q =
      {N : Matrix r rPlus ℝ | ∃ S : Matrix r r ℝ, S.IsSymm ∧ N = S * Q} := by
  classical
  have hQQt : Q * Qᵀ = 1 := mem_rowOrthonormalSet_iff.mp hQ
  let E : rPlus → rPlus → Matrix rPlus rPlus ℝ := fun i j ↦
    Matrix.of fun x y ↦ if x = i ∧ y = j then 1 else 0
  have hEtr : ∀ i j : rPlus, (E i j)ᵀ = E j i := fun i j ↦ by ext x y; simp [E, and_comm]
  have hEmul : ∀ i j k l : rPlus, E i j * E k l = if j = k then E i l else 0 := fun i j k l ↦ by
    ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [E, Matrix.of_apply]; split_ifs <;> simp_all
    · intro z _ hzj; simp [E, hzj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  ext N; rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hball⟩
    have hskew : ∀ a b : rPlus, a ≠ b → (Qᵀ * N) a b = (Qᵀ * N) b a := by
      suffices hle : ∀ a b : rPlus, a ≠ b → (Qᵀ * N) a b - (Qᵀ * N) b a ≤ 0 from
        fun a b hab ↦ by linarith [hle a b hab, hle b a hab.symm]
      intro a b hab
      let K := E a b - E b a; let D := E a a + E b b
      have hKt : Kᵀ = -K := by dsimp [K]; rw [Matrix.transpose_sub, hEtr, hEtr]; abel
      have hDt : Dᵀ = D := by dsimp [D]; rw [Matrix.transpose_add, hEtr, hEtr]
      have hKK : K * K = -D := by
        simp only [K, D, Matrix.sub_mul, Matrix.mul_sub, hEmul, hab, hab.symm, ↓reduceIte]; abel
      have hDD : D * D = D := by
        simp only [D, Matrix.add_mul, Matrix.mul_add, hEmul, hab, hab.symm, ↓reduceIte]; abel
      have hKD : K * D = K := by
        simp only [K, D, Matrix.sub_mul, Matrix.mul_add, hEmul, hab, hab.symm, ↓reduceIte]; abel
      have hDK : D * K = K := by
        simp only [K, D, Matrix.add_mul, Matrix.mul_sub, hEmul, hab, hab.symm, ↓reduceIte]; abel
      have hinnerK : ⟪N, Q * K⟫_ℝ = (Qᵀ * N) a b - (Qᵀ * N) b a := by
        have hsingle : ∀ i j : rPlus, ⟪Qᵀ * N, E i j⟫_ℝ = (Qᵀ * N) i j := fun i j ↦ by
          rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [E, hlj])
              (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [E]
          · exact fun l _ hli ↦ Finset.sum_eq_zero fun m _ ↦ by simp [E, hli]
          · exact fun hi ↦ absurd (Finset.mem_univ i) hi
        rw [← frobenius_inner_mul_left_adj Q N K, inner_sub_right, hsingle, hsingle]
      rw [← hinnerK]; by_contra hpos; push Not at hpos
      let M : ℝ := 1 + ‖Q * K‖ + ‖Q * D‖; have hM : 0 < M := by positivity
      let ε : ℝ := ⟪N, Q * K⟫_ℝ / (4 * M); have hε : 0 < ε := div_pos hpos (by positivity)
      obtain ⟨δ, hδ, hδball⟩ := hball ε hε
      let t : ℝ := min 1 (min (δ / (4 * M)) (⟪N, Q * K⟫_ℝ / (4 * (|⟪N, Q * D⟫_ℝ| + 1))))
      have ht_pos : 0 < t := lt_min zero_lt_one
        (lt_min (div_pos hδ (by positivity)) (div_pos hpos (by positivity)))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_δ : t ≤ δ / (4 * M) := (min_le_right _ _).trans (min_le_left _ _)
      have ht_D : t ≤ ⟪N, Q * K⟫_ℝ / (4 * (|⟪N, Q * D⟫_ℝ| + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      let α : ℝ := 2 * t / (1 + t ^ 2)
      have hα_pos : 0 < α := div_pos (by positivity) (by positivity)
      have hα_le : α ≤ 2 * t := div_le_self (by positivity) (by nlinarith)
      let U : Matrix rPlus rPlus ℝ := 1 + α • K - (t * α) • D
      have hUUt : U * Uᵀ = 1 := by
        have hUt : Uᵀ = 1 - α • K - (t * α) • D := by
          dsimp [U]; rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
            Matrix.transpose_smul, Matrix.transpose_smul, hKt, hDt, smul_neg]; abel
        have hid : α ^ 2 - 2 * (t * α) + (t * α) ^ 2 = 0 := by dsimp [α]; field_simp; ring
        rw [hUt]; dsimp [U]
        have hexp : (1 + α • K - (t * α) • D) * (1 - α • K - (t * α) • D) =
            1 + (α ^ 2 - 2 * (t * α) + (t * α) ^ 2) • D := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
            Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hKK, hDD, hKD, hDK, smul_neg]
          ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
        rw [hexp, hid, zero_smul, add_zero]
      have hQU_mem : Q * U ∈ rowOrthonormalSet r rPlus := by
        rw [mem_rowOrthonormalSet_iff, Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc U, hUUt, Matrix.one_mul, hQQt]
      have hQU_sub : Q * U - Q = α • (Q * K - t • (Q * D)) := by
        dsimp [U]; rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
          Matrix.mul_smul, mul_comm t α, ← smul_smul]
        ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      have hnorm_inner : ‖Q * K - t • (Q * D)‖ ≤ M := by
        calc ‖Q * K - t • (Q * D)‖ ≤ ‖Q * K‖ + ‖t • (Q * D)‖ := norm_sub_le _ _
          _ = ‖Q * K‖ + t * ‖Q * D‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ M := by
            dsimp [M]; linarith [mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg (Q * D))]
      have hQU_lt : ‖Q * U - Q‖ < δ := by
        rw [hQU_sub, norm_smul, Real.norm_of_nonneg hα_pos.le]
        have h1 : α * ‖Q * K - t • (Q * D)‖ ≤ (2 * t) * M :=
          mul_le_mul hα_le hnorm_inner (norm_nonneg _) (by positivity)
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp ht_δ]
      have hineq := hδball (Q * U) hQU_mem hQU_lt
      rw [hQU_sub, frobenius_inner_smul_right, norm_smul, Real.norm_of_nonneg hα_pos.le] at hineq
      have hdiv : ⟪N, Q * K - t • (Q * D)⟫_ℝ ≤ ε * ‖Q * K - t • (Q * D)‖ :=
        le_of_mul_le_mul_left (by linarith) hα_pos
      rw [inner_sub_right, frobenius_inner_smul_right] at hdiv
      have hεM : ε * ‖Q * K - t • (Q * D)‖ ≤ ⟪N, Q * K⟫_ℝ / 4 :=
        (mul_le_mul_of_nonneg_left hnorm_inner hε.le).trans_eq (by dsimp [ε]; field_simp)
      have htD_bound : t * ⟪N, Q * D⟫_ℝ ≤ ⟪N, Q * K⟫_ℝ / 4 := by
        have h1 : t * ⟪N, Q * D⟫_ℝ ≤ t * (|⟪N, Q * D⟫_ℝ| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self ⟪N, Q * D⟫_ℝ]) ht_pos.le
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|⟪N, Q * D⟫_ℝ| + 1))).mp ht_D]
      linarith
    have hQtN_symm : (Qᵀ * N)ᵀ = Qᵀ * N := Matrix.ext fun i j ↦ by
      rw [Matrix.transpose_apply]
      exact if hij : i = j then hij ▸ rfl else hskew j i (Ne.symm hij)
    have hNtQ : Nᵀ * Q = Qᵀ * N := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hQtN_symm
    have hN_eq : N = (Q * Nᵀ) * Q := by
      calc N = Q * (Qᵀ * N) := by rw [← Matrix.mul_assoc, hQQt, Matrix.one_mul]
        _ = (Q * Nᵀ) * Q := by rw [← hNtQ, Matrix.mul_assoc]
    have hS_eq : N * Qᵀ = Q * Nᵀ := by
      nth_rw 1 [hN_eq]; rw [Matrix.mul_assoc, hQQt, Matrix.mul_one]
    exact ⟨N * Qᵀ,
      by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, ← hS_eq],
      by rw [hS_eq, ← hN_eq]⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨hQ, fun ε hε ↦ ⟨2 * ε / (‖S‖ + 1), div_pos (by positivity) (by positivity),
      fun Q' hQ' hdist ↦ ?_⟩⟩
    have hQ'Qt' : Q' * Q'ᵀ = 1 := mem_rowOrthonormalSet_iff.mp hQ'
    have hquad_id : (Q' - Q) * Qᵀ + Q * (Q' - Q)ᵀ = -((Q' - Q) * (Q' - Q)ᵀ) := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hQQt, hQ'Qt']; abel
    have hin1 : ⟪S * Q, Q' - Q⟫_ℝ = ⟪S, (Q' - Q) * Qᵀ⟫_ℝ := by
      rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, Matrix.transpose_mul,
        hS.eq, Matrix.trace_mul_comm (Qᵀ * S) (Q' - Q), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm ((Q' - Q) * Qᵀ) S, ← Matrix.mul_assoc]
    have hin2 : ⟪S, Q * (Q' - Q)ᵀ⟫_ℝ = ⟪S, (Q' - Q) * Qᵀ⟫_ℝ := by
      rw [frobenius_real_inner_eq_trace, frobenius_real_inner_eq_trace, hS.eq,
        ← Matrix.trace_transpose (S * (Q * (Q' - Q)ᵀ)), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm ((Q' - Q) * Qᵀ), ← Matrix.mul_assoc]
    have h2in : 2 * ⟪S * Q, Q' - Q⟫_ℝ = -⟪S, (Q' - Q) * (Q' - Q)ᵀ⟫_ℝ := by
      have hadd : ⟪S, (Q' - Q) * Qᵀ + Q * (Q' - Q)ᵀ⟫_ℝ =
          ⟪S, (Q' - Q) * Qᵀ⟫_ℝ + ⟪S, Q * (Q' - Q)ᵀ⟫_ℝ := inner_add_right _ _ _
      rw [hquad_id, inner_neg_right, hin2, ← hin1] at hadd; linarith
    have hcs : -⟪S, (Q' - Q) * (Q' - Q)ᵀ⟫_ℝ ≤ ‖S‖ * ‖Q' - Q‖ ^ 2 := by
      have h1 : -⟪S, (Q' - Q) * (Q' - Q)ᵀ⟫_ℝ ≤ ‖S‖ * ‖(Q' - Q) * (Q' - Q)ᵀ‖ := by
        linarith [abs_real_inner_le_norm S ((Q' - Q) * (Q' - Q)ᵀ),
          neg_le_abs ⟪S, (Q' - Q) * (Q' - Q)ᵀ⟫_ℝ]
      have ht : ‖(Q' - Q)ᵀ‖ = ‖Q' - Q‖ := (transposeLIE r rPlus).norm_map (Q' - Q)
      have h2 : ‖(Q' - Q) * (Q' - Q)ᵀ‖ ≤ ‖Q' - Q‖ ^ 2 :=
        (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _).trans <|
          (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm _)
            (norm_nonneg _)).trans_eq (by rw [ht, sq])
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg S))
    have hSle : (1 / 2 : ℝ) * ‖S‖ * ‖Q' - Q‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hdist.le (by positivity : (0 : ℝ) ≤ (1 / 2) * ‖S‖)).trans <| by
        rw [show (1 / 2 : ℝ) * ‖S‖ * (2 * ε / (‖S‖ + 1)) = (‖S‖ * ε) / (‖S‖ + 1) by ring]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (by linarith : ⟪S * Q, Q' - Q⟫_ℝ ≤ ((1 / 2 : ℝ) * ‖S‖ * ‖Q' - Q‖) * ‖Q' - Q‖).trans
      (mul_le_mul_of_nonneg_right hSle (norm_nonneg _))
/-- Exact Hilbert-space limiting normal cone of `rowOrthonormalSet r rPlus` at `Q`. -/
theorem innerLimitingNormalCone_rowOrthonormalSet
    {r rPlus : Type*} [Fintype r] [DecidableEq r] [Fintype rPlus]
    {Q : Matrix r rPlus ℝ} (hQ : Q ∈ rowOrthonormalSet r rPlus) :
    VariationalAnalysis.innerLimitingNormalCone (rowOrthonormalSet r rPlus) Q =
      {N : Matrix r rPlus ℝ | ∃ S : Matrix r r ℝ, S.IsSymm ∧ N = S * Q} := by
  refine Set.Subset.antisymm (fun N hN ↦ ?_)
    (innerFrechetNormalCone_rowOrthonormalSet hQ ▸
      VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _)
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hN
  obtain ⟨u, w, hu, hut, hwt, hwn⟩ := hN
  have hw_rep : ∀ k : ℕ, (w k * (u k)ᵀ).IsSymm ∧ w k = (w k * (u k)ᵀ) * u k := fun k ↦ by
    obtain ⟨S, hS, hwk⟩ := (innerFrechetNormalCone_rowOrthonormalSet (hu k)) ▸ hwn k
    have hSk : w k * (u k)ᵀ = S := by
      rw [hwk, Matrix.mul_assoc, mem_rowOrthonormalSet_iff.mp (hu k), Matrix.mul_one]
    exact ⟨hSk.symm ▸ hS, hSk.symm ▸ hwk⟩
  have hcont1 : Continuous fun p : Matrix r rPlus ℝ × Matrix r rPlus ℝ ↦ p.1 * p.2ᵀ := by fun_prop
  have hStend : Tendsto (fun k ↦ w k * (u k)ᵀ) atTop (𝓝 (N * Qᵀ)) :=
    (hcont1.tendsto (N, Q)).comp (hwt.prodMk_nhds hut)
  have hcont_tr : Continuous fun M : Matrix r r ℝ ↦ Mᵀ := by fun_prop
  have hSt_tend : Tendsto (fun k ↦ (w k * (u k)ᵀ)ᵀ) atTop (𝓝 (N * Qᵀ)ᵀ) :=
    (hcont_tr.tendsto _).comp hStend
  rw [funext fun k ↦ (hw_rep k).1.eq] at hSt_tend
  have hcont2 : Continuous fun p : Matrix r r ℝ × Matrix r rPlus ℝ ↦ p.1 * p.2 := by fun_prop
  have hprod_tend : Tendsto (fun k ↦ (w k * (u k)ᵀ) * u k) atTop (𝓝 ((N * Qᵀ) * Q)) :=
    (hcont2.tendsto (N * Qᵀ, Q)).comp (hStend.prodMk_nhds hut)
  rw [funext fun k ↦ (hw_rep k).2.symm] at hprod_tend
  exact ⟨N * Qᵀ, tendsto_nhds_unique hSt_tend hStend, tendsto_nhds_unique hwt hprod_tend⟩

private lemma mem_innerFrechetNormalCone_nonnegImageSet_iff_polar
    {n r rPlus : Type*} [Fintype r] [Fintype rPlus]
    {W : Matrix n r ℝ} {Q N : Matrix r rPlus ℝ} (hQ : Q ∈ nonnegImageSet rPlus W) :
    N ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegImageSet rPlus W) Q ↔
      ∀ P ∈ nonnegImageSet rPlus W, ⟪N, P - Q⟫_ℝ ≤ 0 := by
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨fun ⟨_, hball⟩ P hP ↦ ?_, fun h ↦
    ⟨hQ, fun ε hε ↦ ⟨1, zero_lt_one, fun P hP _ ↦ (h P hP).trans (by positivity)⟩⟩⟩
  by_cases hPQ : P = Q
  · simp [hPQ]
  · have hpos : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hδball⟩ := hball (η / ‖P - Q‖) (div_pos hη hpos)
    let t : ℝ := min 1 (δ / (2 * ‖P - Q‖))
    have ht : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    let Z : Matrix r rPlus ℝ := (1 - t) • Q + t • P
    have hZ_mem : Z ∈ nonnegImageSet rPlus W :=
      convex_nonnegImageSet (rPlus := rPlus) W hQ hP
        (sub_nonneg.mpr (min_le_left _ _)) ht.le (by ring)
    have hZ_sub : Z - Q = t • (P - Q) := by
      ext i j; simp [Z, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
    have hZ_lt : ‖Z - Q‖ < δ := by
      rw [hZ_sub, norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_lt
        (by rw [show (δ / (2 * ‖P - Q‖)) * ‖P - Q‖ = δ / 2 by field_simp]; exact half_lt_self hδ)
    have hineq := hδball Z hZ_mem hZ_lt
    rw [hZ_sub, frobenius_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le] at hineq
    have hdiv : ⟪N, P - Q⟫_ℝ ≤ (η / ‖P - Q‖) * ‖P - Q‖ :=
      le_of_mul_le_mul_left (by linarith) ht
    rw [div_mul_cancel₀ η hpos.ne'] at hdiv; linarith

/-- Exact Hilbert-space Fréchet normal cone of `nonnegImageSet rPlus W` at `Q`. -/
theorem innerFrechetNormalCone_nonnegImageSet
    {n r rPlus : Type*} [Fintype n] [Fintype r] [Fintype rPlus]
    {W : Matrix n r ℝ} {Q : Matrix r rPlus ℝ} (hQ : Q ∈ nonnegImageSet rPlus W) :
    VariationalAnalysis.innerFrechetNormalCone (nonnegImageSet rPlus W) Q =
      {N : Matrix r rPlus ℝ |
        ∃ Y : Matrix n rPlus ℝ, Y.IsEntrywiseNonneg ∧ ⟪Y, W * Q⟫_ℝ = 0 ∧ N = -Wᵀ * Y} := by
  classical
  ext N; rw [mem_innerFrechetNormalCone_nonnegImageSet_iff_polar hQ, Set.mem_ofPred_eq]
  constructor
  · intro hpolar
    have hNQ_nn : 0 ≤ ⟪N, Q⟫_ℝ := by
      have h0 := hpolar 0 (zero_mem_nonnegImageSet W)
      rw [zero_sub, inner_neg_right] at h0; linarith
    have h2Q_mem : (2 : ℝ) • Q ∈ nonnegImageSet rPlus W := by
      rw [mem_nonnegImageSet_iff, Matrix.mul_smul, Matrix.isEntrywiseNonneg_iff]
      exact fun i j ↦ mul_nonneg zero_le_two
        (Matrix.isEntrywiseNonneg_iff.mp (mem_nonnegImageSet_iff.mp hQ) i j)
    have hNQ_np : ⟪N, Q⟫_ℝ ≤ 0 := by
      simpa [show (2 : ℝ) • Q - Q = Q by ext i j; simp; ring] using hpolar ((2 : ℝ) • Q) h2Q_mem
    have hNQ : ⟪N, Q⟫_ℝ = 0 := le_antisymm hNQ_np hNQ_nn
    have hcone : ∀ P ∈ nonnegImageSet rPlus W, ⟪N, P⟫_ℝ ≤ 0 := fun P hP ↦ by
      have hPQ : P + Q ∈ nonnegImageSet rPlus W := by
        rw [mem_nonnegImageSet_iff, Matrix.mul_add, Matrix.isEntrywiseNonneg_iff]
        exact fun i j ↦ add_nonneg
          (Matrix.isEntrywiseNonneg_iff.mp (mem_nonnegImageSet_iff.mp hP) i j)
          (Matrix.isEntrywiseNonneg_iff.mp (mem_nonnegImageSet_iff.mp hQ) i j)
      simpa [add_sub_cancel_right] using hpolar (P + Q) hPQ
    have hfarkas : ∀ j : rPlus, ∃ u : n → ℝ, 0 ≤ u ∧ (-W)ᵀ *ᵥ u = N.col j := fun j ↦ by
      rw [Matrix.farkas_homogeneous (-W) (N.col j)]; intro x hx
      let P : Matrix r rPlus ℝ := Matrix.of fun l k ↦ if k = j then x l else 0
      have hP_mem : P ∈ nonnegImageSet rPlus W := by
        rw [mem_nonnegImageSet_iff, Matrix.isEntrywiseNonneg_iff]; intro i k
        by_cases hkj : k = j
        · subst hkj; have hwx : (-W *ᵥ x) i ≤ 0 := hx i
          have hmul : (W * P) i k = (W *ᵥ x) i := by
            simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [Matrix.neg_mulVec, Pi.neg_apply] at hwx; linarith
        · simp [P, hkj, Matrix.mul_apply]
      have hNP : ⟪N, P⟫_ℝ = N.col j ⬝ᵥ x := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm,
          Finset.sum_eq_single j (fun k _ hkj ↦ by simp [P, hkj])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [P, dotProduct]
      exact hNP ▸ hcone P hP_mem
    choose u hu_nn hu_eq using hfarkas
    let Y : Matrix n rPlus ℝ := Matrix.of fun i j ↦ u j i
    have hN_eq : N = -Wᵀ * Y := Matrix.ext fun l j ↦ by
      simpa [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congr_fun (hu_eq j) l).symm
    have hYWQ : ⟪Y, W * Q⟫_ℝ = 0 := by
      have : ⟪N, Q⟫_ℝ = -⟪Y, W * Q⟫_ℝ := by
        rw [hN_eq, Matrix.neg_mul, inner_neg_left, frobenius_inner_mul_left_adj]
      linarith
    exact ⟨Y, Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ hu_nn j i, hYWQ, hN_eq⟩
  · rintro ⟨Y, hY_nn, hYWQ, rfl⟩ P hP
    rw [Matrix.neg_mul, inner_sub_right, inner_neg_left, inner_neg_left,
      frobenius_inner_mul_left_adj, frobenius_inner_mul_left_adj, hYWQ, neg_zero, sub_zero,
      neg_nonpos, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Matrix.isEntrywiseNonneg_iff.mp hY_nn i j)
        (Matrix.isEntrywiseNonneg_iff.mp (mem_nonnegImageSet_iff.mp hP) i j)

/-- Exact Hilbert-space limiting normal cone of `nonnegImageSet rPlus W` at `Q`. -/
theorem innerLimitingNormalCone_nonnegImageSet
    {n r rPlus : Type*} [Fintype n] [Fintype r] [Fintype rPlus]
    {W : Matrix n r ℝ} {Q : Matrix r rPlus ℝ} (hQ : Q ∈ nonnegImageSet rPlus W) :
    VariationalAnalysis.innerLimitingNormalCone (nonnegImageSet rPlus W) Q =
      {N : Matrix r rPlus ℝ |
        ∃ Y : Matrix n rPlus ℝ, Y.IsEntrywiseNonneg ∧ ⟪Y, W * Q⟫_ℝ = 0 ∧ N = -Wᵀ * Y} := by
  rw [← innerFrechetNormalCone_nonnegImageSet hQ]
  refine Set.Subset.antisymm (fun N hN ↦ ?_)
    (VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _)
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hN
  obtain ⟨u, w, hu, hut, hwt, hwn⟩ := hN
  rw [mem_innerFrechetNormalCone_nonnegImageSet_iff_polar hQ]
  exact fun P hP ↦ le_of_tendsto' (hwt.inner (tendsto_const_nhds.sub hut)) fun k ↦
    (mem_innerFrechetNormalCone_nonnegImageSet_iff_polar (hu k)).mp (hwn k) P hP

/-- When `W` has full column rank (`W.rank = Fintype.card r`), every `N : Matrix r rPlus ℝ`
has the form `N = -Wᵀ * Y₀`, with normal-cone membership characterized by `Wᵀ * Y = Wᵀ * Y₀`. -/
theorem exists_neg_transpose_mul_and_mem_normalCone_iff_of_rank_eq
    {n r rPlus : Type*} [Fintype n] [Fintype r] [Fintype rPlus]
    {W : Matrix n r ℝ} (hW : W.rank = Fintype.card r)
    {Q : Matrix r rPlus ℝ} (hQ : Q ∈ nonnegImageSet rPlus W) (N : Matrix r rPlus ℝ) :
    (∃ Y₀ : Matrix n rPlus ℝ, N = -Wᵀ * Y₀) ∧
      ∀ Y₀ : Matrix n rPlus ℝ, N = -Wᵀ * Y₀ →
        (N ∈ VariationalAnalysis.innerFrechetNormalCone (nonnegImageSet rPlus W) Q ↔
          ∃ Y : Matrix n rPlus ℝ, Y.IsEntrywiseNonneg ∧ ⟪Y, W * Q⟫_ℝ = 0 ∧ Wᵀ * Y = Wᵀ * Y₀) := by
  have hinj := (rank_eq_card_iff_mulVec_injective W).mp hW
  choose q hq using fun j : rPlus ↦
    (mulVec_transpose_mul_self_bijective_of_injective hinj).2 (-N.col j)
  let Y₀ : Matrix n rPlus ℝ := W * Matrix.of fun l j ↦ q j l
  have hY₀ : N = -Wᵀ * Y₀ := Matrix.ext fun l j ↦ by
    have hmul : (Wᵀ * Y₀) l j = ((Wᵀ * W) *ᵥ q j) l := by
      dsimp [Y₀]; rw [← Matrix.mul_assoc]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Matrix.neg_mul, Matrix.neg_apply, hmul, congr_fun (hq j) l, Pi.neg_apply, neg_neg]; rfl
  refine ⟨⟨Y₀, hY₀⟩, fun Z hZ ↦ ?_⟩
  rw [innerFrechetNormalCone_nonnegImageSet hQ, Set.mem_ofPred_eq, hZ]
  exact exists_congr fun Y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    simp only [Matrix.neg_mul, neg_inj, eq_comm]

/-- Two sets `S₁, S₂` in a real inner product space intersect transversally at `z` if
`z ∈ S₁ ∩ S₂` and `innerLimitingNormalCone S₁ z ∩ (-innerLimitingNormalCone S₂ z) = {0}`. -/
def IntersectsTransversallyAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Set E) (z : E) : Prop :=
  z ∈ S₁ ∩ S₂ ∧ VariationalAnalysis.innerLimitingNormalCone S₁ z ∩
    (-VariationalAnalysis.innerLimitingNormalCone S₂ z) = {0}
theorem intersectsTransversallyAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Set E) (z : E) :
    IntersectsTransversallyAt S₁ S₂ z = (z ∈ S₁ ∩ S₂ ∧
      VariationalAnalysis.innerLimitingNormalCone S₁ z ∩
        (-VariationalAnalysis.innerLimitingNormalCone S₂ z) = {0}) := by rfl
@[simp, grind =]
theorem intersectsTransversallyAt_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S₁ S₂ : Set E} {z : E} :
    IntersectsTransversallyAt S₁ S₂ z ↔ z ∈ S₁ ∩ S₂ ∧
      VariationalAnalysis.innerLimitingNormalCone S₁ z ∩
        (-VariationalAnalysis.innerLimitingNormalCone S₂ z) = {0} := by rfl
/-- Elementwise characterization of `IntersectsTransversallyAt`. -/
theorem intersectsTransversallyAt_iff_forall_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S₁ S₂ : Set E} {z : E} :
    IntersectsTransversallyAt S₁ S₂ z ↔
      z ∈ S₁ ∩ S₂ ∧ ∀ v : E, v ∈ VariationalAnalysis.innerLimitingNormalCone S₁ z →
        -v ∈ VariationalAnalysis.innerLimitingNormalCone S₂ z → v = 0 := by
  rw [intersectsTransversallyAt_iff]; refine and_congr_right fun hz ↦ ?_
  have h0₁ : (0 : E) ∈ VariationalAnalysis.innerLimitingNormalCone S₁ z :=
    VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone S₁ z
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hz.1)
  have h0₂ : -(0 : E) ∈ VariationalAnalysis.innerLimitingNormalCone S₂ z := by
    rw [neg_zero]; exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      S₂ z (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hz.2)
  rw [Set.Subset.antisymm_iff, Set.singleton_subset_iff, Set.subset_singleton_iff]
  exact ⟨fun h v hv₁ hv₂ ↦ h.1 v ⟨hv₁, hv₂⟩,
    fun h ↦ ⟨fun v ⟨hv₁, hv₂⟩ ↦ h v hv₁ hv₂, ⟨h0₁, h0₂⟩⟩⟩
/-- Equivalence of limiting and Fréchet normal-cone transversality for `rowOrthonormalSet` and
`nonnegImageSet`. -/
theorem intersectsTransversallyAt_rowOrthonormal_nonnegImage_iff_frechet
    {n r rPlus : Type*} [Finite n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {W : Matrix n r ℝ} {Q : Matrix r rPlus ℝ} :
    IntersectsTransversallyAt (rowOrthonormalSet r rPlus) (nonnegImageSet rPlus W) Q ↔
      Q ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W ∧
        VariationalAnalysis.innerFrechetNormalCone (rowOrthonormalSet r rPlus) Q ∩
          (-VariationalAnalysis.innerFrechetNormalCone (nonnegImageSet rPlus W) Q) = {0} := by
  cases nonempty_fintype n; rw [intersectsTransversallyAt_iff]
  refine and_congr_right fun ⟨hQ, hP⟩ ↦ ?_
  rw [innerLimitingNormalCone_rowOrthonormalSet hQ, innerFrechetNormalCone_rowOrthonormalSet hQ,
    innerLimitingNormalCone_nonnegImageSet hP, innerFrechetNormalCone_nonnegImageSet hP]
private lemma inner_eq_trace_of_mul_transpose_mul_eq
    {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {W : Matrix n r ℝ} {Q : Matrix r rPlus ℝ} (hQ : Q ∈ rowOrthonormalSet r rPlus)
    {Y : Matrix n rPlus ℝ} (hproj : Wᵀ * Y * Qᵀ * Q = Wᵀ * Y) :
    ⟪Y, W * Q⟫_ℝ = (Wᵀ * Y * Qᵀ).trace := by
  calc ⟪Y, W * Q⟫_ℝ = (((Wᵀ * Y * Qᵀ) * Q)ᵀ * Q).trace := by
        rw [← frobenius_inner_mul_left_adj, hproj, frobenius_real_inner_eq_trace]
    _ = ((Wᵀ * Y * Qᵀ)ᵀ * (Q * Qᵀ)).trace := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc Qᵀ, Matrix.trace_mul_comm Qᵀ, Matrix.mul_assoc]
    _ = (Wᵀ * Y * Qᵀ).trace := by
        rw [mem_rowOrthonormalSet_iff.mp hQ, Matrix.mul_one, Matrix.trace_transpose]
/-- General rectangular transversal-intersection characterization for `Q ∈ Q_r ∩ P_r`
(`r × r_+`, repairing Appendix A by including `Wᵀ * Y * Qᵀ * Q ≠ Wᵀ * Y`). -/
theorem prop_QP_iff_rectangular
    {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]
    {W : Matrix n r ℝ} {Q : Matrix r rPlus ℝ}
    (hQP : Q ∈ rowOrthonormalSet r rPlus ∩ nonnegImageSet rPlus W) :
    IntersectsTransversallyAt (rowOrthonormalSet r rPlus) (nonnegImageSet rPlus W) Q ↔
      ∀ Y : Matrix n rPlus ℝ, Y.IsEntrywiseNonneg → Wᵀ * Y ≠ 0 →
        ¬ (Wᵀ * Y * Qᵀ).IsSymm ∨ Wᵀ * Y * Qᵀ * Q ≠ Wᵀ * Y ∨ (Wᵀ * Y * Qᵀ).trace ≠ 0 := by
  have hQQt : Q * Qᵀ = 1 := mem_rowOrthonormalSet_iff.mp hQP.1
  rw [intersectsTransversallyAt_iff_forall_eq_zero, and_iff_right hQP]
  constructor
  · intro htr Y hY hWY
    by_contra hneg; push Not at hneg; rcases hneg with ⟨hSymm, hProj, hTr⟩
    have hmemQ : Wᵀ * Y ∈ VariationalAnalysis.innerLimitingNormalCone
        (rowOrthonormalSet r rPlus) Q := by
      rw [innerLimitingNormalCone_rowOrthonormalSet hQP.1]; exact ⟨Wᵀ * Y * Qᵀ, hSymm, hProj.symm⟩
    have hmemP : -(Wᵀ * Y) ∈ VariationalAnalysis.innerLimitingNormalCone
        (nonnegImageSet rPlus W) Q := by
      rw [innerLimitingNormalCone_nonnegImageSet hQP.2]
      exact ⟨Y, hY, (inner_eq_trace_of_mul_transpose_mul_eq hQP.1 hProj).trans hTr,
        by rw [Matrix.neg_mul]⟩
    exact hWY (htr (Wᵀ * Y) hmemQ hmemP)
  · intro hcond N hN₁ hN₂
    rw [innerLimitingNormalCone_rowOrthonormalSet hQP.1] at hN₁
    rw [innerLimitingNormalCone_nonnegImageSet hQP.2] at hN₂
    obtain ⟨S, hS, hNS⟩ := hN₁; obtain ⟨Y, hY, hYWQ, hNY⟩ := hN₂
    have hNWY : N = Wᵀ * Y := by simpa [Matrix.neg_mul] using congrArg Neg.neg hNY
    by_contra hN0
    have hSQ : S * Q = Wᵀ * Y := hNS.symm.trans hNWY
    have hS_eq : Wᵀ * Y * Qᵀ = S := by rw [← hSQ, Matrix.mul_assoc, hQQt, Matrix.mul_one]
    have hProj : Wᵀ * Y * Qᵀ * Q = Wᵀ * Y := by rw [hS_eq, hSQ]
    have hTr : (Wᵀ * Y * Qᵀ).trace = 0 := by
      rwa [← inner_eq_trace_of_mul_transpose_mul_eq hQP.1 hProj]
    rcases hcond Y hY (hNWY ▸ hN0) with h1 | h2 | h3
    · exact h1 (hS_eq ▸ hS)
    · exact h2 hProj
    · exact h3 hTr
/-- Exact square (`r = r_+`) transversal-intersection characterization. -/
theorem prop_QP_iff_square {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {W : Matrix n r ℝ} {Q : Matrix r r ℝ}
    (hQP : Q ∈ rowOrthonormalSet r r ∩ nonnegImageSet r W) :
    IntersectsTransversallyAt (rowOrthonormalSet r r) (nonnegImageSet r W) Q ↔
      ∀ Y : Matrix n r ℝ, Y.IsEntrywiseNonneg → Wᵀ * Y * Qᵀ ≠ 0 →
        ¬ (Wᵀ * Y * Qᵀ).IsSymm ∨ (Wᵀ * Y * Qᵀ).trace ≠ 0 := by
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp (mem_rowOrthonormalSet_iff.mp hQP.1)
  have hproj_id : ∀ Y : Matrix n r ℝ, Wᵀ * Y * Qᵀ * Q = Wᵀ * Y := fun Y ↦ by
    rw [Matrix.mul_assoc (Wᵀ * Y), hQtQ, Matrix.mul_one]
  have hne_iff : ∀ Y : Matrix n r ℝ, Wᵀ * Y * Qᵀ ≠ 0 ↔ Wᵀ * Y ≠ 0 := fun Y ↦
    ⟨fun h h0 ↦ h (by rw [h0, Matrix.zero_mul]),
      fun h h0 ↦ h (by rw [← hproj_id Y, h0, Matrix.zero_mul])⟩
  rw [prop_QP_iff_rectangular hQP]; refine forall_congr' fun Y ↦ imp_congr_right fun _ ↦ ?_
  rw [hne_iff Y]; exact imp_congr_right fun _ ↦ by simp [hproj_id Y]
/-- Rectangular $2 \times 3$ counterexample showing that omitting `Wᵀ * Y * Qᵀ * Q ≠ Wᵀ * Y`
fails when $r < r_+$. -/
theorem not_prop_QP_iff_rectangular_fin2_fin3 :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let Q : Matrix (Fin 2) (Fin 3) ℝ := (1 / 3 : ℝ) • Matrix.of ![![2, -1, 2], ![-1, 2, 2]]
    let Y : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0]]
    (W * Wᵀ).IsCompletelyPositiveMatrix ∧ W.rank = 2 ∧
      Q ∈ rowOrthonormalSet (Fin 2) (Fin 3) ∩ nonnegImageSet (Fin 3) W ∧
      IntersectsTransversallyAt (rowOrthonormalSet (Fin 2) (Fin 3)) (nonnegImageSet (Fin 3) W) Q ∧
      Y.IsEntrywiseNonneg ∧ Wᵀ * Y * Qᵀ ≠ 0 ∧ (Wᵀ * Y * Qᵀ).IsSymm ∧ (Wᵀ * Y * Qᵀ).trace = 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let Q : Matrix (Fin 2) (Fin 3) ℝ := (1 / 3 : ℝ) • Matrix.of ![![2, -1, 2], ![-1, 2, 2]]
  let Y : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0]]
  have hWnn : W.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hWrank : W.rank = 2 := by
    have hinj : Function.Injective W.mulVec := fun u v huv ↦ by
      have h0 := congr_fun huv 0; have h1 := congr_fun huv 1
      simp only [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      ext i; fin_cases i <;> (dsimp; linarith)
    simpa using (rank_eq_card_iff_mulVec_injective W).mpr hinj
  have hQ : Q ∈ rowOrthonormalSet (Fin 2) (Fin 3) := by
    rw [mem_rowOrthonormalSet_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hWQ_eq : W * Q = Matrix.of ![![1, 0, 2], ![0, 1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hP : Q ∈ nonnegImageSet (Fin 3) W := by
    rw [mem_nonnegImageSet_iff, hWQ_eq, Matrix.isEntrywiseNonneg_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp
  have hTrans : IntersectsTransversallyAt (rowOrthonormalSet (Fin 2) (Fin 3))
      (nonnegImageSet (Fin 3) W) Q := by
    rw [intersectsTransversallyAt_iff_forall_eq_zero]; refine ⟨⟨hQ, hP⟩, fun N hN₁ hN₂ ↦ ?_⟩
    rw [innerLimitingNormalCone_rowOrthonormalSet hQ] at hN₁
    rw [innerLimitingNormalCone_nonnegImageSet hP] at hN₂
    obtain ⟨S, _, hNS⟩ := hN₁; obtain ⟨Y', hY'nn, hY'WQ, hNY'⟩ := hN₂
    rw [Matrix.isEntrywiseNonneg_iff] at hY'nn
    rw [hWQ_eq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two] at hY'WQ
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] at hY'WQ
    have h00 := hY'nn 0 0; have h01 := hY'nn 0 1; have h02 := hY'nn 0 2
    have h10 := hY'nn 1 0; have h11 := hY'nn 1 1; have h12 := hY'nn 1 2
    have hy00 : Y' 0 0 = 0 := by linarith
    have hy02 : Y' 0 2 = 0 := by linarith
    have hy11 : Y' 1 1 = 0 := by linarith
    have hy12 : Y' 1 2 = 0 := by linarith
    have hSQ : S * Q = Wᵀ * Y' :=
      hNS.symm.trans (by simpa [Matrix.neg_mul] using congrArg Neg.neg hNY')
    have hc0 := congr_fun (congr_fun hSQ 0) 0; have hc1 := congr_fun (congr_fun hSQ 0) 1
    have hc2 := congr_fun (congr_fun hSQ 0) 2
    simp only [Q, W, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val, smul_eq_mul,
      hy00, hy02, hy11, hy12] at hc0 hc1 hc2
    have hy01 : Y' 0 1 = 0 := by linarith
    have hy10 : Y' 1 0 = 0 := by linarith
    have hY'0 : Y' = 0 := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hy00, hy01, hy02, hy10, hy11, hy12]
    have hN0 := congrArg Neg.neg hNY'; rwa [hY'0, Matrix.mul_zero, neg_zero, neg_neg] at hN0
  have hYnn : Y.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hWYQ_eq : Wᵀ * Y * Qᵀ = Matrix.of ![![0, 1], ![1, 0]] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [W, Y, Q, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  have hWYQ_ne : Wᵀ * Y * Qᵀ ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun (hWYQ_eq.symm.trans h0) 0) 1; norm_num at this
  have hWYQ_symm : (Wᵀ * Y * Qᵀ).IsSymm := by
    rw [hWYQ_eq, Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWYQ_tr : (Wᵀ * Y * Qᵀ).trace = 0 := by rw [hWYQ_eq, Matrix.trace, Fin.sum_univ_two]; simp
  exact ⟨Matrix.isCompletelyPositiveMatrix_iff.mpr ⟨2, W, hWnn, rfl⟩,
    hWrank, ⟨hQ, hP⟩, hTrans, hYnn, hWYQ_ne, hWYQ_symm, hWYQ_tr⟩
/-- Completely positive $4 \times 4$ matrix `A` from Section 1. -/
def sec1MatrixA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![6, 2, 6, 2], ![2, 8, 2, 6], ![6, 2, 9, 1], ![2, 6, 1, 5]]
theorem sec1MatrixA_def : sec1MatrixA =
    Matrix.of ![![6, 2, 6, 2], ![2, 8, 2, 6], ![6, 2, 9, 1], ![2, 6, 1, 5]] := by rfl
/-- Full-rank symmetric factor `W` of `sec1MatrixA` from Section 1. -/
def sec1FactorW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1, 1, 2, 0], ![-2, 0, 0, -2], ![0, 2, 2, -1], ![-2, 0, 0, -1]]
theorem sec1FactorW_def : sec1FactorW =
    Matrix.of ![![-1, 1, 2, 0], ![-2, 0, 0, -2], ![0, 2, 2, -1], ![-2, 0, 0, -1]] := by rfl
/-- Orthogonal transformation `Q` from Section 1. -/
def sec1OrthogonalQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]]
theorem sec1OrthogonalQ_def : sec1OrthogonalQ =
    Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]] := by rfl
/-- Nonnegative normal-cone witness `Y` from Section 1. -/
def sec1WitnessY : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
theorem sec1WitnessY_def : sec1WitnessY =
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by rfl
/-- Verification of the Section 1 $4 \times 4$ non-transversality instance. -/
theorem sec1_nonTransversality_instance :
    sec1MatrixA = sec1FactorW * sec1FactorWᵀ ∧ sec1FactorW.rank = 4 ∧
      sec1OrthogonalQ ∈ rowOrthonormalSet (Fin 4) (Fin 4) ∩ nonnegImageSet (Fin 4) sec1FactorW ∧
      IsCPFFactor sec1MatrixA (sec1FactorW * sec1OrthogonalQ) ∧
      sec1WitnessY.IsEntrywiseNonneg ∧ ((sec1FactorW * sec1OrthogonalQ)ᵀ * sec1WitnessY).IsSymm ∧
      (sec1FactorW * sec1OrthogonalQ)ᵀ * sec1WitnessY ≠ 0 ∧
      ((sec1FactorW * sec1OrthogonalQ)ᵀ * sec1WitnessY).trace = 0 ∧
      ¬ IntersectsTransversallyAt (rowOrthonormalSet (Fin 4) (Fin 4))
        (nonnegImageSet (Fin 4) sec1FactorW) sec1OrthogonalQ := by
  have hAW : sec1MatrixA = sec1FactorW * sec1FactorWᵀ := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [sec1MatrixA_def, sec1FactorW_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hWrank : sec1FactorW.rank = 4 := by
    have hinj : Function.Injective sec1FactorW.mulVec := fun u v huv ↦ by
      have h0 := congr_fun huv 0; have h1 := congr_fun huv 1
      have h2 := congr_fun huv 2; have h3 := congr_fun huv 3
      simp only [sec1FactorW_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val] at h0 h1 h2 h3
      ext i; fin_cases i <;> (dsimp; linarith)
    simpa using (rank_eq_card_iff_mulVec_injective sec1FactorW).mpr hinj
  have hQ : sec1OrthogonalQ ∈ rowOrthonormalSet (Fin 4) (Fin 4) :=
    mem_rowOrthonormalSet_iff.mpr <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [sec1OrthogonalQ_def, Matrix.mul_apply, Fin.sum_univ_four]
  have hP : sec1OrthogonalQ ∈ nonnegImageSet (Fin 4) sec1FactorW := by
    rw [mem_nonnegImageSet_iff, Matrix.isEntrywiseNonneg_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sec1FactorW_def, sec1OrthogonalQ_def, Matrix.mul_apply, Fin.sum_univ_four]
  have hCPF : IsCPFFactor sec1MatrixA (sec1FactorW * sec1OrthogonalQ) :=
    (isCPFFactor_iff_exists_rowOrthonormal hAW hWrank _).mpr ⟨sec1OrthogonalQ, ⟨hQ, hP⟩, rfl⟩
  have hYnn : sec1WitnessY.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [sec1WitnessY_def]
  let S₀ := (sec1FactorW * sec1OrthogonalQ)ᵀ * sec1WitnessY
  have hS₀_eq : S₀ = Matrix.of ![![0, 2, 2, 0], ![2, 0, 1, 1], ![2, 1, 0, 2], ![0, 1, 2, 0]] :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [S₀, sec1FactorW_def, sec1OrthogonalQ_def, sec1WitnessY_def, Matrix.mul_apply,
        Fin.sum_univ_four]
  have hS₀_symm : S₀.IsSymm := by
    rw [hS₀_eq, Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS₀_ne : S₀ ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun (hS₀_eq.symm.trans h0) 0) 1; norm_num at this
  have hS₀_tr : S₀.trace = 0 := by rw [hS₀_eq, Matrix.trace, Fin.sum_univ_four]; simp
  have hnot_trans : ¬ IntersectsTransversallyAt (rowOrthonormalSet (Fin 4) (Fin 4))
      (nonnegImageSet (Fin 4) sec1FactorW) sec1OrthogonalQ := by
    rw [prop_QP_iff_square ⟨hQ, hP⟩]; push Not
    have hQQt : sec1OrthogonalQ * sec1OrthogonalQᵀ = 1 := mem_rowOrthonormalSet_iff.mp hQ
    have hQtQ : sec1OrthogonalQᵀ * sec1OrthogonalQ = 1 := mul_eq_one_comm.mp hQQt
    have hconj : sec1FactorWᵀ * sec1WitnessY * sec1OrthogonalQᵀ =
        sec1OrthogonalQ * S₀ * sec1OrthogonalQᵀ := by
      dsimp [S₀]; rw [Matrix.transpose_mul, ← Matrix.mul_assoc sec1OrthogonalQ,
        ← Matrix.mul_assoc sec1OrthogonalQ, hQQt, Matrix.one_mul]
    refine ⟨sec1WitnessY, hYnn, fun h0 ↦ hS₀_ne ?_, ?_, ?_⟩
    · calc S₀ = sec1OrthogonalQᵀ * (sec1OrthogonalQ * S₀ * sec1OrthogonalQᵀ) *
            sec1OrthogonalQ := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul, Matrix.mul_assoc,
              hQtQ, Matrix.mul_one]
        _ = 0 := by rw [← hconj, h0, Matrix.mul_zero, Matrix.zero_mul]
    · rw [hconj, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hS₀_symm.eq, ← Matrix.mul_assoc]
    · rw [hconj, Matrix.trace_mul_comm (sec1OrthogonalQ * S₀), ← Matrix.mul_assoc, hQtQ,
        Matrix.one_mul, hS₀_tr]
  exact ⟨hAW, hWrank, ⟨hQ, hP⟩, hCPF, hYnn, hS₀_symm, hS₀_ne, hS₀_tr, hnot_trans⟩
end NormalConesAndTransversality
end Papers.arxiv_2102_08048
