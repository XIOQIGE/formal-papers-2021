module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10856.OperatorSums
public import PaperLib.Analysis.Matrix.PseudoinverseProjectors
public import PaperLib.LinearAlgebra.Matrix.MoorePenrose

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Formulations for Finite Matrices

Formalization of the matrix Moore--Penrose formulas and characterizations in Section 3
("Formulations for matrices") from Patricia Mariela Morillas, "Expressions and characterizations for
the Moore--Penrose inverse" (`arXiv:2112.10856`, `main.tex`, lines
690--870). All theorems hold under standard Lean axioms. (The SVD formula `E Sigma` and necessity
counterexamples of Remarks 3.6--3.7 live in `Papers/arxiv_2112_10856/MatricesSVD.lean`.)

## Main declarations

* Rank-1 pseudoinverses and projectors: `pinv_smul_of_ne_zero`, `pinv_smul`,
  `pinv_vecMulVec_star`, `pinv_vecMulVec_star_eq_norm_sq`,
  `sum_vecMulVec_star_eq_starProjectionMatrix`,
  `sum_vecMulVec_star_eq_starProjectionMatrix_span`, `sum_vecMulVec_star_eq_one_sub_mul_pinv`,
  `sum_vecMulVec_star_eq_one_sub_pinv_mul`.
* Matrix-to-Hilbert bridge and `T MPI expression`: `pinv_sum_eq_sum_pinv`,
  `pinv_sum_smul_vecMulVec_star`, `pinv_eq_pinv_add_sum_vecMulVec_sub_of_orthonormal`,
  `pinv_eq_pinv_add_sum_vecMulVec_sub`.
* `C MPI expression full rank` and literature specializations:
  `isUnit_conjTranspose_mul_add_sum_sq_vecMulVec`,
  `pinv_eq_conjTranspose_mul_add_sum_sq_vecMulVec_inv_mul`,
  `isUnit_mul_conjTranspose_add_sum_sq_vecMulVec`,
  `pinv_eq_mul_conjTranspose_add_sum_sq_vecMulVec_inv`,
  `mul_add_sum_vecMulVec_eq_one`, `isUnit_add_sum_vecMulVec`, `pinv_eq_add_sum_vecMulVec_inv_sub`,
  `c_mpi_expression_full_rank`, `bell_pinv_eq_of_isStarNormal`,
  `plonka_hoffmanny_weickertz_pinv_eq`.
* `T MPI expression full rank comp1` and `Ji (2005)` Remark:
  `isUnit_conjTranspose_mul_add_conjTranspose_mul_of_range_eq_ker`,
  `isUnit_mul_conjTranspose_add_mul_conjTranspose_of_range_eq_ker`,
  `pinv_unique_eq_conjTranspose_mul_add`, `pinv_unique_eq_mul_conjTranspose_add`,
  `isUnit_add_and_pinv_sub_of_range_ker`, `pinv_add_sub_of_range_ker_of_card_eq`,
  `ji_2005_pinv_eq`.
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators ComplexOrder InnerProduct InnerProductSpace Matrix

section RankOneAndProjectors

variable {𝕜 m n p ι : Type*} [RCLike 𝕜]

/-- Nonzero scalar scaling law for the matrix Moore--Penrose inverse:
`(c • A).pinv = c⁻¹ • A.pinv` whenever `c ≠ 0`. -/
theorem pinv_smul_of_ne_zero [Fintype m] [Fintype n] {c : 𝕜} (hc : c ≠ 0)
    (A : Matrix m n 𝕜) : (c • A).pinv = c⁻¹ • A.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hmul : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hmul' : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨?_, ?_, hmul ▸ Matrix.isHermitian_mul_pinv A, hmul' ▸ Matrix.isHermitian_pinv_mul A⟩
  · rw [hmul, Matrix.mul_smul, Matrix.mul_pinv_mul_self]
  · rw [hmul', Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv]

/-- Scaling law for the matrix Moore--Penrose pseudoinverse: `(c • A).pinv = c⁻¹ • A.pinv` for
every scalar `c : 𝕜` (including `c = 0`, where both sides are `0`). -/
theorem pinv_smul [Fintype m] [Fintype n] (c : 𝕜) (A : Matrix m n 𝕜) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact pinv_smul_of_ne_zero hc A

/-- Product of two rank-1 outer products `(a b*) * (c d*) = (b* ⬝ᵥ c) • (a d*)`. -/
theorem vecMulVec_star_mul_vecMulVec_star [Fintype n] (a : m → 𝕜) (b c : n → 𝕜) (d : p → 𝕜) :
    Matrix.vecMulVec a (star b) * Matrix.vecMulVec c (star d) =
      (star b ⬝ᵥ c) • Matrix.vecMulVec a (star d) := by
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext i k
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]
  ring

/-- Conjugate transpose of a rank-1 outer product: `(a b*)ᴴ = b a*`. -/
theorem conjTranspose_vecMulVec_star (a : m → 𝕜) (b : n → 𝕜) :
    (Matrix.vecMulVec a (star b))ᴴ = Matrix.vecMulVec b (star a) := by
  ext j i; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_star_mulVec [Fintype n] (a : m → 𝕜) (b v : n → 𝕜) :
    Matrix.vecMulVec a (star b) *ᵥ v = (star b ⬝ᵥ v) • a := by
  rw [Matrix.vecMulVec_mulVec]; ext i; simp [smul_eq_mul, mul_comm]

private lemma star_dotProduct_self_eq_sum_norm_sq [Fintype m] (x : m → 𝕜) :
    star x ⬝ᵥ x = ((∑ i : m, ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.star_def,
    RCLike.conj_mul]

private lemma sum_norm_sq_eq_zero_iff [Fintype m] (x : m → 𝕜) :
    ∑ i : m, ‖x i‖ ^ 2 = 0 ↔ x = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun hx i _ ↦ by simp [hx]⟩

/-- Rank-1 outer-product Moore--Penrose inverse (`main.tex:702-704`):
`(x y*)† = (‖x‖² ‖y‖²)⁻¹ y x*`. Holds unconditionally by zero-inversion when `x = 0` or `y = 0`. -/
theorem pinv_vecMulVec_star [Fintype m] [Fintype n] (x : m → 𝕜) (y : n → 𝕜) :
    (Matrix.vecMulVec x (star y)).pinv =
      (((∑ i : m, ‖x i‖ ^ 2) * (∑ j : n, ‖y j‖ ^ 2) : ℝ) : 𝕜)⁻¹ •
        Matrix.vecMulVec y (star x) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : Matrix.vecMulVec (0 : m → 𝕜) (star y) = 0 := by
      ext i j; simp [Matrix.vecMulVec_apply]
    have h1 : Matrix.vecMulVec y (star (0 : m → 𝕜)) = 0 := by
      ext i j; simp [Matrix.vecMulVec_apply]
    rw [h0, h1, Matrix.pinv_zero, smul_zero]
  · by_cases hy : y = 0
    · subst hy
      have h0 : Matrix.vecMulVec x (star (0 : n → 𝕜)) = 0 := by
        ext i j; simp [Matrix.vecMulVec_apply]
      have h1 : Matrix.vecMulVec (0 : n → 𝕜) (star x) = 0 := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [h0, h1, Matrix.pinv_zero, smul_zero]
    · set nx : ℝ := ∑ i : m, ‖x i‖ ^ 2
      set ny : ℝ := ∑ j : n, ‖y j‖ ^ 2
      have hnx : (nx : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr ((sum_norm_sq_eq_zero_iff x).not.mpr hx)
      have hny : (ny : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr ((sum_norm_sq_eq_zero_iff y).not.mpr hy)
      have hdotx : star x ⬝ᵥ x = (nx : 𝕜) := star_dotProduct_self_eq_sum_norm_sq x
      have hdoty : star y ⬝ᵥ y = (ny : 𝕜) := star_dotProduct_self_eq_sum_norm_sq y
      set c : 𝕜 := ((nx * ny : ℝ) : 𝕜)⁻¹
      have hcxy : c * ((nx : 𝕜) * (ny : 𝕜)) = 1 := by
        dsimp [c]; rw [RCLike.ofReal_mul]; exact inv_mul_cancel₀ (mul_ne_zero hnx hny)
      have hcs : star c = c := by simp only [c, RCLike.star_def, map_inv₀, RCLike.conj_ofReal]
      have hns : star (nx : 𝕜) = (nx : 𝕜) := RCLike.conj_ofReal nx
      have hms : star (ny : 𝕜) = (ny : 𝕜) := RCLike.conj_ofReal ny
      refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
      rw [Matrix.isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, vecMulVec_star_mul_vecMulVec_star,
          hdoty, hdotx]
        rw [show c * (ny : 𝕜) * (nx : 𝕜) = 1 by linear_combination hcxy, one_smul]
      · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, vecMulVec_star_mul_vecMulVec_star,
          hdotx, hdoty]
        rw [show c * (c * (nx : 𝕜) * (ny : 𝕜)) = c by linear_combination c * hcxy]
      · simp only [Matrix.mul_smul, smul_smul, vecMulVec_star_mul_vecMulVec_star, hdoty,
          Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, star_mul',
          hcs, hms, mul_comm]
      · simp only [Matrix.smul_mul, smul_smul, vecMulVec_star_mul_vecMulVec_star, hdotx,
          Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, star_mul',
          hcs, hns, mul_comm]

/-- Euclidean-norm formulation of `pinv_vecMulVec_star`:
`(x y*)† = (‖WithLp.toLp 2 x‖² * ‖WithLp.toLp 2 y‖²)⁻¹ y x*`. -/
theorem pinv_vecMulVec_star_eq_norm_sq [Fintype m] [Fintype n] (x : m → 𝕜) (y : n → 𝕜) :
    (Matrix.vecMulVec x (star y)).pinv =
      ((‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 : ℝ) : 𝕜)⁻¹ •
        Matrix.vecMulVec y (star x) := by
  rw [pinv_vecMulVec_star, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

/-- Given an orthonormal family `u : ι → (m → 𝕜)` lying in `W : Submodule 𝕜 (EuclideanSpace 𝕜 m)`
with `Fintype.card ι = Module.finrank 𝕜 W`, the sum of rank-1 projectors `∑ k, u k (u k)*`
equals `W.starProjectionMatrix`. -/
theorem sum_vecMulVec_star_eq_starProjectionMatrix [Fintype m] [DecidableEq m] [Fintype ι]
    [DecidableEq ι] (W : Submodule 𝕜 (EuclideanSpace 𝕜 m)) {u : ι → (m → 𝕜)}
    (hu_mem : ∀ k, WithLp.toLp 2 (u k) ∈ W)
    (hu_ortho : ∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank 𝕜 W) :
    ∑ k : ι, Matrix.vecMulVec (u k) (star (u k)) = W.starProjectionMatrix := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hW : W = ⊥ :=
      Submodule.finrank_eq_zero.mp (by rw [← hcard, Fintype.card_eq_zero])
    have hproj : W.starProjectionMatrix = 0 := by
      apply Matrix.toEuclideanLin.injective; simp [hW]
    rw [hproj, Finset.univ_eq_empty, Finset.sum_empty]
  · let v : ι → W := fun k ↦ ⟨WithLp.toLp 2 (u k), hu_mem k⟩
    have hv_ortho : Orthonormal 𝕜 v := by
      rw [orthonormal_iff_ite]; intro a b
      change ⟪WithLp.toLp 2 (u a), WithLp.toLp 2 (u b)⟫_𝕜 = if a = b then 1 else 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hu_ortho a b
    let b0 : Module.Basis ι 𝕜 W := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard
    have hb0 : ⇑b0 = v := coe_basisOfOrthonormalOfCardEqFinrank hv_ortho hcard
    let b : OrthonormalBasis ι 𝕜 W := b0.toOrthonormalBasis (by rw [hb0]; exact hv_ortho)
    have hb_coe : ∀ k, (b k : EuclideanSpace 𝕜 m) = WithLp.toLp 2 (u k) := fun k ↦ by
      have h1 : b k = v k := by
        simpa [b, Module.Basis.coe_toOrthonormalBasis] using congrFun hb0 k
      exact congrArg Subtype.val h1
    obtain ⟨_, hproj⟩ :=
      Submodule.starProjectionMatrix_eq_conjTranspose_mul_of_orthonormalBasis W b
    rw [hproj]
    ext i j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, hb_coe, star_star]
    rfl

/-- Sum of rank-1 projectors `∑ k, u k (u k)*` of any orthonormal family `u` equals the
orthogonal projection matrix onto `Submodule.span 𝕜 (Set.range (WithLp.toLp 2 ∘ u))`. -/
theorem sum_vecMulVec_star_eq_starProjectionMatrix_span [Fintype m] [DecidableEq m] [Fintype ι]
    [DecidableEq ι] {u : ι → (m → 𝕜)}
    (hu_ortho : ∀ a b, star (u a) ⬝ᵥ u b = if a = b then 1 else 0) :
    ∑ k : ι, Matrix.vecMulVec (u k) (star (u k)) =
      (Submodule.span 𝕜 (Set.range fun k ↦ WithLp.toLp 2 (u k))).starProjectionMatrix := by
  let v : ι → EuclideanSpace 𝕜 m := fun k ↦ WithLp.toLp 2 (u k)
  have hv_ortho : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]; intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact hu_ortho a b
  exact sum_vecMulVec_star_eq_starProjectionMatrix (Submodule.span 𝕜 (Set.range v))
    (fun k ↦ Submodule.subset_span ⟨k, rfl⟩) hu_ortho
    (finrank_span_eq_card hv_ortho.linearIndependent).symm

private lemma finrank_ker_toEuclideanLin [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    Module.finrank 𝕜 (LinearMap.ker A.toEuclideanLin) = Fintype.card n - A.rank := by
  let e : (EuclideanSpace 𝕜 n) ≃ₗ[𝕜] (n → 𝕜) := WithLp.linearEquiv 2 𝕜 (n → 𝕜)
  have hmap : Submodule.map e.toLinearMap (LinearMap.ker A.toEuclideanLin) =
      LinearMap.ker A.mulVecLin := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨WithLp.toLp 2 x, ?_, rfl⟩⟩
    · rw [← hyx]; exact congrArg WithLp.ofLp hy
    · change WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 x).ofLp) = 0
      rw [WithLp.ofLp_toLp]; exact congrArg (WithLp.toLp 2) hx
  have hfin : Module.finrank 𝕜 (LinearMap.ker A.toEuclideanLin) =
      Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hsum := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hsum
  omega

/-- Any orthonormal family of size `|m| - A.rank` in `ker Aᴴ.mulVecLin` sums via rank-1
projectors to `1 - A * A.pinv`. -/
theorem sum_vecMulVec_star_eq_one_sub_mul_pinv [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n 𝕜) {g : Fin (Fintype.card m - A.rank) → (m → 𝕜)}
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0) :
    ∑ k, Matrix.vecMulVec (g k) (star (g k)) = 1 - A * A.pinv := by
  classical
  rw [Matrix.one_sub_mul_pinv_eq_starProjectionMatrix]
  refine sum_vecMulVec_star_eq_starProjectionMatrix (LinearMap.ker Aᴴ.toEuclideanLin) ?_ hg_ortho ?_
  · intro k; rw [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hg_mem k]; rfl
  · rw [Fintype.card_fin, finrank_ker_toEuclideanLin, Matrix.rank_conjTranspose]

/-- Any orthonormal family of size `|n| - A.rank` in `ker A.mulVecLin` sums via rank-1
projectors to `1 - A.pinv * A`. -/
theorem sum_vecMulVec_star_eq_one_sub_pinv_mul [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {f : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0) :
    ∑ k, Matrix.vecMulVec (f k) (star (f k)) = 1 - A.pinv * A := by
  classical
  rw [Matrix.one_sub_pinv_mul_eq_starProjectionMatrix]
  refine sum_vecMulVec_star_eq_starProjectionMatrix (LinearMap.ker A.toEuclideanLin) ?_ hf_ortho ?_
  · intro k; rw [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hf_mem k]; rfl
  · rw [Fintype.card_fin, finrank_ker_toEuclideanLin]

end RankOneAndProjectors

section MatrixToHilbertAndTMPI

variable {𝕜 m n p ι κ : Type*} [RCLike 𝕜]

private noncomputable def toEuclCLM [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
  A.toEuclideanLin.toContinuousLinearMap

private lemma toEuclCLM_injective [Fintype m] [Fintype n] [DecidableEq n] :
    Function.Injective (toEuclCLM (𝕜 := 𝕜) (m := m) (n := n)) := by
  intro A B h
  exact Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ DFunLike.congr_fun h x)

private lemma toEuclCLM_adjoint [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : (toEuclCLM A).adjoint = toEuclCLM Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (toEuclCLM Aᴴ) (toEuclCLM A)).mpr
    fun x y ↦ ?_).symm
  change ⟪toEuclCLM Aᴴ x, y⟫_𝕜 = ⟪x, toEuclCLM A y⟫_𝕜
  dsimp [toEuclCLM]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma toEuclCLM_sum [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype ι] (A : ι → Matrix m n 𝕜) :
    toEuclCLM (∑ k : ι, A k) = ∑ k : ι, toEuclCLM (A k) := by
  ext x i; simp [toEuclCLM, Matrix.toLpLin_apply, Finset.sum_apply]

private lemma mem_ker_toEuclCLM_iff [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    x ∈ (toEuclCLM A).ker ↔ x.ofLp ∈ LinearMap.ker A.mulVecLin := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toEuclCLM,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVecLin_apply]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩

private lemma mem_range_toEuclCLM_iff [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    y ∈ (toEuclCLM A).range ↔ y.ofLp ∈ LinearMap.range A.mulVecLin := by
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, toEuclCLM,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVecLin_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.ofLp, congrArg WithLp.ofLp hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨WithLp.toLp 2 x, by rw [WithLp.ofLp_toLp, hx, WithLp.toLp_ofLp]⟩⟩

private lemma moorePenrose_toEuclCLM [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (hA : IsClosed ((toEuclCLM A).range : Set (EuclideanSpace 𝕜 m))) :
    (toEuclCLM A).moorePenrose hA = toEuclCLM A.pinv := by
  symm
  rw [← ContinuousLinearMap.eq_moorePenrose_iff_isMoorePenroseInverse]
  have hmp := Matrix.isMoorePenroseInverse_pinv A
  have hlin := Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
    hmp.1 hmp.2.1 hmp.2.2.1 hmp.2.2.2
  change LinearMap.IsMoorePenroseInverse A.toEuclideanLin A.pinv.toEuclideanLin
  exact hlin

private lemma moorePenrose_congr_clm {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] {T₁ T₂ : H₁ →L[𝕜] H₂} (h : T₁ = T₂)
    (h1 : IsClosed (T₁.range : Set H₂)) (h2 : IsClosed (T₂.range : Set H₂)) :
    T₁.moorePenrose h1 = T₂.moorePenrose h2 := by
  subst h; rfl

private lemma range_mulVecLin_le_ker_iff [Fintype n] [Fintype p]
    (X : Matrix m p 𝕜) (Y : Matrix p n 𝕜) :
    LinearMap.range Y.mulVecLin ≤ LinearMap.ker X.mulVecLin ↔ X * Y = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hz : X.mulVecLin (Y.mulVecLin (Pi.single j 1)) = 0 :=
      h (LinearMap.mem_range_self Y.mulVecLin (Pi.single j 1))
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one] at hz
    exact congrFun hz i
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]

private lemma range_conjTranspose_le_ker_iff [Fintype m] [Fintype n] (A B : Matrix m n 𝕜) :
    LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  rw [range_mulVecLin_le_ker_iff A Bᴴ, range_mulVecLin_le_ker_iff B Aᴴ]
  exact ⟨fun h ↦ by simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h,
    fun h ↦ by simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h⟩

private lemma range_le_ker_conjTranspose_iff [Fintype m] [Fintype n] (A B : Matrix m n 𝕜) :
    LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin ↔
      LinearMap.range A.mulVecLin ≤ LinearMap.ker Bᴴ.mulVecLin := by
  simpa only [Matrix.conjTranspose_conjTranspose] using range_conjTranspose_le_ker_iff Aᴴ Bᴴ

/-- Bridge from Hilbert-space `OperatorsCore.moorePenrose_sum_eq_sum_moorePenrose` to finite
matrices: if `R(A k) ≤ N(A k'*)` and `R(A k*) ≤ N(A k')` for all `k ≠ k'`, then
`(∑ k, A k).pinv = ∑ k, (A k).pinv`. -/
theorem pinv_sum_eq_sum_pinv [Fintype m] [Fintype n] [Fintype ι] (A : ι → Matrix m n 𝕜)
    (hRange : ∀ k k', k ≠ k' → LinearMap.range (A k).mulVecLin ≤ LinearMap.ker (A k')ᴴ.mulVecLin)
    (hRangeAdj : ∀ k k', k ≠ k' →
      LinearMap.range (A k)ᴴ.mulVecLin ≤ LinearMap.ker (A k').mulVecLin) :
    (∑ k : ι, A k).pinv = ∑ k : ι, (A k).pinv := by
  classical
  let T : ι → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m := fun k ↦ toEuclCLM (A k)
  have hClosed : ∀ k, IsClosed ((T k).range : Set (EuclideanSpace 𝕜 m)) :=
    fun k ↦ Submodule.isClosed_of_finiteDimensional _
  have hTRange : ∀ k k', k ≠ k' → (T k).range ≤ (T k').adjoint.ker := fun k k' hk y hy ↦ by
    rw [toEuclCLM_adjoint, mem_ker_toEuclCLM_iff]
    exact hRange k k' hk ((mem_range_toEuclCLM_iff (A k) y).mp hy)
  have hTRangeAdj : ∀ k k', k ≠ k' → (T k).adjoint.range ≤ (T k').ker := fun k k' hk x hx ↦ by
    rw [mem_ker_toEuclCLM_iff]; rw [toEuclCLM_adjoint] at hx
    exact hRangeAdj k k' hk ((mem_range_toEuclCLM_iff (A k)ᴴ x).mp hx)
  have hTSum : IsClosed ((∑ k : ι, T k).range : Set (EuclideanSpace 𝕜 m)) :=
    isClosed_range_sum T hClosed hTRange hTRangeAdj
  have hOp := moorePenrose_sum_eq_sum_moorePenrose T hClosed hTRange hTRangeAdj hTSum
  have hSumEq : ∑ k : ι, T k = toEuclCLM (∑ k : ι, A k) := (toEuclCLM_sum A).symm
  have hClosedSum : IsClosed ((toEuclCLM (∑ k : ι, A k)).range : Set (EuclideanSpace 𝕜 m)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hLHS : (∑ k : ι, T k).moorePenrose hTSum = toEuclCLM (∑ k : ι, A k).pinv :=
    (moorePenrose_congr_clm hSumEq hTSum hClosedSum).trans (moorePenrose_toEuclCLM _ hClosedSum)
  have hRHS : ∑ k : ι, (T k).moorePenrose (hClosed k) = toEuclCLM (∑ k : ι, (A k).pinv) := by
    rw [toEuclCLM_sum]
    exact Finset.sum_congr rfl fun k _ ↦ moorePenrose_toEuclCLM (A k) (hClosed k)
  rw [hLHS, hRHS] at hOp
  exact toEuclCLM_injective hOp

/-- Explicit Moore--Penrose inverse of a sum of orthogonal rank-1 outer products:
`(∑ k, d k • g k f k*)† = ∑ k, (d k)⁻¹ • f k g k*`. -/
theorem pinv_sum_smul_vecMulVec_star [Fintype m] [Fintype n] [Fintype κ] [DecidableEq κ]
    {f : κ → (n → 𝕜)} {g : κ → (m → 𝕜)} {d : κ → 𝕜}
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    (hd : ∀ k, d k ≠ 0) :
    (∑ k : κ, d k • Matrix.vecMulVec (g k) (star (f k))).pinv =
      ∑ k : κ, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) := by
  let B : κ → Matrix m n 𝕜 := fun k ↦ d k • Matrix.vecMulVec (g k) (star (f k))
  have hRange : ∀ k k', k ≠ k' →
      LinearMap.range (B k).mulVecLin ≤ LinearMap.ker (B k')ᴴ.mulVecLin := fun k k' hk ↦ by
    rw [range_mulVecLin_le_ker_iff]
    simp only [B, Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, Matrix.smul_mul,
      Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hg_ortho k' k,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm, zero_smul, smul_zero]
  have hRangeAdj : ∀ k k', k ≠ k' →
      LinearMap.range (B k)ᴴ.mulVecLin ≤ LinearMap.ker (B k').mulVecLin := fun k k' hk ↦ by
    rw [range_mulVecLin_le_ker_iff]
    simp only [B, Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, Matrix.smul_mul,
      Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hf_ortho k' k,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm, zero_smul, smul_zero]
  rw [pinv_sum_eq_sum_pinv B hRange hRangeAdj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnf : ∑ i : n, ‖f k i‖ ^ 2 = 1 := RCLike.ofReal_injective <| by
    rw [← star_dotProduct_self_eq_sum_norm_sq, hf_ortho k k,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, RCLike.ofReal_one]
  have hng : ∑ i : m, ‖g k i‖ ^ 2 = 1 := RCLike.ofReal_injective <| by
    rw [← star_dotProduct_self_eq_sum_norm_sq, hg_ortho k k,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, RCLike.ofReal_one]
  dsimp [B]
  rw [pinv_smul_of_ne_zero (hd k), pinv_vecMulVec_star, hnf, hng, mul_one, RCLike.ofReal_one,
    inv_one, one_smul]

/-- General-index form of Theorem `T MPI expression` (`main.tex:759-769`): for any finite index
type `κ` and orthonormal families `f` in `N(A)` and `g` in `N(A*)` with nonzero weights `d`,
`A† = (A + ∑ k, d k • g k f k*)† - ∑ k, (d k)⁻¹ • f k g k*`. -/
theorem pinv_eq_pinv_add_sum_vecMulVec_sub_of_orthonormal [Fintype m] [Fintype n] [Fintype κ]
    [DecidableEq κ] (A : Matrix m n 𝕜) {f : κ → (n → 𝕜)} {g : κ → (m → 𝕜)} {d : κ → 𝕜}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    (hd : ∀ k, d k ≠ 0) :
    A.pinv =
      (A + ∑ k : κ, d k • Matrix.vecMulVec (g k) (star (f k))).pinv -
        ∑ k : κ, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) := by
  let B : Matrix m n 𝕜 := ∑ k : κ, d k • Matrix.vecMulVec (g k) (star (f k))
  let C : Bool → Matrix m n 𝕜 := fun b ↦ cond b A B
  have hBA : LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    simp [B, Matrix.sum_mulVec, Matrix.smul_mulVec, vecMulVec_star_mulVec,
      Matrix.mulVec_sum, Matrix.mulVec_smul, hg_mem]
  have hBAdjA : LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    simp [B, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mulVec,
      Matrix.smul_mulVec, vecMulVec_star_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, hf_mem]
  have hRange : ∀ k k', k ≠ k' →
      LinearMap.range (C k).mulVecLin ≤ LinearMap.ker (C k')ᴴ.mulVecLin := fun k k' hk ↦ by
    cases k <;> cases k' <;> first | exact absurd rfl hk | exact hBA |
      exact (range_le_ker_conjTranspose_iff A B).mp hBA
  have hRangeAdj : ∀ k k', k ≠ k' →
      LinearMap.range (C k)ᴴ.mulVecLin ≤ LinearMap.ker (C k').mulVecLin := fun k k' hk ↦ by
    cases k <;> cases k' <;> first | exact absurd rfl hk | exact hBAdjA |
      exact (range_conjTranspose_le_ker_iff A B).mp hBAdjA
  have hsum := pinv_sum_eq_sum_pinv C hRange hRangeAdj
  simp only [Fintype.sum_bool, C, Bool.cond_true, Bool.cond_false] at hsum
  have hBpinv := pinv_sum_smul_vecMulVec_star hf_ortho hg_ortho hd
  change (A + B).pinv = A.pinv + B.pinv at hsum
  rw [hsum, hBpinv, add_sub_cancel_right]

/-- Theorem `T MPI expression` (`main.tex:759-769`): for `A : Matrix m n 𝕜`, `r = A.rank`,
arbitrary `q' : ℕ` (in particular `r ≤ q' ≤ min |m| |n|`), orthonormal `f` in `N(A)` and `g` in
`N(A*)` of size `q' - r`, and nonzero weights `d`,
`A† = (A + ∑ k, d k • g k f k*)† - ∑ k, (d k)⁻¹ • f k g k*` (proved via
`pinv_eq_pinv_add_sum_vecMulVec_sub_of_orthonormal`). -/
theorem pinv_eq_pinv_add_sum_vecMulVec_sub [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (q' : ℕ)
    {f : Fin (q' - A.rank) → (n → 𝕜)} {g : Fin (q' - A.rank) → (m → 𝕜)}
    {d : Fin (q' - A.rank) → 𝕜}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    (hd : ∀ k, d k ≠ 0) :
    A.pinv =
      (A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))).pinv -
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) :=
  pinv_eq_pinv_add_sum_vecMulVec_sub_of_orthonormal A hf_mem hf_ortho hg_mem hg_ortho hd

end MatrixToHilbertAndTMPI

section FullRankAndLiterature

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma mul_pinv_eq_zero_of_range_conjTranspose_le_ker [Fintype m] [Fintype n]
    {A B : Matrix m n 𝕜} (h : LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    A * B.pinv = 0 := by
  rw [← Matrix.range_mulVecLin_pinv] at h
  exact (range_mulVecLin_le_ker_iff A B.pinv).mp h

private lemma pinv_mul_eq_zero_of_range_le_ker_conjTranspose [Fintype m] [Fintype n]
    {A B : Matrix m n 𝕜} (h : LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin) :
    A.pinv * B = 0 := by
  have h' : LinearMap.range Aᴴᴴ.mulVecLin ≤ LinearMap.ker Bᴴ.mulVecLin := by
    rw [Matrix.conjTranspose_conjTranspose]; exact (range_le_ker_conjTranspose_iff A B).mp h
  have h0 : Bᴴ * Aᴴ.pinv = 0 := mul_pinv_eq_zero_of_range_conjTranspose_le_ker h'
  have hct := congrArg Matrix.conjTranspose h0
  simpa only [Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using hct

private lemma vecMulVec_star_mul_pinv {p : Type*} [Fintype m] [Fintype n] (A : Matrix m n 𝕜)
    {u : p → 𝕜} {v : n → 𝕜} (hv : A *ᵥ v = 0) :
    Matrix.vecMulVec u (star v) * A.pinv = 0 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  have hcol : A.pinv.col j ∈ LinearMap.range Aᴴ.mulVecLin := by
    rw [← Matrix.range_mulVecLin_pinv]; exact Matrix.col_mem_range_mulVecLin A.pinv j
  have hdot : star (A.pinv.col j) ⬝ᵥ v = 0 :=
    Matrix.star_dotProduct_eq_zero_of_mem_range_conjTranspose_of_mem_ker hcol hv
  have hdot' : star v ⬝ᵥ A.pinv.col j = 0 := by
    have hc := congrArg star hdot
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
      mul_comm] using hc
  calc ∑ k : n, u i * star (v k) * A.pinv k j
      = u i * (star v ⬝ᵥ A.pinv.col j) := by
          simp only [dotProduct, Pi.star_apply, Matrix.col_apply, Finset.mul_sum, mul_assoc]
    _ = 0 := by rw [hdot', mul_zero]

private lemma mul_vecMulVec_eq_zero_of_mulVec_eq_zero {p : Type*} [Fintype n]
    (A : Matrix m n 𝕜) {f : n → 𝕜} (g : p → 𝕜) (hf : A *ᵥ f = 0) :
    A * Matrix.vecMulVec f (star g) = 0 := by
  rw [Matrix.mul_vecMulVec, hf]; ext i j; simp [Matrix.vecMulVec_apply]

/-- For `f : Fin (|n| - A.rank) → (n → 𝕜)` orthonormal in `N(A)` and nonzero `d`, the matrix
`Aᴴ * A + ∑ k, (d k)^2 • f k f k*` is invertible (`IsUnit`), even for complex `d`. -/
theorem isUnit_conjTranspose_mul_add_sum_sq_vecMulVec [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {f : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    {d : Fin (Fintype.card n - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    IsUnit (Aᴴ * A + ∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro x hx
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.sum_mulVec] at hx
  have hsum_mem : ∑ k, (d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) *ᵥ x ∈
      LinearMap.ker A.mulVecLin := Submodule.sum_mem _ fun k _ ↦ by
    rw [Matrix.smul_mulVec, vecMulVec_star_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hf_mem k))
  have hgram_mem : (Aᴴ * A) *ᵥ x ∈ LinearMap.range Aᴴ.mulVecLin := by
    rw [← Matrix.mulVec_mulVec]; exact ⟨A *ᵥ x, rfl⟩
  have hdisj : LinearMap.ker A.mulVecLin ⊓ LinearMap.range Aᴴ.mulVecLin = ⊥ :=
    (Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose A).disjoint.eq_bot
  have hgram0 : (Aᴴ * A) *ᵥ x = 0 := by
    have hmem : (Aᴴ * A) *ᵥ x ∈ LinearMap.ker A.mulVecLin ⊓ LinearMap.range Aᴴ.mulVecLin :=
      ⟨by rw [eq_neg_of_add_eq_zero_left hx]; exact Submodule.neg_mem _ hsum_mem, hgram_mem⟩
    rwa [hdisj, Submodule.mem_bot] at hmem
  have hsum0 : ∑ k, (d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) *ᵥ x = 0 := by
    rwa [hgram0, zero_add] at hx
  have hAx0 : A *ᵥ x = 0 := dotProduct_star_self_eq_zero.mp <| by
    calc star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
        = (star x ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ x) := by simp [Matrix.star_mulVec]
      _ = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hgram0, dotProduct_zero]
  have hdot_f : ∀ k₀, star (f k₀) ⬝ᵥ x = 0 := fun k₀ ↦ by
    have hk0 := congrArg (star (f k₀) ⬝ᵥ ·) hsum0
    rw [dotProduct_zero, dotProduct_sum] at hk0
    have hterm : ∑ k, star (f k₀) ⬝ᵥ ((d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) *ᵥ x) =
        d k₀ ^ 2 * (star (f k₀) ⬝ᵥ x) := by
      rw [Finset.sum_eq_single k₀]
      · rw [Matrix.smul_mulVec, vecMulVec_star_mulVec, dotProduct_smul, dotProduct_smul,
          hf_ortho k₀ k₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul, smul_eq_mul,
          mul_one]
      · intro k _ hk
        rw [Matrix.smul_mulVec, vecMulVec_star_mulVec, dotProduct_smul, dotProduct_smul,
          hf_ortho k₀ k, ite_eq_right_iff.mpr fun h ↦ absurd h hk.symm]
        simp only [smul_zero]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hterm] at hk0
    exact (mul_eq_zero.mp hk0).resolve_left (pow_ne_zero 2 (hd k₀))
  have hmul : (1 - A.pinv * A) *ᵥ x = x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hAx0, Matrix.mulVec_zero,
      sub_zero]
  rw [← hmul, ← sum_vecMulVec_star_eq_one_sub_pinv_mul A hf_mem hf_ortho, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [vecMulVec_star_mulVec, hdot_f k, zero_smul]

/-- Part (i) of `C MPI expression full rank` (`main.tex:782`) in cast-free form for `|n| ≤ |m|`:
`A† = (A* A + ∑ k, d k^2 f k f k*)⁻¹ (A* + ∑ k, d k f k g k*) - ∑ k, (d k)⁻¹ f k g k*`. -/
theorem pinv_eq_conjTranspose_mul_add_sum_sq_vecMulVec_inv_mul [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {f : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (g : Fin (Fintype.card n - A.rank) → (m → 𝕜))
    {d : Fin (Fintype.card n - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    A.pinv =
      (Aᴴ * A + ∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k)))⁻¹ *
          (Aᴴ + ∑ k, d k • Matrix.vecMulVec (f k) (star (g k))) -
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) := by
  let M : Matrix n n 𝕜 := Aᴴ * A + ∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_conjTranspose_mul_add_sum_sq_vecMulVec A hf_mem
      hf_ortho hd)
  have h2 : (Aᴴ * A) * ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) = 0 := by
    rw [Matrix.mul_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.mul_assoc, mul_vecMulVec_eq_zero_of_mulVec_eq_zero A (g k)
      (hf_mem k), Matrix.mul_zero, smul_zero]
  have h3 : (∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) * A.pinv = 0 := by
    rw [Matrix.sum_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.smul_mul, vecMulVec_star_mul_pinv A (hf_mem k), smul_zero]
  have h4 : (∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) *
        ∑ j, (d j)⁻¹ • Matrix.vecMulVec (f j) (star (g j)) =
      ∑ k, d k • Matrix.vecMulVec (f k) (star (g k)) := by
    rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hf_ortho k k,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul, smul_smul, sq, mul_assoc,
        mul_inv_cancel₀ (hd k), mul_one]
    · intro j _ hj
      rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hf_ortho k j,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm, zero_smul, smul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hprod : M * (A.pinv + ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) =
      Aᴴ + ∑ k, d k • Matrix.vecMulVec (f k) (star (g k)) := by
    dsimp [M]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.conjTranspose_mul_self_mul_pinv A,
      h2, h3, h4, add_zero, zero_add]
  have hinv := congrArg (M⁻¹ * ·) hprod
  rw [← Matrix.mul_assoc, M.nonsing_inv_mul hdet, Matrix.one_mul] at hinv
  exact eq_sub_of_add_eq hinv

/-- For `g : Fin (|m| - A.rank) → (m → 𝕜)` orthonormal in `N(A*)` and nonzero `d`, the matrix
`A * Aᴴ + ∑ k, (d k)^2 • g k g k*` is invertible (`IsUnit`), even for complex `d`. -/
theorem isUnit_mul_conjTranspose_add_sum_sq_vecMulVec [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n 𝕜) {g : Fin (Fintype.card m - A.rank) → (m → 𝕜)}
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    {d : Fin (Fintype.card m - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    IsUnit (A * Aᴴ + ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k))) := by
  let e : Fin (Fintype.card m - Aᴴ.rank) ≃ Fin (Fintype.card m - A.rank) :=
    finCongr (by rw [Matrix.rank_conjTranspose])
  have hU := isUnit_conjTranspose_mul_add_sum_sq_vecMulVec Aᴴ (f := g ∘ e)
    (fun k ↦ hg_mem (e k)) (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hg_ortho (e a) (e b))
    (fun k ↦ hd (e k))
  have heq : A * Aᴴ + ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k)) =
      Aᴴᴴ * Aᴴ + ∑ k, d (e k) ^ 2 • Matrix.vecMulVec ((g ∘ e) k) (star ((g ∘ e) k)) := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact congrArg (A * Aᴴ + ·) (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  rwa [heq]

/-- Part (ii) of `C MPI expression full rank` (`main.tex:783`) in cast-free form for `|m| ≤ |n|`:
`A† = (A* + ∑ k, d k f k g k*) (A A* + ∑ k, d k^2 g k g k*)⁻¹ - ∑ k, (d k)⁻¹ f k g k*`. -/
theorem pinv_eq_mul_conjTranspose_add_sum_sq_vecMulVec_inv [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n 𝕜) (f : Fin (Fintype.card m - A.rank) → (n → 𝕜))
    {g : Fin (Fintype.card m - A.rank) → (m → 𝕜)}
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    {d : Fin (Fintype.card m - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    A.pinv =
      (Aᴴ + ∑ k, d k • Matrix.vecMulVec (f k) (star (g k))) *
          (A * Aᴴ + ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k)))⁻¹ -
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) := by
  let e : Fin (Fintype.card m - Aᴴ.rank) ≃ Fin (Fintype.card m - A.rank) :=
    finCongr (by rw [Matrix.rank_conjTranspose])
  have h1 := pinv_eq_conjTranspose_mul_add_sum_sq_vecMulVec_inv_mul Aᴴ (f := g ∘ e)
    (fun k ↦ hg_mem (e k)) (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hg_ortho (e a) (e b))
    (f ∘ e) (fun k ↦ star_ne_zero.mpr (hd (e k)))
  have hct := congrArg Matrix.conjTranspose h1
  dsimp only [Function.comp_apply] at hct
  rw [Matrix.pinv_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv] at hct
  have hsum_fg :
      (∑ k, (star (d (e k)))⁻¹ • Matrix.vecMulVec (g (e k)) (star (f (e k))))ᴴ =
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) := by
    rw [Matrix.conjTranspose_sum]
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    rw [Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, star_inv₀, star_star]
  have hsum_fg2 :
      (Aᴴᴴ + ∑ k, star (d (e k)) • Matrix.vecMulVec (g (e k)) (star (f (e k))))ᴴ =
        Aᴴ + ∑ k, d k • Matrix.vecMulVec (f k) (star (g k)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum]
    exact congrArg (Aᴴ + ·) (Fintype.sum_equiv e _ _ fun k ↦ by
      rw [Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, star_star])
  have hsum_gg :
      (Aᴴᴴ * Aᴴ + ∑ k, star (d (e k)) ^ 2 • Matrix.vecMulVec (g (e k)) (star (g (e k))))ᴴ =
        A * Aᴴ + ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sum]
    exact congrArg (A * Aᴴ + ·) (Fintype.sum_equiv e _ _ fun k ↦ by
      rw [Matrix.conjTranspose_smul, conjTranspose_vecMulVec_star, star_pow, star_star])
  rwa [hsum_fg, hsum_fg2, hsum_gg] at hct

private lemma mul_add_sum_vecMulVec_eq_one_of_card_eq [Fintype m] [DecidableEq m] [Fintype n]
    (hmn : Fintype.card m = Fintype.card n) (A : Matrix m n 𝕜)
    {f : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    {g : Fin (Fintype.card n - A.rank) → (m → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    {d : Fin (Fintype.card n - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    (A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))) *
        (A.pinv + ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) = 1 := by
  have hAf : A * ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) = 0 := by
    rw [Matrix.mul_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_smul, mul_vecMulVec_eq_zero_of_mulVec_eq_zero A (g k) (hf_mem k), smul_zero]
  have hfAp : (∑ k, d k • Matrix.vecMulVec (g k) (star (f k))) * A.pinv = 0 := by
    rw [Matrix.sum_mul]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.smul_mul, vecMulVec_star_mul_pinv A (hf_mem k), smul_zero]
  have hcross : (∑ k, d k • Matrix.vecMulVec (g k) (star (f k))) *
        ∑ j, (d j)⁻¹ • Matrix.vecMulVec (f j) (star (g j)) =
      ∑ k, Matrix.vecMulVec (g k) (star (g k)) := by
    rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hf_ortho k k,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul, smul_smul, mul_inv_cancel₀ (hd k),
        one_smul]
    · intro j _ hj
      rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hf_ortho k j,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm, zero_smul, smul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  let e : Fin (Fintype.card m - A.rank) ≃ Fin (Fintype.card n - A.rank) :=
    finCongr (by rw [hmn])
  have hsum_eq : ∑ k, Matrix.vecMulVec (g k) (star (g k)) =
      ∑ k, Matrix.vecMulVec (g (e k)) (star (g (e k))) :=
    (Fintype.sum_equiv e (fun k ↦ Matrix.vecMulVec (g (e k)) (star (g (e k))))
      (fun k ↦ Matrix.vecMulVec (g k) (star (g k))) fun _ ↦ rfl).symm
  have hproj : ∑ k, Matrix.vecMulVec (g k) (star (g k)) = 1 - A * A.pinv := by
    rw [hsum_eq]
    exact sum_vecMulVec_star_eq_one_sub_mul_pinv A (fun k ↦ hg_mem (e k))
      (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hg_ortho (e a) (e b))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAf, hfAp, hcross, hproj, add_zero, zero_add,
    add_sub_cancel]

/-- Ben-Israel--Greville (2003, Ex. 53) multiplicative identity (`main.tex:791-795`):
`(A + ∑ k, d k g k f k*) * (A† + ∑ k, (d k)⁻¹ f k g k*) = 1`. -/
theorem mul_add_sum_vecMulVec_eq_one [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    {f g : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    {d : Fin (Fintype.card n - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    (A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))) *
        (A.pinv + ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) = 1 :=
  mul_add_sum_vecMulVec_eq_one_of_card_eq rfl A hf_mem hf_ortho hg_mem hg_ortho hd

/-- Invertibility of `A + ∑ k, d k g k f k*` for square matrices (`C MPI expression full rank`
(iii)). -/
theorem isUnit_add_sum_vecMulVec [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    {f g : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    {d : Fin (Fintype.card n - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    IsUnit (A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| Matrix.isUnit_det_of_right_inverse
    (mul_add_sum_vecMulVec_eq_one A hf_mem hf_ortho hg_mem hg_ortho hd)

/-- Part (iii) of `C MPI expression full rank` (`main.tex:784`): for square `A : Matrix n n 𝕜`,
`A† = (A + ∑ k, d k g k f k*)⁻¹ - ∑ k, (d k)⁻¹ f k g k*`. -/
theorem pinv_eq_add_sum_vecMulVec_inv_sub [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    {f g : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    {d : Fin (Fintype.card n - A.rank) → 𝕜} (hd : ∀ k, d k ≠ 0) :
    A.pinv =
      (A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k)))⁻¹ -
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) := by
  have hmul := mul_add_sum_vecMulVec_eq_one A hf_mem hf_ortho hg_mem hg_ortho hd
  exact eq_sub_of_add_eq ((A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))).inv_eq_right_inv
    hmul).symm

private lemma reindex_inv_eq_of_mul_eq_one [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m n 𝕜) (N : Matrix n m 𝕜)
    (hMN : M * N = 1) :
    IsUnit (M.reindex e (Equiv.refl n)) ∧
      ((M.reindex e (Equiv.refl n))⁻¹).reindex (Equiv.refl n) e.symm = N := by
  have hmul : M.reindex e (Equiv.refl n) * N.reindex (Equiv.refl n) e = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
    have hij := congrFun (congrFun hMN (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] at hij
    exact hij
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul), ?_⟩
  rw [Matrix.inv_eq_right_inv hmul]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Unified `C MPI expression full rank` (`main.tex:775-786`) matching the paper's
`q = min |m| |n|` index set `Fin (q - r)`, covering (i) `|n| ≤ |m|`, (ii) `|m| ≤ |n|`, and
(iii) `|m| = |n|`. -/
theorem c_mpi_expression_full_rank [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜)
    {f : Fin (min (Fintype.card m) (Fintype.card n) - A.rank) → (n → 𝕜)}
    {g : Fin (min (Fintype.card m) (Fintype.card n) - A.rank) → (m → 𝕜)}
    {d : Fin (min (Fintype.card m) (Fintype.card n) - A.rank) → 𝕜}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0)
    (hg_mem : ∀ k, Aᴴ *ᵥ g k = 0)
    (hg_ortho : ∀ a b, star (g a) ⬝ᵥ g b = if a = b then 1 else 0)
    (hd : ∀ k, d k ≠ 0) :
    (Fintype.card n ≤ Fintype.card m →
      IsUnit (Aᴴ * A + ∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) ∧
        A.pinv =
          (Aᴴ * A + ∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k)))⁻¹ *
              (Aᴴ + ∑ k, d k • Matrix.vecMulVec (f k) (star (g k))) -
            ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) ∧
    (Fintype.card m ≤ Fintype.card n →
      IsUnit (A * Aᴴ + ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k))) ∧
        A.pinv =
          (Aᴴ + ∑ k, d k • Matrix.vecMulVec (f k) (star (g k))) *
              (A * Aᴴ + ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k)))⁻¹ -
            ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) ∧
    (Fintype.card m = Fintype.card n →
      (∀ e : m ≃ n,
        IsUnit ((A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))).reindex e
          (Equiv.refl n)) ∧
        A.pinv =
          ((A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))).reindex e
              (Equiv.refl n))⁻¹.reindex (Equiv.refl n) e.symm -
            ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) ∧
      (A + ∑ k, d k • Matrix.vecMulVec (g k) (star (f k))) *
        (A.pinv + ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) = 1) := by
  refine ⟨fun hnm ↦ ?_, fun hmn ↦ ?_, fun hmn ↦ ?_⟩
  · let e : Fin (Fintype.card n - A.rank) ≃ Fin (min (Fintype.card m) (Fintype.card n) - A.rank) :=
      finCongr (by rw [min_eq_right hnm])
    have hU := isUnit_conjTranspose_mul_add_sum_sq_vecMulVec A (f := f ∘ e)
      (fun k ↦ hf_mem (e k)) (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hf_ortho (e a) (e b))
      (fun k ↦ hd (e k))
    have hP := pinv_eq_conjTranspose_mul_add_sum_sq_vecMulVec_inv_mul A (f := f ∘ e)
      (fun k ↦ hf_mem (e k)) (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hf_ortho (e a) (e b))
      (g ∘ e) (fun k ↦ hd (e k))
    have he1 : ∑ k, d (e k) ^ 2 • Matrix.vecMulVec ((f ∘ e) k) (star ((f ∘ e) k)) =
        ∑ k, d k ^ 2 • Matrix.vecMulVec (f k) (star (f k)) :=
      Fintype.sum_equiv e _ (fun k ↦ d k ^ 2 • Matrix.vecMulVec (f k) (star (f k))) fun _ ↦ rfl
    have he2 : ∑ k, d (e k) • Matrix.vecMulVec ((f ∘ e) k) (star ((g ∘ e) k)) =
        ∑ k, d k • Matrix.vecMulVec (f k) (star (g k)) :=
      Fintype.sum_equiv e _ (fun k ↦ d k • Matrix.vecMulVec (f k) (star (g k))) fun _ ↦ rfl
    have he3 : ∑ k, (d (e k))⁻¹ • Matrix.vecMulVec ((f ∘ e) k) (star ((g ∘ e) k)) =
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) :=
      Fintype.sum_equiv e _ (fun k ↦ (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) fun _ ↦ rfl
    rw [he1] at hU hP; rw [he2, he3] at hP
    exact ⟨hU, hP⟩
  · let e : Fin (Fintype.card m - A.rank) ≃ Fin (min (Fintype.card m) (Fintype.card n) - A.rank) :=
      finCongr (by rw [min_eq_left hmn])
    have hU := isUnit_mul_conjTranspose_add_sum_sq_vecMulVec A (g := g ∘ e)
      (fun k ↦ hg_mem (e k)) (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hg_ortho (e a) (e b))
      (fun k ↦ hd (e k))
    have hP := pinv_eq_mul_conjTranspose_add_sum_sq_vecMulVec_inv A (f ∘ e) (g := g ∘ e)
      (fun k ↦ hg_mem (e k)) (fun a b ↦ by simpa [e.apply_eq_iff_eq] using hg_ortho (e a) (e b))
      (fun k ↦ hd (e k))
    have he1 : ∑ k, d (e k) ^ 2 • Matrix.vecMulVec ((g ∘ e) k) (star ((g ∘ e) k)) =
        ∑ k, d k ^ 2 • Matrix.vecMulVec (g k) (star (g k)) :=
      Fintype.sum_equiv e _ (fun k ↦ d k ^ 2 • Matrix.vecMulVec (g k) (star (g k))) fun _ ↦ rfl
    have he2 : ∑ k, d (e k) • Matrix.vecMulVec ((f ∘ e) k) (star ((g ∘ e) k)) =
        ∑ k, d k • Matrix.vecMulVec (f k) (star (g k)) :=
      Fintype.sum_equiv e _ (fun k ↦ d k • Matrix.vecMulVec (f k) (star (g k))) fun _ ↦ rfl
    have he3 : ∑ k, (d (e k))⁻¹ • Matrix.vecMulVec ((f ∘ e) k) (star ((g ∘ e) k)) =
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) :=
      Fintype.sum_equiv e _ (fun k ↦ (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) fun _ ↦ rfl
    rw [he1] at hU hP; rw [he2, he3] at hP
    exact ⟨hU, hP⟩
  · let e0 : Fin (Fintype.card n - A.rank) ≃ Fin (min (Fintype.card m) (Fintype.card n) - A.rank) :=
      finCongr (by rw [min_eq_right hmn.ge])
    have hM := mul_add_sum_vecMulVec_eq_one_of_card_eq hmn A (f := f ∘ e0) (g := g ∘ e0)
      (fun k ↦ hf_mem (e0 k)) (fun a b ↦ by simpa [e0.apply_eq_iff_eq] using hf_ortho (e0 a) (e0 b))
      (fun k ↦ hg_mem (e0 k)) (fun a b ↦ by simpa [e0.apply_eq_iff_eq] using hg_ortho (e0 a) (e0 b))
      (fun k ↦ hd (e0 k))
    have he1 : ∑ k, d (e0 k) • Matrix.vecMulVec ((g ∘ e0) k) (star ((f ∘ e0) k)) =
        ∑ k, d k • Matrix.vecMulVec (g k) (star (f k)) :=
      Fintype.sum_equiv e0 _ (fun k ↦ d k • Matrix.vecMulVec (g k) (star (f k))) fun _ ↦ rfl
    have he2 : ∑ k, (d (e0 k))⁻¹ • Matrix.vecMulVec ((f ∘ e0) k) (star ((g ∘ e0) k)) =
        ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k)) :=
      Fintype.sum_equiv e0 _ (fun k ↦ (d k)⁻¹ • Matrix.vecMulVec (f k) (star (g k))) fun _ ↦ rfl
    rw [he1, he2] at hM
    refine ⟨fun e ↦ ?_, hM⟩
    obtain ⟨hU, hinv⟩ := reindex_inv_eq_of_mul_eq_one e _ _ hM
    exact ⟨hU, eq_sub_of_add_eq hinv.symm⟩

/-- Bell (1981, Theorem 1) specialization (`R results literature`, `main.tex:797-802`): for a
normal square matrix `A` and orthonormal basis `f` of `N(A)` (`= N(A*)`), taking `d = 1` gives
`IsUnit (A + ∑ k, f k f k*)` and `A† = (A + ∑ k, f k f k*)⁻¹ - ∑ k, f k f k*`. -/
theorem bell_pinv_eq_of_isStarNormal [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    [IsStarNormal A] {f : Fin (Fintype.card n - A.rank) → (n → 𝕜)}
    (hf_mem : ∀ k, A *ᵥ f k = 0)
    (hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0) :
    IsUnit (A + ∑ k, Matrix.vecMulVec (f k) (star (f k))) ∧
      A.pinv =
        (A + ∑ k, Matrix.vecMulVec (f k) (star (f k)))⁻¹ -
          ∑ k, Matrix.vecMulVec (f k) (star (f k)) := by
  have hg_mem : ∀ k, Aᴴ *ᵥ f k = 0 := fun k ↦ dotProduct_star_self_eq_zero.mp <| by
    calc star (Aᴴ *ᵥ f k) ⬝ᵥ (Aᴴ *ᵥ f k)
        = star (f k) ⬝ᵥ ((A * Aᴴ) *ᵥ f k) := by
            simp [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star (f k) ⬝ᵥ ((Aᴴ * A) *ᵥ f k) := by
            rw [show A * Aᴴ = Aᴴ * A from (star_comm_self' A).symm]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hf_mem k, Matrix.mulVec_zero, dotProduct_zero]
  have hU := isUnit_add_sum_vecMulVec A hf_mem hf_ortho hg_mem hf_ortho (fun _ ↦ one_ne_zero)
  have hP := pinv_eq_add_sum_vecMulVec_inv_sub A hf_mem hf_ortho hg_mem hf_ortho
    (fun _ ↦ one_ne_zero)
  simp only [one_smul, inv_one] at hU hP
  exact ⟨hU, hP⟩

/-- Plonka--Hoffmanny--Weickertz (2016, Theorem 2.1) specialization (`R results literature`,
`main.tex:804-812`): if `A : Matrix (Fin n) (Fin n) ℝ` is symmetric (`A.IsHermitian`), `1 ≤ n`,
`A.rank = n - 1`, `A *ᵥ e = 0` (`e = fun _ ↦ 1`), and `α ≠ 0`, then `A + α e eᵀ` is invertible
and `A† = (A + α e eᵀ)⁻¹ - (α n²)⁻¹ e eᵀ`. -/
theorem plonka_hoffmanny_weickertz_pinv_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hHerm : A.IsHermitian) (hn : 1 ≤ n) (hrank : A.rank = n - 1)
    (hker : A *ᵥ (fun _ ↦ 1) = 0) {α : ℝ} (hα : α ≠ 0) :
    let e : Fin n → ℝ := fun _ ↦ 1
    IsUnit (A + α • Matrix.vecMulVec e e) ∧
      A.pinv = (A + α • Matrix.vecMulVec e e)⁻¹ - (α * (n : ℝ) ^ 2)⁻¹ • Matrix.vecMulVec e e := by
  intro e
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hcard : Fintype.card (Fin n) - A.rank = 1 := by rw [Fintype.card_fin, hrank]; omega
  let cast1 : Fin (Fintype.card (Fin n) - A.rank) ≃ Fin 1 := finCongr hcard
  let f : Fin (Fintype.card (Fin n) - A.rank) → (Fin n → ℝ) := fun _ ↦ (Real.sqrt n)⁻¹ • e
  let d : Fin (Fintype.card (Fin n) - A.rank) → ℝ := fun _ ↦ α * n
  have hf_mem : ∀ k, A *ᵥ f k = 0 := fun _ ↦ by rw [Matrix.mulVec_smul, hker, smul_zero]
  have hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0 := fun a b ↦ by
    have hab : a = b := cast1.injective (Subsingleton.elim _ _)
    subst hab
    simp only [ite_true, f, star_trivial, dotProduct, Pi.smul_apply, smul_eq_mul, e, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Real.sqrt_ne_zero'.mpr hn_pos]; rw [hsq]
  have hg_mem : ∀ k, Aᴴ *ᵥ f k = 0 := fun k ↦ by rw [hHerm.eq, hf_mem k]
  have hd : ∀ k, d k ≠ 0 := fun _ ↦ mul_ne_zero hα hn_pos.ne'
  have hsum1 : ∑ k, d k • Matrix.vecMulVec (f k) (star (f k)) = α • Matrix.vecMulVec e e := by
    rw [Fintype.sum_equiv cast1 _ (fun _ ↦ α • Matrix.vecMulVec e e) fun _ ↦ ?_]
    · simp
    · ext i j
      simp only [f, d, star_trivial, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, e, mul_one]
      field_simp [Real.sqrt_ne_zero'.mpr hn_pos]; rw [hsq]
  have hsum2 : ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (f k)) =
      (α * (n : ℝ) ^ 2)⁻¹ • Matrix.vecMulVec e e := by
    rw [Fintype.sum_equiv cast1 _ (fun _ ↦ (α * (n : ℝ) ^ 2)⁻¹ • Matrix.vecMulVec e e)
      fun _ ↦ ?_]
    · simp
    · ext i j
      simp only [f, d, star_trivial, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, e, mul_one]
      field_simp [Real.sqrt_ne_zero'.mpr hn_pos, hα, hn_pos.ne']; rw [hsq]
  have hU := isUnit_add_sum_vecMulVec A hf_mem hf_ortho hg_mem hf_ortho hd
  have hP := pinv_eq_add_sum_vecMulVec_inv_sub A hf_mem hf_ortho hg_mem hf_ortho hd
  rw [hsum1] at hU hP; rw [hsum2] at hP
  exact ⟨hU, hP⟩

end FullRankAndLiterature

section CompOneAndJi

variable {𝕜 m n p q : Type*} [RCLike 𝕜]

/-- General rectangular Gram-invertibility and unique-equation characterization (`Ji (2005)`
left form): if `R(V*) = N(A)`, then `A* A + V* V` is invertible and `A†` is the unique solution
of `(A* A + V* V) X = A*`. -/
theorem isUnit_conjTranspose_mul_add_conjTranspose_mul_of_range_eq_ker
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n 𝕜) (V : Matrix p n 𝕜)
    (hV : LinearMap.range Vᴴ.mulVecLin = LinearMap.ker A.mulVecLin) :
    IsUnit (Aᴴ * A + Vᴴ * V) ∧
      (∀ X : Matrix n m 𝕜, (Aᴴ * A + Vᴴ * V) * X = Aᴴ ↔ X = A.pinv) ∧
      A.pinv = (Aᴴ * A + Vᴴ * V)⁻¹ * Aᴴ := by
  have hU : IsUnit (Aᴴ * A + Vᴴ * V) := by
    rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at hx
    have hdot := congrArg (star x ⬝ᵥ ·) hx
    rw [dotProduct_add, dotProduct_zero] at hdot
    have hdotA : star x ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ x)) = ((∑ i : m, ‖(A *ᵥ x) i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dotProduct_self_eq_sum_norm_sq]
    have hdotV : star x ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ x)) = ((∑ i : p, ‖(V *ᵥ x) i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dotProduct_self_eq_sum_norm_sq]
    rw [hdotA, hdotV, ← RCLike.ofReal_add] at hdot
    have hreal : ∑ i : m, ‖(A *ᵥ x) i‖ ^ 2 + ∑ i : p, ‖(V *ᵥ x) i‖ ^ 2 = 0 :=
      RCLike.ofReal_eq_zero.mp hdot
    have hnnA : 0 ≤ ∑ i : m, ‖(A *ᵥ x) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnnV : 0 ≤ ∑ i : p, ‖(V *ᵥ x) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA0 : A *ᵥ x = 0 := (sum_norm_sq_eq_zero_iff (A *ᵥ x)).mp (by linarith)
    have hV0 : V *ᵥ x = 0 := (sum_norm_sq_eq_zero_iff (V *ᵥ x)).mp (by linarith)
    obtain ⟨y, rfl⟩ := show x ∈ LinearMap.range Vᴴ.mulVecLin by rw [hV]; exact hA0
    exact dotProduct_star_self_eq_zero.mp <| by
      calc star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y)
          = (star y ᵥ* V) ⬝ᵥ (Vᴴ *ᵥ y) := by simp [Matrix.star_mulVec]
        _ = star y ⬝ᵥ (V *ᵥ (Vᴴ *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [Matrix.mulVecLin_apply] at hV0; rw [hV0, dotProduct_zero]
  have hVA : V * A.pinv = 0 := by
    have h0 : A * Vᴴ = 0 := (range_mulVecLin_le_ker_iff A Vᴴ).mp hV.le
    have h0' : V * Aᴴ = 0 := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h0
    have hle : LinearMap.range A.pinv.mulVecLin ≤ LinearMap.ker V.mulVecLin := by
      rw [Matrix.range_mulVecLin_pinv]; exact (range_mulVecLin_le_ker_iff V Aᴴ).mpr h0'
    exact (range_mulVecLin_le_ker_iff V A.pinv).mp hle
  have hEq : (Aᴴ * A + Vᴴ * V) * A.pinv = Aᴴ := by
    rw [Matrix.add_mul, Matrix.conjTranspose_mul_self_mul_pinv, Matrix.mul_assoc, hVA,
      Matrix.mul_zero, add_zero]
  have hdet : IsUnit (Aᴴ * A + Vᴴ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨hU, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ hEq⟩, ?_⟩
  · have hmul := congrArg ((Aᴴ * A + Vᴴ * V)⁻¹ * ·) (hX.trans hEq.symm)
    simpa only [← Matrix.mul_assoc, (Aᴴ * A + Vᴴ * V).nonsing_inv_mul hdet, Matrix.one_mul]
      using hmul
  · have hmul := congrArg ((Aᴴ * A + Vᴴ * V)⁻¹ * ·) hEq
    simpa only [← Matrix.mul_assoc, (Aᴴ * A + Vᴴ * V).nonsing_inv_mul hdet, Matrix.one_mul]
      using hmul

/-- General rectangular dual Gram-invertibility (`Ji (2005)` right form): if `R(W) = N(A*)`,
then `A A* + W W*` is invertible and `A†` is the unique solution of `X (A A* + W W*) = A*`. -/
theorem isUnit_mul_conjTranspose_add_mul_conjTranspose_of_range_eq_ker
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype q]
    (A : Matrix m n 𝕜) (W : Matrix m q 𝕜)
    (hW : LinearMap.range W.mulVecLin = LinearMap.ker Aᴴ.mulVecLin) :
    IsUnit (A * Aᴴ + W * Wᴴ) ∧
      (∀ X : Matrix n m 𝕜, X * (A * Aᴴ + W * Wᴴ) = Aᴴ ↔ X = A.pinv) ∧
      A.pinv = Aᴴ * (A * Aᴴ + W * Wᴴ)⁻¹ := by
  have hW' : LinearMap.range Wᴴᴴ.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hW
  obtain ⟨hU, huniq, hinv⟩ :=
    isUnit_conjTranspose_mul_add_conjTranspose_mul_of_range_eq_ker Aᴴ Wᴴ hW'
  have heq : A * Aᴴ + W * Wᴴ = Aᴴᴴ * Aᴴ + Wᴴᴴ * Wᴴ := by simp
  rw [← heq] at hU huniq hinv
  have hher : (A * Aᴴ + W * Wᴴ)ᴴ = A * Aᴴ + W * Wᴴ :=
    ((Matrix.isHermitian_mul_conjTranspose_self A).add
      (Matrix.isHermitian_mul_conjTranspose_self W)).eq
  refine ⟨hU, fun X ↦ ?_, ?_⟩
  · have hu := huniq Xᴴ
    constructor
    · intro hX
      have hct := congrArg Matrix.conjTranspose hX
      rw [Matrix.conjTranspose_mul, hher] at hct
      rw [Matrix.pinv_conjTranspose] at hu
      exact Matrix.conjTranspose_injective (hu.mp hct)
    · rintro rfl
      have hct := congrArg Matrix.conjTranspose (hu.mpr (Matrix.pinv_conjTranspose A).symm)
      simpa only [Matrix.conjTranspose_mul, hher, Matrix.conjTranspose_conjTranspose] using hct
  · have hct := congrArg Matrix.conjTranspose hinv
    rwa [Matrix.pinv_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, hher] at hct

/-- Part (i) of `T MPI expression full rank comp1` (`main.tex:822-823`). -/
theorem pinv_unique_eq_conjTranspose_mul_add [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) (hB : LinearMap.range Bᴴ.mulVecLin = LinearMap.ker A.mulVecLin) :
    IsUnit (Aᴴ * A + Bᴴ * B) ∧
      ∀ X : Matrix n m 𝕜, (Aᴴ * A + Bᴴ * B) * X = Aᴴ ↔ X = A.pinv :=
  let h := isUnit_conjTranspose_mul_add_conjTranspose_mul_of_range_eq_ker A B hB
  ⟨h.1, h.2.1⟩

/-- Part (ii) of `T MPI expression full rank comp1` (`main.tex:825-826`). -/
theorem pinv_unique_eq_mul_conjTranspose_add [Fintype m] [DecidableEq m] [Fintype n]
    (A B : Matrix m n 𝕜) (hB : LinearMap.range B.mulVecLin = LinearMap.ker Aᴴ.mulVecLin) :
    IsUnit (A * Aᴴ + B * Bᴴ) ∧
      ∀ X : Matrix n m 𝕜, X * (A * Aᴴ + B * Bᴴ) = Aᴴ ↔ X = A.pinv :=
  let h := isUnit_mul_conjTranspose_add_mul_conjTranspose_of_range_eq_ker A B hB
  ⟨h.1, h.2.1⟩

private lemma add_bijective_and_pinv_sub_of_range_ker [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hmn : Fintype.card m = Fintype.card n) (A B : Matrix m n 𝕜)
    (hAB : (LinearMap.range Bᴴ.mulVecLin = LinearMap.ker A.mulVecLin ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin) ∨
      (LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
        LinearMap.range B.mulVecLin = LinearMap.ker Aᴴ.mulVecLin)) :
    Function.Bijective (A + B).mulVecLin ∧ (A + B) * (A + B).pinv = 1 ∧
      (A + B).pinv * (A + B) = 1 ∧ A.pinv = (A + B).pinv - B.pinv ∧
      (A + B) * A.pinv = 1 - B * B.pinv ∧ A.pinv * (A + B) = 1 - B.pinv * B := by
  have hBAdjA := hAB.elim (fun h ↦ h.1.le) (fun h ↦ h.1)
  have hBA := hAB.elim (fun h ↦ h.2) (fun h ↦ h.2.le)
  let C : Bool → Matrix m n 𝕜 := fun b ↦ cond b A B
  have hRange : ∀ k k', k ≠ k' →
      LinearMap.range (C k).mulVecLin ≤ LinearMap.ker (C k')ᴴ.mulVecLin := fun k k' hk ↦ by
    cases k <;> cases k' <;> first | exact absurd rfl hk | exact hBA |
      exact (range_le_ker_conjTranspose_iff A B).mp hBA
  have hRangeAdj : ∀ k k', k ≠ k' →
      LinearMap.range (C k)ᴴ.mulVecLin ≤ LinearMap.ker (C k').mulVecLin := fun k k' hk ↦ by
    cases k <;> cases k' <;> first | exact absurd rfl hk | exact hBAdjA |
      exact (range_conjTranspose_le_ker_iff A B).mp hBAdjA
  let T : Bool → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m := fun k ↦ toEuclCLM (C k)
  have hClosed : ∀ k, IsClosed ((T k).range : Set (EuclideanSpace 𝕜 m)) :=
    fun _ ↦ Submodule.isClosed_of_finiteDimensional _
  have hTRange : ∀ k k', k ≠ k' → (T k).range ≤ (T k').adjoint.ker := fun k k' hk y hy ↦ by
    rw [toEuclCLM_adjoint, mem_ker_toEuclCLM_iff]
    exact hRange k k' hk ((mem_range_toEuclCLM_iff (C k) y).mp hy)
  have hTRangeAdj : ∀ k k', k ≠ k' → (T k).adjoint.range ≤ (T k').ker := fun k k' hk x hx ↦ by
    rw [mem_ker_toEuclCLM_iff]; rw [toEuclCLM_adjoint] at hx
    exact hRangeAdj k k' hk ((mem_range_toEuclCLM_iff (C k)ᴴ x).mp hx)
  have hSumEq : ∑ k : Bool, T k = toEuclCLM (A + B) := by
    rw [← toEuclCLM_sum]; simp [C]
  have hDim : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := by
    simp [hmn]
  have hTbij : Function.Bijective (∑ k : Bool, T k) := by
    have heq0 : Finset.univ.erase false = ({true} : Finset Bool) := by decide
    have heq1 : Finset.univ.erase true = ({false} : Finset Bool) := by decide
    rcases hAB with ⟨h1, _⟩ | ⟨_, h2⟩
    · have hinj : Function.Injective (∑ k : Bool, T k) :=
        (ker_sum_eq_bot_iff_injective T).mp <|
          (ker_sum_eq_bot_iff_range_adjoint_eq_ker_sum_erase T hClosed hTRange hTRangeAdj
            false).mpr <| by
            rw [heq0, Finset.sum_singleton]; ext x
            rw [toEuclCLM_adjoint, mem_range_toEuclCLM_iff, mem_ker_toEuclCLM_iff]
            simp only [C, Bool.cond_false, Bool.cond_true, h1]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim
        (f := ((∑ k : Bool, T k : _ →L[𝕜] _) : _ →ₗ[𝕜] _))).mp hinj⟩
    · have hsurj : Function.Surjective (∑ k : Bool, T k) :=
        (range_sum_eq_top_iff_surjective T).mp <|
          (range_sum_eq_top_iff_range_sum_erase_eq_ker_adjoint T hClosed hTRange hTRangeAdj
            true).mpr <| by
            rw [heq1, Finset.sum_singleton]; ext y
            rw [toEuclCLM_adjoint, mem_range_toEuclCLM_iff, mem_ker_toEuclCLM_iff]
            simp only [C, Bool.cond_false, Bool.cond_true, h2]
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim
        (f := ((∑ k : Bool, T k : _ →L[𝕜] _) : _ →ₗ[𝕜] _))).mpr hsurj, hsurj⟩
  have hEbij : Function.Bijective (A + B).toEuclideanLin := by
    have hcoe : ⇑(A + B).toEuclideanLin = ⇑(∑ k : Bool, T k) := by
      rw [hSumEq]; rfl
    change Function.Bijective ⇑(A + B).toEuclideanLin
    rw [hcoe]; exact hTbij
  have hbij : Function.Bijective (A + B).mulVecLin :=
    ⟨fun x y h ↦ by
      have h' := hEbij.1 (show (A + B).toEuclideanLin (WithLp.toLp 2 x) =
        (A + B).toEuclideanLin (WithLp.toLp 2 y) by
        apply PiLp.ext fun i ↦ ?_; simpa [Matrix.toLpLin_apply] using congrFun h i)
      exact funext fun i ↦ congrArg (fun v : EuclideanSpace 𝕜 n ↦ v.ofLp i) h',
     fun y ↦ let ⟨x, hx⟩ := hEbij.2 (WithLp.toLp 2 y); ⟨x.ofLp, by
      ext i; simpa [Matrix.toLpLin_apply] using
        congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp i) hx⟩⟩
  have hSumPinv : (A + B).pinv = A.pinv + B.pinv := by
    have h := pinv_sum_eq_sum_pinv C hRange hRangeAdj
    simpa only [Fintype.sum_bool, C, Bool.cond_true, Bool.cond_false] using h
  have hPinvSub : A.pinv = (A + B).pinv - B.pinv := by rw [hSumPinv, add_sub_cancel_right]
  have hmp : LinearMap.IsMoorePenroseInverse (A + B).toEuclideanLin (A + B).pinv.toEuclideanLin :=
    let h := Matrix.isMoorePenroseInverse_pinv (A + B)
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h.1 h.2.1 h.2.2.1 h.2.2.2
  have h1p : (A + B) * (A + B).pinv = 1 := by
    apply Matrix.toEuclideanLin.injective; ext x i
    have h := congrArg (fun v : EuclideanSpace 𝕜 m ↦ v.ofLp i)
      (LinearMap.congr_fun (hmp.comp_eq_id_of_surjective hEbij.2) x)
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h
  have h2p : (A + B).pinv * (A + B) = 1 := by
    apply Matrix.toEuclideanLin.injective; ext x i
    have h := congrArg (fun v : EuclideanSpace 𝕜 n ↦ v.ofLp i)
      (LinearMap.congr_fun (hmp.comp_eq_id_of_injective hEbij.1) x)
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h
  have hBAp : B * A.pinv = 0 :=
    mul_pinv_eq_zero_of_range_conjTranspose_le_ker ((range_conjTranspose_le_ker_iff A B).mp hBAdjA)
  have hABp : A * B.pinv = 0 := mul_pinv_eq_zero_of_range_conjTranspose_le_ker hBAdjA
  have hApB : A.pinv * B = 0 := pinv_mul_eq_zero_of_range_le_ker_conjTranspose hBA
  have hBpA : B.pinv * A = 0 :=
    pinv_mul_eq_zero_of_range_le_ker_conjTranspose ((range_le_ker_conjTranspose_iff A B).mp hBA)
  refine ⟨hbij, h1p, h2p, hPinvSub, ?_, ?_⟩
  · calc (A + B) * A.pinv = (A + B) * (A.pinv + B.pinv) - (A * B.pinv + B * B.pinv) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hBAp, add_zero]; abel
      _ = 1 - B * B.pinv := by rw [← hSumPinv, h1p, hABp, zero_add]
  · calc A.pinv * (A + B) = (A.pinv + B.pinv) * (A + B) - (B.pinv * A + B.pinv * B) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hApB, add_zero]; abel
      _ = 1 - B.pinv * B := by rw [← hSumPinv, h2p, hBpA, zero_add]

/-- Part (iii) of `T MPI expression full rank comp1` (`main.tex:828-832`): if `A, B : Matrix n n 𝕜`
satisfy `(R(B*) = N(A) ∧ R(B) ≤ N(A*)) ∨ (R(B*) ≤ N(A) ∧ R(B) = N(A*))`, then `A + B` is
invertible, `A† = (A + B)⁻¹ - B†`, and `A†` is the unique solution of `(A + B) X = 1 - B B†`
(`= P_{N(B*)}`) and `X (A + B) = 1 - B† B` (`= P_{N(B)}`). -/
theorem isUnit_add_and_pinv_sub_of_range_ker [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜)
    (hAB : (LinearMap.range Bᴴ.mulVecLin = LinearMap.ker A.mulVecLin ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin) ∨
      (LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
        LinearMap.range B.mulVecLin = LinearMap.ker Aᴴ.mulVecLin)) :
    IsUnit (A + B) ∧ A.pinv = (A + B)⁻¹ - B.pinv ∧
      (∀ X : Matrix n n 𝕜, (A + B) * X = 1 - B * B.pinv ↔ X = A.pinv) ∧
      (∀ X : Matrix n n 𝕜, X * (A + B) = 1 - B.pinv * B ↔ X = A.pinv) ∧
      (∀ X : Matrix n n 𝕜, (A + B) * X = (LinearMap.ker Bᴴ.toEuclideanLin).starProjectionMatrix ↔
        X = A.pinv) ∧
      (∀ X : Matrix n n 𝕜, X * (A + B) = (LinearMap.ker B.toEuclideanLin).starProjectionMatrix ↔
        X = A.pinv) := by
  obtain ⟨hbij, _, _, hsub, h1p, h2p⟩ := add_bijective_and_pinv_sub_of_range_ker rfl A B hAB
  have hU : IsUnit (A + B) := Matrix.mulVec_injective_iff_isUnit.mp hbij.1
  have hdet : IsUnit (A + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hsub' : A.pinv = (A + B)⁻¹ - B.pinv := by rwa [← Matrix.IsUnit.pinv_eq_inv hU]
  have huniq1 : ∀ X : Matrix n n 𝕜, (A + B) * X = 1 - B * B.pinv ↔ X = A.pinv := fun X ↦
    ⟨fun hX ↦ by
      have hm := congrArg ((A + B)⁻¹ * ·) (hX.trans h1p.symm)
      simpa only [← Matrix.mul_assoc, (A + B).nonsing_inv_mul hdet, Matrix.one_mul] using hm,
     fun hX ↦ hX ▸ h1p⟩
  have huniq2 : ∀ X : Matrix n n 𝕜, X * (A + B) = 1 - B.pinv * B ↔ X = A.pinv := fun X ↦
    ⟨fun hX ↦ by
      have hm := congrArg (· * (A + B)⁻¹) (hX.trans h2p.symm)
      simpa only [Matrix.mul_assoc, (A + B).mul_nonsing_inv hdet, Matrix.mul_one] using hm,
     fun hX ↦ hX ▸ h2p⟩
  rw [← Matrix.one_sub_mul_pinv_eq_starProjectionMatrix,
    ← Matrix.one_sub_pinv_mul_eq_starProjectionMatrix]
  exact ⟨hU, hsub', huniq1, huniq2, huniq1, huniq2⟩

/-- Equal-cardinality rectangular variant of `T MPI expression full rank comp1` (iii) via
`Matrix.reindex`: for `A, B : Matrix m n 𝕜` with `e : m ≃ n`, `(A + B).reindex e (Equiv.refl n)`
is invertible, `A† = (((A + B).reindex e (Equiv.refl n))⁻¹).reindex (Equiv.refl n) e.symm - B†`,
`A† = (A + B)† - B†`, and `A†` is uniquely determined by `(A + B) X = 1 - B B†` and
`X (A + B) = 1 - B† B`. -/
theorem pinv_add_sub_of_range_ker_of_card_eq [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A B : Matrix m n 𝕜)
    (hAB : (LinearMap.range Bᴴ.mulVecLin = LinearMap.ker A.mulVecLin ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin) ∨
      (LinearMap.range Bᴴ.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
        LinearMap.range B.mulVecLin = LinearMap.ker Aᴴ.mulVecLin)) :
    IsUnit ((A + B).reindex e (Equiv.refl n)) ∧
      A.pinv =
        ((A + B).reindex e (Equiv.refl n))⁻¹.reindex (Equiv.refl n) e.symm - B.pinv ∧
      A.pinv = (A + B).pinv - B.pinv ∧
      (∀ X : Matrix n m 𝕜, (A + B) * X = 1 - B * B.pinv ↔ X = A.pinv) ∧
      (∀ X : Matrix n m 𝕜, X * (A + B) = 1 - B.pinv * B ↔ X = A.pinv) := by
  obtain ⟨_, h1id, h2id, hsub, h1p, h2p⟩ :=
    add_bijective_and_pinv_sub_of_range_ker (Fintype.card_congr e) A B hAB
  obtain ⟨hU, hinv⟩ := reindex_inv_eq_of_mul_eq_one e (A + B) (A + B).pinv h1id
  refine ⟨hU, hinv ▸ hsub, hsub, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ h1p⟩,
    fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ h2p⟩⟩
  · have hm := congrArg ((A + B).pinv * ·) (hX.trans h1p.symm)
    simpa only [← Matrix.mul_assoc, h2id, Matrix.one_mul] using hm
  · have hm := congrArg (· * (A + B).pinv) (hX.trans h2p.symm)
    simpa only [Matrix.mul_assoc, h1id, Matrix.mul_one] using hm

/-- Ji (2005, Theorem 3) Remark (`main.tex:851-858`): for `A : Matrix m n 𝕜`, `V : Matrix p n 𝕜`
with `R(V*) = N(A)` and `W : Matrix m q 𝕜` with `R(W) = N(A*)`, both `A* A + V* V` and
`A A* + W W*` are invertible and `A† = (A* A + V* V)⁻¹ A* = A* (A A* + W W*)⁻¹`. -/
theorem ji_2005_pinv_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] (A : Matrix m n 𝕜) (V : Matrix p n 𝕜) (W : Matrix m q 𝕜)
    (hV : LinearMap.range Vᴴ.mulVecLin = LinearMap.ker A.mulVecLin)
    (hW : LinearMap.range W.mulVecLin = LinearMap.ker Aᴴ.mulVecLin) :
    IsUnit (Aᴴ * A + Vᴴ * V) ∧ IsUnit (A * Aᴴ + W * Wᴴ) ∧
      A.pinv = (Aᴴ * A + Vᴴ * V)⁻¹ * Aᴴ ∧ A.pinv = Aᴴ * (A * Aᴴ + W * Wᴴ)⁻¹ :=
  let h1 := isUnit_conjTranspose_mul_add_conjTranspose_mul_of_range_eq_ker A V hV
  let h2 := isUnit_mul_conjTranspose_add_mul_conjTranspose_of_range_eq_ker A W hW
  ⟨h1.1, h2.1, h1.2.2, h2.2.2⟩

end CompOneAndJi

end Papers.arxiv_2112_10856
