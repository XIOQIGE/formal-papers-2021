module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.Defs
public import PaperLib.Analysis.CStarAlgebra.ProjectionSum.Basic

import PaperLib.Analysis.CStarAlgebra.ProjectionSum.Irreducible
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Explicit Four-Projection Recipe (Appendix B)

This module formalizes Appendix B of Laura Mančinska, Jitendra Prakash, and Christopher Schafhauser,
*"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`), giving the recursive Kruglyak–Rabanovich–Samoilenko construction of four
orthogonal projections in `M_{2k + 1}(ℂ)` summing to `(4k / (2k + 1)) I_{2k + 1}`.

## Main declarations

- `Papers.«arxiv-2103.01729».tetrahedronVecs`, `Papers.«arxiv-2103.01729».tetrahedronProjMat`:
  the four regular-tetrahedron unit vectors `ξ₁, ..., ξ₄ ∈ ℝ³` (`⟪ξ_v, ξ_w⟫ = -1/3` for `v ≠ w`)
  and the induced `3 × 3` rank-1 projections `P̃_{1, 1}, ..., P̃_{1, 4}` summing to `(4/3) I₃`.
- `Papers.«arxiv-2103.01729».four_projections_trace_eq`,
  `Papers.«arxiv-2103.01729».krsFourStepRecipe`,
  `Papers.«arxiv-2103.01729».exists_four_projections_by_recipe`:
  the general inductive step `k ↦ k + 1` via `Q̃_{k, v} = I - P̃_{k, v}`, singular-value block
  matrix `Γ₁`, orthonormal nullspace matrix `Γ₂`, and `P̃_{k+1, v} = (4(k+1)/(2k+3)) R_v R_v*`,
  yielding four rank-`k` projections in `M_{2k + 1}(ℂ)` for all `k ≥ 1`.

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`), Appendix B (`\label{appendixB}`, L924–970).
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2103_01729

section RealMatrixAndSqrtHelpers

private def ofRealMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofReal

private lemma ofRealMat_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) : ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  ext i j
  simp [ofRealMat, Matrix.mul_apply]

private lemma ofRealMat_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (ofRealMat A)ᴴ = ofRealMat Aᵀ := by
  ext i j
  simp [ofRealMat]

private lemma ofRealMat_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (ofRealMat A)ᵀ = ofRealMat Aᵀ := rfl

private lemma ofRealMat_one {n : ℕ} : ofRealMat (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [ofRealMat, Matrix.one_apply, h]

private lemma ofRealMat_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (c • A) = (c : ℂ) • ofRealMat A := by
  ext i j
  simp [ofRealMat]

private lemma ofRealMat_sum {ι : Type*} [Fintype ι] {m n : ℕ}
    (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    ofRealMat (∑ i, f i) = ∑ i, ofRealMat (f i) := by
  ext a b
  simp [ofRealMat, Matrix.sum_apply]

private def vec3 {α : Type*} (a₀ a₁ a₂ : α) : Fin 3 → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma rt_div_eq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : c ^ 2 = a * b) : Real.sqrt (a / b) = c / b := by
  rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg ha hb.le) (div_nonneg hc hb.le),
    show (c / b) * (c / b) = c ^ 2 / b ^ 2 by ring, h]
  field_simp

private lemma inv_rt_eq (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (h : c ^ 2 = b) :
    (Real.sqrt b)⁻¹ = c / b := by
  have hrt : Real.sqrt b = c :=
    (Real.sqrt_eq_iff_mul_self_eq hb.le hc).mpr (by simpa [sq] using h.symm)
  rw [hrt]
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at h; linarith
  field_simp [hc0]
  exact h.symm

end RealMatrixAndSqrtHelpers

section TetrahedronBase

private def tetrahedronVecsReal : Fin 4 → Fin 3 → ℝ
  | 0 => vec3 1 0 0
  | 1 => vec3 (-1 / 3) (2 * Real.sqrt 2 / 3) 0
  | 2 => vec3 (-1 / 3) (-Real.sqrt 2 / 3) (Real.sqrt (2 / 3))
  | 3 => vec3 (-1 / 3) (-Real.sqrt 2 / 3) (-Real.sqrt (2 / 3))

/-- The four regular-tetrahedron unit vectors `ξ₁, ..., ξ₄ ∈ ℝ³` from Appendix B. -/
def tetrahedronVecs (v : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (tetrahedronVecsReal v)

@[simp]
theorem tetrahedronVecs_apply (v : Fin 4) (i : Fin 3) :
    tetrahedronVecs v i = match v with
      | 0 => match i with | 0 => 1 | 1 => 0 | 2 => 0
      | 1 => match i with | 0 => -1 / 3 | 1 => 2 * Real.sqrt 2 / 3 | 2 => 0
      | 2 => match i with | 0 => -1 / 3 | 1 => -Real.sqrt 2 / 3 | 2 => Real.sqrt (2 / 3)
      | 3 => match i with | 0 => -1 / 3 | 1 => -Real.sqrt 2 / 3 | 2 => -Real.sqrt (2 / 3) := by
  fin_cases v <;> fin_cases i <;> rfl

/-- Pairwise inner products `⟪ξ_v, ξ_w⟫_ℝ = δ_{v,w} - (1 - δ_{v,w})/3` of the four
regular-tetrahedron vectors. -/
theorem tetrahedronVecs_inner (v w : Fin 4) :
    ⟪tetrahedronVecs v, tetrahedronVecs w⟫_ℝ = if v = w then 1 else -1 / 3 := by
  have h2_ms : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have h3_ms : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have h23 : Real.sqrt (2 / 3) = Real.sqrt 2 * Real.sqrt 3 / 3 :=
    rt_div_eq 2 3 (Real.sqrt 2 * Real.sqrt 3) (by norm_num) (by norm_num) (by positivity)
      (by rw [mul_pow, sqrt2_sq, sqrt3_sq])
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  fin_cases v <;> fin_cases w <;>
    simp only [tetrahedronVecs_apply, h23] <;>
    ring_nf <;>
    (try simp only [h2_ms, h3_ms]) <;>
    norm_num

/-- Each tetrahedron vector `ξ_v` has Euclidean norm `1`. -/
theorem tetrahedronVecs_norm (v : Fin 4) : ‖tetrahedronVecs v‖ = 1 := by
  have hsq : ‖tetrahedronVecs v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), tetrahedronVecs_inner v v]
    simp
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (tetrahedronVecs v)])

private def tetrahedronProjReal : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of (vec3 (vec3 1 0 0) (vec3 0 0 0) (vec3 0 0 0))
  | 1 => Matrix.of (vec3
      (vec3 (1 / 9) (-2 * Real.sqrt 2 / 9) 0)
      (vec3 (-2 * Real.sqrt 2 / 9) (8 / 9) 0)
      (vec3 0 0 0))
  | 2 => Matrix.of (vec3
      (vec3 (1 / 9) (Real.sqrt 2 / 9) (-Real.sqrt 2 / (3 * Real.sqrt 3)))
      (vec3 (Real.sqrt 2 / 9) (2 / 9) (-2 / (3 * Real.sqrt 3)))
      (vec3 (-Real.sqrt 2 / (3 * Real.sqrt 3)) (-2 / (3 * Real.sqrt 3)) (2 / 3)))
  | 3 => Matrix.of (vec3
      (vec3 (1 / 9) (Real.sqrt 2 / 9) (Real.sqrt 2 / (3 * Real.sqrt 3)))
      (vec3 (Real.sqrt 2 / 9) (2 / 9) (2 / (3 * Real.sqrt 3)))
      (vec3 (Real.sqrt 2 / (3 * Real.sqrt 3)) (2 / (3 * Real.sqrt 3)) (2 / 3)))

/-- The four explicit `3 × 3` rank-1 projections `P̃_{1, 1}, ..., P̃_{1, 4}` from Appendix B. -/
def tetrahedronProjMat (v : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  ofRealMat (tetrahedronProjReal v)

private lemma tetrahedronProjReal_eq_vecMulVec (v : Fin 4) :
    tetrahedronProjReal v =
      Matrix.vecMulVec (tetrahedronVecs v).ofLp (tetrahedronVecs v).ofLp := by
  have h23 : Real.sqrt (2 / 3) = Real.sqrt 2 * Real.sqrt 3 / 3 :=
    rt_div_eq 2 3 (Real.sqrt 2 * Real.sqrt 3) (by norm_num) (by norm_num) (by positivity)
      (by rw [mul_pow, sqrt2_sq, sqrt3_sq])
  have hinv3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 :=
    inv_rt_eq 3 (Real.sqrt 3) (by norm_num) (by positivity) sqrt3_sq
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;>
    simp only [tetrahedronProjReal, tetrahedronVecs, tetrahedronVecsReal, vec3,
      Matrix.of_apply, Matrix.vecMulVec_apply, WithLp.ofLp_toLp] <;>
    (try rw [h23]) <;>
    (try simp only [div_eq_mul_inv, mul_inv, hinv3]) <;>
    ring_nf <;>
    simp only [sqrt2_sq, sqrt3_sq] <;>
    ring

/-- Each `P̃_{1, v}` equals the rank-1 outer product `ξ_v ξ_v^*`. -/
theorem tetrahedronProjMat_eq_vecMulVec (v : Fin 4) :
    tetrahedronProjMat v =
      Matrix.vecMulVec (fun i ↦ (tetrahedronVecs v i : ℂ))
        (star fun j ↦ (tetrahedronVecs v j : ℂ)) := by
  rw [tetrahedronProjMat, tetrahedronProjReal_eq_vecMulVec v]
  ext i j
  simp [ofRealMat, Matrix.vecMulVec_apply]

/-- Each `P̃_{1, v}` is an orthogonal projection (`IsStarProjection`). -/
theorem tetrahedronProjMat_isStarProjection (v : Fin 4) :
    IsStarProjection (tetrahedronProjMat v) := by
  rw [isStarProjection_iff', tetrahedronProjMat, ← ofRealMat_mul, Matrix.star_eq_conjTranspose,
    ofRealMat_conjTranspose]
  have hnorm : ∑ k : Fin 3, (tetrahedronVecs v k) ^ 2 = 1 := by
    have h1 := tetrahedronVecs_inner v v
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), PiLp.inner_apply] at h1
    simpa [sq] using h1
  have hidem : tetrahedronProjReal v * tetrahedronProjReal v = tetrahedronProjReal v := by
    rw [tetrahedronProjReal_eq_vecMulVec v]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin 3,
          (tetrahedronVecs v i * tetrahedronVecs v k) *
            (tetrahedronVecs v k * tetrahedronVecs v j)
        = (∑ k : Fin 3, tetrahedronVecs v k ^ 2) *
            (tetrahedronVecs v i * tetrahedronVecs v j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = tetrahedronVecs v i * tetrahedronVecs v j := by rw [hnorm, one_mul]
  have hsymm : (tetrahedronProjReal v)ᵀ = tetrahedronProjReal v := by
    rw [tetrahedronProjReal_eq_vecMulVec v]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  exact ⟨by rw [hidem], by rw [hsymm]⟩

/-- Each `P̃_{1, v}` has trace `1`. -/
theorem tetrahedronProjMat_trace (v : Fin 4) : (tetrahedronProjMat v).trace = 1 := by
  rw [tetrahedronProjMat, tetrahedronProjReal_eq_vecMulVec v]
  have hnorm : ∑ k : Fin 3, (tetrahedronVecs v k) ^ 2 = 1 := by
    have h1 := tetrahedronVecs_inner v v
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), PiLp.inner_apply] at h1
    simpa [sq] using h1
  simp only [Matrix.trace, Matrix.diag_apply, ofRealMat, Matrix.map_apply,
    Matrix.vecMulVec_apply, ← sq]
  exact_mod_cast hnorm

/-- The four projections `P̃_{1, 1}, ..., P̃_{1, 4}` sum to `(4 / 3) I₃`. -/
theorem tetrahedronProjMat_sum :
    ∑ v : Fin 4, tetrahedronProjMat v = (4 / 3 : ℂ) • 1 := by
  rw [show (∑ v : Fin 4, tetrahedronProjMat v) = ofRealMat (∑ v : Fin 4, tetrahedronProjReal v) by
    simp [tetrahedronProjMat, ofRealMat_sum]]
  rw [show (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = ofRealMat ((4 / 3 : ℝ) • 1) by
    rw [ofRealMat_smul, ofRealMat_one]; norm_num]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, tetrahedronProjReal, vec3] <;>
    ring_nf

/-- Combined Appendix B base-case statement (`k = 1`). -/
theorem tetrahedronProjMat_isStarProjection_and_sum :
    (∀ v : Fin 4, IsStarProjection (tetrahedronProjMat v)) ∧
      (∀ v : Fin 4, (tetrahedronProjMat v).trace = 1) ∧
      ∑ v : Fin 4, tetrahedronProjMat v = (4 / 3 : ℂ) • 1 :=
  ⟨tetrahedronProjMat_isStarProjection, tetrahedronProjMat_trace, tetrahedronProjMat_sum⟩

/-- As operators on `ℂ³`, `tetrahedronProjMat` forms a `4/3`-projection-sum family. -/
theorem isProjectionSumFamily_tetrahedronProjMat :
    CStarAlgebra.IsProjectionSumFamily (EuclideanSpace ℂ (Fin 3)) 4 (4 / 3)
      (fun v ↦ matrixToCLM (tetrahedronProjMat v)) := by
  rw [CStarAlgebra.isProjectionSumFamily_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change matrixToCLM (tetrahedronProjMat v) * matrixToCLM (tetrahedronProjMat v) = _
      rw [ContinuousLinearMap.mul_def, ← matrixToCLM_mul,
        (tetrahedronProjMat_isStarProjection v).isIdempotentElem]
    · change (matrixToCLM (tetrahedronProjMat v)).adjoint = _
      rw [← matrixToCLM_conjTranspose, ← Matrix.star_eq_conjTranspose,
        (tetrahedronProjMat_isStarProjection v).isSelfAdjoint.star_eq]
  · ext x i
    have hsum : (∑ v : Fin 4, matrixToCLM (tetrahedronProjMat v)) =
        matrixToCLM (∑ v : Fin 4, tetrahedronProjMat v) := by
      ext y j
      simp [matrixToCLM_def, Matrix.toEuclideanLin]
    rw [hsum, tetrahedronProjMat_sum]
    simp [matrixToCLM_def, Matrix.toEuclideanLin]

end TetrahedronBase

section GeneralRecipe

/-- Diagonal projection matrix `I_r ⊕ 0_{d - r}` of size `d × d`. -/
def diagSVD (d r : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun (j : Fin d) ↦ if (j : ℕ) < r then 1 else 0

theorem diagSVD_def (d r : ℕ) :
    diagSVD d r = Matrix.diagonal fun (j : Fin d) ↦ if (j : ℕ) < r then 1 else 0 := by
  ext i j; rfl

@[simp]
theorem diagSVD_apply (d r : ℕ) (i j : Fin d) :
    diagSVD d r i j = if i = j then (if (j : ℕ) < r then 1 else 0) else 0 := by
  rw [diagSVD_def]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Horizontally concatenate the first `r` columns of four `d × d` matrices `U 0, ..., U 3` into
a `d × (4 * r)` matrix `Γ₁`. -/
def joinFirstCols {d r : ℕ} (hr : r ≤ d) (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin (4 * r)) ℂ :=
  Matrix.of fun a c ↦
    let p := finProdFinEquiv.symm c
    U p.1 a (Fin.castLE hr p.2)

theorem joinFirstCols_def {d r : ℕ} (hr : r ≤ d) (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    joinFirstCols hr U = Matrix.of fun a c ↦
      let p := finProdFinEquiv.symm c
      U p.1 a (Fin.castLE hr p.2) := by
  ext a c; rfl

theorem joinFirstCols_apply_prod {d r : ℕ} (hr : r ≤ d)
    (U : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (a : Fin d) (v : Fin 4) (j : Fin r) :
    joinFirstCols hr U a (finProdFinEquiv (v, j)) = U v a (Fin.castLE hr j) := by
  rw [joinFirstCols_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

/-- Extract the `v`-th `m × r` column block `R_v` of an `m × (4 * r)` matrix `Γ₂`. -/
def colBlock {m r : ℕ} (Γ₂ : Matrix (Fin m) (Fin (4 * r)) ℂ) (v : Fin 4) :
    Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i j ↦ Γ₂ i (finProdFinEquiv (v, j))

theorem colBlock_def {m r : ℕ} (Γ₂ : Matrix (Fin m) (Fin (4 * r)) ℂ) (v : Fin 4) :
    colBlock Γ₂ v = Matrix.of fun i j ↦ Γ₂ i (finProdFinEquiv (v, j)) := by
  ext i j; rfl

@[simp]
theorem colBlock_apply {m r : ℕ} (Γ₂ : Matrix (Fin m) (Fin (4 * r)) ℂ) (v : Fin 4)
    (i : Fin m) (j : Fin r) :
    colBlock Γ₂ v i j = Γ₂ i (finProdFinEquiv (v, j)) := by
  rw [colBlock_def]; rfl

private lemma matrixToCLM_isStarProjection {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsStarProjection M) : IsStarProjection (matrixToCLM M) := by
  refine ⟨?_, ?_⟩
  · change matrixToCLM M * matrixToCLM M = matrixToCLM M
    rw [ContinuousLinearMap.mul_def, ← matrixToCLM_mul, hM.isIdempotentElem]
  · change (matrixToCLM M).adjoint = matrixToCLM M
    rw [← matrixToCLM_conjTranspose, ← Matrix.star_eq_conjTranspose, hM.isSelfAdjoint.star_eq]

private lemma clmToMatrix_linearIsometryEquiv_symm {d : ℕ}
    (W : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    clmToMatrix W.symm.toLinearIsometry.toContinuousLinearMap =
      (clmToMatrix W.toLinearIsometry.toContinuousLinearMap)ᴴ := by
  rw [← clmToMatrix_adjoint]
  congr 1
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪y, W.symm x⟫_ℂ = ⟪W y, x⟫_ℂ
  rw [← W.inner_map_map y (W.symm x), W.apply_symm_apply]

private lemma sum_one_sub_eq {k : ℕ} {P : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ}
    (hP_sum : ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1) :
    ∑ v : Fin 4, (1 - P v) = ((4 * (k + 1) : ℂ) / (2 * k + 1 : ℂ)) • 1 := by
  have hd_ne : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hP_sum]
  have h4 : (4 : ℕ) * (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ) = (4 : ℂ) • 1 := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  rw [h4, ← sub_smul]
  congr 1
  apply mul_right_cancel₀ hd_ne
  rw [sub_mul, div_mul_cancel₀ _ hd_ne, div_mul_cancel₀ _ hd_ne]
  ring

private lemma finrank_ker_joinFirstCols {k : ℕ}
    {Γ₁ : Matrix (Fin (2 * k + 1)) (Fin (4 * (k + 1))) ℂ}
    (hΓ₁₁ : Γ₁ * Γ₁ᴴ = ((4 * (k + 1) : ℂ) / (2 * k + 1 : ℂ)) • 1) :
    Module.finrank ℂ (LinearMap.ker Γ₁.toEuclideanLin) = 2 * k + 3 := by
  let c : ℂ := (2 * k + 1 : ℂ) / (4 * (k + 1) : ℂ)
  have hc_inv : c * ((4 * (k + 1) : ℂ) / (2 * k + 1 : ℂ)) = 1 := by
    have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
    have h2 : (4 * ((k : ℂ) + 1)) ≠ 0 := by exact_mod_cast (by omega : 4 * (k + 1) ≠ 0)
    dsimp only [c]
    field_simp [h1, h2]
  have hΓ₁_surj : Function.Surjective Γ₁.toEuclideanLin := by
    intro y
    refine ⟨Γ₁ᴴ.toEuclideanLin (c • y), ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hΓ₁₁, map_smul, map_smul,
      Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hc_inv, one_smul]
  have hrk := LinearMap.finrank_range_add_finrank_ker Γ₁.toEuclideanLin
  rw [LinearMap.range_eq_top.mpr hΓ₁_surj, finrank_top, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at hrk
  omega

/-- Constant-trace property (Section 5, `prop:const-trace`) for four `(2k + 1) × (2k + 1)`
projections summing to `(4k / (2k + 1)) I_{2k + 1}`: each projection has trace `k`. -/
theorem four_projections_trace_eq {k : ℕ}
    {P : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ}
    (hP_proj : ∀ v : Fin 4, IsStarProjection (P v))
    (hP_sum : ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1)
    (v : Fin 4) : (P v).trace = k := by
  let d := 2 * k + 1
  let H := EuclideanSpace ℂ (Fin d)
  let T : Fin 4 → H →L[ℂ] H := fun u ↦ matrixToCLM (P u)
  have hT_sum : ∑ u : Fin 4, T u =
      ((CStarAlgebra.krsScalar 4 k : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hscalar : ((CStarAlgebra.krsScalar 4 k : ℝ) : ℂ) = (4 * k : ℂ) / (2 * k + 1 : ℂ) := by
      rw [CStarAlgebra.krsScalar_four]
      push_cast
      rfl
    rw [hscalar]
    ext x i
    have hsum : (∑ u : Fin 4, T u) = matrixToCLM (∑ u : Fin 4, P u) := by
      ext y j
      simp [T, matrixToCLM_def, Matrix.toEuclideanLin]
    rw [hsum, hP_sum]
    simp [matrixToCLM_def, Matrix.toEuclideanLin]
  have hT : CStarAlgebra.IsProjectionSumFamily H 4 (CStarAlgebra.krsScalar 4 k) T :=
    CStarAlgebra.isProjectionSumFamily_iff.mpr
      ⟨fun u ↦ matrixToCLM_isStarProjection (hP_proj u), hT_sum⟩
  let e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (CStarAlgebra.krsDen 4 k)) :=
    (EuclideanSpace.basisFun (Fin d) ℂ).equiv
      (EuclideanSpace.basisFun (Fin (CStarAlgebra.krsDen 4 k)) ℂ)
      (finCongr (CStarAlgebra.krsDen_four k).symm)
  have hx : CStarAlgebra.krsScalar 4 k ∈ CStarAlgebra.krsSpectrumSet 4 := by
    rw [CStarAlgebra.krsSpectrumSet_four, CStarAlgebra.krsScalar_four]
    exact ⟨k, rfl⟩
  have hsame : ∀ w : Fin 4, (P w).trace = (P v).trace := by
    intro w
    let σ : Equiv.Perm (Fin 4) := Equiv.swap v w
    let T' : Fin 4 → H →L[ℂ] H := fun u ↦ T (σ u)
    have hT' : CStarAlgebra.IsProjectionSumFamily H 4 (CStarAlgebra.krsScalar 4 k) T' := by
      rw [CStarAlgebra.isProjectionSumFamily_iff]
      refine ⟨fun u ↦ hT.1 (σ u), ?_⟩
      change ∑ u : Fin 4, T (σ u) = _
      rw [Fintype.sum_equiv σ _ T (fun _ ↦ rfl)]
      exact hT.2
    let R₁ := CStarAlgebra.conjProjFamily e T
    let R₂ := CStarAlgebra.conjProjFamily e T'
    have hR₁ := CStarAlgebra.isProjectionSumFamily_conjProjFamily e hT
    have hR₂ := CStarAlgebra.isProjectionSumFamily_conjProjFamily e hT'
    let π₁ := CStarAlgebra.ProjectionSumAlgebra.lift R₁ hR₁.1 hR₁.2
    let π₂ := CStarAlgebra.ProjectionSumAlgebra.lift R₂ hR₂.1 hR₂.2
    have hirr₁ : π₁.IsIrreducible :=
      CStarAlgebra.isIrreducible_of_isProjectionSumFamily_canonical (Or.inr le_rfl) hR₁
    have hirr₂ : π₂.IsIrreducible :=
      CStarAlgebra.isIrreducible_of_isProjectionSumFamily_canonical (Or.inr le_rfl) hR₂
    obtain ⟨U₁, hU₁⟩ := CStarAlgebra.exists_unitary_intertwiner_of_isIrreducible_projectionSum
      (by norm_num) hx π₁ hirr₁
    obtain ⟨U₂, hU₂⟩ := CStarAlgebra.exists_unitary_intertwiner_of_isIrreducible_projectionSum
      (by norm_num) hx π₂ hirr₂
    let W : H ≃ₗᵢ[ℂ] H := ((e.trans U₁).trans U₂.symm).trans e.symm
    have hW_inter : ∀ ξ : H, W (T v ξ) = T w (W ξ) := by
      intro ξ
      let a := CStarAlgebra.ProjectionSumAlgebra.gen 4 (CStarAlgebra.krsScalar 4 k) v
      have h1 : U₁ (π₁ a (e ξ)) = CStarAlgebra.krsCanonicalRep (by norm_num) hx a (U₁ (e ξ)) :=
        hU₁ a (e ξ)
      have h2 := hU₂ a (U₂.symm (U₁ (e ξ)))
      rw [U₂.apply_symm_apply] at h2
      have h12 : U₂.symm (U₁ (π₁ a (e ξ))) = π₂ a (U₂.symm (U₁ (e ξ))) := by
        apply U₂.injective
        rw [U₂.apply_symm_apply, h1, ← h2]
      have hπ₁ : π₁ a = R₁ v := CStarAlgebra.ProjectionSumAlgebra.lift_gen R₁ hR₁.1 hR₁.2 v
      have hπ₂ : π₂ a = R₂ v := CStarAlgebra.ProjectionSumAlgebra.lift_gen R₂ hR₂.1 hR₂.2 v
      rw [hπ₁, hπ₂] at h12
      simp only [R₁, R₂, CStarAlgebra.conjProjFamily_apply] at h12
      rw [e.symm_apply_apply] at h12
      have h12' := congrArg e.symm h12
      rw [e.symm_apply_apply] at h12'
      simpa [W, T', σ] using h12'
    let Wclm : H →L[ℂ] H := W.toLinearIsometry.toContinuousLinearMap
    let M : Matrix (Fin d) (Fin d) ℂ := clmToMatrix Wclm
    have hMMH : M * Mᴴ = 1 := by
      rw [← clmToMatrix_linearIsometryEquiv_symm W, ← clmToMatrix_mul, ← clmToMatrix_one d]
      congr 1; ext x; simp [Wclm, W.apply_symm_apply]
    have hMHM : Mᴴ * M = 1 := by
      rw [← clmToMatrix_linearIsometryEquiv_symm W, ← clmToMatrix_mul, ← clmToMatrix_one d]
      congr 1; ext x; simp [Wclm, W.symm_apply_apply]
    have hMP : M * P v = P w * M := by
      have hclm : Wclm.comp (T v) = (T w).comp Wclm := by
        ext ξ; exact congrArg (fun u : H ↦ u.ofLp _) (hW_inter ξ)
      have hmat := congrArg clmToMatrix hclm
      rw [clmToMatrix_comp, clmToMatrix_comp] at hmat
      simpa [M, T, clmToMatrix_matrixToCLM] using hmat
    have hconj : P w = M * P v * Mᴴ := by
      calc P w = P w * (M * Mᴴ) := by rw [hMMH, Matrix.mul_one]
        _ = (P w * M) * Mᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = (M * P v) * Mᴴ := by rw [hMP]
    calc (P w).trace = (M * P v * Mᴴ).trace := by rw [hconj]
      _ = (Mᴴ * (M * P v)).trace := Matrix.trace_mul_comm (M * P v) Mᴴ
      _ = ((Mᴴ * M) * P v).trace := by rw [Matrix.mul_assoc]
      _ = (P v).trace := by rw [hMHM, Matrix.one_mul]
  have hsum_tr : 4 * (P v).trace = 4 * (k : ℂ) := by
    have h4 : 4 * (P v).trace = ∑ w : Fin 4, (P w).trace := by
      simp_rw [hsame]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [h4, ← Matrix.trace_sum, hP_sum, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    have hd_ne : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
    have hd_eq : ((d : ℕ) : ℂ) = 2 * (k : ℂ) + 1 := by simp [d]
    rw [hd_eq, div_mul_cancel₀ _ hd_ne]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hsum_tr

/-- Spectral SVD representation `Q = U * diagSVD d r * Uᴴ` for any rank-`r` orthogonal
projection `Q : Matrix (Fin d) (Fin d) ℂ`. -/
theorem exists_svd_of_isStarProjection_trace {d r : ℕ} (_hr : r ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : IsStarProjection Q) (htr : Q.trace = r) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Q = U * diagSVD d r * Uᴴ := by
  have hH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, hQ.isSelfAdjoint.star_eq]
  let U₀ : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hU₀_l : U₀ᴴ * U₀ = 1 := by
    simpa [U₀, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hU₀_r : U₀ * U₀ᴴ = 1 := by
    simpa [U₀, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
  have hspec : Q = U₀ * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U₀ᴴ := by
    simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have heig_bool : ∀ i : Fin d, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i ↦ (hH.eigenvalues i : ℂ)
    have hdiag_sq : D * D = D := by
      have hspecD : Q = U₀ * D * U₀ᴴ := hspec
      calc D * D = 1 * D * (1 * D) * 1 := by simp
        _ = (U₀ᴴ * U₀) * D * ((U₀ᴴ * U₀) * D) * (U₀ᴴ * U₀) := by rw [hU₀_l]
        _ = U₀ᴴ * ((U₀ * D * U₀ᴴ) * (U₀ * D * U₀ᴴ)) * U₀ := by simp only [Matrix.mul_assoc]
        _ = U₀ᴴ * (Q * Q) * U₀ := by rw [← hspecD]
        _ = U₀ᴴ * Q * U₀ := by rw [hQ.isIdempotentElem]
        _ = (U₀ᴴ * U₀) * D * (U₀ᴴ * U₀) := by rw [hspecD]; simp only [Matrix.mul_assoc]
        _ = D := by rw [hU₀_l, Matrix.one_mul, Matrix.mul_one]
    intro i
    have hentry := congrFun (congrFun hdiag_sq i) i
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hentry
    have hreal : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      exact_mod_cast hentry
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let e_eig : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig₀_bool : ∀ j : Fin (Fintype.card (Fin d)),
      hH.eigenvalues₀ j = 0 ∨ hH.eigenvalues₀ j = 1 := fun j ↦ by
    have h := heig_bool (e_eig j)
    simpa [Matrix.IsHermitian.eigenvalues, e_eig] using h
  have htr_eq : (∑ j : Fin (Fintype.card (Fin d)), (hH.eigenvalues₀ j : ℂ)) = (r : ℂ) := by
    have htrQ : Q.trace = ∑ i : Fin d, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_comm _ U₀ᴴ, ← Matrix.mul_assoc, hU₀_l, Matrix.one_mul,
        Matrix.trace_diagonal]
    rw [htrQ] at htr
    have hsum_e : ∑ i : Fin d, (hH.eigenvalues i : ℂ) =
        ∑ j : Fin (Fintype.card (Fin d)), (hH.eigenvalues₀ j : ℂ) :=
      (Fintype.sum_equiv e_eig (fun j ↦ (hH.eigenvalues₀ j : ℂ))
        (fun i ↦ (hH.eigenvalues i : ℂ)) fun j ↦ by
          simp [Matrix.IsHermitian.eigenvalues, e_eig]).symm
    exact hsum_e.symm.trans htr
  let S : Finset (Fin (Fintype.card (Fin d))) :=
    Finset.univ.filter (fun j ↦ hH.eigenvalues₀ j = 1)
  have hS_card : S.card = r := by
    have hsum_S : ∑ j : Fin (Fintype.card (Fin d)), (hH.eigenvalues₀ j : ℂ) = (S.card : ℂ) := by
      have hterm : ∀ j : Fin (Fintype.card (Fin d)),
          (hH.eigenvalues₀ j : ℂ) = if hH.eigenvalues₀ j = 1 then 1 else 0 := fun j ↦ by
        rcases heig₀_bool j with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hsum_S] at htr_eq
    exact_mod_cast htr_eq
  have heig₀_eq : ∀ j : Fin (Fintype.card (Fin d)),
      hH.eigenvalues₀ j = if (j : ℕ) < r then 1 else 0 := by
    intro j
    by_cases hj : (j : ℕ) < r
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
      by_contra hne
      have hj0 : hH.eigenvalues₀ j = 0 := (heig₀_bool j).resolve_right hne
      have hsub : S ⊆ Finset.Iio j := fun l hl ↦ by
        rw [Finset.mem_filter] at hl
        rw [Finset.mem_Iio]
        by_contra hge
        have hanti := hH.eigenvalues₀_antitone (not_lt.mp hge)
        rw [hl.2, hj0] at hanti
        norm_num at hanti
      have hcard_le := Finset.card_le_card hsub
      rw [hS_card, Fin.card_Iio] at hcard_le
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
      by_contra hne
      have hj1 : hH.eigenvalues₀ j = 1 := (heig₀_bool j).resolve_left hne
      have hsub : Finset.Iic j ⊆ S := fun l hl ↦ by
        rw [Finset.mem_Iic] at hl
        rw [Finset.mem_filter]
        have hanti := hH.eigenvalues₀_antitone hl
        rw [hj1] at hanti
        exact ⟨Finset.mem_univ l,
          (heig₀_bool l).resolve_left (fun h0 ↦ by rw [h0] at hanti; norm_num at hanti)⟩
      have hcard_le := Finset.card_le_card hsub
      rw [hS_card, Fin.card_Iic] at hcard_le
      omega
  let e_ord : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  let σ : Fin d ≃ Fin d := e_ord.trans e_eig
  let U : Matrix (Fin d) (Fin d) ℂ := U₀.submatrix id σ
  refine ⟨U, ?_, ?_, ?_⟩
  · ext a b
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, σ.apply_eq_iff_eq] using
      congrFun (congrFun hU₀_l (σ a)) (σ b)
  · ext a b
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Fintype.sum_equiv σ (fun j ↦ U₀ a (σ j) * star (U₀ b (σ j)))
      (fun i ↦ U₀ a i * star (U₀ b i)) (fun _ ↦ rfl)]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hU₀_r a) b
  · ext a b
    conv_lhs => rw [hspec]
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply, diagSVD_apply]
    have hlhs :
        (∑ x : Fin d, (∑ i : Fin d,
            U₀ a i * (if i = x then (hH.eigenvalues i : ℂ) else 0)) * star (U₀ b x)) =
          ∑ i : Fin d, (hH.eigenvalues i : ℂ) * U₀ a i * star (U₀ b i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x (fun i _ hi ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_univ x)).elim)]
      simp only [ite_true]; ring
    have hrhs :
        (∑ x : Fin d, (∑ j : Fin d,
            U₀ a (σ j) * (if j = x then (if (x : ℕ) < r then (1 : ℂ) else 0) else 0)) *
              star (U₀ b (σ x))) =
          ∑ j : Fin d, (if (j : ℕ) < r then (1 : ℂ) else 0) *
            U₀ a (σ j) * star (U₀ b (σ j)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x (fun j _ hj ↦ by simp [hj])
        (fun h ↦ (h (Finset.mem_univ x)).elim)]
      simp only [ite_true]; ring
    rw [hlhs, hrhs, ← Fintype.sum_equiv σ
      (fun j ↦ (hH.eigenvalues (σ j) : ℂ) * U₀ a (σ j) * star (U₀ b (σ j)))
      (fun i ↦ (hH.eigenvalues i : ℂ) * U₀ a i * star (U₀ b i)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heigj : hH.eigenvalues (σ j) = hH.eigenvalues₀ (e_ord j) := by
      simp [σ, Matrix.IsHermitian.eigenvalues, e_eig]
    rw [heigj, heig₀_eq (e_ord j)]
    have hval : ((e_ord j : Fin (Fintype.card (Fin d))) : ℕ) = (j : ℕ) := rfl
    rw [hval]
    split_ifs <;> simp

private lemma joinFirstCols_mul_conjTranspose {k : ℕ}
    {P : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ}
    {U : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ}
    (hU_svd : ∀ v : Fin 4, 1 - P v = U v * diagSVD (2 * k + 1) (k + 1) * (U v)ᴴ) :
    joinFirstCols (by omega : k + 1 ≤ 2 * k + 1) U *
        (joinFirstCols (by omega : k + 1 ≤ 2 * k + 1) U)ᴴ =
      ∑ v : Fin 4, (1 - P v) := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin 4 × Fin (k + 1) ↦
      U p.1 a (Fin.castLE (by omega) p.2) * star (U p.1 b (Fin.castLE (by omega) p.2)))
    (fun c ↦ by simp [joinFirstCols, Matrix.conjTranspose_apply]), Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, hU_svd, Matrix.mul_apply, diagSVD_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsum_eq :
      (∑ x : Fin (2 * k + 1),
        (∑ i : Fin (2 * k + 1),
          U v a i * (if i = x then if (x : ℕ) < k + 1 then (1 : ℂ) else 0 else 0)) *
          star (U v b x)) =
      ∑ x : Fin (2 * k + 1), if (x : ℕ) < k + 1 then U v a x * star (U v b x) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim),
        mul_zero])
      (fun hx ↦ (hx (Finset.mem_univ x)).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    split_ifs <;> ring
  have hfilter : Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ (i : ℕ) < k + 1) =
      Finset.image (fun j : Fin (k + 1) ↦ Fin.castLE (by omega) j) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hsum_eq, ← Finset.sum_filter, hfilter]
  exact (Finset.sum_image (s := (Finset.univ : Finset (Fin (k + 1))))
    (f := fun x : Fin (2 * k + 1) ↦ U v a x * star (U v b x))
    (g := fun j : Fin (k + 1) ↦ Fin.castLE (by omega) j)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))).symm

/-- Algebraic verification of the Appendix B inductive step `k ↦ k + 1` from any SVD
`1 - P_v = U_v (I_{k+1} ⊕ 0_k) U_v*` and orthonormal nullspace matrix `Γ₂` of `Γ₁`. -/
theorem krsFourStep_of_svd_and_nullspace {k : ℕ}
    {P : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ}
    (hP_sum : ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1)
    {U : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ}
    (hU_unit : ∀ v : Fin 4, (U v)ᴴ * U v = 1)
    (hU_svd : ∀ v : Fin 4, 1 - P v = U v * diagSVD (2 * k + 1) (k + 1) * (U v)ᴴ)
    {Γ₂ : Matrix (Fin (2 * k + 3)) (Fin (4 * (k + 1))) ℂ}
    (hΓ₁₂ : joinFirstCols (by omega : k + 1 ≤ 2 * k + 1) U * Γ₂ᵀ = 0)
    (hΓ₂₂ : Γ₂ * Γ₂ᴴ = 1) :
    let P' : Fin 4 → Matrix (Fin (2 * (k + 1) + 1)) (Fin (2 * (k + 1) + 1)) ℂ :=
      fun v ↦ ((4 * (k + 1) : ℂ) / (2 * (k + 1) + 1 : ℂ)) •
        (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ)
    (∀ v : Fin 4, IsStarProjection (P' v)) ∧
      (∀ v : Fin 4, (P' v).trace = (k + 1 : ℂ)) ∧
      ∑ v : Fin 4, P' v = ((4 * (k + 1) : ℂ) / (2 * (k + 1) + 1 : ℂ)) • 1 := by
  intro P'
  let Γ₁ := joinFirstCols (by omega : k + 1 ≤ 2 * k + 1) U
  have hΓ₁₁ : Γ₁ * Γ₁ᴴ = ((4 * (k + 1) : ℂ) / (2 * k + 1 : ℂ)) • 1 :=
    (joinFirstCols_mul_conjTranspose hU_svd).trans (sum_one_sub_eq hP_sum)
  have hΓ₁_block : ∀ (v : Fin 4) (j₁ j₂ : Fin (k + 1)),
      (Γ₁ᴴ * Γ₁) (finProdFinEquiv (v, j₁)) (finProdFinEquiv (v, j₂)) =
        if j₁ = j₂ then 1 else 0 := by
    intro v j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Γ₁, joinFirstCols_apply_prod]
    have hUij := congrFun (congrFun (hU_unit v) (Fin.castLE (by omega) j₁))
      (Fin.castLE (by omega) j₂)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.ext_iff] using hUij
  let c : ℂ := (2 * k + 1 : ℂ) / (4 * (k + 1) : ℂ)
  have hc_inv : c * ((4 * (k + 1) : ℂ) / (2 * k + 1 : ℂ)) = 1 := by
    have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
    have h2 : (4 * ((k : ℂ) + 1)) ≠ 0 := by exact_mod_cast (by omega : 4 * (k + 1) ≠ 0)
    dsimp only [c]
    rw [div_mul_div_comm, mul_comm (2 * (k : ℂ) + 1), div_self (mul_ne_zero h2 h1)]
  let K := LinearMap.ker Γ₁.toEuclideanLin
  have hdim_K : Module.finrank ℂ K = 2 * k + 3 := finrank_ker_joinFirstCols hΓ₁₁
  let η0 : Fin (2 * k + 3) → EuclideanSpace ℂ (Fin (4 * (k + 1))) :=
    fun i ↦ WithLp.toLp 2 (Γ₂ i)
  have hη0_ortho : Orthonormal ℂ η0 := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij := congrFun (congrFun hΓ₂₂ j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hij
    simpa [η0, PiLp.inner_apply, RCLike.inner_apply, eq_comm] using hij
  have hη0_mem : ∀ i : Fin (2 * k + 3), η0 i ∈ K := fun i ↦ by
    change Γ₁.toEuclideanLin (η0 i) = 0
    ext a
    simpa [η0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hΓ₁₂ a) i
  let ηK : Fin (2 * k + 3) → K := fun i ↦ ⟨η0 i, hη0_mem i⟩
  have hηK_ortho : Orthonormal ℂ ηK :=
    orthonormal_iff_ite.mpr fun i j ↦ (orthonormal_iff_ite.mp hη0_ortho) i j
  have hηK_span : ⊤ ≤ Submodule.span ℂ (Set.range ηK) :=
    (hηK_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, hdim_K])).ge
  let bK : OrthonormalBasis (Fin (2 * k + 3)) ℂ K := OrthonormalBasis.mk hηK_ortho hηK_span
  let P_row : Matrix (Fin (4 * (k + 1))) (Fin (4 * (k + 1))) ℂ := c • (Γ₁ᴴ * Γ₁)
  let P_ker : Matrix (Fin (4 * (k + 1))) (Fin (4 * (k + 1))) ℂ := 1 - P_row
  let E : Matrix (Fin (4 * (k + 1))) (Fin (4 * (k + 1))) ℂ :=
    ∑ i : Fin (2 * k + 3), Matrix.vecMulVec (η0 i).ofLp (star (η0 i).ofLp)
  have hE_eq : E = P_ker := by
    suffices hvec : ∀ x : EuclideanSpace ℂ (Fin (4 * (k + 1))),
        E.toEuclideanLin x = P_ker.toEuclideanLin x by
      apply Matrix.toEuclideanLin.injective
      ext x
      exact congrArg (fun v : EuclideanSpace ℂ (Fin (4 * (k + 1))) ↦ v.ofLp _) (hvec x)
    intro x
    let y : EuclideanSpace ℂ (Fin (4 * (k + 1))) := P_ker.toEuclideanLin x
    have hy_mem : y ∈ K := by
      change Γ₁.toEuclideanLin (P_ker.toEuclideanLin x) = 0
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul]
      have hmul : Γ₁ * P_ker = 0 := by
        simp only [P_ker, P_row, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
          ← Matrix.mul_assoc, hΓ₁₁, Matrix.smul_mul, Matrix.one_mul, smul_smul, hc_inv,
          one_smul, sub_self]
      rw [hmul, map_zero, LinearMap.zero_apply]
    let z : EuclideanSpace ℂ (Fin (4 * (k + 1))) := P_row.toEuclideanLin x
    have hz_orth : z ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      change ⟪u, P_row.toEuclideanLin x⟫_ℂ = 0
      have hmul : P_row.toEuclideanLin x = c • Γ₁ᴴ.toEuclideanLin (Γ₁.toEuclideanLin x) := by
        dsimp only [P_row]
        rw [map_smul, Matrix.toLpLin_mul, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [hmul, inner_smul_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right (Matrix.toEuclideanLin Γ₁), hu, inner_zero_left,
        mul_zero]
    have hE_apply : ∀ w : EuclideanSpace ℂ (Fin (4 * (k + 1))),
        E.toEuclideanLin w = ∑ i : Fin (2 * k + 3), ⟪η0 i, w⟫_ℂ • η0 i := by
      intro w
      ext j
      dsimp only [E]
      rw [map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hEy : E.toEuclideanLin y = y := by
      rw [hE_apply y]
      simpa [bK, ηK, OrthonormalBasis.coe_mk] using
        congrArg (Subtype.val : K → EuclideanSpace ℂ (Fin (4 * (k + 1))))
          (bK.sum_repr' ⟨y, hy_mem⟩)
    have hEz : E.toEuclideanLin z = 0 := by
      rw [hE_apply z]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hz_orth (η0 i) (hη0_mem i), zero_smul]
    have hx_split : x = y + z := by
      dsimp only [y, z, P_ker]
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, sub_add_cancel]
    calc E.toEuclideanLin x = E.toEuclideanLin (y + z) := by rw [hx_split]
      _ = E.toEuclideanLin y + E.toEuclideanLin z := map_add _ _ _
      _ = y + 0 := by rw [hEy, hEz]
      _ = P_ker.toEuclideanLin x := add_zero y
  have hRv_orth : ∀ v : Fin 4,
      (colBlock Γ₂ v)ᴴ * colBlock Γ₂ v = ((2 * k + 3 : ℂ) / (4 * (k + 1) : ℂ)) • 1 := by
    intro v
    ext j₁ j₂
    have hE_conj : (Γ₂ᴴ * Γ₂) (finProdFinEquiv (v, j₁)) (finProdFinEquiv (v, j₂)) =
        star (E (finProdFinEquiv (v, j₁)) (finProdFinEquiv (v, j₂))) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, η0]
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star, mul_comm]
    have hP_ker_entry : P_ker (finProdFinEquiv (v, j₁)) (finProdFinEquiv (v, j₂)) =
        if j₁ = j₂ then ((2 * k + 3 : ℂ) / (4 * (k + 1) : ℂ)) else 0 := by
      simp only [P_ker, P_row, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, true_and,
        hΓ₁_block v j₁ j₂]
      split_ifs with h
      · have hne : (4 * ((k : ℂ) + 1)) ≠ 0 := by exact_mod_cast (by omega : 4 * (k + 1) ≠ 0)
        dsimp only [c]
        apply mul_right_cancel₀ hne
        rw [sub_mul, one_mul, mul_one, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
        ring
      · ring
    have h_star_real : star (if j₁ = j₂ then ((2 * k + 3 : ℂ) / (4 * (k + 1) : ℂ)) else 0) =
        if j₁ = j₂ then ((2 * k + 3 : ℂ) / (4 * (k + 1) : ℂ)) else 0 := by
      split_ifs <;> simp
    have hblock : ((colBlock Γ₂ v)ᴴ * colBlock Γ₂ v) j₁ j₂ =
        (Γ₂ᴴ * Γ₂) (finProdFinEquiv (v, j₁)) (finProdFinEquiv (v, j₂)) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, colBlock]
    rw [hblock, hE_conj, hE_eq, hP_ker_entry, h_star_real]
    simp [Matrix.one_apply]
  let s : ℂ := (4 * (k + 1) : ℂ) / (2 * (k + 1) + 1 : ℂ)
  have hs_star : star s = s := by dsimp only [s]; simp
  have hsc : s * ((2 * k + 3 : ℂ) / (4 * (k + 1) : ℂ)) = 1 := by
    have h1 : (2 * ((k : ℂ) + 1) + 1) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (k + 1) + 1 ≠ 0)
    have h2 : (4 * ((k : ℂ) + 1)) ≠ 0 := by exact_mod_cast (by omega : 4 * (k + 1) ≠ 0)
    dsimp only [s]
    rw [show (2 * (k : ℂ) + 3) = 2 * ((k : ℂ) + 1) + 1 by ring, div_mul_div_comm,
      mul_comm (4 * ((k : ℂ) + 1)), div_self (mul_ne_zero h1 h2)]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [isStarProjection_iff']
    refine ⟨?_, ?_⟩
    · dsimp only [P']
      change s • (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ) *
          (s • (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ)) =
        s • (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc (colBlock Γ₂ v),
        ← Matrix.mul_assoc (colBlock Γ₂ v)ᴴ, hRv_orth v, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, smul_smul, mul_assoc, hsc, mul_one]
    · dsimp only [P']
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      change star s • (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ) =
        s • (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ)
      rw [hs_star]
  · dsimp only [P']
    rw [Matrix.trace_smul, Matrix.trace_mul_comm (colBlock Γ₂ v), hRv_orth v,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsc, one_mul]
    push_cast; ring
  · dsimp only [P']
    rw [← Finset.smul_sum]
    congr 1
    rw [← hΓ₂₂]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    have hsum_prod :
        (∑ x : Fin (4 * (k + 1)), Γ₂ a x * (Γ₂ᴴ) x b) =
          ∑ p : Fin 4 × Fin (k + 1),
            Γ₂ a (finProdFinEquiv p) * star (Γ₂ b (finProdFinEquiv p)) :=
      Fintype.sum_equiv finProdFinEquiv.symm
        (fun x ↦ Γ₂ a x * (Γ₂ᴴ) x b)
        (fun p ↦ Γ₂ a (finProdFinEquiv p) * star (Γ₂ b (finProdFinEquiv p)))
        fun x ↦ by rw [finProdFinEquiv.apply_symm_apply, Matrix.conjTranspose_apply]
    rw [hsum_prod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colBlock_apply]

/-- Appendix B general inductive step (`k ↦ k + 1`): given four projections
`P̃_{k, 1}, ..., P̃_{k, 4}` in `M_{2k + 1}(ℂ)` summing to `(4k / (2k + 1)) I_{2k + 1}`,
constructs the singular-value unitary matrices `U_{k, v}`, the `(2k + 1) × 4(k + 1)` matrix `Γ₁`,
the `(2k + 3) × 4(k + 1)` orthonormal nullspace matrix `Γ₂`, and the next four projections
`P̃_{k+1, v} = (4(k+1)/(2k+3)) R_v R_v*` summing to `(4(k+1)/(2(k+1)+1)) I_{2k+3}`. -/
theorem krsFourStepRecipe (k : ℕ)
    (P : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ)
    (hP_proj : ∀ v : Fin 4, IsStarProjection (P v))
    (hP_sum : ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1) :
    ∃ (U : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ)
      (Γ₁ : Matrix (Fin (2 * k + 1)) (Fin (4 * (k + 1))) ℂ)
      (Γ₂ : Matrix (Fin (2 * k + 3)) (Fin (4 * (k + 1))) ℂ)
      (P' : Fin 4 → Matrix (Fin (2 * (k + 1) + 1)) (Fin (2 * (k + 1) + 1)) ℂ),
      (∀ v : Fin 4, (U v)ᴴ * U v = 1 ∧ U v * (U v)ᴴ = 1 ∧
        1 - P v = U v * diagSVD (2 * k + 1) (k + 1) * (U v)ᴴ) ∧
      Γ₁ = joinFirstCols (by omega : k + 1 ≤ 2 * k + 1) U ∧
      Γ₁ * Γ₂ᵀ = 0 ∧
      Γ₂ * Γ₂ᴴ = 1 ∧
      (∀ v : Fin 4, P' v = ((4 * (k + 1) : ℂ) / (2 * (k + 1) + 1 : ℂ)) •
        (colBlock Γ₂ v * (colBlock Γ₂ v)ᴴ)) ∧
      (∀ v : Fin 4, IsStarProjection (P' v)) ∧
      (∀ v : Fin 4, (P' v).trace = (k + 1 : ℂ)) ∧
      ∑ v : Fin 4, P' v = ((4 * (k + 1) : ℂ) / (2 * (k + 1) + 1 : ℂ)) • 1 := by
  have htr : ∀ v : Fin 4, (P v).trace = (k : ℂ) := four_projections_trace_eq hP_proj hP_sum
  have hQ_tr : ∀ v : Fin 4, (1 - P v).trace = (k + 1 : ℂ) := fun v ↦ by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr v]
    push_cast; ring
  have hU_exists : ∀ v : Fin 4, ∃ Uv : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ,
      Uvᴴ * Uv = 1 ∧ Uv * Uvᴴ = 1 ∧ 1 - P v = Uv * diagSVD (2 * k + 1) (k + 1) * Uvᴴ :=
    fun v ↦ exists_svd_of_isStarProjection_trace (by omega) (hP_proj v).one_sub
      (by exact_mod_cast hQ_tr v)
  choose U hU_l hU_r hU_svd using hU_exists
  let Γ₁ := joinFirstCols (by omega : k + 1 ≤ 2 * k + 1) U
  have hΓ₁₁ : Γ₁ * Γ₁ᴴ = ((4 * (k + 1) : ℂ) / (2 * k + 1 : ℂ)) • 1 :=
    (joinFirstCols_mul_conjTranspose hU_svd).trans (sum_one_sub_eq hP_sum)
  let K := LinearMap.ker Γ₁.toEuclideanLin
  have hdim_K : Module.finrank ℂ K = 2 * k + 3 := finrank_ker_joinFirstCols hΓ₁₁
  let b := stdOrthonormalBasis ℂ K
  let η : Fin (2 * k + 3) → EuclideanSpace ℂ (Fin (4 * (k + 1))) :=
    fun i ↦ (b (finCongr hdim_K.symm i) : EuclideanSpace ℂ (Fin (4 * (k + 1))))
  let Γ₂ : Matrix (Fin (2 * k + 3)) (Fin (4 * (k + 1))) ℂ :=
    Matrix.of fun i a ↦ (η i).ofLp a
  have hΓ₁₂ : Γ₁ * Γ₂ᵀ = 0 := by
    ext a i
    have h0 : Γ₁.toEuclideanLin (η i) = 0 := (b (finCongr hdim_K.symm i)).2
    have ha := congrArg (fun v : EuclideanSpace ℂ (Fin (2 * k + 1)) ↦ v a) h0
    simpa [Γ₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using ha
  have hΓ₂₂ : Γ₂ * Γ₂ᴴ = 1 := by
    ext i j
    have hortho := b.orthonormal
    rw [orthonormal_iff_ite] at hortho
    have hij := hortho (finCongr hdim_K.symm j) (finCongr hdim_K.symm i)
    have hinner : ⟪η j, η i⟫_ℂ = if j = i then 1 else 0 := by
      simpa [η, Submodule.coe_inner, (finCongr hdim_K.symm).apply_eq_iff_eq] using hij
    simpa [Γ₂, Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply,
      RCLike.inner_apply, Matrix.one_apply, eq_comm] using hinner
  obtain ⟨hP'_proj, hP'_tr, hP'_sum⟩ :=
    krsFourStep_of_svd_and_nullspace hP_sum hU_l hU_svd hΓ₁₂ hΓ₂₂
  refine ⟨U, Γ₁, Γ₂, _, fun v ↦ ⟨hU_l v, hU_r v, hU_svd v⟩, rfl, hΓ₁₂, hΓ₂₂,
    fun _ ↦ rfl, hP'_proj, hP'_tr, hP'_sum⟩

/-- Existence of four projections in `M_{2k + 1}(ℂ)` summing to `(4k / (2k + 1)) I_{2k + 1}`
for all `k ≥ 1`, obtained recursively from the `k = 1` tetrahedron configuration and the
Appendix B inductive step `k ↦ k + 1`. -/
theorem exists_four_projections_by_recipe (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Fin 4 → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ,
      (∀ v : Fin 4, IsStarProjection (P v)) ∧
      (∀ v : Fin 4, (P v).trace = k) ∧
      ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨tetrahedronProjMat, tetrahedronProjMat_isStarProjection,
      fun v ↦ by simpa using tetrahedronProjMat_trace v,
      by
        rw [tetrahedronProjMat_sum]
        congr 1
        norm_num⟩
  | succ m hm ih =>
    obtain ⟨P, hP_proj, _, hP_sum⟩ := ih
    obtain ⟨_, _, _, P', _, _, _, _, _, hP'_proj, hP'_tr, hP'_sum⟩ :=
      krsFourStepRecipe m P hP_proj hP_sum
    refine ⟨P', hP'_proj, fun v ↦ ?_, ?_⟩
    · rw [hP'_tr v]
      push_cast
      rfl
    · rw [hP'_sum]
      push_cast
      rfl

end GeneralRecipe

end Papers.arxiv_2103_01729
