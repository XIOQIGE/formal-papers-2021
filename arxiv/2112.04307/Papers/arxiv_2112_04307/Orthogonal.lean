module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.FactorDistance
public import Papers.arxiv_2112_04307.Defs

/-!
# Energy-Preserving, Orthogonal, and Unitary Procrustes piDMD (`arXiv:2112.04307v1`)

This module formalizes Section 2.2 (`procrustes.tex`) and Section 4.2 (`conservative.tex`) of
Baddoo et al., *Physics-informed dynamic mode decomposition (piDMD)*:

1. **Energy preservation (`Eq:orth`)**: a linear operator preserves the Euclidean `ℓ²` norm (energy)
   iff its matrix lies in `Matrix.unitaryGroup n 𝕜` (real specialization:
   `Matrix.orthogonalGroup n ℝ`, via `mem_orthogonalGroup_iff_mem_unitaryGroup`).
2. **Spectral properties of conservative operators**: eigenvalues of unitary matrices lie on the
   unit circle (`‖μ‖ = 1`), and eigenvectors corresponding to distinct eigenvalues are orthogonal.
3. **Orthogonal and unitary Procrustes piDMD (`Eq:orthProc`–`Eq:orthSol`)**: SVD solution
   `A = U * Vᴴ`, polar decomposition solution `Y * Xᴴ = A * H` with `H.PosSemidef`, existence for
   arbitrary data matrices, full-rank uniqueness iff `(Y * Xᴴ).det ≠ 0`, and real orthogonal
   specialization connected to `Matrix.traceMaximizerSet`.
4. **Unitary Total Least Squares equivalence (Arun 1992)**: for unitary `A`, the minimum
   perturbation cost `inf_{A*(X+ΔX)=Y+ΔY} (‖ΔX‖^2 + ‖ΔY‖^2)` equals `(1/2) * ‖Y - A * X‖^2` and
   is attained explicitly, so unitary TLS minimization is equivalent to unitary Procrustes piDMD.
5. **Non-vacuity witness**: a concrete `2 × 2` real rotation witness with full-rank `Y * Xᵀ`,
   unique orthogonal piDMD minimizer, and attained unitary TLS cost.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### Energy Preservation and Unitary / Orthogonal Matrices (`Eq:orth`) -/

private lemma norm_sq_toLp_eq_re_dotProduct {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (v : n → 𝕜) :
    ‖WithLp.toLp 2 v‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) := by
  rw [EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ i : n, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn]
  simp only [dotProduct, Pi.star_apply, map_sum, RCLike.star_def, RCLike.conj_mul]
  simp

private lemma dotProduct_star_self_eq_ofReal_norm_sq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (v : n → 𝕜) :
    star v ⬝ᵥ v = RCLike.ofReal (‖WithLp.toLp 2 v‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  have hnn : 0 ≤ ∑ i : n, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum, map_pow]

private lemma star_mulVec_dotProduct {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) (v w : n → 𝕜) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  have h : star (A *ᵥ v) = star v ᵥ* Aᴴ := by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [h, Matrix.dotProduct_mulVec]

private lemma dotProduct_star_single_mulVec_single {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (M : Matrix n n 𝕜) (p q : n) (c d : 𝕜) :
    star (Pi.single p c) ⬝ᵥ (M *ᵥ Pi.single q d) = star c * M p q * d := by
  have hstar : star (Pi.single p c : n → 𝕜) = Pi.single p (star c) := by
    ext k
    by_cases hk : k = p <;> simp [hk]
  rw [hstar]
  simp [dotProduct, mulVec, Pi.single_apply, mul_assoc]

private lemma eq_zero_of_isHermitian_of_quad_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {M : Matrix n n 𝕜} (hH : M.IsHermitian)
    (hquad : ∀ x : n → 𝕜, star x ⬝ᵥ (M *ᵥ x) = 0) : M = 0 := by
  classical
  have hdiag : ∀ i : n, M i i = 0 := fun i ↦ by
    simpa [dotProduct_star_single_mulVec_single] using hquad (Pi.single i (1 : 𝕜))
  ext i j
  rw [Matrix.zero_apply]
  have hji : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  have hpair : ∀ c : 𝕜, M i j * c + star c * M j i = 0 := fun c ↦ by
    have h := hquad (Pi.single i (1 : 𝕜) + Pi.single j c)
    rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_star_single_mulVec_single, dotProduct_star_single_mulVec_single,
      dotProduct_star_single_mulVec_single, dotProduct_star_single_mulVec_single,
      hdiag i, hdiag j] at h
    simpa using h
  have hre : RCLike.re (M i j) = 0 := by
    have h0 : RCLike.re (M i j + star (M i j)) = 0 := by
      have h1 := hpair 1
      rw [mul_one, star_one, one_mul, hji] at h1
      rw [h1, map_zero]
    rw [map_add, RCLike.star_def, RCLike.conj_re] at h0
    linarith
  have him : RCLike.im (M i j) = 0 := by
    have h0 : RCLike.re (M i j * RCLike.I + star (RCLike.I : 𝕜) * star (M i j)) = 0 := by
      rw [← hji, hpair RCLike.I, map_zero]
    rw [RCLike.star_def, RCLike.conj_I, neg_mul, map_add, map_neg,
      RCLike.mul_re, RCLike.mul_re, RCLike.I_re, RCLike.I_im,
      mul_comm (RCLike.im (RCLike.I : 𝕜)), RCLike.I_im, RCLike.conj_im] at h0
    linarith
  exact RCLike.ext (by simpa using hre) (by simpa using him)

/-- Energy preservation (squared norm form, `Eq:orth`, `conservative.tex:25`): a matrix `A`
preserves the squared Euclidean `ℓ²` norm of every state vector iff `A` is unitary. -/
theorem norm_sq_mulVec_eq_iff_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    (∀ x : n → 𝕜, ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2) ↔
      A ∈ Matrix.unitaryGroup n 𝕜 := by
  constructor
  · intro hE
    rw [Matrix.mem_unitaryGroup_iff']
    have hH : (Aᴴ * A - 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    have hquad : ∀ x : n → 𝕜, star x ⬝ᵥ ((Aᴴ * A - 1) *ᵥ x) = 0 := by
      intro x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        ← star_mulVec_dotProduct, dotProduct_star_self_eq_ofReal_norm_sq,
        dotProduct_star_self_eq_ofReal_norm_sq, hE x, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_isHermitian_of_quad_zero hH hquad)
  · intro hA x
    have hAA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
    rw [norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct,
      star_mulVec_dotProduct, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]

/-- Energy preservation (`Eq:orth`, `conservative.tex:25`): a matrix `A` preserves the Euclidean
`ℓ²` norm of every vector iff `A ∈ Matrix.unitaryGroup n 𝕜`. -/
theorem norm_mulVec_eq_iff_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    (∀ x : n → 𝕜, ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖WithLp.toLp 2 x‖) ↔
      A ∈ Matrix.unitaryGroup n 𝕜 := by
  rw [← norm_sq_mulVec_eq_iff_mem_unitaryGroup]
  refine ⟨fun h x ↦ by rw [h x], fun h x ↦ ?_⟩
  have hx := h x
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ x)), norm_nonneg (WithLp.toLp 2 x)]

/-- Over `ℝ`, membership in `Matrix.orthogonalGroup n ℝ` coincides with membership in
`Matrix.unitaryGroup n ℝ`. -/
theorem mem_orthogonalGroup_iff_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    A ∈ Matrix.orthogonalGroup n ℝ ↔ A ∈ Matrix.unitaryGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]

/-- As sets of real matrices, `Matrix.orthogonalGroup n ℝ` equals `Matrix.unitaryGroup n ℝ`. -/
theorem coe_orthogonalGroup_eq_coe_unitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) =
      (Matrix.unitaryGroup n ℝ : Set (Matrix n n ℝ)) := by
  ext A
  exact mem_orthogonalGroup_iff_mem_unitaryGroup A

/-- Real energy preservation (squared norm form, `Eq:orth`): a real matrix `A` preserves
`‖A *ᵥ x‖_2 ^ 2` for all `x : n → ℝ` iff `A ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem norm_sq_mulVec_eq_iff_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (∀ x : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2) ↔
      A ∈ Matrix.orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff_mem_unitaryGroup]
  exact norm_sq_mulVec_eq_iff_mem_unitaryGroup A

/-- Real energy preservation (`Eq:orth`): a real matrix `A` preserves `‖A *ᵥ x‖_2` for all
`x : n → ℝ` iff `A ∈ Matrix.orthogonalGroup n ℝ`. -/
theorem norm_mulVec_eq_iff_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (∀ x : n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x)‖ = ‖WithLp.toLp 2 x‖) ↔
      A ∈ Matrix.orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff_mem_unitaryGroup]
  exact norm_mulVec_eq_iff_mem_unitaryGroup A

/-! ### Spectral Properties of Unitary Operators (`conservative.tex:34-36`) -/

/-- Every eigenvalue of a unitary matrix lies on the unit circle (`‖μ‖ = 1`). -/
theorem norm_eigenvalue_eq_one_of_mem_unitaryGroup {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜)
    {μ : 𝕜} {v : n → 𝕜} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    ‖μ‖ = 1 := by
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
    (norm_mulVec_eq_iff_mem_unitaryGroup A).mpr hA v
  rw [heig] at hnorm
  have hsmul : WithLp.toLp 2 (μ • v) = μ • WithLp.toLp 2 v := rfl
  rw [hsmul, norm_smul] at hnorm
  have hv_ne : ‖WithLp.toLp 2 v‖ ≠ 0 := by
    intro h0
    apply hv
    have hlp : WithLp.toLp 2 v = 0 := norm_eq_zero.mp h0
    ext i
    exact congrArg (fun u : EuclideanSpace 𝕜 n ↦ u.ofLp i) hlp
  exact mul_right_cancel₀ hv_ne (by simpa using hnorm)

/-- Eigenvectors of a unitary matrix corresponding to distinct eigenvalues are orthogonal
(`star v ⬝ᵥ w = 0`). -/
theorem dotProduct_star_eigenvectors_eq_zero_of_ne {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜)
    {μ ν : 𝕜} {v w : n → 𝕜} (hv : A *ᵥ v = μ • v) (hw : A *ᵥ w = ν • w) (hne : μ ≠ ν) :
    star v ⬝ᵥ w = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hAA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
    have hpres : star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ w := by
      rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
    rw [hv, hw, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at hpres
    have hμ : ‖μ‖ = 1 := norm_eigenvalue_eq_one_of_mem_unitaryGroup hA hv0 hv
    have hmul : μ * star μ = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, hμ]
      simp
    have hfactor : star μ * ν ≠ 1 := by
      intro h1
      apply hne
      calc
        μ = μ * (star μ * ν) := by rw [h1, mul_one]
        _ = (μ * star μ) * ν := by rw [mul_assoc]
        _ = ν := by rw [hmul, one_mul]
    have hzero : (star μ * ν - 1) * (star v ⬝ᵥ w) = 0 := by
      linear_combination hpres
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hfactor)

/-- Euclidean inner-product form of eigenvector orthogonality for unitary matrices. -/
theorem inner_eigenvectors_eq_zero_of_ne {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜)
    {μ ν : 𝕜} {v w : n → 𝕜} (hv : A *ᵥ v = μ • v) (hw : A *ᵥ w = ν • w) (hne : μ ≠ ν) :
    inner 𝕜 (WithLp.toLp 2 v) (WithLp.toLp 2 w) = 0 := by
  have h := dotProduct_star_eigenvectors_eq_zero_of_ne hA hv hw hne
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [dotProduct, mul_comm] using h

/-! ### Unitary Procrustes piDMD (`Eq:orthProc`–`Eq:orthSol`) -/

private lemma frobenius_sub_left_eq_rev {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (Y X : Matrix m n 𝕜) : ‖Y - X‖ = ‖X - Y‖ :=
  norm_sub_rev Y X

/-- Characterization of unitary Procrustes piDMD minimizers by the exact squared residual
`‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * schattenNorm 1 (Y * Xᴴ)`. -/
theorem isPiDMDMin_unitaryGroup_iff_norm_sq_eq {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜) :
    IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A ↔
      ‖Y - A * X‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * Matrix.schattenNorm 1 (Y * Xᴴ) := by
  rw [isPiDMDMin_iff]
  constructor
  · intro ⟨_, hmin⟩
    obtain ⟨B, hB, hBsq⟩ := (PaperLib.Matrix.isLeast_frobenius_sub_unitary_mul_sq X Y).1
    dsimp only at hBsq
    have hle1 : ‖Y - A * X‖ ^ 2 ≤ ‖Y - B * X‖ ^ 2 := by
      have h := hmin B hB
      nlinarith [norm_nonneg (Y - A * X), norm_nonneg (Y - B * X)]
    have hle2 : ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * Matrix.schattenNorm 1 (Y * Xᴴ) ≤ ‖Y - A * X‖ ^ 2 := by
      rw [frobenius_sub_left_eq_rev]
      exact PaperLib.Matrix.frobenius_sub_unitary_mul_sq_ge X Y ⟨A, hA⟩
    rw [frobenius_sub_left_eq_rev Y (B * X), hBsq] at hle1
    exact le_antisymm hle1 hle2
  · intro hEq
    refine ⟨hA, fun B hB ↦ ?_⟩
    have hBge : ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * Matrix.schattenNorm 1 (Y * Xᴴ) ≤ ‖Y - B * X‖ ^ 2 := by
      rw [frobenius_sub_left_eq_rev]
      exact PaperLib.Matrix.frobenius_sub_unitary_mul_sq_ge X Y ⟨B, hB⟩
    nlinarith [norm_nonneg (Y - A * X), norm_nonneg (Y - B * X)]

/-- Characterization of unitary Procrustes piDMD minimizers via trace maximization:
`RCLike.re ((Y * Xᴴ)ᴴ * A).trace = schattenNorm 1 (Y * Xᴴ)`. -/
theorem isPiDMDMin_unitaryGroup_iff_re_trace_eq {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜) :
    IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A ↔
      RCLike.re ((Y * Xᴴ)ᴴ * A).trace = Matrix.schattenNorm 1 (Y * Xᴴ) := by
  rw [isPiDMDMin_unitaryGroup_iff_norm_sq_eq hA, frobenius_sub_left_eq_rev,
    PaperLib.Matrix.frobenius_sub_unitary_mul_sq_eq X Y (Matrix.mem_unitaryGroup_iff'.mp hA),
    PaperLib.Matrix.re_trace_conjTranspose_mul_mul_eq]
  constructor <;> intro h <;> linarith

/-- **SVD solution to unitary Procrustes piDMD (`Eq:orthSol`, `procrustes.tex:36-40`)**:
given a full SVD `Y * Xᴴ = U * diagonal σ * Vᴴ` with `U, V ∈ Matrix.unitaryGroup n 𝕜` and
`σ ≥ 0`, the unitary matrix `A = U * Vᴴ` solves the unitary Procrustes piDMD problem. -/
theorem isPiDMDMin_unitaryGroup_of_svd {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {U V : Matrix n n 𝕜} {σ : n → ℝ}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hV : V ∈ Matrix.unitaryGroup n 𝕜)
    (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Y * Xᴴ = U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ) :
    IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y (U * Vᴴ) := by
  let U' : Matrix.unitaryGroup n 𝕜 := ⟨U, hU⟩
  let V' : Matrix.unitaryGroup n 𝕜 := ⟨V, hV⟩
  have hUV_mem : U * Vᴴ ∈ Matrix.unitaryGroup n 𝕜 := (U' * star V').2
  rw [isPiDMDMin_unitaryGroup_iff_norm_sq_eq hUV_mem, frobenius_sub_left_eq_rev]
  exact PaperLib.Matrix.frobenius_sub_unitary_mul_sq_eq_of_svd X Y hσ (U := U') (V := V') hSVD

/-- **Polar decomposition solution to unitary Procrustes piDMD (`procrustes.tex:41-42`)**:
if `Y * Xᴴ = A * H` with `A ∈ Matrix.unitaryGroup n 𝕜` and `H.PosSemidef`, then `A` solves the
unitary Procrustes piDMD problem. -/
theorem isPiDMDMin_unitaryGroup_of_polar {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {A H : Matrix n n 𝕜}
    (hA : A ∈ Matrix.unitaryGroup n 𝕜) (hH : H.PosSemidef) (hpolar : Y * Xᴴ = A * H) :
    IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A := by
  let V : Matrix n n 𝕜 := (hH.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hV : V ∈ Matrix.unitaryGroup n 𝕜 := hH.isHermitian.eigenvectorUnitary.2
  have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hHspec : H = V * Matrix.diagonal (fun i ↦ (hH.isHermitian.eigenvalues i : 𝕜)) * Vᴴ := by
    simpa [V, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      Function.comp_def] using hH.isHermitian.spectral_theorem
  have hU : A * V ∈ Matrix.unitaryGroup n 𝕜 :=
    Submonoid.mul_mem _ hA hV
  have hσ : ∀ i, 0 ≤ hH.isHermitian.eigenvalues i := hH.eigenvalues_nonneg
  have hSVD : Y * Xᴴ = (A * V) * Matrix.diagonal (fun i ↦ (hH.isHermitian.eigenvalues i : 𝕜)) *
      Vᴴ := by
    rw [hpolar]
    conv_lhs => rw [hHspec]
    simp only [Matrix.mul_assoc]
  have hmin := isPiDMDMin_unitaryGroup_of_svd hU hV hσ hSVD
  have hEq : (A * V) * Vᴴ = A := by
    rw [Matrix.mul_assoc, hVVh, Matrix.mul_one]
  rwa [hEq] at hmin

/-- Existence of a unitary Procrustes piDMD minimizer with polar decomposition `Y * Xᴴ = A * H`
(`H.PosSemidef`), derived from `Matrix.exists_unitary_posSemidef_conjTranspose_mul`. -/
theorem exists_polar_isPiDMDMin_unitaryGroup {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m 𝕜) :
    ∃ A H : Matrix n n 𝕜,
      A ∈ Matrix.unitaryGroup n 𝕜 ∧ H.PosSemidef ∧ Y * Xᴴ = A * H ∧
        IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A := by
  obtain ⟨R, hPSD, _⟩ := PaperLib.Matrix.exists_unitary_posSemidef_conjTranspose_mul Yᴴ Xᴴ
  let A : Matrix n n 𝕜 := (R : Matrix n n 𝕜)ᴴ
  have hA : A ∈ Matrix.unitaryGroup n 𝕜 := (star R).2
  have hAAh : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  have hAhA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hPSD' : (A * (X * Yᴴ)).PosSemidef := by
    simpa [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using hPSD
  let H : Matrix n n 𝕜 := Aᴴ * (Y * Xᴴ)
  have hH_psd : H.PosSemidef := by
    have hHerm : (A * (X * Yᴴ))ᴴ = A * (X * Yᴴ) := hPSD'.isHermitian.eq
    have hH_eq : Aᴴ * (Y * Xᴴ) = Aᴴ * (A * (X * Yᴴ)) * A := by
      calc
        Aᴴ * (Y * Xᴴ) = Aᴴ * (Y * Xᴴ) * (Aᴴ * A) := by rw [hAhA, Matrix.mul_one]
        _ = Aᴴ * (Y * Xᴴ * Aᴴ) * A := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * (A * (X * Yᴴ))ᴴ * A := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = Aᴴ * (A * (X * Yᴴ)) * A := by rw [hHerm]
    change (Aᴴ * (Y * Xᴴ)).PosSemidef
    rw [hH_eq]
    exact hPSD'.conjTranspose_mul_mul_same A
  have hpolar : Y * Xᴴ = A * H := by
    change Y * Xᴴ = A * (Aᴴ * (Y * Xᴴ))
    rw [← Matrix.mul_assoc, hAAh, Matrix.one_mul]
  refine ⟨A, H, hA, hH_psd, hpolar, isPiDMDMin_unitaryGroup_of_polar hA hH_psd hpolar⟩

/-- Existence of a unitary Procrustes piDMD minimizer for arbitrary data matrices `X, Y`. -/
theorem exists_isPiDMDMin_unitaryGroup {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m 𝕜) :
    ∃ A : Matrix n n 𝕜, IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A := by
  obtain ⟨A, _, _, _, _, hmin⟩ := exists_polar_isPiDMDMin_unitaryGroup X Y
  exact ⟨A, hmin⟩

/-- Uniqueness of the SVD solution when `Y * Xᴴ` is invertible (`det ≠ 0`). -/
theorem eq_mul_conjTranspose_of_isPiDMDMin_unitaryGroup_of_det_ne_zero {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {U V A : Matrix n n 𝕜} {σ : n → ℝ}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (hV : V ∈ Matrix.unitaryGroup n 𝕜)
    (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : Y * Xᴴ = U * Matrix.diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ)
    (hdet : (Y * Xᴴ).det ≠ 0)
    (hmin : IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A) :
    A = U * Vᴴ := by
  have hA : A ∈ Matrix.unitaryGroup n 𝕜 := (isPiDMDMin_iff.mp hmin).1
  have hsq : ‖A * X - Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * Matrix.schattenNorm 1 (Y * Xᴴ) := by
    rw [← frobenius_sub_left_eq_rev]
    exact (isPiDMDMin_unitaryGroup_iff_norm_sq_eq hA).mp hmin
  exact PaperLib.Matrix.eq_mul_conjTranspose_of_frobenius_sub_unitary_mul_sq_eq_of_det_ne_zero
    X Y hσ (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) hSVD hdet (Ω := ⟨A, hA⟩) hsq

/-- **Uniqueness iff full rank (`procrustes.tex:43`)**: the unitary Procrustes piDMD problem has
at most one minimizer if and only if `(Y * Xᴴ).det ≠ 0`. -/
theorem subsingleton_isPiDMDMin_unitaryGroup_iff_det_ne_zero {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m 𝕜) :
    {A : Matrix n n 𝕜 |
      IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A}.Subsingleton ↔
      (Y * Xᴴ).det ≠ 0 := by
  obtain ⟨U, V, σ, hσ, hSVD⟩ := PaperLib.Matrix.exists_unitary_svd (Y * Xᴴ)
  constructor
  · intro hsub hdet
    have hdet_prod : ((U : Matrix n n 𝕜).det *
        (Matrix.diagonal (fun i ↦ (σ i : 𝕜))).det) * (V : Matrix n n 𝕜)ᴴ.det = 0 := by
      simpa [hSVD, Matrix.det_mul] using hdet
    have hUU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have hVV : (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.2
    have hUdet : (U : Matrix n n 𝕜).det ≠ 0 := by
      intro h0
      have h1 : ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)).det = 1 := by
        rw [hUU, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hVdet : (V : Matrix n n 𝕜)ᴴ.det ≠ 0 := by
      intro h0
      have h1 : ((V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ).det = 1 := by
        rw [hVV, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hDdet : (Matrix.diagonal (fun i ↦ (σ i : 𝕜))).det = 0 := by
      rcases mul_eq_zero.mp hdet_prod with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hUdet
      · exact absurd h2 hVdet
    rw [Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hDdet
    obtain ⟨i₀, _, hi₀⟩ := hDdet
    have hσ0 : σ i₀ = 0 := RCLike.ofReal_eq_zero.mp hi₀
    let S : Matrix n n 𝕜 := Matrix.diagonal (fun i ↦ if i = i₀ then (-1 : 𝕜) else 1)
    have hS : S ∈ Matrix.unitaryGroup n 𝕜 := by
      rw [Matrix.mem_unitaryGroup_iff']
      change Sᴴ * S = 1
      simp only [S, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      ext i
      by_cases hi : i = i₀ <;> simp [hi]
    let A₁ : Matrix n n 𝕜 := (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)ᴴ
    let A₂ : Matrix n n 𝕜 := (U : Matrix n n 𝕜) * S * (V : Matrix n n 𝕜)ᴴ
    have hVh : (V : Matrix n n 𝕜)ᴴ ∈ Matrix.unitaryGroup n 𝕜 := (star V).2
    have hA₂_mem : A₂ ∈ Matrix.unitaryGroup n 𝕜 :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ U.2 hS) hVh
    have hA₁_min : IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A₁ :=
      isPiDMDMin_unitaryGroup_of_svd U.2 V.2 hσ hSVD
    have hA₂_min : IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A₂ := by
      rw [isPiDMDMin_unitaryGroup_iff_re_trace_eq hA₂_mem]
      refine (PaperLib.Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff_of_svd hσ hSVD
        ⟨A₂, hA₂_mem⟩).mpr fun i hi ↦ ?_
      have hU' : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      have hV' : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp V.2
      have hconj : (U : Matrix n n 𝕜)ᴴ * A₂ * (V : Matrix n n 𝕜) = S := by
        calc
          (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) * S * (V : Matrix n n 𝕜)ᴴ) *
              (V : Matrix n n 𝕜)
            = ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) * S *
                ((V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)) := by
              simp only [Matrix.mul_assoc]
          _ = S := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
      have hne : i ≠ i₀ := by
        intro h
        subst h
        linarith
      change ((U : Matrix n n 𝕜)ᴴ * A₂ * (V : Matrix n n 𝕜)) i i = 1
      rw [hconj]
      simp [S, hne]
    have hEq : A₁ = A₂ := hsub hA₁_min hA₂_min
    have hU' : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hV' : (V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
    have h1S : (1 : Matrix n n 𝕜) = S := by
      calc
        (1 : Matrix n n 𝕜)
          = ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
              ((V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)) := by
            rw [hU', hV', Matrix.one_mul]
        _ = (U : Matrix n n 𝕜)ᴴ * A₁ * (V : Matrix n n 𝕜) := by
            simp only [A₁, Matrix.mul_assoc]
        _ = (U : Matrix n n 𝕜)ᴴ * A₂ * (V : Matrix n n 𝕜) := by rw [hEq]
        _ = ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) * S *
              ((V : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜)) := by
            simp only [A₂, Matrix.mul_assoc]
        _ = S := by rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
    have hEntry := congrFun (congrFun h1S i₀) i₀
    simp only [Matrix.one_apply_eq, S, Matrix.diagonal_apply_eq, ↓reduceIte] at hEntry
    have h2 : (2 : 𝕜) = 0 := by linear_combination hEntry
    exact two_ne_zero h2
  · intro hdet A hA B hB
    have h1 := eq_mul_conjTranspose_of_isPiDMDMin_unitaryGroup_of_det_ne_zero U.2 V.2 hσ hSVD
      hdet hA
    have h2 := eq_mul_conjTranspose_of_isPiDMDMin_unitaryGroup_of_det_ne_zero U.2 V.2 hσ hSVD
      hdet hB
    rw [h1, h2]

/-- Existence and uniqueness of the unitary Procrustes piDMD minimizer holds iff
`(Y * Xᴴ).det ≠ 0` (`procrustes.tex:43`). -/
theorem existsUnique_isPiDMDMin_unitaryGroup_iff_det_ne_zero {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m 𝕜) :
    (∃! A : Matrix n n 𝕜, IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A) ↔
      (Y * Xᴴ).det ≠ 0 := by
  rw [← subsingleton_isPiDMDMin_unitaryGroup_iff_det_ne_zero]
  constructor
  · rintro ⟨A, _, huniq⟩ B hB C hC
    rw [huniq B hB, huniq C hC]
  · intro hsub
    obtain ⟨A, hA⟩ := exists_isPiDMDMin_unitaryGroup X Y
    exact ⟨A, hA, fun B hB ↦ hsub hB hA⟩

/-! ### Real Orthogonal Procrustes piDMD Specialization (`procrustes.tex:29-43`) -/

/-- Connection to `Matrix.traceMaximizerSet` from `OrthogonalProcrustes`: an orthogonal matrix
`A ∈ Matrix.orthogonalGroup n ℝ` solves real orthogonal Procrustes piDMD iff
`Aᵀ ∈ Matrix.traceMaximizerSet (Y * Xᵀ)`. -/
theorem isPiDMDMin_orthogonalGroup_iff_mem_traceMaximizerSet {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m ℝ} {A : Matrix n n ℝ} (hA : A ∈ Matrix.orthogonalGroup n ℝ) :
    IsPiDMDMin (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) X Y A ↔
      Aᵀ ∈ Matrix.traceMaximizerSet (Y * Xᵀ) := by
  have hAT : Aᵀᵀ * Aᵀ = 1 := by
    simpa [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff n ℝ).mp hA
  have hnorm_eq : ‖Y - A * X‖ = ‖Yᵀ - Xᵀ * Aᵀ‖ := by
    have htr : (Y - A * X)ᴴ = Yᵀ - Xᵀ * Aᵀ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_mul]
    rw [← PaperLib.Matrix.frobenius_conjTranspose (Y - A * X), htr]
  have hYXT : Yᵀᵀ * Xᵀ = Y * Xᵀ := by simp
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup,
    isPiDMDMin_unitaryGroup_iff_norm_sq_eq ((mem_orthogonalGroup_iff_mem_unitaryGroup A).mp hA),
    hnorm_eq, ← Matrix.nuclearNorm_eq_schattenNorm_one,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    ← PaperLib.Matrix.frobenius_conjTranspose Y, ← PaperLib.Matrix.frobenius_conjTranspose X,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    add_comm (‖Xᵀ‖ ^ 2)]
  simpa [hYXT] using Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet Yᵀ Xᵀ hAT

/-- Real orthogonal SVD solution (`Eq:orthSol`): if `Y * Xᵀ = U * diagonal σ * Vᵀ` with
`U, V ∈ Matrix.orthogonalGroup n ℝ` and `σ ≥ 0`, then `U * Vᵀ` solves real orthogonal Procrustes
piDMD. -/
theorem isPiDMDMin_orthogonalGroup_of_svd {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m ℝ} {U V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hSVD : Y * Xᵀ = U * Matrix.diagonal σ * Vᵀ) :
    IsPiDMDMin (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) X Y (U * Vᵀ) := by
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup]
  exact isPiDMDMin_unitaryGroup_of_svd
    ((mem_orthogonalGroup_iff_mem_unitaryGroup U).mp hU)
    ((mem_orthogonalGroup_iff_mem_unitaryGroup V).mp hV)
    hσ (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD)

/-- Existence of a real orthogonal Procrustes piDMD minimizer for arbitrary real matrices `X, Y`. -/
theorem exists_isPiDMDMin_orthogonalGroup {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m ℝ) :
    ∃ A : Matrix n n ℝ, IsPiDMDMin (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) X Y A := by
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup]
  exact exists_isPiDMDMin_unitaryGroup X Y

/-- Uniqueness of the real orthogonal SVD solution when `(Y * Xᵀ).det ≠ 0`. -/
theorem eq_mul_transpose_of_isPiDMDMin_orthogonalGroup_of_det_ne_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m ℝ} {U V A : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hSVD : Y * Xᵀ = U * Matrix.diagonal σ * Vᵀ)
    (hdet : (Y * Xᵀ).det ≠ 0)
    (hmin : IsPiDMDMin (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) X Y A) :
    A = U * Vᵀ := by
  have hA : A ∈ Matrix.orthogonalGroup n ℝ := (isPiDMDMin_iff.mp hmin).1
  have hAT : Aᵀ ∈ Matrix.traceMaximizerSet (Y * Xᵀ) :=
    (isPiDMDMin_orthogonalGroup_iff_mem_traceMaximizerSet hA).mp hmin
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  have hV' : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  have hsing := Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hU' hV' hσ hSVD hdet
  rw [hsing, Set.mem_singleton_iff] at hAT
  have htr := congrArg Matrix.transpose hAT
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using htr

/-- Real orthogonal Procrustes uniqueness iff full rank: there is at most one real orthogonal
piDMD minimizer iff `(Y * Xᵀ).det ≠ 0`. -/
theorem subsingleton_isPiDMDMin_orthogonalGroup_iff_det_ne_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m ℝ) :
    {A : Matrix n n ℝ |
      IsPiDMDMin (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) X Y A}.Subsingleton ↔
      (Y * Xᵀ).det ≠ 0 := by
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    subsingleton_isPiDMDMin_unitaryGroup_iff_det_ne_zero X Y

/-- Existence and uniqueness of the real orthogonal Procrustes piDMD minimizer holds iff
`(Y * Xᵀ).det ≠ 0`. -/
theorem existsUnique_isPiDMDMin_orthogonalGroup_iff_det_ne_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] (X Y : Matrix n m ℝ) :
    (∃! A : Matrix n n ℝ, IsPiDMDMin (Matrix.orthogonalGroup n ℝ : Set (Matrix n n ℝ)) X Y A) ↔
      (Y * Xᵀ).det ≠ 0 := by
  rw [coe_orthogonalGroup_eq_coe_unitaryGroup]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    existsUnique_isPiDMDMin_unitaryGroup_iff_det_ne_zero X Y

/-! ### Unitary Total Least Squares Equivalence (Arun 1992, `conservative.tex:44-46`) -/

/-- Total least-squares perturbation cost for a candidate operator `A`: the infimum of
`‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2` over all perturbations satisfying `A * (X + ΔX) = Y + ΔY`. -/
noncomputable def tlsCost {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) : ℝ :=
  sInf {c : ℝ | ∃ ΔX ΔY : Matrix n m 𝕜, A * (X + ΔX) = Y + ΔY ∧ c = ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2}

/-- Definitional unfolding of `tlsCost`. -/
theorem tlsCost_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) :
    tlsCost X Y A =
      sInf {c : ℝ | ∃ ΔX ΔY : Matrix n m 𝕜, A * (X + ΔX) = Y + ΔY ∧ c = ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2} := by
  rfl

/-- `IsUnitaryTLSMin X Y A` states that `A` is unitary and minimizes the total least-squares
perturbation cost `tlsCost X Y B` over all unitary matrices `B`. -/
def IsUnitaryTLSMin {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) : Prop :=
  A ∈ Matrix.unitaryGroup n 𝕜 ∧ ∀ B ∈ Matrix.unitaryGroup n 𝕜, tlsCost X Y A ≤ tlsCost X Y B

/-- Definitional unfolding of `IsUnitaryTLSMin`. -/
theorem isUnitaryTLSMin_def {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) (A : Matrix n n 𝕜) :
    IsUnitaryTLSMin X Y A ↔
      A ∈ Matrix.unitaryGroup n 𝕜 ∧
        ∀ B ∈ Matrix.unitaryGroup n 𝕜, tlsCost X Y A ≤ tlsCost X Y B := by
  rfl

/-- Characterization of `IsUnitaryTLSMin`. -/
@[simp]
theorem isUnitaryTLSMin_iff {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} :
    IsUnitaryTLSMin X Y A ↔
      A ∈ Matrix.unitaryGroup n 𝕜 ∧
        ∀ B ∈ Matrix.unitaryGroup n 𝕜, tlsCost X Y A ≤ tlsCost X Y B := by
  rfl

/-- **Unitary TLS lower bound (Arun 1992)**: for any unitary `A` and any perturbations `ΔX, ΔY`
satisfying `A * (X + ΔX) = Y + ΔY`, `(1 / 2) * ‖Y - A * X‖ ^ 2 ≤ ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2`. -/
theorem half_frobenius_norm_sq_le_tls_perturbations {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y ΔX ΔY : Matrix n m 𝕜} {A : Matrix n n 𝕜}
    (hA : A ∈ Matrix.unitaryGroup n 𝕜) (hEq : A * (X + ΔX) = Y + ΔY) :
    (1 / 2 : ℝ) * ‖Y - A * X‖ ^ 2 ≤ ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2 := by
  have hres : A * ΔX - ΔY = Y - A * X := by
    rw [Matrix.mul_add] at hEq
    refine eq_sub_of_add_eq ?_
    rw [sub_add_eq_add_sub, add_comm (A * ΔX) (A * X), hEq, add_sub_cancel_right]
  have hpara : ‖A * ΔX + ΔY‖ ^ 2 + ‖A * ΔX - ΔY‖ ^ 2 = 2 * ‖A * ΔX‖ ^ 2 + 2 * ‖ΔY‖ ^ 2 := by
    rw [frobenius_norm_sq_add, frobenius_norm_sq_sub]
    ring
  rw [hres, frobenius_norm_sq_mul_unitary_left hA] at hpara
  nlinarith [sq_nonneg ‖A * ΔX + ΔY‖]

/-- The explicit optimal unitary TLS perturbations
`ΔX = -(1 / 2) • (Aᴴ * (A * X - Y))` and `ΔY = (1 / 2) • (A * X - Y)` satisfy the exact
perturbed dynamics `A * (X + ΔX) = Y + ΔY`. -/
theorem tls_optimal_perturbations_constraint {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n]
    (X Y : Matrix n m 𝕜) {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜) :
    A * (X + -(1 / 2 : 𝕜) • (Aᴴ * (A * X - Y))) = Y + (1 / 2 : 𝕜) • (A * X - Y) := by
  have hAAh : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hAAh, Matrix.one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The explicit optimal unitary TLS perturbations attain cost `(1 / 2) * ‖Y - A * X‖ ^ 2`. -/
theorem tls_optimal_perturbations_cost {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜) :
    ‖-(1 / 2 : 𝕜) • (Aᴴ * (A * X - Y))‖ ^ 2 + ‖(1 / 2 : 𝕜) • (A * X - Y)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖Y - A * X‖ ^ 2 := by
  have hAh : Aᴴ ∈ Matrix.unitaryGroup n 𝕜 := (star (⟨A, hA⟩ : Matrix.unitaryGroup n 𝕜)).2
  rw [norm_smul, norm_neg, norm_smul, frobenius_norm_mul_unitary_left hAh,
    frobenius_sub_left_eq_rev Y (A * X)]
  have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by
    rw [one_div, norm_inv, RCLike.norm_ofNat]
    norm_num
  rw [hhalf]
  ring

/-- For any unitary matrix `A`, the perturbation cost set has least element
`(1 / 2) * ‖Y - A * X‖ ^ 2`. -/
theorem isLeast_tls_perturbations_of_mem_unitaryGroup {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜) :
    IsLeast
      {c : ℝ | ∃ ΔX ΔY : Matrix n m 𝕜, A * (X + ΔX) = Y + ΔY ∧ c = ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2}
      ((1 / 2 : ℝ) * ‖Y - A * X‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · exact ⟨-(1 / 2 : 𝕜) • (Aᴴ * (A * X - Y)), (1 / 2 : 𝕜) • (A * X - Y),
      tls_optimal_perturbations_constraint X Y hA,
      (tls_optimal_perturbations_cost X Y hA).symm⟩
  · rintro c ⟨ΔX, ΔY, hEq, rfl⟩
    exact half_frobenius_norm_sq_le_tls_perturbations hA hEq

/-- Closed-form unitary TLS cost: for `A ∈ Matrix.unitaryGroup n 𝕜`,
`tlsCost X Y A = (1 / 2) * ‖Y - A * X‖ ^ 2`. -/
theorem tlsCost_eq_half_frobenius_norm_sq {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    (X Y : Matrix n m 𝕜) {A : Matrix n n 𝕜} (hA : A ∈ Matrix.unitaryGroup n 𝕜) :
    tlsCost X Y A = (1 / 2 : ℝ) * ‖Y - A * X‖ ^ 2 := by
  rw [tlsCost_def]
  exact (isLeast_tls_perturbations_of_mem_unitaryGroup X Y hA).csInf_eq

/-- **Unitary Total Least Squares equivalence (Arun 1992, `conservative.tex:44-46`)**:
a matrix `A` solves unitary total least squares iff `A` solves unitary Procrustes piDMD. -/
theorem isUnitaryTLSMin_iff_isPiDMDMin {𝕜 n m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m]
    {X Y : Matrix n m 𝕜} {A : Matrix n n 𝕜} :
    IsUnitaryTLSMin X Y A ↔
      IsPiDMDMin (Matrix.unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) X Y A := by
  rw [isUnitaryTLSMin_iff, isPiDMDMin_iff]
  refine and_congr_right fun hA ↦ forall₂_congr fun B hB ↦ ?_
  rw [tlsCost_eq_half_frobenius_norm_sq X Y hA, tlsCost_eq_half_frobenius_norm_sq X Y hB]
  constructor <;> intro h
  · nlinarith [norm_nonneg (Y - A * X), norm_nonneg (Y - B * X)]
  · nlinarith [norm_nonneg (Y - A * X), norm_nonneg (Y - B * X)]

/-! ### Non-Vacuity Witness (`2 × 2` Real Rotation) -/

/-- Concrete `2 × 2` real rotation non-vacuity witness: `X = 1`, `Y = R * diagonal ![2, 3]` with
`R = !![0, -1; 1, 0]` has full-rank `(Y * Xᵀ).det = 6 ≠ 0`, unique orthogonal Procrustes piDMD
minimizer `A = R` (with nonzero residual), and attained unitary TLS cost `5 / 2`. -/
theorem exists_orthogonal_piDMD_and_tls_witness :
    ∃ (X Y A : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 1 ∧ Y - A * X ≠ 0 ∧ (Y * Xᵀ).det ≠ 0 ∧
      A ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      IsPiDMDMin (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) X Y A ∧
      (∀ B, IsPiDMDMin (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) X Y B →
        B = A) ∧
      IsUnitaryTLSMin X Y A ∧
      ∃ ΔX ΔY : Matrix (Fin 2) (Fin 2) ℝ,
        A * (X + ΔX) = Y + ΔY ∧
        ‖ΔX‖ ^ 2 + ‖ΔY‖ ^ 2 = tlsCost X Y A ∧
        tlsCost X Y A = 5 / 2 := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let σ : Fin 2 → ℝ := ![2, 3]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := R * Matrix.diagonal σ
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_unit : R ∈ Matrix.unitaryGroup (Fin 2) ℝ :=
    (mem_orthogonalGroup_iff_mem_unitaryGroup R).mp hR_orth
  have h1_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    Submonoid.one_mem _
  have hσ : ∀ i : Fin 2, 0 ≤ σ i := by
    intro i
    fin_cases i <;> norm_num [σ]
  have hSVD : Y * Xᵀ = R * Matrix.diagonal σ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    simp [X, Y]
  have hdet : (Y * Xᵀ).det ≠ 0 := by
    have hRdet : R.det = 1 := by
      simp [R, Matrix.det_fin_two]
    have hDdet : (Matrix.diagonal σ).det = 6 := by
      simp [σ, Matrix.det_diagonal, Fin.prod_univ_two]
      norm_num
    rw [hSVD, Matrix.transpose_one, Matrix.mul_one, Matrix.det_mul, hRdet, hDdet]
    norm_num
  have hmin : IsPiDMDMin (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ))
      X Y R := by
    simpa [Matrix.transpose_one, Matrix.mul_one] using
      isPiDMDMin_orthogonalGroup_of_svd hR_orth h1_orth hσ hSVD
  have huniq : ∀ B, IsPiDMDMin (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ))
      X Y B → B = R := by
    intro B hB
    simpa [Matrix.transpose_one, Matrix.mul_one] using
      eq_mul_transpose_of_isPiDMDMin_orthogonalGroup_of_det_ne_zero hR_orth h1_orth hσ hSVD
        hdet hB
  have hTLS : IsUnitaryTLSMin X Y R := by
    rw [isUnitaryTLSMin_iff_isPiDMDMin, ← coe_orthogonalGroup_eq_coe_unitaryGroup]
    exact hmin
  have hres_sq : ‖Y - R * X‖ ^ 2 = 5 := by
    have hsub : Y - R * X = R * Matrix.diagonal (![1, 2] : Fin 2 → ℝ) := by
      have hdiag : Matrix.diagonal σ - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal (![1, 2] : Fin 2 → ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [σ] <;> norm_num
      change R * Matrix.diagonal σ - R * 1 = R * Matrix.diagonal (![1, 2] : Fin 2 → ℝ)
      rw [← Matrix.mul_sub, hdiag]
    rw [hsub, frobenius_norm_sq_mul_unitary_left hR_unit, frobenius_norm_sq_eq_sum]
    simp [Fin.sum_univ_two, Matrix.diagonal_apply]
    norm_num
  have hcost : tlsCost X Y R = 5 / 2 := by
    rw [tlsCost_eq_half_frobenius_norm_sq X Y hR_unit, hres_sq]
    norm_num
  refine ⟨X, Y, R, ?_, ?_, hdet, hR_orth, hmin, huniq, hTLS,
    -(1 / 2 : ℝ) • (Rᴴ * (R * X - Y)), (1 / 2 : ℝ) • (R * X - Y),
    tls_optimal_perturbations_constraint X Y hR_unit, ?_, hcost⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [R] at h00
  · intro h
    rw [h, norm_zero] at hres_sq
    norm_num at hres_sq
  · rw [tls_optimal_perturbations_cost X Y hR_unit, tlsCost_eq_half_frobenius_norm_sq X Y hR_unit]

end

end Papers.arxiv_2112_04307
