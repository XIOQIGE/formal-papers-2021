module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "Inner functions of matrix
   argument and conjugacy classes in unitary groups", arXiv:2109.09168,
   https://arxiv.org/abs/2109.09168, DOI: https://doi.org/10.4213/sm9673. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Submodule.Relation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Linear Relations, the Isotropic Category, and Krein–Shmul'yan Maps

This module formalizes Subsections 2.4, 2.5, and 2.6 of Yury A. Neretin, *Inner functions of matrix
argument and conjugacy classes in unitary groups* (`arXiv:2109.09168v1`), developing subspace
application of linear relations, the unitary parameterization and star product of isotropic
morphisms, and the regularity, contraction, and composition theory of Krein–Shmul'yan maps. All
declarations live inside `namespace Papers.arxiv_2109_09168`.

## Main declarations

* `relApply`, `relApply_relComp`, `punitRel`, `punitRel_relComp`.
* `indefQuadVal`, `IsIsotropicMorphism`, `isotropicGraphRel`,
  `isIsotropicMorphism_isotropicGraphRel_iff`, `isotropicMorphismEquivUnitary`.
* `isotropicStar`, `relComp_isotropicGraphRel_eq`, `isotropicStar_mem_unitaryGroup`.
* `kreinShmulyan`, `kreinShmulyan_eq_alt`, `colGraphSubspace`,
  `relApply_isotropicGraphRel_colGraphSubspace`, `kreinShmulyan_mem_unitaryGroup`.
* `kreinShmulyan_ball_mem_closedBall`, `continuousOn_kreinShmulyan_ball`,
  `differentiableOn_kreinShmulyan_ball`, `continuousOn_kreinShmulyan_closedBall`,
  `kreinShmulyan_closedBall_of_norm_toBlocks₂₂_lt_one`, `norm_kreinShmulyan_lt_one`.
* `kreinShmulyanErratumZeta`, `kreinShmulyanErratumBallInput`,
  `kreinShmulyanErratumUnitaryInput`, `kreinShmulyan_literalEq23_ball_counterexample`,
  `kreinShmulyan_literalEq23_unitary_counterexample`.
* `det_one_sub_toBlocks₂₂_mul_kreinShmulyan_ne_zero`, `kreinShmulyan_kreinShmulyan`.

## Source correspondence

* Subsection 2.4: `Submodule.relComp`, `Submodule.relDom`, `Submodule.relRange`, `Submodule.relKer`,
  `Submodule.relIndet`, `relApply`, `punitRel`, `relApply_relComp`, `punitRel_relComp`.
* Subsection 2.5: `indefQuadVal`,
  `IsIsotropicMorphism`, `isotropicGraphRel`, `isotropicMorphismEquivUnitary`,
  `isIsotropicMorphism_isotropicGraphRel_iff`, `isotropicStar`, `relComp_isotropicGraphRel_eq`,
  `isotropicStar_mem_unitaryGroup`.
* Subsection 2.6:
  `kreinShmulyan`, `kreinShmulyan_eq_alt`, `kreinShmulyan_mem_unitaryGroup`,
  `relApply_isotropicGraphRel_colGraphSubspace`, `kreinShmulyan_ball_mem_closedBall`,
  `continuousOn_kreinShmulyan_ball`, `differentiableOn_kreinShmulyan_ball`,
  `kreinShmulyan_closedBall_of_norm_toBlocks₂₂_lt_one`, `norm_kreinShmulyan_lt_one`,
  `det_one_sub_toBlocks₂₂_mul_kreinShmulyan_ne_zero`, `kreinShmulyan_kreinShmulyan`.

## Formalization Notes

* **Subsection 2.6, Equation (2.3) (`\label{eq:kr-sh}`, line 998 of `main.tex`)**: Equation (2.3)
  prints `σ[ζ; u] = a + b u (1_m - u d)⁻¹ c`, whereas eliminating `v_-` from the graph equations
  gives `σ[ζ; u] = a + b u (1_m - d u)⁻¹ c = a + b (1_m - u d)⁻¹ u c` (cf. Eq. (2.5), line 1065).
  When `u` and `d` do not commute, `a + b u (1_m - u d)⁻¹ c` need not preserve contractions or
  unitaries: for `kreinShmulyanErratumZeta`, `kreinShmulyan_literalEq23_ball_counterexample` gives
  `‖u₀‖ < 1`, `(1 - u₀ d).det ≠ 0`, `‖a + b u₀ (1 - u₀ d)⁻¹ c‖ = 12 / 5 > 1`, and
  `kreinShmulyan_literalEq23_unitary_counterexample` gives `u₁ ∈ U(2)`, `(1 - u₁ d).det ≠ 0`,
  `a + b u₁ (1 - u₁ d)⁻¹ c ∉ U(1)`.
-/

public section

namespace Papers.arxiv_2109_09168

section Semiring
variable {R V W U : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]

/-- Application of a linear relation `Y : Submodule R (V × W)` to `H : Submodule R V`. -/
def relApply (Y : Submodule R (V × W)) (H : Submodule R V) : Submodule R W where
  carrier := {w : W | ∃ v ∈ H, (v, w) ∈ Y}
  zero_mem' := ⟨0, H.zero_mem, Y.zero_mem⟩
  add_mem' := fun ⟨v₁, hv₁, hy₁⟩ ⟨v₂, hv₂, hy₂⟩ ↦ ⟨v₁ + v₂, H.add_mem hv₁ hv₂, Y.add_mem hy₁ hy₂⟩
  smul_mem' c := fun ⟨v, hv, hy⟩ ↦ ⟨c • v, H.smul_mem c hv, Y.smul_mem c hy⟩

/-- Projection-slice characterization of `relApply`. -/
theorem relApply_def (Y : Submodule R (V × W)) (H : Submodule R V) :
    relApply Y H = (Y ⊓ H.comap (LinearMap.fst R V W)).map (LinearMap.snd R V W) := by
  ext w; simp [relApply, and_comm]
@[simp, grind =] theorem mem_relApply {Y : Submodule R (V × W)} {H : Submodule R V} {w : W} :
    w ∈ relApply Y H ↔ ∃ v ∈ H, (v, w) ∈ Y := Iff.rfl
/-- Subspace application of linear relations is monotone in both arguments. -/
@[gcongr] theorem relApply_mono {Y₁ Y₂ : Submodule R (V × W)} {H₁ H₂ : Submodule R V}
    (hY : Y₁ ≤ Y₂) (hH : H₁ ≤ H₂) : relApply Y₁ H₁ ≤ relApply Y₂ H₂ :=
  fun _ ⟨v, hv, hy⟩ ↦ ⟨v, hH hv, hY hy⟩
@[simp] theorem relApply_bot (Y : Submodule R (V × W)) : relApply Y ⊥ = Y.relIndet := by ext; simp
@[simp] theorem relApply_top (Y : Submodule R (V × W)) : relApply Y ⊤ = Y.relRange := by ext; simp

/-- Applying `Y.relComp Z` to `H` agrees with iterated application `relApply Z (relApply Y H)`. -/
theorem relApply_relComp (Y : Submodule R (V × W)) (Z : Submodule R (W × U)) (H : Submodule R V) :
    relApply (Y.relComp Z) H = relApply Z (relApply Y H) := by
  ext u; simp only [mem_relApply, Submodule.mem_relComp]
  exact ⟨fun ⟨v, hv, w, hvw, hwu⟩ ↦ ⟨w, ⟨v, hv, hvw⟩, hwu⟩,
    fun ⟨w, ⟨v, hv, hvw⟩, hwu⟩ ↦ ⟨v, hv, w, hvw, hwu⟩⟩

/-- Embedding of `H : Submodule R V` as the linear relation `{0} × H` in `PUnit × V`. -/
def punitRel (H : Submodule R V) : Submodule R (PUnit × V) := H.comap (LinearMap.snd R PUnit V)
/-- Explicit definition of `punitRel` as preimage under `LinearMap.snd`. -/
theorem punitRel_def (H : Submodule R V) :
    punitRel H = H.comap (LinearMap.snd R PUnit V) := by rfl
@[simp, grind =] theorem mem_punitRel {H : Submodule R V} {x : PUnit × V} :
    x ∈ punitRel H ↔ x.2 ∈ H := Iff.rfl
@[simp] theorem punitRel_relComp (H : Submodule R V) (Y : Submodule R (V × W)) :
    (punitRel H).relComp Y = punitRel (relApply Y H) := by ext ⟨_, w⟩; simp
/-- The range of `(punitRel H).relComp Y` coincides with `relApply Y H`. -/
theorem relRange_punitRel_relComp (H : Submodule R V) (Y : Submodule R (V × W)) :
    ((punitRel H).relComp Y).relRange = relApply Y H := by ext w; simp
end Semiring

open Matrix
open scoped Matrix.Norms.L2Operator

section L2Helpers
private lemma sum_norm_sq_eq_norm_sq_toLp {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ∑ i : ι, ‖v i‖ ^ 2 = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
private lemma sum_norm_sq_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) (v : β → ℂ) : ∑ i : α, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : β, ‖v j‖ ^ 2 := by
  let x : EuclideanSpace ℂ β := WithLp.toLp 2 v
  have hsq : ‖(EuclideanSpace.equiv α ℂ).symm (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (A.l2_opNorm_mulVec x)
  rw [mul_pow, ← sum_norm_sq_eq_norm_sq_toLp v] at hsq
  simpa [EuclideanSpace.norm_sq_eq, x] using hsq
private lemma l2_opNorm_le_of_sum_norm_sq_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : β → ℂ, ∑ i : α, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ j : β, ‖v j‖ ^ 2) : ‖A‖ ≤ C := by
  rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hsq := h x.ofLp
  rw [sum_norm_sq_eq_norm_sq_toLp (A *ᵥ x.ofLp), sum_norm_sq_eq_norm_sq_toLp x.ofLp, ← mul_pow]
    at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq
private lemma mem_unitaryGroup_iff_sum_norm_sq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} :
    U ∈ Matrix.unitaryGroup ι ℂ ↔ ∀ v : ι → ℂ, ∑ i : ι, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U
  have hnorm : (∀ x : EuclideanSpace ℂ ι, ‖T x‖ = ‖x‖) ↔
      ∀ v : ι → ℂ, ∑ i : ι, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
    refine ⟨fun hx v ↦ ?_, fun hv x ↦ ?_⟩
    · have hv := congrArg (· ^ 2) (hx (WithLp.toLp 2 v)); rw [toEuclideanCLM_toLp] at hv
      rwa [sum_norm_sq_eq_norm_sq_toLp, sum_norm_sq_eq_norm_sq_toLp]
    · have hx := hv x.ofLp; rw [sum_norm_sq_eq_norm_sq_toLp, sum_norm_sq_eq_norm_sq_toLp] at hx
      exact (sq_eq_sq₀ (norm_nonneg (T x)) (norm_nonneg x)).mp hx
  rw [← hnorm, ContinuousLinearMap.norm_map_iff_adjoint_comp_self]
  have hadj : ContinuousLinearMap.adjoint T ∘L T =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Uᴴ * U) := by
    change star T * T = _; dsimp only [T]
    rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul]
  rw [hadj]; refine ⟨fun hU ↦ ?_, fun hT ↦ ?_⟩
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU; rw [hU.1, map_one]
  · have h1 : Uᴴ * U = 1 := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective <| by
      rw [map_one]; exact hT
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]; exact ⟨h1, mul_eq_one_comm.mp h1⟩

private lemma l2_opNorm_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 :=
  l2_opNorm_le_of_sum_norm_sq_le zero_le_one fun v ↦ by
    rw [one_pow, one_mul, (mem_unitaryGroup_iff_sum_norm_sq_mulVec.mp hU) v]
private lemma mulVec_sum_elim {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (M : Matrix (α ⊕ β) (γ ⊕ δ) ℂ) (v₁ : γ → ℂ) (v₂ : δ → ℂ) :
    M *ᵥ Sum.elim v₁ v₂ = Sum.elim (M.toBlocks₁₁ *ᵥ v₁ + M.toBlocks₁₂ *ᵥ v₂)
      (M.toBlocks₂₁ *ᵥ v₁ + M.toBlocks₂₂ *ᵥ v₂) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  rw [fromBlocks_mulVec]; rfl
private lemma sum_norm_sq_toBlocks_inl {n m : ℕ}
    (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) (v : Fin n → ℂ) :
    ∑ i : Fin n, ‖(M.toBlocks₁₁ *ᵥ v) i‖ ^ 2 + ∑ j : Fin m, ‖(M.toBlocks₂₁ *ᵥ v) j‖ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have h := sum_norm_sq_mulVec_le M (Sum.elim v 0)
  rw [mulVec_sum_elim, Fintype.sum_sum_type, Fintype.sum_sum_type] at h; simpa using h
private lemma sum_norm_sq_toBlocks_inr {n m : ℕ}
    (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) (v : Fin m → ℂ) :
    ∑ i : Fin n, ‖(M.toBlocks₁₂ *ᵥ v) i‖ ^ 2 + ∑ j : Fin m, ‖(M.toBlocks₂₂ *ᵥ v) j‖ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ j : Fin m, ‖v j‖ ^ 2 := by
  have h := sum_norm_sq_mulVec_le M (Sum.elim 0 v)
  rw [mulVec_sum_elim, Fintype.sum_sum_type, Fintype.sum_sum_type] at h; simpa using h

section BlockNorms
variable {n m : ℕ} {ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
/-- For `ζ ∈ U(n + m)`, the `(1, 1)` block has Euclidean operator norm at most `1`. -/
theorem norm_toBlocks₁₁_le_one (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    ‖ζ.toBlocks₁₁‖ ≤ 1 :=
  (l2_opNorm_le_of_sum_norm_sq_le (norm_nonneg ζ) fun v ↦ by
    linarith [sum_norm_sq_toBlocks_inl ζ v, Finset.sum_nonneg (s := .univ)
      fun j : Fin m ↦ fun _ ↦ sq_nonneg ‖(ζ.toBlocks₂₁ *ᵥ v) j‖]).trans
    (l2_opNorm_le_one_of_mem_unitaryGroup hζ)
/-- For `ζ ∈ U(n + m)`, the `(1, 2)` block has Euclidean operator norm at most `1`. -/
theorem norm_toBlocks₁₂_le_one (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    ‖ζ.toBlocks₁₂‖ ≤ 1 :=
  (l2_opNorm_le_of_sum_norm_sq_le (norm_nonneg ζ) fun v ↦ by
    linarith [sum_norm_sq_toBlocks_inr ζ v, Finset.sum_nonneg (s := .univ)
      fun j : Fin m ↦ fun _ ↦ sq_nonneg ‖(ζ.toBlocks₂₂ *ᵥ v) j‖]).trans
    (l2_opNorm_le_one_of_mem_unitaryGroup hζ)
/-- For `ζ ∈ U(n + m)`, the `(2, 1)` block has Euclidean operator norm at most `1`. -/
theorem norm_toBlocks₂₁_le_one (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    ‖ζ.toBlocks₂₁‖ ≤ 1 :=
  (l2_opNorm_le_of_sum_norm_sq_le (norm_nonneg ζ) fun v ↦ by
    linarith [sum_norm_sq_toBlocks_inl ζ v, Finset.sum_nonneg (s := .univ)
      fun i : Fin n ↦ fun _ ↦ sq_nonneg ‖(ζ.toBlocks₁₁ *ᵥ v) i‖]).trans
    (l2_opNorm_le_one_of_mem_unitaryGroup hζ)
/-- For `ζ ∈ U(n + m)`, the `(2, 2)` block has Euclidean operator norm at most `1`. -/
theorem norm_toBlocks₂₂_le_one (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    ‖ζ.toBlocks₂₂‖ ≤ 1 :=
  (l2_opNorm_le_of_sum_norm_sq_le (norm_nonneg ζ) fun v ↦ by
    linarith [sum_norm_sq_toBlocks_inr ζ v, Finset.sum_nonneg (s := .univ)
      fun i : Fin n ↦ fun _ ↦ sq_nonneg ‖(ζ.toBlocks₁₂ *ᵥ v) i‖]).trans
    (l2_opNorm_le_one_of_mem_unitaryGroup hζ)
end BlockNorms

private lemma isUnit_det_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.det ≠ 0) : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
private lemma isUnit_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.det ≠ 0) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_det_of_det_ne_zero hM)
private lemma det_one_sub_ne_zero_of_norm_lt_one {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : ‖M‖ < 1) : (1 - M).det ≠ 0 := by
  have : CompleteSpace (Matrix (Fin m) (Fin m) ℂ) := FiniteDimensional.completeSpace ℂ _
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_of_norm_lt_one hM))
private lemma mul_one_sub_mul_inv_comm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (B : Matrix β α ℂ)
    (hBA : (1 - B * A).det ≠ 0) : A * (1 - B * A)⁻¹ = (1 - A * B)⁻¹ * A := by
  have hAB : (1 - A * B).det ≠ 0 := by rwa [det_one_sub_mul_comm]
  have hcomm : (1 - A * B) * A = A * (1 - B * A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  calc
    A * (1 - B * A)⁻¹ = (1 - A * B)⁻¹ * ((1 - A * B) * A) * (1 - B * A)⁻¹ := by
      rw [← Matrix.mul_assoc _ (1 - A * B) A,
        Matrix.nonsing_inv_mul _ (isUnit_det_of_det_ne_zero hAB), Matrix.one_mul]
    _ = (1 - A * B)⁻¹ * A * ((1 - B * A) * (1 - B * A)⁻¹) := by
      rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (1 - A * B)⁻¹ * A := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_det_ne_zero hBA), Matrix.mul_one]
private lemma one_add_one_sub_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : (1 - M).det ≠ 0) : 1 + (1 - M)⁻¹ * M = (1 - M)⁻¹ := by
  calc
    1 + (1 - M)⁻¹ * M = (1 - M)⁻¹ * (1 - M) + (1 - M)⁻¹ * M := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_det_of_det_ne_zero hM)]
    _ = (1 - M)⁻¹ := by rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
private lemma det_ne_zero_and_inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (h : M * N = 1) : M.det ≠ 0 ∧ M⁻¹ = N := by
  have hdet : M.det ≠ 0 := fun h0 ↦ (zero_ne_one' ℂ) (by simpa [det_mul, h0] using congrArg det h)
  exact ⟨hdet, by rw [← Matrix.mul_one M⁻¹, ← h, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_of_det_ne_zero hdet), Matrix.one_mul]⟩
private lemma vec_eq_zero_of_sum_norm_sq_eq_zero {k : ℕ} {v : Fin k → ℂ}
    (hv : ∑ i : Fin k, ‖v i‖ ^ 2 = 0) : v = 0 :=
  funext fun i ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv i (Finset.mem_univ i)
end L2Helpers

section IsotropicCategory
variable {n m k : ℕ}

/-- Indefinite Hermitian quadratic value `-(∑ i, ‖v_- i‖ ^ 2) + (∑ i, ‖v_+ i‖ ^ 2)` on `V^{2n}`. -/
noncomputable def indefQuadVal (n : ℕ) (v : (Fin n → ℂ) × (Fin n → ℂ)) : ℝ :=
  -(∑ i : Fin n, ‖v.1 i‖ ^ 2) + ∑ i : Fin n, ‖v.2 i‖ ^ 2
/-- Explicit formula for `indefQuadVal`. -/
theorem indefQuadVal_def (n : ℕ) (v : (Fin n → ℂ) × (Fin n → ℂ)) :
    indefQuadVal n v = -(∑ i : Fin n, ‖v.1 i‖ ^ 2) + ∑ i : Fin n, ‖v.2 i‖ ^ 2 := by rfl
@[simp, grind =] theorem indefQuadVal_mk (n : ℕ) (v_minus v_plus : Fin n → ℂ) :
    indefQuadVal n (v_minus, v_plus) =
      -(∑ i : Fin n, ‖v_minus i‖ ^ 2) + ∑ i : Fin n, ‖v_plus i‖ ^ 2 := by rfl
@[simp] theorem indefQuadVal_zero (n : ℕ) : indefQuadVal n 0 = 0 := by simp [indefQuadVal]

/-- A linear relation `Y ≤ V^{2k} × V^{2m}` is a morphism in the isotropic category if it preserves
`indefQuadVal` and has maximal dimension `m + k`. -/
def IsIsotropicMorphism (k m : ℕ)
    (Y : Submodule ℂ (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ)))) : Prop :=
  (∀ p ∈ Y, indefQuadVal k p.1 = indefQuadVal m p.2) ∧ Module.finrank ℂ Y = m + k
/-- Explicit definition of `IsIsotropicMorphism`. -/
theorem isIsotropicMorphism_def (k m : ℕ)
    (Y : Submodule ℂ (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ)))) :
    IsIsotropicMorphism k m Y ↔
      (∀ p ∈ Y, indefQuadVal k p.1 = indefQuadVal m p.2) ∧ Module.finrank ℂ Y = m + k := Iff.rfl
@[simp, grind =] theorem isIsotropicMorphism_iff
    {Y : Submodule ℂ (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ)))} :
    IsIsotropicMorphism k m Y ↔
      (∀ p ∈ Y, indefQuadVal k p.1 = indefQuadVal m p.2) ∧ Module.finrank ℂ Y = m + k := Iff.rfl

private def isotropicCoordEquiv (k m : ℕ) :
    (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ))) ≃ₗ[ℂ]
      ((Fin m ⊕ Fin k → ℂ) × (Fin m ⊕ Fin k → ℂ)) where
  toFun p := (Sum.elim p.2.1 p.1.2, Sum.elim p.2.2 p.1.1)
  invFun q := ((q.2 ∘ Sum.inr, q.1 ∘ Sum.inr), (q.1 ∘ Sum.inl, q.2 ∘ Sum.inl))
  map_add' _ _ := by ext (i | j) <;> rfl
  map_smul' _ _ := by ext (i | j) <;> rfl
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ by ext (i | j) <;> rfl

/-- Rearranged graph relation in `V^{2k} × V^{2m}` of `υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ`
viewed as an operator `V_-^m ⊕ V_+^k → V_+^m ⊕ V_-^k`. -/
def isotropicGraphRel (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) :
    Submodule ℂ (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ))) where
  carrier := {p | p.2.2 = υ.toBlocks₁₁ *ᵥ p.2.1 + υ.toBlocks₁₂ *ᵥ p.1.2 ∧
    p.1.1 = υ.toBlocks₂₁ *ᵥ p.2.1 + υ.toBlocks₂₂ *ᵥ p.1.2}
  zero_mem' := by simp
  add_mem' := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦
    ⟨by simp only [Prod.snd_add, Prod.fst_add, mulVec_add, h₁, h₃]; abel,
      by simp only [Prod.fst_add, Prod.snd_add, mulVec_add, h₂, h₄]; abel⟩
  smul_mem' c := fun ⟨h₁, h₂⟩ ↦
    ⟨by simp only [Prod.smul_snd, Prod.smul_fst, mulVec_smul, smul_add, h₁],
      by simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add, h₂]⟩
/-- Explicit block-equation characterization of `isotropicGraphRel`. -/
theorem isotropicGraphRel_def (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) :
    (isotropicGraphRel υ : Set (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ)))) =
      {p | p.2.2 = υ.toBlocks₁₁ *ᵥ p.2.1 + υ.toBlocks₁₂ *ᵥ p.1.2 ∧
        p.1.1 = υ.toBlocks₂₁ *ᵥ p.2.1 + υ.toBlocks₂₂ *ᵥ p.1.2} := by rfl
@[simp, grind =] theorem mem_isotropicGraphRel {υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ}
    {p : ((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ))} :
    p ∈ isotropicGraphRel υ ↔ p.2.2 = υ.toBlocks₁₁ *ᵥ p.2.1 + υ.toBlocks₁₂ *ᵥ p.1.2 ∧
      p.1.1 = υ.toBlocks₂₁ *ᵥ p.2.1 + υ.toBlocks₂₂ *ᵥ p.1.2 := Iff.rfl
/-- Membership in `isotropicGraphRel υ` as `Sum.elim v_+ x_- = υ *ᵥ Sum.elim v_- x_+`. -/
theorem mem_isotropicGraphRel_iff_mulVec {υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ}
    {x_minus x_plus : Fin k → ℂ} {v_minus v_plus : Fin m → ℂ} :
    ((x_minus, x_plus), (v_minus, v_plus)) ∈ isotropicGraphRel υ ↔
      Sum.elim v_plus x_minus = υ *ᵥ Sum.elim v_minus x_plus := by
  rw [mulVec_sum_elim, mem_isotropicGraphRel]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ by ext (i | j) <;> [exact congrFun h₁ i; exact congrFun h₂ j],
    fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩⟩

private lemma isotropicGraphRel_eq_comap_graph (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) :
    isotropicGraphRel υ = (Matrix.toLin' υ).graph.comap (isotropicCoordEquiv k m).toLinearMap := by
  ext ⟨⟨x_minus, x_plus⟩, ⟨v_minus, v_plus⟩⟩
  rw [mem_isotropicGraphRel_iff_mulVec, Submodule.mem_comap, LinearMap.mem_graph_iff]
  simp only [isotropicCoordEquiv, LinearMap.coe_mk, AddHom.coe_mk, toLin'_apply]
@[simp] theorem finrank_isotropicGraphRel (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) :
    Module.finrank ℂ (isotropicGraphRel υ) = m + k := by
  have heq : isotropicGraphRel υ =
      (Matrix.toLin' υ).graph.map (isotropicCoordEquiv k m).symm.toLinearMap := by
    rw [isotropicGraphRel_eq_comap_graph]; ext p; simp
  rw [heq, LinearEquiv.finrank_map_eq]
  let f : (Fin m ⊕ Fin k → ℂ) →ₗ[ℂ] (Matrix.toLin' υ).graph :=
    ((LinearMap.id : (Fin m ⊕ Fin k → ℂ) →ₗ[ℂ] _).prod (Matrix.toLin' υ)).codRestrict
      (Matrix.toLin' υ).graph fun _ ↦ (LinearMap.mem_graph_iff _ _).mpr rfl
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ congrArg (fun z : (Matrix.toLin' υ).graph ↦ z.1.1) h, fun ⟨⟨w₁, _⟩, hw⟩ ↦
      ⟨w₁, Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff (Matrix.toLin' υ) _).mp hw).symm)⟩⟩
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
/-- `isotropicGraphRel` is injective on `(m + k) × (m + k)` complex matrices. -/
theorem isotropicGraphRel_injective : Function.Injective (@isotropicGraphRel m k) := by
  intro υ₁ υ₂ h; apply Matrix.toLin'.injective; refine LinearMap.ext fun w ↦ ?_
  have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by ext (a | b) <;> rfl
  have h₁ : Sum.elim ((υ₁ *ᵥ w) ∘ Sum.inl) ((υ₁ *ᵥ w) ∘ Sum.inr) = υ₁ *ᵥ w := by ext (a | b) <;> rfl
  have hmem₁ : (((υ₁ *ᵥ w) ∘ Sum.inr, w ∘ Sum.inr), (w ∘ Sum.inl, (υ₁ *ᵥ w) ∘ Sum.inl)) ∈
      isotropicGraphRel υ₁ := by rw [mem_isotropicGraphRel_iff_mulVec, hw, h₁]
  rwa [h, mem_isotropicGraphRel_iff_mulVec, hw, h₁] at hmem₁
@[simp] theorem isotropicGraphRel_inj {υ₁ υ₂ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ} :
    isotropicGraphRel υ₁ = isotropicGraphRel υ₂ ↔ υ₁ = υ₂ := isotropicGraphRel_injective.eq_iff
/-- `isotropicGraphRel υ` is an isotropic morphism iff `υ ∈ U(m + k)`. -/
@[grind =] theorem isIsotropicMorphism_isotropicGraphRel_iff
    {υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ} :
    IsIsotropicMorphism k m (isotropicGraphRel υ) ↔ υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ := by
  rw [isIsotropicMorphism_def, finrank_isotropicGraphRel, and_iff_left rfl,
    mem_unitaryGroup_iff_sum_norm_sq_mulVec]
  refine ⟨fun hiso w ↦ ?_, fun hU ⟨⟨x_minus, x_plus⟩, ⟨v_minus, v_plus⟩⟩ hp ↦ ?_⟩
  · have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by ext (a | b) <;> rfl
    have hυw : Sum.elim ((υ *ᵥ w) ∘ Sum.inl) ((υ *ᵥ w) ∘ Sum.inr) = υ *ᵥ w := by ext (a | b) <;> rfl
    have hp : (((υ *ᵥ w) ∘ Sum.inr, w ∘ Sum.inr), (w ∘ Sum.inl, (υ *ᵥ w) ∘ Sum.inl)) ∈
        isotropicGraphRel υ := by rw [mem_isotropicGraphRel_iff_mulVec, hw, hυw]
    have hq := hiso _ hp; simp only [indefQuadVal_mk, Function.comp_apply] at hq
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; linarith
  · rw [mem_isotropicGraphRel_iff_mulVec] at hp; have hw := hU (Sum.elim v_minus x_plus)
    rw [← hp, Fintype.sum_sum_type, Fintype.sum_sum_type] at hw
    simp only [Sum.elim_inl, Sum.elim_inr, indefQuadVal_mk] at hw ⊢; linarith
private lemma exists_unitary_of_isIsotropicMorphism
    {Y : Submodule ℂ (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ)))}
    (hY : IsIsotropicMorphism k m Y) :
    ∃ υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ, isotropicGraphRel υ = Y := by
  obtain ⟨hiso, hdim⟩ := hY
  let π := LinearMap.fst ℂ _ _ ∘ₗ (isotropicCoordEquiv k m).toLinearMap
  let π' := LinearMap.snd ℂ _ _ ∘ₗ (isotropicCoordEquiv k m).toLinearMap
  let f : Y →ₗ[ℂ] (Fin m ⊕ Fin k → ℂ) := π.domRestrict Y
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨⟨x_minus, x_plus⟩, ⟨v_minus, v_plus⟩⟩, hp⟩ hker; rw [LinearMap.mem_ker] at hker
    have hv_minus : v_minus = 0 := funext fun i ↦ congrFun hker (Sum.inl i)
    have hx_plus : x_plus = 0 := funext fun j ↦ congrFun hker (Sum.inr j)
    have hq := hiso _ hp; subst hv_minus hx_plus
    simp only [indefQuadVal_mk, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, neg_zero, zero_add] at hq
    have hnn₁ : 0 ≤ ∑ i : Fin k, ‖x_minus i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn₂ : 0 ≤ ∑ j : Fin m, ‖v_plus j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hx_minus : x_minus = 0 := vec_eq_zero_of_sum_norm_sq_eq_zero (by linarith)
    have hv_plus : v_plus = 0 := vec_eq_zero_of_sum_norm_sq_eq_zero (by linarith)
    subst hx_minus hv_plus; rfl
  have hcard : Module.finrank ℂ Y = Module.finrank ℂ (Fin m ⊕ Fin k → ℂ) := by
    rw [hdim, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let φ : Y ≃ₗ[ℂ] (Fin m ⊕ Fin k → ℂ) := LinearEquiv.ofBijective f
    ⟨hfinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hfinj⟩
  let L : (Fin m ⊕ Fin k → ℂ) →ₗ[ℂ] (Fin m ⊕ Fin k → ℂ) := (π'.domRestrict Y) ∘ₗ φ.symm.toLinearMap
  let υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ := LinearMap.toMatrix' L
  have hle : Y ≤ isotropicGraphRel υ := by
    rintro ⟨⟨x_minus, x_plus⟩, ⟨v_minus, v_plus⟩⟩ hp; rw [mem_isotropicGraphRel_iff_mulVec]
    have hφ : φ.symm (f ⟨((x_minus, x_plus), (v_minus, v_plus)), hp⟩) =
        ⟨((x_minus, x_plus), (v_minus, v_plus)), hp⟩ := φ.symm_apply_apply _
    have hL : L (Sum.elim v_minus x_plus) = Sum.elim v_plus x_minus := by
      change π' (φ.symm (f ⟨((x_minus, x_plus), (v_minus, v_plus)), hp⟩)).1 = _; rw [hφ]; rfl
    rw [← hL]
    exact (DFunLike.congr_fun (Matrix.toLin'_toMatrix' L) (Sum.elim v_minus x_plus)).symm
  have hYeq : Y = isotropicGraphRel υ :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim.trans (finrank_isotropicGraphRel υ).symm)
  exact ⟨υ, isIsotropicMorphism_isotropicGraphRel_iff.mp (hYeq ▸ ⟨hiso, hdim⟩), hYeq.symm⟩
/-- Canonical bijection between isotropic morphisms `V^{2k} ⇉ V^{2m}` and `U(m + k)`. -/
noncomputable def isotropicMorphismEquivUnitary (k m : ℕ) :
    {Y // IsIsotropicMorphism k m Y} ≃ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ :=
  (Equiv.ofBijective (fun υ : Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ ↦
      (⟨isotropicGraphRel υ.1, isIsotropicMorphism_isotropicGraphRel_iff.mpr υ.2⟩ :
        {Y // IsIsotropicMorphism k m Y}))
    ⟨fun _ _ h ↦ Subtype.ext (isotropicGraphRel_injective (congrArg Subtype.val h)),
      fun ⟨_, hY⟩ ↦ let ⟨υ, hυ, hEq⟩ := exists_unitary_of_isIsotropicMorphism hY
        ⟨⟨υ, hυ⟩, Subtype.ext hEq⟩⟩).symm
@[simp] theorem isotropicMorphismEquivUnitary_symm_apply (k m : ℕ)
    (υ : Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ) :
    (((isotropicMorphismEquivUnitary k m).symm υ : {Y // IsIsotropicMorphism k m Y}) :
      Submodule ℂ (((Fin k → ℂ) × (Fin k → ℂ)) × ((Fin m → ℂ) × (Fin m → ℂ)))) =
      isotropicGraphRel (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) := by rfl
@[simp] theorem isotropicGraphRel_isotropicMorphismEquivUnitary (k m : ℕ)
    (Y : {Y // IsIsotropicMorphism k m Y}) :
    isotropicGraphRel ((isotropicMorphismEquivUnitary k m Y : Matrix.unitaryGroup _ _) :
      Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) = Y.1 := by
  change (((isotropicMorphismEquivUnitary k m).symm (isotropicMorphismEquivUnitary k m Y)).1) = Y.1
  rw [Equiv.symm_apply_apply]

/-- Block star product `ζ ⊛ υ` representing relational composition in the isotropic category. -/
noncomputable def isotropicStar (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℂ :=
  Matrix.fromBlocks (ζ.toBlocks₁₁ + ζ.toBlocks₁₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ *
      υ.toBlocks₁₁ * ζ.toBlocks₂₁) (ζ.toBlocks₁₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ *
      υ.toBlocks₁₂) (υ.toBlocks₂₁ * (1 - ζ.toBlocks₂₂ * υ.toBlocks₁₁)⁻¹ * ζ.toBlocks₂₁)
    (υ.toBlocks₂₂ + υ.toBlocks₂₁ * ζ.toBlocks₂₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ *
      υ.toBlocks₁₂)
/-- Explicit `2 × 2` block definition of `isotropicStar`. -/
theorem isotropicStar_def (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) : isotropicStar ζ υ = Matrix.fromBlocks
      (ζ.toBlocks₁₁ + ζ.toBlocks₁₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ *
        υ.toBlocks₁₁ * ζ.toBlocks₂₁) (ζ.toBlocks₁₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ *
        υ.toBlocks₁₂) (υ.toBlocks₂₁ * (1 - ζ.toBlocks₂₂ * υ.toBlocks₁₁)⁻¹ * ζ.toBlocks₂₁)
      (υ.toBlocks₂₂ + υ.toBlocks₂₁ * ζ.toBlocks₂₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ *
        υ.toBlocks₁₂) := by rfl
@[simp, grind =] theorem toBlocks₁₁_isotropicStar (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) : (isotropicStar ζ υ).toBlocks₁₁ = ζ.toBlocks₁₁ +
      ζ.toBlocks₁₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ * υ.toBlocks₁₁ * ζ.toBlocks₂₁ := by rfl
@[simp, grind =] theorem toBlocks₁₂_isotropicStar (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) : (isotropicStar ζ υ).toBlocks₁₂ =
      ζ.toBlocks₁₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ * υ.toBlocks₁₂ := by rfl
@[simp, grind =] theorem toBlocks₂₁_isotropicStar (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) : (isotropicStar ζ υ).toBlocks₂₁ =
      υ.toBlocks₂₁ * (1 - ζ.toBlocks₂₂ * υ.toBlocks₁₁)⁻¹ * ζ.toBlocks₂₁ := by rfl
@[simp, grind =] theorem toBlocks₂₂_isotropicStar (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ) : (isotropicStar ζ υ).toBlocks₂₂ = υ.toBlocks₂₂ +
      υ.toBlocks₂₁ * ζ.toBlocks₂₂ * (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂)⁻¹ * υ.toBlocks₁₂ := by rfl

section StarComp
variable {ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
  {υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ}

/-- Whenever `det(1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂) ≠ 0`, `(isotropicGraphRel υ).relComp
(isotropicGraphRel ζ) = isotropicGraphRel (isotropicStar ζ υ)`. -/
theorem relComp_isotropicGraphRel_eq (hdet : (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂).det ≠ 0) :
    (isotropicGraphRel υ).relComp (isotropicGraphRel ζ) =
      isotropicGraphRel (isotropicStar ζ υ) := by
  set a := ζ.toBlocks₁₁; set b := ζ.toBlocks₁₂; set c := ζ.toBlocks₂₁; set d := ζ.toBlocks₂₂
  set p := υ.toBlocks₁₁; set q := υ.toBlocks₁₂; set r := υ.toBlocks₂₁; set t := υ.toBlocks₂₂
  have hdp : (1 - d * p).det ≠ 0 := by rwa [det_one_sub_mul_comm]
  have h1_dp : 1 + d * (1 - p * d)⁻¹ * p = (1 - d * p)⁻¹ := by
    rw [mul_one_sub_mul_inv_comm d p hdet, Matrix.mul_assoc, one_add_one_sub_inv_mul hdp]
  have hvm_formula (ym : Fin n → ℂ) (xp : Fin k → ℂ) :
      c *ᵥ ym + d *ᵥ (((1 - p * d)⁻¹ * p * c) *ᵥ ym + ((1 - p * d)⁻¹ * q) *ᵥ xp) =
        ((1 - d * p)⁻¹ * c) *ᵥ ym + (d * (1 - p * d)⁻¹ * q) *ᵥ xp := by
    rw [mulVec_add, ← add_assoc]; congr 1
    · calc
        c *ᵥ ym + d *ᵥ (((1 - p * d)⁻¹ * p * c) *ᵥ ym)
          = ((1 : Matrix (Fin m) (Fin m) ℂ) * c) *ᵥ ym + (d * (1 - p * d)⁻¹ * p * c) *ᵥ ym := by
              rw [Matrix.one_mul, mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = ((1 + d * (1 - p * d)⁻¹ * p) * c) *ᵥ ym := by rw [← add_mulVec, Matrix.add_mul]
        _ = ((1 - d * p)⁻¹ * c) *ᵥ ym := by rw [h1_dp]
    · rw [mulVec_mulVec, Matrix.mul_assoc]
  ext ⟨⟨x_minus, x_plus⟩, ⟨y_minus, y_plus⟩⟩
  rw [Submodule.mem_relComp, mem_isotropicGraphRel]
  simp only [toBlocks₁₁_isotropicStar, toBlocks₁₂_isotropicStar, toBlocks₂₁_isotropicStar,
    toBlocks₂₂_isotropicStar]
  change (∃ v : (Fin m → ℂ) × (Fin m → ℂ),
      (v.2 = p *ᵥ v.1 + q *ᵥ x_plus ∧ x_minus = r *ᵥ v.1 + t *ᵥ x_plus) ∧
      (y_plus = a *ᵥ y_minus + b *ᵥ v.2 ∧ v.1 = c *ᵥ y_minus + d *ᵥ v.2)) ↔
    y_plus = (a + b * (1 - p * d)⁻¹ * p * c) *ᵥ y_minus + (b * (1 - p * d)⁻¹ * q) *ᵥ x_plus ∧
      x_minus = (r * (1 - d * p)⁻¹ * c) *ᵥ y_minus + (t + r * d * (1 - p * d)⁻¹ * q) *ᵥ x_plus
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨v_minus, v_plus⟩, ⟨hv_plus, hx_minus⟩, ⟨hy_plus, hv_minus⟩⟩
    dsimp only at hv_plus hx_minus hy_plus hv_minus
    have hloop : (1 - p * d) *ᵥ v_plus = (p * c) *ᵥ y_minus + q *ᵥ x_plus := by
      rw [sub_mulVec, one_mulVec]; nth_rw 1 [hv_plus]
      rw [hv_minus, mulVec_add, mulVec_mulVec, mulVec_mulVec]; abel
    have hv_plus_eq : v_plus =
        ((1 - p * d)⁻¹ * p * c) *ᵥ y_minus + ((1 - p * d)⁻¹ * q) *ᵥ x_plus := by
      have h1 := congrArg ((1 - p * d)⁻¹ *ᵥ ·) hloop
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_det_ne_zero hdet),
        one_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc] at h1
    refine ⟨?_, ?_⟩
    · rw [hy_plus, hv_plus_eq, mulVec_add, add_mulVec, ← add_assoc]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    · rw [hx_minus, hv_minus, hv_plus_eq, hvm_formula, mulVec_add, add_mulVec]
      simp only [mulVec_mulVec, Matrix.mul_assoc]; abel
  · rintro ⟨hy_plus, hx_minus⟩
    let v_plus : Fin m → ℂ := ((1 - p * d)⁻¹ * p * c) *ᵥ y_minus + ((1 - p * d)⁻¹ * q) *ᵥ x_plus
    let v_minus : Fin m → ℂ := c *ᵥ y_minus + d *ᵥ v_plus
    refine ⟨(v_minus, v_plus), ⟨?_, ?_⟩, ⟨?_, rfl⟩⟩
    · dsimp only [v_minus]; rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
      have h1 : (1 - p * d) *ᵥ v_plus = (p * c) *ᵥ y_minus + q *ᵥ x_plus := by
        dsimp only [v_plus]; rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
        simp only [← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_det_of_det_ne_zero hdet), Matrix.one_mul]
      calc
        v_plus = (1 - p * d) *ᵥ v_plus + (p * d) *ᵥ v_plus := by
          rw [← add_mulVec, sub_add_cancel, one_mulVec]
        _ = (p * c) *ᵥ y_minus + (p * d) *ᵥ v_plus + q *ᵥ x_plus := by rw [h1]; abel
    · dsimp only
      rw [hx_minus, show v_minus = _ from hvm_formula y_minus x_plus, mulVec_add, add_mulVec]
      simp only [mulVec_mulVec, Matrix.mul_assoc]; abel
    · dsimp only [v_plus]; rw [hy_plus, add_mulVec, mulVec_add, ← add_assoc]
      simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- When `ζ ∈ U(n + m)`, `υ ∈ U(m + k)`, and `det(1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂) ≠ 0`,
`isotropicStar ζ υ ∈ U(n + k)`. -/
theorem isotropicStar_mem_unitaryGroup (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hυ : υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ)
    (hdet : (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂).det ≠ 0) :
    isotropicStar ζ υ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin k) ℂ := by
  rw [← isIsotropicMorphism_isotropicGraphRel_iff, isIsotropicMorphism_def]
  refine ⟨fun ⟨x, y⟩ hxy ↦ ?_, finrank_isotropicGraphRel _⟩
  rw [← relComp_isotropicGraphRel_eq hdet, Submodule.mem_relComp] at hxy
  obtain ⟨v, hxv, hvy⟩ := hxy
  exact ((isIsotropicMorphism_isotropicGraphRel_iff.mpr hυ).1 (x, v) hxv).trans
    ((isIsotropicMorphism_isotropicGraphRel_iff.mpr hζ).1 (v, y) hvy)

/-- For unitary `ζ` and `υ` with `det(1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂) ≠ 0`, relational composition
of isotropic graphs is represented by the unitary matrix `isotropicStar ζ υ`. -/
theorem relComp_isotropicGraphRel_and_mem_unitaryGroup
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hυ : υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ)
    (hdet : (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂).det ≠ 0) :
    (isotropicGraphRel υ).relComp (isotropicGraphRel ζ) =
        isotropicGraphRel (isotropicStar ζ υ) ∧
      isotropicStar ζ υ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin k) ℂ :=
  ⟨relComp_isotropicGraphRel_eq hdet, isotropicStar_mem_unitaryGroup hζ hυ hdet⟩
end StarComp
end IsotropicCategory

section KreinShmulyan
variable {n m k : ℕ}

/-- Krein–Shmul'yan map `σ[ζ; u] = a + b u (1 - d u)⁻¹ c` on `Matrix (Fin m) (Fin m) ℂ`. -/
noncomputable def kreinShmulyan (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (u : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ζ.toBlocks₁₁ + ζ.toBlocks₁₂ * u * (1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁
/-- Explicit formula for `kreinShmulyan`. -/
theorem kreinShmulyan_def (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    (u : Matrix (Fin m) (Fin m) ℂ) : kreinShmulyan ζ u =
      ζ.toBlocks₁₁ + ζ.toBlocks₁₂ * u * (1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁ := by rfl
@[simp] theorem kreinShmulyan_zero (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) :
    kreinShmulyan ζ 0 = ζ.toBlocks₁₁ := by simp [kreinShmulyan]
/-- Equivalent form `σ[ζ; u] = a + b (1 - u d)⁻¹ u c` valid when `det(1 - ζ.toBlocks₂₂ * u) ≠ 0`. -/
theorem kreinShmulyan_eq_alt {ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
    {u : Matrix (Fin m) (Fin m) ℂ} (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0) : kreinShmulyan ζ u =
      ζ.toBlocks₁₁ + ζ.toBlocks₁₂ * (1 - u * ζ.toBlocks₂₂)⁻¹ * u * ζ.toBlocks₂₁ := by
  rw [kreinShmulyan_def, Matrix.mul_assoc ζ.toBlocks₁₂ u,
    mul_one_sub_mul_inv_comm u ζ.toBlocks₂₂ hdet, ← Matrix.mul_assoc ζ.toBlocks₁₂]

/-- Column-vector graph subspace `{(v, u *ᵥ v) | v : Fin m → ℂ}` in `V_-^m ⊕ V_+^m`. -/
def colGraphSubspace (u : Matrix (Fin m) (Fin m) ℂ) :
    Submodule ℂ ((Fin m → ℂ) × (Fin m → ℂ)) := (Matrix.toLin' u).graph
/-- Explicit definition of `colGraphSubspace` as `(Matrix.toLin' u).graph`. -/
theorem colGraphSubspace_def (u : Matrix (Fin m) (Fin m) ℂ) :
    colGraphSubspace u = (Matrix.toLin' u).graph := by rfl
@[simp, grind =] theorem mem_colGraphSubspace {u : Matrix (Fin m) (Fin m) ℂ}
    {p : (Fin m → ℂ) × (Fin m → ℂ)} : p ∈ colGraphSubspace u ↔ p.2 = u *ᵥ p.1 := by
  rw [colGraphSubspace_def, LinearMap.mem_graph_iff, toLin'_apply]
/-- Set-level presentation `{(v, u *ᵥ v) | v : Fin m → ℂ}` of `colGraphSubspace u`. -/
theorem coe_colGraphSubspace (u : Matrix (Fin m) (Fin m) ℂ) :
    (colGraphSubspace u : Set ((Fin m → ℂ) × (Fin m → ℂ))) = {(v, u *ᵥ v) | v : Fin m → ℂ} := by
  ext ⟨v₁, v₂⟩; simp [eq_comm]
/-- `colGraphSubspace` is injective on `m × m` complex matrices. -/
theorem colGraphSubspace_injective : Function.Injective (@colGraphSubspace m) := by
  intro u₁ u₂ h; apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
  have hmem : (v, u₁ *ᵥ v) ∈ colGraphSubspace u₁ := mem_colGraphSubspace.mpr rfl
  rwa [h, mem_colGraphSubspace] at hmem
@[simp] theorem colGraphSubspace_inj {u₁ u₂ : Matrix (Fin m) (Fin m) ℂ} :
    colGraphSubspace u₁ = colGraphSubspace u₂ ↔ u₁ = u₂ := colGraphSubspace_injective.eq_iff

section ZetaProps
variable {ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ} {u : Matrix (Fin m) (Fin m) ℂ}

private lemma mem_isotropicGraphRel_kreinShmulyan (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0)
    (y : Fin n → ℂ) :
    let v : Fin m → ℂ := ((1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁) *ᵥ y
    ((v, u *ᵥ v), (y, kreinShmulyan ζ u *ᵥ y)) ∈ isotropicGraphRel ζ := by
  intro v; rw [mem_isotropicGraphRel]; refine ⟨?_, ?_⟩
  · dsimp only [v]; rw [kreinShmulyan_def, add_mulVec]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  · dsimp only
    have h1 : (1 - ζ.toBlocks₂₂ * u) *ᵥ v = ζ.toBlocks₂₁ *ᵥ y := by
      dsimp only [v]
      rw [mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_det_of_det_ne_zero hdet), Matrix.one_mul]
    calc
      v = (1 - ζ.toBlocks₂₂ * u) *ᵥ v + (ζ.toBlocks₂₂ * u) *ᵥ v := by
        rw [← add_mulVec, sub_add_cancel, one_mulVec]
      _ = ζ.toBlocks₂₁ *ᵥ y + ζ.toBlocks₂₂ *ᵥ (u *ᵥ v) := by rw [h1, ← mulVec_mulVec]

/-- When `det(1 - ζ.toBlocks₂₂ * u) ≠ 0`, applying `isotropicGraphRel ζ` to `colGraphSubspace u`
gives `colGraphSubspace (kreinShmulyan ζ u)`. -/
theorem relApply_isotropicGraphRel_colGraphSubspace (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0) :
    relApply (isotropicGraphRel ζ) (colGraphSubspace u) = colGraphSubspace (kreinShmulyan ζ u) := by
  ext ⟨y_minus, y_plus⟩; rw [mem_relApply, mem_colGraphSubspace]; dsimp only
  refine ⟨?_, fun hy ↦ hy ▸
    ⟨_, mem_colGraphSubspace.mpr rfl, mem_isotropicGraphRel_kreinShmulyan hdet y_minus⟩⟩
  rintro ⟨⟨v_minus, v_plus⟩, hv_graph, hy_plus, hv_minus⟩
  rw [mem_colGraphSubspace] at hv_graph; dsimp only at hv_graph hy_plus hv_minus
  have hloop : (1 - ζ.toBlocks₂₂ * u) *ᵥ v_minus = ζ.toBlocks₂₁ *ᵥ y_minus := by
    rw [sub_mulVec, one_mulVec]; nth_rw 1 [hv_minus]
    rw [hv_graph, mulVec_mulVec, add_sub_cancel_right]
  have hv_eq : v_minus = ((1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁) *ᵥ y_minus := by
    have h1 := congrArg ((1 - ζ.toBlocks₂₂ * u)⁻¹ *ᵥ ·) hloop
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_det_ne_zero hdet),
      one_mulVec, mulVec_mulVec] at h1
  rw [hy_plus, hv_graph, hv_eq, kreinShmulyan_def, add_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

private lemma sum_norm_sq_sub_kreinShmulyan_mulVec (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0) (y : Fin n → ℂ) :
    let v : Fin m → ℂ := ((1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁) *ᵥ y
    ∑ i : Fin n, ‖y i‖ ^ 2 - ∑ i : Fin n, ‖(kreinShmulyan ζ u *ᵥ y) i‖ ^ 2 =
      ∑ j : Fin m, ‖v j‖ ^ 2 - ∑ j : Fin m, ‖(u *ᵥ v) j‖ ^ 2 := by
  intro v
  have hq := (isIsotropicMorphism_isotropicGraphRel_iff.mpr hζ).1 _
    (mem_isotropicGraphRel_kreinShmulyan hdet y)
  simp only [indefQuadVal_mk] at hq; linarith

/-- If `ζ ∈ U(n + m)`, `u ∈ U(m)`, and `det(1 - ζ.toBlocks₂₂ * u) ≠ 0`, then
`kreinShmulyan ζ u ∈ U(n)`. -/
theorem kreinShmulyan_mem_unitaryGroup (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin m) ℂ) (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0) :
    kreinShmulyan ζ u ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff_sum_norm_sq_mulVec]; intro y
  have hu_eq := (mem_unitaryGroup_iff_sum_norm_sq_mulVec.mp hu)
    (((1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁) *ᵥ y)
  linarith [sum_norm_sq_sub_kreinShmulyan_mulVec hζ hdet y]

private lemma norm_kreinShmulyan_le_one_of_det_ne_zero
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) (hu : ‖u‖ ≤ 1)
    (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0) : ‖kreinShmulyan ζ u‖ ≤ 1 := by
  refine l2_opNorm_le_of_sum_norm_sq_le zero_le_one fun y ↦ ?_
  rw [one_pow, one_mul]; have hdiff := sum_norm_sq_sub_kreinShmulyan_mulVec hζ hdet y
  set v : Fin m → ℂ := ((1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁) *ᵥ y
  have huv := sum_norm_sq_mulVec_le u v
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j : Fin m ↦ fun _ ↦ sq_nonneg ‖v j‖]

/-- At every `u` with `det(1 - ζ.toBlocks₂₂ * u) ≠ 0`, `kreinShmulyan ζ` is
complex-differentiable at `u`. -/
theorem differentiableAt_kreinShmulyan (ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ)
    {u : Matrix (Fin m) (Fin m) ℂ} (hdet : (1 - ζ.toBlocks₂₂ * u).det ≠ 0) :
    DifferentiableAt ℂ (kreinShmulyan ζ) u := by
  have : CompleteSpace (Matrix (Fin m) (Fin m) ℂ) := FiniteDimensional.completeSpace ℂ _
  let sand : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X ↦ ζ.toBlocks₁₂ * X * ζ.toBlocks₂₁
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let sandCLM := sand.toContinuousLinearMap
  have hsub : DifferentiableAt ℂ (fun w : Matrix (Fin m) (Fin m) ℂ ↦ 1 - ζ.toBlocks₂₂ * w) u :=
    (differentiableAt_const (1 : Matrix (Fin m) (Fin m) ℂ)).sub
      ((differentiableAt_const ζ.toBlocks₂₂).mul differentiableAt_id)
  have hinner : DifferentiableAt ℂ
      (fun w : Matrix (Fin m) (Fin m) ℂ ↦ w * Ring.inverse (1 - ζ.toBlocks₂₂ * w)) u :=
    differentiableAt_id.mul (hsub.inverse (isUnit_of_det_ne_zero hdet))
  refine ((differentiableAt_const ζ.toBlocks₁₁).add
    (sandCLM.differentiableAt.comp u hinner)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_)
  change kreinShmulyan ζ w = ζ.toBlocks₁₁ + ζ.toBlocks₁₂ * (w * Ring.inverse (1 - ζ.toBlocks₂₂ * w))
    * ζ.toBlocks₂₁
  rw [kreinShmulyan_def, Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc ζ.toBlocks₁₂]

/-- For `ζ ∈ U(n + m)` and `‖u‖ < 1`, `1 - ζ.toBlocks₂₂ * u` has nonzero determinant. -/
theorem det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) (hu : ‖u‖ < 1) :
    (1 - ζ.toBlocks₂₂ * u).det ≠ 0 :=
  det_one_sub_ne_zero_of_norm_lt_one <| (norm_mul_le _ _).trans_lt <|
    by nlinarith [norm_toBlocks₂₂_le_one hζ, norm_nonneg ζ.toBlocks₂₂, norm_nonneg u]
/-- For `ζ ∈ U(n + m)` and `‖u‖ < 1`, `‖kreinShmulyan ζ u‖ ≤ 1`. -/
theorem norm_kreinShmulyan_le_one_of_norm_lt_one (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hu : ‖u‖ < 1) : ‖kreinShmulyan ζ u‖ ≤ 1 :=
  norm_kreinShmulyan_le_one_of_det_ne_zero hζ hu.le
    (det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hζ hu)
/-- For `ζ ∈ U(n + m)`, every `u` with `‖u‖ < 1` satisfies `det(1 - ζ.toBlocks₂₂ * u) ≠ 0` and
`‖kreinShmulyan ζ u‖ ≤ 1`. -/
theorem kreinShmulyan_ball_mem_closedBall (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    ∀ u : Matrix (Fin m) (Fin m) ℂ, ‖u‖ < 1 →
      (1 - ζ.toBlocks₂₂ * u).det ≠ 0 ∧ ‖kreinShmulyan ζ u‖ ≤ 1 :=
  fun _ hu ↦ ⟨det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hζ hu,
    norm_kreinShmulyan_le_one_of_norm_lt_one hζ hu⟩
/-- For `ζ ∈ U(n + m)`, `kreinShmulyan ζ` is complex-differentiable on `{u | ‖u‖ < 1}`. -/
theorem differentiableOn_kreinShmulyan_ball (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    DifferentiableOn ℂ (kreinShmulyan ζ) {u : Matrix (Fin m) (Fin m) ℂ | ‖u‖ < 1} :=
  fun _ hu ↦ (differentiableAt_kreinShmulyan ζ
    (det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hζ hu)).differentiableWithinAt
/-- For `ζ ∈ U(n + m)`, `kreinShmulyan ζ` is continuous on `{u | ‖u‖ < 1}`. -/
theorem continuousOn_kreinShmulyan_ball (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) :
    ContinuousOn (kreinShmulyan ζ) {u : Matrix (Fin m) (Fin m) ℂ | ‖u‖ < 1} :=
  (differentiableOn_kreinShmulyan_ball hζ).continuousOn

/-- If `‖ζ.toBlocks₂₂‖ < 1`, then `det(1 - ζ.toBlocks₂₂ * u) ≠ 0` whenever `‖u‖ ≤ 1`. -/
theorem det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_le_one (hd : ‖ζ.toBlocks₂₂‖ < 1)
    (hu : ‖u‖ ≤ 1) : (1 - ζ.toBlocks₂₂ * u).det ≠ 0 :=
  det_one_sub_ne_zero_of_norm_lt_one <| (norm_mul_le _ _).trans_lt <|
    by nlinarith [norm_nonneg ζ.toBlocks₂₂, norm_nonneg u]
/-- If `‖ζ.toBlocks₂₂‖ < 1`, then `kreinShmulyan ζ` is continuous on `{u | ‖u‖ ≤ 1}`. -/
theorem continuousOn_kreinShmulyan_closedBall (hd : ‖ζ.toBlocks₂₂‖ < 1) :
    ContinuousOn (kreinShmulyan ζ) {u : Matrix (Fin m) (Fin m) ℂ | ‖u‖ ≤ 1} :=
  fun _ hu ↦ (differentiableAt_kreinShmulyan ζ
    (det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_le_one hd hu)).continuousAt.continuousWithinAt
/-- If `ζ ∈ U(n + m)` and `‖ζ.toBlocks₂₂‖ < 1`, then `kreinShmulyan ζ` is well-defined,
contractive, and continuous on `{u | ‖u‖ ≤ 1}`. -/
theorem kreinShmulyan_closedBall_of_norm_toBlocks₂₂_lt_one
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ) (hd : ‖ζ.toBlocks₂₂‖ < 1) :
    (∀ u : Matrix (Fin m) (Fin m) ℂ, ‖u‖ ≤ 1 →
      (1 - ζ.toBlocks₂₂ * u).det ≠ 0 ∧ ‖kreinShmulyan ζ u‖ ≤ 1) ∧
      ContinuousOn (kreinShmulyan ζ) {u : Matrix (Fin m) (Fin m) ℂ | ‖u‖ ≤ 1} :=
  ⟨fun _ hu ↦
    have hdet := det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_le_one hd hu
    ⟨hdet, norm_kreinShmulyan_le_one_of_det_ne_zero hζ hu hdet⟩,
    continuousOn_kreinShmulyan_closedBall hd⟩

/-- If `ζ ∈ U(n + m)` and `‖ζ.toBlocks₁₁‖ < 1`, then `kreinShmulyan ζ` maps `{u | ‖u‖ < 1}`
strictly into `{w | ‖w‖ < 1}`. -/
theorem norm_kreinShmulyan_lt_one (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (ha : ‖ζ.toBlocks₁₁‖ < 1) :
    ∀ u : Matrix (Fin m) (Fin m) ℂ, ‖u‖ < 1 → ‖kreinShmulyan ζ u‖ < 1 := by
  intro u hu; have hdet := det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hζ hu
  let δ : ℝ := (1 - ‖u‖ ^ 2) * (1 - ‖ζ.toBlocks₁₁‖ ^ 2) / 4
  have hu2 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have ha2 : 0 < 1 - ‖ζ.toBlocks₁₁‖ ^ 2 := by nlinarith [norm_nonneg ζ.toBlocks₁₁]
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖ζ.toBlocks₁₁‖]
  refine (l2_opNorm_le_of_sum_norm_sq_le (by linarith) fun y ↦ ?_).trans_lt
    (show 1 - δ / 2 < 1 by linarith)
  have hdiff := sum_norm_sq_sub_kreinShmulyan_mulVec hζ hdet y
  set v : Fin m → ℂ := ((1 - ζ.toBlocks₂₂ * u)⁻¹ * ζ.toBlocks₂₁) *ᵥ y
  have huv := sum_norm_sq_mulVec_le u v; have hay := sum_norm_sq_mulVec_le ζ.toBlocks₁₁ y
  have hcol : ∑ i : Fin n, ‖(ζ.toBlocks₁₁ *ᵥ y) i‖ ^ 2 +
      ∑ j : Fin m, ‖(ζ.toBlocks₂₁ *ᵥ y) j‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := by
    have hU := (mem_unitaryGroup_iff_sum_norm_sq_mulVec.mp hζ) (Sum.elim y 0)
    rw [mulVec_sum_elim, Fintype.sum_sum_type, Fintype.sum_sum_type] at hU; simpa using hU
  have hcy_eq : (1 - ζ.toBlocks₂₂ * u) *ᵥ v = ζ.toBlocks₂₁ *ᵥ y := by
    dsimp only [v]; rw [mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_of_det_ne_zero hdet), Matrix.one_mul]
  have h1du_norm : ‖(1 : Matrix (Fin m) (Fin m) ℂ) - ζ.toBlocks₂₂ * u‖ ≤ 2 :=
    (norm_sub_le _ _).trans <| (add_le_add Matrix.l2_opNorm_one_le (norm_mul_le _ _)).trans <|
      by nlinarith [norm_toBlocks₂₂_le_one hζ, norm_nonneg u]
  have hcy_le : ∑ j : Fin m, ‖(ζ.toBlocks₂₁ *ᵥ y) j‖ ^ 2 ≤ 4 * ∑ j : Fin m, ‖v j‖ ^ 2 := by
    rw [← hcy_eq]; have h := sum_norm_sq_mulVec_le (1 - ζ.toBlocks₂₂ * u) v
    have h4 : ‖(1 : Matrix (Fin m) (Fin m) ℂ) - ζ.toBlocks₂₂ * u‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((1 : Matrix (Fin m) (Fin m) ℂ) - ζ.toBlocks₂₂ * u)]
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j : Fin m ↦ fun _ ↦ sq_nonneg ‖v j‖]
  have hv_lower : (1 - ‖ζ.toBlocks₁₁‖ ^ 2) * ∑ i : Fin n, ‖y i‖ ^ 2 ≤
      4 * ∑ j : Fin m, ‖v j‖ ^ 2 := by linarith
  have hgap : δ * ∑ i : Fin n, ‖y i‖ ^ 2 ≤
      ∑ j : Fin m, ‖v j‖ ^ 2 - ∑ j : Fin m, ‖(u *ᵥ v) j‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_lower hu2.le; dsimp only [δ]; nlinarith
  nlinarith [sq_nonneg δ,
    Finset.sum_nonneg (s := Finset.univ) fun i : Fin n ↦ fun _ ↦ sq_nonneg ‖y i‖]
end ZetaProps

private def upperTri2 (x y z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then x else if i = 0 ∧ j = 1 then y
    else if i = 1 ∧ j = 1 then z else 0
private lemma norm_fin_one_matrix (M : Matrix (Fin 1) (Fin 1) ℂ) : ‖M‖ = ‖M 0 0‖ := by
  have hdiag : M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j; fin_cases i; fin_cases j; rfl
  conv_lhs => rw [hdiag]; rw [l2_opNorm_diagonal]
  exact le_antisymm (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun _ ↦ le_rfl)
    (norm_le_pi_norm (fun _ : Fin 1 ↦ M 0 0) 0)

/-- Cyclic `3 × 3` permutation unitary matrix `ζ₀ ∈ U(1 + 2)` separating `kreinShmulyan` from
`a + b u (1 - u d)⁻¹ c`. -/
def kreinShmulyanErratumZeta : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 0)
    (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then 1 else 0)
    (Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then 1 else 0)
/-- `kreinShmulyanErratumZeta` belongs to `U(1 + 2)`. -/
theorem kreinShmulyanErratumZeta_mem_unitaryGroup :
    kreinShmulyanErratumZeta ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 2) ℂ := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  have h : kreinShmulyanErratumZetaᴴ * kreinShmulyanErratumZeta = 1 := by
    ext r s; simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
    rcases r with i | i <;> rcases s with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [kreinShmulyanErratumZeta]
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- Scaled `2 × 2` Hadamard contraction `u₀ = (3 / 5) • [[1, 1], [1, -1]]`. -/
noncomputable def kreinShmulyanErratumBallInput : Matrix (Fin 2) (Fin 2) ℂ :=
  (3 / 5 : ℂ) • Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 1 then -1 else 1
/-- `kreinShmulyanErratumBallInput` has Euclidean operator norm strictly less than `1`. -/
theorem norm_kreinShmulyanErratumBallInput_lt_one : ‖kreinShmulyanErratumBallInput‖ < 1 := by
  have hgram : kreinShmulyanErratumBallInputᴴ * kreinShmulyanErratumBallInput =
      Matrix.diagonal (fun _ : Fin 2 ↦ (18 / 25 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [kreinShmulyanErratumBallInput, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, map_div₀, map_ofNat]
  have hsq : ‖kreinShmulyanErratumBallInput‖ * ‖kreinShmulyanErratumBallInput‖ = 18 / 25 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hgram, l2_opNorm_diagonal]
    have hpi : ‖(fun _ : Fin 2 ↦ (18 / 25 : ℂ))‖ = ‖(18 / 25 : ℂ)‖ :=
      le_antisymm (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun _ ↦ le_rfl)
        (norm_le_pi_norm (fun _ : Fin 2 ↦ (18 / 25 : ℂ)) 0)
    rw [hpi]; norm_num
  nlinarith [norm_nonneg kreinShmulyanErratumBallInput]

/-- Counterexample on `{u | ‖u‖ < 1}` separating `kreinShmulyan` from
`a + b * u₀ * (1 - u₀ * d)⁻¹ * c`. -/
theorem kreinShmulyan_literalEq23_ball_counterexample :
    let ζ₀ := kreinShmulyanErratumZeta; let u₀ := kreinShmulyanErratumBallInput
    let a := ζ₀.toBlocks₁₁; let b := ζ₀.toBlocks₁₂
    let c := ζ₀.toBlocks₂₁; let d := ζ₀.toBlocks₂₂
    ζ₀ ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 2) ℂ ∧ ‖u₀‖ < 1 ∧ (1 - u₀ * d).det ≠ 0 ∧
      ‖a + b * u₀ * (1 - u₀ * d)⁻¹ * c‖ = 12 / 5 ∧
      1 < ‖a + b * u₀ * (1 - u₀ * d)⁻¹ * c‖ ∧ ‖kreinShmulyan ζ₀ u₀‖ = 3 / 10 := by
  intro ζ₀ u₀ a b c d
  have hMN : (1 - u₀ * d) * upperTri2 1 (3 / 2) (5 / 2) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [upperTri2, u₀, d, ζ₀,
      kreinShmulyanErratumBallInput, kreinShmulyanErratumZeta, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hdet_ud, hinv_ud⟩ := det_ne_zero_and_inv_eq_of_mul_eq_one hMN
  have hMN' : (1 - d * u₀) * upperTri2 (5 / 2) (-3 / 2) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [upperTri2, u₀, d, ζ₀,
      kreinShmulyanErratumBallInput, kreinShmulyanErratumZeta, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨_, hinv_du⟩ := det_ne_zero_and_inv_eq_of_mul_eq_one hMN'
  have hval_bad : ‖a + b * u₀ * (1 - u₀ * d)⁻¹ * c‖ = 12 / 5 := by
    rw [hinv_ud, norm_fin_one_matrix]; norm_num [upperTri2, a, b, c, u₀, ζ₀,
      kreinShmulyanErratumBallInput, kreinShmulyanErratumZeta, Matrix.mul_apply, Fin.sum_univ_two]
  have hval_good : ‖kreinShmulyan ζ₀ u₀‖ = 3 / 10 := by
    rw [kreinShmulyan_def, show (1 - ζ₀.toBlocks₂₂ * u₀)⁻¹ = _ from hinv_du, norm_fin_one_matrix]
    norm_num [upperTri2, ζ₀, u₀, kreinShmulyanErratumBallInput, kreinShmulyanErratumZeta,
      Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨kreinShmulyanErratumZeta_mem_unitaryGroup, norm_kreinShmulyanErratumBallInput_lt_one,
    hdet_ud, hval_bad, by linarith, hval_good⟩

/-- Pythagorean `2 × 2` unitary matrix `u₁ = [[3 / 5, 4 / 5], [4 / 5, -3 / 5]] ∈ U(2)`. -/
noncomputable def kreinShmulyanErratumUnitaryInput : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (i j : Fin 2) ↦
    if i = 0 ∧ j = 0 then 3 / 5 else if i = 1 ∧ j = 1 then -3 / 5 else 4 / 5
/-- `kreinShmulyanErratumUnitaryInput` belongs to `U(2)`. -/
theorem kreinShmulyanErratumUnitaryInput_mem_unitaryGroup :
    kreinShmulyanErratumUnitaryInput ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  have h : kreinShmulyanErratumUnitaryInputᴴ * kreinShmulyanErratumUnitaryInput = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [kreinShmulyanErratumUnitaryInput, Matrix.mul_apply, Fin.sum_univ_two,
        map_div₀, map_neg, map_ofNat]
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- Counterexample on `U(2)` separating `kreinShmulyan` from
`a + b * u₁ * (1 - u₁ * d)⁻¹ * c`. -/
theorem kreinShmulyan_literalEq23_unitary_counterexample :
    let ζ₀ := kreinShmulyanErratumZeta; let u₁ := kreinShmulyanErratumUnitaryInput
    let a := ζ₀.toBlocks₁₁; let b := ζ₀.toBlocks₁₂
    let c := ζ₀.toBlocks₂₁; let d := ζ₀.toBlocks₂₂
    ζ₀ ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 2) ℂ ∧
      u₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (1 - u₁ * d).det ≠ 0 ∧
      a + b * u₁ * (1 - u₁ * d)⁻¹ * c ∉ Matrix.unitaryGroup (Fin 1) ℂ ∧
      kreinShmulyan ζ₀ u₁ ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  intro ζ₀ u₁ a b c d
  have hMN₁ : (1 - u₁ * d) * upperTri2 1 3 5 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [upperTri2, u₁, d, ζ₀,
      kreinShmulyanErratumUnitaryInput, kreinShmulyanErratumZeta, Matrix.mul_apply,
      Fin.sum_univ_two]
  obtain ⟨hdet_ud, hinv_ud⟩ := det_ne_zero_and_inv_eq_of_mul_eq_one hMN₁
  have hnot_unit : a + b * u₁ * (1 - u₁ * d)⁻¹ * c ∉ Matrix.unitaryGroup (Fin 1) ℂ := by
    intro hmem; have hnorm := l2_opNorm_le_one_of_mem_unitaryGroup hmem
    rw [hinv_ud, norm_fin_one_matrix] at hnorm
    have hval : ‖(a + b * u₁ * upperTri2 1 3 5 * c) 0 0‖ = 29 / 5 := by
      norm_num [upperTri2, a, b, c, u₁, ζ₀, kreinShmulyanErratumUnitaryInput,
        kreinShmulyanErratumZeta, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have hdet_du : (1 - d * u₁).det ≠ 0 := by rwa [det_one_sub_mul_comm]
  exact ⟨kreinShmulyanErratumZeta_mem_unitaryGroup,
    kreinShmulyanErratumUnitaryInput_mem_unitaryGroup, hdet_ud, hnot_unit,
    kreinShmulyan_mem_unitaryGroup kreinShmulyanErratumZeta_mem_unitaryGroup
      kreinShmulyanErratumUnitaryInput_mem_unitaryGroup hdet_du⟩

section Composition
variable {ζ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ}
  {υ : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ} {u : Matrix (Fin k) (Fin k) ℂ}

/-- For `ζ ∈ U(n + m)` and `υ ∈ U(m + k)` with `det(1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂) ≠ 0`, every
`u` with `‖u‖ < 1` satisfies `det(1 - ζ.toBlocks₂₂ * kreinShmulyan υ u) ≠ 0`. -/
theorem det_one_sub_toBlocks₂₂_mul_kreinShmulyan_ne_zero
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hυ : υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ)
    (hdet : (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂).det ≠ 0) (hu : ‖u‖ < 1) :
    (1 - ζ.toBlocks₂₂ * kreinShmulyan υ u).det ≠ 0 := by
  set d := ζ.toBlocks₂₂; set p := υ.toBlocks₁₁; set q := υ.toBlocks₁₂
  set r := υ.toBlocks₂₁; set t := υ.toBlocks₂₂
  have hdp : (1 - d * p).det ≠ 0 := by rwa [det_one_sub_mul_comm]
  have htu : (1 - t * u).det ≠ 0 := det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hυ hu
  have hstar_det : (1 - (isotropicStar ζ υ).toBlocks₂₂ * u).det ≠ 0 :=
    det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one (isotropicStar_mem_unitaryGroup hζ hυ hdet) hu
  have hd_comm : (1 - d * p)⁻¹ * d = d * (1 - p * d)⁻¹ := (mul_one_sub_mul_inv_comm d p hdet).symm
  have hfac₁ : 1 - d * kreinShmulyan υ u =
      (1 - d * p) * (1 - ((1 - d * p)⁻¹ * d * q * u * (1 - t * u)⁻¹) * r) := by
    rw [kreinShmulyan_def]; change 1 - d * (p + q * u * (1 - t * u)⁻¹ * r) = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_det_ne_zero hdp), Matrix.one_mul, sub_sub]
  have hfac₂ : (1 - (r * ((1 - d * p)⁻¹ * d * q * u)) * (1 - t * u)⁻¹) * (1 - t * u) =
      1 - (isotropicStar ζ υ).toBlocks₂₂ * u := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ (1 - t * u)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_det_of_det_ne_zero htu), Matrix.mul_one,
      toBlocks₂₂_isotropicStar]
    change 1 - t * u - r * ((1 - d * p)⁻¹ * d * q * u) = 1 - (t + r * d * (1 - p * d)⁻¹ * q) * u
    rw [Matrix.add_mul, sub_sub]; congr 2; simp only [← Matrix.mul_assoc, hd_comm]
  have hdet_prod : (1 - d * kreinShmulyan υ u).det * (1 - t * u).det =
      (1 - d * p).det * (1 - (isotropicStar ζ υ).toBlocks₂₂ * u).det := by
    rw [hfac₁, det_mul, mul_assoc, det_one_sub_mul_comm _ r, ← Matrix.mul_assoc r, ← det_mul, hfac₂]
  intro hzero; rw [hzero, zero_mul] at hdet_prod
  exact mul_ne_zero hdp hstar_det hdet_prod.symm

/-- For `ζ ∈ U(n + m)` and `υ ∈ U(m + k)` with `det(1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂) ≠ 0`, and
every `u` with `‖u‖ < 1`, `σ[ζ; σ[υ; u]] = σ[ζ ⊛ υ; u]`. -/
theorem kreinShmulyan_kreinShmulyan (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hυ : υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ)
    (hdet : (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂).det ≠ 0) (hu : ‖u‖ < 1) :
    kreinShmulyan ζ (kreinShmulyan υ u) = kreinShmulyan (isotropicStar ζ υ) u := by
  have htu := det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hυ hu
  have hdu := det_one_sub_toBlocks₂₂_mul_kreinShmulyan_ne_zero hζ hυ hdet hu
  have hstar := det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one
    (isotropicStar_mem_unitaryGroup hζ hυ hdet) hu
  apply colGraphSubspace_injective
  rw [← relApply_isotropicGraphRel_colGraphSubspace hdu,
    ← relApply_isotropicGraphRel_colGraphSubspace htu,
    ← relApply_relComp, relComp_isotropicGraphRel_eq hdet,
    relApply_isotropicGraphRel_colGraphSubspace hstar]

/-- Under `ζ ∈ U(n + m)`, `υ ∈ U(m + k)`, `det(1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂) ≠ 0`, and
`‖u‖ < 1`, both `det(1 - ζ.toBlocks₂₂ * σ[υ; u]) ≠ 0` and `σ[ζ; σ[υ; u]] = σ[ζ ⊛ υ; u]` hold. -/
theorem det_ne_zero_and_kreinShmulyan_kreinShmulyan (hζ : ζ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin m) ℂ)
    (hυ : υ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin k) ℂ)
    (hdet : (1 - υ.toBlocks₁₁ * ζ.toBlocks₂₂).det ≠ 0) (hu : ‖u‖ < 1) :
    (1 - ζ.toBlocks₂₂ * kreinShmulyan υ u).det ≠ 0 ∧
      kreinShmulyan ζ (kreinShmulyan υ u) = kreinShmulyan (isotropicStar ζ υ) u :=
  ⟨det_one_sub_toBlocks₂₂_mul_kreinShmulyan_ne_zero hζ hυ hdet hu,
    kreinShmulyan_kreinShmulyan hζ hυ hdet hu⟩
end Composition
end KreinShmulyan
end Papers.arxiv_2109_09168
