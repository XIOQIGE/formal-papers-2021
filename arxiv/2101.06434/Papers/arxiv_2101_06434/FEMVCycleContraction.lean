module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.FEMVCycle

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Level-Independent $r = 2$ V-Cycle Contraction (Section 5.5)

End-to-end level-independent V-cycle convergence and optimality theorems for quadratic
($\mathbb{Q}_2$) Lagrangian FEM block-circulant hierarchies in Section 5.5 (lines 1738–1809) of
Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `femVCycleTwoLevelSymbol`, `femVCycleTwoOperator`, `femVCycleTwoProlongation`: phase-shifted
  $r = 2$ Galerkin hierarchy on `blockCirculantVGrid (2 ^ t * k₀) 2` (`t ≥ L`) for both linear
  interpolation (`linInterpSymbol 2`) and the geometric FEM projector (`geomProjectorSymbol 2`).
* `exists_vcycle_contraction_lagrange_two_linInterp`,
  `exists_vcycle_contraction_lagrange_two_geom`: uniform level-independent V-cycle convergence
  `hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v < 1` and
  `(spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v < 1` across arbitrary depths
  `L ≥ 1` and grid sizes `2 ^ t * k₀` avoiding `2 ^ ℓ * θ₀ mod 2π` at each level `ℓ < L`
  (established via `hermitianOpNorm_mgmIterMatrix_blockCirculant_le`, Repaired Theorem 4.1B,
  and the uniform Galerkin projector bounds from `FEMVCycle.lean`).
* `exists_vcycle_contraction_lagrange_two_pi_div_three`: unconditional concrete instantiation at
  `θ₀ = Real.pi / 3` for all `k₀` with `¬ 3 ∣ k₀` (e.g. `k₀ = 1`) and all `L ≥ 1`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

section ReindexAndScalingHelpers

private lemma mulVec_reindex {α₁ α₂ β₁ β₂ : Type*} [Fintype α₂] [Fintype β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (M : Matrix α₁ α₂ ℂ) (x : β₂ → ℂ) (i : β₁) :
    (M.reindex e₁ e₂ *ᵥ x) i = (M *ᵥ (x ∘ e₂)) (e₁.symm i) := by
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e₂.symm]
  simp only [Equiv.apply_symm_apply]

private lemma reindex_mul {α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [Fintype α₂] [Fintype β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (e₃ : α₃ ≃ β₃)
    (A : Matrix α₁ α₂ ℂ) (B : Matrix α₂ α₃ ℂ) :
    A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  ext i k
  simp only [Matrix.mul_apply, reindex_apply, submatrix_apply]
  rw [← Equiv.sum_comp e₂.symm]

private lemma reindex_conjTranspose {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    (M : Matrix α β ℂ) :
    (M.reindex e₁ e₂)ᴴ = Mᴴ.reindex e₂ e₁ := by
  ext i j; simp [conjTranspose_apply]

private lemma reindex_one {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix α α ℂ).reindex e e = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma reindex_inv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (A.reindex e e)⁻¹ = A⁻¹.reindex e e := by
  have hdet : (A.reindex e e).det = A.det := by
    rw [show A.reindex e e = A.submatrix e.symm e.symm from rfl, det_submatrix_equiv_self]
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [reindex_mul, mul_nonsing_inv A hA, reindex_one]
  · have hAe : ¬ IsUnit (A.reindex e e).det := by rwa [hdet]
    rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_non_unit _ hA,
      Ring.inverse_non_unit _ hAe]
    ext i j; simp

private lemma reindex_smul {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ) (c : ℂ)
    (A : Matrix α β ℂ) :
    c • (A.reindex e₁ e₂) = (c • A).reindex e₁ e₂ := by ext i j; simp

private lemma reindex_sub {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    (A B : Matrix α β ℂ) :
    A.reindex e₁ e₂ - B.reindex e₁ e₂ = (A - B).reindex e₁ e₂ := by ext i j; simp

private lemma reindex_conjTranspose_mul_mul {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂]
    (e₁ : α₁ ≃ α₂) (P : Matrix α₁ β ℂ) (A : Matrix α₁ α₁ ℂ) :
    (P.reindex e₁ (Equiv.refl β))ᴴ * A.reindex e₁ e₁ * (P.reindex e₁ (Equiv.refl β)) =
      Pᴴ * A * P := by
  rw [reindex_conjTranspose, reindex_mul, reindex_mul]; ext i j; simp

private lemma reindex_mulVec_injective {α₁ α₂ β₁ β₂ : Type*} [Fintype α₂] [Fintype β₂]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) {M : Matrix α₁ α₂ ℂ}
    (hM : Function.Injective M.mulVec) : Function.Injective (M.reindex e₁ e₂).mulVec := by
  intro x y hxy
  have hMxy : M *ᵥ (x ∘ e₂) = M *ᵥ (y ∘ e₂) := by
    ext i
    have hi := congrFun hxy (e₁ i)
    rwa [mulVec_reindex, mulVec_reindex, e₁.symm_apply_apply] at hi
  have hcomp := hM hMxy
  ext j; simpa using congrFun hcomp (e₂.symm j)

private lemma opNorm_reindex_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖A.reindex e e‖ ≤ ‖A‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let x' : EuclideanSpace ℂ α := WithLp.toLp 2 (x.ofLp ∘ e)
  have hx' : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x', Function.comp_apply]
      exact Equiv.sum_comp e (fun i ↦ ‖x.ofLp i‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hy' :
      ‖toEuclideanCLM (n := β) (𝕜 := ℂ) (A.reindex e e) x‖ =
        ‖WithLp.toLp 2 (A *ᵥ x'.ofLp)‖ := by
    have hsq :
        ‖toEuclideanCLM (n := β) (𝕜 := ℂ) (A.reindex e e) x‖ ^ 2 =
          ‖WithLp.toLp 2 (A *ᵥ x'.ofLp)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : β, ((toEuclideanCLM (n := β) (𝕜 := ℂ) (A.reindex e e) x).ofLp i) =
          (A *ᵥ x'.ofLp) (e.symm i) := fun i ↦ by
        change (A.reindex e e *ᵥ x.ofLp) i = _
        exact mulVec_reindex e e A x.ofLp i
      simp_rw [hcoord]
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply, x']
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  change ‖toEuclideanCLM (n := β) (𝕜 := ℂ) (A.reindex e e) x‖ ≤ ‖A‖ * ‖x‖
  rw [hy', ← hx']
  exact l2_opNorm_mulVec A x'

private lemma opNorm_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖A.reindex e e‖ = ‖A‖ := by
  refine le_antisymm (opNorm_reindex_le e A) ?_
  have hback : (A.reindex e e).reindex e.symm e.symm = A := by ext i j; simp
  simpa only [hback] using opNorm_reindex_le e.symm (A.reindex e e)

private lemma posDef_reindex {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    {A : Matrix α α ℂ} (hA : A.PosDef) :
    (A.reindex e e).PosDef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, reindex_conjTranspose, hA.isHermitian.eq]
  · have hx' : x ∘ e ≠ 0 := fun h0 ↦ hx (funext fun j ↦ by simpa using congrFun h0 (e.symm j))
    have hre := hA.dotProduct_mulVec_pos hx'
    convert hre using 1
    simp only [dotProduct, mulVec, Pi.star_apply, reindex_apply, submatrix_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]

private lemma hermitianOpNorm_reindex_le_of_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e₁ : α ≃ β) {A : Matrix α α ℂ} (hA : A.PosDef)
    {M : Matrix α α ℂ} {σ : ℝ} (hσ : 0 ≤ σ) (hbd : hermitianOpNorm A M ≤ σ) :
    hermitianOpNorm (A.reindex e₁ e₁) (M.reindex e₁ e₁) ≤ σ := by
  have hAe_pd : (A.reindex e₁ e₁).PosDef := posDef_reindex e₁ hA
  rw [← Real.sqrt_sq hσ, hermitianOpNorm_le_sqrt_iff hAe_pd _ (sq_nonneg σ)]
  have hM := (hermitianOpNorm_le_sqrt_iff hA M (sq_nonneg σ)).mp (by rwa [Real.sqrt_sq hσ])
  intro x
  have hcomp : ∀ (X : Matrix α α ℂ) (v : β → ℂ),
      hermitianNormSq (X.reindex e₁ e₁) v = hermitianNormSq X (v ∘ e₁) := fun X v ↦ by
    simp only [hermitianNormSq_def, dotProduct, mulVec, Pi.star_apply, reindex_apply,
      submatrix_apply, Function.comp_apply]
    rw [← Equiv.sum_comp e₁]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp e₁]
    simp only [Equiv.symm_apply_apply]
  have hmul : (M.reindex e₁ e₁) *ᵥ x = (M *ᵥ (x ∘ e₁)) ∘ e₁.symm := by
    ext i; exact mulVec_reindex e₁ e₁ M x i
  rw [hcomp A _, hmul, hcomp A _]
  simpa [Function.comp_def] using hM (x ∘ e₁)

private lemma amgCoarseMatrix_reindex {α α' β β' : Type*} [Fintype α] [Fintype α']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α α ℂ) (P : Matrix α β ℂ) :
    amgCoarseMatrix (P.reindex e₁ e₂)ᴴ (A.reindex e₁ e₁) (P.reindex e₁ e₂) =
      (amgCoarseMatrix Pᴴ A P).reindex e₂ e₂ := by
  rw [amgCoarseMatrix_def, amgCoarseMatrix_def, reindex_conjTranspose, reindex_mul, reindex_mul]

private lemma galerkinProjector_reindex {α α' β β' : Type*} [Fintype α] [Fintype α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α α ℂ) (P : Matrix α β ℂ) :
    galerkinProjector (A.reindex e₁ e₁) (P.reindex e₁ e₂) =
      (galerkinProjector A P).reindex e₁ e₁ := by
  rw [galerkinProjector_def, galerkinProjector_def, amgCoarseCorrection_def,
    amgCoarseCorrection_def, amgCoarseMatrix_reindex, reindex_inv, reindex_mul,
    reindex_conjTranspose, reindex_mul, reindex_mul]

private lemma tgmIterMatrix_reindex {α α' β β' : Type*} [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α α ℂ) (ω : ℝ) (P : Matrix α β ℂ) :
    tgmIterMatrix (A.reindex e₁ e₁) (1 - ((ω : ℝ) : ℂ) • A.reindex e₁ e₁) 1
      (1 - ((ω : ℝ) : ℂ) • A.reindex e₁ e₁) 1 (P.reindex e₁ e₂) =
      (tgmIterMatrix A (1 - ((ω : ℝ) : ℂ) • A) 1 (1 - ((ω : ℝ) : ℂ) • A) 1 P).reindex e₁ e₁ := by
  rw [tgmIterMatrix_one_one, tgmIterMatrix_one_one, amgErrorPropagation_def,
    amgErrorPropagation_def, amgCoarseCorrection_def, amgCoarseCorrection_def,
    amgCoarseMatrix_reindex, reindex_inv, reindex_mul, reindex_conjTranspose, reindex_mul,
    reindex_mul, ← reindex_one e₁, reindex_sub, reindex_smul, reindex_sub, reindex_mul, reindex_mul]

private lemma tgmIterMatrix_smul_inv_smul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (s : ℝ) (hs : 0 < s) (A : Matrix α α ℂ) (ω : ℝ)
    (P : Matrix α β ℂ) (hAc_unit : IsUnit (amgCoarseMatrix Pᴴ A P).det) :
    tgmIterMatrix ((s : ℂ) • A) (1 - ((s⁻¹ * ω : ℝ) : ℂ) • ((s : ℂ) • A)) 1
      (1 - ((s⁻¹ * ω : ℝ) : ℂ) • ((s : ℂ) • A)) 1 P =
      tgmIterMatrix A (1 - ((ω : ℝ) : ℂ) • A) 1 (1 - ((ω : ℝ) : ℂ) • A) 1 P := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hV : ((s⁻¹ * ω : ℝ) : ℂ) • ((s : ℂ) • A) = ((ω : ℝ) : ℂ) • A := by
    rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_comm ((s : ℂ)⁻¹), mul_assoc,
      inv_mul_cancel₀ hs_ne, mul_one]
  have hE : amgErrorPropagation Pᴴ ((s : ℂ) • A) P = amgErrorPropagation Pᴴ A P := by
    have hAc : amgCoarseMatrix Pᴴ ((s : ℂ) • A) P = (s : ℂ) • amgCoarseMatrix Pᴴ A P := by
      rw [amgCoarseMatrix_def, amgCoarseMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
    have hAc_inv : ((s : ℂ) • amgCoarseMatrix Pᴴ A P)⁻¹ =
        (s : ℂ)⁻¹ • (amgCoarseMatrix Pᴴ A P)⁻¹ :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
          Matrix.mul_nonsing_inv _ hAc_unit])
    rw [amgErrorPropagation_def, amgErrorPropagation_def, amgCoarseCorrection_def,
      amgCoarseCorrection_def, hAc, hAc_inv, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  rw [tgmIterMatrix_one_one, tgmIterMatrix_one_one, hV, hE]

private lemma hermitianOpNorm_smul_left {α : Type*} [Fintype α] [DecidableEq α]
    (s : ℝ) (hs : 0 < s) {A : Matrix α α ℂ} (hA : A.PosDef) (M : Matrix α α ℂ) :
    hermitianOpNorm ((s : ℂ) • A) M = hermitianOpNorm A M := by
  have hs_nn : (0 : ℝ) ≤ s := hs.le
  have hs_ne : s ≠ 0 := hs.ne'
  have hA_smul : ((s : ℂ) • A).PosDef :=
    hA.smul (RCLike.pos_iff.mpr ⟨hs, by simp⟩)
  have hnorm_eq : ∀ σ : ℝ, 0 ≤ σ →
      (hermitianOpNorm ((s : ℂ) • A) M ≤ σ ↔ hermitianOpNorm A M ≤ σ) := fun σ hσ ↦ by
    rw [← Real.sqrt_sq hσ, hermitianOpNorm_le_sqrt_iff hA_smul M (sq_nonneg σ),
      hermitianOpNorm_le_sqrt_iff hA M (sq_nonneg σ)]
    refine forall_congr' fun x ↦ ?_
    have hns : ∀ v : α → ℂ, hermitianNormSq ((s : ℂ) • A) v = s * hermitianNormSq A v := fun v ↦ by
      rw [hermitianNormSq_def, hermitianNormSq_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
      change ((s : ℂ) * (star v ⬝ᵥ A *ᵥ v)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hns, hns]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le
      have h_id : ∀ y : ℝ, s⁻¹ * (s * y) = y := fun y ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
      rw [h_id, ← mul_assoc, mul_comm s⁻¹ (σ ^ 2), mul_assoc, h_id] at h1
      exact h1
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h hs_nn
      linarith
  exact le_antisymm
    ((hnorm_eq _ (hermitianOpNorm_nonneg A M)).mpr le_rfl)
    ((hnorm_eq _ (hermitianOpNorm_nonneg ((s : ℂ) • A) M)).mp le_rfl)

private lemma galerkinProjector_smul_left' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (s : ℝ) (hs : 0 < s) (A : Matrix m m ℂ) (P : Matrix m n ℂ)
    (hAc_unit : IsUnit (amgCoarseMatrix Pᴴ A P).det) :
    galerkinProjector ((s : ℂ) • A) P = galerkinProjector A P := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hAc : amgCoarseMatrix Pᴴ ((s : ℂ) • A) P = (s : ℂ) • amgCoarseMatrix Pᴴ A P := by
    rw [amgCoarseMatrix_def, amgCoarseMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
  have hAc_inv : ((s : ℂ) • amgCoarseMatrix Pᴴ A P)⁻¹ =
      (s : ℂ)⁻¹ • (amgCoarseMatrix Pᴴ A P)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
        Matrix.mul_nonsing_inv _ hAc_unit])
  rw [galerkinProjector_def, galerkinProjector_def, amgCoarseCorrection_def,
    amgCoarseCorrection_def, hAc, hAc_inv, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]

private lemma not_surjective_circulantProjector {d k : ℕ} [NeZero d] [NeZero k]
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    ¬ Function.Surjective (circulantProjector k p).mulVec := by
  intro hsurj
  let e₂ : Fin (2 * k) × Fin d ≃ Fin (2 * k * d) := finProdFinEquiv
  let e₁ : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
  let L : (Fin (k * d) → ℂ) →ₗ[ℂ] (Fin (2 * k * d) → ℂ) :=
    { toFun := fun x i ↦ ((circulantProjector k p).mulVec (x ∘ e₁)) (e₂.symm i)
      map_add' := fun x y ↦ by
        ext i; simp only [Pi.add_apply]
        have hc : (x + y) ∘ e₁ = x ∘ e₁ + y ∘ e₁ := rfl
        rw [hc, mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have hc : (c • x) ∘ e₁ = c • (x ∘ e₁) := rfl
        rw [hc, mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hL_surj : Function.Surjective L := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (y ∘ e₂)
    refine ⟨x ∘ e₁.symm, funext fun i ↦ ?_⟩
    change ((circulantProjector k p).mulVec ((x ∘ e₁.symm) ∘ e₁)) (e₂.symm i) = y i
    have hcomp : (x ∘ e₁.symm) ∘ e₁ = x := by ext j; simp
    rw [hcomp, hx, Function.comp_apply, e₂.apply_symm_apply]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hL_surj
  simp only [Module.finrank_fin_fun] at hdim
  have hkd_pos : 0 < k * d := Nat.mul_pos (NeZero.pos k) (NeZero.pos d)
  nlinarith

end ReindexAndScalingHelpers

section VCycleContractionDegreeTwo

private lemma blockCirculantVGrid_size_eq (t k₀ ℓ : ℕ) (ht : ℓ ≤ t) :
    2 ^ t * k₀ / 2 ^ ℓ = 2 ^ (t - ℓ) * k₀ := by
  rw [show 2 ^ t * k₀ = 2 ^ ℓ * (2 ^ (t - ℓ) * k₀) by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht]]
  exact Nat.mul_div_right _ (pow_pos two_pos ℓ)

/-- Grid-size divisibility `2 * (2 ^ t * k₀ / 2 ^ (ℓ + 1)) = 2 ^ t * k₀ / 2 ^ ℓ` for `ℓ + 1 ≤ t`.
-/
theorem blockCirculantVGrid_two_mul_succ (t k₀ ℓ : ℕ) (ht : ℓ + 1 ≤ t) :
    2 * (2 ^ t * k₀ / 2 ^ (ℓ + 1)) = 2 ^ t * k₀ / 2 ^ ℓ := by
  rw [blockCirculantVGrid_size_eq t k₀ (ℓ + 1) ht, blockCirculantVGrid_size_eq t k₀ ℓ (by omega),
    ← mul_assoc]
  congr 1
  have hpow : t - ℓ = (t - (ℓ + 1)) + 1 := by omega
  rw [hpow, pow_succ']

/-- Shifted level symbol for the degree `r = 2` V-cycle hierarchy:
* for `useGeom = true`: `(2⁻¹)^ℓ • lagrangeStiffnessSymbol 2 (θ - 2^ℓ * θ₀)` at every level `ℓ`;
* for `useGeom = false`: `lagrangeStiffnessSymbol 2 (θ - θ₀)` at `ℓ = 0`, and
  `(2 ^ (ℓ - 1)) • femCoarseStiffnessSymbolTwo (θ - 2^ℓ * θ₀)` at levels `ℓ ≥ 1`. -/
@[expose] noncomputable def femVCycleTwoLevelSymbol (useGeom : Bool) (θ₀ : ℝ) (ℓ : ℕ) (θ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if useGeom then
    (((2 : ℝ)⁻¹ ^ ℓ : ℝ) : ℂ) • lagrangeStiffnessSymbol 2 (θ - (2 : ℝ) ^ ℓ * θ₀)
  else if ℓ = 0 then
    lagrangeStiffnessSymbol 2 (θ - θ₀)
  else
    (((2 : ℝ) ^ (ℓ - 1) : ℝ) : ℂ) • femCoarseStiffnessSymbolTwo (θ - (2 : ℝ) ^ ℓ * θ₀)

/-- Unfolded definition of `femVCycleTwoLevelSymbol`. -/
theorem femVCycleTwoLevelSymbol_def (useGeom : Bool) (θ₀ : ℝ) (ℓ : ℕ) (θ : ℝ) :
    femVCycleTwoLevelSymbol useGeom θ₀ ℓ θ =
      if useGeom then
        (((2 : ℝ)⁻¹ ^ ℓ : ℝ) : ℂ) • lagrangeStiffnessSymbol 2 (θ - (2 : ℝ) ^ ℓ * θ₀)
      else if ℓ = 0 then
        lagrangeStiffnessSymbol 2 (θ - θ₀)
      else
        (((2 : ℝ) ^ (ℓ - 1) : ℝ) : ℂ) • femCoarseStiffnessSymbolTwo (θ - (2 : ℝ) ^ ℓ * θ₀) := rfl

/-- Shifted block-circulant matrix hierarchy `A ℓ` on `blockCirculantVGrid (2 ^ t * k₀) 2 ℓ`. -/
@[expose] noncomputable def femVCycleTwoOperator (useGeom : Bool) (θ₀ : ℝ) (t k₀ ℓ : ℕ) :
    Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) ℂ :=
  blockCirculant (2 ^ t * k₀ / 2 ^ ℓ) (femVCycleTwoLevelSymbol useGeom θ₀ ℓ)

/-- Shifted block-circulant cutting-projector hierarchy `P ℓ` on
`blockCirculantVGrid (2 ^ t * k₀) 2` (for `ℓ + 1 ≤ t`, reindexed via
`blockCirculantVGrid_two_mul_succ`; zero otherwise). -/
@[expose] noncomputable def femVCycleTwoProlongation (useGeom : Bool) (θ₀ : ℝ) (t k₀ ℓ : ℕ) :
    Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ)
      (blockCirculantVGrid (2 ^ t * k₀) 2 (ℓ + 1)) ℂ :=
  let p : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
    if useGeom then geomProjectorSymbol 2 (θ - (2 : ℝ) ^ ℓ * θ₀)
    else linInterpSymbol 2 (θ - (2 : ℝ) ^ ℓ * θ₀)
  if ht : ℓ + 1 ≤ t then
    (circulantProjector (2 ^ t * k₀ / 2 ^ (ℓ + 1)) p).reindex
      (Equiv.prodCongr (finCongr (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht)) (Equiv.refl _))
      (Equiv.refl _)
  else 0

private lemma coarseSymbol_femVCycleTwoLevelSymbol (useGeom : Bool) (θ₀ : ℝ) (ℓ : ℕ) (θ : ℝ) :
    let p : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
      if useGeom then geomProjectorSymbol 2 (t - (2 : ℝ) ^ ℓ * θ₀)
      else linInterpSymbol 2 (t - (2 : ℝ) ^ ℓ * θ₀)
    coarseSymbol (femVCycleTwoLevelSymbol useGeom θ₀ ℓ) p θ =
      femVCycleTwoLevelSymbol useGeom θ₀ (ℓ + 1) θ := by
  dsimp only
  have hhalf : θ / 2 - (2 : ℝ) ^ ℓ * θ₀ = (θ - (2 : ℝ) ^ (ℓ + 1) * θ₀) / 2 := by
    rw [pow_succ]; ring
  have hhalf_pi : θ / 2 + Real.pi - (2 : ℝ) ^ ℓ * θ₀ =
      (θ - (2 : ℝ) ^ (ℓ + 1) * θ₀) / 2 + Real.pi := by
    rw [pow_succ]; ring
  have h2half : 2 * ((θ - (2 : ℝ) ^ (ℓ + 1) * θ₀) / 2) = θ - (2 : ℝ) ^ (ℓ + 1) * θ₀ := by ring
  have hsmul : ∀ (c : ℂ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ),
      M₁ᴴ * (c • M₂) * M₁ = c • (M₁ᴴ * M₂ * M₁) := fun c M₁ M₂ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  by_cases hG : useGeom
  · simp only [femVCycleTwoLevelSymbol_def, hG, ↓reduceIte, coarseSymbol_def]
    rw [hhalf, hhalf_pi]
    have hcs := coarseSymbol_lagrangeStiffnessSymbol_two_geom ((θ - (2 : ℝ) ^ (ℓ + 1) * θ₀) / 2)
    rw [coarseSymbol_def, h2half] at hcs
    rw [hsmul, hsmul, ← smul_add, smul_comm (2⁻¹ : ℂ), hcs, smul_smul, pow_succ]
    congr 1; push_cast; ring
  · rcases ℓ with _ | m
    · rw [coarseSymbol_def]
      have hLHS : femVCycleTwoLevelSymbol false θ₀ 0 =
          fun x ↦ lagrangeStiffnessSymbol 2 (x - θ₀) := by
        funext x; simp [femVCycleTwoLevelSymbol_def]
      have hRHS : femVCycleTwoLevelSymbol false θ₀ 1 (θ) =
          femCoarseStiffnessSymbolTwo (θ - (2 : ℝ) ^ 1 * θ₀) := by
        simp [femVCycleTwoLevelSymbol_def]
      have hG_f : useGeom = false := Bool.eq_false_iff.mpr hG
      subst hG_f
      simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul, hLHS, hRHS]
      have hcs := coarseSymbol_lagrangeStiffnessSymbol_two_linInterp ((θ - 2 * θ₀) / 2)
      rw [coarseSymbol_def, show 2 * ((θ - 2 * θ₀) / 2) = θ - 2 * θ₀ by ring] at hcs
      have heq1 : θ / 2 - θ₀ = (θ - 2 * θ₀) / 2 := by ring
      have heq2 : θ / 2 + Real.pi - θ₀ = (θ - 2 * θ₀) / 2 + Real.pi := by ring
      rw [heq1, heq2, hcs, pow_one]
    · have hG_f : useGeom = false := Bool.eq_false_iff.mpr hG
      subst hG_f
      have hLHS : femVCycleTwoLevelSymbol false θ₀ (m + 1) =
          fun x ↦ (((2 : ℝ) ^ m : ℝ) : ℂ) •
            femCoarseStiffnessSymbolTwo (x - (2 : ℝ) ^ (m + 1) * θ₀) := by
        funext x; simp [femVCycleTwoLevelSymbol_def]
      have hRHS : femVCycleTwoLevelSymbol false θ₀ (m + 2) θ =
          (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) •
            femCoarseStiffnessSymbolTwo (θ - (2 : ℝ) ^ (m + 2) * θ₀) := by
        simp [femVCycleTwoLevelSymbol_def]
      rw [coarseSymbol_def]
      simp only [Bool.false_eq_true, ↓reduceIte, hLHS, hRHS]
      rw [hhalf, hhalf_pi]
      have hcs := coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp
        ((θ - (2 : ℝ) ^ (m + 1 + 1) * θ₀) / 2)
      rw [coarseSymbol_def, h2half] at hcs
      rw [hsmul, hsmul, ← smul_add, smul_comm (2⁻¹ : ℂ), hcs, smul_smul, pow_succ]
      congr 1; push_cast; ring

private lemma blockCirculant_reindex_eq (m n : ℕ) (hmn : m = n) {d : ℕ}
    (g : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    blockCirculant n g =
      (blockCirculant m g).reindex (Equiv.prodCongr (finCongr hmn) (Equiv.refl _))
        (Equiv.prodCongr (finCongr hmn) (Equiv.refl _)) := by
  subst hmn; rfl

private lemma femVCycleTwo_galerkin (useGeom : Bool) (θ₀ : ℝ) {t k₀ ℓ : ℕ} [NeZero k₀]
    (ht : ℓ + 1 ≤ t) :
    femVCycleTwoOperator useGeom θ₀ t k₀ (ℓ + 1) =
      amgCoarseMatrix (femVCycleTwoProlongation useGeom θ₀ t k₀ ℓ)ᴴ
        (femVCycleTwoOperator useGeom θ₀ t k₀ ℓ)
        (femVCycleTwoProlongation useGeom θ₀ t k₀ ℓ) := by
  have hk_ne : 2 ^ t * k₀ / 2 ^ (ℓ + 1) ≠ 0 := by
    rw [blockCirculantVGrid_size_eq t k₀ (ℓ + 1) ht]
    exact Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (NeZero.ne k₀)
  have : NeZero (2 ^ t * k₀ / 2 ^ (ℓ + 1)) := ⟨hk_ne⟩
  let k : ℕ := 2 ^ t * k₀ / 2 ^ (ℓ + 1)
  let e : Fin (2 * k) × Fin 2 ≃ blockCirculantVGrid (2 ^ t * k₀) 2 ℓ :=
    Equiv.prodCongr (finCongr (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht)) (Equiv.refl _)
  let p : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦
    if useGeom then geomProjectorSymbol 2 (t - (2 : ℝ) ^ ℓ * θ₀)
    else linInterpSymbol 2 (t - (2 : ℝ) ^ ℓ * θ₀)
  have hP_eq : femVCycleTwoProlongation useGeom θ₀ t k₀ ℓ =
      (circulantProjector k p).reindex e (Equiv.refl _) := by
    simp only [femVCycleTwoProlongation, ht, ↓reduceDIte, k, p, e]
  have hA_eq : femVCycleTwoOperator useGeom θ₀ t k₀ ℓ =
      (blockCirculant (2 * k) (femVCycleTwoLevelSymbol useGeom θ₀ ℓ)).reindex e e :=
    blockCirculant_reindex_eq (2 * k) (2 ^ t * k₀ / 2 ^ ℓ)
      (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht) (femVCycleTwoLevelSymbol useGeom θ₀ ℓ)
  rw [hP_eq, hA_eq, amgCoarseMatrix_def, reindex_conjTranspose_mul_mul e,
    conjTranspose_circulantProjector_mul_blockCirculant k _ p]
  dsimp only [femVCycleTwoOperator, k]
  congr 1; funext θ; exact (coarseSymbol_femVCycleTwoLevelSymbol useGeom θ₀ ℓ θ).symm

private lemma femCoarse_rayleigh_bounds_shifted (ϕ : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ : ℝ,
      RCLike.re (star (femUnitOnes 2) ⬝ᵥ ((1 - symbolProjector
        (fun t ↦ linInterpSymbol 2 (t - ϕ)) θ) *ᵥ femUnitOnes 2)) ≤
        C₀ * (2 - 2 * Real.cos (θ - ϕ)) := by
  have hp_trig := (isTrigPolySymbol_linInterpSymbol 2).shift (-ϕ)
  have hp_i : SatisfiesSymbolConditionI (fun t ↦ linInterpSymbol 2 (t - ϕ)) :=
    (satisfiesSymbolConditionI_iff _).mpr fun θ ↦ by
      simpa [symbolGram_def, add_sub_right_comm] using
        (satisfiesSymbolConditionI_iff _).mp (satisfiesSymbolConditionI_linInterpSymbol 2) (θ - ϕ)
  have hp0 : linInterpSymbol 2 (ϕ - ϕ) *ᵥ femUnitOnes 2 = (4 : ℂ) • femUnitOnes 2 := by
    rw [sub_self, femUnitOnes_def, mulVec_smul,
      show (1 : Fin 2 → ℂ) = fun _ ↦ 1 from rfl, linInterpSymbol_zero_mulVec_one, smul_comm]
  have hppi : linInterpSymbol 2 (ϕ + Real.pi - ϕ) *ᵥ femUnitOnes 2 = 0 := by
    rw [show ϕ + Real.pi - ϕ = Real.pi by ring, femUnitOnes_def, mulVec_smul,
      show (1 : Fin 2 → ℂ) = fun _ ↦ 1 from rfl, linInterpSymbol_pi_mulVec_one, smul_zero]
  exact re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos hp_trig hp_i
    (norm_femUnitOnes 2) hp0 hppi

private lemma lagrange_geom_rayleigh_bounds_shifted (ϕ : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ : ℝ,
      RCLike.re (star (femUnitOnes 2) ⬝ᵥ ((1 - symbolProjector
        (fun t ↦ geomProjectorSymbol 2 (t - ϕ)) θ) *ᵥ femUnitOnes 2)) ≤
        C₀ * (2 - 2 * Real.cos (θ - ϕ)) := by
  have hp_trig := (isTrigPolySymbol_geomProjectorSymbol 2).shift (-ϕ)
  have hp_i : SatisfiesSymbolConditionI (fun t ↦ geomProjectorSymbol 2 (t - ϕ)) :=
    (satisfiesSymbolConditionI_iff _).mpr fun θ ↦ by
      simpa [symbolGram_def, add_sub_right_comm] using
        (satisfiesSymbolConditionI_iff _).mp
          (satisfiesSymbolConditionI_geomProjectorSymbol 2) (θ - ϕ)
  have hp0 : geomProjectorSymbol 2 (ϕ - ϕ) *ᵥ femUnitOnes 2 = (2 : ℂ) • femUnitOnes 2 := by
    rw [sub_self, femUnitOnes_def, mulVec_smul, geomProjectorSymbol_zero_mulVec_one, smul_comm]
  have hppi : geomProjectorSymbol 2 (ϕ + Real.pi - ϕ) *ᵥ femUnitOnes 2 = 0 := by
    rw [show ϕ + Real.pi - ϕ = Real.pi by ring, femUnitOnes_def, mulVec_smul,
      geomProjectorSymbol_pi_mulVec_one, smul_zero]
  exact re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos hp_trig hp_i
    (norm_femUnitOnes 2) hp0 hppi

private lemma symbolProjector_shift {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (ϕ θ : ℝ) :
    symbolProjector (fun t ↦ p (t - ϕ)) θ = symbolProjector p (θ - ϕ) := by
  rw [symbolProjector_def, symbolProjector_def, symbolGram_def, symbolGram_def, add_sub_right_comm]

private lemma vCycleSymbolProjector_shift {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (ϕ θ : ℝ) :
    vCycleSymbolProjector (fun t ↦ f (t - ϕ)) (fun t ↦ p (t - ϕ)) θ =
      vCycleSymbolProjector f p (θ - ϕ) := by
  have hcol : aliasingBlockCol (fun t ↦ p (t - ϕ)) θ = aliasingBlockCol p (θ - ϕ) := by
    ext ⟨b, α⟩ β
    fin_cases b <;> simp [aliasingBlockCol_apply, add_sub_right_comm]
  have hdiag : aliasingBlockDiag (fun t ↦ f (t - ϕ)) θ = aliasingBlockDiag f (θ - ϕ) := by
    ext ⟨b₁, α⟩ ⟨b₂, β⟩
    by_cases hb : b₁ = b₂
    · subst hb; fin_cases b₁ <;> simp [aliasingBlockDiag_apply, add_sub_right_comm]
    · simp [aliasingBlockDiag_apply, hb]
  have hcs : coarseSymbol (fun t ↦ f (t - ϕ)) (fun t ↦ p (t - ϕ)) (2 * θ) =
      coarseSymbol f p (2 * (θ - ϕ)) := by
    rw [coarseSymbol_def, coarseSymbol_def, show 2 * θ / 2 = θ by ring,
      show 2 * (θ - ϕ) / 2 = θ - ϕ by ring, add_sub_right_comm]
  rw [vCycleSymbolProjector_def, vCycleSymbolProjector_def, hcol, hdiag, hcs]

private lemma fourierGridPoint_avoid_succ_of_avoid {k : ℕ} {ϕ : ℝ}
    (havoid : ∀ (j : Fin (2 * k)) (m : ℤ),
      fourierGridPoint (2 * k) j ≠ ϕ + (m : ℝ) * (2 * Real.pi))
    (i : Fin k) (m' : ℤ) :
    fourierGridPoint k i ≠ 2 * ϕ + (m' : ℝ) * (2 * Real.pi) := by
  intro heq
  rcases Int.even_or_odd' m' with ⟨q, rfl | rfl⟩
  · have h2 := havoid ⟨i.val, by omega⟩ q
    apply h2
    have hdiv := fourierGridPoint_div_two i
    have hcast : ((2 * q : ℤ) : ℝ) = 2 * (q : ℝ) := by push_cast; ring
    rw [hcast] at heq
    linarith
  · have h2 := havoid ⟨i.val + k, by omega⟩ (q + 1)
    apply h2
    have hdiv := fourierGridPoint_div_two i
    have hpi := fourierGridPoint_add_half i
    have hcast : ((2 * q + 1 : ℤ) : ℝ) = 2 * (q : ℝ) + 1 := by push_cast; ring
    have hcast' : ((q + 1 : ℤ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
    rw [hcast] at heq
    rw [hcast', hpi]
    linarith

private lemma loewner_one_sub_symbolProjector_of_approxProperty {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_psd : ∀ θ, (f θ).PosSemidef)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p (2 * Real.pi))
    (hp_i : SatisfiesSymbolConditionI p) {γ : ℝ}
    (happrox : ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ) :
    ∀ θ : ℝ, 1 - symbolProjector p θ ≤ ((γ : ℝ) : ℂ) • f θ := by
  have hgrid : ∀ (k : ℕ) [NeZero k] (i : Fin k),
      1 - symbolProjector p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) ≤
        ((γ : ℝ) : ℂ) • f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) ∧
      1 - symbolProjector p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi) ≤
        ((γ : ℝ) : ℂ) • f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi) := by
    intro k _ i
    have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne k)⟩
    have hA_herm : (blockCirculant (2 * k) f).IsHermitian :=
      (isHermitian_blockCirculant_iff (2 * k) f).mpr fun j ↦ (hf_psd _).isHermitian
    have hlo := (satisfiesApproxProperty_iff_loewner hA_herm
      (hp_i.injective_circulantProjector k)).mp (happrox k) |>.2
    have hres := (loewner_circulantProjector_iff_aliasingProjectorResidual k f hp_i γ).mp hlo i
    let E₀ : Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
      of fun (b, α) β ↦ if b = 0 ∧ α = β then 1 else 0
    let E₁ : Matrix (Fin 2 × Fin d) (Fin d) ℂ :=
      of fun (b, α) β ↦ if b = 1 ∧ α = β then 1 else 0
    have hsub_block : ∀ (E : Matrix (Fin 2 × Fin d) (Fin d) ℂ) (b₀ : Fin 2)
        (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ),
        (∀ b α β, E (b, α) β = if b = b₀ ∧ α = β then 1 else 0) →
        Eᴴ * M * E = of fun α β ↦ M (b₀, α) (b₀, β) := fun E b₀ M hE ↦ by
      ext α β
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single β]
        · simp only [hE, and_self, ↓reduceIte, mul_one, Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b₀]
          · rw [Finset.sum_eq_single α]
            · simp [conjTranspose_apply, hE]
            · intro γ _ hγ; simp [conjTranspose_apply, hE, hγ]
            · intro h; exact absurd (Finset.mem_univ α) h
          · intro b _ hb; exact Finset.sum_eq_zero fun γ _ ↦ by simp [conjTranspose_apply, hE, hb]
          · intro h; exact absurd (Finset.mem_univ b₀) h
        · intro γ _ hγ; simp [hE, hγ]
        · intro h; exact absurd (Finset.mem_univ β) h
      · intro b _ hb; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hE, hb]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    have hle_conj : ∀ (E : Matrix (Fin 2 × Fin d) (Fin d) ℂ)
        {X Y : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ}, X ≤ Y → Eᴴ * X * E ≤ Eᴴ * Y * E :=
      fun E X Y hXY ↦ by
        rw [Matrix.le_iff] at hXY ⊢
        rw [show Eᴴ * Y * E - Eᴴ * X * E = Eᴴ * (Y - X) * E by rw [Matrix.mul_sub, Matrix.sub_mul]]
        exact hXY.conjTranspose_mul_mul_same E
    refine ⟨?_, ?_⟩
    · have h0 := hle_conj E₀ hres
      have hL0 : E₀ᴴ * aliasingProjectorResidual p
            (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) * E₀ =
          1 - symbolProjector p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) := by
        rw [hsub_block E₀ 0 _ (fun _ _ _ ↦ rfl)]
        ext α β; exact aliasingProjectorResidual_zero_zero p _ α β
      have hR0 : E₀ᴴ * (((γ : ℝ) : ℂ) • aliasingBlockDiag f
            (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)) * E₀ =
          ((γ : ℝ) : ℂ) • f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hsub_block E₀ 0 _ (fun _ _ _ ↦ rfl)]
        ext α β; simp [aliasingBlockDiag_apply]
      rwa [hL0, hR0] at h0
    · have h1 := hle_conj E₁ hres
      have hL1 : E₁ᴴ * aliasingProjectorResidual p
            (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) * E₁ =
          1 - symbolProjector p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi) := by
        rw [hsub_block E₁ 1 _ (fun _ _ _ ↦ rfl)]
        ext α β; exact aliasingProjectorResidual_one_one hp_per _ α β
      have hR1 : E₁ᴴ * (((γ : ℝ) : ℂ) • aliasingBlockDiag f
            (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)) * E₁ =
          ((γ : ℝ) : ℂ) • f (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ + Real.pi) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hsub_block E₁ 1 _ (fun _ _ _ ↦ rfl)]
        ext α β; simp [aliasingBlockDiag_apply]
      rwa [hL1, hR1] at h1
  intro θ
  have hdiff_herm : (((γ : ℝ) : ℂ) • f θ - (1 - symbolProjector p θ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hf_psd θ).isHermitian.eq, (posSemidef_one_sub_symbolProjector hp_i θ).isHermitian.eq]
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hdiff_herm, fun w ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · let φ : ℝ → ℝ := fun t ↦ RCLike.re (star w ⬝ᵥ ((((γ : ℝ) : ℂ) • f t -
      (1 - symbolProjector p t)) *ᵥ w))
    have hs_per : Function.Periodic (symbolProjector p) (2 * Real.pi) := fun t ↦ by
      rw [symbolProjector_def, symbolProjector_def, hp_per t, symbolGram_def, symbolGram_def,
        hp_per t, show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring,
        hp_per (t + Real.pi)]
    have hφ_per : Function.Periodic φ (2 * Real.pi) := fun t ↦ by
      dsimp only [φ]; rw [hf_per t, hs_per t]
    have hφ_cont : Continuous φ := by
      have hs_cont : Continuous (symbolProjector p) := continuous_symbolProjector hp_cont hp_i
      have hmat : Continuous fun t ↦ ((γ : ℝ) : ℂ) • f t - (1 - symbolProjector p t) :=
        (hf_cont.const_smul ((γ : ℝ) : ℂ)).sub (continuous_const.sub hs_cont)
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, mulVec]
      exact continuous_finsetSum _ fun α _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun β _ ↦ (hmat.matrix_elem α β).mul continuous_const)
    have hφ_shift : ∀ (offset : ℝ)
        (hstep : ∀ n i, 0 ≤ φ (fourierGridPoint (2 * (n + 1)) i + offset)),
        ∀ t ∈ Set.Ico 0 Real.pi, 0 ≤ φ (t + offset) := fun offset hstep t ht ↦ by
      let idx : ℕ → ℕ := fun n ↦ min n ⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊
      have hidx_lt : ∀ n : ℕ, idx n < 2 * (n + 1) := fun n ↦ by
        have hle : idx n ≤ n := min_le_left _ _; omega
      let seq : ℕ → ℝ := fun n ↦ fourierGridPoint (2 * (n + 1)) ⟨idx n, hidx_lt n⟩ + offset
      have hseq_nn : ∀ n : ℕ, 0 ≤ φ (seq n) := fun n ↦ hstep n ⟨idx n, hidx_lt n⟩
      have hseq_tend : Tendsto seq atTop (𝓝 (t + offset)) := by
        have hsub_tend : Tendsto (fun n : ℕ ↦ (idx n : ℝ) / ((n : ℝ) + 1) * Real.pi - t)
            atTop (𝓝 0) := by
          have hbound : ∀ n : ℕ, ‖(idx n : ℝ) / ((n : ℝ) + 1) * Real.pi - t‖ ≤
              Real.pi / ((n : ℝ) + 1) := fun n ↦ by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have ht_div_nn : 0 ≤ t / Real.pi := div_nonneg ht.1 Real.pi_pos.le
            have ht_div_lt : t / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr ht.2
            have hfl_lt : ⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ < n + 1 := by
              rw [Nat.floor_lt (mul_nonneg ht_div_nn hn1.le)]
              calc (t / Real.pi) * ((n : ℝ) + 1) < 1 * ((n : ℝ) + 1) :=
                    mul_lt_mul_of_pos_right ht_div_lt hn1
                _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
            have hidx_eq : idx n = ⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ :=
              min_eq_right (Nat.lt_succ_iff.mp hfl_lt)
            rw [hidx_eq]
            have hfl_le : (⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ : ℝ) ≤
                (t / Real.pi) * ((n : ℝ) + 1) := Nat.floor_le (mul_nonneg ht_div_nn hn1.le)
            have hlt_fl : (t / Real.pi) * ((n : ℝ) + 1) <
                (⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have hdiff : |(⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) * Real.pi -
                t| ≤ Real.pi / ((n : ℝ) + 1) := by
              rw [abs_le]
              constructor
              · have h1 : (t / Real.pi) * ((n : ℝ) + 1) - 1 <
                    (⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ : ℝ) := by linarith
                have h2 := div_lt_div_of_pos_right h1 hn1
                have h3 := mul_lt_mul_of_pos_right h2 Real.pi_pos
                have hpi_ne := Real.pi_pos.ne'
                field_simp [hn1.ne', hpi_ne] at h3 ⊢; linarith
              · have h2 := div_le_div_of_nonneg_right hfl_le hn1.le
                have h3 := mul_le_mul_of_nonneg_right h2 Real.pi_pos.le
                have hpi_ne := Real.pi_pos.ne'
                have hmul :
                    (⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) * Real.pi ≤ t := by
                  calc (⌊(t / Real.pi) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) * Real.pi
                      ≤ (t / Real.pi * ((n : ℝ) + 1)) / ((n : ℝ) + 1) * Real.pi := h3
                    _ = t := by field_simp [hn1.ne', hpi_ne]
                linarith [div_pos Real.pi_pos hn1]
            simpa [Real.norm_eq_abs] using hdiff
          have htop : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          exact squeeze_zero_norm hbound htop
        have hseq_eq : ∀ n : ℕ,
            seq n = (idx n : ℝ) / ((n : ℝ) + 1) * Real.pi + offset := fun n ↦ by
          dsimp only [seq]; rw [fourierGridPoint_def]; push_cast
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]
        have hadd := hsub_tend.add_const (t + offset)
        have hadd' :
            (fun n : ℕ ↦ (idx n : ℝ) / ((n : ℝ) + 1) * Real.pi - t + (t + offset)) = seq :=
          funext fun n ↦ by rw [hseq_eq n]; ring
        rw [zero_add] at hadd
        exact hadd.congr fun n ↦ congrFun hadd' n
      exact ge_of_tendsto (hφ_cont.continuousAt.tendsto.comp hseq_tend)
        (Eventually.of_forall hseq_nn)
    have hφ_full : ∀ t ∈ Set.Ico 0 (2 * Real.pi), 0 ≤ φ t := fun t ht ↦ by
      rcases lt_or_ge t Real.pi with hlt | hge
      · simpa only [add_zero] using hφ_shift 0 (fun n ⟨j, hj⟩ ↦ by
          by_cases hjn : j < n + 1
          · simpa only [add_zero] using
              (Matrix.le_iff.mp (hgrid (n + 1) ⟨j, hjn⟩).1).re_dotProduct_nonneg w
          · have hsub_lt : j - (n + 1) < n + 1 := by omega
            have hpi_j : fourierGridPoint (2 * (n + 1)) ⟨j, hj⟩ =
                fourierGridPoint (2 * (n + 1)) ⟨j - (n + 1), by omega⟩ + Real.pi := by
              have heq := @fourierGridPoint_add_half (n + 1) ⟨j - (n + 1), hsub_lt⟩
              have hfin : (⟨j - (n + 1) + (n + 1), by omega⟩ : Fin (2 * (n + 1))) =
                  ⟨j, hj⟩ := by ext; simp; omega
              rwa [hfin] at heq
            rw [add_zero, hpi_j]
            exact (Matrix.le_iff.mp
              (hgrid (n + 1) ⟨j - (n + 1), hsub_lt⟩).2).re_dotProduct_nonneg w)
          t ⟨ht.1, hlt⟩
      · have ht' : t - Real.pi ∈ Set.Ico 0 Real.pi := ⟨by linarith, by linarith [ht.2]⟩
        have hres := hφ_shift Real.pi (fun n ⟨j, hj⟩ ↦ by
          by_cases hjn : j < n + 1
          · exact (Matrix.le_iff.mp (hgrid (n + 1) ⟨j, hjn⟩).2).re_dotProduct_nonneg w
          · have hsub_lt : j - (n + 1) < n + 1 := by omega
            have hpi_j : fourierGridPoint (2 * (n + 1)) ⟨j, hj⟩ + Real.pi =
                fourierGridPoint (2 * (n + 1)) ⟨j - (n + 1), by omega⟩ + 2 * Real.pi := by
              have heq := @fourierGridPoint_add_half (n + 1) ⟨j - (n + 1), hsub_lt⟩
              have hfin : (⟨j - (n + 1) + (n + 1), by omega⟩ : Fin (2 * (n + 1))) =
                  ⟨j, hj⟩ := by ext; simp; omega
              rw [hfin] at heq; linarith
            rw [hpi_j, hφ_per]
            exact (Matrix.le_iff.mp
              (hgrid (n + 1) ⟨j - (n + 1), hsub_lt⟩).1).re_dotProduct_nonneg w)
          (t - Real.pi) ht'
        rwa [show t - Real.pi + Real.pi = t by ring] at hres
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ_red : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    have hmem : θ_red ∈ Set.Ico 0 (2 * Real.pi) := by
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)),
        sub_lt_iff_lt_add'.mpr ?_⟩
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
    have hper_eq : φ θ = φ θ_red := by
      rw [show θ = θ_red + (m : ℝ) * (2 * Real.pi) by dsimp only [θ_red]; ring]
      exact hφ_per.int_mul m θ_red
    change 0 ≤ φ θ
    rw [hper_eq]
    exact hφ_full θ_red hmem
  · exact hdiff_herm.im_star_dotProduct_mulVec_self w

private lemma exists_shifted_tgm_contraction_uniform {d : ℕ} [NeZero d]
    {f₀ p₀ : ℝ → Matrix (Fin d) (Fin d) ℂ} {q₀ : Fin d → ℂ}
    (hf_trig : IsTrigPolySymbol f₀) (hf_single : SatisfiesSingleZeroSymbol f₀ 0 q₀)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hf_quad : ∀ θ : ℝ, c₁ * (2 - 2 * Real.cos θ) ≤ minHermitianEigenvalue (f₀ θ))
    (hp_cont : Continuous p₀) (hp_per : Function.Periodic p₀ (2 * Real.pi))
    (hp_i : SatisfiesSymbolConditionI p₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hp_vec : ∀ θ : ℝ,
      RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p₀ θ) *ᵥ q₀)) ≤
        C₀ * (2 - 2 * Real.cos θ)) :
    ∃ (M_bd ω_base σ_base : ℝ), 0 < M_bd ∧ 0 < ω_base ∧ ω_base * M_bd < 2 ∧ 0 ≤ σ_base ∧
      σ_base < 1 ∧
      (∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
        ‖blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ))‖ ≤ M_bd) ∧
      (∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
        (∀ (j : Fin (2 * k)) (m : ℤ),
          fourierGridPoint (2 * k) j ≠ ϕ + (m : ℝ) * (2 * Real.pi)) →
        (blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ))).PosDef ∧
          hermitianOpNorm (blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ)))
            (tgmIterMatrix (blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ)))
              (1 - ((ω_base : ℝ) : ℂ) • blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ))) 1
              (1 - ((ω_base : ℝ) : ℂ) • blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ))) 1
              (circulantProjector k (fun t ↦ p₀ (t - ϕ)))) ≤ σ_base) := by
  have hf_single_0 := hf_single
  rw [satisfiesSingleZeroSymbol_iff] at hf_single
  rcases satisfiesApproxProperty_of_quadratic_zero_and_vec_bound
      hf_trig hf_single_0 hc₁ (fun θ ↦ by simpa only [sub_zero] using hf_quad θ)
      hp_cont hp_per hp_i hC₀ (fun θ ↦ by simpa only [sub_zero] using hp_vec θ)
    with ⟨γ₀, hγ₀_pos, happrox_0⟩
  have hloewner0 : ∀ θ : ℝ, 1 - symbolProjector p₀ θ ≤ ((γ₀ : ℝ) : ℂ) • f₀ θ :=
    loewner_one_sub_symbolProjector_of_approxProperty hf_trig.continuous hf_trig.periodic
      hf_single.2.2.1 hp_cont hp_per hp_i happrox_0
  let γ : ℝ := 2 * γ₀
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨t_M, _, ht_M⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (continuous_norm.comp hf_trig.continuous).continuousOn
  let M : ℝ := ‖f₀ t_M‖ + 1
  have hM_pos : 0 < M := by positivity
  have hf_pt_bd : ∀ t : ℝ, ‖f₀ t‖ ≤ M := fun t ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let t_red : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have hmem : t_red ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)), sub_le_iff_le_add'.mpr ?_⟩
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]
    have hper : f₀ t = f₀ t_red := by
      rw [show t = t_red + (m : ℝ) * (2 * Real.pi) by dsimp only [t_red]; ring]
      exact hf_trig.periodic.int_mul m t_red
    rw [hper]
    have hmax : ‖f₀ t_red‖ ≤ ‖f₀ t_M‖ := isMaxOn_iff.mp ht_M t_red hmem
    change ‖f₀ t_red‖ ≤ ‖f₀ t_M‖ + 1
    linarith
  let ω : ℝ := min (1 / M) (γ / 2)
  have hω_pos : 0 < ω := lt_min (by positivity) (by positivity)
  have hω_lt : ω < 2 / M :=
    (min_le_left _ _).trans_lt (div_lt_div_of_pos_right (by norm_num) hM_pos)
  have hωM_lt : ω * M < 2 := (lt_div_iff₀ hM_pos).mp hω_lt
  let α : ℝ := ω * (2 - ω * M)
  have hα_pos : 0 < α := mul_pos hω_pos (sub_pos.mpr hωM_lt)
  have hα_le_γ : α ≤ γ := by
    have h1 : 2 - ω * M ≤ 2 := by nlinarith [mul_nonneg hω_pos.le hM_pos.le]
    have h2 : α ≤ 2 * ω := by dsimp only [α]; linarith [mul_le_mul_of_nonneg_left h1 hω_pos.le]
    have h3 : 2 * ω ≤ γ := by linarith [min_le_right (1 / M) (γ / 2)]
    linarith
  let σ : ℝ := Real.sqrt ((1 - α / γ) / (1 + α / γ))
  have hσ_lt : σ < 1 := by
    have hnum_lt : 1 - α / γ < 1 + α / γ := by linarith [div_pos hα_pos hγ_pos]
    have hnum_nn : 0 ≤ 1 - α / γ := sub_nonneg.mpr ((div_le_one hγ_pos).mpr hα_le_γ)
    have hden_pos : 0 < 1 + α / γ := by linarith [div_pos hα_pos hγ_pos]
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg hnum_nn hden_pos.le) ((div_lt_one hden_pos).mpr hnum_lt)
  have hM_bc : ∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
      ‖blockCirculant (2 * k) (fun t ↦ f₀ (t - ϕ))‖ ≤ M := fun ϕ k _ ↦ by
    have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne k)⟩
    exact opNorm_blockCirculant_le (2 * k) (fun i ↦ hf_pt_bd _) hM_pos.le
  refine ⟨M, ω, σ, hM_pos, hω_pos, hωM_lt, Real.sqrt_nonneg _, hσ_lt, hM_bc,
    fun ϕ k _ havoid ↦ ?_⟩
  have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne k)⟩
  let f_s : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ f₀ (t - ϕ)
  let p_s : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ p₀ (t - ϕ)
  have hf_s_single : SatisfiesSingleZeroSymbol f_s ϕ q₀ := by
    rw [satisfiesSingleZeroSymbol_iff]
    refine ⟨(hf_trig.shift (-ϕ)).periodic, (hf_trig.shift (-ϕ)).continuous,
      fun θ ↦ hf_single.2.2.1 (θ - ϕ), hf_single.2.2.2.1, ?_, ?_, fun θ hθ ↦ ?_⟩
    · simpa [f_s] using hf_single.2.2.2.2.1
    · intro v hv; exact hf_single.2.2.2.2.2.1 v (by simpa [f_s] using hv)
    · exact hf_single.2.2.2.2.2.2 (θ - ϕ) fun m hm ↦ hθ m (by linarith)
  have hp_s_per : Function.Periodic p_s (2 * Real.pi) := fun t ↦ by
    dsimp only [p_s]; rw [add_sub_right_comm]; exact hp_per (t - ϕ)
  have hp_s_cont : Continuous p_s := hp_cont.comp (continuous_id.sub continuous_const)
  have hp_s_i : SatisfiesSymbolConditionI p_s := (satisfiesSymbolConditionI_iff p_s).mpr fun θ ↦ by
    simpa [p_s, symbolGram_def, add_sub_right_comm] using
      (satisfiesSymbolConditionI_iff p₀).mp hp_i (θ - ϕ)
  have hloewner_s : ∀ θ : ℝ, 1 - symbolProjector p_s θ ≤ ((γ₀ : ℝ) : ℂ) • f_s θ := fun θ ↦ by
    dsimp only [f_s, p_s]; rw [symbolProjector_shift p₀ ϕ θ]; exact hloewner0 (θ - ϕ)
  have happrox_s := satisfiesApproxProperty_of_loewner_bound
    (hf_trig.shift (-ϕ)).continuous (fun θ ↦ hf_single.2.2.1 (θ - ϕ))
    hp_s_cont hp_s_per hp_s_i hγ₀_pos hloewner_s k
  have hA_pd : (blockCirculant (2 * k) f_s).PosDef :=
    (posDef_blockCirculant_iff_grid_avoid hf_s_single).mpr havoid
  exact ⟨hA_pd, (hermitianOpNorm_tgmIterMatrix_richardson_le hA_pd (hM_bc ϕ k) hω_pos hω_lt
    hω_pos hω_lt (hp_s_i.injective_circulantProjector k) (not_surjective_circulantProjector p_s)
    happrox_s).1⟩

private lemma fourierGridPoint_avoid_pi_div_three {t k₀ ℓ : ℕ} [NeZero k₀]
    (ht : ℓ ≤ t) (hk0 : ¬ 3 ∣ k₀) (j : Fin (2 ^ t * k₀ / 2 ^ ℓ)) (m : ℤ) :
    fourierGridPoint (2 ^ t * k₀ / 2 ^ ℓ) j ≠
      (2 : ℝ) ^ ℓ * (Real.pi / 3) + (m : ℝ) * (2 * Real.pi) := by
  intro heq
  have hn_pos : 0 < 2 ^ t * k₀ / 2 ^ ℓ := by
    rw [blockCirculantVGrid_size_eq t k₀ ℓ ht]
    exact Nat.mul_pos (pow_pos two_pos _) (NeZero.pos k₀)
  have hn_neR : ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [fourierGridPoint_def] at heq
  have heq_no_pi :
      ((j.val : ℝ) * 2) / ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ / 3 + 2 * (m : ℝ) := by
    have hpi_ne := Real.pi_pos.ne'
    have hmul :
        (((j.val : ℝ) * 2) / ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ)) * Real.pi =
          ((2 : ℝ) ^ ℓ / 3 + 2 * (m : ℝ)) * Real.pi := by
      calc (((j.val : ℝ) * 2) / ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ)) * Real.pi
          = (2 * Real.pi * (j.val : ℝ)) / ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ) := by ring
        _ = (2 : ℝ) ^ ℓ * (Real.pi / 3) + (m : ℝ) * (2 * Real.pi) := heq
        _ = ((2 : ℝ) ^ ℓ / 3 + 2 * (m : ℝ)) * Real.pi := by ring
    exact mul_right_cancel₀ hpi_ne hmul
  have heq_R :
      3 * ((j.val : ℝ) * 2) =
        ((2 : ℝ) ^ ℓ + 6 * (m : ℝ)) * ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ) := by
    field_simp [hn_neR] at heq_no_pi
    linarith
  have heq_Z :
      (3 : ℤ) * ((j.val : ℤ) * 2) =
        ((2 : ℤ) ^ ℓ + 6 * m) * ((2 ^ (t - ℓ) * k₀ : ℕ) : ℤ) := by
    have hsize := blockCirculantVGrid_size_eq t k₀ ℓ ht
    have hcast : ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ) = ((2 ^ (t - ℓ) * k₀ : ℕ) : ℝ) := by
      exact_mod_cast hsize
    rw [hcast] at heq_R
    exact_mod_cast heq_R
  have habs := congrArg Int.natAbs heq_Z
  simp only [Int.natAbs_mul, Int.natAbs_natCast, show (3 : ℤ).natAbs = 3 from rfl,
    show (2 : ℤ).natAbs = 2 from rfl] at habs
  have hdvdN : 3 ∣ ((2 : ℤ) ^ ℓ + 6 * m).natAbs * (2 ^ (t - ℓ) * k₀) :=
    ⟨j.val * 2, habs.symm⟩
  rcases Nat.prime_three.dvd_mul.mp hdvdN with h1 | h2
  · have h1Z : (3 : ℤ) ∣ (2 : ℤ) ^ ℓ + 6 * m := Int.natCast_dvd.mpr h1
    have h2p : (3 : ℤ) ∣ (2 : ℤ) ^ ℓ := by
      rw [show (2 : ℤ) ^ ℓ = ((2 : ℤ) ^ ℓ + 6 * m) - 3 * (2 * m) by ring]
      exact dvd_sub h1Z ⟨2 * m, rfl⟩
    have h2n : 3 ∣ 2 ^ ℓ := Int.ofNat_dvd.mp (by simpa using h2p)
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2n) (by decide)
  · rcases Nat.prime_three.dvd_mul.mp h2 with hpow | hk
    · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hpow) (by decide)
    · exact hk0 hk

private noncomputable def femVCycleTwoSmoother (useGeom : Bool) (ω_l ω_c : ℝ) (t k₀ : ℕ)
    (A : ∀ ℓ, Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ)
      (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) ℂ) :
    ∀ ℓ, Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ)
      (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) ℂ :=
  let ω : ℕ → ℝ := fun ℓ ↦
    if useGeom then (2 : ℝ) ^ ℓ * ω_l
    else if ℓ = 0 then ω_l else ((2 : ℝ) ^ (ℓ - 1))⁻¹ * ω_c
  fun ℓ ↦ 1 - ((ω ℓ : ℝ) : ℂ) • A ℓ

private lemma vcycle_contraction_lagrange_two_of_level_bounds (useGeom : Bool)
    {M₀ M₁ ω_l ω_c σ₀ σ₁ δ₀ δ₁ : ℝ}
    (hM₀_pos : 0 < M₀) (hM₁_pos : 0 < M₁) (hωl_pos : 0 < ω_l) (hωc_pos : 0 < ω_c)
    (hωlM₀ : ω_l * M₀ < 2) (hωcM₁ : ω_c * M₁ < 2)
    (hσ₀_lt : σ₀ < 1) (hσ₁_lt : σ₁ < 1) (hδ₀_pos : 0 < δ₀)
    (hf₀_bc : ∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
      ‖blockCirculant (2 * k) (fun t ↦ lagrangeStiffnessSymbol 2 (t - ϕ))‖ ≤ M₀)
    (hf₁_bc : useGeom = false → ∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
      ‖blockCirculant (2 * k) (fun t ↦ femCoarseStiffnessSymbolTwo (t - ϕ))‖ ≤ M₁)
    (htgm0 : ∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
      (∀ (j : Fin (2 * k)) (m : ℤ),
        fourierGridPoint (2 * k) j ≠ ϕ + (m : ℝ) * (2 * Real.pi)) →
      (blockCirculant (2 * k) (fun t ↦ lagrangeStiffnessSymbol 2 (t - ϕ))).PosDef ∧
        hermitianOpNorm (blockCirculant (2 * k) (fun t ↦ lagrangeStiffnessSymbol 2 (t - ϕ)))
          (tgmIterMatrix (blockCirculant (2 * k) (fun t ↦ lagrangeStiffnessSymbol 2 (t - ϕ)))
            (1 - ((ω_l : ℝ) : ℂ) •
              blockCirculant (2 * k) (fun t ↦ lagrangeStiffnessSymbol 2 (t - ϕ))) 1
            (1 - ((ω_l : ℝ) : ℂ) •
              blockCirculant (2 * k) (fun t ↦ lagrangeStiffnessSymbol 2 (t - ϕ))) 1
            (circulantProjector k (fun t ↦
              if useGeom then geomProjectorSymbol 2 (t - ϕ) else linInterpSymbol 2 (t - ϕ)))) ≤
          σ₀)
    (htgm1 : useGeom = false → ∀ (ϕ : ℝ) (k : ℕ) [NeZero k],
      (∀ (j : Fin (2 * k)) (m : ℤ),
        fourierGridPoint (2 * k) j ≠ ϕ + (m : ℝ) * (2 * Real.pi)) →
      (blockCirculant (2 * k) (fun t ↦ femCoarseStiffnessSymbolTwo (t - ϕ))).PosDef ∧
        hermitianOpNorm (blockCirculant (2 * k) (fun t ↦ femCoarseStiffnessSymbolTwo (t - ϕ)))
          (tgmIterMatrix (blockCirculant (2 * k) (fun t ↦ femCoarseStiffnessSymbolTwo (t - ϕ)))
            (1 - ((ω_c : ℝ) : ℂ) •
              blockCirculant (2 * k) (fun t ↦ femCoarseStiffnessSymbolTwo (t - ϕ))) 1
            (1 - ((ω_c : ℝ) : ℂ) •
              blockCirculant (2 * k) (fun t ↦ femCoarseStiffnessSymbolTwo (t - ϕ))) 1
            (circulantProjector k (fun t ↦ linInterpSymbol 2 (t - ϕ)))) ≤ σ₁)
    (hδ₀_sym : ∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ (m : ℝ) * (2 * Real.pi)) →
      ‖vCycleSymbolProjector (lagrangeStiffnessSymbol 2)
        (fun t ↦ if useGeom then geomProjectorSymbol 2 t else linInterpSymbol 2 t) θ‖ ≤ δ₀)
    (hδ₁_sym : useGeom = false → ∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ (m : ℝ) * (2 * Real.pi)) →
      ‖vCycleSymbolProjector femCoarseStiffnessSymbolTwo (linInterpSymbol 2) θ‖ ≤ δ₁) :
    let C_max : ℝ := max (ω_l * M₀) (ω_c * M₁)
    let σ_max : ℝ := max σ₀ σ₁
    let δ_pi : ℝ := max δ₀ δ₁
    let δ_v : ℝ := (1 - σ_max) / ((2 * (1 : ℝ) / (2 - C_max)) * δ_pi ^ 2)
    0 < δ_v ∧ 1 - δ_v < 1 ∧
      ∀ (L t k₀ : ℕ) [NeZero k₀] (θ₀ : ℝ), 0 < L → L ≤ t →
        (∀ ℓ < L, ∀ (j : Fin (2 ^ t * k₀ / 2 ^ ℓ)) (m : ℤ),
          fourierGridPoint (2 ^ t * k₀ / 2 ^ ℓ) j ≠ (2 : ℝ) ^ ℓ * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        let A := femVCycleTwoOperator useGeom θ₀ t k₀
        let P := femVCycleTwoProlongation useGeom θ₀ t k₀
        let V := femVCycleTwoSmoother useGeom ω_l ω_c t k₀ A
        (∀ ℓ < L, (A ℓ).PosDef) ∧
          hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal < 1 := by
  let C_max : ℝ := max (ω_l * M₀) (ω_c * M₁)
  let σ_max : ℝ := max σ₀ σ₁
  let δ_pi : ℝ := max δ₀ δ₁
  let τ_max : ℝ := (2 * (1 : ℝ) / (2 - C_max)) * δ_pi ^ 2
  let δ_v : ℝ := (1 - σ_max) / τ_max
  have hC_max_lt : C_max < 2 := max_lt hωlM₀ hωcM₁
  have hσ_max_lt : σ_max < 1 := max_lt hσ₀_lt hσ₁_lt
  have hδ_pi_pos : 0 < δ_pi := lt_max_of_lt_left hδ₀_pos
  have hτ_pos : 0 < τ_max := by have : 0 < 2 - C_max := sub_pos.mpr hC_max_lt; positivity
  have hδ_v_pos : 0 < δ_v := div_pos (sub_pos.mpr hσ_max_lt) hτ_pos
  refine ⟨hδ_v_pos, sub_lt_self 1 hδ_v_pos, fun L t k₀ _ θ₀ hL hLt havoid ↦ ?_⟩
  dsimp only
  let A := femVCycleTwoOperator useGeom θ₀ t k₀
  let P := femVCycleTwoProlongation useGeom θ₀ t k₀
  let ω : ℕ → ℝ := fun ℓ ↦
    if useGeom then (2 : ℝ) ^ ℓ * ω_l
    else if ℓ = 0 then ω_l else ((2 : ℝ) ^ (ℓ - 1))⁻¹ * ω_c
  let C : ℕ → ℝ := fun ℓ ↦
    if useGeom then (2 : ℝ)⁻¹ ^ ℓ * M₀
    else if ℓ = 0 then M₀ else (2 : ℝ) ^ (ℓ - 1) * M₁
  have hp_i_base : SatisfiesSymbolConditionI
      (fun t ↦ if useGeom then geomProjectorSymbol 2 t else linInterpSymbol 2 t) := by
    by_cases hG : useGeom
    · simp only [hG, ↓reduceIte]; exact satisfiesSymbolConditionI_geomProjectorSymbol 2
    · simp only [hG, Bool.false_eq_true, ↓reduceIte]
      exact satisfiesSymbolConditionI_linInterpSymbol 2
  have hk_pos : ∀ ℓ ≤ L, 0 < 2 ^ t * k₀ / 2 ^ ℓ := fun ℓ hℓ ↦ by
    rw [blockCirculantVGrid_size_eq t k₀ ℓ (hℓ.trans hLt)]
    exact Nat.mul_pos (pow_pos two_pos _) (NeZero.pos k₀)
  have hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ) := fun ℓ hℓ ↦
    femVCycleTwo_galerkin useGeom θ₀ (by omega)
  have hA_unshifted : ∀ ℓ, ∀ hℓ : ℓ < L,
      let ht : ℓ + 1 ≤ t := Nat.succ_le_of_lt (hℓ.trans_le hLt)
      let k : ℕ := 2 ^ t * k₀ / 2 ^ (ℓ + 1)
      let e : Fin (2 * k) × Fin 2 ≃ blockCirculantVGrid (2 ^ t * k₀) 2 ℓ :=
        Equiv.prodCongr (finCongr (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht)) (Equiv.refl _)
      let s : ℝ :=
        if useGeom then (2 : ℝ)⁻¹ ^ ℓ
        else if ℓ = 0 then 1 else (2 : ℝ) ^ (ℓ - 1)
      let f_base : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
        if useGeom ∨ ℓ = 0 then lagrangeStiffnessSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
        else femCoarseStiffnessSymbolTwo (u - (2 : ℝ) ^ ℓ * θ₀)
      let p_s : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
        if useGeom then geomProjectorSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
        else linInterpSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
      have : NeZero k := ⟨(hk_pos (ℓ + 1) hℓ).ne'⟩
      0 < s ∧
        A ℓ = ((s : ℂ) • blockCirculant (2 * k) f_base).reindex e e ∧
        P ℓ = (circulantProjector k p_s).reindex e (Equiv.refl _) ∧
        (∀ (j : Fin (2 * k)) (m : ℤ),
          fourierGridPoint (2 * k) j ≠ (2 : ℝ) ^ ℓ * θ₀ + (m : ℝ) * (2 * Real.pi)) := by
    intro ℓ hℓ ht k e s f_base p_s
    have hk_ne : k ≠ 0 := (hk_pos (ℓ + 1) hℓ).ne'
    let : NeZero k := ⟨hk_ne⟩
    have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero hk_ne⟩
    have hs_pos : 0 < s := by dsimp only [s]; split_ifs <;> positivity
    refine ⟨hs_pos, ?_, ?_, fun j m ↦ ?_⟩
    · have hA_re := blockCirculant_reindex_eq (2 * k) (2 ^ t * k₀ / 2 ^ ℓ)
        (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht) (femVCycleTwoLevelSymbol useGeom θ₀ ℓ)
      have hsym : femVCycleTwoLevelSymbol useGeom θ₀ ℓ = fun u ↦ (s : ℂ) • f_base u := by
        funext u
        by_cases hG : useGeom <;> by_cases h0 : ℓ = 0 <;>
          simp [femVCycleTwoLevelSymbol_def, s, f_base, hG, h0]
      change blockCirculant (2 ^ t * k₀ / 2 ^ ℓ) (femVCycleTwoLevelSymbol useGeom θ₀ ℓ) = _
      rw [hA_re, hsym]
      have hbc_smul := blockCirculant_smul (2 * k) (s : ℂ) f_base
      change (blockCirculant (2 * k) ((s : ℂ) • f_base)).reindex e e =
        ((s : ℂ) • blockCirculant (2 * k) f_base).reindex e e
      rw [hbc_smul]
    · simp only [P, femVCycleTwoProlongation, ht, ↓reduceDIte, k, p_s, e]
    · have hmod := havoid ℓ hℓ (Fin.cast (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht) j) m
      rw [fourierGridPoint_def, Fin.val_cast] at hmod
      have hcast_eq : ((2 ^ t * k₀ / 2 ^ ℓ : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
        exact_mod_cast (blockCirculantVGrid_two_mul_succ t k₀ ℓ ht).symm
      rwa [fourierGridPoint_def, ← hcast_eq]
  have hP_inj : ∀ ℓ < L, Function.Injective (P ℓ).mulVec := fun ℓ hℓ ↦ by
    have hk_ne : (2 ^ t * k₀ / 2 ^ (ℓ + 1)) ≠ 0 := (hk_pos (ℓ + 1) hℓ).ne'
    let : NeZero (2 ^ t * k₀ / 2 ^ (ℓ + 1)) := ⟨hk_ne⟩
    rcases hA_unshifted ℓ hℓ with ⟨_, _, hP_eq, _⟩
    rw [hP_eq]
    have hp_s_i : SatisfiesSymbolConditionI (fun u ↦
        if useGeom then geomProjectorSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
        else linInterpSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)) :=
      (satisfiesSymbolConditionI_iff _).mpr fun θ ↦ by
        have hstep := (satisfiesSymbolConditionI_iff _).mp hp_i_base (θ - (2 : ℝ) ^ ℓ * θ₀)
        by_cases hG : useGeom <;> simpa [hG, symbolGram_def, add_sub_right_comm] using hstep
    exact reindex_mulVec_injective _ _ (hp_s_i.injective_circulantProjector _)
  have hP_ne : ∀ ℓ < L, P ℓ ≠ 0 := fun ℓ hℓ h0 ↦ by
    have hk_pos' : 0 < 2 ^ t * k₀ / 2 ^ (ℓ + 1) := hk_pos (ℓ + 1) hℓ
    let x : blockCirculantVGrid (2 ^ t * k₀) 2 (ℓ + 1) → ℂ :=
      Pi.single (⟨0, hk_pos'⟩, 0) 1
    have hmul : (P ℓ).mulVec x = (P ℓ).mulVec 0 := by rw [h0, zero_mulVec, zero_mulVec]
    have hx0 := hP_inj ℓ hℓ hmul
    have hx_one := congrFun hx0 (⟨0, hk_pos'⟩, 0)
    simp [x] at hx_one
  have hA_pd : ∀ ℓ < L, (A ℓ).PosDef := fun ℓ hℓ ↦ by
    have hk_ne : (2 ^ t * k₀ / 2 ^ (ℓ + 1)) ≠ 0 := (hk_pos (ℓ + 1) hℓ).ne'
    let : NeZero (2 ^ t * k₀ / 2 ^ (ℓ + 1)) := ⟨hk_ne⟩
    rcases hA_unshifted ℓ hℓ with ⟨hs_pos, hA_eq, _, h_avoid⟩
    rw [hA_eq]
    refine posDef_reindex _ (PosDef.smul ?_ (RCLike.pos_iff.mpr ⟨hs_pos, by simp⟩))
    by_cases hG : useGeom
    · simp only [hG, true_or, ↓reduceIte]
      exact (htgm0 ((2 : ℝ) ^ ℓ * θ₀) _ h_avoid).1
    · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
      by_cases h0 : ℓ = 0
      · subst h0
        simp only [hG, or_true, ↓reduceIte, pow_zero, one_mul]
        exact (htgm0 θ₀ _ (by simpa only [pow_zero, one_mul] using h_avoid)).1
      · simp only [hG, h0, or_self, Bool.false_eq_true, ↓reduceIte]
        exact (htgm1 hGf ((2 : ℝ) ^ ℓ * θ₀) _ h_avoid).1
  have hAC : ∀ ℓ < L, ‖A ℓ‖ ≤ C ℓ := fun ℓ hℓ ↦ by
    have hk_ne : (2 ^ t * k₀ / 2 ^ (ℓ + 1)) ≠ 0 := (hk_pos (ℓ + 1) hℓ).ne'
    let : NeZero (2 ^ t * k₀ / 2 ^ (ℓ + 1)) := ⟨hk_ne⟩
    rcases hA_unshifted ℓ hℓ with ⟨hs_pos, hA_eq, _, _⟩
    rw [hA_eq, opNorm_reindex, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    by_cases hG : useGeom
    · simp only [C, hG, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (hf₀_bc ((2 : ℝ) ^ ℓ * θ₀) _) (by positivity)
    · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
      by_cases h0 : ℓ = 0
      · subst h0
        simp only [C, hGf, Bool.false_eq_true, or_true, ↓reduceIte, one_mul, pow_zero]
        exact hf₀_bc θ₀ _
      · have hbd := hf₁_bc hGf ((2 : ℝ) ^ ℓ * θ₀) (2 ^ t * k₀ / 2 ^ (ℓ + 1))
        simp only [C, hG, h0, Bool.false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left hbd (by positivity)
  have hω0 : ∀ ℓ < L, 0 < ω ℓ := fun ℓ _ ↦ by dsimp only [ω]; split_ifs <;> positivity
  have hω_prod : ∀ ℓ < L, ω ℓ * C ℓ ≤ C_max := fun ℓ _ ↦ by
    by_cases hG : useGeom
    · have hpow_ne : ((2 : ℝ) ^ ℓ) ≠ 0 := by positivity
      calc ω ℓ * C ℓ = ((2 : ℝ) ^ ℓ * ω_l) * ((2 : ℝ)⁻¹ ^ ℓ * M₀) := by simp [ω, C, hG]
        _ = ω_l * M₀ := by rw [inv_pow]; field_simp [hpow_ne]
        _ ≤ C_max := le_max_left _ _
    · by_cases h0 : ℓ = 0
      · simp only [ω, C, hG, h0, Bool.false_eq_true, ↓reduceIte]; exact le_max_left _ _
      · have hpow_ne : ((2 : ℝ) ^ (ℓ - 1)) ≠ 0 := by positivity
        calc ω ℓ * C ℓ = (((2 : ℝ) ^ (ℓ - 1))⁻¹ * ω_c) * ((2 : ℝ) ^ (ℓ - 1) * M₁) := by
              simp [ω, C, hG, h0]
          _ = ω_c * M₁ := by field_simp [hpow_ne]
          _ ≤ C_max := le_max_right _ _
  have hωC : ∀ ℓ < L, ω ℓ < 2 / C ℓ := fun ℓ hℓ ↦ by
    have hC_pos : 0 < C ℓ := by dsimp only [C]; split_ifs <;> positivity
    exact (lt_div_iff₀ hC_pos).mpr ((hω_prod ℓ hℓ).trans_lt hC_max_lt)
  have hTGM : ∀ ℓ < L, hermitianOpNorm (A ℓ)
      (tgmIterMatrix (A ℓ) (1 - ((ω ℓ : ℝ) : ℂ) • A ℓ) 1
        (1 - ((ω ℓ : ℝ) : ℂ) • A ℓ) 1 (P ℓ)) ≤ σ_max := fun ℓ hℓ ↦ by
    have hk_ne : (2 ^ t * k₀ / 2 ^ (ℓ + 1)) ≠ 0 := (hk_pos (ℓ + 1) hℓ).ne'
    let : NeZero (2 ^ t * k₀ / 2 ^ (ℓ + 1)) := ⟨hk_ne⟩
    rcases hA_unshifted ℓ hℓ with ⟨hs_pos, hA_eq, hP_eq, h_avoid⟩
    let k : ℕ := 2 ^ t * k₀ / 2 ^ (ℓ + 1)
    let e : Fin (2 * k) × Fin 2 ≃ blockCirculantVGrid (2 ^ t * k₀) 2 ℓ :=
      Equiv.prodCongr (finCongr (blockCirculantVGrid_two_mul_succ t k₀ ℓ
        (Nat.succ_le_of_lt (hℓ.trans_le hLt)))) (Equiv.refl (Fin 2))
    let s : ℝ := if useGeom then (2 : ℝ)⁻¹ ^ ℓ else if ℓ = 0 then (1 : ℝ) else (2 : ℝ) ^ (ℓ - 1)
    let f_base : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
      if useGeom ∨ ℓ = 0 then lagrangeStiffnessSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
      else femCoarseStiffnessSymbolTwo (u - (2 : ℝ) ^ ℓ * θ₀)
    let p_s : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
      if useGeom then geomProjectorSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
      else linInterpSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
    let ω_base : ℝ := if useGeom ∨ ℓ = 0 then ω_l else ω_c
    have hω_eq : ω ℓ = s⁻¹ * ω_base := by
      by_cases hG : useGeom <;> by_cases h0 : ℓ = 0 <;>
        simp [ω, ω_base, s, hG, h0, inv_pow]
    have hp_s_i : SatisfiesSymbolConditionI p_s :=
      (satisfiesSymbolConditionI_iff p_s).mpr fun θ ↦ by
        have hstep := (satisfiesSymbolConditionI_iff _).mp hp_i_base (θ - (2 : ℝ) ^ ℓ * θ₀)
        by_cases hG : useGeom <;>
          simpa [p_s, hG, symbolGram_def, add_sub_right_comm] using hstep
    have hbase_pd : (blockCirculant (2 * k) f_base).PosDef := by
      by_cases hG : useGeom
      · simp only [f_base, hG, true_or, ↓reduceIte]
        exact (htgm0 ((2 : ℝ) ^ ℓ * θ₀) k h_avoid).1
      · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
        by_cases h0 : ℓ = 0
        · subst h0
          simp only [f_base, hG, or_true, ↓reduceIte, pow_zero, one_mul]
          exact (htgm0 θ₀ k (by simpa only [pow_zero, one_mul] using h_avoid)).1
        · simp only [f_base, hG, h0, or_self, Bool.false_eq_true, ↓reduceIte]
          exact (htgm1 hGf ((2 : ℝ) ^ ℓ * θ₀) k h_avoid).1
    have hAc_unit : IsUnit (amgCoarseMatrix (circulantProjector k p_s)ᴴ
        (blockCirculant (2 * k) f_base) (circulantProjector k p_s)).det :=
      (amgCoarseMatrix _ _ _).isUnit_iff_isUnit_det.mp
        (posDef_amgCoarseMatrix hbase_pd (hp_s_i.injective_circulantProjector k)).isUnit
    have hbase_tgm : hermitianOpNorm (blockCirculant (2 * k) f_base)
        (tgmIterMatrix (blockCirculant (2 * k) f_base)
          (1 - ((ω_base : ℝ) : ℂ) • blockCirculant (2 * k) f_base) 1
          (1 - ((ω_base : ℝ) : ℂ) • blockCirculant (2 * k) f_base) 1
          (circulantProjector k p_s)) ≤ σ_max := by
      by_cases hG : useGeom
      · have hle := (htgm0 ((2 : ℝ) ^ ℓ * θ₀) k h_avoid).2
        simp only [hG, ↓reduceIte] at hle
        simp only [f_base, p_s, ω_base, hG, true_or, ↓reduceIte]
        exact hle.trans (le_max_left σ₀ σ₁)
      · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
        by_cases h0 : ℓ = 0
        · subst h0
          have hle := (htgm0 θ₀ k (by simpa only [pow_zero, one_mul] using h_avoid)).2
          simp only [hG, Bool.false_eq_true, ↓reduceIte] at hle
          simp only [f_base, p_s, ω_base, hG, or_true, Bool.false_eq_true, ↓reduceIte,
            pow_zero, one_mul]
          exact hle.trans (le_max_left σ₀ σ₁)
        · have hle := (htgm1 hGf ((2 : ℝ) ^ ℓ * θ₀) k h_avoid).2
          simp only [f_base, p_s, ω_base, hG, h0, or_self, Bool.false_eq_true, ↓reduceIte]
          exact hle.trans (le_max_right σ₀ σ₁)
    have hsmul_tgm : hermitianOpNorm ((s : ℂ) • blockCirculant (2 * k) f_base)
        (tgmIterMatrix ((s : ℂ) • blockCirculant (2 * k) f_base)
          (1 - ((ω ℓ : ℝ) : ℂ) • ((s : ℂ) • blockCirculant (2 * k) f_base)) 1
          (1 - ((ω ℓ : ℝ) : ℂ) • ((s : ℂ) • blockCirculant (2 * k) f_base)) 1
          (circulantProjector k p_s)) ≤ σ_max := by
      rw [hω_eq, tgmIterMatrix_smul_inv_smul s hs_pos _ ω_base _ hAc_unit,
        hermitianOpNorm_smul_left s hs_pos hbase_pd]
      exact hbase_tgm
    rw [hA_eq, hP_eq, tgmIterMatrix_reindex e (Equiv.refl (Fin k × Fin 2))]
    have hsmul_pd : ((s : ℂ) • blockCirculant (2 * k) f_base).PosDef :=
      hbase_pd.smul (RCLike.pos_iff.mpr ⟨hs_pos, by simp⟩)
    exact hermitianOpNorm_reindex_le_of_le e hsmul_pd
      ((hermitianOpNorm_nonneg _ _).trans hbase_tgm) hsmul_tgm
  have hPi : ∀ ℓ < L, ‖galerkinProjector (A ℓ) (P ℓ)‖ ≤ δ_pi := fun ℓ hℓ ↦ by
    have hk_ne : (2 ^ t * k₀ / 2 ^ (ℓ + 1)) ≠ 0 := (hk_pos (ℓ + 1) hℓ).ne'
    let : NeZero (2 ^ t * k₀ / 2 ^ (ℓ + 1)) := ⟨hk_ne⟩
    rcases hA_unshifted ℓ hℓ with ⟨hs_pos, hA_eq, hP_eq, h_avoid⟩
    let k : ℕ := 2 ^ t * k₀ / 2 ^ (ℓ + 1)
    let e : Fin (2 * k) × Fin 2 ≃ blockCirculantVGrid (2 ^ t * k₀) 2 ℓ :=
      Equiv.prodCongr (finCongr (blockCirculantVGrid_two_mul_succ t k₀ ℓ
        (Nat.succ_le_of_lt (hℓ.trans_le hLt)))) (Equiv.refl (Fin 2))
    let s : ℝ := if useGeom then (2 : ℝ)⁻¹ ^ ℓ else if ℓ = 0 then (1 : ℝ) else (2 : ℝ) ^ (ℓ - 1)
    let f_base : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
      if useGeom ∨ ℓ = 0 then lagrangeStiffnessSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
      else femCoarseStiffnessSymbolTwo (u - (2 : ℝ) ^ ℓ * θ₀)
    let p_s : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦
      if useGeom then geomProjectorSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
      else linInterpSymbol 2 (u - (2 : ℝ) ^ ℓ * θ₀)
    have hbase_pd : (blockCirculant (2 * k) f_base).PosDef := by
      by_cases hG : useGeom
      · simp only [f_base, hG, true_or, ↓reduceIte]
        exact (htgm0 ((2 : ℝ) ^ ℓ * θ₀) k h_avoid).1
      · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
        by_cases h0 : ℓ = 0
        · subst h0
          simp only [f_base, hG, or_true, ↓reduceIte, pow_zero, one_mul]
          exact (htgm0 θ₀ k (by simpa only [pow_zero, one_mul] using h_avoid)).1
        · simp only [f_base, hG, h0, or_self, Bool.false_eq_true, ↓reduceIte]
          exact (htgm1 hGf ((2 : ℝ) ^ ℓ * θ₀) k h_avoid).1
    have hp_s_i : SatisfiesSymbolConditionI p_s :=
      (satisfiesSymbolConditionI_iff p_s).mpr fun θ ↦ by
        have hstep := (satisfiesSymbolConditionI_iff _).mp hp_i_base (θ - (2 : ℝ) ^ ℓ * θ₀)
        by_cases hG : useGeom <;>
          simpa [p_s, hG, symbolGram_def, add_sub_right_comm] using hstep
    have hAc_unit : IsUnit (amgCoarseMatrix (circulantProjector k p_s)ᴴ
        (blockCirculant (2 * k) f_base) (circulantProjector k p_s)).det :=
      (amgCoarseMatrix _ _ _).isUnit_iff_isUnit_det.mp
        (posDef_amgCoarseMatrix hbase_pd (hp_s_i.injective_circulantProjector k)).isUnit
    rw [hA_eq, hP_eq, galerkinProjector_reindex, opNorm_reindex,
      galerkinProjector_smul_left' s hs_pos _ _ hAc_unit]
    have h_avoid_next : ∀ (i : Fin k) (m : ℤ),
        fourierGridPoint k i ≠ 2 * ((2 : ℝ) ^ ℓ * θ₀) + (m : ℝ) * (2 * Real.pi) :=
      fun i m ↦ fourierGridPoint_avoid_succ_of_avoid h_avoid i m
    have hunit : ∀ i : Fin k, IsUnit (coarseSymbol f_base p_s (fourierGridPoint k i)).det :=
      fun i ↦ by
        have h2div : 2 * (fourierGridPoint k i / 2) = fourierGridPoint k i := by ring
        have hshift_co : ∀ (f₀ p₀ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (ϕ : ℝ),
            coarseSymbol (fun u ↦ f₀ (u - ϕ)) (fun u ↦ p₀ (u - ϕ))
              (2 * (fourierGridPoint k i / 2)) =
              coarseSymbol f₀ p₀ (2 * (fourierGridPoint k i / 2 - ϕ)) := fun f₀ p₀ ϕ ↦ by
          rw [coarseSymbol_def, coarseSymbol_def,
            show 2 * (fourierGridPoint k i / 2) / 2 = fourierGridPoint k i / 2 by ring,
            show 2 * (fourierGridPoint k i / 2 - ϕ) / 2 = fourierGridPoint k i / 2 - ϕ by ring,
            add_sub_right_comm]
        by_cases hG : useGeom
        · have hc_eq : coarseSymbol f_base p_s (fourierGridPoint k i) =
              (2⁻¹ : ℂ) •
                lagrangeStiffnessSymbol 2 (fourierGridPoint k i - 2 * ((2 : ℝ) ^ ℓ * θ₀)) := by
            rw [← h2div]
            have hco : coarseSymbol f_base p_s (2 * (fourierGridPoint k i / 2)) =
                coarseSymbol (lagrangeStiffnessSymbol 2) (geomProjectorSymbol 2)
                  (2 * (fourierGridPoint k i / 2 - (2 : ℝ) ^ ℓ * θ₀)) := by
              simp only [f_base, p_s, hG, true_or, ↓reduceIte]
              exact hshift_co _ _ _
            rw [hco, coarseSymbol_lagrangeStiffnessSymbol_two_geom]
            congr 1; rw [h2div]; ring_nf
          rw [hc_eq]
          have hf0_pd : (lagrangeStiffnessSymbol 2
                (fourierGridPoint k i - 2 * ((2 : ℝ) ^ ℓ * θ₀))).PosDef :=
            ((satisfiesSingleZeroSymbol_iff _ _ _).mp
              (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol 2)).2.2.2.2.2.2 _
              fun m hm ↦ h_avoid_next i m (by linarith)
          exact (isUnit_iff_isUnit_det _).mp
            (hf0_pd.smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)).isUnit
        · have hc_eq : coarseSymbol f_base p_s (fourierGridPoint k i) =
              (if ℓ = 0 then (1 : ℂ) else (2 : ℂ)) •
                femCoarseStiffnessSymbolTwo (fourierGridPoint k i - 2 * ((2 : ℝ) ^ ℓ * θ₀)) := by
            rw [← h2div]
            by_cases h0 : ℓ = 0
            · subst h0
              have hco : coarseSymbol f_base p_s (2 * (fourierGridPoint k i / 2)) =
                  coarseSymbol (lagrangeStiffnessSymbol 2) (linInterpSymbol 2)
                    (2 * (fourierGridPoint k i / 2 - (2 : ℝ) ^ 0 * θ₀)) := by
                simp only [f_base, p_s, hG, or_true, Bool.false_eq_true, ↓reduceIte]
                exact hshift_co _ _ _
              simp only [↓reduceIte, one_smul]
              rw [hco, coarseSymbol_lagrangeStiffnessSymbol_two_linInterp]
              congr 1; rw [h2div]; ring_nf
            · have hco : coarseSymbol f_base p_s (2 * (fourierGridPoint k i / 2)) =
                  coarseSymbol femCoarseStiffnessSymbolTwo (linInterpSymbol 2)
                    (2 * (fourierGridPoint k i / 2 - (2 : ℝ) ^ ℓ * θ₀)) := by
                simp only [f_base, p_s, hG, h0, or_self, Bool.false_eq_true, ↓reduceIte]
                exact hshift_co _ _ _
              simp only [h0, ↓reduceIte]
              rw [hco, coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp]
              congr 1; rw [h2div]; ring_nf
          rw [hc_eq]
          have hf1_pd : (femCoarseStiffnessSymbolTwo
                (fourierGridPoint k i - 2 * ((2 : ℝ) ^ ℓ * θ₀))).PosDef :=
            ((satisfiesSingleZeroSymbol_iff _ _ _).mp
              satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo).2.2.2.2.2.2 _
              fun m hm ↦ h_avoid_next i m (by linarith)
          have hpd : ((if ℓ = 0 then (1 : ℂ) else (2 : ℂ)) •
              femCoarseStiffnessSymbolTwo
                (fourierGridPoint k i - 2 * ((2 : ℝ) ^ ℓ * θ₀))).PosDef := by
            split_ifs
            · simpa using hf1_pd
            · exact hf1_pd.smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)
          exact (isUnit_iff_isUnit_det _).mp hpd.isUnit
    rw [l2_opNorm_galerkinProjector_circulant_eq_max_grid k _ _ hunit, Finset.sup'_le_iff]
    intro i _
    have h2eq : 2 * fourierGridPoint (2 * k) ⟨i.val, by omega⟩ = fourierGridPoint k i := by
      rw [← fourierGridPoint_div_two i]; ring
    have h_not_zero : ∀ m : ℤ,
        2 * (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ - (2 : ℝ) ^ ℓ * θ₀) ≠
          (m : ℝ) * (2 * Real.pi) := fun m hm ↦ h_avoid_next i m (by linarith)
    by_cases hG : useGeom
    · have hshift : vCycleSymbolProjector f_base p_s
            (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) =
          vCycleSymbolProjector (lagrangeStiffnessSymbol 2) (geomProjectorSymbol 2)
            (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ - (2 : ℝ) ^ ℓ * θ₀) := by
        simp only [f_base, p_s, hG, true_or, ↓reduceIte]
        exact vCycleSymbolProjector_shift (lagrangeStiffnessSymbol 2) (geomProjectorSymbol 2) _ _
      rw [hshift]
      have hsub := hδ₀_sym _ h_not_zero
      simp only [hG, ↓reduceIte] at hsub
      exact hsub.trans (le_max_left δ₀ δ₁)
    · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
      by_cases h0 : ℓ = 0
      · have hshift : vCycleSymbolProjector f_base p_s
              (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) =
            vCycleSymbolProjector (lagrangeStiffnessSymbol 2) (linInterpSymbol 2)
              (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ - (2 : ℝ) ^ ℓ * θ₀) := by
          simp only [f_base, p_s, hG, h0, or_true, Bool.false_eq_true, ↓reduceIte]
          exact vCycleSymbolProjector_shift (lagrangeStiffnessSymbol 2) (linInterpSymbol 2) _ _
        rw [hshift]
        have hsub := hδ₀_sym _ h_not_zero
        simp only [hG, Bool.false_eq_true, ↓reduceIte] at hsub
        exact hsub.trans (le_max_left δ₀ δ₁)
      · have hshift : vCycleSymbolProjector f_base p_s
              (fourierGridPoint (2 * k) ⟨i.val, by omega⟩) =
            vCycleSymbolProjector femCoarseStiffnessSymbolTwo (linInterpSymbol 2)
              (fourierGridPoint (2 * k) ⟨i.val, by omega⟩ - (2 : ℝ) ^ ℓ * θ₀) := by
          simp only [f_base, p_s, hG, h0, or_self, Bool.false_eq_true, ↓reduceIte]
          exact vCycleSymbolProjector_shift femCoarseStiffnessSymbolTwo (linInterpSymbol 2) _ _
        rw [hshift]
        exact (hδ₁_sym hGf _ h_not_zero).trans (le_max_right δ₀ δ₁)
  have hmain := hermitianOpNorm_mgmIterMatrix_blockCirculant_le hL (2 ^ t * k₀) A P (ν := 1)
    le_rfl hGal hA_pd hP_inj hP_ne hAC hω0 hωC hω_prod hC_max_lt hσ_max_lt hδ_pi_pos hTGM hPi
  refine ⟨hA_pd, ?_, ?_, hmain.2.2.2.2⟩
  · simpa only [A, P, femVCycleTwoSmoother, ω, C_max, σ_max, δ_pi, τ_max, δ_v, Nat.cast_one]
      using hmain.2.1
  · simpa only [A, P, femVCycleTwoSmoother, ω, C_max, σ_max, δ_pi, τ_max, δ_v, Nat.cast_one]
      using hmain.2.2.2.1

/-- **Section 5.5 End-to-end level-independent V-cycle contraction (linear interpolation,
`r = 2`)**: there exist level-, grid-, and shift-independent constants `δ_v > 0`, `ω_l > 0`,
`ω_c > 0` such that for every depth `L ≥ 1`, every dyadic grid `n₀ = 2 ^ t * k₀` (`L ≤ t`,
`k₀ ≥ 1`), and every phase shift `θ₀ : ℝ` avoiding `2 ^ ℓ * θ₀ (mod 2π)` at each level `ℓ < L`,
the Galerkin V-cycle hierarchy `(A, P)` with level-scaled Richardson smoothers
`V 0 = 1 - ω_l • A 0` and `V ℓ = 1 - ((2 ^ (ℓ - 1))⁻¹ * ω_c) • A ℓ` (`ℓ ≥ 1`) satisfies uniform
energy contraction `hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v < 1` and
spectral-radius bound `(spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v < 1`. -/
theorem exists_vcycle_contraction_lagrange_two_linInterp :
    ∃ δ_v ω_l ω_c : ℝ, 0 < δ_v ∧ 0 < ω_l ∧ 0 < ω_c ∧ 1 - δ_v < 1 ∧
      ∀ (L t k₀ : ℕ) [NeZero k₀] (θ₀ : ℝ), 0 < L → L ≤ t →
        (∀ ℓ < L, ∀ (j : Fin (2 ^ t * k₀ / 2 ^ ℓ)) (m : ℤ),
          fourierGridPoint (2 ^ t * k₀ / 2 ^ ℓ) j ≠ (2 : ℝ) ^ ℓ * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        let A := femVCycleTwoOperator false θ₀ t k₀
        let P := femVCycleTwoProlongation false θ₀ t k₀
        let V : ∀ ℓ, Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ)
            (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) ℂ := fun ℓ ↦
          1 - (((if ℓ = 0 then ω_l else ((2 : ℝ) ^ (ℓ - 1))⁻¹ * ω_c) : ℝ) : ℂ) • A ℓ
        (∀ ℓ < L, (A ℓ).PosDef) ∧
          hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal < 1 := by
  rcases exists_lagrangeStiffnessSymbol_minEigenvalue_bounds 2 with ⟨c₁, _, hc₁, _, hquad0⟩
  have hp_trig := isTrigPolySymbol_linInterpSymbol 2
  have hp_i := satisfiesSymbolConditionI_linInterpSymbol 2
  have hvec0 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ : ℝ,
      RCLike.re (star (femUnitOnes 2) ⬝ᵥ
        ((1 - symbolProjector (linInterpSymbol 2) θ) *ᵥ femUnitOnes 2)) ≤
          C₀ * (2 - 2 * Real.cos θ) := by
    simpa only [sub_zero] using femCoarse_rayleigh_bounds_shifted 0
  rcases hvec0 with ⟨C₀, hC₀_nn, hp_vec0⟩
  rcases exists_shifted_tgm_contraction_uniform
      (isTrigPolySymbol_lagrangeStiffnessSymbol 2)
      (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol 2) hc₁ (fun θ ↦ (hquad0 θ).1)
      hp_trig.continuous hp_trig.periodic hp_i hC₀_nn hp_vec0
    with ⟨M₀, ω_l, σ₀, hM₀_pos, hωl_pos, hωlM₀, _, hσ₀_lt, hM₀_bc, htgm0⟩
  rcases exists_shifted_tgm_contraction_uniform
      isTrigPolySymbol_femCoarseStiffnessSymbolTwo
      satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo one_pos
      (fun θ ↦ by
        simpa only [one_mul] using minHermitianEigenvalue_femCoarseStiffnessSymbolTwo_ge θ)
      hp_trig.continuous hp_trig.periodic hp_i hC₀_nn hp_vec0
    with ⟨M₁, ω_c, σ₁, hM₁_pos, hωc_pos, hωcM₁, _, hσ₁_lt, hM₁_bc, htgm1⟩
  rcases exists_vCycleSymbolProjector_bounds_degree_two_linInterp with
    ⟨δ₀, δ₁, hδ₀_pos, hδ₁_pos, hδ₀_sym, hδ₁_sym⟩
  have hdrv := vcycle_contraction_lagrange_two_of_level_bounds false hM₀_pos hM₁_pos hωl_pos hωc_pos
    hωlM₀ hωcM₁ hσ₀_lt hσ₁_lt hδ₀_pos hM₀_bc (fun _ ↦ hM₁_bc)
    (fun ϕ k _ hav ↦ by simpa using htgm0 ϕ k hav) (fun _ ↦ htgm1)
    (fun θ hθ ↦ by simpa using hδ₀_sym θ hθ) (fun _ ↦ hδ₁_sym)
  exact ⟨_, ω_l, ω_c, hdrv.1, hωl_pos, hωc_pos, hdrv.2.1, fun L t k₀ _ θ₀ hL hLt hav ↦ by
    simpa only [femVCycleTwoSmoother, Bool.false_eq_true, ↓reduceIte] using
      hdrv.2.2 L t k₀ θ₀ hL hLt hav⟩

/-- **Section 5.5 End-to-end level-independent V-cycle contraction (geometric projector,
`r = 2`)**: there exist level-, grid-, and shift-independent constants `δ_v > 0`, `ω₀ > 0` such
that for every depth `L ≥ 1`, every dyadic grid `n₀ = 2 ^ t * k₀` (`L ≤ t`, `k₀ ≥ 1`), and every
phase shift `θ₀ : ℝ` avoiding `2 ^ ℓ * θ₀ (mod 2π)` at each level `ℓ < L`, the Galerkin V-cycle
hierarchy `femVCycleTwoOperator true θ₀ t k₀` and `femVCycleTwoProlongation true θ₀ t k₀` with
level-scaled Richardson smoothers `V ℓ = 1 - ((2 ^ ℓ * ω₀) : ℂ) • A ℓ` satisfies uniform energy
contraction `hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v < 1` and
spectral-radius bound `(spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v < 1`. -/
theorem exists_vcycle_contraction_lagrange_two_geom :
    ∃ δ_v ω₀ : ℝ, 0 < δ_v ∧ 0 < ω₀ ∧ 1 - δ_v < 1 ∧
      ∀ (L t k₀ : ℕ) [NeZero k₀] (θ₀ : ℝ), 0 < L → L ≤ t →
        (∀ ℓ < L, ∀ (j : Fin (2 ^ t * k₀ / 2 ^ ℓ)) (m : ℤ),
          fourierGridPoint (2 ^ t * k₀ / 2 ^ ℓ) j ≠ (2 : ℝ) ^ ℓ * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        let A := femVCycleTwoOperator true θ₀ t k₀
        let P := femVCycleTwoProlongation true θ₀ t k₀
        let V : ∀ ℓ, Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ)
            (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) ℂ :=
          fun ℓ ↦ 1 - (((2 : ℝ) ^ ℓ * ω₀ : ℝ) : ℂ) • A ℓ
        (∀ ℓ < L, (A ℓ).PosDef) ∧
          hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal < 1 := by
  rcases exists_lagrangeStiffnessSymbol_minEigenvalue_bounds 2 with ⟨c₁, _, hc₁, _, hquad0⟩
  have hp_trig := isTrigPolySymbol_geomProjectorSymbol 2
  have hp_i := satisfiesSymbolConditionI_geomProjectorSymbol 2
  have hvec0 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ : ℝ,
      RCLike.re (star (femUnitOnes 2) ⬝ᵥ
        ((1 - symbolProjector (geomProjectorSymbol 2) θ) *ᵥ femUnitOnes 2)) ≤
          C₀ * (2 - 2 * Real.cos θ) := by
    simpa only [sub_zero] using lagrange_geom_rayleigh_bounds_shifted 0
  rcases hvec0 with ⟨C₀, hC₀_nn, hp_vec0⟩
  rcases exists_shifted_tgm_contraction_uniform
      (isTrigPolySymbol_lagrangeStiffnessSymbol 2)
      (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol 2) hc₁ (fun θ ↦ (hquad0 θ).1)
      hp_trig.continuous hp_trig.periodic hp_i hC₀_nn hp_vec0
    with ⟨M₀, ω₀, σ₀, hM₀_pos, hω₀_pos, hω₀M₀, _, hσ₀_lt, hM₀_bc, htgm0⟩
  rcases exists_vCycleSymbolProjector_bound_degree_two_geom with ⟨δ_pi, hδ_pi_pos, hδ_sym⟩
  have hdrv := vcycle_contraction_lagrange_two_of_level_bounds (δ₁ := δ_pi) true hM₀_pos hM₀_pos
    hω₀_pos hω₀_pos hω₀M₀ hω₀M₀ hσ₀_lt hσ₀_lt hδ_pi_pos hM₀_bc (fun h ↦ by contradiction)
    (fun ϕ k _ hav ↦ by simpa using htgm0 ϕ k hav) (fun h ↦ by contradiction)
    (fun θ hθ ↦ by simpa using hδ_sym θ hθ) (fun h ↦ by contradiction)
  exact ⟨_, ω₀, hdrv.1, hω₀_pos, hdrv.2.1, fun L t k₀ _ θ₀ hL hLt hav ↦ by
    simpa only [femVCycleTwoSmoother, ↓reduceIte] using hdrv.2.2 L t k₀ θ₀ hL hLt hav⟩

/-- **Section 5.5 Concrete grid-avoiding V-cycle optimality at `θ₀ = π / 3`**: for both linear
interpolation (`useGeom = false`) and the geometric FEM projector (`useGeom = true`), at shift
`θ₀ = Real.pi / 3` every dyadic grid `2 ^ t * k₀` with `¬ 3 ∣ k₀` (e.g. `k₀ = 1`) and `L ≤ t`
automatically avoids all level-`ℓ` zeros `2 ^ ℓ * (π / 3) (mod 2π)`, yielding uniform
level-independent V-cycle convergence `< 1`. -/
theorem exists_vcycle_contraction_lagrange_two_pi_div_three (useGeom : Bool) :
    ∃ δ_v ω_l ω_c : ℝ, 0 < δ_v ∧ 0 < ω_l ∧ 0 < ω_c ∧ 1 - δ_v < 1 ∧
      ∀ (L t k₀ : ℕ) [NeZero k₀], 0 < L → L ≤ t → ¬ 3 ∣ k₀ →
        let A := femVCycleTwoOperator useGeom (Real.pi / 3) t k₀
        let P := femVCycleTwoProlongation useGeom (Real.pi / 3) t k₀
        let ω : ℕ → ℝ := fun ℓ ↦
          if useGeom then (2 : ℝ) ^ ℓ * ω_l
          else if ℓ = 0 then ω_l else ((2 : ℝ) ^ (ℓ - 1))⁻¹ * ω_c
        let V : ∀ ℓ, Matrix (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ)
            (blockCirculantVGrid (2 ^ t * k₀) 2 ℓ) ℂ :=
          fun ℓ ↦ 1 - ((ω ℓ : ℝ) : ℂ) • A ℓ
        (∀ ℓ < L, (A ℓ).PosDef) ∧
          hermitianOpNorm (A 0) (mgmIterMatrix L A V 1 P 0) ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal ≤ 1 - δ_v ∧
          (spectralRadius ℂ (mgmIterMatrix L A V 1 P 0)).toReal < 1 := by
  by_cases hG : useGeom
  · subst hG
    rcases exists_vcycle_contraction_lagrange_two_geom with
      ⟨δ_v, ω₀, hδ, hω₀, h1, hmain⟩
    refine ⟨δ_v, ω₀, ω₀, hδ, hω₀, hω₀, h1, fun L t k₀ _ hL hLt hk0 ↦ ?_⟩
    simpa only [↓reduceIte] using
      hmain L t k₀ (Real.pi / 3) hL hLt
        (fun ℓ hℓ j m ↦ fourierGridPoint_avoid_pi_div_three (hℓ.le.trans hLt) hk0 j m)
  · have hGf : useGeom = false := Bool.eq_false_iff.mpr hG
    subst hGf
    rcases exists_vcycle_contraction_lagrange_two_linInterp with
      ⟨δ_v, ω_l, ω_c, hδ, hωl, hωc, h1, hmain⟩
    refine ⟨δ_v, ω_l, ω_c, hδ, hωl, hωc, h1, fun L t k₀ _ hL hLt hk0 ↦ ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      hmain L t k₀ (Real.pi / 3) hL hLt
        (fun ℓ hℓ j m ↦ fourierGridPoint_avoid_pi_div_three (hℓ.le.trans hLt) hk0 j m)

end VCycleContractionDegreeTwo

end Papers.arxiv_2101_06434
