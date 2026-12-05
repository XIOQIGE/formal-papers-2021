module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azka Muji Burohman, Bart Besselink,
   Jacquelien M. A. Scherpen, M. Kanat Camlibel, "From data to reduced-order models via
   generalized balanced truncation", arXiv:2109.11685, https://arxiv.org/abs/2109.11685.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11685.Informativity
public import Papers.arxiv_2109_11685.BoundedReal
import PaperLib.LinearAlgebra.Matrix.AlbertSchur

/-!
# A Priori and A Posteriori `ℋ_∞` Error-Bound LMIs

This module formalizes Section 4.3 and Appendices E and F of Burohman, Besselink, Scherpen, and
Camlibel (`arXiv:2109.11685`):

1. **A posteriori error bound (Proposition 3, `prop:upper_boundG0`, Appendix F)**:
   - Block-QMI congruence identity (`boundedRealMatrix_diff_submatrix_aPosterioriPerm`,
     `boundedRealMatrix_diff_posDef_iff_aPosterioriBlock`) rewriting the difference-system
     bounded-real inequality in the form of eq. (20).
   - Sharp common-`K` equivalence (`aPosterioriLMI_iff_forall_boundedReal_posDef`) between uniform
     satisfaction of the bounded-real inequality over `explainingSystems d nm` and strict
     feasibility of the a posteriori LMI (21) with `δ > 0`.
   - Sufficiency (`aPosteriori_hInftyDist_lt_of_lmi`, `aPosteriori_hInftyDist_true_lt_of_lmi`) for
     the `ℋ_∞` error bound `‖Σ̂₀ - Σ‖_{ℋ_∞} < γ₀`.
2. **A priori error bound (Theorem 3, `thm:maxG1G2`, Appendix E)**:
   - Finsler-relaxed block-QMI identity (`aPriori_boundedReal_identity`) eliminating the scalar
     multiplier `μ` upon congruence with `Γ`.
   - Sufficiency (`aPriori_boundedReal_posDef_of_lmi`, `aPriori_hInftyDist_lt_of_lmi_qmi`,
     `aPriori_hInftyDist_lt_of_lmi`, `aPriori_hInftyDist_true_lt_of_lmi`) for the uniform `ℋ_∞`
     error bound `‖Σ̂ - Σ‖_{ℋ_∞} < γ`.
   - Sharp two-step Schur-QMI equivalence (`aPrioriLMI_iff_schur_qmi`,
     `aPrioriLMI_iff_schur_fromBlocks`) matching Appendix E.
   - Comparison `γ₀ ≤ γ` (`aPosteriori_feasible_of_aPriori_feasible`,
     `aPosterioriOptBound_le_aPrioriOptBound`) between the optimal a posteriori and a priori SDP
     bounds.
-/

public section

namespace Papers.arxiv_2109_11685

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Private Matrix, Polarization, Schur Complement, and Projected-QMI Helpers -/

private theorem isSymm_toBlocks₁₁ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    Ψ.toBlocks₁₁.IsSymm := by
  ext i j; exact congr_fun (congr_fun hΨ (Sum.inl i)) (Sum.inl j)

private theorem isSymm_toBlocks₂₂ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    Ψ.toBlocks₂₂.IsSymm := by
  ext i j; exact congr_fun (congr_fun hΨ (Sum.inr i)) (Sum.inr j)

private theorem toBlocks₂₁_eq_transpose_toBlocks₁₂ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) : Ψ.toBlocks₂₁ = Ψ.toBlocks₁₂ᵀ := by
  ext i j; exact (congr_fun (congr_fun hΨ (Sum.inr i)) (Sum.inl j)).symm

private theorem isSymm_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) : A⁻¹.IsSymm := by
  change A⁻¹ᵀ = A⁻¹; rw [Matrix.transpose_nonsing_inv, hA.eq]

private theorem neg_inv_eq_inv_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv A h])
  · have hneg : ¬ IsUnit (-A).det := fun hu ↦ by
      rw [Matrix.det_neg] at hu
      exact h (((IsUnit.pow _ isUnit_neg_one).mul_left_iff).mp hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hneg, Matrix.nonsing_inv_apply_not_isUnit _ h,
      neg_zero]

private theorem isUnit_det_of_neg_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) : IsUnit A.det := by
  have hdet : (-A).det ≠ 0 := hA.det_pos.ne'
  rw [Matrix.det_neg] at hdet
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)

private theorem isSymm_schurCompl₂₂ {p q : Type*} [Fintype q] [DecidableEq q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) : (schurCompl₂₂ Ψ).IsSymm := by
  rw [schurCompl₂₂_def]
  change (Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ)ᵀ = _
  rw [Matrix.transpose_sub, (isSymm_toBlocks₁₁ hΨ).eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq, Matrix.mul_assoc]

private theorem eq_of_isSymm_of_forall_dotProduct_eq {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : α → ℝ, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B := by
  classical
  have hD : (A - B).IsSymm := hA.sub hB
  have hq : ∀ x : α → ℝ, x ⬝ᵥ (A - B) *ᵥ x = 0 := fun x ↦ by
    rw [Matrix.sub_mulVec, dotProduct_sub, h x, sub_self]
  have hbil : ∀ x y : α → ℝ, x ⬝ᵥ (A - B) *ᵥ y = 0 := fun x y ↦ by
    have hxy := hq (x + y)
    have hsym : y ⬝ᵥ (A - B) *ᵥ x = x ⬝ᵥ (A - B) *ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD.eq, dotProduct_comm]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hq x, hq y, hsym] at hxy
    linarith
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, sub_eq_zero] using hij

private theorem dotProduct_transpose_mul_mul {p r : Type*} [Fintype p] [Fintype r]
    (S : Matrix p p ℝ) (V : Matrix p r ℝ) (x : r → ℝ) :
    x ⬝ᵥ (Vᵀ * S * V) *ᵥ x = (V *ᵥ x) ⬝ᵥ S *ᵥ (V *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem dotProduct_mul_mul_transpose {p r : Type*} [Fintype p] [Fintype r]
    (S : Matrix p p ℝ) (M : Matrix r p ℝ) (x : r → ℝ) :
    x ⬝ᵥ (M * S * Mᵀ) *ᵥ x = (Mᵀ *ᵥ x) ⬝ᵥ S *ᵥ (Mᵀ *ᵥ x) := by
  simpa [Matrix.transpose_transpose] using dotProduct_transpose_mul_mul S Mᵀ x

private theorem dotProduct_isSymm_comm {p : Type*} [Fintype p] {S : Matrix p p ℝ} (hS : S.IsSymm)
    (u v : p → ℝ) : u ⬝ᵥ S *ᵥ v = v ⬝ᵥ S *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]

private theorem dotProduct_fromBlocks_symm {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p p ℝ) (B : Matrix p q ℝ) (C : Matrix q q ℝ) (u : p → ℝ) (v : q → ℝ) :
    Sum.elim u v ⬝ᵥ Matrix.fromBlocks A B Bᵀ C *ᵥ Sum.elim u v =
      u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ B *ᵥ v) + v ⬝ᵥ C *ᵥ v := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
  have hcross : v ⬝ᵥ Bᵀ *ᵥ u = u ⬝ᵥ B *ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  rw [hcross]; ring

private theorem dotProduct_isSymm_sumElim {p q : Type*} [Fintype p] [Fintype q]
    {K : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hK : K.IsSymm) (u : p → ℝ) (v : q → ℝ) :
    Sum.elim u v ⬝ᵥ K *ᵥ Sum.elim u v =
      u ⬝ᵥ K.toBlocks₁₁ *ᵥ u + 2 * (u ⬝ᵥ K.toBlocks₁₂ *ᵥ v) + v ⬝ᵥ K.toBlocks₂₂ *ᵥ v := by
  have hK' : K = Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₁₂ᵀ K.toBlocks₂₂ := by
    rw [← toBlocks₂₁_eq_transpose_toBlocks₁₂ hK, Matrix.fromBlocks_toBlocks]
  conv_lhs => rw [hK']
  exact dotProduct_fromBlocks_symm K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₂ u v

private theorem liftCol_mulVec {p q : Type*} [Fintype p] [DecidableEq p]
    (Z : Matrix p q ℝ) (x : p → ℝ) :
    liftCol Z *ᵥ x = Sum.elim x (Zᵀ *ᵥ x) := by
  ext k
  cases k with
  | inl i => simp [liftCol_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
  | inr j => simp [liftCol_def, Matrix.mulVec, dotProduct]

private theorem systemMatrix_transpose_mulVec {n m p : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTI n m p) (w : n → ℝ) (v : p → ℝ) :
    sys.systemMatrixᵀ *ᵥ Sum.elim w v =
      Sum.elim (sys.Aᵀ *ᵥ w + sys.Cᵀ *ᵥ v) (sys.Bᵀ *ᵥ w + sys.Dᵀ *ᵥ v) := by
  rw [DiscreteLTI.systemMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

private theorem boundedRealMatrix_isSymm {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (sys : DiscreteLTI n m p) {K : Matrix n n ℝ} (hK : K.IsSymm) (γ : ℝ) :
    (boundedRealMatrix sys K γ).IsSymm := by
  rw [boundedRealMatrix_def]
  change (Matrix.fromBlocks K 0 0 1 -
      sys.systemMatrix * Matrix.fromBlocks K 0 0 ((γ ^ 2)⁻¹ • 1) * sys.systemMatrixᵀ)ᵀ = _
  have h1 : (Matrix.fromBlocks K (0 : Matrix n p ℝ) 0 (1 : Matrix p p ℝ))ᵀ =
      Matrix.fromBlocks K 0 0 1 := by simp [Matrix.fromBlocks_transpose, hK.eq]
  have h2 : (Matrix.fromBlocks K (0 : Matrix n m ℝ) 0
      ((γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)))ᵀ =
      Matrix.fromBlocks K 0 0 ((γ ^ 2)⁻¹ • 1) := by simp [Matrix.fromBlocks_transpose, hK.eq]
  rw [Matrix.transpose_sub, h1, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h2, Matrix.mul_assoc]

private theorem dotProduct_boundedReal_diff {n r m p : Type*}
    [Fintype n] [Fintype r] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (γ : ℝ)
    (w₁ : n → ℝ) (w₂ : r → ℝ) (v : p → ℝ) :
    let x : (n ⊕ r) ⊕ p → ℝ := Sum.elim (Sum.elim w₁ w₂) v
    let a₁ : n → ℝ := sys₁.Aᵀ *ᵥ w₁ + sys₁.Cᵀ *ᵥ v
    let a₂ : r → ℝ := sys₂.Aᵀ *ᵥ w₂ - sys₂.Cᵀ *ᵥ v
    let b₁ : m → ℝ := sys₁.Bᵀ *ᵥ w₁ + sys₁.Dᵀ *ᵥ v
    let b₂ : m → ℝ := sys₂.Bᵀ *ᵥ w₂ - sys₂.Dᵀ *ᵥ v
    x ⬝ᵥ boundedRealMatrix (sys₁.diff sys₂) K γ *ᵥ x =
      (w₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ w₁ + 2 * (w₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ w₂) + w₂ ⬝ᵥ K.toBlocks₂₂ *ᵥ w₂) +
      v ⬝ᵥ v -
      (a₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ a₁ + 2 * (a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ a₂) + a₂ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₂) -
      (γ ^ 2)⁻¹ * ((b₁ + b₂) ⬝ᵥ (b₁ + b₂)) := by
  intro x a₁ a₂ b₁ b₂
  have hS : (sys₁.diff sys₂).systemMatrixᵀ *ᵥ x = Sum.elim (Sum.elim a₁ a₂) (b₁ + b₂) := by
    rw [systemMatrix_transpose_mulVec]
    ext ((i | k) | j)
    · simp [a₁, DiscreteLTI.diff_A, DiscreteLTI.diff_C, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    · simp [a₂, DiscreteLTI.diff_A, DiscreteLTI.diff_C, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, sub_eq_add_neg]
    · simp only [b₁, b₂, DiscreteLTI.diff_B, DiscreteLTI.diff_D, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, stackRows_apply_inl, stackRows_apply_inr, Matrix.sub_apply,
        sub_mul, Finset.sum_sub_distrib]
      ring
  rw [boundedRealMatrix_def, Matrix.sub_mulVec, dotProduct_sub, dotProduct_mul_mul_transpose, hS]
  have htop : x ⬝ᵥ Matrix.fromBlocks K 0 0 (1 : Matrix p p ℝ) *ᵥ x =
      Sum.elim w₁ w₂ ⬝ᵥ K *ᵥ Sum.elim w₁ w₂ + v ⬝ᵥ v := by
    simp [x, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have hbot : Sum.elim (Sum.elim a₁ a₂) (b₁ + b₂) ⬝ᵥ
      Matrix.fromBlocks K 0 0 ((γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) *ᵥ
        Sum.elim (Sum.elim a₁ a₂) (b₁ + b₂) =
      Sum.elim a₁ a₂ ⬝ᵥ K *ᵥ Sum.elim a₁ a₂ + (γ ^ 2)⁻¹ * ((b₁ + b₂) ⬝ᵥ (b₁ + b₂)) := by
    simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
      add_zero, zero_add, sumElim_dotProduct_sumElim, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  rw [htop, hbot, dotProduct_isSymm_sumElim hK w₁ w₂, dotProduct_isSymm_sumElim hK a₁ a₂]
  ring

private theorem posDef_transpose_mul_mul {p r : Type*} [Fintype p] [Fintype r]
    {S : Matrix p p ℝ} (hS : S.PosDef) {V : Matrix p r ℝ} (hV : Function.Injective V.mulVec) :
    (Vᵀ * S * V).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    posDef_conjTranspose_mul_mul_of_injective hS hV

private theorem posSemidef_transpose_mul_mul {p r : Type*} [Fintype p] [Finite r]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) (V : Matrix p r ℝ) : (Vᵀ * S * V).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same V

private theorem posSemidef_mul_mul_transpose {p r : Type*} [Fintype p] [Finite r]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) (M : Matrix r p ℝ) : (M * S * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M

private theorem liftCol_injective {p q : Type*} [Fintype p] [DecidableEq p]
    (Z : Matrix p q ℝ) : Function.Injective (liftCol Z).mulVec := by
  intro x₁ x₂ hEq; ext i
  simpa [liftCol_def, Matrix.mulVec, dotProduct, Matrix.one_apply] using congr_fun hEq (Sum.inl i)

private theorem posDef_submatrix_equiv_iff {α β : Type*} (e : α ≃ β) (M : Matrix β β ℝ) :
    (M.submatrix e e).PosDef ↔ M.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.injective⟩
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
    h.submatrix e.symm.injective

private theorem posDef_fromBlocks_iff_inv₂₂ {m n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix m m ℝ) (Y : Matrix m n ℝ) (S : Matrix n n ℝ) :
    (Matrix.fromBlocks P Y Yᵀ S).PosDef ↔ S.PosDef ∧ (P - Y * S⁻¹ * Yᵀ).PosDef := by
  have h := Matrix.PosDef.fromBlocks_iff_pinv₂₂ P Y S
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h]
  constructor
  · rintro ⟨hS, hschur⟩; rw [IsUnit.pinv_eq_inv hS.isUnit] at hschur; exact ⟨hS, hschur⟩
  · rintro ⟨hS, hschur⟩; refine ⟨hS, ?_⟩; rwa [IsUnit.pinv_eq_inv hS.isUnit]

private theorem posDef_fromBlocks_iff_inv₁₁ {m n : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m ℝ) (Y : Matrix m n ℝ) (S : Matrix n n ℝ) :
    (Matrix.fromBlocks P Y Yᵀ S).PosDef ↔ P.PosDef ∧ (S - Yᵀ * P⁻¹ * Y).PosDef := by
  have h := Matrix.PosDef.fromBlocks_iff_pinv₁₁ P Y S
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h]
  constructor
  · rintro ⟨hP, hschur⟩; rw [IsUnit.pinv_eq_inv hP.isUnit] at hschur; exact ⟨hP, hschur⟩
  · rintro ⟨hP, hschur⟩; refine ⟨hP, ?_⟩; rwa [IsUnit.pinv_eq_inv hP.isUnit]

private theorem qmiEval_sub {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (A B : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Z : Matrix p q ℝ) :
    qmiEval (A - B) Z = qmiEval A Z - qmiEval B Z := by
  simp only [qmiEval_def, Matrix.mul_sub, Matrix.sub_mul]

private theorem qmiEval_isSymm {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (Z : Matrix p q ℝ) :
    (qmiEval Ψ Z).IsSymm := by
  rw [qmiEval_def]
  change ((liftCol Z)ᵀ * Ψ * liftCol Z)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΨ.eq,
    Matrix.mul_assoc]

private theorem posDef_blkdiag_posDef {a b : Type*}
    {A : Matrix a a ℝ} {B : Matrix b b ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef :=
  Matrix.PosDef.fromBlocks_diagonal_iff.mpr ⟨hA, hB⟩

private theorem posDef_smul_one {m : Type*} [DecidableEq m] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix m m ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private theorem augProj_injective {n r m : Type*} [Fintype r] [Fintype m] [DecidableEq m]
    {Vhat : Matrix n r ℝ} (hV : Function.Injective Vhat.mulVec) :
    Function.Injective (Matrix.fromBlocks Vhat 0 0 (1 : Matrix m m ℝ)).mulVec := by
  intro x₁ x₂ hEq; ext i
  cases i with
  | inl a =>
    exact congr_fun (hV (by
      ext j; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congr_fun hEq (Sum.inl j))) a
  | inr b =>
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun hEq (Sum.inr b)

private theorem qmiProjMatrix_properties {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype p'] [DecidableEq p'] [Nonempty p'] [Fintype q'] [DecidableEq q'] [Nonempty q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm)
    (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef)
    {V : Matrix q q' ℝ} (hV : Function.Injective V.mulVec)
    {W : Matrix p p' ℝ} (hW : Function.Injective W.mulVec) :
    (qmiProjMatrix Ψ V W).IsSymm ∧
      Bornology.IsBounded (qmiSet (qmiProjMatrix Ψ V W)) ∧
      ∃ Zbar : Matrix p' q' ℝ, (qmiEval (qmiProjMatrix Ψ V W) Zbar).PosDef := by
  classical
  have h22s := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hMs : ((Vᵀ * (Ψ.toBlocks₂₂⁻¹ * V))⁻¹)ᵀ = (Vᵀ * (Ψ.toBlocks₂₂⁻¹ * V))⁻¹ :=
    (isSymm_nonsing_inv (by
      change (Vᵀ * (Ψ.toBlocks₂₂⁻¹ * V))ᵀ = _
      simp [Matrix.transpose_mul, h22s, Matrix.mul_assoc])).eq
  have hPsym : (qmiProjMatrix Ψ V W).IsSymm := by
    rw [qmiProjMatrix_def]
    have hSs := (isSymm_schurCompl₂₂ hΨ).eq
    change (Matrix.fromBlocks _ _ _ _)ᵀ = _
    rw [Matrix.fromBlocks_transpose]
    congr 1
    · simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
        hSs, Matrix.mul_assoc, hMs]
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hMs]
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hMs]
    · simpa [Matrix.mul_assoc] using hMs
  have hP22 : (-(qmiProjMatrix Ψ V W).toBlocks₂₂).PosDef := by
    rw [qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₂₂, ← neg_inv_eq_inv_neg]
    have h1 : -(Vᵀ * Ψ.toBlocks₂₂⁻¹ * V) = Vᵀ * (-Ψ.toBlocks₂₂)⁻¹ * V := by
      rw [neg_inv_eq_inv_neg]; simp
    rw [h1]
    exact (posDef_transpose_mul_mul h22.inv hV).inv
  have hP22u : IsUnit (qmiProjMatrix Ψ V W).toBlocks₂₂.det := isUnit_det_of_neg_posDef hP22
  have hPschur_eq : schurCompl₂₂ (qmiProjMatrix Ψ V W) = Wᵀ * schurCompl₂₂ Ψ * W := by
    rw [schurCompl₂₂_def, qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂]
    set M := (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹
    have hMu : IsUnit M.det := by simpa [qmiProjMatrix_def, M] using hP22u
    have hMs' : Mᵀ = M := by simpa [M, Matrix.mul_assoc] using hMs
    have hcancel : ∀ X : Matrix q' p' ℝ, M * (M⁻¹ * (M * X)) = M * X := fun X ↦ by
      rw [← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M hMu, Matrix.one_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMs', Matrix.mul_assoc]
    rw [hcancel]
    abel
  have hPschur : (schurCompl₂₂ (qmiProjMatrix Ψ V W)).PosDef := by
    rw [hPschur_eq]
    exact posDef_transpose_mul_mul hS hW
  have hbdd : Bornology.IsBounded (qmiSet (qmiProjMatrix Ψ V W)) :=
    ((qmiSet_bounded_nonemptyInterior_iff hPsym).mpr ⟨hP22, hPschur⟩).1
  refine ⟨hPsym, hbdd, -(qmiProjMatrix Ψ V W).toBlocks₁₂ * (qmiProjMatrix Ψ V W).toBlocks₂₂⁻¹, ?_⟩
  rw [qmiEval_complete_square hPsym hP22u]
  simpa [neg_mul] using hPschur

/-! ### Part 1: A Posteriori Error Bound (Proposition 3, Appendix F) -/

/-- Canonical index permutation `(n ⊕ p) ⊕ r ≃ (n ⊕ r) ⊕ p` relating the difference-system
bounded-real matrix to the block-QMI matrix of Appendix F (`e:JTheta`). -/
def aPosterioriPerm (n r p : Type*) : (n ⊕ p) ⊕ r ≃ (n ⊕ r) ⊕ p where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr k => Sum.inl (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr k) => Sum.inr k
    | Sum.inr j => Sum.inl (Sum.inr j)
  left_inv := by rintro ((i | j) | k) <;> rfl
  right_inv := by rintro ((i | k) | j) <;> rfl

@[simp]
theorem aPosterioriPerm_inl_inl {n r p : Type*} (i : n) :
    aPosterioriPerm n r p (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i) := by rfl

@[simp]
theorem aPosterioriPerm_inl_inr {n r p : Type*} (j : p) :
    aPosterioriPerm n r p (Sum.inl (Sum.inr j)) = Sum.inr j := by rfl

@[simp]
theorem aPosterioriPerm_inr {n r p : Type*} (k : r) :
    aPosterioriPerm n r p (Sum.inr k) = Sum.inl (Sum.inr k) := by rfl

/-- Symmetry of the block `Θ̄₁₁` of the a posteriori LMI (21). -/
theorem aPosterioriTheta11_isSymm {n r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (sys₀ : DiscreteLTI r m p) {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (γ₀ : ℝ) :
    (aPosterioriTheta11 sys₀ K γ₀).IsSymm := by
  rw [aPosterioriTheta11_def]
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
    refine ⟨(isSymm_toBlocks₁₁ hK).eq, by simp, by simp, ?_⟩
    simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
      (isSymm_toBlocks₂₂ hK).eq, Matrix.mul_assoc]
  · simp [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_smul]
  · simp [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_smul]
  · simp [Matrix.fromBlocks_transpose, (isSymm_toBlocks₁₁ hK).eq]

/-- Symmetry of the block `Θ̄₂₂` of the a posteriori LMI (21). -/
theorem aPosterioriTheta22_isSymm {n r m p : Type*} [Fintype r] [Fintype m]
    (sys₀ : DiscreteLTI r m p) {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (γ₀ : ℝ) :
    (aPosterioriTheta22 sys₀ K γ₀).IsSymm := by
  rw [aPosterioriTheta22_def]
  change (_ - _ - _)ᵀ = _
  simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
    (isSymm_toBlocks₂₂ hK).eq, Matrix.mul_assoc]

/-- Symmetry of the a posteriori LMI matrix (21) when `N` and `K` are symmetric. -/
theorem aPosterioriLMIMatrix_isSymm {n r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    {N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ} (hN : N.IsSymm)
    (sys₀ : DiscreteLTI r m p) {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (δ γ₀ : ℝ) :
    (aPosterioriLMIMatrix N sys₀ K δ γ₀).IsSymm := by
  rw [aPosterioriLMIMatrix_def]
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  exact ⟨((aPosterioriTheta11_isSymm sys₀ hK γ₀).sub (hN.smul δ)).eq,
    Matrix.transpose_transpose _, rfl, (aPosterioriTheta22_isSymm sys₀ hK γ₀).eq⟩

/-- Algebraic block-QMI congruence identity (`e:JTheta`, `root.tex:2010-2032`): permuting the
indices of `boundedRealMatrix (sys.diff sys₀) K γ₀` by `aPosterioriPerm` yields the block-QMI
matrix formed from `aPosterioriTheta11`, `aPosterioriTheta12`, and `aPosterioriTheta22`. -/
theorem boundedRealMatrix_diff_submatrix_aPosterioriPerm {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (sys : DiscreteLTI n m p) (sys₀ : DiscreteLTI r m p)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (γ₀ : ℝ) :
    (boundedRealMatrix (sys.diff sys₀) K γ₀).submatrix
        (aPosterioriPerm n r p) (aPosterioriPerm n r p) =
      Matrix.fromBlocks
        (qmiEval (aPosterioriTheta11 sys₀ K γ₀) sys.systemMatrix)
        ((liftCol sys.systemMatrix)ᵀ * aPosterioriTheta12 sys₀ K γ₀)
        ((aPosterioriTheta12 sys₀ K γ₀)ᵀ * liftCol sys.systemMatrix)
        (aPosterioriTheta22 sys₀ K γ₀) := by
  classical
  have hLHS_symm :
      ((boundedRealMatrix (sys.diff sys₀) K γ₀).submatrix
        (aPosterioriPerm n r p) (aPosterioriPerm n r p)).IsSymm := by
    change ((boundedRealMatrix (sys.diff sys₀) K γ₀).submatrix _ _)ᵀ = _
    rw [Matrix.transpose_submatrix, (boundedRealMatrix_isSymm (sys.diff sys₀) hK γ₀).eq]
  have hRHS_symm :
      (Matrix.fromBlocks
        (qmiEval (aPosterioriTheta11 sys₀ K γ₀) sys.systemMatrix)
        ((liftCol sys.systemMatrix)ᵀ * aPosterioriTheta12 sys₀ K γ₀)
        ((aPosterioriTheta12 sys₀ K γ₀)ᵀ * liftCol sys.systemMatrix)
        (aPosterioriTheta22 sys₀ K γ₀)).IsSymm := by
    change (Matrix.fromBlocks _ _ _ _)ᵀ = _
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
    exact ⟨(qmiEval_isSymm (aPosterioriTheta11_isSymm sys₀ hK γ₀) sys.systemMatrix).eq,
      by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      (aPosterioriTheta22_isSymm sys₀ hK γ₀).eq⟩
  refine eq_of_isSymm_of_forall_dotProduct_eq hLHS_symm hRHS_symm fun x ↦ ?_
  let w₁ : n → ℝ := fun i ↦ x (Sum.inl (Sum.inl i))
  let v : p → ℝ := fun j ↦ x (Sum.inl (Sum.inr j))
  let w₂ : r → ℝ := fun k ↦ x (Sum.inr k)
  have hx : x = Sum.elim (Sum.elim w₁ v) w₂ := by ext ((i | j) | k) <;> rfl
  let a₁ : n → ℝ := sys.Aᵀ *ᵥ w₁ + sys.Cᵀ *ᵥ v
  let b₁ : m → ℝ := sys.Bᵀ *ᵥ w₁ + sys.Dᵀ *ᵥ v
  let c₀ : r → ℝ := sys₀.Cᵀ *ᵥ v
  let d₀ : m → ℝ := sys₀.Dᵀ *ᵥ v
  let a₀ : r → ℝ := sys₀.Aᵀ *ᵥ w₂
  let b₀ : m → ℝ := sys₀.Bᵀ *ᵥ w₂
  let g : ℝ := (γ₀ ^ 2)⁻¹
  have hLHS :
      x ⬝ᵥ (boundedRealMatrix (sys.diff sys₀) K γ₀).submatrix
        (aPosterioriPerm n r p) (aPosterioriPerm n r p) *ᵥ x =
      Sum.elim (Sum.elim w₁ w₂) v ⬝ᵥ
        boundedRealMatrix (sys.diff sys₀) K γ₀ *ᵥ Sum.elim (Sum.elim w₁ w₂) v := by
    have hperm : ∀ z : (n ⊕ p) ⊕ r → ℝ,
        z ⬝ᵥ (boundedRealMatrix (sys.diff sys₀) K γ₀).submatrix
          (aPosterioriPerm n r p) (aPosterioriPerm n r p) *ᵥ z =
        (z ∘ (aPosterioriPerm n r p).symm) ⬝ᵥ
          boundedRealMatrix (sys.diff sys₀) K γ₀ *ᵥ (z ∘ (aPosterioriPerm n r p).symm) := by
      intro z
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
        (Equiv.sum_comp (aPosterioriPerm n r p) fun t ↦
          (z ∘ (aPosterioriPerm n r p).symm) t *
            ∑ s, boundedRealMatrix (sys.diff sys₀) K γ₀ t s *
              (z ∘ (aPosterioriPerm n r p).symm) s)
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      refine (Finset.sum_congr rfl fun s _ ↦ by simp).trans
        (Equiv.sum_comp (aPosterioriPerm n r p) fun s ↦
          boundedRealMatrix (sys.diff sys₀) K γ₀ (aPosterioriPerm n r p t) s *
            (z ∘ (aPosterioriPerm n r p).symm) s)
    have hcomp : x ∘ (aPosterioriPerm n r p).symm = Sum.elim (Sum.elim w₁ w₂) v := by
      ext ((i | k) | j) <;> rfl
    rw [hperm x, hcomp]
  rw [hLHS, dotProduct_boundedReal_diff sys sys₀ hK γ₀ w₁ w₂ v]
  have hRHS_tr :
      ((liftCol sys.systemMatrix)ᵀ * aPosterioriTheta12 sys₀ K γ₀)ᵀ =
        (aPosterioriTheta12 sys₀ K γ₀)ᵀ * liftCol sys.systemMatrix := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hx, ← hRHS_tr, dotProduct_fromBlocks_symm]
  have hlift : liftCol sys.systemMatrix *ᵥ Sum.elim w₁ v =
      Sum.elim (Sum.elim w₁ v) (Sum.elim a₁ b₁) := by
    rw [liftCol_mulVec, systemMatrix_transpose_mulVec]
  have hterm1 : Sum.elim w₁ v ⬝ᵥ
      qmiEval (aPosterioriTheta11 sys₀ K γ₀) sys.systemMatrix *ᵥ Sum.elim w₁ v =
      w₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ w₁ + v ⬝ᵥ v - c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ c₀ - g * (d₀ ⬝ᵥ d₀) +
      2 * (a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ c₀ + g * (b₁ ⬝ᵥ d₀)) -
      a₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ a₁ - g * (b₁ ⬝ᵥ b₁) := by
    rw [qmiEval_def, dotProduct_transpose_mul_mul, hlift, aPosterioriTheta11_def]
    dsimp only
    have hB12 :
        (Matrix.fromBlocks (0 : Matrix n n ℝ) (0 : Matrix n m ℝ)
          (sys₀.C * K.toBlocks₁₂ᵀ) (g • sys₀.D))ᵀ =
        Matrix.fromBlocks 0 (K.toBlocks₁₂ * sys₀.Cᵀ) 0 (g • sys₀.Dᵀ) := by
      simp [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_smul]
    rw [← hB12, dotProduct_fromBlocks_symm]
    have h11 : Sum.elim w₁ v ⬝ᵥ Matrix.fromBlocks K.toBlocks₁₁ 0 0
        ((1 : Matrix p p ℝ) - sys₀.C * K.toBlocks₂₂ * sys₀.Cᵀ - g • (sys₀.D * sys₀.Dᵀ)) *ᵥ
        Sum.elim w₁ v =
        w₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ w₁ + v ⬝ᵥ v - c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ c₀ - g * (d₀ ⬝ᵥ d₀) := by
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_mul_mul_transpose]
      have hd : v ⬝ᵥ (sys₀.D * sys₀.Dᵀ) *ᵥ v = d₀ ⬝ᵥ d₀ := by
        simpa [d₀, Matrix.mul_one] using dotProduct_mul_mul_transpose (1 : Matrix m m ℝ) sys₀.D v
      rw [hd]; ring
    have h12 : Sum.elim w₁ v ⬝ᵥ Matrix.fromBlocks 0 0 (sys₀.C * K.toBlocks₁₂ᵀ) (g • sys₀.D) *ᵥ
        Sum.elim a₁ b₁ = a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ c₀ + g * (b₁ ⬝ᵥ d₀) := by
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_zero,
        dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hc : v ⬝ᵥ (sys₀.C * K.toBlocks₁₂ᵀ) *ᵥ a₁ = a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ c₀ := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
      have hd : v ⬝ᵥ (sys₀.D *ᵥ b₁) = b₁ ⬝ᵥ d₀ := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [hc, hd]
    have h22 : Sum.elim a₁ b₁ ⬝ᵥ
        Matrix.fromBlocks (-K.toBlocks₁₁) 0 0 (-g • (1 : Matrix m m ℝ)) *ᵥ Sum.elim a₁ b₁ =
        -(a₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ a₁) - g * (b₁ ⬝ᵥ b₁) := by
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, Matrix.neg_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul,
        neg_smul]
      ring
    rw [h11, h12, h22]; ring
  have hterm2 : Sum.elim w₁ v ⬝ᵥ
      ((liftCol sys.systemMatrix)ᵀ * aPosterioriTheta12 sys₀ K γ₀) *ᵥ w₂ =
      w₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ w₂ + c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀ + g * (d₀ ⬝ᵥ b₀) -
      a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ a₀ - g * (b₁ ⬝ᵥ b₀) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hlift,
      aPosterioriTheta12_def]
    dsimp only
    have hstack :
        stackRows (stackRows K.toBlocks₁₂ (sys₀.C * K.toBlocks₂₂ * sys₀.Aᵀ +
            g • (sys₀.D * sys₀.Bᵀ)))
          (stackRows (-K.toBlocks₁₂ * sys₀.Aᵀ) (-g • sys₀.Bᵀ)) *ᵥ w₂ =
        Sum.elim (Sum.elim (K.toBlocks₁₂ *ᵥ w₂)
            ((sys₀.C * K.toBlocks₂₂ * sys₀.Aᵀ + g • (sys₀.D * sys₀.Bᵀ)) *ᵥ w₂))
          (Sum.elim ((-K.toBlocks₁₂ * sys₀.Aᵀ) *ᵥ w₂) ((-g • sys₀.Bᵀ) *ᵥ w₂)) := by
      ext ((i | j) | (i | j)) <;> simp [Matrix.mulVec, dotProduct]
    rw [hstack, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
    have h1 : v ⬝ᵥ (sys₀.C * K.toBlocks₂₂ * sys₀.Aᵀ + g • (sys₀.D * sys₀.Bᵀ)) *ᵥ w₂ =
        c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀ + g * (d₀ ⬝ᵥ b₀) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hc : v ⬝ᵥ (sys₀.C * K.toBlocks₂₂ * sys₀.Aᵀ) *ᵥ w₂ = c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀ := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      have hd : v ⬝ᵥ (sys₀.D * sys₀.Bᵀ) *ᵥ w₂ = d₀ ⬝ᵥ b₀ := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hc, hd]
    have h2 : a₁ ⬝ᵥ (-K.toBlocks₁₂ * sys₀.Aᵀ) *ᵥ w₂ = -(a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ a₀) := by
      rw [Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
    have h3 : b₁ ⬝ᵥ (-g • sys₀.Bᵀ) *ᵥ w₂ = -(g * (b₁ ⬝ᵥ b₀)) := by
      rw [neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul,
        smul_eq_mul]
    rw [h1, h2, h3]; ring
  have hterm3 : w₂ ⬝ᵥ aPosterioriTheta22 sys₀ K γ₀ *ᵥ w₂ =
      w₂ ⬝ᵥ K.toBlocks₂₂ *ᵥ w₂ - a₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀ - g * (b₀ ⬝ᵥ b₀) := by
    rw [aPosterioriTheta22_def, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_mul_mul_transpose]
    have hb : w₂ ⬝ᵥ (sys₀.B * sys₀.Bᵀ) *ᵥ w₂ = b₀ ⬝ᵥ b₀ := by
      simpa [b₀, Matrix.mul_one] using dotProduct_mul_mul_transpose (1 : Matrix m m ℝ) sys₀.B w₂
    rw [hb]
  rw [hterm1, hterm2, hterm3]
  have hK22_sym : c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀ = a₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ c₀ :=
    dotProduct_isSymm_comm (isSymm_toBlocks₂₂ hK) c₀ a₀
  have hba : a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ (a₀ - c₀) =
      a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ a₀ - a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ c₀ := by
    rw [Matrix.mulVec_sub, dotProduct_sub]
  have haa : (a₀ - c₀) ⬝ᵥ K.toBlocks₂₂ *ᵥ (a₀ - c₀) =
      a₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀ - 2 * (c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₀) + c₀ ⬝ᵥ K.toBlocks₂₂ *ᵥ c₀ := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hK22_sym]; ring
  have hbb : (b₁ + (b₀ - d₀)) ⬝ᵥ (b₁ + (b₀ - d₀)) =
      b₁ ⬝ᵥ b₁ + b₀ ⬝ᵥ b₀ + d₀ ⬝ᵥ d₀ + 2 * (b₁ ⬝ᵥ b₀) - 2 * (b₁ ⬝ᵥ d₀) - 2 * (d₀ ⬝ᵥ b₀) := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]
    rw [dotProduct_comm b₀ b₁, dotProduct_comm d₀ b₁, dotProduct_comm b₀ d₀]; ring
  change _ = _
  rw [show sys₀.Aᵀ *ᵥ w₂ - sys₀.Cᵀ *ᵥ v = a₀ - c₀ from rfl,
    show sys₀.Bᵀ *ᵥ w₂ - sys₀.Dᵀ *ᵥ v = b₀ - d₀ from rfl, hba, haa, hbb]
  dsimp only [g]; ring

/-- Equivalence between positive definiteness of `boundedRealMatrix (sys.diff sys₀) K γ₀` and
the block-QMI form (`e:JTheta`, Appendix F). -/
theorem boundedRealMatrix_diff_posDef_iff_aPosterioriBlock {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (sys : DiscreteLTI n m p) (sys₀ : DiscreteLTI r m p)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (γ₀ : ℝ) :
    (boundedRealMatrix (sys.diff sys₀) K γ₀).PosDef ↔
      (Matrix.fromBlocks
        (qmiEval (aPosterioriTheta11 sys₀ K γ₀) sys.systemMatrix)
        ((liftCol sys.systemMatrix)ᵀ * aPosterioriTheta12 sys₀ K γ₀)
        ((aPosterioriTheta12 sys₀ K γ₀)ᵀ * liftCol sys.systemMatrix)
        (aPosterioriTheta22 sys₀ K γ₀)).PosDef := by
  rw [← posDef_submatrix_equiv_iff (aPosterioriPerm n r p),
    boundedRealMatrix_diff_submatrix_aPosterioriPerm sys sys₀ hK γ₀]

/-- Unconditional sufficiency: strict feasibility of the a posteriori LMI (21) with `δ > 0`
implies the difference-system bounded-real inequality for every system explaining the data. -/
theorem boundedReal_posDef_of_aPosterioriLMI {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (sys₀ : DiscreteLTI r m p) {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ γ₀ : ℝ}
    (hK : K.IsSymm) (hδ : 0 < δ)
    (hLMI : (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ γ₀).PosDef) :
    ∀ sys ∈ explainingSystems d nm, (boundedRealMatrix (sys.diff sys₀) K γ₀).PosDef := by
  classical
  let N := dataMatrix d nm
  let Θ₁₁ := aPosterioriTheta11 sys₀ K γ₀
  let Θ₁₂ := aPosterioriTheta12 sys₀ K γ₀
  let Θ₂₂ := aPosterioriTheta22 sys₀ K γ₀
  rw [aPosterioriLMIMatrix_def, posDef_fromBlocks_iff_inv₂₂] at hLMI
  obtain ⟨hΘ₂₂, hschur⟩ := hLMI
  have hschur' : ((Θ₁₁ - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ) - δ • N).PosDef := by
    have heq : (Θ₁₁ - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ) - δ • N = (Θ₁₁ - δ • N) - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ := by abel
    rwa [heq]
  intro sys hsys
  have hZN : (qmiEval N sys.systemMatrix).PosSemidef :=
    mem_qmiSet_iff.mp ((mem_explainingSystems_iff_qmi d nm sys).mp hsys)
  have hF : (qmiEval (Θ₁₁ - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ) sys.systemMatrix).PosDef :=
    strict_matrix_s_lemma_mpr ⟨δ, hδ.le, hschur'⟩ sys.systemMatrix hZN
  have hblock :
      (Matrix.fromBlocks (qmiEval Θ₁₁ sys.systemMatrix)
        ((liftCol sys.systemMatrix)ᵀ * Θ₁₂)
        (Θ₁₂ᵀ * liftCol sys.systemMatrix) Θ₂₂).PosDef := by
    have htr : ((liftCol sys.systemMatrix)ᵀ * Θ₁₂)ᵀ = Θ₁₂ᵀ * liftCol sys.systemMatrix := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← htr, posDef_fromBlocks_iff_inv₂₂]
    refine ⟨hΘ₂₂, ?_⟩
    have heq : qmiEval Θ₁₁ sys.systemMatrix -
        (liftCol sys.systemMatrix)ᵀ * Θ₁₂ * Θ₂₂⁻¹ * ((liftCol sys.systemMatrix)ᵀ * Θ₁₂)ᵀ =
        qmiEval (Θ₁₁ - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ) sys.systemMatrix := by
      rw [htr, qmiEval_sub, qmiEval_def, qmiEval_def]
      simp only [Matrix.mul_assoc]
    rwa [heq]
  exact (boundedRealMatrix_diff_posDef_iff_aPosterioriBlock sys sys₀ hK γ₀).mpr hblock

/-- Sharp common-`K` equivalence of Appendix F (`prop:upper_boundG0`, `root.tex:2002-2041`):
under Blanket Assumption 1, the generalized Slater condition, and full row rank of `[X_-; U_-]`,
a fixed `K > 0` satisfies the difference-system bounded-real inequality (20) for all explaining
systems if and only if there exists `δ > 0` satisfying the a posteriori LMI (21). -/
theorem aPosterioriLMI_iff_forall_boundedReal_posDef {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ m)] [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (sys₀ : DiscreteLTI r m p) {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {γ₀ : ℝ}
    (hK : K.PosDef) (hγ₀ : 0 < γ₀) :
    (∀ sys ∈ explainingSystems d nm, (boundedRealMatrix (sys.diff sys₀) K γ₀).PosDef) ↔
      ∃ δ : ℝ, 0 < δ ∧ (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ γ₀).PosDef := by
  classical
  let N := dataMatrix d nm
  let Θ₁₁ := aPosterioriTheta11 sys₀ K γ₀
  let Θ₁₂ := aPosterioriTheta12 sys₀ K γ₀
  let Θ₂₂ := aPosterioriTheta22 sys₀ K γ₀
  have hKsymm : K.IsSymm := hK.isHermitian.isSymm
  constructor
  · intro hall
    obtain ⟨Sbar, hSbar⟩ := (hasGeneralizedSlater_iff d nm).mp hS
    let sys_s : DiscreteLTI n m p := DiscreteLTI.ofSystemMatrix Sbar
    have hsys_s : sys_s ∈ explainingSystems d nm := by
      rw [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix, mem_qmiSet_iff]
      exact hSbar.posSemidef
    have hblk_s := (boundedRealMatrix_diff_posDef_iff_aPosterioriBlock sys_s sys₀ hKsymm γ₀).mp
      (hall sys_s hsys_s)
    have hΘ₂₂ : Θ₂₂.PosDef := hblk_s.submatrix Sum.inr_injective
    let F : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ := Θ₁₁ - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ
    have hF_symm : F.IsSymm := by
      have h1 := aPosterioriTheta11_isSymm sys₀ hKsymm γ₀
      have h2 : (Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ).IsSymm := by
        change (Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ)ᵀ = _
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (isSymm_nonsing_inv (aPosterioriTheta22_isSymm sys₀ hKsymm γ₀)).eq, Matrix.mul_assoc]
      exact h1.sub h2
    obtain ⟨hN22, hNschur, _⟩ :=
      dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank hL d nm hnm hS hrow
    have hNbdd : Bornology.IsBounded (qmiSet N) :=
      ((qmiSet_bounded_nonemptyInterior_iff (dataMatrix_isSymm d nm)).mpr ⟨hN22, hNschur⟩).1
    have hImp : ∀ Z : Matrix (n ⊕ p) (n ⊕ m) ℝ,
        (qmiEval N Z).PosSemidef → (qmiEval F Z).PosDef := by
      intro Z hZN
      let sys : DiscreteLTI n m p := DiscreteLTI.ofSystemMatrix Z
      have hsys : sys ∈ explainingSystems d nm := by
        rwa [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix, mem_qmiSet_iff]
      have hblk := (boundedRealMatrix_diff_posDef_iff_aPosterioriBlock sys sys₀ hKsymm γ₀).mp
        (hall sys hsys)
      rw [DiscreteLTI.systemMatrix_ofSystemMatrix] at hblk
      have htr : ((liftCol Z)ᵀ * Θ₁₂)ᵀ = Θ₁₂ᵀ * liftCol Z := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← htr, posDef_fromBlocks_iff_inv₂₂] at hblk
      have heq : qmiEval Θ₁₁ Z - (liftCol Z)ᵀ * Θ₁₂ * Θ₂₂⁻¹ * ((liftCol Z)ᵀ * Θ₁₂)ᵀ =
          qmiEval F Z := by
        rw [htr, qmiEval_sub, qmiEval_def, qmiEval_def]
        simp only [Matrix.mul_assoc]
      have hblk2 := hblk.2
      rwa [heq] at hblk2
    obtain ⟨δ, hδ_nn, hF_pd⟩ :=
      strict_matrix_s_lemma_mp hF_symm (dataMatrix_isSymm d nm) hNbdd ⟨Sbar, hSbar⟩ hImp
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne hδ_nn (fun h0 ↦ ?_)
      subst h0
      rw [zero_smul, sub_zero] at hF_pd
      have hsub := hF_pd.submatrix Sum.inr_injective
      obtain ⟨idx⟩ := ‹Nonempty (n ⊕ m)›
      let v : n ⊕ m → ℝ := Pi.single idx (1 : ℝ)
      have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h idx
      have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsub).2 hv_ne
      have hB22_neg_pd : (-Θ₁₁.toBlocks₂₂).PosDef := by
        have hrew : -Θ₁₁.toBlocks₂₂ =
            Matrix.fromBlocks K.toBlocks₁₁ 0 0 (((γ₀ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℝ)) := by
          simp only [Θ₁₁, aPosterioriTheta11_def, Matrix.toBlocks_fromBlocks₂₂,
            Matrix.fromBlocks_neg, neg_neg, neg_zero, neg_smul]
        rw [hrew]
        exact posDef_blkdiag_posDef (hK.submatrix Sum.inl_injective)
          (posDef_smul_one (by positivity))
      have hB22_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB22_neg_pd).2 hv_ne
      let M₂ : Matrix (n ⊕ m) r ℝ := Θ₁₂.submatrix Sum.inr id
      have hquad_eq :
          F.submatrix Sum.inr Sum.inr = Θ₁₁.toBlocks₂₂ - M₂ * Θ₂₂⁻¹ * M₂ᵀ := by
        ext a b
        simp only [F, M₂, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.toBlocks₂₂,
          Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
      have hM_psd : (M₂ * Θ₂₂⁻¹ * M₂ᵀ).PosSemidef :=
        posSemidef_mul_mul_transpose hΘ₂₂.inv.posSemidef M₂
      have hM_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 v
      rw [hquad_eq, Matrix.sub_mulVec, dotProduct_sub] at hv_pos
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hB22_pos hv_pos hM_nn
      linarith
    refine ⟨δ, hδ_pos, ?_⟩
    rw [aPosterioriLMIMatrix_def, posDef_fromBlocks_iff_inv₂₂]
    refine ⟨hΘ₂₂, ?_⟩
    have heq : (Θ₁₁ - δ • N) - Θ₁₂ * Θ₂₂⁻¹ * Θ₁₂ᵀ = F - δ • N := by simp only [F]; abel
    rwa [heq]
  · rintro ⟨δ, hδ, hLMI⟩
    exact boundedReal_posDef_of_aPosterioriLMI d nm sys₀ hKsymm hδ hLMI

/-- Proposition 3 sufficiency (`prop:upper_boundG0`, `root.tex:1126-1136`): strict feasibility of
the a posteriori LMI (21) with `K > 0`, `δ > 0`, `γ₀ > 0` implies Schur stability and
`‖Σ̂₀ - Σ‖_{ℋ_∞} < γ₀` for every system `Σ` explaining the data. -/
theorem aPosteriori_hInftyDist_lt_of_lmi {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (sys₀ : DiscreteLTI r m p) {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ γ₀ : ℝ}
    (hK : K.PosDef) (hδ : 0 < δ) (hγ₀ : 0 < γ₀)
    (hLMI : (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ γ₀).PosDef) :
    ∀ sys ∈ explainingSystems d nm,
      sys.A.IsSchurStable ∧ sys₀.A.IsSchurStable ∧ sys₀.hInftyDist sys < γ₀ := by
  intro sys hsys
  have hBR := boundedReal_posDef_of_aPosterioriLMI d nm sys₀ hK.isHermitian.isSymm hδ hLMI sys hsys
  obtain ⟨hstab₁, hstab₂, hdist⟩ := hInftyDist_lt_of_diff_boundedReal_posDef hK hγ₀ hBR
  exact ⟨hstab₁, hstab₂, by rwa [DiscreteLTI.hInftyDist_comm]⟩

/-- Corollary of Proposition 3 for the unknown true data-generating system (`root.tex:1148`):
if `sys_true` explains the data and the a posteriori LMI (21) holds, then
`‖Σ̂₀ - Σ_true‖_{ℋ_∞} < γ₀`. -/
theorem aPosteriori_hInftyDist_true_lt_of_lmi {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (sys₀ : DiscreteLTI r m p) (sys_true : DiscreteLTI n m p)
    (htrue : sys_true ∈ explainingSystems d nm)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ γ₀ : ℝ}
    (hK : K.PosDef) (hδ : 0 < δ) (hγ₀ : 0 < γ₀)
    (hLMI : (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ γ₀).PosDef) :
    sys₀.hInftyDist sys_true < γ₀ :=
  (aPosteriori_hInftyDist_lt_of_lmi d nm sys₀ hK hδ hγ₀ hLMI sys_true htrue).2.2

/-! ### Part 2: A Priori Error Bound (Theorem 3, Appendix E) -/

/-- Block `Θ₁₁` of the a priori LMI (16) (`e:LMIs`, Appendix E `root.tex:1933-1944`). -/
noncomputable def aPrioriTheta11 {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ :=
  blkdiag4 K.toBlocks₁₁ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₁₁) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))

theorem aPrioriTheta11_def {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    aPrioriTheta11 m p K μ γ =
      blkdiag4 K.toBlocks₁₁ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₁₁) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) := by rfl

/-- Block `Θ₁₂` of the a priori LMI (16) (`e:LMIs`, Appendix E `root.tex:1923-1930`). -/
noncomputable def aPrioriTheta12 {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ :=
  blkdiag4 K.toBlocks₁₂ ((-μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₁₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))

theorem aPrioriTheta12_def {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    aPrioriTheta12 m p K μ γ =
      blkdiag4 K.toBlocks₁₂ ((-μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₁₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) := by rfl

/-- Block `Θ₂₂` of the a priori LMI (16) (`e:LMIs`, Appendix E `root.tex:1933-1944`). -/
noncomputable def aPrioriTheta22 {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ :=
  blkdiag4 K.toBlocks₂₂ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₂₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))

theorem aPrioriTheta22_def {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    aPrioriTheta22 m p K μ γ =
      blkdiag4 K.toBlocks₂₂ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₂₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) := by rfl

/-- Combined Finsler-relaxed block matrix `Θ(K, μ, γ) = [[Θ₁₁, Θ₁₂], [Θ₁₂ᵀ, Θ₂₂]]`
(Appendix E, `QMI_br`). -/
noncomputable def aPrioriTheta {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    Matrix (((n ⊕ p) ⊕ (n ⊕ m)) ⊕ ((r ⊕ p) ⊕ (r ⊕ m)))
      (((n ⊕ p) ⊕ (n ⊕ m)) ⊕ ((r ⊕ p) ⊕ (r ⊕ m))) ℝ :=
  Matrix.fromBlocks (aPrioriTheta11 m p K μ γ) (aPrioriTheta12 m p K μ γ)
    (aPrioriTheta12 m p K μ γ)ᵀ (aPrioriTheta22 m p K μ γ)

theorem aPrioriTheta_def {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (μ γ : ℝ) :
    aPrioriTheta m p K μ γ =
      Matrix.fromBlocks (aPrioriTheta11 m p K μ γ) (aPrioriTheta12 m p K μ γ)
        (aPrioriTheta12 m p K μ γ)ᵀ (aPrioriTheta22 m p K μ γ) := by rfl

/-- Block decomposition of `aPrioriLMIMatrix` in terms of `aPrioriTheta11`, `aPrioriTheta12`,
and `aPrioriTheta22`. -/
theorem aPrioriLMIMatrix_eq_fromBlocks {n r m p : Type*} [DecidableEq m] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ)
    (NVW : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ)
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ γ : ℝ) :
    aPrioriLMIMatrix N NVW K δ η μ γ =
      Matrix.fromBlocks
        (aPrioriTheta11 m p K μ γ - δ • N) (aPrioriTheta12 m p K μ γ)
        (aPrioriTheta12 m p K μ γ)ᵀ (aPrioriTheta22 m p K μ γ - η • NVW) := by
  have htr : (aPrioriTheta12 m p K μ γ)ᵀ =
      blkdiag4 K.toBlocks₁₂ᵀ ((-μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₁₂ᵀ) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) := by
    rw [aPrioriTheta12_def, blkdiag4_def, blkdiag4_def]
    simp [Matrix.fromBlocks_transpose]
  rw [htr, aPrioriLMIMatrix_def, aPrioriTheta11_def, aPrioriTheta12_def, aPrioriTheta22_def]
  ext (i | i) (j | j) <;> simp

/-- Relation between `aPrioriLMIMatrix` and `aPrioriTheta`. -/
theorem aPrioriLMIMatrix_eq_theta_sub {n r m p : Type*} [DecidableEq m] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ)
    (NVW : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ)
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ γ : ℝ) :
    aPrioriLMIMatrix N NVW K δ η μ γ =
      aPrioriTheta m p K μ γ - Matrix.fromBlocks (δ • N) 0 0 (η • NVW) := by
  rw [aPrioriLMIMatrix_eq_fromBlocks, aPrioriTheta_def]
  ext (i | i) (j | j) <;> simp

/-- The embedding matrix `Γ` of Appendix E (`root.tex:1904-1907`), mapping
`((w₁, w₂), v) ∈ (n ⊕ r) ⊕ p` to `((w₁, v), (w₂, -v)) ∈ (n ⊕ p) ⊕ (r ⊕ p)`. -/
def aPrioriGamma (n r p : Type*) [DecidableEq n] [DecidableEq r] [DecidableEq p] :
    Matrix ((n ⊕ p) ⊕ (r ⊕ p)) ((n ⊕ r) ⊕ p) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (0 : Matrix p r ℝ))
    (stackRows (0 : Matrix n p ℝ) (1 : Matrix p p ℝ))
    (Matrix.fromBlocks (0 : Matrix r n ℝ) (1 : Matrix r r ℝ) (0 : Matrix p n ℝ) 0)
    (stackRows (0 : Matrix r p ℝ) (-(1 : Matrix p p ℝ)))

theorem aPrioriGamma_def (n r p : Type*) [DecidableEq n] [DecidableEq r] [DecidableEq p] :
    aPrioriGamma n r p =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 (0 : Matrix p r ℝ))
        (stackRows (0 : Matrix n p ℝ) (1 : Matrix p p ℝ))
        (Matrix.fromBlocks (0 : Matrix r n ℝ) (1 : Matrix r r ℝ) (0 : Matrix p n ℝ) 0)
        (stackRows (0 : Matrix r p ℝ) (-(1 : Matrix p p ℝ))) := by rfl

private theorem aPrioriGamma_mulVec {n r p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p]
    (w₁ : n → ℝ) (w₂ : r → ℝ) (v : p → ℝ) :
    aPrioriGamma n r p *ᵥ Sum.elim (Sum.elim w₁ w₂) v =
      Sum.elim (Sum.elim w₁ v) (Sum.elim w₂ (-v)) := by
  ext ((i | j) | (k | j)) <;>
    simp [aPrioriGamma_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private theorem aPrioriGamma_injective (n r p : Type*)
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p] :
    Function.Injective (aPrioriGamma n r p).mulVec := by
  intro x₁ x₂ hEq
  ext ((i | k) | j)
  · simpa [aPrioriGamma_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      using congr_fun hEq (Sum.inl (Sum.inl i))
  · simpa [aPrioriGamma_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      using congr_fun hEq (Sum.inr (Sum.inl k))
  · simpa [aPrioriGamma_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      using congr_fun hEq (Sum.inl (Sum.inr j))

private theorem aPrioriTheta11_isSymm {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (μ γ : ℝ) :
    (aPrioriTheta11 m p K μ γ).IsSymm := by
  rw [aPrioriTheta11_def, blkdiag4_def]
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  simp [Matrix.fromBlocks_transpose, (isSymm_toBlocks₁₁ hK).eq]

private theorem aPrioriTheta22_isSymm {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (μ γ : ℝ) :
    (aPrioriTheta22 m p K μ γ).IsSymm := by
  rw [aPrioriTheta22_def, blkdiag4_def]
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  simp [Matrix.fromBlocks_transpose, (isSymm_toBlocks₂₂ hK).eq]

private theorem aPrioriTheta_isSymm {n r : Type*} (m p : Type*) [DecidableEq m] [DecidableEq p]
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (μ γ : ℝ) :
    (aPrioriTheta m p K μ γ).IsSymm := by
  rw [aPrioriTheta_def]
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj]
  exact ⟨(aPrioriTheta11_isSymm m p hK μ γ).eq, Matrix.transpose_transpose _, rfl,
    (aPrioriTheta22_isSymm m p hK μ γ).eq⟩

private theorem dotProduct_blkdiag4 {a b c d a' b' c' d' : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [Fintype a'] [Fintype b'] [Fintype c'] [Fintype d']
    (M₁ : Matrix a a' ℝ) (M₂ : Matrix b b' ℝ) (M₃ : Matrix c c' ℝ) (M₄ : Matrix d d' ℝ)
    (u₁ : a → ℝ) (u₂ : b → ℝ) (u₃ : c → ℝ) (u₄ : d → ℝ)
    (v₁ : a' → ℝ) (v₂ : b' → ℝ) (v₃ : c' → ℝ) (v₄ : d' → ℝ) :
    Sum.elim (Sum.elim u₁ u₂) (Sum.elim u₃ u₄) ⬝ᵥ
        blkdiag4 M₁ M₂ M₃ M₄ *ᵥ Sum.elim (Sum.elim v₁ v₂) (Sum.elim v₃ v₄) =
      u₁ ⬝ᵥ M₁ *ᵥ v₁ + u₂ ⬝ᵥ M₂ *ᵥ v₂ + u₃ ⬝ᵥ M₃ *ᵥ v₃ + u₄ ⬝ᵥ M₄ *ᵥ v₄ := by
  simp only [blkdiag4_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim]
  ring

/-- Algebraic QMI + Finsler congruence identity (`QMI_br_Gam` and `QMI_br`,
`root.tex:1881-1944`): for any two systems `sys` and `syshat`, symmetric `K`, and arbitrary
scalars `μ, γ`, conjugating `aPrioriTheta m p K μ γ` by `blkdiag(liftCol Z, liftCol Ẑ) * Γ`
yields `boundedRealMatrix (sys.diff syshat) K γ`, with `μ` cancelling identically. -/
theorem aPriori_boundedReal_identity {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTI n m p) (syshat : DiscreteLTI r m p)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} (hK : K.IsSymm) (μ γ : ℝ) :
    let Jblk := Matrix.fromBlocks (liftCol sys.systemMatrix) 0 0 (liftCol syshat.systemMatrix)
    let Γ := aPrioriGamma n r p
    Γᵀ * Jblkᵀ * aPrioriTheta m p K μ γ * Jblk * Γ =
      boundedRealMatrix (sys.diff syshat) K γ := by
  intro Jblk Γ
  have hLHS_symm : (Γᵀ * Jblkᵀ * aPrioriTheta m p K μ γ * Jblk * Γ).IsSymm := by
    change (Γᵀ * Jblkᵀ * aPrioriTheta m p K μ γ * Jblk * Γ)ᵀ = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (aPrioriTheta_isSymm m p hK μ γ).eq, Matrix.mul_assoc]
  refine eq_of_isSymm_of_forall_dotProduct_eq hLHS_symm
    (boundedRealMatrix_isSymm (sys.diff syshat) hK γ) fun x ↦ ?_
  let w₁ : n → ℝ := fun i ↦ x (Sum.inl (Sum.inl i))
  let w₂ : r → ℝ := fun k ↦ x (Sum.inl (Sum.inr k))
  let v : p → ℝ := fun j ↦ x (Sum.inr j)
  have hx : x = Sum.elim (Sum.elim w₁ w₂) v := by ext ((i | k) | j) <;> rfl
  let a₁ : n → ℝ := sys.Aᵀ *ᵥ w₁ + sys.Cᵀ *ᵥ v
  let a₂ : r → ℝ := syshat.Aᵀ *ᵥ w₂ - syshat.Cᵀ *ᵥ v
  let b₁ : m → ℝ := sys.Bᵀ *ᵥ w₁ + sys.Dᵀ *ᵥ v
  let b₂ : m → ℝ := syshat.Bᵀ *ᵥ w₂ - syshat.Dᵀ *ᵥ v
  have hJG : (Jblk * Γ) *ᵥ x =
      Sum.elim (Sum.elim (Sum.elim w₁ v) (Sum.elim a₁ b₁))
        (Sum.elim (Sum.elim w₂ (-v)) (Sum.elim a₂ b₂)) := by
    rw [← Matrix.mulVec_mulVec, hx, aPrioriGamma_mulVec]
    simp only [Jblk, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, zero_add, liftCol_mulVec, systemMatrix_transpose_mulVec,
      Matrix.mulVec_neg, ← sub_eq_add_neg]
    rfl
  have hquad_lhs : x ⬝ᵥ (Γᵀ * Jblkᵀ * aPrioriTheta m p K μ γ * Jblk * Γ) *ᵥ x =
      ((Jblk * Γ) *ᵥ x) ⬝ᵥ aPrioriTheta m p K μ γ *ᵥ ((Jblk * Γ) *ᵥ x) := by
    have hassoc : Γᵀ * Jblkᵀ * aPrioriTheta m p K μ γ * Jblk * Γ =
        (Jblk * Γ)ᵀ * aPrioriTheta m p K μ γ * (Jblk * Γ) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, dotProduct_transpose_mul_mul]
  have hBR : Sum.elim (Sum.elim w₁ w₂) v ⬝ᵥ
      boundedRealMatrix (sys.diff syshat) K γ *ᵥ Sum.elim (Sum.elim w₁ w₂) v =
      (w₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ w₁ + 2 * (w₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ w₂) + w₂ ⬝ᵥ K.toBlocks₂₂ *ᵥ w₂) +
      v ⬝ᵥ v -
      (a₁ ⬝ᵥ K.toBlocks₁₁ *ᵥ a₁ + 2 * (a₁ ⬝ᵥ K.toBlocks₁₂ *ᵥ a₂) + a₂ ⬝ᵥ K.toBlocks₂₂ *ᵥ a₂) -
      (γ ^ 2)⁻¹ * ((b₁ + b₂) ⬝ᵥ (b₁ + b₂)) :=
    dotProduct_boundedReal_diff sys syshat hK γ w₁ w₂ v
  rw [hquad_lhs, hJG, aPrioriTheta_def, dotProduct_fromBlocks_symm,
    aPrioriTheta11_def, aPrioriTheta12_def, aPrioriTheta22_def,
    dotProduct_blkdiag4, dotProduct_blkdiag4, dotProduct_blkdiag4, hx, hBR]
  have hbb : (b₁ + b₂) ⬝ᵥ (b₁ + b₂) = b₁ ⬝ᵥ b₁ + 2 * (b₁ ⬝ᵥ b₂) + b₂ ⬝ᵥ b₂ := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm b₂ b₁]; ring
  rw [hbb]
  simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul,
    dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Strict feasibility of the a priori LMI (16) implies the difference-system bounded-real
inequality (19) for any pair of systems `sys` and `syshat` satisfying the respective QMIs `N`
and `NVW`. -/
theorem aPriori_boundedReal_posDef_of_lmi {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ}
    {NVW : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ}
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ η μ γ : ℝ}
    (hK : K.IsSymm) (hδ : 0 < δ) (hη : 0 < η)
    (hLMI : (aPrioriLMIMatrix N NVW K δ η μ γ).PosDef)
    {sys : DiscreteLTI n m p} {syshat : DiscreteLTI r m p}
    (hsys : sys.systemMatrix ∈ qmiSet N) (hsyshat : syshat.systemMatrix ∈ qmiSet NVW) :
    (boundedRealMatrix (sys.diff syshat) K γ).PosDef := by
  let Jblk := Matrix.fromBlocks (liftCol sys.systemMatrix) 0 0 (liftCol syshat.systemMatrix)
  have hJblk_inj : Function.Injective Jblk.mulVec := by
    intro x₁ x₂ hEq; ext k
    cases k with
    | inl a =>
      have h1 : liftCol sys.systemMatrix *ᵥ (fun i ↦ x₁ (Sum.inl i)) =
          liftCol sys.systemMatrix *ᵥ (fun i ↦ x₂ (Sum.inl i)) := by
        ext i; simpa [Jblk, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congr_fun hEq (Sum.inl i)
      exact congr_fun (liftCol_injective sys.systemMatrix h1) a
    | inr b =>
      have h2 : liftCol syshat.systemMatrix *ᵥ (fun j ↦ x₁ (Sum.inr j)) =
          liftCol syshat.systemMatrix *ᵥ (fun j ↦ x₂ (Sum.inr j)) := by
        ext j; simpa [Jblk, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          congr_fun hEq (Sum.inr j)
      exact congr_fun (liftCol_injective syshat.systemMatrix h2) b
  have h1 : (Jblkᵀ * aPrioriLMIMatrix N NVW K δ η μ γ * Jblk).PosDef :=
    posDef_transpose_mul_mul hLMI hJblk_inj
  have hdata_psd : (Jblkᵀ * Matrix.fromBlocks (δ • N) 0 0 (η • NVW) * Jblk).PosSemidef := by
    have heq : Jblkᵀ * Matrix.fromBlocks (δ • N) 0 0 (η • NVW) * Jblk =
        Matrix.fromBlocks (δ • qmiEval N sys.systemMatrix) 0 0
          (η • qmiEval NVW syshat.systemMatrix) := by
      simp only [Jblk, qmiEval_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_smul, Matrix.smul_mul, smul_zero]
    rw [heq, Matrix.PosSemidef.fromBlocks_diagonal_iff]
    exact ⟨(mem_qmiSet_iff.mp hsys).smul hδ.le, (mem_qmiSet_iff.mp hsyshat).smul hη.le⟩
  have htheta : (Jblkᵀ * aPrioriTheta m p K μ γ * Jblk).PosDef := by
    have hsplit : Jblkᵀ * aPrioriTheta m p K μ γ * Jblk =
        Jblkᵀ * aPrioriLMIMatrix N NVW K δ η μ γ * Jblk +
          Jblkᵀ * Matrix.fromBlocks (δ • N) 0 0 (η • NVW) * Jblk := by
      rw [aPrioriLMIMatrix_eq_theta_sub, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit]
    exact h1.add_posSemidef hdata_psd
  have hGam := posDef_transpose_mul_mul htheta (aPrioriGamma_injective n r p)
  have hEq := aPriori_boundedReal_identity sys syshat hK μ γ
  have hassoc :
      (aPrioriGamma n r p)ᵀ * (Jblkᵀ * aPrioriTheta m p K μ γ * Jblk) * aPrioriGamma n r p =
      (aPrioriGamma n r p)ᵀ * Jblkᵀ * aPrioriTheta m p K μ γ * Jblk * aPrioriGamma n r p := by
    simp only [Matrix.mul_assoc]
  rwa [hassoc, hEq] at hGam

/-- Theorem 3 sufficiency on arbitrary QMI sets: strict feasibility of the a priori LMI (16)
with `K > 0`, `δ > 0`, `η > 0`, `γ > 0` implies Schur stability and `‖Σ̂ - Σ‖_{ℋ_∞} < γ` for
every `sys` with `sys.systemMatrix ∈ qmiSet N` and `syshat` with
`syshat.systemMatrix ∈ qmiSet NVW`. -/
theorem aPriori_hInftyDist_lt_of_lmi_qmi {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ}
    {NVW : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ}
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ η μ γ : ℝ}
    (hK : K.PosDef) (hδ : 0 < δ) (hη : 0 < η) (hγ : 0 < γ)
    (hLMI : (aPrioriLMIMatrix N NVW K δ η μ γ).PosDef)
    {sys : DiscreteLTI n m p} {syshat : DiscreteLTI r m p}
    (hsys : sys.systemMatrix ∈ qmiSet N) (hsyshat : syshat.systemMatrix ∈ qmiSet NVW) :
    sys.A.IsSchurStable ∧ syshat.A.IsSchurStable ∧ syshat.hInftyDist sys < γ := by
  have hBR := aPriori_boundedReal_posDef_of_lmi hK.isHermitian.isSymm hδ hη hLMI hsys hsyshat
  obtain ⟨hstab₁, hstab₂, hdist⟩ := hInftyDist_lt_of_diff_boundedReal_posDef hK hγ hBR
  exact ⟨hstab₁, hstab₂, by rwa [DiscreteLTI.hInftyDist_comm]⟩

/-- Theorem 3 sufficiency (`thm:maxG1G2`, `root.tex:1017-1028`): under Blanket Assumption 1,
the generalized Slater condition, full row rank of `[X_-; U_-]`, and Petrov-Galerkin
biorthogonality `Ŵᵀ V̂ = I`, strict feasibility of the a priori LMI (16) implies Schur stability
and `‖Σ̂ - Σ‖_{ℋ_∞} < γ` for all `Σ ∈ Σ_data` and all `Σ̂ ∈ Σ_{V̂,Ŵ}`. -/
theorem aPriori_hInftyDist_lt_of_lmi {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ η μ γ : ℝ}
    (hK : K.PosDef) (hδ : 0 < δ) (hη : 0 < η) (hγ : 0 < γ)
    (hLMI : (aPrioriLMIMatrix (dataMatrix d nm)
      (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
      K δ η μ γ).PosDef) :
    ∀ sys ∈ explainingSystems d nm, ∀ syshat ∈ reducedSystems d nm Vhat What,
      sys.A.IsSchurStable ∧ syshat.A.IsSchurStable ∧ syshat.hInftyDist sys < γ := by
  have hred := reducedSystems_eq_qmi hL d nm hnm hS hrow Vhat What hWV
  intro sys hsys syshat hsyshat
  have hsys_qmi := (mem_explainingSystems_iff_qmi d nm sys).mp hsys
  have hsyshat_qmi : syshat.systemMatrix ∈
      qmiSet (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What)) := by
    rw [hred] at hsyshat; exact hsyshat
  exact aPriori_hInftyDist_lt_of_lmi_qmi hK hδ hη hγ hLMI hsys_qmi hsyshat_qmi

/-- Corollary of Theorem 3 for the unknown true data-generating system (`root.tex:1009, 1068`):
under the standing hypotheses and strict feasibility of the a priori LMI (16), every reduced
model `Σ̂₀ ∈ Σ_{V̂,Ŵ}` satisfies `‖Σ̂₀ - Σ_true‖_{ℋ_∞} < γ`. -/
theorem aPriori_hInftyDist_true_lt_of_lmi {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1)
    (sys_true : DiscreteLTI n m p) (syshat₀ : DiscreteLTI r m p)
    (htrue : sys_true ∈ explainingSystems d nm) (hred₀ : syshat₀ ∈ reducedSystems d nm Vhat What)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ η μ γ : ℝ}
    (hK : K.PosDef) (hδ : 0 < δ) (hη : 0 < η) (hγ : 0 < γ)
    (hLMI : (aPrioriLMIMatrix (dataMatrix d nm)
      (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
      K δ η μ γ).PosDef) :
    syshat₀.hInftyDist sys_true < γ :=
  (aPriori_hInftyDist_lt_of_lmi hL d nm hnm hS hrow Vhat What hWV hK hδ hη hγ hLMI
    sys_true htrue syshat₀ hred₀).2.2

/-- Sharp two-step Schur-QMI equivalence of Appendix E (`root.tex:1957-1971`): for fixed `K > 0`,
`μ`, and `γ > 0`, strict feasibility of the a priori LMI (16) for some `δ > 0, η > 0` holds if
and only if there exists `δ > 0` such that `Θ₁₁ - δ N > 0` and the Schur-complement QMI
`Ĵᵀ (Θ₂₂ - Θ₁₂ᵀ (Θ₁₁ - δ N)⁻¹ Θ₁₂) Ĵ > 0` holds for every reduced-order model `Σ̂ ∈ Σ_{V̂,Ŵ}`. -/
theorem aPrioriLMI_iff_schur_qmi {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] [Nonempty (r ⊕ m)] [Nonempty (r ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {μ γ : ℝ}
    (hK : K.PosDef) (hγ : 0 < γ) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      (aPrioriLMIMatrix (dataMatrix d nm)
        (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
        K δ η μ γ).PosDef) ↔
      ∃ δ : ℝ, 0 < δ ∧
        (aPrioriTheta11 m p K μ γ - δ • dataMatrix d nm).PosDef ∧
        ∀ syshat ∈ reducedSystems d nm Vhat What,
          (qmiEval
            (aPrioriTheta22 m p K μ γ -
              (aPrioriTheta12 m p K μ γ)ᵀ * (aPrioriTheta11 m p K μ γ - δ • dataMatrix d nm)⁻¹ *
                aPrioriTheta12 m p K μ γ)
            syshat.systemMatrix).PosDef := by
  let N := dataMatrix d nm
  let NVW := qmiProjMatrix N (augRightProj Vhat) (augLeftProj What)
  let Θ₁₁ := aPrioriTheta11 m p K μ γ
  let Θ₁₂ := aPrioriTheta12 m p K μ γ
  let Θ₂₂ := aPrioriTheta22 m p K μ γ
  have hKsymm : K.IsSymm := hK.isHermitian.isSymm
  have hred := reducedSystems_eq_qmi hL d nm hnm hS hrow Vhat What hWV
  constructor
  · rintro ⟨δ, hδ, η, hη, hLMI⟩
    rw [aPrioriLMIMatrix_eq_fromBlocks, posDef_fromBlocks_iff_inv₁₁] at hLMI
    obtain ⟨hP, hschur⟩ := hLMI
    refine ⟨δ, hδ, hP, fun syshat hsyshat ↦ ?_⟩
    have hZhat : (qmiEval NVW syshat.systemMatrix).PosSemidef := by
      rw [hred] at hsyshat; exact mem_qmiSet_iff.mp hsyshat
    have hschur' : ((Θ₂₂ - Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂) - η • NVW).PosDef := by
      have heq : (Θ₂₂ - Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂) - η • NVW =
          (Θ₂₂ - η • NVW) - Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂ := by abel
      rwa [heq]
    exact strict_matrix_s_lemma_mpr ⟨η, hη.le, hschur'⟩ syshat.systemMatrix hZhat
  · rintro ⟨δ, hδ, hP, hall⟩
    obtain ⟨hN22, hNschur, _⟩ :=
      dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank hL d nm hnm hS hrow
    have hVhat : Function.Injective Vhat.mulVec := fun x₁ x₂ hEq ↦ by
      have h1 := congrArg Whatᵀ.mulVec hEq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    have hWhat : Function.Injective What.mulVec := by
      have hVW : Vhatᵀ * What = 1 := by
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hWV
      intro x₁ x₂ hEq; have h1 := congrArg Vhatᵀ.mulVec hEq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
    have hVinj : Function.Injective (augRightProj (m := m) Vhat).mulVec := by
      rw [augRightProj_def]; exact augProj_injective hVhat
    have hWinj : Function.Injective (augLeftProj (p := p) What).mulVec := by
      rw [augLeftProj_def]; exact augProj_injective hWhat
    obtain ⟨hNVW_symm, hNVW_bdd, hNVW_slater⟩ :=
      qmiProjMatrix_properties (dataMatrix_isSymm d nm) hN22 hNschur hVinj hWinj
    let F : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ :=
      Θ₂₂ - Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂
    have hF_symm : F.IsSymm := by
      have h1 := aPrioriTheta22_isSymm m p hKsymm μ γ
      have hPsym : (Θ₁₁ - δ • N).IsSymm :=
        (aPrioriTheta11_isSymm m p hKsymm μ γ).sub ((dataMatrix_isSymm d nm).smul δ)
      have h2 : (Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂).IsSymm := by
        change (Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂)ᵀ = _
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (isSymm_nonsing_inv hPsym).eq, Matrix.mul_assoc]
      exact h1.sub h2
    have hImp : ∀ Zhat : Matrix (r ⊕ p) (r ⊕ m) ℝ,
        (qmiEval NVW Zhat).PosSemidef → (qmiEval F Zhat).PosDef := by
      intro Zhat hZhat
      let syshat : DiscreteLTI r m p := DiscreteLTI.ofSystemMatrix Zhat
      have hmem : syshat ∈ reducedSystems d nm Vhat What := by
        rw [hred]
        change syshat.systemMatrix ∈ qmiSet NVW
        rwa [DiscreteLTI.systemMatrix_ofSystemMatrix, mem_qmiSet_iff]
      simpa [syshat] using hall syshat hmem
    obtain ⟨η, hη_nn, hF_pd⟩ :=
      strict_matrix_s_lemma_mp hF_symm hNVW_symm hNVW_bdd hNVW_slater hImp
    have hη_pos : 0 < η := by
      refine lt_of_le_of_ne hη_nn (fun h0 ↦ ?_)
      subst h0
      rw [zero_smul, sub_zero] at hF_pd
      have hsub := hF_pd.submatrix Sum.inr_injective
      obtain ⟨idx⟩ := ‹Nonempty (r ⊕ m)›
      let v : r ⊕ m → ℝ := Pi.single idx (1 : ℝ)
      have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h idx
      have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsub).2 hv_ne
      have h22_neg_pd : (-Θ₂₂.toBlocks₂₂).PosDef := by
        have hrew : -Θ₂₂.toBlocks₂₂ =
            Matrix.fromBlocks K.toBlocks₂₂ 0 0 (((γ ^ 2)⁻¹ : ℝ) • (1 : Matrix m m ℝ)) := by
          simp only [Θ₂₂, aPrioriTheta22_def, blkdiag4_def, Matrix.toBlocks_fromBlocks₂₂,
            Matrix.fromBlocks_neg, neg_neg, neg_zero, neg_smul]
        rw [hrew]
        exact posDef_blkdiag_posDef (hK.submatrix Sum.inr_injective)
          (posDef_smul_one (by positivity))
      have h22_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp h22_neg_pd).2 hv_ne
      let M₂ : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) (r ⊕ m) ℝ := Θ₁₂.submatrix id Sum.inr
      have hquad_eq :
          F.submatrix Sum.inr Sum.inr = Θ₂₂.toBlocks₂₂ - M₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * M₂ := by
        ext a b
        simp only [F, M₂, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.toBlocks₂₂,
          Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
      have hM_psd : (M₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * M₂).PosSemidef :=
        posSemidef_transpose_mul_mul hP.inv.posSemidef M₂
      have hM_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 v
      rw [hquad_eq, Matrix.sub_mulVec, dotProduct_sub] at hv_pos
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h22_pos hv_pos hM_nn
      linarith
    refine ⟨δ, hδ, η, hη_pos, ?_⟩
    rw [aPrioriLMIMatrix_eq_fromBlocks, posDef_fromBlocks_iff_inv₁₁]
    refine ⟨hP, ?_⟩
    have heq : (Θ₂₂ - η • NVW) - Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂ = F - η • NVW := by
      simp only [F]; abel
    rwa [heq]

/-- Block-matrix reformulation of the Appendix E Schur-QMI equivalence (`root.tex:1958-1961`):
strict feasibility of the a priori LMI (16) for some `δ > 0, η > 0` holds if and only if there
exists `δ > 0` such that the intermediate block matrix `[[Θ₁₁ - δ N, Θ₁₂ Ĵ], [Ĵᵀ Θ₁₂ᵀ, Ĵᵀ Θ₂₂ Ĵ]]`
is positive definite for every reduced-order model `Σ̂ ∈ Σ_{V̂,Ŵ}`. -/
theorem aPrioriLMI_iff_schur_fromBlocks {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] [Nonempty (r ⊕ m)] [Nonempty (r ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {μ γ : ℝ}
    (hK : K.PosDef) (hγ : 0 < γ) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧
      (aPrioriLMIMatrix (dataMatrix d nm)
        (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
        K δ η μ γ).PosDef) ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ syshat ∈ reducedSystems d nm Vhat What,
          (Matrix.fromBlocks
            (aPrioriTheta11 m p K μ γ - δ • dataMatrix d nm)
            (aPrioriTheta12 m p K μ γ * liftCol syshat.systemMatrix)
            ((liftCol syshat.systemMatrix)ᵀ * (aPrioriTheta12 m p K μ γ)ᵀ)
            (qmiEval (aPrioriTheta22 m p K μ γ) syshat.systemMatrix)).PosDef := by
  rw [aPrioriLMI_iff_schur_qmi hL d nm hnm hS hrow Vhat What hWV hK hγ]
  let N := dataMatrix d nm
  let Θ₁₁ := aPrioriTheta11 m p K μ γ
  let Θ₁₂ := aPrioriTheta12 m p K μ γ
  let Θ₂₂ := aPrioriTheta22 m p K μ γ
  have htr : ∀ syshat : DiscreteLTI r m p,
      (Θ₁₂ * liftCol syshat.systemMatrix)ᵀ = (liftCol syshat.systemMatrix)ᵀ * Θ₁₂ᵀ := fun syshat ↦
    Matrix.transpose_mul Θ₁₂ (liftCol syshat.systemMatrix)
  have hschur_eq : ∀ (δ : ℝ) (syshat : DiscreteLTI r m p),
      qmiEval Θ₂₂ syshat.systemMatrix -
          (Θ₁₂ * liftCol syshat.systemMatrix)ᵀ * (Θ₁₁ - δ • N)⁻¹ *
            (Θ₁₂ * liftCol syshat.systemMatrix) =
        qmiEval (Θ₂₂ - Θ₁₂ᵀ * (Θ₁₁ - δ • N)⁻¹ * Θ₁₂) syshat.systemMatrix := fun δ syshat ↦ by
    rw [htr syshat, qmiEval_sub, qmiEval_def, qmiEval_def]
    simp only [Matrix.mul_assoc]
  constructor
  · rintro ⟨δ, hδ, hP, hall⟩
    refine ⟨δ, hδ, fun syshat hsyshat ↦ ?_⟩
    rw [← htr syshat, posDef_fromBlocks_iff_inv₁₁, hschur_eq δ syshat]
    exact ⟨hP, hall syshat hsyshat⟩
  · rintro ⟨δ, hδ, hall⟩
    obtain ⟨Sbar, hSbar⟩ := (hasGeneralizedSlater_iff d nm).mp hS
    let sys_s : DiscreteLTI n m p := DiscreteLTI.ofSystemMatrix Sbar
    have hsys_s : sys_s ∈ explainingSystems d nm := by
      rw [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix, mem_qmiSet_iff]
      exact hSbar.posSemidef
    have hred_s : sys_s.petrovGalerkin Vhat What ∈ reducedSystems d nm Vhat What :=
      true_reduced_mem_reducedSystems d nm Vhat What sys_s hsys_s
    have hP : (Θ₁₁ - δ • N).PosDef := (hall _ hred_s).submatrix Sum.inl_injective
    refine ⟨δ, hδ, hP, fun syshat hsyshat ↦ ?_⟩
    have hblk := hall syshat hsyshat
    rw [← htr syshat, posDef_fromBlocks_iff_inv₁₁, hschur_eq δ syshat] at hblk
    exact hblk.2

/-! ### Comparison of A Posteriori and A Priori Bounds (`γ₀ ≤ γ`, `root.tex:1149`) -/

/-- Pointwise SDP feasibility dominance (`root.tex:1149`): if `(K, δ, η, μ, γ)` is feasible for
the a priori LMI (16), then for every reduced-order model `Σ̂₀ ∈ Σ_{V̂,Ŵ}` there exists `δ₀ > 0`
such that `(K, δ₀, γ)` is feasible for the a posteriori LMI (21). -/
theorem aPosteriori_feasible_of_aPriori_feasible {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ m)] [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1)
    {K : Matrix (n ⊕ r) (n ⊕ r) ℝ} {δ η μ γ : ℝ}
    (hK : K.PosDef) (hδ : 0 < δ) (hη : 0 < η) (hγ : 0 < γ)
    (hLMI : (aPrioriLMIMatrix (dataMatrix d nm)
      (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
      K δ η μ γ).PosDef)
    {sys₀ : DiscreteLTI r m p} (hsys₀ : sys₀ ∈ reducedSystems d nm Vhat What) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ₀ γ).PosDef := by
  have hred := reducedSystems_eq_qmi hL d nm hnm hS hrow Vhat What hWV
  have hsys₀_qmi : sys₀.systemMatrix ∈
      qmiSet (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What)) := by
    rw [hred] at hsys₀; exact hsys₀
  rw [← aPosterioriLMI_iff_forall_boundedReal_posDef hL d nm hnm hS hrow sys₀ hK hγ]
  intro sys hsys
  exact aPriori_boundedReal_posDef_of_lmi hK.isHermitian.isSymm hδ hη hLMI
    ((mem_explainingSystems_iff_qmi d nm sys).mp hsys) hsys₀_qmi

/-- Optimal value `γ` of the a priori error-bound semidefinite program (`prob:opt`,
`root.tex:1062-1067`). -/
noncomputable def aPrioriOptBound {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (Vhat What : Matrix n r ℝ) : ℝ :=
  sInf {γ : ℝ | 0 < γ ∧ ∃ (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ : ℝ),
    K.PosDef ∧ 0 < δ ∧ 0 < η ∧
      (aPrioriLMIMatrix (dataMatrix d nm)
        (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
        K δ η μ γ).PosDef}

theorem aPrioriOptBound_def {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (Vhat What : Matrix n r ℝ) :
    aPrioriOptBound d nm Vhat What =
      sInf {γ : ℝ | 0 < γ ∧ ∃ (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ : ℝ),
        K.PosDef ∧ 0 < δ ∧ 0 < η ∧
          (aPrioriLMIMatrix (dataMatrix d nm)
            (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
            K δ η μ γ).PosDef} := by rfl

/-- Optimal value `γ₀` of the a posteriori error-bound semidefinite program (`prob:opt0`,
`root.tex:1142-1147`). -/
noncomputable def aPosterioriOptBound {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (sys₀ : DiscreteLTI r m p) : ℝ :=
  sInf {γ₀ : ℝ | 0 < γ₀ ∧ ∃ (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ : ℝ),
    K.PosDef ∧ 0 < δ ∧ (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ γ₀).PosDef}

theorem aPosterioriOptBound_def {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (sys₀ : DiscreteLTI r m p) :
    aPosterioriOptBound d nm sys₀ =
      sInf {γ₀ : ℝ | 0 < γ₀ ∧ ∃ (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ : ℝ),
        K.PosDef ∧ 0 < δ ∧ (aPosterioriLMIMatrix (dataMatrix d nm) sys₀ K δ γ₀).PosDef} := by rfl

/-- Ordering `γ₀ ≤ γ` (`root.tex:1149`): whenever the a priori SDP (`prob:opt`) is feasible, the
optimal a posteriori bound `aPosterioriOptBound d nm sys₀` for any reduced-order model
`sys₀ ∈ Σ_{V̂,Ŵ}` is no larger than the optimal a priori bound `aPrioriOptBound d nm Vhat What`. -/
theorem aPosterioriOptBound_le_aPrioriOptBound {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ m)] [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus)
    (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1)
    {sys₀ : DiscreteLTI r m p} (hsys₀ : sys₀ ∈ reducedSystems d nm Vhat What)
    (hfeas : ∃ (γ : ℝ) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ : ℝ),
      0 < γ ∧ K.PosDef ∧ 0 < δ ∧ 0 < η ∧
        (aPrioriLMIMatrix (dataMatrix d nm)
          (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))
          K δ η μ γ).PosDef) :
    aPosterioriOptBound d nm sys₀ ≤ aPrioriOptBound d nm Vhat What := by
  rw [aPosterioriOptBound_def, aPrioriOptBound_def]
  apply csInf_le_csInf
  · exact ⟨0, fun _ h ↦ h.1.le⟩
  · rcases hfeas with ⟨γ, K, δ, η, μ, hγ, hK, hδ, hη, hLMI⟩
    exact ⟨γ, hγ, K, δ, η, μ, hK, hδ, hη, hLMI⟩
  · rintro γ ⟨hγ, K, δ, η, μ, hK, hδ, hη, hLMI⟩
    obtain ⟨δ₀, hδ₀, hLMI₀⟩ :=
      aPosteriori_feasible_of_aPriori_feasible hL d nm hnm hS hrow Vhat What hWV
        hK hδ hη hγ hLMI hsys₀
    exact ⟨hγ, K, δ₀, hK, hδ₀, hLMI₀⟩

end Papers.arxiv_2109_11685

end
