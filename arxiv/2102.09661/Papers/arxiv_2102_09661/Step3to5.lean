module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import Papers.arxiv_2102_09661.Genericity
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixCompletion.Jennrich
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Steps 3–5 of Tensor Recovery: Second Sylvester System, Jennrich Step, and Third Factor

This module formalizes Steps 3, 4, and 5 of the recovery algorithm of `arXiv:2102.09661`
(`draft.tex`, Sections `\ref{sec:details3}`–`\ref{sec:details5}` and Appendix B).
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

section SymSwitch

/-- Characterization of when `M * X` is symmetric for a matrix `M` with injective `mulVec`. -/
theorem sym_switch_iff {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ}
    (hM : Function.Injective M.mulVec) (X : Matrix (Fin q) (Fin p) ℝ) :
    (M * X).IsSymm ↔ ∃ S : Matrix (Fin q) (Fin q) ℝ, S.IsSymm ∧ Xᵀ = M * S := by
  constructor
  · intro hsym
    have hMp : M.pinv * M = 1 := Matrix.pinv_mul_self_eq_one_of_mulVec_injective hM
    refine ⟨M.pinv * (M * X) * (M.pinv)ᵀ, ?_, ?_⟩
    · rw [Matrix.IsSymm]
      calc (M.pinv * (M * X) * (M.pinv)ᵀ)ᵀ
          = (M.pinv)ᵀᵀ * (M.pinv * (M * X))ᵀ := Matrix.transpose_mul _ _
        _ = M.pinv * ((M * X)ᵀ * (M.pinv)ᵀ) := by
          rw [Matrix.transpose_transpose, Matrix.transpose_mul]
        _ = M.pinv * ((M * X) * (M.pinv)ᵀ) := by rw [hsym.eq]
        _ = M.pinv * (M * X) * (M.pinv)ᵀ := by rw [← Matrix.mul_assoc]
    · calc Xᵀ = ((1 : Matrix (Fin q) (Fin q) ℝ) * X)ᵀ := by rw [Matrix.one_mul]
        _ = ((M.pinv * M) * X)ᵀ := by rw [hMp]
        _ = (M.pinv * (M * X))ᵀ := by rw [Matrix.mul_assoc]
        _ = (M * X)ᵀ * (M.pinv)ᵀ := Matrix.transpose_mul _ _
        _ = (M * X) * (M.pinv)ᵀ := by rw [hsym.eq]
        _ = M * ((1 : Matrix (Fin q) (Fin q) ℝ) * X) * (M.pinv)ᵀ := by rw [Matrix.one_mul]
        _ = M * ((M.pinv * M) * X) * (M.pinv)ᵀ := by rw [hMp]
        _ = M * (M.pinv * (M * X) * (M.pinv)ᵀ) := by simp only [Matrix.mul_assoc]
  · rintro ⟨S, hS, hXT⟩
    have hX : X = S * Mᵀ := by
      calc X = Xᵀᵀ := (Matrix.transpose_transpose X).symm
        _ = (M * S)ᵀ := by rw [hXT]
        _ = Sᵀ * Mᵀ := Matrix.transpose_mul M S
        _ = S * Mᵀ := by rw [hS.eq]
    rw [Matrix.IsSymm, hX]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]

end SymSwitch

/-! ### 2. Genericity of structured block matrices (`lemma:full_rank`) -/

section FullRank

/-- Block matrix `[M_jᵀ(I, J) | -M_iᵀ(I, K)]` with row index `I` and column index `↥J ⊕ ↥K`,
where `M_l = cpSliceMatrix A B C l`. -/
def fullRankPart1Mat {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (I J K : Finset (Fin n)) (i j : Fin n) : Matrix ↥I (↥J ⊕ ↥K) ℝ :=
  Matrix.of fun r₀ ↦ Sum.elim
    (fun k₀ : J ↦ (cpSliceMatrix A B C j)ᵀ r₀.1 k₀.1)
    (fun k₀ : K ↦ -(cpSliceMatrix A B C i)ᵀ r₀.1 k₀.1)

@[simp, grind =] theorem fullRankPart1Mat_apply_inl {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (I J K : Finset (Fin n)) (i j : Fin n) (r₀ : ↥I) (k₀ : ↥J) :
    fullRankPart1Mat A B C I J K i j r₀ (Sum.inl k₀) = (cpSliceMatrix A B C j)ᵀ r₀.1 k₀.1 := by
  rfl

@[simp, grind =] theorem fullRankPart1Mat_apply_inr {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (I J K : Finset (Fin n)) (i j : Fin n) (r₀ : ↥I) (k₀ : ↥K) :
    fullRankPart1Mat A B C I J K i j r₀ (Sum.inr k₀) = -(cpSliceMatrix A B C i)ᵀ r₀.1 k₀.1 := by
  rfl

/-- Block matrix `[M_iᵀ(:, J) | -M_jᵀ(:, I) | M_iᵀ(:, K) | -M_kᵀ(:, I)]` with row index
`Fin n` and column index `(↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)`, where `M_l = cpSliceMatrix A B C l`. -/
def fullRankPart2Mat {n r : ℕ} (A B C : Matrix (Fin n) (Fin r) ℝ)
    (I J K : Finset (Fin n)) (i j k : Fin n) :
    Matrix (Fin n) ((↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)) ℝ :=
  Matrix.of fun r₀ ↦ Sum.elim
    (Sum.elim
      (fun c₀ : J ↦ (cpSliceMatrix A B C i)ᵀ r₀ c₀.1)
      (fun c₀ : I ↦ -(cpSliceMatrix A B C j)ᵀ r₀ c₀.1))
    (Sum.elim
      (fun c₀ : K ↦ (cpSliceMatrix A B C i)ᵀ r₀ c₀.1)
      (fun c₀ : I ↦ -(cpSliceMatrix A B C k)ᵀ r₀ c₀.1))

@[simp, grind =] theorem fullRankPart2Mat_apply_inl_inl {n r : ℕ}
    (A B C : Matrix (Fin n) (Fin r) ℝ) (I J K : Finset (Fin n)) (i j k : Fin n)
    (r₀ : Fin n) (c₀ : ↥J) :
    fullRankPart2Mat A B C I J K i j k r₀ (Sum.inl (Sum.inl c₀)) =
      (cpSliceMatrix A B C i)ᵀ r₀ c₀.1 := by rfl

@[simp, grind =] theorem fullRankPart2Mat_apply_inl_inr {n r : ℕ}
    (A B C : Matrix (Fin n) (Fin r) ℝ) (I J K : Finset (Fin n)) (i j k : Fin n)
    (r₀ : Fin n) (c₀ : ↥I) :
    fullRankPart2Mat A B C I J K i j k r₀ (Sum.inl (Sum.inr c₀)) =
      -(cpSliceMatrix A B C j)ᵀ r₀ c₀.1 := by rfl

@[simp, grind =] theorem fullRankPart2Mat_apply_inr_inl {n r : ℕ}
    (A B C : Matrix (Fin n) (Fin r) ℝ) (I J K : Finset (Fin n)) (i j k : Fin n)
    (r₀ : Fin n) (c₀ : ↥K) :
    fullRankPart2Mat A B C I J K i j k r₀ (Sum.inr (Sum.inl c₀)) =
      (cpSliceMatrix A B C i)ᵀ r₀ c₀.1 := by rfl

@[simp, grind =] theorem fullRankPart2Mat_apply_inr_inr {n r : ℕ}
    (A B C : Matrix (Fin n) (Fin r) ℝ) (I J K : Finset (Fin n)) (i j k : Fin n)
    (r₀ : Fin n) (c₀ : ↥I) :
    fullRankPart2Mat A B C I J K i j k r₀ (Sum.inr (Sum.inr c₀)) =
      -(cpSliceMatrix A B C k)ᵀ r₀ c₀.1 := by rfl

private noncomputable def cpSliceTransposePoly {n r : ℕ} (l r₀ k₀ : Fin n) :
    MvPolynomial (FactorVar n r) ℝ :=
  ∑ k : Fin r, varA k₀ k * varC l k * varB r₀ k

private lemma evalFactorPoly_cpSliceTransposePoly {n r : ℕ} (l r₀ k₀ : Fin n)
    (x : FactorTriple n r) :
    evalFactorPoly (cpSliceTransposePoly l r₀ k₀) x =
      (cpSliceMatrix x.1 x.2.1 x.2.2 l)ᵀ r₀ k₀ := by
  simp only [cpSliceTransposePoly, evalFactorPoly_sum, evalFactorPoly_mul, evalFactorPoly_varA,
    evalFactorPoly_varC, evalFactorPoly_varB, Matrix.transpose_apply, cpSliceMatrix_apply]

private def flipCol0C {n r : ℕ} (fA fB : Bool) (C : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  let s : ℝ := (if fA then -1 else 1) * (if fB then -1 else 1)
  Matrix.of fun l k ↦ if k.1 = 0 then s * C l k else C l k

private lemma cpSliceMatrix_flipCol0 {n r : ℕ} (fA fB : Bool)
    (A B C : Matrix (Fin n) (Fin r) ℝ) (l : Fin n) :
    cpSliceMatrix (if fA then colFlip0 A else A) (if fB then colFlip0 B else B)
      (flipCol0C fA fB C) l = cpSliceMatrix A B C l := by
  ext a b
  simp only [cpSliceMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 = 0
  · by_cases hA : fA <;> by_cases hB : fB <;>
      simp [colFlip0_apply, flipCol0C, hk, hA, hB]
  · by_cases hA : fA <;> by_cases hB : fB <;>
      simp [colFlip0_apply, flipCol0C, hk, hA, hB]

private noncomputable def permColMat {n r : ℕ} (φ : Fin r ↪ Fin n) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i k ↦ if i = φ k then 1 else 0

private lemma permColMat_apply {n r : ℕ} (φ : Fin r ↪ Fin n) (i : Fin n) (k : Fin r) :
    permColMat φ i k = if i = φ k then 1 else 0 := rfl

private lemma isOrthonormalCols_permColMat {n r : ℕ} (φ : Fin r ↪ Fin n) :
    (permColMat φ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (φ k₁)]
  · by_cases hk : k₁ = k₂
    · subst hk; simp [permColMat_apply]
    · have hne : φ k₁ ≠ φ k₂ := fun h ↦ hk (φ.injective h)
      simp [permColMat_apply, hk, hne]
  · intro i _ hi
    simp [permColMat_apply, hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma exists_permCol_extension {n r : ℕ} {ι : Type*} [Finite ι]
    (hr : r ≤ n) (α : ι ↪ Fin r) (u : ι ↪ Fin n) :
    ∃ φ : Fin r ↪ Fin n, ∀ x : ι, φ (α x) = u x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let sR : Finset (Fin r) := Finset.univ.image α
  let sN : Finset (Fin n) := Finset.univ.image u
  have hsR : sR.card = Fintype.card ι := by
    simpa [sR] using Finset.card_image_of_injective Finset.univ α.injective
  have hsN : sN.card = Fintype.card ι := by
    simpa [sN] using Finset.card_image_of_injective Finset.univ u.injective
  have hcR : Fintype.card {k : Fin r // k ∉ sR} = r - Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hsR]
  have hcN : Fintype.card {i : Fin n // i ∉ sN} = n - Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hsN]
  have hle : Fintype.card {k : Fin r // k ∉ sR} ≤ Fintype.card {i : Fin n // i ∉ sN} := by
    omega
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le hle
  let φFun : Fin r → Fin n := fun k ↦
    if hk : ∃ x : ι, α x = k then u (Classical.choose hk)
    else (ψ ⟨k, fun hmem ↦ by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact hk ⟨x, hx⟩⟩).1
  have hφ_inj : Function.Injective φFun := by
    intro k₁ k₂ h12
    by_cases h₁ : ∃ x : ι, α x = k₁ <;> by_cases h₂ : ∃ x : ι, α x = k₂
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, u.injective h12]
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      have hmem : u (Classical.choose h₁) ∈ sN :=
        Finset.mem_image.mpr ⟨Classical.choose h₁, Finset.mem_univ _, rfl⟩
      have hk₂ : k₂ ∉ sR := fun hmem' ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem'
        exact h₂ ⟨x, hx⟩
      have hnot : (ψ ⟨k₂, hk₂⟩).1 ∉ sN := (ψ ⟨k₂, hk₂⟩).2
      exact absurd (h12 ▸ hmem) hnot
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      have hmem : u (Classical.choose h₂) ∈ sN :=
        Finset.mem_image.mpr ⟨Classical.choose h₂, Finset.mem_univ _, rfl⟩
      have hk₁ : k₁ ∉ sR := fun hmem' ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem'
        exact h₁ ⟨x, hx⟩
      have hnot : (ψ ⟨k₁, hk₁⟩).1 ∉ sN := (ψ ⟨k₁, hk₁⟩).2
      exact absurd (h12.symm ▸ hmem) hnot
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      have hsub := ψ.injective (Subtype.ext h12)
      exact congrArg Subtype.val hsub
  refine ⟨⟨φFun, hφ_inj⟩, fun x ↦ ?_⟩
  have hx : ∃ y : ι, α y = α x := ⟨x, rfl⟩
  simp only [Function.Embedding.coeFn_mk, φFun, hx, ↓reduceDIte]
  rw [α.injective (Classical.choose_spec hx)]

/-- Part 1 of `lemma:full_rank`: for `I, J, K ⊆ Fin n` with `J` and `K` disjoint, `i ≠ j`,
`|J| + |K| ≤ |I|`, `|J| + |K| ≤ r ≤ n`, the block matrix `[M_jᵀ(I, J) | -M_iᵀ(I, K)]`
generically has full column rank on `StiefelFactorSet n r`. -/
theorem lemma_full_rank_part1 {n r : ℕ} (I J K : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hJK : Disjoint J K) (hI : J.card + K.card ≤ I.card) (hr1 : J.card + K.card ≤ r)
    (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      Function.Injective (fullRankPart1Mat x.1 x.2.1 x.2.2 I J K i j).mulVec := by
  classical
  let ι := ↥J ⊕ ↥K
  have hcard_ι : Fintype.card ι = J.card + K.card := by simp [ι]
  have hle_r : Fintype.card ι ≤ Fintype.card (Fin r) := by
    rw [hcard_ι, Fintype.card_fin]; exact hr1
  have hle_I : Fintype.card ι ≤ Fintype.card ↥I := by
    rw [hcard_ι, Fintype.card_coe]; exact hI
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le hle_r
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le hle_I
  have hu_inj : Function.Injective (Sum.elim Subtype.val Subtype.val : ι → Fin n) := by
    rintro (x | x) (y | y) hxy <;> dsimp at hxy
    · exact congrArg Sum.inl (Subtype.ext hxy)
    · exact False.elim (Finset.disjoint_left.mp hJK x.2 (hxy ▸ y.2))
    · exact False.elim (Finset.disjoint_left.mp hJK y.2 (hxy.symm ▸ x.2))
    · exact congrArg Sum.inr (Subtype.ext hxy)
  let u : ι ↪ Fin n := ⟨Sum.elim Subtype.val Subtype.val, hu_inj⟩
  let v : ι ↪ Fin n := β.trans (Function.Embedding.subtype _)
  obtain ⟨φA, hφA⟩ := exists_permCol_extension hr2 α u
  obtain ⟨φB, hφB⟩ := exists_permCol_extension hr2 α v
  let A₀ : Matrix (Fin n) (Fin r) ℝ := permColMat φA
  let B₀ : Matrix (Fin n) (Fin r) ℝ := permColMat φB
  let C₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l k ↦
    if l = j then (if ∃ x : ↥J, α (Sum.inl x) = k then 1 else 0)
    else if l = i then (if ∃ x : ↥K, α (Sum.inr x) = k then -1 else 0)
    else 0
  have hON₀ : AssumpON A₀ B₀ :=
    assumpON_iff.mpr ⟨isOrthonormalCols_permColMat φA, isOrthonormalCols_permColMat φB⟩
  let m : ℕ := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let P : Matrix (Fin m) (Fin m) (MvPolynomial (FactorVar n r) ℝ) :=
    Matrix.of fun a b ↦
      match e.symm b with
      | Sum.inl k₀ => cpSliceTransposePoly j (β (e.symm a)).1 k₀.1
      | Sum.inr k₀ => -cpSliceTransposePoly i (β (e.symm a)).1 k₀.1
  have hP_eval : ∀ x : FactorTriple n r,
      evalFactorPoly P.det x =
        ((fullRankPart1Mat x.1 x.2.1 x.2.2 I J K i j).submatrix β id).det := by
    intro x
    rw [← evalFactorPoly_matrix_det]
    have hmap : P.map (fun q ↦ evalFactorPoly q x) =
        Matrix.reindex e e ((fullRankPart1Mat x.1 x.2.1 x.2.2 I J K i j).submatrix β id) := by
      ext a b
      simp only [Matrix.map_apply, P, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        id_eq]
      cases h : e.symm b with
      | inl k₀ => simp [evalFactorPoly_cpSliceTransposePoly]
      | inr k₀ => simp [evalFactorPoly_neg, evalFactorPoly_cpSliceTransposePoly]
    rw [hmap, Matrix.det_reindex_self]
  have hsub₀ : ((fullRankPart1Mat A₀ B₀ C₀ I J K i j).submatrix β id) = 1 := by
    ext w₁ w₂
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hB_single : ∀ k : Fin r, B₀ (β w₁).1 k = if k = α w₁ then 1 else 0 := by
      intro k
      change (if (β w₁).1 = φB k then (1 : ℝ) else 0) = _
      have hbv : (β w₁).1 = φB (α w₁) := (hφB w₁).symm
      rw [hbv]
      by_cases hk : k = α w₁
      · subst hk; simp
      · have hne : φB (α w₁) ≠ φB k := fun h ↦ hk (φB.injective h).symm
        simp [hk, hne]
    cases w₂ with
    | inl k₀ =>
      simp only [fullRankPart1Mat_apply_inl, Matrix.transpose_apply, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (α w₁)]
      · rw [hB_single (α w₁), ite_eq_left rfl, mul_one]
        have hA_eq : A₀ k₀.1 (α w₁) = if Sum.inl k₀ = w₁ then 1 else 0 := by
          change (if k₀.1 = φA (α w₁) then (1 : ℝ) else 0) = _
          rw [hφA w₁]
          have hk0 : k₀.1 = u (Sum.inl k₀) := rfl
          rw [hk0]
          by_cases h : Sum.inl k₀ = w₁
          · subst h; simp
          · have hne : u (Sum.inl k₀) ≠ u w₁ := fun heq ↦ h (u.injective heq)
            simp [h, hne]
        have hC_eq : C₀ j (α w₁) = if ∃ x : ↥J, α (Sum.inl x) = α w₁ then 1 else 0 := by
          simp [C₀]
        by_cases hw : w₁ = Sum.inl k₀
        · subst hw; simp [hA_eq, hC_eq]
        · have hne : Sum.inl k₀ ≠ w₁ := fun h ↦ hw h.symm
          simp [hA_eq, hne, hw]
      · intro k _ hk; simp [hB_single k, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | inr k₀ =>
      simp only [fullRankPart1Mat_apply_inr, Matrix.transpose_apply, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (α w₁)]
      · rw [hB_single (α w₁), ite_eq_left rfl, mul_one]
        have hA_eq : A₀ k₀.1 (α w₁) = if Sum.inr k₀ = w₁ then 1 else 0 := by
          change (if k₀.1 = φA (α w₁) then (1 : ℝ) else 0) = _
          rw [hφA w₁]
          have hk0 : k₀.1 = u (Sum.inr k₀) := rfl
          rw [hk0]
          by_cases h : Sum.inr k₀ = w₁
          · subst h; simp
          · have hne : u (Sum.inr k₀) ≠ u w₁ := fun heq ↦ h (u.injective heq)
            simp [h, hne]
        have hC_eq : C₀ i (α w₁) = if ∃ x : ↥K, α (Sum.inr x) = α w₁ then -1 else 0 := by
          simp [C₀, hij]
        by_cases hw : w₁ = Sum.inr k₀
        · subst hw; simp [hA_eq, hC_eq]
        · have hne : Sum.inr k₀ ≠ w₁ := fun h ↦ hw h.symm
          simp [hA_eq, hne, hw]
      · intro k _ hk; simp [hB_single k, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hflip : ∀ fA fB : Bool, ∃ C₁ : Matrix (Fin n) (Fin r) ℝ,
      evalFactorPoly P.det
        (if fA then colFlip0 A₀ else A₀, if fB then colFlip0 B₀ else B₀, C₁) ≠ 0 := by
    intro fA fB
    refine ⟨flipCol0C fA fB C₀, ?_⟩
    rw [hP_eval]
    have hmat : fullRankPart1Mat (if fA then colFlip0 A₀ else A₀)
        (if fB then colFlip0 B₀ else B₀) (flipCol0C fA fB C₀) I J K i j =
        fullRankPart1Mat A₀ B₀ C₀ I J K i j := by
      ext r₀ c₀
      cases c₀ <;> simp [cpSliceMatrix_flipCol0]
    rw [hmat, hsub₀, Matrix.det_one]
    exact one_ne_zero
  refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip hr2 hON₀ hflip).mono ?_
  intro x _ hx
  rw [hP_eval] at hx
  exact (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨β, β.injective, hx⟩

private noncomputable def part2ColVecA {n r : ℕ} {I J K : Finset (Fin n)}
    (α : ((↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)) ↪ Fin r)
    (uVal : ↥I ↪ Fin n)
    (ψA : {col : Fin r // col ∉ Finset.univ.image α} ↪
      {row : Fin n // row ∉ Finset.univ.image (Sum.elim
        (Sum.elim (fun y : ↥J ↦ y.1) (fun x : ↥I ↦ x.1))
        (Sum.elim (fun z : ↥K ↦ z.1) (fun x : ↥I ↦ uVal x)))})
    (col : Fin r) : Fin n → ℝ :=
  if h : ∃ w, α w = col then
    match Classical.choose h with
    | Sum.inl (Sum.inl y) => Pi.single y.1 1
    | Sum.inr (Sum.inl z) => Pi.single z.1 1
    | Sum.inl (Sum.inr x) =>
      (3 / 5 : ℝ) • Pi.single x.1 1 + (4 / 5 : ℝ) • Pi.single (uVal x) 1
    | Sum.inr (Sum.inr x) =>
      (4 / 5 : ℝ) • Pi.single x.1 1 - (3 / 5 : ℝ) • Pi.single (uVal x) 1
  else
    Pi.single (ψA ⟨col, fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
      exact h ⟨w, hw⟩⟩).1 1

private lemma part2ColVecA_alpha {n r : ℕ} {I J K : Finset (Fin n)}
    (α : ((↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)) ↪ Fin r) (uVal : ↥I ↪ Fin n)
    (ψA : {col : Fin r // col ∉ Finset.univ.image α} ↪ _)
    (w : (↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)) :
    part2ColVecA α uVal ψA (α w) =
      match w with
      | Sum.inl (Sum.inl y) => Pi.single y.1 1
      | Sum.inr (Sum.inl z) => Pi.single z.1 1
      | Sum.inl (Sum.inr x) =>
        (3 / 5 : ℝ) • Pi.single x.1 1 + (4 / 5 : ℝ) • Pi.single (uVal x) 1
      | Sum.inr (Sum.inr x) =>
        (4 / 5 : ℝ) • Pi.single x.1 1 - (3 / 5 : ℝ) • Pi.single (uVal x) 1 := by
  have h : ∃ w', α w' = α w := ⟨w, rfl⟩
  rw [part2ColVecA, dite_eq_left h, α.injective (Classical.choose_spec h)]

private lemma part2ColVecA_not_mem {n r : ℕ} {I J K : Finset (Fin n)}
    (α : ((↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)) ↪ Fin r) (uVal : ↥I ↪ Fin n)
    (ψA : {col : Fin r // col ∉ Finset.univ.image α} ↪ _)
    {col : Fin r} (hcol : ¬∃ w, α w = col) :
    part2ColVecA α uVal ψA col =
      Pi.single (ψA ⟨col, fun hm ↦ by
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
        exact hcol ⟨w, hw⟩⟩).1 1 :=
  dite_eq_right hcol

/-- Part 2 of `lemma:full_rank`: for pairwise disjoint `I, J, K ⊆ Fin n`, pairwise distinct
`i, j, k : Fin n`, and `2 * |I| + |J| + |K| ≤ r ≤ n`, the block matrix
`[M_iᵀ(:, J) | -M_jᵀ(:, I) | M_iᵀ(:, K) | -M_kᵀ(:, I)]` generically has full column rank on
`StiefelFactorSet n r`. -/
theorem lemma_full_rank_part2 {n r : ℕ} (I J K : Finset (Fin n)) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hIJ : Disjoint I J) (hIK : Disjoint I K) (hJK : Disjoint J K)
    (hr1 : 2 * I.card + J.card + K.card ≤ r) (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      Function.Injective (fullRankPart2Mat x.1 x.2.1 x.2.2 I J K i j k).mulVec := by
  classical
  let ι := (↥J ⊕ ↥I) ⊕ (↥K ⊕ ↥I)
  have hcard_ι : Fintype.card ι = 2 * I.card + J.card + K.card := by
    simp [ι]; omega
  have hle_r : Fintype.card ι ≤ Fintype.card (Fin r) := by
    rw [hcard_ι, Fintype.card_fin]; exact hr1
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le hle_r
  let sIJK : Finset (Fin n) := I ∪ J ∪ K
  have hsIJK_card : sIJK.card ≤ I.card + J.card + K.card :=
    (Finset.card_union_le (I ∪ J) K).trans
      (Nat.add_le_add_right (Finset.card_union_le I J) K.card)
  have hcard_compl : Fintype.card {x : Fin n // x ∉ sIJK} = n - sIJK.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hle_u : Fintype.card ↥I ≤ Fintype.card {x : Fin n // x ∉ sIJK} := by
    rw [Fintype.card_coe, hcard_compl]; omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hle_u
  let uVal : ↥I ↪ Fin n := u.trans (Function.Embedding.subtype _)
  have hu_not_mem : ∀ x : ↥I, uVal x ∉ sIJK := fun x ↦ (u x).2
  have hu_not_I : ∀ x : ↥I, ∀ y : ↥I, uVal x ≠ y.1 := fun x y h ↦
    hu_not_mem x (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ y.2))
  have hu_not_J : ∀ x : ↥I, ∀ y : ↥J, uVal x ≠ y.1 := fun x y h ↦
    hu_not_mem x (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ y.2))
  have hu_not_K : ∀ x : ↥I, ∀ z : ↥K, uVal x ≠ z.1 := fun x z h ↦
    hu_not_mem x (h ▸ Finset.mem_union_right _ z.2)
  let βFun : ι → Fin n := Sum.elim
    (Sum.elim (fun y : ↥J ↦ y.1) (fun x : ↥I ↦ x.1))
    (Sum.elim (fun z : ↥K ↦ z.1) (fun x : ↥I ↦ uVal x))
  have hβ_inj : Function.Injective βFun := by
    rintro ((y₁ | x₁) | (z₁ | x₁)) ((y₂ | x₂) | (z₂ | x₂)) h12 <;> dsimp [βFun] at h12
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h12)
    · exact False.elim (Finset.disjoint_left.mp hIJ x₂.2 (h12 ▸ y₁.2))
    · exact False.elim (Finset.disjoint_left.mp hJK y₁.2 (h12 ▸ z₂.2))
    · exact False.elim (hu_not_J x₂ y₁ h12.symm)
    · exact False.elim (Finset.disjoint_left.mp hIJ x₁.2 (h12.symm ▸ y₂.2))
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h12)
    · exact False.elim (Finset.disjoint_left.mp hIK x₁.2 (h12 ▸ z₂.2))
    · exact False.elim (hu_not_I x₂ x₁ h12.symm)
    · exact False.elim (Finset.disjoint_left.mp hJK y₂.2 (h12.symm ▸ z₁.2))
    · exact False.elim (Finset.disjoint_left.mp hIK x₂.2 (h12.symm ▸ z₁.2))
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h12)
    · exact False.elim (hu_not_K x₂ z₁ h12.symm)
    · exact False.elim (hu_not_J x₁ y₂ h12)
    · exact False.elim (hu_not_I x₁ x₂ h12)
    · exact False.elim (hu_not_K x₁ z₂ h12)
    · exact congrArg (Sum.inr ∘ Sum.inr) (uVal.injective h12)
  let β : ι ↪ Fin n := ⟨βFun, hβ_inj⟩
  obtain ⟨φB, hφB⟩ := exists_permCol_extension hr2 α β
  let B₀ : Matrix (Fin n) (Fin r) ℝ := permColMat φB
  let sR : Finset (Fin r) := Finset.univ.image α
  let sA : Finset (Fin n) := Finset.univ.image βFun
  have hsR : sR.card = Fintype.card ι := by
    simpa [sR] using Finset.card_image_of_injective Finset.univ α.injective
  have hsA : sA.card = Fintype.card ι := by
    simpa [sA] using Finset.card_image_of_injective Finset.univ hβ_inj
  have hle_psi : Fintype.card {col : Fin r // col ∉ sR} ≤
      Fintype.card {row : Fin n // row ∉ sA} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, hsR, hsA]
    omega
  obtain ⟨ψA⟩ := Function.Embedding.nonempty_of_card_le hle_psi
  let A₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun row col ↦ part2ColVecA α uVal ψA col row
  have hA₀_orth : A₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ row : Fin n, A₀ᵀ c₁ row * A₀ row c₂) =
        part2ColVecA α uVal ψA c₁ ⬝ᵥ part2ColVecA α uVal ψA c₂ := rfl
    rw [hdot]
    have hne_IJ : ∀ (x : ↥I) (y : ↥J), x.1 ≠ y.1 :=
      fun x y h ↦ Finset.disjoint_left.mp hIJ x.2 (h ▸ y.2)
    have hne_IK : ∀ (x : ↥I) (z : ↥K), x.1 ≠ z.1 :=
      fun x z h ↦ Finset.disjoint_left.mp hIK x.2 (h ▸ z.2)
    have hne_JK : ∀ (y : ↥J) (z : ↥K), y.1 ≠ z.1 :=
      fun y z h ↦ Finset.disjoint_left.mp hJK y.2 (h ▸ z.2)
    by_cases hc : c₁ = c₂
    · subst hc
      rw [ite_eq_left rfl]
      by_cases h1 : ∃ w, α w = c₁
      · obtain ⟨w, rfl⟩ := h1
        rw [part2ColVecA_alpha]
        rcases w with (y | x) | (z | x)
        · simp
        · simp [hu_not_I x x, (hu_not_I x x).symm]
          norm_num
        · simp
        · simp [hu_not_I x x, (hu_not_I x x).symm]
          norm_num
      · rw [part2ColVecA_not_mem α uVal ψA h1]
        simp
    · rw [ite_eq_right hc]
      by_cases h1 : ∃ w₁, α w₁ = c₁ <;> by_cases h2 : ∃ w₂, α w₂ = c₂
      · obtain ⟨w₁, rfl⟩ := h1
        obtain ⟨w₂, rfl⟩ := h2
        have hw : w₁ ≠ w₂ := fun h ↦ hc (congrArg α h)
        rw [part2ColVecA_alpha, part2ColVecA_alpha]
        rcases w₁ with (y₁ | x₁) | (z₁ | x₁) <;> rcases w₂ with (y₂ | x₂) | (z₂ | x₂)
        · have hy : y₁.1 ≠ y₂.1 := fun h ↦ hw (congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h))
          simp [hy]
        · simp [dotProduct_add, dotProduct_smul, (hne_IJ x₂ y₁).symm, (hu_not_J x₂ y₁).symm]
        · simp [hne_JK y₁ z₂]
        · simp [dotProduct_sub, dotProduct_smul, (hne_IJ x₂ y₁).symm, (hu_not_J x₂ y₁).symm]
        · simp [hne_IJ x₁ y₂, hu_not_J x₁ y₂]
        · have hx' : x₁.1 ≠ x₂.1 := fun h ↦ hw (congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h))
          have hu' : uVal x₁ ≠ uVal x₂ :=
            fun h ↦ hw (congrArg (Sum.inl ∘ Sum.inr) (uVal.injective h))
          simp [dotProduct_add, dotProduct_smul, hx', hu', hu_not_I x₁ x₂,
            (hu_not_I x₂ x₁).symm]
        · simp [hne_IK x₁ z₂, hu_not_K x₁ z₂]
        · by_cases hx : x₁ = x₂
          · subst hx
            simp [hu_not_I x₁ x₁, (hu_not_I x₁ x₁).symm]
            norm_num
          · have hx' : x₁.1 ≠ x₂.1 := fun h ↦ hx (Subtype.ext h)
            have hu' : uVal x₁ ≠ uVal x₂ := fun h ↦ hx (uVal.injective h)
            simp [dotProduct_sub, dotProduct_smul, hx', hu', hu_not_I x₁ x₂,
              (hu_not_I x₂ x₁).symm]
        · simp [(hne_JK y₂ z₁).symm]
        · simp [dotProduct_add, dotProduct_smul, (hne_IK x₂ z₁).symm, (hu_not_K x₂ z₁).symm]
        · have hz : z₁.1 ≠ z₂.1 := fun h ↦ hw (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h))
          simp [hz]
        · simp [dotProduct_sub, dotProduct_smul, (hne_IK x₂ z₁).symm, (hu_not_K x₂ z₁).symm]
        · simp [hne_IJ x₁ y₂, hu_not_J x₁ y₂]
        · by_cases hx : x₁ = x₂
          · subst hx
            simp [hu_not_I x₁ x₁, (hu_not_I x₁ x₁).symm]
            norm_num
          · have hx' : x₁.1 ≠ x₂.1 := fun h ↦ hx (Subtype.ext h)
            have hu' : uVal x₁ ≠ uVal x₂ := fun h ↦ hx (uVal.injective h)
            simp [dotProduct_add, dotProduct_smul, hx', hu', hu_not_I x₁ x₂,
              (hu_not_I x₂ x₁).symm]
        · simp [hne_IK x₁ z₂, hu_not_K x₁ z₂]
        · have hx' : x₁.1 ≠ x₂.1 := fun h ↦ hw (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h))
          have hu' : uVal x₁ ≠ uVal x₂ :=
            fun h ↦ hw (congrArg (Sum.inr ∘ Sum.inr) (uVal.injective h))
          simp [dotProduct_sub, dotProduct_smul, hx', hu', hu_not_I x₁ x₂,
            (hu_not_I x₂ x₁).symm]
      · obtain ⟨w₁, rfl⟩ := h1
        rw [part2ColVecA_alpha, part2ColVecA_not_mem α uVal ψA h2]
        have hnot₂ : c₂ ∉ sR := fun hm ↦ by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm; exact h2 ⟨w, hw⟩
        have hnot_β : ∀ w, (ψA ⟨c₂, hnot₂⟩).1 ≠ βFun w := fun w h ↦
          (ψA ⟨c₂, hnot₂⟩).2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, h.symm⟩)
        rcases w₁ with (y | x) | (z | x)
        · have hy' : (ψA ⟨c₂, hnot₂⟩).1 ≠ y.1 := hnot_β (Sum.inl (Sum.inl y))
          simp [hy']
        · have hx' : (ψA ⟨c₂, hnot₂⟩).1 ≠ x.1 := hnot_β (Sum.inl (Sum.inr x))
          have hux' : (ψA ⟨c₂, hnot₂⟩).1 ≠ uVal x := hnot_β (Sum.inr (Sum.inr x))
          simp [hx', hux']
        · have hz' : (ψA ⟨c₂, hnot₂⟩).1 ≠ z.1 := hnot_β (Sum.inr (Sum.inl z))
          simp [hz']
        · have hx' : (ψA ⟨c₂, hnot₂⟩).1 ≠ x.1 := hnot_β (Sum.inl (Sum.inr x))
          have hux' : (ψA ⟨c₂, hnot₂⟩).1 ≠ uVal x := hnot_β (Sum.inr (Sum.inr x))
          simp [hx', hux']
      · obtain ⟨w₂, rfl⟩ := h2
        rw [part2ColVecA_alpha, part2ColVecA_not_mem α uVal ψA h1]
        have hnot₁ : c₁ ∉ sR := fun hm ↦ by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm; exact h1 ⟨w, hw⟩
        have hnot_β : ∀ w, βFun w ≠ (ψA ⟨c₁, hnot₁⟩).1 := fun w h ↦
          (ψA ⟨c₁, hnot₁⟩).2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, h⟩)
        rcases w₂ with (y | x) | (z | x)
        · have hy' : y.1 ≠ (ψA ⟨c₁, hnot₁⟩).1 := hnot_β (Sum.inl (Sum.inl y))
          simp [hy']
        · have hx' : x.1 ≠ (ψA ⟨c₁, hnot₁⟩).1 := hnot_β (Sum.inl (Sum.inr x))
          have hux' : uVal x ≠ (ψA ⟨c₁, hnot₁⟩).1 := hnot_β (Sum.inr (Sum.inr x))
          simp [dotProduct_add, dotProduct_smul, hx', hux']
        · have hz' : z.1 ≠ (ψA ⟨c₁, hnot₁⟩).1 := hnot_β (Sum.inr (Sum.inl z))
          simp [hz']
        · have hx' : x.1 ≠ (ψA ⟨c₁, hnot₁⟩).1 := hnot_β (Sum.inl (Sum.inr x))
          have hux' : uVal x ≠ (ψA ⟨c₁, hnot₁⟩).1 := hnot_β (Sum.inr (Sum.inr x))
          simp [dotProduct_sub, dotProduct_smul, hx', hux']
      · rw [part2ColVecA_not_mem α uVal ψA h1, part2ColVecA_not_mem α uVal ψA h2]
        have hnot₁ : c₁ ∉ sR := fun hm ↦ by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm; exact h1 ⟨w, hw⟩
        have hnot₂ : c₂ ∉ sR := fun hm ↦ by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm; exact h2 ⟨w, hw⟩
        have hne_psi : (ψA ⟨c₁, hnot₁⟩).1 ≠ (ψA ⟨c₂, hnot₂⟩).1 := fun h ↦
          hc (congrArg Subtype.val (ψA.injective (Subtype.ext h)))
        simp [hne_psi]
  let C₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l col ↦
    if l = i then
      if (∃ y : ↥J, α (Sum.inl (Sum.inl y)) = col) ∨
          (∃ z : ↥K, α (Sum.inr (Sum.inl z)) = col)
      then 1 else 0
    else if l = j then
      if ∃ x : ↥I, α (Sum.inl (Sum.inr x)) = col then -(5 / 3 : ℝ) else 0
    else if l = k then
      if ∃ x : ↥I, α (Sum.inr (Sum.inr x)) = col then -(5 / 4 : ℝ) else 0
    else 0
  have hC₀_i_J : ∀ y : ↥J, C₀ i (α (Sum.inl (Sum.inl y))) = 1 := fun y ↦ by
    change (if i = i then _ else _) = 1
    rw [ite_eq_left rfl, ite_eq_left (Or.inl ⟨y, rfl⟩)]
  have hC₀_i_K : ∀ z : ↥K, C₀ i (α (Sum.inr (Sum.inl z))) = 1 := fun z ↦ by
    change (if i = i then _ else _) = 1
    rw [ite_eq_left rfl, ite_eq_left (Or.inr ⟨z, rfl⟩)]
  have hC₀_i_I1 : ∀ x : ↥I, C₀ i (α (Sum.inl (Sum.inr x))) = 0 := fun x ↦ by
    change (if i = i then _ else _) = 0
    rw [ite_eq_left rfl, ite_eq_right]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases α.injective h
  have hC₀_i_I2 : ∀ x : ↥I, C₀ i (α (Sum.inr (Sum.inr x))) = 0 := fun x ↦ by
    change (if i = i then _ else _) = 0
    rw [ite_eq_left rfl, ite_eq_right]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases α.injective h
  have hC₀_j_I1 : ∀ x : ↥I, C₀ j (α (Sum.inl (Sum.inr x))) = -(5 / 3 : ℝ) := fun x ↦ by
    change (if j = i then _ else if j = j then _ else _) = _
    rw [ite_eq_right hij.symm, ite_eq_left rfl, ite_eq_left ⟨x, rfl⟩]
  have hC₀_j_I2 : ∀ x : ↥I, C₀ j (α (Sum.inr (Sum.inr x))) = 0 := fun x ↦ by
    change (if j = i then _ else if j = j then _ else _) = 0
    rw [ite_eq_right hij.symm, ite_eq_left rfl, ite_eq_right]
    rintro ⟨x', hx'⟩; cases α.injective hx'
  have hC₀_k_I1 : ∀ x : ↥I, C₀ k (α (Sum.inl (Sum.inr x))) = 0 := fun x ↦ by
    change (if k = i then _ else if k = j then _ else if k = k then _ else _) = 0
    rw [ite_eq_right hik.symm, ite_eq_right hjk.symm, ite_eq_left rfl, ite_eq_right]
    rintro ⟨x', hx'⟩; cases α.injective hx'
  have hC₀_k_I2 : ∀ x : ↥I, C₀ k (α (Sum.inr (Sum.inr x))) = -(5 / 4 : ℝ) := fun x ↦ by
    change (if k = i then _ else if k = j then _ else if k = k then _ else _) = _
    rw [ite_eq_right hik.symm, ite_eq_right hjk.symm, ite_eq_left rfl, ite_eq_left ⟨x, rfl⟩]
  have hON₀ : AssumpON A₀ B₀ := assumpON_iff.mpr ⟨hA₀_orth, isOrthonormalCols_permColMat φB⟩
  let m : ℕ := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let P : Matrix (Fin m) (Fin m) (MvPolynomial (FactorVar n r) ℝ) :=
    Matrix.of fun a b ↦
      match e.symm b with
      | Sum.inl (Sum.inl y) => cpSliceTransposePoly i (β (e.symm a)) y.1
      | Sum.inl (Sum.inr x) => -cpSliceTransposePoly j (β (e.symm a)) x.1
      | Sum.inr (Sum.inl z) => cpSliceTransposePoly i (β (e.symm a)) z.1
      | Sum.inr (Sum.inr x) => -cpSliceTransposePoly k (β (e.symm a)) x.1
  have hP_eval : ∀ x : FactorTriple n r,
      evalFactorPoly P.det x =
        ((fullRankPart2Mat x.1 x.2.1 x.2.2 I J K i j k).submatrix β id).det := by
    intro x
    rw [← evalFactorPoly_matrix_det]
    have hmap : P.map (fun q ↦ evalFactorPoly q x) =
        Matrix.reindex e e
          ((fullRankPart2Mat x.1 x.2.1 x.2.2 I J K i j k).submatrix β id) := by
      ext a b
      simp only [Matrix.map_apply, P, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        id_eq]
      rcases e.symm b with (y | x₀) | (z | x₀) <;>
        simp [evalFactorPoly_neg, evalFactorPoly_cpSliceTransposePoly]
    rw [hmap, Matrix.det_reindex_self]
  have hsub₀ : ((fullRankPart2Mat A₀ B₀ C₀ I J K i j k).submatrix β id) = 1 := by
    ext w₁ w₂
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    have hB_single : ∀ col : Fin r, B₀ (β w₁) col = if col = α w₁ then 1 else 0 := by
      intro col
      change (if β w₁ = φB col then (1 : ℝ) else 0) = _
      have hbv : β w₁ = φB (α w₁) := (hφB w₁).symm
      rw [hbv]
      by_cases hcol : col = α w₁
      · subst hcol; simp
      · have hne : φB (α w₁) ≠ φB col := fun h ↦ hcol (φB.injective h).symm
        simp [hcol, hne]
    have hA_col : ∀ r₀ : Fin n, A₀ r₀ (α w₁) = part2ColVecA α uVal ψA (α w₁) r₀ := fun _ ↦ rfl
    have hne_IJ : ∀ (x : ↥I) (y : ↥J), x.1 ≠ y.1 :=
      fun x y h ↦ Finset.disjoint_left.mp hIJ x.2 (h ▸ y.2)
    have hne_IK : ∀ (x : ↥I) (z : ↥K), x.1 ≠ z.1 :=
      fun x z h ↦ Finset.disjoint_left.mp hIK x.2 (h ▸ z.2)
    have hne_JK : ∀ (y : ↥J) (z : ↥K), y.1 ≠ z.1 :=
      fun y z h ↦ Finset.disjoint_left.mp hJK y.2 (h ▸ z.2)
    rcases w₂ with (y₂ | x₂) | (z₂ | x₂)
    · simp only [fullRankPart2Mat_apply_inl_inl, Matrix.transpose_apply, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (α w₁) (fun col _ hcol ↦ by simp [hB_single col, hcol])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [hB_single (α w₁), ite_eq_left rfl, mul_one, hA_col, part2ColVecA_alpha]
      rcases w₁ with (y₁ | x₁) | (z₁ | x₁)
      · rw [hC₀_i_J y₁]
        by_cases hy : y₁ = y₂
        · subst hy; simp
        · have hne : y₂.1 ≠ y₁.1 := fun h ↦ hy (Subtype.ext h.symm)
          have hne_s : (Sum.inl (Sum.inl y₁) : ι) ≠ Sum.inl (Sum.inl y₂) :=
            fun h ↦ hy (Sum.inl.inj (Sum.inl.inj h))
          simp [hne, hne_s]
      · have hne_s : (Sum.inl (Sum.inr x₁) : ι) ≠ Sum.inl (Sum.inl y₂) := by
          intro h; cases h
        simp [hC₀_i_I1 x₁, hne_s]
      · simp [hne_JK y₂ z₁]
      · simp [hC₀_i_I2 x₁]
    · simp only [fullRankPart2Mat_apply_inl_inr, Matrix.transpose_apply, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (α w₁) (fun col _ hcol ↦ by simp [hB_single col, hcol])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [hB_single (α w₁), ite_eq_left rfl, mul_one, hA_col, part2ColVecA_alpha]
      rcases w₁ with (y₁ | x₁) | (z₁ | x₁)
      · have hne_s : (Sum.inl (Sum.inl y₁) : ι) ≠ Sum.inl (Sum.inr x₂) := by
          intro h; cases h
        simp [(hne_IJ x₂ y₁).symm, hne_s]
      · rw [hC₀_j_I1 x₁]
        by_cases hx : x₁ = x₂
        · subst hx
          simp [(hu_not_I x₁ x₁).symm]
        · have hx' : x₂.1 ≠ x₁.1 := fun h ↦ hx (Subtype.ext h.symm)
          have hne_s : (Sum.inl (Sum.inr x₁) : ι) ≠ Sum.inl (Sum.inr x₂) :=
            fun h ↦ hx (Sum.inr.inj (Sum.inl.inj h))
          simp [hx', (hu_not_I x₁ x₂).symm, hne_s]
      · simp [(hne_IK x₂ z₁).symm]
      · simp [hC₀_j_I2 x₁]
    · simp only [fullRankPart2Mat_apply_inr_inl, Matrix.transpose_apply, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (α w₁) (fun col _ hcol ↦ by simp [hB_single col, hcol])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [hB_single (α w₁), ite_eq_left rfl, mul_one, hA_col, part2ColVecA_alpha]
      rcases w₁ with (y₁ | x₁) | (z₁ | x₁)
      · simp [(hne_JK y₁ z₂).symm]
      · simp [hC₀_i_I1 x₁]
      · rw [hC₀_i_K z₁]
        by_cases hz : z₁ = z₂
        · subst hz; simp
        · have hne : z₂.1 ≠ z₁.1 := fun h ↦ hz (Subtype.ext h.symm)
          have hne_s : (Sum.inr (Sum.inl z₁) : ι) ≠ Sum.inr (Sum.inl z₂) :=
            fun h ↦ hz (Sum.inl.inj (Sum.inr.inj h))
          simp [hne, hne_s]
      · have hne_s : (Sum.inr (Sum.inr x₁) : ι) ≠ Sum.inr (Sum.inl z₂) := by
          intro h; cases h
        simp [hC₀_i_I2 x₁, hne_s]
    · simp only [fullRankPart2Mat_apply_inr_inr, Matrix.transpose_apply, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (α w₁) (fun col _ hcol ↦ by simp [hB_single col, hcol])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [hB_single (α w₁), ite_eq_left rfl, mul_one, hA_col, part2ColVecA_alpha]
      rcases w₁ with (y₁ | x₁) | (z₁ | x₁)
      · simp [(hne_IJ x₂ y₁).symm]
      · simp [hC₀_k_I1 x₁]
      · have hne_s : (Sum.inr (Sum.inl z₁) : ι) ≠ Sum.inr (Sum.inr x₂) := by
          intro h; cases h
        simp [(hne_IK x₂ z₁).symm, hne_s]
      · rw [hC₀_k_I2 x₁]
        by_cases hx : x₁ = x₂
        · subst hx
          simp [(hu_not_I x₁ x₁).symm]
        · have hx' : x₂.1 ≠ x₁.1 := fun h ↦ hx (Subtype.ext h.symm)
          have hne_s : (Sum.inr (Sum.inr x₁) : ι) ≠ Sum.inr (Sum.inr x₂) :=
            fun h ↦ hx (Sum.inr.inj (Sum.inr.inj h))
          simp [hx', (hu_not_I x₁ x₂).symm, hne_s]
  have hflip : ∀ fA fB : Bool, ∃ C₁ : Matrix (Fin n) (Fin r) ℝ,
      evalFactorPoly P.det
        (if fA then colFlip0 A₀ else A₀, if fB then colFlip0 B₀ else B₀, C₁) ≠ 0 := by
    intro fA fB
    refine ⟨flipCol0C fA fB C₀, ?_⟩
    rw [hP_eval]
    have hmat : fullRankPart2Mat (if fA then colFlip0 A₀ else A₀)
        (if fB then colFlip0 B₀ else B₀) (flipCol0C fA fB C₀) I J K i j k =
        fullRankPart2Mat A₀ B₀ C₀ I J K i j k := by
      ext r₀ c₀
      rcases c₀ with (c₀ | c₀) | (c₀ | c₀) <;> simp [cpSliceMatrix_flipCol0]
    rw [hmat, hsub₀, Matrix.det_one]
    exact one_ne_zero
  refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip hr2 hON₀ hflip).mono ?_
  intro x _ hx
  rw [hP_eval] at hx
  exact (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨β, β.injective, hx⟩

end FullRank

end Papers.arxiv_2102_09661
