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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2109_09168.IsotropicCategory
public import Papers.arxiv_2109_09168.RationalInnerMaps

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic

/-!
# Colligations, Characteristic Functions, Potapov–Ginzburg Realization, and Hilbert-Space Extension

This module formalizes colligations and their characteristic functions, the classes `Char(m, α)`
and `Char_∘(m, α)`, the rationality-to-colligation conjecture and its degenerate base cases, the
Potapov–Ginzburg realization of linear fractional automorphisms as Krein–Shmul'yan maps, and the
Hilbert-space ball extension with an explicit non-inner example, from Yu. A. Neretin, *Inner
functions of matrix argument and conjugacy classes in unitary groups* (`arXiv:2109.09168v1`),
proved under standard Lean axioms.

## Main declarations

* `colligationSubgroupEmbed`, `ColligationRel`, `colligationSetoid`, `Colligation`: block-diagonal
  embedding of $\mathrm{U}(j)$ into $\mathrm{U}(\alpha + j m)$ and conjugacy classes.
* `charFun`, `charFun_eq_explicit`, `charFun_eq_of_elim`, `charFun_conj`, `colligationCharFun`,
  `charFun_mem_innSet`, `charFun_m_eq_one`, `livshits_literal_eq_char_mismatch`: characteristic
  functions of colligations and the $m = 1$ specialization.
* `charSet`, `charCircSet`, `charSet_subset_innSet`, `charCircSet_eq_inter`,
  `charFun_mem_charCircSet_iff`, `liftKreinShmulyanToColligation`, `kreinShmulyan_mem_charSet`,
  `const_unitary_mem_charSet`, `neretinColligationConjecture`,
  `neretinColligationConjecture_zero_right`, `neretinColligationConjecture_zero_left`.
* `potapovGinzburg`, `potapovGinzburg_toBlocks₂₁_eq_inv_conjTranspose`,
  `potapovGinzburg_mem_unitaryGroup`, `norm_toBlocks₁₁_potapovGinzburg_lt_one`,
  `norm_toBlocks₂₂_potapovGinzburg_lt_one`, `kreinShmulyan_potapovGinzburg`, `linFrac_mem_charSet`,
  `linFrac_mem_charCircSet`: Potapov–Ginzburg unitary realization of `linFrac`.
* `hilbertBallA`, `hilbertBallB₁`, `hilbertBallB₂`, `hilbertBallC`, `hilbertBallD₁`,
  `hilbertBallD₂`, `hilbertBallCharFun`, `isUnit_hilbertBall_denom`, `hilbertBall_elim_and_norm`,
  `norm_hilbertBallCharFun_le_one`, `hilbertBallNonInnerExample`,
  `hilbertBallCharFun_nonInnerExample`, `hilbertBallNonInnerExample_not_inner`:
  infinite-dimensional ball extension and non-inner example.

## Source correspondence

* Subsections 1.3 and 2.7: `colligationSubgroupEmbed`, `Colligation`,
  `charFun`, `charFun_eq_of_elim`, `charFun_conj`, `charFun_mem_innSet`, `charFun_m_eq_one`.
* Subsection 1.4: `charSet`, `charCircSet`, `charSet_subset_innSet`, `charFun_mem_charCircSet_iff`,
  `neretinColligationConjecture`, `neretinColligationConjecture_zero_right`,
  `neretinColligationConjecture_zero_left`.
* Subsection 2.6 remark (`main.tex:1028-1029`): `liftKreinShmulyanToColligation`,
  `kreinShmulyan_mem_charSet`.
* Potapov–Ginzburg realization of Subsection 2.1 linear fractional maps: `potapovGinzburg`,
  `potapovGinzburg_mem_unitaryGroup`, `kreinShmulyan_potapovGinzburg`, `linFrac_mem_charSet`,
  `linFrac_mem_charCircSet`.
* Subsection 1.7: `hilbertBallCharFun`, `hilbertBall_elim_and_norm`,
  `norm_hilbertBallCharFun_le_one`, `hilbertBallNonInnerExample`,
  `hilbertBallCharFun_nonInnerExample`, `hilbertBallNonInnerExample_not_inner`.

## Formalization Notes

* **Subsection 1.3, Remark (`\label{eq:char}`, `main.tex:483`)**: The displayed Livshits formula
  prints `a + b (1 - λ d)⁻¹ c`, omitting the factor `λ` present in the $m = 1$ specialization
  `a + λ b (1 - λ d)⁻¹ c` of `eq:chi-otimes`. This discrepancy is witnessed by
  `livshits_literal_eq_char_mismatch`.
-/

public section

namespace Papers.arxiv_2109_09168

open Filter Function Matrix Metric Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator
open scoped Topology

/-! ### 1. Colligations and Characteristic Functions -/
section Colligations

/-- Block-diagonal embedding of `T : Matrix (Fin j) (Fin j) ℂ` as
$\mathrm{diag}(1_\alpha, T \otimes 1_m)$ in $\mathrm{Mat}(\alpha + j m, \mathbb{C})$. -/
def colligationSubgroupEmbed (α m j : ℕ) (T : Matrix (Fin j) (Fin j) ℂ) :
    Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ :=
  Matrix.fromBlocks 1 0 0 (neretinTensor T (1 : Matrix (Fin m) (Fin m) ℂ))

/-- Definitional unfolding of `colligationSubgroupEmbed`. -/
lemma colligationSubgroupEmbed_def (α m j : ℕ) (T : Matrix (Fin j) (Fin j) ℂ) :
    colligationSubgroupEmbed α m j T =
      Matrix.fromBlocks 1 0 0 (neretinTensor T (1 : Matrix (Fin m) (Fin m) ℂ)) := by rfl

/-- `colligationSubgroupEmbed` sends `1` to `1`. -/
@[simp] theorem colligationSubgroupEmbed_one (α m j : ℕ) :
    colligationSubgroupEmbed α m j 1 = 1 := by
  rw [colligationSubgroupEmbed_def, neretinTensor_one_one, fromBlocks_one]

/-- `colligationSubgroupEmbed` is multiplicative. -/
theorem colligationSubgroupEmbed_mul (α m j : ℕ) (T₁ T₂ : Matrix (Fin j) (Fin j) ℂ) :
    colligationSubgroupEmbed α m j (T₁ * T₂) =
      colligationSubgroupEmbed α m j T₁ * colligationSubgroupEmbed α m j T₂ := by
  simp only [colligationSubgroupEmbed_def, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, ← neretinTensor_mul]

/-- `colligationSubgroupEmbed` commutes with conjugate transpose. -/
theorem colligationSubgroupEmbed_conjTranspose (α m j : ℕ) (T : Matrix (Fin j) (Fin j) ℂ) :
    (colligationSubgroupEmbed α m j T)ᴴ = colligationSubgroupEmbed α m j Tᴴ := by
  simp only [colligationSubgroupEmbed_def, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, neretinTensor_conjTranspose]

/-- `colligationSubgroupEmbed` maps `unitaryGroup (Fin j) ℂ` into
`unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ`. -/
theorem colligationSubgroupEmbed_mem_unitaryGroup {α m j : ℕ} {T : Matrix (Fin j) (Fin j) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin j) ℂ) :
    colligationSubgroupEmbed α m j T ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ := by
  rw [Unitary.mem_iff, star_eq_conjTranspose] at hT ⊢
  rw [colligationSubgroupEmbed_conjTranspose, ← colligationSubgroupEmbed_mul,
    ← colligationSubgroupEmbed_mul, hT.1, hT.2, colligationSubgroupEmbed_one]
  exact ⟨rfl, rfl⟩

/-- Conjugacy relation on $\mathrm{U}(\alpha + j m)$ with respect to the embedded subgroup
$\mathrm{U}(j)$. -/
def ColligationRel (α m j : ℕ)
    (g₁ g₂ : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) : Prop :=
  ∃ T : Matrix.unitaryGroup (Fin j) ℂ,
    g₂.1 = colligationSubgroupEmbed α m j T.1 * g₁.1 * (colligationSubgroupEmbed α m j T.1)ᴴ

/-- Definitional unfolding of `ColligationRel`. -/
lemma colligationRel_def (α m j : ℕ)
    (g₁ g₂ : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) :
    ColligationRel α m j g₁ g₂ = (∃ T : Matrix.unitaryGroup (Fin j) ℂ,
      g₂.1 = colligationSubgroupEmbed α m j T.1 * g₁.1 *
        (colligationSubgroupEmbed α m j T.1)ᴴ) := by rfl

/-- Membership characterization for `ColligationRel`. -/
@[simp, grind =] lemma colligationRel_iff {α m j : ℕ}
    {g₁ g₂ : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ} :
    ColligationRel α m j g₁ g₂ ↔
      ∃ T : Matrix.unitaryGroup (Fin j) ℂ,
        g₂.1 = colligationSubgroupEmbed α m j T.1 * g₁.1 *
          (colligationSubgroupEmbed α m j T.1)ᴴ := Iff.rfl

/-- `ColligationRel α m j` is an equivalence relation. -/
theorem equivalence_colligationRel (α m j : ℕ) : Equivalence (ColligationRel α m j) where
  refl g := ⟨1, by simp⟩
  symm := by
    rintro g₁ g₂ ⟨T, hT⟩
    refine ⟨star T, ?_⟩
    have hE := colligationSubgroupEmbed_mem_unitaryGroup (α := α) (m := m) T.2
    have hstar : (star T : Matrix.unitaryGroup (Fin j) ℂ).1 = T.1ᴴ := rfl
    rw [hstar, ← colligationSubgroupEmbed_conjTranspose, conjTranspose_conjTranspose, hT]
    have h1 : (colligationSubgroupEmbed α m j T.1)ᴴ * colligationSubgroupEmbed α m j T.1 = 1 := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hE
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  trans := by
    rintro g₁ g₂ g₃ ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
    refine ⟨T₂ * T₁, ?_⟩
    have hmul : (T₂ * T₁ : Matrix.unitaryGroup (Fin j) ℂ).1 = T₂.1 * T₁.1 := rfl
    rw [hmul, colligationSubgroupEmbed_mul, conjTranspose_mul, h₂, h₁]
    simp only [Matrix.mul_assoc]

/-- Setoid on $\mathrm{U}(\alpha + j m)$ determined by `ColligationRel`. -/
def colligationSetoid (α m j : ℕ) :
    Setoid (Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) where
  r := ColligationRel α m j
  iseqv := equivalence_colligationRel α m j

/-- Definitional unfolding of `colligationSetoid`. -/
lemma colligationSetoid_def (α m j : ℕ) :
    colligationSetoid α m j = ⟨ColligationRel α m j, equivalence_colligationRel α m j⟩ := by rfl

/-- The space of colligations, i.e., conjugacy classes of $\mathrm{U}(\alpha + j m)$ with respect
to the embedded subgroup $\mathrm{U}(j)$. -/
@[expose] def Colligation (α m j : ℕ) : Type := Quotient (colligationSetoid α m j)

/-- Characteristic function $\Theta[g; S] = \sigma[g; 1_j \otimes S]$ of a matrix
$g \in \mathrm{Mat}(\alpha + j m, \mathbb{C})$. -/
noncomputable def charFun {α m j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin α) (Fin α) ℂ :=
  kreinShmulyan g (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S)

/-- Definitional identity relating `charFun` to `kreinShmulyan`. -/
theorem charFun_def {α m j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ) :
    charFun g S = kreinShmulyan g (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S) := by rfl

/-- Explicit block formula for the characteristic function `charFun`. -/
theorem charFun_eq_explicit {α m j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ) :
    charFun g S = g.toBlocks₁₁ + g.toBlocks₁₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S *
      (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S)⁻¹ * g.toBlocks₂₁ :=
  kreinShmulyan_def g (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S)

private lemma neretinTensor_zero_right {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) :
    neretinTensor A (0 : Matrix (Fin q) (Fin q) ℂ) = 0 := by
  ext i k; simp [neretinTensor_apply]

/-- Evaluating `charFun g` at `0` recovers the upper-left block `g.toBlocks₁₁`. -/
@[simp] theorem charFun_zero {α m j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ) :
    charFun g 0 = g.toBlocks₁₁ := by
  rw [charFun_def, neretinTensor_zero_right, kreinShmulyan_zero]

private lemma mulVec_sum_elim_blocks {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (M : Matrix (α ⊕ β) (γ ⊕ δ) ℂ) (v₁ : γ → ℂ) (v₂ : δ → ℂ) :
    M *ᵥ Sum.elim v₁ v₂ = Sum.elim (M.toBlocks₁₁ *ᵥ v₁ + M.toBlocks₁₂ *ᵥ v₂)
      (M.toBlocks₂₁ *ᵥ v₁ + M.toBlocks₂₂ *ᵥ v₂) := by
  conv_lhs => rw [← M.fromBlocks_toBlocks]
  rw [fromBlocks_mulVec]; rfl

/-- Elimination characterization of `charFun g S` via the block linear system. -/
theorem charFun_eq_of_elim {α m j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ)
    (hdet : (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0)
    (p q : Fin α → ℂ) (x : Fin (j * m) → ℂ) :
    g *ᵥ Sum.elim q (neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S *ᵥ x) = Sum.elim p x ↔
      p = charFun g S *ᵥ q ∧
        x = ((1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S)⁻¹ *
          g.toBlocks₂₁) *ᵥ q := by
  set U := neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S
  have hunit : IsUnit (1 - g.toBlocks₂₂ * U).det := isUnit_iff_ne_zero.mpr hdet
  rw [mulVec_sum_elim_blocks]
  have hsum : Sum.elim (g.toBlocks₁₁ *ᵥ q + g.toBlocks₁₂ *ᵥ (U *ᵥ x))
      (g.toBlocks₂₁ *ᵥ q + g.toBlocks₂₂ *ᵥ (U *ᵥ x)) = Sum.elim p x ↔
      g.toBlocks₁₁ *ᵥ q + g.toBlocks₁₂ *ᵥ (U *ᵥ x) = p ∧
        g.toBlocks₂₁ *ᵥ q + g.toBlocks₂₂ *ᵥ (U *ᵥ x) = x :=
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun k ↦ congrFun h (Sum.inr k)⟩,
      fun ⟨h₁, h₂⟩ ↦ by ext (i | k) <;> [exact congrFun h₁ i; exact congrFun h₂ k]⟩
  rw [hsum]
  refine ⟨fun ⟨hp, hx⟩ ↦ ?_, fun ⟨hp, hx⟩ ↦ ?_⟩
  · have hloop : (1 - g.toBlocks₂₂ * U) *ᵥ x = g.toBlocks₂₁ *ᵥ q := by
      rw [sub_mulVec, one_mulVec]; nth_rw 1 [← hx]; rw [mulVec_mulVec, add_sub_cancel_right]
    have hx_eq : x = ((1 - g.toBlocks₂₂ * U)⁻¹ * g.toBlocks₂₁) *ᵥ q := by
      have h1 := congrArg ((1 - g.toBlocks₂₂ * U)⁻¹ *ᵥ ·) hloop
      rwa [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, mulVec_mulVec] at h1
    refine ⟨?_, hx_eq⟩
    rw [← hp, hx_eq, charFun_eq_explicit, add_mulVec]
    simp only [U, mulVec_mulVec, Matrix.mul_assoc]
  · refine ⟨?_, ?_⟩
    · rw [hp, hx, charFun_eq_explicit, add_mulVec]; simp [U, mulVec_mulVec, Matrix.mul_assoc]
    have h1 : (1 - g.toBlocks₂₂ * U) *ᵥ x = g.toBlocks₂₁ *ᵥ q := by
      rw [hx, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.one_mul]
    calc g.toBlocks₂₁ *ᵥ q + g.toBlocks₂₂ *ᵥ (U *ᵥ x)
        = (1 - g.toBlocks₂₂ * U) *ᵥ x + (g.toBlocks₂₂ * U) *ᵥ x := by rw [h1, mulVec_mulVec]
      _ = x := by rw [← add_mulVec, sub_add_cancel, one_mulVec]

private lemma inv_conj_by_unitary {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : (U * M * Uᴴ)⁻¹ = U * M⁻¹ * Uᴴ := by
  have hUU : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hU
  have hUHU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU
  have hdet : (U * M * Uᴴ).det = M.det := by
    rw [det_mul, det_mul, mul_comm (U.det * M.det), ← mul_assoc, ← det_mul, hUHU, det_one, one_mul]
  by_cases hM : M.det = 0
  · rw [inv_def, inv_def, hdet.trans hM, hM, Ring.inverse_zero, zero_smul, zero_smul,
      Matrix.mul_zero, Matrix.zero_mul]
  · refine inv_eq_right_inv ?_
    calc (U * M * Uᴴ) * (U * M⁻¹ * Uᴴ)
        = U * M * (Uᴴ * U) * M⁻¹ * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (M * M⁻¹) * Uᴴ := by rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.mul_one, hUU]

/-- Invariance of `charFun` under conjugation by the embedded subgroup $\mathrm{U}(j)$. -/
theorem charFun_conj {α m j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ)
    {T : Matrix (Fin j) (Fin j) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin j) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ) :
    charFun (colligationSubgroupEmbed α m j T * g * (colligationSubgroupEmbed α m j T)ᴴ) S =
      charFun g S := by
  set U := neretinTensor T (1 : Matrix (Fin m) (Fin m) ℂ)
  set V := neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S
  have hU : U ∈ Matrix.unitaryGroup (Fin (j * m)) ℂ :=
    neretinTensor_mem_unitaryGroup hT (one_mem _)
  have hUU : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hU
  have hUHU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU
  have hUV : U * V = V * U := by
    rw [neretinTensor_one_mul_one_neretinTensor, one_neretinTensor_mul_neretinTensor_one]
  have hUHV : Uᴴ * V = V * Uᴴ := by
    calc Uᴴ * V = Uᴴ * (V * U) * Uᴴ := by simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
      _ = Uᴴ * (U * V) * Uᴴ := by rw [hUV]
      _ = V * Uᴴ := by rw [← Matrix.mul_assoc Uᴴ U V, hUHU, Matrix.one_mul]
  have hblocks : colligationSubgroupEmbed α m j T * g * (colligationSubgroupEmbed α m j T)ᴴ =
      Matrix.fromBlocks g.toBlocks₁₁ (g.toBlocks₁₂ * Uᴴ) (U * g.toBlocks₂₁)
        (U * g.toBlocks₂₂ * Uᴴ) := by
    conv_lhs => rw [colligationSubgroupEmbed_def, fromBlocks_conjTranspose, ← fromBlocks_toBlocks g]
    simp only [fromBlocks_multiply, conjTranspose_one, conjTranspose_zero, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rfl
  have h1sub : 1 - (U * g.toBlocks₂₂ * Uᴴ) * V = U * (1 - g.toBlocks₂₂ * V) * Uᴴ := by
    calc 1 - (U * g.toBlocks₂₂ * Uᴴ) * V
        = U * Uᴴ - U * g.toBlocks₂₂ * (Uᴴ * V) := by rw [hUU]; simp only [Matrix.mul_assoc]
      _ = U * Uᴴ - U * (g.toBlocks₂₂ * V) * Uᴴ := by rw [hUHV]; simp only [Matrix.mul_assoc]
      _ = U * (1 - g.toBlocks₂₂ * V) * Uᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [charFun_eq_explicit, charFun_eq_explicit, hblocks, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change g.toBlocks₁₁ + g.toBlocks₁₂ * Uᴴ * V * (1 - U * g.toBlocks₂₂ * Uᴴ * V)⁻¹ *
      (U * g.toBlocks₂₁) =
    g.toBlocks₁₁ + g.toBlocks₁₂ * V * (1 - g.toBlocks₂₂ * V)⁻¹ * g.toBlocks₂₁
  rw [h1sub, inv_conj_by_unitary hU]
  congr 1
  calc g.toBlocks₁₂ * Uᴴ * V * (U * (1 - g.toBlocks₂₂ * V)⁻¹ * Uᴴ) * (U * g.toBlocks₂₁)
      = g.toBlocks₁₂ * ((Uᴴ * V) * U) * (1 - g.toBlocks₂₂ * V)⁻¹ * (Uᴴ * U) * g.toBlocks₂₁ := by
          simp only [Matrix.mul_assoc]
    _ = g.toBlocks₁₂ * V * (1 - g.toBlocks₂₂ * V)⁻¹ * g.toBlocks₂₁ := by
          rw [hUHV, Matrix.mul_assoc V Uᴴ U, hUHU, Matrix.mul_one, Matrix.mul_one]

/-- Characteristic function descended to the quotient space `Colligation α m j`. -/
noncomputable def colligationCharFun {α m j : ℕ} (C : Colligation α m j)
    (S : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin α) (Fin α) ℂ :=
  Quotient.liftOn C (fun g ↦ charFun g.1 S) fun g₁ g₂ ⟨T, hT⟩ ↦ by
    rw [hT, charFun_conj g₁.1 T.2 S]

/-- Evaluation of `colligationCharFun` on a quotient representative. -/
@[simp] theorem colligationCharFun_mk {α m j : ℕ}
    (g : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) (S : Matrix (Fin m) (Fin m) ℂ) :
    colligationCharFun (Quotient.mk (colligationSetoid α m j) g) S = charFun g.1 S := by rfl

private lemma l2_opNorm_one_neretinTensor_lt_one {m j : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : S ∈ matrixBall m) : ‖neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S‖ < 1 :=
  (l2_opNorm_neretinTensor_le _ _).trans_lt <|
    (mul_le_of_le_one_left (norm_nonneg S) l2_opNorm_one_le).trans_lt (mem_matrixBall_iff.mp hS)

/-- For `g ∈ U(α + j m)` and `S ∈ matrixBall m`, `1 - g.toBlocks₂₂ * (1_j ⊗ S)` has nonzero
determinant. -/
theorem det_one_sub_charFun_ne_zero {α m j : ℕ}
    {g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S ∈ matrixBall m) :
    (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0 :=
  det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_lt_one hg (l2_opNorm_one_neretinTensor_lt_one hS)

/-- For `g ∈ U(α + j m)` and `S ∈ matrixBall m`, `charFun g S ∈ closedMatrixBall α`. -/
theorem charFun_mem_closedMatrixBall {α m j : ℕ}
    {g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S ∈ matrixBall m) :
    charFun g S ∈ closedMatrixBall α :=
  mem_closedMatrixBall_iff.mpr
    (norm_kreinShmulyan_le_one_of_norm_lt_one hg (l2_opNorm_one_neretinTensor_lt_one hS))

/-- For `g ∈ U(α + j m)` and `S ∈ U(m)` outside the singular locus, `charFun g S ∈ U(α)`. -/
theorem charFun_mem_unitaryGroup {α m j : ℕ}
    {g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hdet : (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) S).det ≠ 0) :
    charFun g S ∈ Matrix.unitaryGroup (Fin α) ℂ :=
  kreinShmulyan_mem_unitaryGroup hg (neretinTensor_mem_unitaryGroup (one_mem _) hS) hdet

/-- Every unitary matrix `g ∈ U(α + j m)` yields a rational inner map `charFun g ∈ innSet m α`. -/
theorem charFun_mem_innSet {α m j : ℕ}
    {g : Matrix (Fin α ⊕ Fin (j * m)) (Fin α ⊕ Fin (j * m)) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) :
    (fun z : matrixBall m ↦ charFun g z.1) ∈ innSet m α := by
  let R := MvPolynomial (Fin m × Fin m) ℂ
  let Xmat : Matrix (Fin m) (Fin m) R := Matrix.of fun i k ↦ MvPolynomial.X (i, k)
  let I_X : Matrix (Fin (j * m)) (Fin (j * m)) R :=
    (Xmat ⊗ₖ (1 : Matrix (Fin j) (Fin j) R)).submatrix
      (neretinProdEquiv j m).symm (neretinProdEquiv j m).symm
  let aP : Matrix (Fin α) (Fin α) R := g.toBlocks₁₁.map MvPolynomial.C
  let bP : Matrix (Fin α) (Fin (j * m)) R := g.toBlocks₁₂.map MvPolynomial.C
  let cP : Matrix (Fin (j * m)) (Fin α) R := g.toBlocks₂₁.map MvPolynomial.C
  let dP : Matrix (Fin (j * m)) (Fin (j * m)) R := g.toBlocks₂₂.map MvPolynomial.C
  let Mpoly : Matrix (Fin (j * m)) (Fin (j * m)) R := 1 - dP * I_X
  let Q : R := Mpoly.det
  let Pmat : Matrix (Fin α) (Fin α) R := Q • aP + bP * I_X * Mpoly.adjugate * cP
  let ev (z : Matrix (Fin m) (Fin m) ℂ) : R →+* ℂ := MvPolynomial.eval (fun ij ↦ z ij.1 ij.2)
  have hev_C : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (z : Matrix (Fin m) (Fin m) ℂ),
      (M.map MvPolynomial.C).map (ev z) = M := fun M z ↦ by
    ext r s; rw [Matrix.map_apply, Matrix.map_apply]; exact MvPolynomial.eval_C _
  have hev_mul : ∀ {p q r : ℕ} (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin q) (Fin r) R)
      (z : Matrix (Fin m) (Fin m) ℂ), (A * B).map (ev z) = A.map (ev z) * B.map (ev z) :=
    fun A B z ↦ by ext i k; simp [Matrix.mul_apply, map_sum, map_mul]
  have hev_IX : ∀ z : Matrix (Fin m) (Fin m) ℂ,
      I_X.map (ev z) = neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z := fun z ↦ by
    ext r s
    simp only [I_X, Matrix.map_apply, Matrix.submatrix_apply, kroneckerMap_apply, Xmat,
      Matrix.of_apply, map_mul, ev, neretinTensor_apply]
    rw [MvPolynomial.eval_X, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hev_M : ∀ z : Matrix (Fin m) (Fin m) ℂ,
      (ev z).mapMatrix Mpoly =
        1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z := fun z ↦ by
    ext r s
    change (ev z) ((1 - dP * I_X) r s) = _
    rw [Matrix.sub_apply, map_sub, show (ev z) ((dP * I_X) r s) =
      ((dP * I_X).map (ev z)) r s from rfl, hev_mul, hev_C, hev_IX]
    by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
  have hev_Q : ∀ z : Matrix (Fin m) (Fin m) ℂ,
      mvEvalMat z Q =
        (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z).det := fun z ↦ by
    rw [mvEvalMat_def]
    change (ev z) Mpoly.det = _
    rw [RingHom.map_det, hev_M]
  have hev_char : ∀ (z : Matrix (Fin m) (Fin m) ℂ), mvEvalMat z Q ≠ 0 →
      (Matrix.of fun k l ↦ mvEvalMat z (Pmat k l) / mvEvalMat z Q) = charFun g z := by
    intro z hQz
    have hadj : Mpoly.adjugate.map (ev z) =
        (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z).adjugate := by
      change (ev z).mapMatrix Mpoly.adjugate = _
      rw [RingHom.map_adjugate, hev_M]
    have hP_eval : Pmat.map (ev z) =
        (mvEvalMat z Q) • g.toBlocks₁₁ +
          g.toBlocks₁₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z *
            (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z).adjugate *
              g.toBlocks₂₁ := by
      ext k l
      change (ev z) ((Q • aP + bP * I_X * Mpoly.adjugate * cP) k l) = _
      rw [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, map_mul,
        show (ev z) (aP k l) = (aP.map (ev z)) k l from rfl, hev_C,
        show (ev z) ((bP * I_X * Mpoly.adjugate * cP) k l) =
          ((bP * I_X * Mpoly.adjugate * cP).map (ev z)) k l from rfl,
        hev_mul, hev_mul, hev_mul, hev_C, hev_IX, hadj, hev_C, mvEvalMat_def]
      rfl
    have hinv : (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z)⁻¹ =
        (mvEvalMat z Q)⁻¹ •
          (1 - g.toBlocks₂₂ * neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) z).adjugate := by
      rw [inv_def, Ring.inverse_eq_inv', ← hev_Q z]
    ext k l
    have hkl : mvEvalMat z (Pmat k l) = (Pmat.map (ev z)) k l := by rw [mvEvalMat_def]; rfl
    simp only [Matrix.of_apply, hkl, hP_eval, charFun_eq_explicit, hinv, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [add_div, mul_div_cancel_left₀ _ hQz, div_eq_inv_mul]
  rw [mem_innSet_iff, isRationalInnerMap_def]
  refine ⟨fun z ↦ charFun_mem_closedMatrixBall hg z.2, fun k l ↦ Pmat k l, Q,
    fun z ↦ by rw [hev_Q]; exact det_one_sub_charFun_ne_zero hg z.2,
    fun z k l ↦ ?_, fun u hu hQu ↦ ?_⟩
  · have hQz : mvEvalMat z.1 Q ≠ 0 := by rw [hev_Q]; exact det_one_sub_charFun_ne_zero hg z.2
    exact (congrFun (congrFun (hev_char z.1 hQz) k) l).symm
  · rw [hev_char u hQu]; exact charFun_mem_unitaryGroup hg hu (by rwa [← hev_Q u])

/-- For `m = 1`, `neretinTensor 1 [[lam]]` equals `lam • 1`. -/
theorem neretinTensor_one_fin_one (j : ℕ) (lam : ℂ) :
    neretinTensor (1 : Matrix (Fin j) (Fin j) ℂ) (Matrix.of fun (_ _ : Fin 1) ↦ lam) =
      lam • (1 : Matrix (Fin (j * 1)) (Fin (j * 1)) ℂ) := by
  ext r s
  simp only [neretinTensor_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have hiff : ((neretinProdEquiv j 1).symm r).2 = ((neretinProdEquiv j 1).symm s).2 ↔ r = s :=
    ⟨fun h ↦ (neretinProdEquiv j 1).symm.injective (Prod.ext (Subsingleton.elim _ _) h),
      fun h ↦ h ▸ rfl⟩
  by_cases hrs : r = s <;> simp [hrs, hiff]

/-- Specialization of `charFun` to $m = 1$ (Livshits characteristic function):
$\Theta[g; \lambda] = a + \lambda b (1 - \lambda d)^{-1} c$. -/
theorem charFun_m_eq_one {α j : ℕ}
    (g : Matrix (Fin α ⊕ Fin (j * 1)) (Fin α ⊕ Fin (j * 1)) ℂ) (lam : ℂ) :
    charFun g (Matrix.of fun (_ _ : Fin 1) ↦ lam) =
      g.toBlocks₁₁ + lam • (g.toBlocks₁₂ * (1 - lam • g.toBlocks₂₂)⁻¹ * g.toBlocks₂₁) := by
  rw [charFun_eq_explicit, neretinTensor_one_fin_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Witness separating the literal `a + b (1 - λ d)⁻¹ c` expression (missing the `λ` factor) from
the $m = 1$ specialization `charFun g [[λ]]` at `λ = 0`. -/
theorem livshits_literal_eq_char_mismatch :
    let g₀ : Matrix (Fin 1 ⊕ Fin (1 * 1)) (Fin 1 ⊕ Fin (1 * 1)) ℂ := Matrix.fromBlocks 0 1 1 0
    g₀ ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin (1 * 1)) ℂ ∧
      charFun g₀ (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℂ)) ≠
        g₀.toBlocks₁₁ + g₀.toBlocks₁₂ * (1 - (0 : ℂ) • g₀.toBlocks₂₂)⁻¹ * g₀.toBlocks₂₁ := by
  intro g₀
  refine ⟨?_, ?_⟩
  · rw [Unitary.mem_iff, star_eq_conjTranspose]
    have h : g₀ᴴ * g₀ = 1 := by
      simp [g₀, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_one]
    exact ⟨h, mul_eq_one_comm.mp h⟩
  · rw [charFun_m_eq_one]
    simp only [g₀, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, zero_smul, sub_zero, inv_one, Matrix.mul_one, zero_add]
    exact zero_ne_one

end Colligations

/-! ### 2. The Classes `charSet`, `charCircSet`, and the Rationality Conjecture -/
section CharClasses

/-- Class $\mathrm{Char}(m, \alpha)$ of characteristic functions $\Theta[g; \cdot]$ on
`matrixBall m` arising from unitary matrices $g \in \mathrm{U}(\alpha + j m)$
for $j \in \mathbb{N}$. -/
def charSet (m α : ℕ) : Set (matrixBall m → Matrix (Fin α) (Fin α) ℂ) :=
  {F | ∃ (j : ℕ) (g : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ),
    ∀ z : matrixBall m, F z = charFun g.1 z.1}

/-- Subset $\mathrm{Char}_\circ(m, \alpha) \subseteq \mathrm{Char}(m, \alpha)$ of characteristic
functions taking values strictly inside `matrixBall α`. -/
def charCircSet (m α : ℕ) : Set (matrixBall m → Matrix (Fin α) (Fin α) ℂ) :=
  {F ∈ charSet m α | ∀ z : matrixBall m, F z ∈ matrixBall α}

/-- Definitional unfolding of `charSet`. -/
lemma charSet_def (m α : ℕ) :
    charSet m α = {F | ∃ (j : ℕ) (g : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ),
      ∀ z : matrixBall m, F z = charFun g.1 z.1} := by rfl

/-- Definitional unfolding of `charCircSet`. -/
lemma charCircSet_def (m α : ℕ) :
    charCircSet m α = {F ∈ charSet m α | ∀ z : matrixBall m, F z ∈ matrixBall α} := by rfl

/-- Membership characterization for `charSet m α`. -/
@[simp, grind =] lemma mem_charSet_iff {m α : ℕ}
    {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} :
    F ∈ charSet m α ↔ ∃ (j : ℕ) (g : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ),
      ∀ z : matrixBall m, F z = charFun g.1 z.1 := Iff.rfl

/-- Membership characterization for `charCircSet m α`. -/
@[simp, grind =] lemma mem_charCircSet_iff {m α : ℕ}
    {F : matrixBall m → Matrix (Fin α) (Fin α) ℂ} :
    F ∈ charCircSet m α ↔ F ∈ charSet m α ∧ ∀ z : matrixBall m, F z ∈ matrixBall α := Iff.rfl

/-- Every characteristic function of a colligation is a rational inner map. -/
theorem charSet_subset_innSet (m α : ℕ) : charSet m α ⊆ innSet m α := by
  rintro F ⟨j, g, hF⟩
  rw [show F = fun z : matrixBall m ↦ charFun g.1 z.1 from funext hF]
  exact charFun_mem_innSet g.2

/-- `charCircSet m α` equals `charSet m α ∩ innCircSet m α`. -/
theorem charCircSet_eq_inter (m α : ℕ) :
    charCircSet m α = charSet m α ∩ innCircSet m α := by
  ext F; simp only [mem_charCircSet_iff, mem_inter_iff, mem_innCircSet_iff]
  exact ⟨fun ⟨hc, hb⟩ ↦ ⟨hc, charSet_subset_innSet m α hc, hb⟩, fun ⟨hc, _, hb⟩ ↦ ⟨hc, hb⟩⟩

/-- A characteristic function `charFun g` lies in `charCircSet m α` iff its constant term
`g.toBlocks₁₁` satisfies `‖g.toBlocks₁₁‖ < 1`. -/
theorem charFun_mem_charCircSet_iff {m α j : ℕ}
    (g : Matrix.unitaryGroup (Fin α ⊕ Fin (j * m)) ℂ) :
    (fun z : matrixBall m ↦ charFun g.1 z.1) ∈ charCircSet m α ↔ ‖g.1.toBlocks₁₁‖ < 1 := by
  refine ⟨fun ⟨_, hball⟩ ↦ ?_, fun ha ↦ ⟨⟨j, g, fun _ ↦ rfl⟩, fun z ↦ ?_⟩⟩
  · simpa only [charFun_zero] using mem_matrixBall_iff.mp (hball ⟨0, zero_mem_matrixBall m⟩)
  · exact mem_matrixBall_iff.mpr
      (norm_kreinShmulyan_lt_one g.2 ha _ (l2_opNorm_one_neretinTensor_lt_one z.2))

/-- Reindexing a matrix `ζ : Matrix (Fin α ⊕ Fin m) (Fin α ⊕ Fin m) ℂ` to a $j = 1$ colligation
matrix in `Matrix (Fin α ⊕ Fin (1 * m)) (Fin α ⊕ Fin (1 * m)) ℂ`. -/
def liftKreinShmulyanToColligation {α m : ℕ}
    (ζ : Matrix (Fin α ⊕ Fin m) (Fin α ⊕ Fin m) ℂ) :
    Matrix (Fin α ⊕ Fin (1 * m)) (Fin α ⊕ Fin (1 * m)) ℂ :=
  let e : Fin α ⊕ Fin (1 * m) ≃ Fin α ⊕ Fin m :=
    Equiv.sumCongr (Equiv.refl (Fin α)) (finCongr (Nat.one_mul m))
  ζ.submatrix e e

/-- Definitional unfolding of `liftKreinShmulyanToColligation`. -/
lemma liftKreinShmulyanToColligation_def {α m : ℕ}
    (ζ : Matrix (Fin α ⊕ Fin m) (Fin α ⊕ Fin m) ℂ) :
    liftKreinShmulyanToColligation ζ =
      ζ.submatrix (Equiv.sumCongr (Equiv.refl (Fin α)) (finCongr (Nat.one_mul m)))
        (Equiv.sumCongr (Equiv.refl (Fin α)) (finCongr (Nat.one_mul m))) := by rfl

/-- `liftKreinShmulyanToColligation` preserves membership in the unitary group. -/
theorem liftKreinShmulyanToColligation_mem_unitaryGroup {α m : ℕ}
    {ζ : Matrix (Fin α ⊕ Fin m) (Fin α ⊕ Fin m) ℂ}
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin m) ℂ) :
    liftKreinShmulyanToColligation ζ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (1 * m)) ℂ :=
  submatrix_equiv_mem_unitary.mpr hζ

private lemma neretinTensor_one_left_eq_submatrix {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) :
    neretinTensor (1 : Matrix (Fin 1) (Fin 1) ℂ) S =
      S.submatrix (finCongr (Nat.one_mul m)) (finCongr (Nat.one_mul m)) := by
  let e := finCongr (Nat.one_mul m)
  have heq : ∀ i : Fin (1 * m), ((neretinProdEquiv 1 m).symm i).1 = e i := fun i ↦ by
    have h1 : neretinProdEquiv 1 m (e i, 0) = i := by
      ext; simp [neretinProdEquiv_def, finProdFinEquiv, e]
    have h2 := congrArg (neretinProdEquiv 1 m).symm h1
    rw [Equiv.symm_apply_apply] at h2
    exact (congrArg Prod.fst h2).symm
  ext r s
  simp only [neretinTensor_apply, Matrix.submatrix_apply, heq]
  have h2 : ((neretinProdEquiv 1 m).symm r).2 = ((neretinProdEquiv 1 m).symm s).2 :=
    Subsingleton.elim _ _
  simp only [Matrix.one_apply, h2, ↓reduceIte, mul_one, e]

private lemma inv_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : (M.submatrix e e).det = M.det := det_submatrix_equiv_self e M
  by_cases hM : M.det = 0
  · rw [inv_def, inv_def, hdet.trans hM, hM, Ring.inverse_zero, zero_smul, zero_smul]
    ext i k; rfl
  · refine inv_eq_right_inv ?_
    rw [← submatrix_mul _ _ _ _ _ e.bijective, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      submatrix_one_equiv]

/-- The characteristic function of `liftKreinShmulyanToColligation ζ` agrees identically with
`kreinShmulyan ζ`. -/
theorem charFun_liftKreinShmulyanToColligation {α m : ℕ}
    (ζ : Matrix (Fin α ⊕ Fin m) (Fin α ⊕ Fin m) ℂ) (S : Matrix (Fin m) (Fin m) ℂ) :
    charFun (liftKreinShmulyanToColligation ζ) S = kreinShmulyan ζ S := by
  let e : Fin (1 * m) ≃ Fin m := finCongr (Nat.one_mul m)
  have hb11 : (liftKreinShmulyanToColligation ζ).toBlocks₁₁ = ζ.toBlocks₁₁ := by ext i k; rfl
  have hb12 : (liftKreinShmulyanToColligation ζ).toBlocks₁₂ = ζ.toBlocks₁₂.submatrix id e := by
    ext i k; rfl
  have hb21 : (liftKreinShmulyanToColligation ζ).toBlocks₂₁ = ζ.toBlocks₂₁.submatrix e id := by
    ext i k; rfl
  have hb22 : (liftKreinShmulyanToColligation ζ).toBlocks₂₂ = ζ.toBlocks₂₂.submatrix e e := by
    ext i k; rfl
  rw [charFun_eq_explicit, kreinShmulyan_def, neretinTensor_one_left_eq_submatrix,
    hb11, hb12, hb21, hb22]
  have h1 : (1 : Matrix (Fin (1 * m)) (Fin (1 * m)) ℂ) -
      ζ.toBlocks₂₂.submatrix e e * S.submatrix e e = (1 - ζ.toBlocks₂₂ * S).submatrix e e := by
    rw [← submatrix_mul _ _ _ _ _ e.bijective, ← submatrix_one_equiv e]
    ext i k; rfl
  rw [h1, inv_submatrix_equiv e, ← submatrix_mul _ _ _ _ _ e.bijective,
    ← submatrix_mul _ _ _ _ _ e.bijective, ← submatrix_mul _ _ _ _ _ e.bijective, submatrix_id_id]

/-- Every Krein–Shmul'yan map associated to `ζ ∈ U(α + m)` belongs to `charSet m α`. -/
theorem kreinShmulyan_mem_charSet {α m : ℕ}
    {ζ : Matrix (Fin α ⊕ Fin m) (Fin α ⊕ Fin m) ℂ}
    (hζ : ζ ∈ Matrix.unitaryGroup (Fin α ⊕ Fin m) ℂ) :
    (fun z : matrixBall m ↦ kreinShmulyan ζ z.1) ∈ charSet m α :=
  ⟨1, ⟨liftKreinShmulyanToColligation ζ, liftKreinShmulyanToColligation_mem_unitaryGroup hζ⟩,
    fun z ↦ (charFun_liftKreinShmulyanToColligation ζ z.1).symm⟩

/-- Every constant unitary map `z ↦ U` with `U ∈ U(α)` belongs to `charSet m α` (with `j = 0`). -/
theorem const_unitary_mem_charSet {m α : ℕ} {U : Matrix (Fin α) (Fin α) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin α) ℂ) :
    (fun _ : matrixBall m ↦ U) ∈ charSet m α := by
  let g : Matrix (Fin α ⊕ Fin (0 * m)) (Fin α ⊕ Fin (0 * m)) ℂ := Matrix.fromBlocks U 0 0 1
  have hg : g ∈ Matrix.unitaryGroup (Fin α ⊕ Fin (0 * m)) ℂ := by
    rw [Unitary.mem_iff, star_eq_conjTranspose] at hU ⊢
    simp [g, fromBlocks_conjTranspose, fromBlocks_multiply, hU.1, hU.2, fromBlocks_one]
  exact ⟨0, ⟨g, hg⟩, fun z ↦ by rw [charFun_eq_explicit]; simp [g]⟩

/-- Open conjecture asserting that every rational inner map on `matrixBall m` is the characteristic
function of some finite-dimensional unitary colligation. -/
def neretinColligationConjecture (m α : ℕ) : Prop :=
  innSet m α = charSet m α

/-- Definitional unfolding of `neretinColligationConjecture`. -/
lemma neretinColligationConjecture_def (m α : ℕ) :
    neretinColligationConjecture m α = (innSet m α = charSet m α) := by rfl

/-- Characterization of `neretinColligationConjecture`. -/
@[simp, grind =] lemma neretinColligationConjecture_iff (m α : ℕ) :
    neretinColligationConjecture m α ↔ innSet m α = charSet m α := Iff.rfl

/-- Base case `α = 0` of `neretinColligationConjecture`. -/
theorem neretinColligationConjecture_zero_right (m : ℕ) :
    neretinColligationConjecture m 0 := by
  refine Subset.antisymm (fun F _ ↦ ?_) (charSet_subset_innSet m 0)
  rw [show F = fun _ : matrixBall m ↦ (1 : Matrix (Fin 0) (Fin 0) ℂ) from
    funext fun _ ↦ Subsingleton.elim _ _]
  exact const_unitary_mem_charSet (one_mem _)

/-- Base case `m = 0` of `neretinColligationConjecture`. -/
theorem neretinColligationConjecture_zero_left (α : ℕ) :
    neretinColligationConjecture 0 α := by
  refine Subset.antisymm (fun F hF ↦ ?_) (charSet_subset_innSet 0 α)
  rw [mem_innSet_iff, isRationalInnerMap_def] at hF
  obtain ⟨-, P, Q, hQ_ball, hF_eq, hQ_unit⟩ := hF
  have h0_unit : (0 : Matrix (Fin 0) (Fin 0) ℂ) ∈ Matrix.unitaryGroup (Fin 0) ℂ := by
    rw [Subsingleton.elim (0 : Matrix (Fin 0) (Fin 0) ℂ) 1]; exact one_mem _
  let U : Matrix (Fin α) (Fin α) ℂ :=
    Matrix.of fun k l ↦ mvEvalMat (0 : Matrix (Fin 0) (Fin 0) ℂ) (P k l) /
      mvEvalMat (0 : Matrix (Fin 0) (Fin 0) ℂ) Q
  have hU : U ∈ Matrix.unitaryGroup (Fin α) ℂ :=
    hQ_unit 0 h0_unit (hQ_ball ⟨0, zero_mem_matrixBall 0⟩)
  rw [show F = fun _ : matrixBall 0 ↦ U from funext fun z ↦ by
    rw [show z = ⟨0, zero_mem_matrixBall 0⟩ from Subtype.ext (Subsingleton.elim _ _)]
    exact Matrix.ext fun k l ↦ hF_eq ⟨0, zero_mem_matrixBall 0⟩ k l]
  exact const_unitary_mem_charSet hU

end CharClasses

/-! ### 3. Potapov–Ginzburg Realization of `linFrac` -/
section PotapovGinzburg

/-- Potapov–Ginzburg transform turning a pseudo-unitary matrix $h \in \mathrm{U}(n, n)$ into a
unitary matrix in $\mathrm{U}(2n)$ whose Krein–Shmul'yan map coincides with `linFrac h`. -/
noncomputable def potapovGinzburg {n : ℕ}
    (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (h.toBlocks₁₁⁻¹ * h.toBlocks₁₂) h.toBlocks₁₁⁻¹
    (h.toBlocks₂₂ - h.toBlocks₂₁ * h.toBlocks₁₁⁻¹ * h.toBlocks₁₂)
    (-(h.toBlocks₂₁ * h.toBlocks₁₁⁻¹))

/-- Definitional unfolding of `potapovGinzburg`. -/
lemma potapovGinzburg_def {n : ℕ}
    (h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    potapovGinzburg h =
      Matrix.fromBlocks (h.toBlocks₁₁⁻¹ * h.toBlocks₁₂) h.toBlocks₁₁⁻¹
        (h.toBlocks₂₂ - h.toBlocks₂₁ * h.toBlocks₁₁⁻¹ * h.toBlocks₁₂)
        (-(h.toBlocks₂₁ * h.toBlocks₁₁⁻¹)) := by rfl

section PotapovGinzburgProps
variable {n : ℕ} {h : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}

/-- For `h ∈ pseudoUnitarySet n`, the `(2, 1)` block of `potapovGinzburg h` equals
`(h.toBlocks₂₂ᴴ)⁻¹`. -/
theorem potapovGinzburg_toBlocks₂₁_eq_inv_conjTranspose (hh : h ∈ pseudoUnitarySet n) :
    (potapovGinzburg h).toBlocks₂₁ = (h.toBlocks₂₂ᴴ)⁻¹ := by
  set A := h.toBlocks₁₁; set B := h.toBlocks₁₂; set C := h.toBlocks₂₁; set D := h.toBlocks₂₂
  have hA : IsUnit A.det :=
    (isUnit_iff_isUnit_det A).mp (isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hh)
  have hprod : (D - C * A⁻¹ * B) * Dᴴ = 1 := by
    calc (D - C * A⁻¹ * B) * Dᴴ
        = D * Dᴴ - C * A⁻¹ * (B * Dᴴ) := by rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = D * Dᴴ - C * (A⁻¹ * A) * Cᴴ := by
          rw [← toBlocks₁₁_mul_toBlocks₂₁_conjTranspose hh]; simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by
          rw [nonsing_inv_mul A hA, Matrix.mul_one,
            toBlocks₂₂_mul_conjTranspose_sub_toBlocks₂₁_mul_conjTranspose hh]
  rw [potapovGinzburg_def, toBlocks_fromBlocks₂₁]
  exact (inv_eq_left_inv hprod).symm

/-- For `h ∈ pseudoUnitarySet n`, `potapovGinzburg h` is unitary. -/
theorem potapovGinzburg_mem_unitaryGroup (hh : h ∈ pseudoUnitarySet n) :
    potapovGinzburg h ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
  set A := h.toBlocks₁₁; set B := h.toBlocks₁₂; set C := h.toBlocks₂₁; set D := h.toBlocks₂₂
  have hA : IsUnit A.det :=
    (isUnit_iff_isUnit_det A).mp (isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hh)
  have hAH : IsUnit Aᴴ.det := by rw [det_conjTranspose]; exact hA.star
  have hDH_left : (D - C * A⁻¹ * B) * Dᴴ = 1 := by
    calc (D - C * A⁻¹ * B) * Dᴴ
        = D * Dᴴ - C * A⁻¹ * (B * Dᴴ) := by rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = D * Dᴴ - C * (A⁻¹ * A) * Cᴴ := by
          rw [← toBlocks₁₁_mul_toBlocks₂₁_conjTranspose hh]; simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by
          rw [nonsing_inv_mul A hA, Matrix.mul_one,
            toBlocks₂₂_mul_conjTranspose_sub_toBlocks₂₁_mul_conjTranspose hh]
  have hDH : IsUnit Dᴴ.det := by
    have hdet1 : (D - C * A⁻¹ * B).det * Dᴴ.det = 1 := by rw [← det_mul, hDH_left, det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (hdet1.symm ▸ one_ne_zero))
  have hD : IsUnit D.det := by
    have := hDH.star; rwa [det_conjTranspose, star_star] at this
  have hPG_eq : potapovGinzburg h =
      Matrix.fromBlocks (A⁻¹ * B) A⁻¹ (Dᴴ)⁻¹ (-(C * A⁻¹)) := by
    have h21 : D - C * A⁻¹ * B = (Dᴴ)⁻¹ := by
      simpa [potapovGinzburg_def] using potapovGinzburg_toBlocks₂₁_eq_inv_conjTranspose hh
    rw [potapovGinzburg_def, h21]
  have hinv_conj_DH : ((Dᴴ)⁻¹)ᴴ = D⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
  have hBD : B * D⁻¹ = (Aᴴ)⁻¹ * Cᴴ := by
    calc B * D⁻¹ = (Aᴴ)⁻¹ * (Aᴴ * B) * D⁻¹ := by
          rw [← Matrix.mul_assoc (Aᴴ)⁻¹ Aᴴ B, nonsing_inv_mul Aᴴ hAH, Matrix.one_mul]
      _ = (Aᴴ)⁻¹ * (Cᴴ * D) * D⁻¹ := by rw [conjTranspose_toBlocks₁₁_mul_toBlocks₁₂ hh]
      _ = (Aᴴ)⁻¹ * Cᴴ := by
          rw [Matrix.mul_assoc (Aᴴ)⁻¹, Matrix.mul_assoc Cᴴ D D⁻¹, mul_nonsing_inv D hD,
            Matrix.mul_one]
  have hCA : C * A⁻¹ = (Dᴴ)⁻¹ * Bᴴ := by
    have hBA : Bᴴ * A = Dᴴ * C := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
        congrArg conjTranspose (conjTranspose_toBlocks₁₁_mul_toBlocks₁₂ hh)
    calc C * A⁻¹ = (Dᴴ)⁻¹ * (Dᴴ * C) * A⁻¹ := by
          rw [← Matrix.mul_assoc (Dᴴ)⁻¹ Dᴴ C, nonsing_inv_mul Dᴴ hDH, Matrix.one_mul]
      _ = (Dᴴ)⁻¹ * (Bᴴ * A) * A⁻¹ := by rw [← hBA]
      _ = (Dᴴ)⁻¹ * Bᴴ := by
          rw [Matrix.mul_assoc (Dᴴ)⁻¹, Matrix.mul_assoc Bᴴ A A⁻¹, mul_nonsing_inv A hA,
            Matrix.mul_one]
  have h11 : (A⁻¹ * B) * (A⁻¹ * B)ᴴ + A⁻¹ * (A⁻¹)ᴴ = 1 := by
    have hAA : B * Bᴴ + 1 = A * Aᴴ := by
      have h := toBlocks₁₁_mul_conjTranspose_sub_toBlocks₁₂_mul_conjTranspose hh
      calc B * Bᴴ + 1 = B * Bᴴ + (A * Aᴴ - B * Bᴴ) := by rw [h]
        _ = A * Aᴴ := by abel
    calc (A⁻¹ * B) * (A⁻¹ * B)ᴴ + A⁻¹ * (A⁻¹)ᴴ
        = A⁻¹ * (B * Bᴴ + 1) * (A⁻¹)ᴴ := by
            rw [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * A) * (Aᴴ * (A⁻¹)ᴴ) := by rw [hAA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [nonsing_inv_mul A hA, ← conjTranspose_mul, nonsing_inv_mul A hA,
            conjTranspose_one, Matrix.mul_one]
  have h12 : (A⁻¹ * B) * ((Dᴴ)⁻¹)ᴴ + A⁻¹ * (-(C * A⁻¹))ᴴ = 0 := by
    rw [hinv_conj_DH, conjTranspose_neg, conjTranspose_mul, Matrix.mul_neg,
      conjTranspose_nonsing_inv A, Matrix.mul_assoc A⁻¹ B D⁻¹, hBD, add_neg_cancel]
  have h21 : (Dᴴ)⁻¹ * (A⁻¹ * B)ᴴ + (-(C * A⁻¹)) * (A⁻¹)ᴴ = 0 := by
    simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_zero] using congrArg conjTranspose h12
  have h22 : (Dᴴ)⁻¹ * ((Dᴴ)⁻¹)ᴴ + (-(C * A⁻¹)) * (-(C * A⁻¹))ᴴ = 1 := by
    have hDD : 1 + Bᴴ * B = Dᴴ * D := by
      have h := conjTranspose_toBlocks₂₂_mul_sub_conjTranspose_toBlocks₁₂_mul hh
      calc 1 + Bᴴ * B = (Dᴴ * D - Bᴴ * B) + Bᴴ * B := by rw [h]
        _ = Dᴴ * D := sub_add_cancel _ _
    rw [hinv_conj_DH, conjTranspose_neg, neg_mul_neg, hCA, conjTranspose_mul,
      conjTranspose_conjTranspose, hinv_conj_DH]
    calc (Dᴴ)⁻¹ * D⁻¹ + (Dᴴ)⁻¹ * Bᴴ * (B * D⁻¹)
        = (Dᴴ)⁻¹ * (1 + Bᴴ * B) * D⁻¹ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((Dᴴ)⁻¹ * Dᴴ) * (D * D⁻¹) := by rw [hDD]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul Dᴴ hDH, mul_nonsing_inv D hD, Matrix.mul_one]
  have hmul : potapovGinzburg h * (potapovGinzburg h)ᴴ = 1 := by
    rw [hPG_eq, fromBlocks_conjTranspose, fromBlocks_multiply, h11, h12, h21, h22, fromBlocks_one]
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact ⟨mul_eq_one_comm.mp hmul, hmul⟩

/-- For `h ∈ pseudoUnitarySet n`, `‖(potapovGinzburg h).toBlocks₁₁‖ < 1`. -/
theorem norm_toBlocks₁₁_potapovGinzburg_lt_one (hh : h ∈ pseudoUnitarySet n) :
    ‖(potapovGinzburg h).toBlocks₁₁‖ < 1 := by
  rw [potapovGinzburg_def, toBlocks_fromBlocks₁₁]
  exact l2_opNorm_inv_toBlocks₁₁_mul_toBlocks₁₂_lt_one hh

/-- For `h ∈ pseudoUnitarySet n`, `‖(potapovGinzburg h).toBlocks₂₂‖ < 1`. -/
theorem norm_toBlocks₂₂_potapovGinzburg_lt_one (hh : h ∈ pseudoUnitarySet n) :
    ‖(potapovGinzburg h).toBlocks₂₂‖ < 1 := by
  rw [potapovGinzburg_def, toBlocks_fromBlocks₂₂, norm_neg]
  exact l2_opNorm_toBlocks₂₁_mul_inv_toBlocks₁₁_lt_one hh

/-- For `h ∈ pseudoUnitarySet n` and `z ∈ closedMatrixBall n`, the Krein–Shmul'yan map of
`potapovGinzburg h` coincides with `linFrac h`. -/
theorem kreinShmulyan_potapovGinzburg (hh : h ∈ pseudoUnitarySet n)
    {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ closedMatrixBall n) :
    kreinShmulyan (potapovGinzburg h) z = linFrac h z := by
  set A := h.toBlocks₁₁; set B := h.toBlocks₁₂; set C := h.toBlocks₂₁; set D := h.toBlocks₂₂
  have hA : IsUnit A.det :=
    (isUnit_iff_isUnit_det A).mp (isUnit_toBlocks₁₁_of_mem_pseudoUnitarySet hh)
  have hP : IsUnit (A + z * C).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_linFrac_denom hh hz)
  have hdet_dz : (1 - (potapovGinzburg h).toBlocks₂₂ * z).det ≠ 0 :=
    det_one_sub_toBlocks₂₂_mul_ne_zero_of_norm_le_one (norm_toBlocks₂₂_potapovGinzburg_lt_one hh)
      (mem_closedMatrixBall_iff.mp hz)
  have hzd_unit : IsUnit (1 + z * (C * A⁻¹)).det := by
    have h1 : (1 - z * (-(C * A⁻¹))).det ≠ 0 := by
      rw [det_one_sub_mul_comm]; simpa [potapovGinzburg_def] using hdet_dz
    rw [Matrix.mul_neg, sub_neg_eq_add] at h1
    exact isUnit_iff_ne_zero.mpr h1
  have hinv_eq : A⁻¹ * (1 + z * (C * A⁻¹))⁻¹ = (A + z * C)⁻¹ := by
    refine (inv_eq_right_inv ?_).symm
    have hfac : A + z * C = (1 + z * (C * A⁻¹)) * A := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc z, Matrix.mul_assoc C,
        nonsing_inv_mul A hA, Matrix.mul_one]
    rw [hfac, Matrix.mul_assoc _ A, ← Matrix.mul_assoc A A⁻¹, mul_nonsing_inv A hA,
      Matrix.one_mul, mul_nonsing_inv _ hzd_unit]
  rw [kreinShmulyan_eq_alt hdet_dz, potapovGinzburg_def, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_neg,
    sub_neg_eq_add, hinv_eq, linFrac_def]
  have hleft : (A + z * C) *
      (A⁻¹ * B + (A + z * C)⁻¹ * z * (D - C * A⁻¹ * B)) = B + z * D := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc (A + z * C) ((A + z * C)⁻¹ * z),
      ← Matrix.mul_assoc (A + z * C) (A + z * C)⁻¹ z, mul_nonsing_inv _ hP, Matrix.one_mul,
      ← Matrix.mul_assoc (A + z * C), Matrix.add_mul, mul_nonsing_inv A hA, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  calc A⁻¹ * B + (A + z * C)⁻¹ * z * (D - C * A⁻¹ * B)
      = (A + z * C)⁻¹ * ((A + z * C) *
          (A⁻¹ * B + (A + z * C)⁻¹ * z * (D - C * A⁻¹ * B))) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.one_mul]
    _ = (A + z * C)⁻¹ * (B + z * D) := by rw [hleft]

/-- Every linear fractional automorphism `linFrac h` with `h ∈ pseudoUnitarySet n` belongs to
`charSet n n`. -/
theorem linFrac_mem_charSet (hh : h ∈ pseudoUnitarySet n) :
    (fun z : matrixBall n ↦ linFrac h z.1) ∈ charSet n n := by
  rw [show (fun z : matrixBall n ↦ linFrac h z.1) =
      fun z : matrixBall n ↦ kreinShmulyan (potapovGinzburg h) z.1 from
    funext fun z ↦ (kreinShmulyan_potapovGinzburg hh
      (matrixBall_subset_closedMatrixBall n z.2)).symm]
  exact kreinShmulyan_mem_charSet (potapovGinzburg_mem_unitaryGroup hh)

/-- Every linear fractional automorphism `linFrac h` with `h ∈ pseudoUnitarySet n` belongs to
`charCircSet n n`. -/
theorem linFrac_mem_charCircSet (hh : h ∈ pseudoUnitarySet n) :
    (fun z : matrixBall n ↦ linFrac h z.1) ∈ charCircSet n n :=
  ⟨linFrac_mem_charSet hh, fun z ↦ linFrac_mem_matrixBall hh z.2⟩

end PotapovGinzburgProps
end PotapovGinzburg

/-! ### 4. Hilbert-Space Ball Extension and Explicit Non-Inner Example -/
section HilbertBall

private lemma withLp_prod_eq {E F : Type*} {x y : WithLp 2 (E × F)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

section GeneralHilbert
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Scalar `(1, 1)` block $a \in \mathbb{C}$ of a unitary operator
$g : \mathbb{C} \oplus H \oplus H \to \mathbb{C} \oplus H$. -/
def hilbertBallA (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) : ℂ :=
  (g (WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0)))).fst

/-- Vector `(2, 1)` block $c \in H$ of a unitary operator
$g : \mathbb{C} \oplus H \oplus H \to \mathbb{C} \oplus H$. -/
def hilbertBallC (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) : H :=
  (g (WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0)))).snd

private noncomputable def hilbertInl1 : H →L[ℂ] WithLp 2 (ℂ × WithLp 2 (H × H)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (0, WithLp.toLp 2 (x, 0))
      map_add' := fun _ _ ↦ withLp_prod_eq (by simp) (withLp_prod_eq rfl (by simp))
      map_smul' := fun _ _ ↦ withLp_prod_eq (by simp) (withLp_prod_eq rfl (by simp)) }
    1 fun x ↦ by
      have hsq : ‖WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 (x, (0 : H)))‖ ^ 2 = ‖x‖ ^ 2 := by simp
      have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      change ‖WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 (x, (0 : H)))‖ ≤ 1 * ‖x‖
      rw [hnorm, one_mul]

private noncomputable def hilbertInl2 : H →L[ℂ] WithLp 2 (ℂ × WithLp 2 (H × H)) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (0, WithLp.toLp 2 (0, y))
      map_add' := fun _ _ ↦ withLp_prod_eq (by simp) (withLp_prod_eq (by simp) rfl)
      map_smul' := fun _ _ ↦ withLp_prod_eq (by simp) (withLp_prod_eq (by simp) rfl) }
    1 fun y ↦ by
      have hsq : ‖WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((0 : H), y))‖ ^ 2 = ‖y‖ ^ 2 := by simp
      have hnorm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      change ‖WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((0 : H), y))‖ ≤ 1 * ‖y‖
      rw [hnorm, one_mul]

private noncomputable def hilbertProj1 : WithLp 2 (ℂ × H) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ H).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H).toContinuousLinearMap

private noncomputable def hilbertProj2 : WithLp 2 (ℂ × H) →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ ℂ H).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H).toContinuousLinearMap

/-- Continuous linear block $b_1 : H \to \mathbb{C}$ of `g`. -/
noncomputable def hilbertBallB₁
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) : H →L[ℂ] ℂ :=
  (hilbertProj1.comp g.toContinuousLinearEquiv.toContinuousLinearMap).comp hilbertInl1

/-- Continuous linear block $b_2 : H \to \mathbb{C}$ of `g`. -/
noncomputable def hilbertBallB₂
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) : H →L[ℂ] ℂ :=
  (hilbertProj1.comp g.toContinuousLinearEquiv.toContinuousLinearMap).comp hilbertInl2

/-- Continuous linear block $d_1 : H \to H$ of `g`. -/
noncomputable def hilbertBallD₁
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) : H →L[ℂ] H :=
  (hilbertProj2.comp g.toContinuousLinearEquiv.toContinuousLinearMap).comp hilbertInl1

/-- Continuous linear block $d_2 : H \to H$ of `g`. -/
noncomputable def hilbertBallD₂
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) : H →L[ℂ] H :=
  (hilbertProj2.comp g.toContinuousLinearEquiv.toContinuousLinearMap).comp hilbertInl2

/-- Evaluation of `hilbertBallB₁`. -/
@[simp] lemma hilbertBallB₁_apply
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (x : H) :
    hilbertBallB₁ g x = (g (WithLp.toLp 2 (0, WithLp.toLp 2 (x, 0)))).fst := by
  simp [hilbertBallB₁, hilbertProj1, hilbertInl1]

/-- Evaluation of `hilbertBallB₂`. -/
@[simp] lemma hilbertBallB₂_apply
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (y : H) :
    hilbertBallB₂ g y = (g (WithLp.toLp 2 (0, WithLp.toLp 2 (0, y)))).fst := by
  simp [hilbertBallB₂, hilbertProj1, hilbertInl2]

/-- Evaluation of `hilbertBallD₁`. -/
@[simp] lemma hilbertBallD₁_apply
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (x : H) :
    hilbertBallD₁ g x = (g (WithLp.toLp 2 (0, WithLp.toLp 2 (x, 0)))).snd := by
  simp [hilbertBallD₁, hilbertProj2, hilbertInl1]

/-- Evaluation of `hilbertBallD₂`. -/
@[simp] lemma hilbertBallD₂_apply
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (y : H) :
    hilbertBallD₂ g y = (g (WithLp.toLp 2 (0, WithLp.toLp 2 (0, y)))).snd := by
  simp [hilbertBallD₂, hilbertProj2, hilbertInl2]

private lemma hilbert_triple_decomp (q : ℂ) (x y : H) :
    WithLp.toLp 2 (q, WithLp.toLp 2 (x, y)) =
      q • WithLp.toLp 2 ((1 : ℂ), WithLp.toLp 2 ((0 : H), (0 : H))) +
        WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 (x, (0 : H))) +
        WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((0 : H), y)) :=
  withLp_prod_eq (by simp) (withLp_prod_eq (by simp) (by simp))

/-- First block coordinate of `g (q, (x, y))`. -/
theorem hilbertBall_fst_apply
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (q : ℂ) (x y : H) :
    (g (WithLp.toLp 2 (q, WithLp.toLp 2 (x, y)))).fst =
      hilbertBallA g * q + hilbertBallB₁ g x + hilbertBallB₂ g y := by
  rw [hilbert_triple_decomp, map_add, map_add, map_smul, hilbertBallB₁_apply, hilbertBallB₂_apply]
  change q * hilbertBallA g + _ + _ = _
  rw [mul_comm]; rfl

/-- Second block coordinate of `g (q, (x, y))`. -/
theorem hilbertBall_snd_apply
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (q : ℂ) (x y : H) :
    (g (WithLp.toLp 2 (q, WithLp.toLp 2 (x, y)))).snd =
      q • hilbertBallC g + hilbertBallD₁ g x + hilbertBallD₂ g y := by
  rw [hilbert_triple_decomp, map_add, map_add, map_smul, hilbertBallD₁_apply, hilbertBallD₂_apply]
  rfl

/-- Characteristic function of `g : ℂ ⊕ H ⊕ H ≃ₗᵢ ℂ ⊕ H` on the open unit ball of $\mathbb{C}^2$.
-/
noncomputable def hilbertBallCharFun
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (s₁ s₂ : ℂ) : ℂ :=
  hilbertBallA g + (s₁ • hilbertBallB₁ g + s₂ • hilbertBallB₂ g)
    (Ring.inverse (1 - s₁ • hilbertBallD₁ g - s₂ • hilbertBallD₂ g) (hilbertBallC g))

/-- Definitional unfolding of `hilbertBallCharFun`. -/
lemma hilbertBallCharFun_def
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H)) (s₁ s₂ : ℂ) :
    hilbertBallCharFun g s₁ s₂ = hilbertBallA g + (s₁ • hilbertBallB₁ g + s₂ • hilbertBallB₂ g)
      (Ring.inverse (1 - s₁ • hilbertBallD₁ g - s₂ • hilbertBallD₂ g) (hilbertBallC g)) := by rfl

/-- For `‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1`, the operator `s₁ • d₁ + s₂ • d₂` has norm strictly less than
`1`. -/
theorem opNorm_hilbertBall_linComb_lt_one
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H))
    {s₁ s₂ : ℂ} (hs : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1) :
    ‖s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g‖ < 1 := by
  let r : ℝ := Real.sqrt (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_lt_sqrt (by positivity) hs
  refine (ContinuousLinearMap.opNorm_le_bound _ hr_nonneg fun x ↦ ?_).trans_lt hr_lt
  have hval : (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g) x =
      (g (WithLp.toLp 2 (0, WithLp.toLp 2 (s₁ • x, s₂ • x)))).snd := by
    rw [hilbertBall_snd_apply, zero_smul, zero_add]
    simp only [add_apply, smul_apply, map_smul]
  rw [hval]
  have hsq : ‖(g (WithLp.toLp 2 (0, WithLp.toLp 2 (s₁ • x, s₂ • x)))).snd‖ ^ 2 ≤
      (r * ‖x‖) ^ 2 := by
    have hnorm := congrArg (· ^ 2) (g.norm_map (WithLp.toLp 2 (0, WithLp.toLp 2 (s₁ • x, s₂ • x))))
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      zero_pow two_ne_zero, zero_add, norm_smul, mul_pow, ← add_mul] at hnorm
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg ‖(g (WithLp.toLp 2 (0, WithLp.toLp 2 (s₁ • x, s₂ • x)))).fst‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr_nonneg (norm_nonneg _))).mp hsq

/-- For a Hilbert space `H` and `‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1`, the operator `1 - s₁ • d₁ - s₂ • d₂`
is invertible in `H →L[ℂ] H`. -/
theorem isUnit_hilbertBall_denom [CompleteSpace H]
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H))
    {s₁ s₂ : ℂ} (hs : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1) :
    IsUnit (1 - s₁ • hilbertBallD₁ g - s₂ • hilbertBallD₂ g) := by
  rw [sub_sub]
  exact (Units.oneSub (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g)
    (opNorm_hilbertBall_linComb_lt_one g hs)).isUnit

/-- Elimination identity and norm identity for `hilbertBallCharFun`. -/
theorem hilbertBall_elim_and_norm [CompleteSpace H]
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H))
    {s₁ s₂ : ℂ} (hs : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1) {p q : ℂ} {x : H}
    (hrel : g (WithLp.toLp 2 (q, WithLp.toLp 2 (s₁ • x, s₂ • x))) = WithLp.toLp 2 (p, x)) :
    p = hilbertBallCharFun g s₁ s₂ * q ∧
      ‖p‖ ^ 2 = ‖q‖ ^ 2 - (1 - ‖s₁‖ ^ 2 - ‖s₂‖ ^ 2) * ‖x‖ ^ 2 := by
  have hfst : p = hilbertBallA g * q + (s₁ • hilbertBallB₁ g + s₂ • hilbertBallB₂ g) x := by
    have h1 : (g (WithLp.toLp 2 (q, WithLp.toLp 2 (s₁ • x, s₂ • x)))).fst = p :=
      congrArg Prod.fst (congrArg WithLp.ofLp hrel)
    rw [← h1, hilbertBall_fst_apply]
    simp only [add_apply, smul_apply, map_smul, smul_eq_mul, add_assoc]
  have hsnd : x = q • hilbertBallC g + (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g) x := by
    have h2 : (g (WithLp.toLp 2 (q, WithLp.toLp 2 (s₁ • x, s₂ • x)))).snd = x :=
      congrArg Prod.snd (congrArg WithLp.ofLp hrel)
    nth_rw 1 [← h2]
    rw [hilbertBall_snd_apply]
    simp only [add_apply, smul_apply, map_smul, add_assoc]
  have hunit := isUnit_hilbertBall_denom g hs
  set T : H →L[ℂ] H := 1 - s₁ • hilbertBallD₁ g - s₂ • hilbertBallD₂ g
  have hTx : T x = q • hilbertBallC g := by
    rw [show T = 1 - (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g) by simp only [T, sub_sub]]
    change x - (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g) x = q • hilbertBallC g
    exact sub_eq_of_eq_add hsnd
  have hx : x = q • Ring.inverse T (hilbertBallC g) := by
    have h1 := congrArg (⇑(Ring.inverse T : H →L[ℂ] H)) hTx
    change ((Ring.inverse T : H →L[ℂ] H) * T) x = Ring.inverse T (q • hilbertBallC g) at h1
    rw [Ring.inverse_mul_cancel T hunit, map_smul] at h1
    exact h1
  refine ⟨by rw [hfst, hx, map_smul, smul_eq_mul, hilbertBallCharFun_def]; ring, ?_⟩
  have hnorm := congrArg (· ^ 2) (g.norm_map (WithLp.toLp 2 (q, WithLp.toLp 2 (s₁ • x, s₂ • x))))
  rw [hrel] at hnorm
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
    mul_pow] at hnorm
  linarith

/-- On the open unit ball `‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1`, `hilbertBallCharFun g` is a contraction. -/
theorem norm_hilbertBallCharFun_le_one [CompleteSpace H]
    (g : WithLp 2 (ℂ × WithLp 2 (H × H)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × H))
    {s₁ s₂ : ℂ} (hs : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1) :
    ‖hilbertBallCharFun g s₁ s₂‖ ≤ 1 := by
  have hunit := isUnit_hilbertBall_denom g hs
  set T : H →L[ℂ] H := 1 - s₁ • hilbertBallD₁ g - s₂ • hilbertBallD₂ g
  set x : H := Ring.inverse T (hilbertBallC g)
  set p : ℂ := hilbertBallCharFun g s₁ s₂
  have hTx : T x = hilbertBallC g := by
    change (T * (Ring.inverse T : H →L[ℂ] H)) (hilbertBallC g) = hilbertBallC g
    rw [Ring.mul_inverse_cancel T hunit]; rfl
  have hrel : g (WithLp.toLp 2 (1, WithLp.toLp 2 (s₁ • x, s₂ • x))) = WithLp.toLp 2 (p, x) := by
    refine withLp_prod_eq ?_ ?_
    · change (g (WithLp.toLp 2 (1, WithLp.toLp 2 (s₁ • x, s₂ • x)))).fst = p
      dsimp only [p]
      rw [hilbertBall_fst_apply, mul_one, hilbertBallCharFun_def]
      simp only [add_apply, smul_apply, map_smul, smul_eq_mul, add_assoc]
      rfl
    · change (g (WithLp.toLp 2 (1, WithLp.toLp 2 (s₁ • x, s₂ • x)))).snd = x
      rw [hilbertBall_snd_apply, one_smul]
      have hTx' : x - (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g) x = hilbertBallC g := by
        rw [show T = 1 - (s₁ • hilbertBallD₁ g + s₂ • hilbertBallD₂ g) by simp only [T, sub_sub]]
          at hTx
        exact hTx
      simpa only [add_apply, smul_apply, map_smul, add_assoc] using (eq_add_of_sub_eq hTx').symm
  obtain ⟨-, hnorm⟩ := hilbertBall_elim_and_norm g hs hrel
  rw [norm_one, one_pow] at hnorm
  have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  exact (sq_le_sq₀ (norm_nonneg p) zero_le_one).mp hsq

end GeneralHilbert

section NonInnerExample

private lemma memℓp_two_iff_summable (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable fun i ↦ ‖f i‖ ^ 2 := by
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal), h2]
  simp only [Real.rpow_two]

private lemma lp_two_norm_sq_eq_tsum (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i : ℕ, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) f
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simpa only [h2, Real.rpow_two] using h

private def ballInterleave (q : ℂ) (x y : ℕ → ℂ) : ℕ → ℂ
  | 0 => q
  | n + 1 => if n % 2 = 0 then x (n / 2 + 1) else y (n / 2)

private lemma ballInterleave_even (q : ℂ) (x y : ℕ → ℂ) (k : ℕ) :
    ballInterleave q x y (2 * k + 1) = x (k + 1) := by
  simp [ballInterleave, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma ballInterleave_odd (q : ℂ) (x y : ℕ → ℂ) (k : ℕ) :
    ballInterleave q x y (2 * k + 2) = y k := by
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [ballInterleave, hm, hd]

private lemma summable_ballInterleave {q : ℂ} {x y : ℕ → ℂ}
    (hx : Summable fun n ↦ ‖x n‖ ^ 2) (hy : Summable fun n ↦ ‖y n‖ ^ 2) :
    Summable fun n ↦ ‖ballInterleave q x y n‖ ^ 2 := by
  rw [← summable_nat_add_iff 1]
  refine Summable.even_add_odd ?_ ?_
  · have he : (fun k ↦ ‖ballInterleave q x y (2 * k + 1)‖ ^ 2) = fun k ↦ ‖x (k + 1)‖ ^ 2 :=
      funext fun k ↦ by rw [ballInterleave_even]
    rw [he]; exact (summable_nat_add_iff 1).mpr hx
  · have ho : (fun k ↦ ‖ballInterleave q x y (2 * k + 1 + 1)‖ ^ 2) = fun k ↦ ‖y k‖ ^ 2 :=
      funext fun k ↦ by rw [ballInterleave_odd]
    rw [ho]; exact hy

/-- Explicit unitary operator
$g_0 : \mathbb{C} \oplus \ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N}) \to
\mathbb{C} \oplus \ell^2(\mathbb{N})$ whose characteristic function is the first coordinate
projection $(s_1, s_2) \mapsto s_1$. -/
noncomputable def hilbertBallNonInnerExample :
    WithLp 2 (ℂ × WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) ≃ₗᵢ[ℂ]
      WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun p := WithLp.toLp 2 (p.snd.fst 0,
    ⟨ballInterleave p.fst p.snd.fst p.snd.snd, (memℓp_two_iff_summable _).mpr <|
      summable_ballInterleave ((memℓp_two_iff_summable _).mp p.snd.fst.2)
        ((memℓp_two_iff_summable _).mp p.snd.snd.2)⟩)
  invFun r := WithLp.toLp 2 (r.snd 0, WithLp.toLp 2
    (⟨fun n ↦ match n with | 0 => r.fst | k + 1 => r.snd (2 * k + 1),
      (memℓp_two_iff_summable _).mpr <| by
        rw [← summable_nat_add_iff 1]
        exact ((memℓp_two_iff_summable _).mp r.snd.2).comp_injective fun a b h ↦ by omega⟩,
     ⟨fun k ↦ r.snd (2 * k + 2),
      (memℓp_two_iff_summable _).mpr <|
        ((memℓp_two_iff_summable _).mp r.snd.2).comp_injective fun a b h ↦ by omega⟩))
  map_add' p q := withLp_prod_eq rfl (by
    ext n; cases n with
    | zero => rfl
    | succ k =>
      change ballInterleave (p.fst + q.fst) (fun i ↦ p.snd.fst i + q.snd.fst i)
          (fun i ↦ p.snd.snd i + q.snd.snd i) (k + 1) =
        ballInterleave p.fst p.snd.fst p.snd.snd (k + 1) +
          ballInterleave q.fst q.snd.fst q.snd.snd (k + 1)
      by_cases h : k % 2 = 0 <;> simp [ballInterleave, h])
  map_smul' c p := withLp_prod_eq rfl (by
    ext n; cases n with
    | zero => rfl
    | succ k =>
      change ballInterleave (c * p.fst) (fun i ↦ c * p.snd.fst i) (fun i ↦ c * p.snd.snd i)
          (k + 1) = c * ballInterleave p.fst p.snd.fst p.snd.snd (k + 1)
      by_cases h : k % 2 = 0 <;> simp [ballInterleave, h])
  left_inv p := withLp_prod_eq rfl (withLp_prod_eq
    (by
      ext n; cases n with
      | zero => rfl
      | succ k => exact ballInterleave_even p.fst p.snd.fst p.snd.snd k)
    (by
      ext k; exact ballInterleave_odd p.fst p.snd.fst p.snd.snd k))
  right_inv r := withLp_prod_eq rfl (by
    ext n; cases n with
    | zero => rfl
    | succ k =>
      change ballInterleave (r.snd 0)
          (fun n ↦ match n with | 0 => r.fst | k + 1 => r.snd (2 * k + 1))
          (fun k ↦ r.snd (2 * k + 2)) (k + 1) = r.snd (k + 1)
      by_cases h : k % 2 = 0
      · simp only [ballInterleave, h, ↓reduceIte]
        rw [show 2 * (k / 2) + 1 = k + 1 by omega]
      · simp only [ballInterleave, h, ↓reduceIte]
        rw [show 2 * (k / 2) + 2 = k + 1 by omega])
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hx := (memℓp_two_iff_summable _).mp p.snd.fst.2
    have hy := (memℓp_two_iff_summable _).mp p.snd.snd.2
    have hz := summable_ballInterleave (q := p.fst) hx hy
    have hL : ‖WithLp.toLp 2 (p.snd.fst 0, (⟨ballInterleave p.fst p.snd.fst p.snd.snd,
        (memℓp_two_iff_summable _).mpr hz⟩ : lp (fun _ : ℕ ↦ ℂ) 2))‖ ^ 2 =
        ‖p.snd.fst 0‖ ^ 2 + ∑' i : ℕ, ‖ballInterleave p.fst p.snd.fst p.snd.snd i‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact congrArg (‖p.snd.fst 0‖ ^ 2 + ·) (lp_two_norm_sq_eq_tsum _)
    have hR : ‖p‖ ^ 2 =
        ‖p.fst‖ ^ 2 + ((∑' i : ℕ, ‖p.snd.fst i‖ ^ 2) + ∑' i : ℕ, ‖p.snd.snd i‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, lp_two_norm_sq_eq_tsum,
        lp_two_norm_sq_eq_tsum]
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [hz.tsum_eq_zero_add, hx.tsum_eq_zero_add]
    have he_eq : (fun k ↦ ‖ballInterleave p.fst p.snd.fst p.snd.snd (2 * k + 1)‖ ^ 2) =
        fun k ↦ ‖p.snd.fst (k + 1)‖ ^ 2 := funext fun k ↦ by rw [ballInterleave_even]
    have ho_eq : (fun k ↦ ‖ballInterleave p.fst p.snd.fst p.snd.snd (2 * k + 1 + 1)‖ ^ 2) =
        fun k ↦ ‖p.snd.snd k‖ ^ 2 := funext fun k ↦ by rw [ballInterleave_odd]
    have he : Summable fun k ↦ ‖ballInterleave p.fst p.snd.fst p.snd.snd (2 * k + 1)‖ ^ 2 := by
      rw [he_eq]; exact (summable_nat_add_iff 1).mpr hx
    have ho : Summable fun k ↦
        ‖ballInterleave p.fst p.snd.fst p.snd.snd (2 * k + 1 + 1)‖ ^ 2 := by
      rw [ho_eq]; exact hy
    rw [← tsum_even_add_odd
      (f := fun n ↦ ‖ballInterleave p.fst p.snd.fst p.snd.snd (n + 1)‖ ^ 2) he ho,
      he_eq, ho_eq]
    change ‖p.snd.fst 0‖ ^ 2 + (‖p.fst‖ ^ 2 + _) = _
    ring

/-- On the entire open unit ball of $\mathbb{C}^2$, the characteristic function of
`hilbertBallNonInnerExample` equals `s₁`. -/
theorem hilbertBallCharFun_nonInnerExample {s₁ s₂ : ℂ} (hs : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 < 1) :
    hilbertBallCharFun hilbertBallNonInnerExample s₁ s₂ = s₁ := by
  let g₀ := hilbertBallNonInnerExample
  have ha : hilbertBallA g₀ = 0 := rfl
  have hc0 : hilbertBallC g₀ 0 = 1 := rfl
  have hb1 : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, hilbertBallB₁ g₀ x = x 0 := fun x ↦ by
    rw [hilbertBallB₁_apply]; rfl
  have hb2 : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, hilbertBallB₂ g₀ y = 0 := fun y ↦ by
    rw [hilbertBallB₂_apply]; rfl
  have hd10 : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, hilbertBallD₁ g₀ x 0 = 0 := fun x ↦ by
    rw [hilbertBallD₁_apply]; rfl
  have hd20 : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, hilbertBallD₂ g₀ y 0 = 0 := fun y ↦ by
    rw [hilbertBallD₂_apply]; rfl
  have hunit := isUnit_hilbertBall_denom g₀ hs
  set T := 1 - s₁ • hilbertBallD₁ g₀ - s₂ • hilbertBallD₂ g₀
  set v := Ring.inverse T (hilbertBallC g₀)
  have hTv : T v = hilbertBallC g₀ := by
    change (T * (Ring.inverse T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (hilbertBallC g₀) = hilbertBallC g₀
    rw [Ring.mul_inverse_cancel T hunit]; rfl
  have hv0 : v 0 = 1 := by
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) hTv
    change v 0 - s₁ * hilbertBallD₁ g₀ v 0 - s₂ * hilbertBallD₂ g₀ v 0 = hilbertBallC g₀ 0 at h0
    rw [hd10, hd20, hc0, mul_zero, mul_zero, sub_zero, sub_zero] at h0
    exact h0
  rw [hilbertBallCharFun_def]
  change hilbertBallA g₀ + (s₁ * hilbertBallB₁ g₀ v + s₂ * hilbertBallB₂ g₀ v) = s₁
  rw [ha, hb1, hb2, hv0, mul_one, mul_zero, add_zero, zero_add]

/-- Boundary non-innerness witness: at any boundary point `(s₁, s₂)` with `‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 = 1`
and `s₂ ≠ 0`, the radial limit of `hilbertBallCharFun hilbertBallNonInnerExample` equals `s₁`,
which has modulus strictly less than `1`. -/
theorem hilbertBallNonInnerExample_not_inner {s₁ s₂ : ℂ}
    (hs : ‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 = 1) (hs₂ : s₂ ≠ 0) :
    Tendsto (fun r : ℝ ↦ hilbertBallCharFun hilbertBallNonInnerExample (r • s₁) (r • s₂))
      (𝓝[<] 1) (𝓝 s₁) ∧ ‖s₁‖ < 1 := by
  have hlt : ‖s₁‖ < 1 := by
    have hs₂_pos : 0 < ‖s₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs₂)
    exact (sq_lt_sq₀ (norm_nonneg s₁) zero_le_one).mp (by linarith)
  refine ⟨?_, hlt⟩
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1,
      hilbertBallCharFun hilbertBallNonInnerExample (r • s₁) (r • s₂) = r • s₁ := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    apply hilbertBallCharFun_nonInnerExample
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, mul_pow, mul_pow, ← mul_add, hs, mul_one]
    exact (sq_lt_one_iff₀ hr0.le).mpr hr1
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hcont : Continuous (fun r : ℝ ↦ r • s₁) := continuous_id.smul continuous_const
  simpa only [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

end NonInnerExample
end HilbertBall

end Papers.arxiv_2109_09168
