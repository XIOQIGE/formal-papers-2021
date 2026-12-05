module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehoan Kim, Jaeyong Lee, "Identifiability
   of Covariance Kernels in the Gaussian Process Regression Model", arXiv:2108.04715,
   https://arxiv.org/abs/2108.04715, DOI: https://doi.org/10.7465/jkdi.2021.32.6.1373. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2108_04715.Kernels

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Papers.arxiv_2108_04715.CalculusAux

/-!
# Identifiability of the 2-RBF Mixed Kernel GPR Model

This module formalizes the linear-independence rank lemmas and parameter identifiability results
for the two-component radial basis function (2-RBF) mixed kernel Gaussian process regression model
of Kim and Lee (`arXiv:2108.04715`) under standard Lean axioms.

## Main declarations

* `fourRBFVec`, `fourRBFVec_def`, `fourRBFVec_apply`: evaluation vector of four RBF exponentials
  at a given distance.
* `exists_three_pos_distances_of_card_ge_four`: extraction of three strictly increasing positive
  pairwise distances when the distance set has cardinality at least four.
* `linearIndependent_fourRBFVec`: linear independence of four RBF evaluation vectors at
  `0 < a₁ < a₂ < a₃` for mutually distinct positive lengthscales.
* `threeRBFVec`, `threeRBFVec_def`, `threeRBFVec_apply`, `linearIndependent_threeRBFVec`:
  linear independence of three RBF evaluation vectors at distinct positive distances for distinct
  positive lengthscales.
* `identifiable_twoRBF`, `identifiable_twoRBF_euclidean`, `identifiable_twoRBF_gaussianProcessLaw`:
  identifiability of `((σ₁, l₁), (σ₂, l₂))` with `l₁ < l₂` from summed RBF Gram matrices and
  canonical Gaussian process laws whenever `4 ≤ (distanceFinset x).card`.
-/

@[expose] public section

namespace Papers.arxiv_2108_04715

open Matrix

/-! ### Helper Lemmas on Matrix Rows and Exponentials -/

section Helpers

private lemma linearIndependent_rows_of_det_ne_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hdet : M.det ≠ 0) : LinearIndependent ℝ (fun i : Fin m ↦ M i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hg_ne
  have hg_fun : g ≠ 0 := fun h ↦ hg_ne (fun i ↦ congr_fun h i)
  have hmul : Mᵀ.mulVec g = 0 := by
    ext j
    have hj := congr_fun hg j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hj
  have hdetT : Mᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, hg_fun, hmul⟩
  rw [Matrix.det_transpose] at hdetT
  exact hdet hdetT

private lemma eq_zero_of_linearIndependent_rows {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hli : LinearIndependent ℝ (fun i : Fin m ↦ M i)) {c : Fin m → ℝ}
    (hmul : M.mulVec c = 0) : c = 0 := by
  by_contra hc_ne
  have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hmul⟩
  have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨g, hg_ne, hmulT⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  apply hg_ne
  rw [Fintype.linearIndependent_iff] at hli
  ext i
  refine hli g ?_ i
  ext j
  have hj := congr_fun hmulT j
  simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hj

private lemma det_submatrix_perm_ne_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (σ τ : Equiv.Perm (Fin m)) (hdet : (M.submatrix σ τ).det ≠ 0) : M.det ≠ 0 := by
  intro hM
  apply hdet
  have h1 : (M.submatrix σ τ).det = (Equiv.Perm.sign σ : ℝ) * (M.submatrix id τ).det := by
    simpa [Matrix.submatrix_submatrix] using Matrix.det_permute σ (M.submatrix id τ)
  have h2 : (M.submatrix id τ).det = (Equiv.Perm.sign τ : ℝ) * M.det := by
    rw [← Matrix.det_transpose (M.submatrix id τ)]
    have ht : (M.submatrix id τ)ᵀ = Mᵀ.submatrix τ id := rfl
    rw [ht, Matrix.det_permute τ Mᵀ, Matrix.det_transpose]
  rw [h1, h2, hM, mul_zero, mul_zero]

private lemma exp_neg_sq_div_rpow (a₁ l x : ℝ) (ha₁ : a₁ ≠ 0) :
    (Real.exp (-a₁ ^ 2 / l ^ 2)) ^ ((x / a₁) ^ 2) = Real.exp (-x ^ 2 / l ^ 2) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp [ha₁]

private lemma exp_neg_sq_div_strictMonoOn (a₁ : ℝ) (ha₁ : 0 < a₁) :
    StrictMonoOn (fun l ↦ Real.exp (-a₁ ^ 2 / l ^ 2)) (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  rw [Set.mem_Ioi] at hl₁ hl₂
  apply Real.exp_lt_exp.mpr
  have hsq : l₁ ^ 2 < l₂ ^ 2 := by nlinarith
  have hinv : 1 / l₂ ^ 2 < 1 / l₁ ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_pos hl₁) hsq
  have ha₁_sq : 0 < a₁ ^ 2 := sq_pos_of_pos ha₁
  nlinarith [show -a₁ ^ 2 / l₁ ^ 2 = -(a₁ ^ 2) * (1 / l₁ ^ 2) by ring,
    show -a₁ ^ 2 / l₂ ^ 2 = -(a₁ ^ 2) * (1 / l₂ ^ 2) by ring]

private lemma det_four_by_four_ones_eq_three_by_three
    (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ) :
    (Matrix.of ![![1, 1, 1, 1], ![1, x₁, x₂, x₃], ![1, y₁, y₂, y₃], ![1, z₁, z₂, z₃]] :
      Matrix (Fin 4) (Fin 4) ℝ).det =
    (Matrix.of ![![x₁ - 1, y₁ - 1, z₁ - 1], ![x₂ - 1, y₂ - 1, z₂ - 1],
      ![x₃ - 1, y₃ - 1, z₃ - 1]] : Matrix (Fin 3) (Fin 3) ℝ).det := by
  have sa3 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have sa12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have sa21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have sa22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have sa31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have sa32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    sa3, sa12, sa21, sa22, sa31, sa32]
  ring

private lemma det_three_by_three_ones_eq_two_by_two (u₁ u₂ v₁ v₂ : ℝ) :
    (Matrix.of ![![1, 1, 1], ![1, u₁, v₁], ![1, u₂, v₂]] : Matrix (Fin 3) (Fin 3) ℝ).det =
    (Matrix.of ![![u₁ - 1, u₂ - 1], ![v₁ - 1, v₂ - 1]] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two]
  ring

end Helpers

/-! ### Four-Vector Rank Lemma and Positive Distance Extraction -/

section FourRBF

/-- Evaluation vector of four RBF exponentials at distance $x$ with lengthscales
$l_0, l_1, l_2, l_3$. -/
noncomputable def fourRBFVec (l₀ l₁ l₂ l₃ x : ℝ) : Fin 4 → ℝ :=
  ![Real.exp (-x ^ 2 / l₀ ^ 2), Real.exp (-x ^ 2 / l₁ ^ 2),
    Real.exp (-x ^ 2 / l₂ ^ 2), Real.exp (-x ^ 2 / l₃ ^ 2)]

/-- Definitional formula for `fourRBFVec`. -/
theorem fourRBFVec_def (l₀ l₁ l₂ l₃ x : ℝ) :
    fourRBFVec l₀ l₁ l₂ l₃ x =
      ![Real.exp (-x ^ 2 / l₀ ^ 2), Real.exp (-x ^ 2 / l₁ ^ 2),
        Real.exp (-x ^ 2 / l₂ ^ 2), Real.exp (-x ^ 2 / l₃ ^ 2)] := rfl

/-- Componentwise evaluation of `fourRBFVec`. -/
@[simp, grind =]
theorem fourRBFVec_apply (l₀ l₁ l₂ l₃ x : ℝ) (j : Fin 4) :
    fourRBFVec l₀ l₁ l₂ l₃ x j = Real.exp (-x ^ 2 / ![l₀, l₁, l₂, l₃] j ^ 2) := by
  fin_cases j <;> rfl

/-- If the pairwise distance set of $x : \mathrm{Fin}\,n \to E$ has cardinality at least $4$,
then there exist three strictly increasing positive distances $0 < a_1 < a_2 < a_3$ in
`distanceSet x`. -/
theorem exists_three_pos_distances_of_card_ge_four {E : Type*} [SeminormedAddCommGroup E]
    {n : ℕ} {x : Fin n → E} (hcard : 4 ≤ (distanceFinset x).card) :
    ∃ a₁ a₂ a₃ : ℝ, 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧
      a₁ ∈ distanceSet x ∧ a₂ ∈ distanceSet x ∧ a₃ ∈ distanceSet x := by
  classical
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have hempty : distanceFinset x = ∅ := by
      ext d
      simp only [Finset.notMem_empty, iff_false]
      rw [mem_distanceFinset]
      rintro ⟨i, _, _⟩
      exact Fin.elim0 i
    rw [hempty, Finset.card_empty] at hcard
    omega
  have h0_mem : (0 : ℝ) ∈ distanceFinset x := by
    rw [mem_distanceFinset, ← mem_distanceSet]
    exact zero_mem_distanceSet hn x
  let S : Finset ℝ := (distanceFinset x).erase 0
  have hS_card : 3 ≤ S.card := by
    have := Finset.card_erase_of_mem h0_mem
    dsimp [S]
    omega
  have hS_pos : ∀ d ∈ S, 0 < d := by
    intro d hd
    have hne : d ≠ 0 := Finset.ne_of_mem_erase hd
    have hmem : d ∈ distanceSet x := by
      rw [mem_distanceSet, ← mem_distanceFinset]
      exact Finset.erase_subset 0 (distanceFinset x) hd
    exact lt_of_le_of_ne (nonneg_of_mem_distanceSet hmem) hne.symm
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₁, ha₁_mem, ha₁_min⟩ := Finset.exists_min_image S id hS_ne
  let S₁ : Finset ℝ := S.erase a₁
  have hS₁_card : 2 ≤ S₁.card := by
    have := Finset.card_erase_of_mem ha₁_mem
    dsimp [S₁]
    omega
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₂, ha₂_mem, ha₂_min⟩ := Finset.exists_min_image S₁ id hS₁_ne
  let S₂ : Finset ℝ := S₁.erase a₂
  have hS₂_card : 1 ≤ S₂.card := by
    have := Finset.card_erase_of_mem ha₂_mem
    dsimp [S₂]
    omega
  obtain ⟨a₃, ha₃_mem⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
  have ha₂_S : a₂ ∈ S := Finset.erase_subset a₁ S ha₂_mem
  have ha₃_S₁ : a₃ ∈ S₁ := Finset.erase_subset a₂ S₁ ha₃_mem
  have ha₃_S : a₃ ∈ S := Finset.erase_subset a₁ S ha₃_S₁
  have ha₁₂ : a₁ < a₂ :=
    lt_of_le_of_ne (ha₁_min a₂ ha₂_S) (Finset.ne_of_mem_erase ha₂_mem).symm
  have ha₂₃ : a₂ < a₃ :=
    lt_of_le_of_ne (ha₂_min a₃ ha₃_S₁) (Finset.ne_of_mem_erase ha₃_mem).symm
  have hmem_of_S : ∀ d ∈ S, d ∈ distanceSet x := by
    intro d hd
    rw [mem_distanceSet, ← mem_distanceFinset]
    exact Finset.erase_subset 0 (distanceFinset x) hd
  exact ⟨a₁, a₂, a₃, hS_pos a₁ ha₁_mem, ha₁₂, ha₂₃,
    hmem_of_S a₁ ha₁_mem, hmem_of_S a₂ ha₂_S, hmem_of_S a₃ ha₃_S⟩

private lemma det_fourRBF_ne_zero_of_min {l₀ l₁ l₂ l₃ a₁ a₂ a₃ : ℝ}
    (hl₀ : 0 < l₀) (hl₀₁ : l₀ < l₁) (hl₀₂ : l₀ < l₂) (hl₀₃ : l₀ < l₃)
    (hl₁₂ : l₁ ≠ l₂) (hl₂₃ : l₂ ≠ l₃) (hl₃₁ : l₃ ≠ l₁)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) :
    (Matrix.of fun i : Fin 4 ↦ fourRBFVec l₀ l₁ l₂ l₃ (![0, a₁, a₂, a₃] i)).det ≠ 0 := by
  have hl₁ : 0 < l₁ := hl₀.trans hl₀₁
  have hl₂ : 0 < l₂ := hl₀.trans hl₀₂
  have hl₃ : 0 < l₃ := hl₀.trans hl₀₃
  let a : ℝ := (a₂ / a₁) ^ 2
  let b : ℝ := (a₃ / a₁) ^ 2
  have ha_gt : 1 < a := by
    have h1 : 1 < a₂ / a₁ := (one_lt_div ha₁).mpr ha₁₂
    dsimp [a]
    nlinarith
  have hab : a < b := by
    have h1 : 0 < a₂ / a₁ := div_pos (ha₁.trans ha₁₂) ha₁
    have h2 : a₂ / a₁ < a₃ / a₁ := div_lt_div_of_pos_right ha₂₃ ha₁
    dsimp [a, b]
    nlinarith
  let α : ℝ := Real.exp (-a₁ ^ 2 / l₀ ^ 2)
  let β : ℝ := Real.exp (-a₁ ^ 2 / l₁ ^ 2)
  let γ : ℝ := Real.exp (-a₁ ^ 2 / l₂ ^ 2)
  let δ : ℝ := Real.exp (-a₁ ^ 2 / l₃ ^ 2)
  have hα_pos : 0 < α := Real.exp_pos _
  have hβ_pos : 0 < β := Real.exp_pos _
  have hγ_pos : 0 < γ := Real.exp_pos _
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hexp_mono := exp_neg_sq_div_strictMonoOn a₁ ha₁
  have hαβ : α < β := hexp_mono hl₀ hl₁ hl₀₁
  have hαγ : α < γ := hexp_mono hl₀ hl₂ hl₀₂
  have hαδ : α < δ := hexp_mono hl₀ hl₃ hl₀₃
  have hβγ : β ≠ γ := (hexp_mono.injOn).ne hl₁ hl₂ hl₁₂
  have hγδ : γ ≠ δ := (hexp_mono.injOn).ne hl₂ hl₃ hl₂₃
  have hδβ : δ ≠ β := (hexp_mono.injOn).ne hl₃ hl₁ hl₃₁
  let ζ₁ : ℝ := β / α
  let ζ₂ : ℝ := γ / α
  let ζ₃ : ℝ := δ / α
  have hζ₁ : 1 < ζ₁ := (one_lt_div hα_pos).mpr hαβ
  have hζ₂ : 1 < ζ₂ := (one_lt_div hα_pos).mpr hαγ
  have hζ₃ : 1 < ζ₃ := (one_lt_div hα_pos).mpr hαδ
  have hζ₁₂ : ζ₁ ≠ ζ₂ := fun h ↦ hβγ (by
    dsimp [ζ₁, ζ₂] at h
    rw [← div_mul_cancel₀ β hα_pos.ne', h, div_mul_cancel₀ γ hα_pos.ne'])
  have hζ₂₃ : ζ₂ ≠ ζ₃ := fun h ↦ hγδ (by
    dsimp [ζ₂, ζ₃] at h
    rw [← div_mul_cancel₀ γ hα_pos.ne', h, div_mul_cancel₀ δ hα_pos.ne'])
  have hζ₃₁ : ζ₃ ≠ ζ₁ := fun h ↦ hδβ (by
    dsimp [ζ₃, ζ₁] at h
    rw [← div_mul_cancel₀ δ hα_pos.ne', h, div_mul_cancel₀ β hα_pos.ne'])
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, α, α ^ a, α ^ b]
  let A₁ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 1, 1, 1], ![1, ζ₁, ζ₂, ζ₃],
      ![1, ζ₁ ^ a, ζ₂ ^ a, ζ₃ ^ a], ![1, ζ₁ ^ b, ζ₂ ^ b, ζ₃ ^ b]]
  have hmul : (Matrix.of fun i : Fin 4 ↦ fourRBFVec l₀ l₁ l₂ l₃ (![0, a₁, a₂, a₃] i)) =
      D * A₁ := by
    have hrpow_mul : ∀ {t p : ℝ}, 0 < t → α ^ p * (t / α) ^ p = t ^ p := by
      intro t p ht
      rw [← Real.mul_rpow hα_pos.le (div_pos ht hα_pos).le, mul_div_cancel₀ _ hα_pos.ne']
    have hrow2 : ∀ l : ℝ, Real.exp (-a₂ ^ 2 / l ^ 2) = Real.exp (-a₁ ^ 2 / l ^ 2) ^ a :=
      fun l ↦ (exp_neg_sq_div_rpow a₁ l a₂ ha₁.ne').symm
    have hrow3 : ∀ l : ℝ, Real.exp (-a₃ ^ 2 / l ^ 2) = Real.exp (-a₁ ^ 2 / l ^ 2) ^ b :=
      fun l ↦ (exp_neg_sq_div_rpow a₁ l a₃ ha₁.ne').symm
    ext i j
    fin_cases i
    · fin_cases j <;> simp [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply]
    · fin_cases j
      · simp [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, α]
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, β, ζ₁] using
          (mul_div_cancel₀ β hα_pos.ne').symm
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, γ, ζ₂] using
          (mul_div_cancel₀ γ hα_pos.ne').symm
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, δ, ζ₃] using
          (mul_div_cancel₀ δ hα_pos.ne').symm
    · fin_cases j
      · simp [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow2, α]
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow2, β, ζ₁] using
          (hrpow_mul hβ_pos).symm
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow2, γ, ζ₂] using
          (hrpow_mul hγ_pos).symm
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow2, δ, ζ₃] using
          (hrpow_mul hδ_pos).symm
    · fin_cases j
      · simp [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow3, α]
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow3, β, ζ₁] using
          (hrpow_mul hβ_pos).symm
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow3, γ, ζ₂] using
          (hrpow_mul hγ_pos).symm
      · simpa [D, A₁, Matrix.mul_apply, Fin.sum_univ_four, fourRBFVec_apply, hrow3, δ, ζ₃] using
          (hrpow_mul hδ_pos).symm
  have hA₁_det : A₁.det = (rpowDiffMatrix ζ₁ ζ₂ ζ₃ a b).det := by
    have hr := det_four_by_four_ones_eq_three_by_three
      ζ₁ ζ₂ ζ₃ (ζ₁ ^ a) (ζ₂ ^ a) (ζ₃ ^ a) (ζ₁ ^ b) (ζ₂ ^ b) (ζ₃ ^ b)
    have hB : (Matrix.of ![![ζ₁ - 1, ζ₁ ^ a - 1, ζ₁ ^ b - 1],
        ![ζ₂ - 1, ζ₂ ^ a - 1, ζ₂ ^ b - 1],
        ![ζ₃ - 1, ζ₃ ^ a - 1, ζ₃ ^ b - 1]] : Matrix (Fin 3) (Fin 3) ℝ) =
        rpowDiffMatrix ζ₁ ζ₂ ζ₃ a b := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [← hB]
    exact hr
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal, hA₁_det]
  have hD_ne : (∏ i : Fin 4, ![1, α, α ^ a, α ^ b] i) ≠ 0 := by
    rw [Fin.prod_univ_four]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hα_pos.ne')
      (Real.rpow_pos_of_pos hα_pos _).ne') (Real.rpow_pos_of_pos hα_pos _).ne'
  exact mul_ne_zero hD_ne (det_rpowDiffMatrix_ne_zero ha_gt hab hζ₁ hζ₂ hζ₃ hζ₁₂ hζ₂₃ hζ₃₁)

/-- Four RBF evaluation vectors at $0 < a_1 < a_2 < a_3$ with mutually distinct positive
lengthscales $l_0, l_1, l_2, l_3$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_fourRBFVec {l₀ l₁ l₂ l₃ a₁ a₂ a₃ : ℝ}
    (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃)
    (hpair : Pairwise fun i j : Fin 4 ↦ ![l₀, l₁, l₂, l₃] i ≠ ![l₀, l₁, l₂, l₃] j)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ fourRBFVec l₀ l₁ l₂ l₃ (![0, a₁, a₂, a₃] i)) := by
  let l : Fin 4 → ℝ := ![l₀, l₁, l₂, l₃]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) l
    ⟨0, Finset.mem_univ 0⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 j₀
  have hσ_pos : ∀ j : Fin 4, 0 < l (σ j) := by
    intro j
    have : ∀ k : Fin 4, 0 < l k := fun k ↦ by fin_cases k <;> assumption
    exact this (σ j)
  have hσ_lt : ∀ {j : Fin 4}, j ≠ 0 → l (σ 0) < l (σ j) := by
    intro j hj
    have hne_idx : σ j ≠ σ 0 := σ.injective.ne hj
    have hσ0 : σ 0 = j₀ := Equiv.swap_apply_left 0 j₀
    have hne : l j₀ ≠ l (σ j) := hpair (show j₀ ≠ σ j by simpa [hσ0] using hne_idx.symm)
    rw [hσ0]
    exact lt_of_le_of_ne (hj₀ (σ j) (Finset.mem_univ _)) hne
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i : Fin 4 ↦ fourRBFVec l₀ l₁ l₂ l₃ (![0, a₁, a₂, a₃] i)
  have hM_sub : M.submatrix id σ =
      Matrix.of fun i : Fin 4 ↦
        fourRBFVec (l (σ 0)) (l (σ 1)) (l (σ 2)) (l (σ 3)) (![0, a₁, a₂, a₃] i) := by
    ext i j
    fin_cases j <;> simp [M, fourRBFVec_apply, l]
  have hdet_sub : (M.submatrix id σ).det ≠ 0 := by
    rw [hM_sub]
    refine det_fourRBF_ne_zero_of_min (hσ_pos 0)
      (hσ_lt (by decide)) (hσ_lt (by decide)) (hσ_lt (by decide))
      (hpair (σ.injective.ne (by decide)))
      (hpair (σ.injective.ne (by decide)))
      (hpair (σ.injective.ne (by decide)))
      ha₁ ha₁₂ ha₂₃
  exact linearIndependent_rows_of_det_ne_zero
    (det_submatrix_perm_ne_zero (Equiv.refl (Fin 4)) σ hdet_sub)

end FourRBF

/-! ### Three-Vector Rank Lemma -/

section ThreeRBF

/-- Evaluation vector of three RBF exponentials at distance $x$ with lengthscales
$a, b, c$. -/
noncomputable def threeRBFVec (a b c x : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (-x ^ 2 / a ^ 2), Real.exp (-x ^ 2 / b ^ 2), Real.exp (-x ^ 2 / c ^ 2)]

/-- Definitional formula for `threeRBFVec`. -/
theorem threeRBFVec_def (a b c x : ℝ) :
    threeRBFVec a b c x =
      ![Real.exp (-x ^ 2 / a ^ 2), Real.exp (-x ^ 2 / b ^ 2), Real.exp (-x ^ 2 / c ^ 2)] := rfl

/-- Componentwise evaluation of `threeRBFVec`. -/
@[simp, grind =]
theorem threeRBFVec_apply (a b c x : ℝ) (j : Fin 3) :
    threeRBFVec a b c x j = Real.exp (-x ^ 2 / ![a, b, c] j ^ 2) := by
  fin_cases j <;> rfl

private lemma exists_perm_strictMono_three {s : Fin 3 → ℝ}
    (h01 : s 0 ≠ s 1) (h12 : s 1 ≠ s 2) (h20 : s 2 ≠ s 0) :
    ∃ σ : Equiv.Perm (Fin 3), s (σ 0) < s (σ 1) ∧ s (σ 1) < s (σ 2) := by
  let p₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let p₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hp₁0 : p₁ 0 = 2 := by decide
  have hp₁1 : p₁ 1 = 0 := by decide
  have hp₁2 : p₁ 2 = 1 := by decide
  have hp₂0 : p₂ 0 = 1 := by decide
  have hp₂1 : p₂ 1 = 2 := by decide
  have hp₂2 : p₂ 2 = 0 := by decide
  rcases lt_or_gt_of_ne h01 with h01' | h01' <;>
    rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
    rcases lt_or_gt_of_ne h20 with h20' | h20'
  · exact absurd ((h01'.trans h12').trans h20') (lt_irrefl _)
  · exact ⟨1, h01', h12'⟩
  · exact ⟨p₁, by rw [hp₁0, hp₁1]; exact h20', by rw [hp₁1, hp₁2]; exact h01'⟩
  · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
        show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide]
      exact h20'
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
        show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide]
      exact h12'
  · exact ⟨p₂, by rw [hp₂0, hp₂1]; exact h12', by rw [hp₂1, hp₂2]; exact h20'⟩
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide]
      exact h01'
    · rw [show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
        show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
      exact h20'
  · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
    · rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide,
        show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
      exact h12'
    · rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]
      exact h01'
  · exact absurd ((h20'.trans h12').trans h01') (lt_irrefl _)

private lemma det_threeRBF_ne_zero_of_lt {a b c x₁ x₂ x₃ : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b < a)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    (Matrix.of fun i : Fin 3 ↦ threeRBFVec a b c (![x₁, x₂, x₃] i)).det ≠ 0 := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := hb.trans hba
  let A : ℝ := (x₂ / x₁) ^ 2
  let B : ℝ := (x₃ / x₁) ^ 2
  have hA : 1 < A := by
    have h1 : 1 < x₂ / x₁ := (one_lt_div hx₁).mpr hx₁₂
    dsimp [A]
    nlinarith
  have hAB : A < B := by
    have h1 : 0 < x₂ / x₁ := div_pos (hx₁.trans hx₁₂) hx₁
    have h2 : x₂ / x₁ < x₃ / x₁ := div_lt_div_of_pos_right hx₂₃ hx₁
    dsimp [A, B]
    nlinarith
  let α : ℝ := Real.exp (-x₁ ^ 2 / a ^ 2)
  let β : ℝ := Real.exp (-x₁ ^ 2 / b ^ 2)
  let γ : ℝ := Real.exp (-x₁ ^ 2 / c ^ 2)
  have hα_pos : 0 < α := Real.exp_pos _
  have hβ_pos : 0 < β := Real.exp_pos _
  have hγ_pos : 0 < γ := Real.exp_pos _
  have hexp_mono := exp_neg_sq_div_strictMonoOn x₁ hx₁
  have hγβ : γ < β := hexp_mono hc hb hcb
  have hβα : β < α := hexp_mono hb ha hba
  let y₁ : ℝ := β / α
  let y₂ : ℝ := γ / α
  have hy₁0 : 0 < y₁ := div_pos hβ_pos hα_pos
  have hy₁1 : y₁ < 1 := (div_lt_one hα_pos).mpr hβα
  have hy₂0 : 0 < y₂ := div_pos hγ_pos hα_pos
  have hy₂1 : y₂ < 1 := (div_lt_one hα_pos).mpr (hγβ.trans hβα)
  have hy₁₂ : y₁ ≠ y₂ := ((div_lt_div_iff_of_pos_right hα_pos).mpr hγβ).ne'
  let Dₗ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, α ^ (A - 1), α ^ (B - 1)]
  let Dᵣ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![α, β, γ]
  let C₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 1, 1], ![1, y₁ ^ (A - 1), y₂ ^ (A - 1)],
      ![1, y₁ ^ (B - 1), y₂ ^ (B - 1)]]
  have hmul : (Matrix.of fun i : Fin 3 ↦ threeRBFVec a b c (![x₁, x₂, x₃] i)) =
      Dₗ * C₂ * Dᵣ := by
    have hpow_mul : ∀ {t p : ℝ}, 0 < t → α ^ (p - 1) * (t / α) ^ (p - 1) * t = t ^ p := by
      intro t p ht
      rw [← Real.mul_rpow hα_pos.le (div_pos ht hα_pos).le, mul_div_cancel₀ _ hα_pos.ne']
      calc
        t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (p - 1 + 1) := (Real.rpow_add ht _ _).symm
        _ = t ^ p := by ring_nf
    have hpow_self : ∀ p : ℝ, α ^ (p - 1) * α = α ^ p := by
      intro p
      calc
        α ^ (p - 1) * α = α ^ (p - 1) * α ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = α ^ (p - 1 + 1) := (Real.rpow_add hα_pos _ _).symm
        _ = α ^ p := by ring_nf
    have hrow1 : ∀ l : ℝ, Real.exp (-x₂ ^ 2 / l ^ 2) = Real.exp (-x₁ ^ 2 / l ^ 2) ^ A :=
      fun l ↦ (exp_neg_sq_div_rpow x₁ l x₂ hx₁.ne').symm
    have hrow2 : ∀ l : ℝ, Real.exp (-x₃ ^ 2 / l ^ 2) = Real.exp (-x₁ ^ 2 / l ^ 2) ^ B :=
      fun l ↦ (exp_neg_sq_div_rpow x₁ l x₃ hx₁.ne').symm
    ext i j
    fin_cases i
    · fin_cases j <;> simp [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
        α, β, γ]
    · fin_cases j
      · simpa [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
          hrow1, α] using (hpow_self A).symm
      · simpa [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
          hrow1, β, y₁] using (hpow_mul hβ_pos).symm
      · simpa [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
          hrow1, γ, y₂] using (hpow_mul hγ_pos).symm
    · fin_cases j
      · simpa [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
          hrow2, α] using (hpow_self B).symm
      · simpa [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
          hrow2, β, y₁] using (hpow_mul hβ_pos).symm
      · simpa [Dₗ, Dᵣ, C₂, Matrix.mul_apply, Fin.sum_univ_three, threeRBFVec_apply,
          hrow2, γ, y₂] using (hpow_mul hγ_pos).symm
  have hC₂_det : C₂.det = (rpowSubOneMatrix y₁ y₂ A B).det := by
    have hr := det_three_by_three_ones_eq_two_by_two
      (y₁ ^ (A - 1)) (y₁ ^ (B - 1)) (y₂ ^ (A - 1)) (y₂ ^ (B - 1))
    have hR : (Matrix.of ![![y₁ ^ (A - 1) - 1, y₁ ^ (B - 1) - 1],
        ![y₂ ^ (A - 1) - 1, y₂ ^ (B - 1) - 1]] : Matrix (Fin 2) (Fin 2) ℝ) =
        rpowSubOneMatrix y₁ y₂ A B := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [← hR]
    exact hr
  rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hC₂_det]
  have hDₗ_ne : (∏ i : Fin 3, ![1, α ^ (A - 1), α ^ (B - 1)] i) ≠ 0 := by
    rw [Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (Real.rpow_pos_of_pos hα_pos _).ne')
      (Real.rpow_pos_of_pos hα_pos _).ne'
  have hDᵣ_ne : (∏ i : Fin 3, ![α, β, γ] i) ≠ 0 := by
    rw [Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero hα_pos.ne' hβ_pos.ne') hγ_pos.ne'
  exact mul_ne_zero (mul_ne_zero hDₗ_ne (det_rpowSubOneMatrix_ne_zero hy₁0 hy₁1 hy₂0 hy₂1
    hy₁₂ hA hAB)) hDᵣ_ne

/-- Three RBF evaluation vectors at distinct positive distances $x_1, x_2, x_3 > 0$ with
distinct positive lengthscales $a, b, c > 0$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_threeRBFVec {a b c x₁ x₂ x₃ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (hx₁₂ : x₁ ≠ x₂) (hx₂₃ : x₂ ≠ x₃) (hx₃₁ : x₃ ≠ x₁) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ threeRBFVec a b c (![x₁, x₂, x₃] i)) := by
  let x : Fin 3 → ℝ := ![x₁, x₂, x₃]
  let l : Fin 3 → ℝ := ![a, b, c]
  obtain ⟨σ, hσ01, hσ12⟩ := exists_perm_strictMono_three (s := x) hx₁₂ hx₂₃ hx₃₁
  obtain ⟨τ₀, hτ01, hτ12⟩ := exists_perm_strictMono_three (s := l) hab hbc hca
  let τ : Equiv.Perm (Fin 3) := τ₀ * Equiv.swap 0 2
  have hswap0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have hswap1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hswap2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  have hxσ_pos : 0 < x (σ 0) := by
    have : ∀ k : Fin 3, 0 < x k := fun k ↦ by fin_cases k <;> assumption
    exact this (σ 0)
  have hlτ_pos : 0 < l (τ 2) := by
    have : ∀ k : Fin 3, 0 < l k := fun k ↦ by fin_cases k <;> assumption
    exact this (τ 2)
  have hτ21 : l (τ 2) < l (τ 1) := by simpa [τ, hswap2, hswap1] using hτ01
  have hτ10 : l (τ 1) < l (τ 0) := by simpa [τ, hswap1, hswap0] using hτ12
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i : Fin 3 ↦ threeRBFVec a b c (x i)
  have hM_sub : M.submatrix σ τ =
      Matrix.of fun i : Fin 3 ↦
        threeRBFVec (l (τ 0)) (l (τ 1)) (l (τ 2)) (![x (σ 0), x (σ 1), x (σ 2)] i) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, threeRBFVec_apply, x, l]
  have hdet_sub : (M.submatrix σ τ).det ≠ 0 := by
    rw [hM_sub]
    exact det_threeRBF_ne_zero_of_lt hlτ_pos hτ21 hτ10 hxσ_pos hσ01 hσ12
  exact linearIndependent_rows_of_det_ne_zero (det_submatrix_perm_ne_zero σ τ hdet_sub)

end ThreeRBF

/-! ### Main Identifiability Theorem for the 2-RBF Mixed Kernel Model -/

section Identifiability

private lemma rbf_distance_eq_of_gram_eq {E : Type*} [SeminormedAddCommGroup E]
    {n : ℕ} {x : Fin n → E} {σ₁₁ l₁₁ σ₁₂ l₁₂ σ₂₁ l₂₁ σ₂₂ l₂₂ : ℝ}
    (hgram : rbfGramMatrix σ₁₁ l₁₁ x + rbfGramMatrix σ₁₂ l₁₂ x =
      rbfGramMatrix σ₂₁ l₂₁ x + rbfGramMatrix σ₂₂ l₂₂ x)
    {d : ℝ} (hd : d ∈ distanceSet x) :
    σ₁₁ ^ 2 * Real.exp (-d ^ 2 / l₁₁ ^ 2) + σ₁₂ ^ 2 * Real.exp (-d ^ 2 / l₁₂ ^ 2) =
      σ₂₁ ^ 2 * Real.exp (-d ^ 2 / l₂₁ ^ 2) + σ₂₂ ^ 2 * Real.exp (-d ^ 2 / l₂₂ ^ 2) := by
  obtain ⟨i, j, rfl⟩ := hd
  have hij := congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hgram
  simpa [rbfGramMatrix_apply, rbfKernel_apply] using hij

private lemma false_of_three_rbf_sum_eq_zero {p q r : ℝ} (c₀ c₁ c₂ : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃)
    (hsum : ∀ d ∈ ![a₁, a₂, a₃] '' Set.univ,
      c₀ * Real.exp (-d ^ 2 / p ^ 2) + c₁ * Real.exp (-d ^ 2 / q ^ 2) +
        c₂ * Real.exp (-d ^ 2 / r ^ 2) = 0)
    (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) : False := by
  have hx₂ : 0 < a₂ := ha₁.trans ha₁₂
  have hx₃ : 0 < a₃ := hx₂.trans ha₂₃
  have hli := linearIndependent_threeRBFVec hp hq hr hpq hqr hrp
    ha₁ hx₂ hx₃ ha₁₂.ne ha₂₃.ne (ha₁₂.trans ha₂₃).ne'
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i : Fin 3 ↦ threeRBFVec p q r (![a₁, a₂, a₃] i)
  have hmul : M.mulVec ![c₀, c₁, c₂] = 0 := by
    ext i
    have hi := hsum (![a₁, a₂, a₃] i) ⟨i, Set.mem_univ i, rfl⟩
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, threeRBFVec_apply,
      Matrix.of_apply, Pi.zero_apply]
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith
  have hc0 := eq_zero_of_linearIndependent_rows hli hmul
  rcases hne with h | h | h
  · exact h (by simpa using congr_fun hc0 0)
  · exact h (by simpa using congr_fun hc0 1)
  · exact h (by simpa using congr_fun hc0 2)

/-- Identifiability of the 2-RBF mixed kernel parameters `(σ₁, l₁), (σ₂, l₂)` with `l₁ < l₂`
from equality of summed RBF Gram matrices at design points `x : Fin n → E` whose pairwise
distance set has cardinality at least `4`. -/
theorem identifiable_twoRBF {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {x : Fin n → E}
    {σ₁₁ l₁₁ σ₁₂ l₁₂ σ₂₁ l₂₁ σ₂₂ l₂₂ : ℝ}
    (hcard : 4 ≤ (distanceFinset x).card)
    (hσ₁₁ : 0 < σ₁₁) (hl₁₁ : 0 < l₁₁)
    (hσ₁₂ : 0 < σ₁₂) (hl₁₂ : 0 < l₁₂)
    (hσ₂₁ : 0 < σ₂₁) (hl₂₁ : 0 < l₂₁)
    (hσ₂₂ : 0 < σ₂₂) (hl₂₂ : 0 < l₂₂)
    (hord₁ : l₁₁ < l₁₂) (hord₂ : l₂₁ < l₂₂)
    (hgram : rbfGramMatrix σ₁₁ l₁₁ x + rbfGramMatrix σ₁₂ l₁₂ x =
      rbfGramMatrix σ₂₁ l₂₁ x + rbfGramMatrix σ₂₂ l₂₂ x) :
    σ₁₁ = σ₂₁ ∧ l₁₁ = l₂₁ ∧ σ₁₂ = σ₂₂ ∧ l₁₂ = l₂₂ := by
  obtain ⟨a₁, a₂, a₃, ha₁, ha₁₂, ha₂₃, ha₁_mem, ha₂_mem, ha₃_mem⟩ :=
    exists_three_pos_distances_of_card_ge_four hcard
  have hn : 0 < n := by
    obtain ⟨i, _, _⟩ := ha₁_mem
    exact Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ i)
  have h0_mem : (0 : ℝ) ∈ distanceSet x := zero_mem_distanceSet hn x
  have heq_dist : ∀ d ∈ distanceSet x,
      σ₁₁ ^ 2 * Real.exp (-d ^ 2 / l₁₁ ^ 2) + σ₁₂ ^ 2 * Real.exp (-d ^ 2 / l₁₂ ^ 2) =
        σ₂₁ ^ 2 * Real.exp (-d ^ 2 / l₂₁ ^ 2) + σ₂₂ ^ 2 * Real.exp (-d ^ 2 / l₂₂ ^ 2) :=
    fun d hd ↦ rbf_distance_eq_of_gram_eq hgram hd
  have ha_mem : ∀ d ∈ ![a₁, a₂, a₃] '' Set.univ, d ∈ distanceSet x := by
    rintro d ⟨i, _, rfl⟩
    fin_cases i <;> assumption
  have hl_eq : l₁₁ = l₂₁ ∧ l₁₂ = l₂₂ := by
    by_cases h11 : l₁₁ = l₂₁
    · by_cases h12 : l₁₂ = l₂₂
      · exact ⟨h11, h12⟩
      · exfalso
        refine false_of_three_rbf_sum_eq_zero (σ₁₁ ^ 2 - σ₂₁ ^ 2) (σ₁₂ ^ 2) (-σ₂₂ ^ 2)
          hl₁₁ hl₁₂ hl₂₂ hord₁.ne h12 (by rw [h11]; exact hord₂.ne')
          ha₁ ha₁₂ ha₂₃ (fun d hd ↦ ?_) (Or.inr (Or.inl (sq_pos_of_pos hσ₁₂).ne'))
        have h := heq_dist d (ha_mem d hd)
        rw [← h11] at h
        linarith
    · by_cases h12 : l₁₂ = l₂₂
      · exfalso
        refine false_of_three_rbf_sum_eq_zero (σ₁₁ ^ 2) (σ₁₂ ^ 2 - σ₂₂ ^ 2) (-σ₂₁ ^ 2)
          hl₁₁ hl₁₂ hl₂₁ hord₁.ne (by rw [h12]; exact hord₂.ne') (Ne.symm h11)
          ha₁ ha₁₂ ha₂₃ (fun d hd ↦ ?_) (Or.inl (sq_pos_of_pos hσ₁₁).ne')
        have h := heq_dist d (ha_mem d hd)
        rw [← h12] at h
        linarith
      · by_cases h112 : l₁₁ = l₂₂
        · exfalso
          have h121 : l₁₂ ≠ l₂₁ := fun h ↦ by linarith
          refine false_of_three_rbf_sum_eq_zero (σ₁₁ ^ 2 - σ₂₂ ^ 2) (σ₁₂ ^ 2) (-σ₂₁ ^ 2)
            hl₁₁ hl₁₂ hl₂₁ hord₁.ne h121 (by rw [h112]; exact hord₂.ne)
            ha₁ ha₁₂ ha₂₃ (fun d hd ↦ ?_) (Or.inr (Or.inl (sq_pos_of_pos hσ₁₂).ne'))
          have h := heq_dist d (ha_mem d hd)
          rw [← h112] at h
          linarith
        · by_cases h121 : l₁₂ = l₂₁
          · exfalso
            refine false_of_three_rbf_sum_eq_zero (σ₁₁ ^ 2) (σ₁₂ ^ 2 - σ₂₁ ^ 2) (-σ₂₂ ^ 2)
              hl₁₁ hl₁₂ hl₂₂ hord₁.ne (by rw [h121]; exact hord₂.ne) (Ne.symm h112)
              ha₁ ha₁₂ ha₂₃ (fun d hd ↦ ?_) (Or.inl (sq_pos_of_pos hσ₁₁).ne')
            have h := heq_dist d (ha_mem d hd)
            rw [← h121] at h
            linarith
          · exfalso
            have hpair : Pairwise fun i j : Fin 4 ↦
                ![l₁₁, l₁₂, l₂₁, l₂₂] i ≠ ![l₁₁, l₁₂, l₂₁, l₂₂] j := by
              intro i j hij
              fin_cases i <;> fin_cases j
              all_goals
                first
                | exact absurd rfl hij
                | exact hord₁.ne | exact hord₁.ne' | exact hord₂.ne | exact hord₂.ne'
                | exact h11 | exact Ne.symm h11 | exact h12 | exact Ne.symm h12
                | exact h112 | exact Ne.symm h112 | exact h121 | exact Ne.symm h121
            have hli := linearIndependent_fourRBFVec hl₁₁ hl₁₂ hl₂₁ hl₂₂ hpair ha₁ ha₁₂ ha₂₃
            let M : Matrix (Fin 4) (Fin 4) ℝ :=
              Matrix.of fun i : Fin 4 ↦ fourRBFVec l₁₁ l₁₂ l₂₁ l₂₂ (![0, a₁, a₂, a₃] i)
            have hmul : M.mulVec ![σ₁₁ ^ 2, σ₁₂ ^ 2, -σ₂₁ ^ 2, -σ₂₂ ^ 2] = 0 := by
              ext i
              have hd_mem : ![0, a₁, a₂, a₃] i ∈ distanceSet x := by
                fin_cases i <;> assumption
              have hi := heq_dist (![0, a₁, a₂, a₃] i) hd_mem
              simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, fourRBFVec_apply,
                Matrix.of_apply, Pi.zero_apply]
              fin_cases i <;>
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
                linarith
            have hc0 := eq_zero_of_linearIndependent_rows hli hmul
            have h0 : σ₁₁ ^ 2 = 0 := by simpa using congr_fun hc0 0
            exact (sq_pos_of_pos hσ₁₁).ne' h0
  rcases hl_eq with ⟨rfl, rfl⟩
  have h0 : σ₁₁ ^ 2 + σ₁₂ ^ 2 = σ₂₁ ^ 2 + σ₂₂ ^ 2 := by
    simpa using heq_dist 0 h0_mem
  have ha1 : σ₁₁ ^ 2 * Real.exp (-a₁ ^ 2 / l₁₁ ^ 2) + σ₁₂ ^ 2 * Real.exp (-a₁ ^ 2 / l₁₂ ^ 2) =
      σ₂₁ ^ 2 * Real.exp (-a₁ ^ 2 / l₁₁ ^ 2) + σ₂₂ ^ 2 * Real.exp (-a₁ ^ 2 / l₁₂ ^ 2) :=
    heq_dist a₁ ha₁_mem
  have hexp_lt : Real.exp (-a₁ ^ 2 / l₁₁ ^ 2) < Real.exp (-a₁ ^ 2 / l₁₂ ^ 2) :=
    exp_neg_sq_div_strictMonoOn a₁ ha₁ hl₁₁ hl₁₂ hord₁
  have hdiff : (σ₁₁ ^ 2 - σ₂₁ ^ 2) *
      (Real.exp (-a₁ ^ 2 / l₁₁ ^ 2) - Real.exp (-a₁ ^ 2 / l₁₂ ^ 2)) = 0 := by
    linear_combination ha1 - Real.exp (-a₁ ^ 2 / l₁₂ ^ 2) * h0
  have hsq₁ : σ₁₁ ^ 2 = σ₂₁ ^ 2 := by
    have hsub := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hexp_lt.ne)
    linarith
  have hsq₂ : σ₁₂ ^ 2 = σ₂₂ ^ 2 := by linarith
  have hσ₁_eq : σ₁₁ = σ₂₁ := by nlinarith
  have hσ₂_eq : σ₁₂ = σ₂₂ := by nlinarith
  exact ⟨hσ₁_eq, rfl, hσ₂_eq, rfl⟩

/-- Specialization of `identifiable_twoRBF` to design points in $\mathbb{R}^d$, represented as
`EuclideanSpace ℝ (Fin d)`. -/
theorem identifiable_twoRBF_euclidean {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {σ₁₁ l₁₁ σ₁₂ l₁₂ σ₂₁ l₂₁ σ₂₂ l₂₂ : ℝ}
    (hcard : 4 ≤ (distanceFinset x).card)
    (hσ₁₁ : 0 < σ₁₁) (hl₁₁ : 0 < l₁₁)
    (hσ₁₂ : 0 < σ₁₂) (hl₁₂ : 0 < l₁₂)
    (hσ₂₁ : 0 < σ₂₁) (hl₂₁ : 0 < l₂₁)
    (hσ₂₂ : 0 < σ₂₂) (hl₂₂ : 0 < l₂₂)
    (hord₁ : l₁₁ < l₁₂) (hord₂ : l₂₁ < l₂₂)
    (hgram : rbfGramMatrix σ₁₁ l₁₁ x + rbfGramMatrix σ₁₂ l₁₂ x =
      rbfGramMatrix σ₂₁ l₂₁ x + rbfGramMatrix σ₂₂ l₂₂ x) :
    σ₁₁ = σ₂₁ ∧ l₁₁ = l₂₁ ∧ σ₁₂ = σ₂₂ ∧ l₁₂ = l₂₂ :=
  identifiable_twoRBF hcard hσ₁₁ hl₁₁ hσ₁₂ hl₁₂ hσ₂₁ hl₂₁ hσ₂₂ hl₂₂ hord₁ hord₂ hgram

/-- Identifiability of the 2-RBF mixed kernel parameters from equality of the corresponding
centered canonical Gaussian process laws whenever `4 ≤ (distanceFinset x).card`. -/
theorem identifiable_twoRBF_gaussianProcessLaw {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {x : Fin n → E}
    {σ₁₁ l₁₁ σ₁₂ l₁₂ σ₂₁ l₂₁ σ₂₂ l₂₂ : ℝ}
    (hcard : 4 ≤ (distanceFinset x).card)
    (hσ₁₁ : 0 < σ₁₁) (hl₁₁ : 0 < l₁₁)
    (hσ₁₂ : 0 < σ₁₂) (hl₁₂ : 0 < l₁₂)
    (hσ₂₁ : 0 < σ₂₁) (hl₂₁ : 0 < l₂₁)
    (hσ₂₂ : 0 < σ₂₂) (hl₂₂ : 0 < l₂₂)
    (hord₁ : l₁₁ < l₁₂) (hord₂ : l₂₁ < l₂₂)
    (hlaw : ProbabilityTheory.gaussianProcessLaw 0
        (fun u v : E ↦ rbfKernel σ₁₁ l₁₁ u v + rbfKernel σ₁₂ l₁₂ u v)
        (isCovarianceKernel_twoRBF σ₁₁ l₁₁ σ₁₂ l₁₂) =
      ProbabilityTheory.gaussianProcessLaw 0
        (fun u v : E ↦ rbfKernel σ₂₁ l₂₁ u v + rbfKernel σ₂₂ l₂₂ u v)
        (isCovarianceKernel_twoRBF σ₂₁ l₂₁ σ₂₂ l₂₂)) :
    σ₁₁ = σ₂₁ ∧ l₁₁ = l₂₁ ∧ σ₁₂ = σ₂₂ ∧ l₁₂ = l₂₂ :=
  identifiable_twoRBF hcard hσ₁₁ hl₁₁ hσ₁₂ hl₁₂ hσ₂₁ hl₂₁ hσ₂₂ hl₂₂ hord₁ hord₂
    (gramMatrix_eq_of_gaussianProcessLaw_eq_twoRBF hlaw x)

end Identifiability

end Papers.arxiv_2108_04715
