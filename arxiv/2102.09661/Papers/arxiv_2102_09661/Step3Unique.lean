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
public import Papers.arxiv_2102_09661.Step3to5

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniqueness of Step 3 (Second Sylvester System) for `arXiv:2102.09661`

This module formalizes the correctness and uniqueness of the second Sylvester system (Step 3)
and its combination with Step 1 for recovering the slices `cpSliceMatrix A B C k_i` from locally
corrupted measurements.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

section AlgebraicIdentities
private lemma sliceIndex_ne_of_ne {b m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    sliceIndex b i.1 ≠ sliceIndex b j.1 :=
  (strictMono_sliceIndex b).injective.ne (Fin.val_ne_of_ne hij)

private lemma transpose_cpSliceMatrix_mul_comm {n r : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    (hA : A.IsOrthonormalCols) (k₁ k₂ : Fin n) :
    (cpSliceMatrix A B C k₁)ᵀ * cpSliceMatrix A B C k₂ =
      (cpSliceMatrix A B C k₂)ᵀ * cpSliceMatrix A B C k₁ := by
  have hAA : Aᵀ * A = 1 := Matrix.isOrthonormalCols_iff.mp hA
  have hform : ∀ l₁ l₂ : Fin n, (cpSliceMatrix A B C l₁)ᵀ * cpSliceMatrix A B C l₂ =
      B * (Matrix.diagonal (C l₁) * Matrix.diagonal (C l₂)) * Bᵀ := fun l₁ l₂ ↦ by
    rw [cpSliceMatrix_def, cpSliceMatrix_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᵀ, hAA, Matrix.one_mul]
  rw [hform k₁ k₂, hform k₂ k₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    show (fun t ↦ C k₁ t * C k₂ t) = (fun t ↦ C k₂ t * C k₁ t) from funext fun t ↦ mul_comm _ _]

private lemma transpose_mul_eq_zero_of_innerRows {n b k₁ k₂ : ℕ} {X₁ X₂ : Matrix (Fin n) (Fin n) ℝ}
    (hX₁ : X₁ ∈ unknownInnerRowsSubmodule n b k₁) (hX₂ : X₂ ∈ unknownInnerRowsSubmodule n b k₂)
    (hdisj : Disjoint (intervalSet n k₁ (2 * b)) (intervalSet n k₂ (2 * b))) : X₁ᵀ * X₂ = 0 := by
  ext r c; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : s ∈ intervalSet n k₁ (2 * b)
  · rw [(mem_unknownInnerRowsSubmodule_iff.mp hX₂).2 s (Finset.disjoint_left.mp hdisj hs) c,
      mul_zero]
  · rw [(mem_unknownInnerRowsSubmodule_iff.mp hX₁).2 s hs r, zero_mul]

private lemma cross_sub_eq_zero_of_innerRows {n b m : ℕ} (I : Finset (Fin m))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    {U V : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ i ∈ I, U i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    (hV : ∀ i ∈ I, V i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) : (U i)ᵀ * V j - (U j)ᵀ * V i = 0 := by
  by_cases hij : i = j
  · subst hij; exact sub_self _
  · rw [transpose_mul_eq_zero_of_innerRows (hU i hi) (hV j hj) (hdisj i hi j hj hij),
      transpose_mul_eq_zero_of_innerRows (hU j hj) (hV i hi) (hdisj j hj i hi (Ne.symm hij)),
      sub_zero]

private lemma secondSylvesterPair_sub_right {n : ℕ} (M₁ M₂ Y₁ Y₂ N₁ N₂ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterPair M₁ M₂ (Y₁ - N₁) (Y₂ - N₂) =
      secondSylvesterPair M₁ M₂ Y₁ Y₂ - secondSylvesterPair M₁ M₂ N₁ N₂ := by
  simp only [secondSylvesterPair_def, Matrix.mul_sub, Matrix.transpose_sub]; abel

private lemma secondSylvesterPair_add_left_eq_of_innerRows {n b m : ℕ} (I : Finset (Fin m))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    {N X T : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ i ∈ I, N i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    (hX : ∀ i ∈ I, X i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) :
    secondSylvesterPair (T i + N i) (T j + N j) (X i) (X j) =
      secondSylvesterPair (T i) (T j) (X i) (X j) := by
  simp only [secondSylvesterPair_def, Matrix.transpose_add, Matrix.add_mul]
  rw [show (T i)ᵀ * X j + (N i)ᵀ * X j - ((T j)ᵀ * X i + (N j)ᵀ * X i) =
      ((T i)ᵀ * X j - (T j)ᵀ * X i) + ((N i)ᵀ * X j - (N j)ᵀ * X i) from by abel,
    cross_sub_eq_zero_of_innerRows I hdisj hN hX hi hj, add_zero]

/-- For corrupted slices `M i = T_i + N i` with `A` having orthonormal columns and `N i`
supported on inner rows whose `2b`-neighborhoods are pairwise disjoint, the second Sylvester
system `secondSylvesterEqsHold I M N` holds. -/
theorem secondSylvesterEqsHold_of_corrupted_inner {n r b m : ℕ}
    {A B C : Matrix (Fin n) (Fin r) ℝ} (hA : A.IsOrthonormalCols) (I : Finset (Fin m))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    (hi_lt : ∀ i ∈ I, sliceIndex b i.1 < n) {N M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ i ∈ I, N i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    (hM : ∀ i (hi : i ∈ I), M i = cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i hi⟩ + N i) :
    secondSylvesterEqsHold I M N := by
  rw [secondSylvesterEqsHold_iff]; intro i hi j hj
  have hTiTj : (M i - N i)ᵀ * (M j - N j) - (M j - N j)ᵀ * (M i - N i) = 0 := by
    rw [hM i hi, hM j hj, add_sub_cancel_right, add_sub_cancel_right,
      transpose_cpSliceMatrix_mul_comm hA ⟨sliceIndex b i.1, hi_lt i hi⟩
        ⟨sliceIndex b j.1, hi_lt j hj⟩, sub_self]
  have hid := secondSylvester_identity (M i) (M j) (N i) (N j)
  rw [hTiTj, cross_sub_eq_zero_of_innerRows I hdisj hN hN hi hj, add_zero] at hid
  exact (sub_eq_zero.mp hid.symm).symm
end AlgebraicIdentities

section SeparationAndSupport
private lemma natDist_sliceIndex_ge_of_disjoint {n b m : ℕ} (hb : 1 ≤ b) {u v : Fin m}
    (huv : u ≠ v) (hv_lt : sliceIndex b v.1 < n) (hu_lt : sliceIndex b u.1 < n)
    (hdisj : Disjoint (intervalSet n (sliceIndex b u.1) (2 * b))
      (intervalSet n (sliceIndex b v.1) (2 * b))) :
    4 * b + 2 ≤ natDist (sliceIndex b u.1) (sliceIndex b v.1) := by
  wlog hlt : u.1 < v.1
  · rw [natDist_comm]; exact this hb huv.symm hu_lt hv_lt hdisj.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne huv.symm))
  by_cases hgap : u.1 + 1 = v.1
  · exfalso
    have hv_eq : sliceIndex b v.1 = sliceIndex b u.1 + (2 * b + 1) := by
      simp only [sliceIndex_def, ← hgap]; ring
    let z : Fin n := ⟨sliceIndex b u.1 + b, by omega⟩
    exact Finset.disjoint_left.mp hdisj
      (show z ∈ intervalSet n (sliceIndex b u.1) (2 * b) by
        rw [mem_intervalSet_iff, natDist_def]; dsimp only [z]; omega)
      (show z ∈ intervalSet n (sliceIndex b v.1) (2 * b) by
        rw [mem_intervalSet_iff, natDist_def, hv_eq]; dsimp only [z]; omega)
  · have hle : sliceIndex b u.1 + (4 * b + 2) ≤ sliceIndex b v.1 := by
      have : u.1 + 2 ≤ v.1 := by omega
      simp only [sliceIndex_def]; nlinarith
    rw [natDist_def]; omega

private lemma card_intervalSet_union_le (n r₀ k b : ℕ) (hr₀ : natDist r₀ k ≤ 2 * b) :
    (intervalSet n r₀ b ∪ intervalSet n k b).card ≤ 4 * b + 1 := by
  have hsub : intervalSet n r₀ b ∪ intervalSet n k b ⊆ intervalSet n (min r₀ k + b) (2 * b) := by
    intro c hc; rw [Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff] at hc
    rw [mem_intervalSet_iff]; rw [natDist_def] at hr₀
    have h1 : natDist r₀ (min r₀ k + b) ≤ b := by rw [natDist_def]; omega
    have h2 : natDist k (min r₀ k + b) ≤ b := by rw [natDist_def]; omega
    exact hc.elim (fun h ↦ (natDist_triangle c.1 r₀ (min r₀ k + b)).trans (by omega))
      (fun h ↦ (natDist_triangle c.1 k (min r₀ k + b)).trans (by omega))
  exact (Finset.card_le_card hsub).trans ((card_intervalSet_le n _ (2 * b)).trans (by omega))

private lemma mem_unknownSliceSupport_of_ne_zero {n b k : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ unknownInnerRowsSubmodule n b k) {r c : Fin n} (hne : X r c ≠ 0) :
    (r, c) ∈ unknownSliceSupport n b k := by
  by_contra hns
  exact hne (mem_unknownMatSubmodule_iff.mp (mem_unknownInnerRowsSubmodule_iff.mp hX).1 r c hns)

private lemma unknownInnerRows_col_eq_zero_of_not_mem_3b {n b k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ unknownInnerRowsSubmodule n b k)
    {c s : Fin n} (hc : c ∉ intervalSet n k (3 * b)) (hs : s ∉ intervalSet n k b) : X s c = 0 := by
  by_contra hne
  have hs2 : s ∈ intervalSet n k (2 * b) := by
    by_contra hs2; exact hne ((mem_unknownInnerRowsSubmodule_iff.mp hX).2 s hs2 c)
  have hsupp := mem_unknownSliceSupport_of_ne_zero hX hne
  simp only [mem_unknownSliceSupport_iff] at hsupp; rw [mem_intervalSet_iff] at hc hs hs2
  rcases hsupp with hsc | hsk | hck
  · have := natDist_triangle c.1 s.1 k; rw [natDist_comm] at hsc; exact hc (by omega)
  · exact hs hsk
  · exact hc (by omega)

private lemma unknownInnerRows_row_outside_b_eq_zero {n b k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ unknownInnerRowsSubmodule n b k)
    {r₀ c : Fin n} (hr₀ : r₀ ∉ intervalSet n k b)
    (hc : c ∉ intervalSet n r₀.1 b ∪ intervalSet n k b) : X r₀ c = 0 := by
  by_contra hne
  have hsupp := mem_unknownSliceSupport_of_ne_zero hX hne
  simp only [mem_unknownSliceSupport_iff] at hsupp
  rw [Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff] at hc
  rw [mem_intervalSet_iff] at hr₀
  rcases hsupp with hrc | hrk | hck
  · exact hc (Or.inl (by rwa [natDist_comm]))
  · exact hr₀ hrk
  · exact hc (Or.inr hck)

private lemma not_mem_three_intervalSets {n b k₁ k₂ k₃ : ℕ} (h12 : 4 * b + 2 ≤ natDist k₁ k₂)
    (h13 : 4 * b + 2 ≤ natDist k₁ k₃) (h23 : 4 * b + 2 ≤ natDist k₂ k₃) (c : Fin n) :
    ¬ (c ∈ intervalSet n k₁ (3 * b) ∧ c ∈ intervalSet n k₂ (3 * b) ∧
        c ∈ intervalSet n k₃ (3 * b)) := by
  simp only [mem_intervalSet_iff, natDist_def] at *; omega

private lemma exists_two_ne_of_three_le_card {m : ℕ} {I : Finset (Fin m)} (hI : 3 ≤ I.card)
    {i : Fin m} (hi : i ∈ I) : ∃ j₁ ∈ I, ∃ j₂ ∈ I, i ≠ j₁ ∧ i ≠ j₂ ∧ j₁ ≠ j₂ := by
  obtain ⟨j₁, hj₁, j₂, hj₂, h12⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem hi]; omega : 1 < (I.erase i).card)
  rw [Finset.mem_erase] at hj₁ hj₂; exact ⟨j₁, hj₁.2, j₂, hj₂.2, hj₁.1.symm, hj₂.1.symm, h12⟩
end SeparationAndSupport

section StepBAndC

private lemma sym_switch_of_fintype {α β : Type*} [Finite α] [Fintype β] {M : Matrix α β ℝ}
    (hM : Function.Injective M.mulVec) {X : Matrix β α ℝ} (hsym : (M * X).IsSymm) :
    ∃ S : Matrix β β ℝ, S.IsSymm ∧ Xᵀ = M * S := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let eα := Fintype.equivFin α; let eβ := Fintype.equivFin β
  let M' := M.submatrix eα.symm eβ.symm; let X' := X.submatrix eβ.symm eα.symm
  have hvec (v : Fin (Fintype.card β) → ℝ) (a : α) : M.mulVec (v ∘ eβ) a = M'.mulVec v (eα a) := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, M', Matrix.submatrix_apply,
      eα.symm_apply_apply]
    exact (Fintype.sum_equiv eβ.symm _ _ fun x ↦ by simp).symm
  have hM' : Function.Injective M'.mulVec := fun v₁ v₂ hv ↦ by
    have hv' := hM (by
      ext a; exact (hvec v₁ a).trans ((congr_fun hv (eα a)).trans (hvec v₂ a).symm))
    ext j; simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congr_fun hv' (eβ.symm j)
  have hsym' : (M' * X').IsSymm := by
    rw [Matrix.submatrix_mul_equiv M X eα.symm eβ.symm eα.symm]; exact hsym.submatrix eα.symm
  obtain ⟨S', hS', hXT'⟩ := (sym_switch_iff hM' X').mp hsym'
  refine ⟨S'.submatrix eβ eβ, hS'.submatrix eβ, ?_⟩
  rw [show M * S'.submatrix eβ eβ = (M' * S').submatrix eα eβ by
    rw [← Matrix.submatrix_mul_equiv M' S' eα eβ eβ]; congr 1; ext a b; simp [M'], ← hXT']
  ext a b; simp [X']

private lemma part1_factor_of_pair {n r : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    (R J K : Finset (Fin n)) (k_i k_j : Fin n) (X_i X_j : Matrix (Fin n) (Fin n) ℝ)
    (hXi : ∀ c ∈ R, ∀ s ∉ J, X_i s c = 0) (hXj : ∀ c ∈ R, ∀ s ∉ K, X_j s c = 0)
    (hinj : Function.Injective (fullRankPart1Mat A B C R J K k_i k_j).mulVec)
    (hp : secondSylvesterPair (cpSliceMatrix A B C k_i) (cpSliceMatrix A B C k_j) X_i X_j = 0) :
    ∃ S : Matrix (↥J ⊕ ↥K) (↥J ⊕ ↥K) ℝ, (Matrix.of (Sum.elim
      (fun (s : ↥J) (c : ↥R) ↦ X_i s.1 c.1) (fun (s : ↥K) (c : ↥R) ↦ X_j s.1 c.1)))ᵀ =
      fullRankPart1Mat A B C R J K k_i k_j * S := by
  let blockX : Matrix (↥J ⊕ ↥K) ↥R ℝ := Matrix.of (Sum.elim
    (fun (s : ↥J) (c : ↥R) ↦ X_i s.1 c.1) (fun (s : ↥K) (c : ↥R) ↦ X_j s.1 c.1))
  have hmul : ∀ r₀ c₀ : ↥R, (fullRankPart1Mat A B C R J K k_i k_j * blockX) r₀ c₀ =
      ((cpSliceMatrix A B C k_j)ᵀ * X_i - (cpSliceMatrix A B C k_i)ᵀ * X_j) r₀.1 c₀.1 := by
    intro r₀ c₀
    have hsum : ∀ (S : Finset (Fin n)) (M X : Matrix (Fin n) (Fin n) ℝ), (∀ s ∉ S, X s c₀.1 = 0) →
        ∑ s : ↥S, M r₀.1 s.1 * X s.1 c₀.1 = (M * X) r₀.1 c₀.1 := fun S M X hX ↦ by
      rw [Finset.sum_coe_sort S (fun s ↦ M r₀.1 s * X s c₀.1), Matrix.mul_apply]
      exact Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ by rw [hX s hs, mul_zero]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [fullRankPart1Mat_apply_inl, fullRankPart1Mat_apply_inr, blockX, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    rw [hsum J _ X_i (hXi c₀.1 c₀.2), hsum K _ X_j (hXj c₀.1 c₀.2), Matrix.sub_apply,
      sub_eq_add_neg]
  rw [secondSylvesterPair_def, sub_eq_zero] at hp
  have hfull : ((cpSliceMatrix A B C k_j)ᵀ * X_i - (cpSliceMatrix A B C k_i)ᵀ * X_j).IsSymm := by
    rw [Matrix.IsSymm, show (cpSliceMatrix A B C k_j)ᵀ * X_i - (cpSliceMatrix A B C k_i)ᵀ * X_j =
      -((cpSliceMatrix A B C k_i)ᵀ * X_j - (cpSliceMatrix A B C k_j)ᵀ * X_i) from by abel,
      Matrix.transpose_neg, ← hp]
  have hsymm : (fullRankPart1Mat A B C R J K k_i k_j * blockX).IsSymm := by
    rw [Matrix.IsSymm]; ext a d
    have hsym := congr_fun (congr_fun hfull.eq a.1) d.1
    simp only [Matrix.transpose_apply] at hsym ⊢; rw [hmul d a, hmul a d, hsym]
  exact ⟨_, (sym_switch_of_fintype hinj hsymm).choose_spec.2⟩

private lemma stepB_kill_middle_rows {n r b m : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    (I : Finset (Fin m)) (hI : 3 ≤ I.card)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    (hi_lt : ∀ i ∈ I, sliceIndex b i.1 < n) (hb : 1 ≤ b)
    (hPart1Jc : ∀ i j : ↥I, i ≠ j → Function.Injective (fullRankPart1Mat A B C
      (Finset.univ \ intervalSet n (sliceIndex b j.1.1) (3 * b))
      (intervalSet n (sliceIndex b i.1.1) (2 * b)) (intervalSet n (sliceIndex b j.1.1) b)
      ⟨sliceIndex b i.1.1, hi_lt i.1 i.2⟩ ⟨sliceIndex b j.1.1, hi_lt j.1 j.2⟩).mulVec)
    (hPart1Z : ∀ (i j : ↥I) (r₀ : Fin n), i ≠ j → r₀ ∈ intervalSet n (sliceIndex b i.1.1) (2 * b) →
      Function.Injective (fullRankPart1Mat A B C (Finset.univ \ (intervalSet n
        (sliceIndex b j.1.1) (3 * b) ∪ intervalSet n r₀.1 b ∪ intervalSet n (sliceIndex b i.1.1) b))
        (intervalSet n (sliceIndex b i.1.1) (2 * b)) (intervalSet n (sliceIndex b j.1.1) b)
        ⟨sliceIndex b i.1.1, hi_lt i.1 i.2⟩ ⟨sliceIndex b j.1.1, hi_lt j.1 j.2⟩).mulVec)
    {X : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i ∈ I, X i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    (hPair : ∀ i (hi : i ∈ I) j (hj : j ∈ I), secondSylvesterPair (cpSliceMatrix A B C
      ⟨sliceIndex b i.1, hi_lt i hi⟩) (cpSliceMatrix A B C ⟨sliceIndex b j.1, hi_lt j hj⟩)
      (X i) (X j) = 0) :
    ∀ i ∈ I, ∀ r₀ ∉ intervalSet n (sliceIndex b i.1) b, ∀ c : Fin n, X i r₀ c = 0 := by
  have hkill_off : ∀ (i j : ↥I), i ≠ j → ∀ r₀ ∈ intervalSet n (sliceIndex b i.1.1) (2 * b),
      r₀ ∉ intervalSet n (sliceIndex b i.1.1) b →
      ∀ c ∉ intervalSet n (sliceIndex b j.1.1) (3 * b), X i.1 r₀ c = 0 := by
    intro i j hij r₀ hr₀_2b hr₀_b c hc_not
    let k_i : Fin n := ⟨sliceIndex b i.1.1, hi_lt i.1 i.2⟩
    let k_j : Fin n := ⟨sliceIndex b j.1.1, hi_lt j.1 j.2⟩
    let Jc := Finset.univ \ intervalSet n (sliceIndex b j.1.1) (3 * b)
    let I_i2 := intervalSet n (sliceIndex b i.1.1) (2 * b)
    let I_jb := intervalSet n (sliceIndex b j.1.1) b
    obtain ⟨S, hXT⟩ := part1_factor_of_pair Jc I_i2 I_jb k_i k_j (X i.1) (X j.1)
      (fun _ _ s hs ↦ (mem_unknownInnerRowsSubmodule_iff.mp (hX i.1 i.2)).2 s hs _)
      (fun c₀ hc₀ s hs ↦ unknownInnerRows_col_eq_zero_of_not_mem_3b
        (hX j.1 j.2) (Finset.mem_sdiff.mp hc₀).2 hs) (hPart1Jc i j hij) (hPair i.1 i.2 j.1 j.2)
    let r₀' : ↥I_i2 := ⟨r₀, hr₀_2b⟩
    let Z := Finset.univ \ (intervalSet n (sliceIndex b j.1.1) (3 * b) ∪
      intervalSet n r₀.1 b ∪ intervalSet n (sliceIndex b i.1.1) b)
    have hcol_zero : (fullRankPart1Mat A B C Z I_i2 I_jb k_i k_j).mulVec
        (fun s ↦ S s (Sum.inl r₀')) = 0 := by
      ext z; have hz := Finset.mem_sdiff.mp z.2
      have hZ_sub : z.1 ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
        hz.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
      have hrow : (fullRankPart1Mat A B C Z I_i2 I_jb k_i k_j).mulVec
          (fun s ↦ S s (Sum.inl r₀')) z =
          (fullRankPart1Mat A B C Jc I_i2 I_jb k_i k_j * S) ⟨z.1, hZ_sub⟩ (Sum.inl r₀') := by
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.mul_apply,
          Fintype.sum_sum_type, fullRankPart1Mat_apply_inl, fullRankPart1Mat_apply_inr]
      rw [Pi.zero_apply, hrow, ← hXT]
      refine unknownInnerRows_row_outside_b_eq_zero (hX i.1 i.2) hr₀_b fun hm ↦
        (Finset.mem_union.mp hm).elim
          (fun h ↦ hz.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          (fun h ↦ hz.2 (Finset.mem_union_right _ h))
    have hS_zero : (fun s ↦ S s (Sum.inl r₀')) = 0 :=
      hPart1Z i j r₀ hij hr₀_2b (by rw [hcol_zero, Matrix.mulVec_zero])
    rw [show X i.1 r₀ c = (fullRankPart1Mat A B C Jc I_i2 I_jb k_i k_j * S)
        ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc_not⟩⟩ (Sum.inl r₀') from by
      simpa using congr_fun (congr_fun hXT ⟨c, _⟩) (Sum.inl r₀'), Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [congr_fun hS_zero s]
  intro i hi r₀ hr₀_b c
  by_cases hr₀_2b : r₀ ∈ intervalSet n (sliceIndex b i.1) (2 * b)
  · by_contra hne
    have hsupp := mem_unknownSliceSupport_of_ne_zero (hX i hi) hne
    simp only [mem_unknownSliceSupport_iff] at hsupp
    have hc_3b : c ∈ intervalSet n (sliceIndex b i.1) (3 * b) := by
      rw [mem_intervalSet_iff] at hr₀_2b hr₀_b ⊢
      rcases hsupp with hrc | hrk | hck
      · have := natDist_triangle c.1 r₀.1 (sliceIndex b i.1); rw [natDist_comm] at hrc; omega
      · exact absurd hrk hr₀_b
      · omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hij₁, hij₂, hj₁₂⟩ := exists_two_ne_of_three_le_card hI hi
    have hnot : ∀ j ∈ I, i ≠ j → c ∈ intervalSet n (sliceIndex b j.1) (3 * b) := fun j hj hij ↦ by
      by_contra hnc; exact hne (hkill_off ⟨i, hi⟩ ⟨j, hj⟩
        (fun h ↦ hij (congrArg Subtype.val h)) r₀ hr₀_2b hr₀_b c hnc)
    have hsep := fun u v hu hv huv ↦
      natDist_sliceIndex_ge_of_disjoint hb huv (hi_lt v hv) (hi_lt u hu) (hdisj u hu v hv huv)
    exact not_mem_three_intervalSets (hsep i j₁ hi hj₁ hij₁) (hsep i j₂ hi hj₂ hij₂)
      (hsep j₁ j₂ hj₁ hj₂ hj₁₂) c ⟨hc_3b, hnot j₁ hj₁ hij₁, hnot j₂ hj₂ hij₂⟩
  · exact (mem_unknownInnerRowsSubmodule_iff.mp (hX i hi)).2 r₀ hr₀_2b c

private lemma stepC_kill_inner_rows {n r b m : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    (I : Finset (Fin m)) (hI : 3 ≤ I.card) (hi_lt : ∀ i ∈ I, sliceIndex b i.1 < n)
    (hPart1Univ : ∀ i j : ↥I, i ≠ j → Function.Injective (fullRankPart1Mat A B C Finset.univ
      (intervalSet n (sliceIndex b j.1.1) b) (intervalSet n (sliceIndex b i.1.1) b)
      ⟨sliceIndex b j.1.1, hi_lt j.1 j.2⟩ ⟨sliceIndex b i.1.1, hi_lt i.1 i.2⟩).mulVec)
    (hPart2 : ∀ i j ℓ : ↥I, i ≠ j → i ≠ ℓ → j ≠ ℓ → Function.Injective (fullRankPart2Mat A B C
      (intervalSet n (sliceIndex b i.1.1) b) (intervalSet n (sliceIndex b j.1.1) b)
      (intervalSet n (sliceIndex b ℓ.1.1) b) ⟨sliceIndex b i.1.1, hi_lt i.1 i.2⟩
      ⟨sliceIndex b j.1.1, hi_lt j.1 j.2⟩ ⟨sliceIndex b ℓ.1.1, hi_lt ℓ.1 ℓ.2⟩).mulVec)
    {X : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hRow : ∀ i ∈ I, ∀ r₀ ∉ intervalSet n (sliceIndex b i.1) b, ∀ c : Fin n, X i r₀ c = 0)
    (hPair : ∀ i (hi : i ∈ I) j (hj : j ∈ I), secondSylvesterPair (cpSliceMatrix A B C
      ⟨sliceIndex b i.1, hi_lt i hi⟩) (cpSliceMatrix A B C ⟨sliceIndex b j.1, hi_lt j hj⟩)
      (X i) (X j) = 0) :
    ∀ i ∈ I, X i = 0 := by
  intro i hi; obtain ⟨j, hj, ℓ, hℓ, hij, hiℓ, hjℓ⟩ := exists_two_ne_of_three_le_card hI hi
  let k_i : Fin n := ⟨sliceIndex b i.1, hi_lt i hi⟩
  let I_b (u : Fin m) := intervalSet n (sliceIndex b u.1) b
  have hfactor : ∀ (u : Fin m) (hu : u ∈ I), i ≠ u →
      ∃ S : Matrix (↥(I_b u) ⊕ ↥(I_b i)) (↥(I_b u) ⊕ ↥(I_b i)) ℝ,
        ∀ (r₀ : Fin n) (s : ↥(I_b i)), ((fullRankPart1Mat A B C Finset.univ (I_b u) (I_b i)
          ⟨sliceIndex b u.1, hi_lt u hu⟩ k_i) * S) ⟨r₀, Finset.mem_univ r₀⟩ (Sum.inr s) =
          X i s.1 r₀ := fun u hu hiu ↦ by
    obtain ⟨S, hXT⟩ := part1_factor_of_pair Finset.univ (I_b u) (I_b i)
      ⟨sliceIndex b u.1, hi_lt u hu⟩ k_i (X u) (X i) (fun c _ s hs ↦ hRow u hu s hs c)
      (fun c _ s hs ↦ hRow i hi s hs c)
      (hPart1Univ ⟨i, hi⟩ ⟨u, hu⟩ (fun h ↦ hiu (congrArg Subtype.val h))) (hPair u hu i hi)
    exact ⟨S, fun r₀ s ↦ by
      simpa using (congr_fun (congr_fun hXT ⟨r₀, Finset.mem_univ r₀⟩) (Sum.inr s)).symm⟩
  obtain ⟨S₁, hS₁⟩ := hfactor j hj hij; obtain ⟨S₂, hS₂⟩ := hfactor ℓ hℓ hiℓ
  let Q₁ := fullRankPart1Mat A B C Finset.univ (I_b j) (I_b i) ⟨sliceIndex b j.1, hi_lt j hj⟩ k_i
  let Q₂ := fullRankPart1Mat A B C Finset.univ (I_b ℓ) (I_b i) ⟨sliceIndex b ℓ.1, hi_lt ℓ hℓ⟩ k_i
  let P₂ := fullRankPart2Mat A B C (I_b i) (I_b j) (I_b ℓ) k_i ⟨sliceIndex b j.1, hi_lt j hj⟩
    ⟨sliceIndex b ℓ.1, hi_lt ℓ hℓ⟩
  ext s_row r₀
  by_cases hs : s_row ∈ I_b i
  · let s : ↥(I_b i) := ⟨s_row, hs⟩
    let v : (↥(I_b j) ⊕ ↥(I_b i)) ⊕ (↥(I_b ℓ) ⊕ ↥(I_b i)) → ℝ :=
      Sum.elim (fun p ↦ S₁ p (Sum.inr s)) (fun p ↦ -S₂ p (Sum.inr s))
    have hv_ker : P₂.mulVec v = 0 := by
      ext x_row; rw [Pi.zero_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type]
      have hl : ∑ p : ↥(I_b j) ⊕ ↥(I_b i), Matrix.row P₂ x_row (.inl p) * v (.inl p) =
          (Q₁ * S₁) ⟨x_row, Finset.mem_univ x_row⟩ (.inr s) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        cases p <;> simp [P₂, Q₁, v]
      have hr : ∑ p : ↥(I_b ℓ) ⊕ ↥(I_b i), Matrix.row P₂ x_row (.inr p) * v (.inr p) =
          -((Q₂ * S₂) ⟨x_row, Finset.mem_univ x_row⟩ (.inr s)) := by
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; cases p <;> simp [P₂, Q₂, v]
      rw [hl, hr, hS₁ x_row s, hS₂ x_row s, add_neg_cancel]
    have hv_zero : v = 0 := hPart2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨ℓ, hℓ⟩ (fun h ↦ hij (congrArg Subtype.val h))
      (fun h ↦ hiℓ (congrArg Subtype.val h)) (fun h ↦ hjℓ (congrArg Subtype.val h))
      (by rw [hv_ker, Matrix.mulVec_zero])
    rw [Matrix.zero_apply, ← hS₁ r₀ s, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun p _ ↦ by
      have hp : S₁ p (Sum.inr s) = 0 := by simpa [v] using congr_fun hv_zero (Sum.inl p)
      rw [hp, mul_zero]
  · rw [Matrix.zero_apply, hRow i hi s_row hs r₀]
end StepBAndC

section MainTheorems
/-- On a generic point of the Stiefel factor set, the second Sylvester system uniquely identifies
zero perturbations in `unknownInnerRowsSubmodule` whenever at least `3` `2b`-disjoint slices are
observed and `16 * b + 4 ≤ n`, `8 * b + 4 ≤ r ≤ n`. -/
theorem isGenericOnStiefel_secondSylvester_injective {n r b m : ℕ} (I : Finset (Fin m))
    (hI : 3 ≤ I.card)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    (hi_lt : ∀ i ∈ I, sliceIndex b i.1 < n)
    (hn : 16 * b + 4 ≤ n) (hr1 : 8 * b + 4 ≤ r) (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      ∀ X : Fin m → Matrix (Fin n) (Fin n) ℝ,
        (∀ i ∈ I, X i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1)) →
        (∀ i (hi : i ∈ I) j (hj : j ∈ I), secondSylvesterPair
          (cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i hi⟩)
          (cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b j.1, hi_lt j hj⟩) (X i) (X j) = 0) →
        ∀ i ∈ I, X i = 0 := by
  let I1 (u : ↥I) := intervalSet n (sliceIndex b u.1.1) b
  let I2 (u : ↥I) := intervalSet n (sliceIndex b u.1.1) (2 * b)
  let I3 (u : ↥I) := intervalSet n (sliceIndex b u.1.1) (3 * b)
  let k (u : ↥I) : Fin n := ⟨sliceIndex b u.1.1, hi_lt u.1 u.2⟩
  let S2 := Finset.univ.filter fun p : ↥I × ↥I ↦ p.1 ≠ p.2
  have hcb (u : ↥I) : (I1 u).card ≤ 2 * b + 1 := card_intervalSet_le n _ b
  have hc2b (u : ↥I) : (I2 u).card ≤ 4 * b + 1 := (card_intervalSet_le n _ _).trans (by omega)
  have hc3b (u : ↥I) : (I3 u).card ≤ 6 * b + 1 := (card_intervalSet_le n _ _).trans (by omega)
  have hdb (u v : ↥I) (huv : u ≠ v) : Disjoint (I1 u) (I1 v) :=
    (hdisj u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h))).mono
      (intervalSet_mono (by omega)) (intervalSet_mono (by omega))
  have hd2b (u v : ↥I) (huv : u ≠ v) : Disjoint (I2 u) (I1 v) :=
    (hdisj u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h))).mono le_rfl (intervalSet_mono (by omega))
  have hne (u v : ↥I) (huv : u ≠ v) : k u ≠ k v :=
    Fin.ne_of_val_ne (sliceIndex_ne_of_ne (fun h ↦ huv (Subtype.ext h)))
  have hPart1Univ := IsGenericOnStiefel.iInter_finset S2
    (P := fun p x ↦ Function.Injective
      (fullRankPart1Mat x.1 x.2.1 x.2.2 Finset.univ (I1 p.2) (I1 p.1) (k p.2) (k p.1)).mulVec)
    fun p hp ↦ by
      have hij := (Finset.mem_filter.mp hp).2; have := hcb p.1; have := hcb p.2
      exact lemma_full_rank_part1 Finset.univ _ _ (hne p.2 p.1 hij.symm) (hdb p.2 p.1 hij.symm)
        (by rw [Finset.card_fin]; omega) (by omega) hr2
  have hPart2 := IsGenericOnStiefel.iInter_finset
    (Finset.univ.filter fun t : ↥I × ↥I × ↥I ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (P := fun t x ↦ Function.Injective (fullRankPart2Mat x.1 x.2.1 x.2.2
      (I1 t.1) (I1 t.2.1) (I1 t.2.2) (k t.1) (k t.2.1) (k t.2.2)).mulVec)
    fun t ht ↦ by
      obtain ⟨hij, hiℓ, hjℓ⟩ := (Finset.mem_filter.mp ht).2
      have := hcb t.1; have := hcb t.2.1; have := hcb t.2.2
      exact lemma_full_rank_part2 _ _ _ (hne t.1 t.2.1 hij) (hne t.1 t.2.2 hiℓ)
        (hne t.2.1 t.2.2 hjℓ) (hdb t.1 t.2.1 hij) (hdb t.1 t.2.2 hiℓ) (hdb t.2.1 t.2.2 hjℓ)
        (by omega) hr2
  have hP12 := (hPart1Univ.and hPart2).mono fun x _ ⟨h1, h2⟩ ↦ And.intro
    (fun u v huv ↦ h1 (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
    (fun u v w huv huw hvw ↦
      h2 (u, v, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, huw, hvw⟩))
  by_cases hb : b = 0
  · subst hb
    refine hP12.mono fun x _ ⟨hP1, hP2⟩ X hX hPair i hi ↦ stepC_kill_inner_rows I hI hi_lt hP1 hP2
      (fun u hu r₀ hr₀ c ↦ (mem_unknownInnerRowsSubmodule_iff.mp (hX u hu)).2 r₀
        (by simpa using hr₀) c) hPair i hi
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
    have hPart1Jc := IsGenericOnStiefel.iInter_finset S2
      (P := fun p x ↦ Function.Injective (fullRankPart1Mat x.1 x.2.1 x.2.2
        (Finset.univ \ I3 p.2) (I2 p.1) (I1 p.2) (k p.1) (k p.2)).mulVec)
      fun p hp ↦ by
        have hij := (Finset.mem_filter.mp hp).2
        have := hc2b p.1; have := hcb p.2; have := hc3b p.2
        exact lemma_full_rank_part1 _ _ _ (hne p.1 p.2 hij) (hd2b p.1 p.2 hij)
          (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega) (by omega) hr2
    have hPart1Z := IsGenericOnStiefel.iInter_finset
      (Finset.univ.filter fun q : (↥I × ↥I) × Fin n ↦ q.1.1 ≠ q.1.2 ∧ q.2 ∈ I2 q.1.1)
      (P := fun q x ↦ Function.Injective (fullRankPart1Mat x.1 x.2.1 x.2.2
        (Finset.univ \ (I3 q.1.2 ∪ intervalSet n q.2.1 b ∪ I1 q.1.1))
        (I2 q.1.1) (I1 q.1.2) (k q.1.1) (k q.1.2)).mulVec)
      fun q hq ↦ by
        obtain ⟨hij, hr₀⟩ := (Finset.mem_filter.mp hq).2
        have := hc2b q.1.1; have := hcb q.1.2; have := hc3b q.1.2
        rw [mem_intervalSet_iff] at hr₀
        have hU : (intervalSet n q.2.1 b ∪ I1 q.1.1).card ≤ 4 * b + 1 :=
          card_intervalSet_union_le n q.2.1 (sliceIndex b q.1.1.1.1) b hr₀
        have hS_card : (I3 q.1.2 ∪ intervalSet n q.2.1 b ∪ I1 q.1.1).card ≤ 10 * b + 2 := by
          rw [Finset.union_assoc]; exact (Finset.card_union_le _ _).trans (by omega)
        exact lemma_full_rank_part1 _ _ _ (hne q.1.1 q.1.2 hij) (hd2b q.1.1 q.1.2 hij)
          (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega) (by omega) hr2
    refine ((hPart1Jc.and hPart1Z).and hP12).mono
      fun x _ ⟨⟨hJc, hZ⟩, ⟨hP1, hP2⟩⟩ X hX hPair i hi ↦
      stepC_kill_inner_rows I hI hi_lt hP1 hP2 (stepB_kill_middle_rows I hI hdisj hi_lt hb1
        (fun u v huv ↦ hJc (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
        (fun u v r₀ huv hr₀ ↦
          hZ ((u, v), r₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hr₀⟩))
        hX hPair) hPair i hi

/-- On a generic point of the Stiefel factor set, any solution `Y` in `unknownInnerRowsSubmodule`
to `secondSylvesterEqsHold I M Y` for corrupted slices `M i = T_i + N i` equals `N`. -/
theorem secondSylvesterEqsHold_unique_innerRows {n r b m : ℕ} (I : Finset (Fin m))
    (hI : 3 ≤ I.card)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    (hi_lt : ∀ i ∈ I, sliceIndex b i.1 < n)
    (hn : 16 * b + 4 ≤ n) (hr1 : 8 * b + 4 ≤ r) (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      ∀ N Y M : Fin m → Matrix (Fin n) (Fin n) ℝ,
        (∀ i ∈ I, N i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1)) →
        (∀ i ∈ I, Y i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1)) →
        (∀ i (hi : i ∈ I),
          M i = cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i hi⟩ + N i) →
        secondSylvesterEqsHold I M Y → ∀ i ∈ I, Y i = N i := by
  refine (isGenericOnStiefel_secondSylvester_injective I hI hdisj hi_lt hn hr1 hr2).mono ?_
  intro x hx_on hinj N Y M hN hY hM hEq i hi
  have hEqN :=
    secondSylvesterEqsHold_of_corrupted_inner (assumpON_iff.mp hx_on).1 I hdisj hi_lt hN hM
  rw [secondSylvesterEqsHold_iff] at hEq hEqN
  let X : Fin m → Matrix (Fin n) (Fin n) ℝ := fun u ↦ Y u - N u
  have hX : ∀ u ∈ I, X u ∈ unknownInnerRowsSubmodule n b (sliceIndex b u.1) :=
    fun u hu ↦ (unknownInnerRowsSubmodule n b (sliceIndex b u.1)).sub_mem (hY u hu) (hN u hu)
  have hPair : ∀ u (hu : u ∈ I) v (hv : v ∈ I), secondSylvesterPair
      (cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b u.1, hi_lt u hu⟩)
      (cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b v.1, hi_lt v hv⟩) (X u) (X v) = 0 := by
    intro u hu v hv
    have hdiff : secondSylvesterPair (M u) (M v) (X u) (X v) = 0 := by
      dsimp [X]; rw [secondSylvesterPair_sub_right, hEq u hu v hv, hEqN u hu v hv, sub_self]
    let T : Fin m → Matrix (Fin n) (Fin n) ℝ := fun w ↦
      if hw : w ∈ I then cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b w.1, hi_lt w hw⟩ else 0
    rw [show M u = T u + N u by simp only [T, hu, ↓reduceDIte, hM u hu],
      show M v = T v + N v by simp only [T, hv, ↓reduceDIte, hM v hv],
      secondSylvesterPair_add_left_eq_of_innerRows I hdisj hN hX hu hv] at hdiff
    simpa only [T, hu, hv, ↓reduceDIte] using hdiff
  exact sub_eq_zero.mp (hinj X hX hPair i hi)

/-- Combined Step 1 and Step 3 slice recovery on a generic point of the Stiefel factor set:
removing the Step 1 outer-rows estimate `Y_out` and the Step 3 inner-rows estimate `Y_in`
recovers the exact CP slice `cpSliceMatrix A B C k_i` for every `i ∈ I`. -/
theorem step1_step3_recover_slices {n r b m : ℕ} (I : Finset (Fin m)) (hI : 3 ≤ I.card)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
      (intervalSet n (sliceIndex b j.1) (2 * b)))
    (hi_lt : ∀ i ∈ I, sliceIndex b i.1 < n)
    (hn : 16 * b + 4 ≤ n) (hr1 : 8 * b + 4 ≤ r) (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      ∀ X M_raw Y_out Y_in : Fin m → Matrix (Fin n) (Fin n) ℝ,
        (∀ i ∈ I, X i ∈ unknownMatSubmodule n b (sliceIndex b i.1)) →
        (∀ i (hi : i ∈ I),
          M_raw i = cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i hi⟩ + X i) →
        (∀ i ∈ I, Y_out i = outerRowsPart n (sliceIndex b i.1) b (X i)) →
        (∀ i ∈ I, Y_in i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1)) →
        secondSylvesterEqsHold I (fun i ↦ M_raw i - Y_out i) Y_in →
        ∀ i (hi : i ∈ I),
          M_raw i - Y_out i - Y_in i =
            cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i hi⟩ := by
  refine (secondSylvesterEqsHold_unique_innerRows I hI hdisj hi_lt hn hr1 hr2).mono ?_
  intro x _ huniq X M_raw Y_out Y_in hX hM_raw hY_out hY_in hEq i hi
  let N : Fin m → Matrix (Fin n) (Fin n) ℝ := fun u ↦ innerRowsPart n (sliceIndex b u.1) b (X u)
  have hN : ∀ u ∈ I, N u ∈ unknownInnerRowsSubmodule n b (sliceIndex b u.1) :=
    fun u hu ↦ innerRowsPart_mem_unknownInnerRowsSubmodule (hX u hu)
  have hM : ∀ u (hu : u ∈ I), M_raw u - Y_out u =
      cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b u.1, hi_lt u hu⟩ + N u := fun u hu ↦ by
    rw [hM_raw u hu, hY_out u hu, add_sub_assoc,
      sub_eq_of_eq_add (innerRowsPart_add_outerRowsPart n (sliceIndex b u.1) b (X u)).symm]
  rw [hM i hi, huniq N Y_in (fun u ↦ M_raw u - Y_out u) hN hY_in hM hEq i hi, add_sub_cancel_right]
end MainTheorems

end Papers.arxiv_2102_09661
