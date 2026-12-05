module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2101_03364.BlockQuotient

/-!
# Boundary Eigenvalues and Simplicity of the Seidel Quotient Spectrum

Spectral analysis of the boundary eigenvalues `-1` and `+1` of `seidelQuotientMatrix s t` (`Q_S`)
and proof that all `2 * k` eigenvalues of `Q_S` are simple, following Section 3.1 (Theorems 3.2,
3.3, and 3.4) of Santanu Mandal and Ranjit Mehatari, *On the Seidel spectrum of threshold graphs*
(`arXiv:2101.03364v1`).

## Main declarations

1. **Boundary eigenvalues `-1` and `+1` of `Q_S`**:
   - `seidelQuotientNegOneEigvec`, `seidelQuotientNegOneEigvec_def`,
     `seidelQuotientNegOneEigvec_apply`, `seidelQuotientNegOneEigvec_ne_zero`,
     `seidelQuotientMatrix_mulVec_negOneEigvec`,
     `finrank_ker_seidelQuotientMatrix_neg_one_of_last_eq_one`,
     `seidelQuotientMatrix_neg_one_simple_of_last_eq_one`,
     `seidelQuotientMatrix_count_roots_neg_one_of_one_lt_last`,
     `seidelQuotientMatrix_not_isRoot_neg_one_of_one_lt_last`, `theorem_3_2_quotient_neg_one`.
   - `seidelQuotientPosOneEigvec`, `seidelQuotientPosOneEigvec_def`,
     `seidelQuotientPosOneEigvec_apply`, `seidelQuotientPosOneEigvec_ne_zero`,
     `seidelQuotientMatrix_mulVec_posOneEigvec`,
     `finrank_ker_seidelQuotientMatrix_pos_one_of_head_eq_one`,
     `seidelQuotientMatrix_pos_one_simple_of_head_eq_one`,
     `seidelQuotientMatrix_count_roots_pos_one_of_one_lt_head`,
     `seidelQuotientMatrix_not_isRoot_pos_one_of_one_lt_head`, `theorem_3_3_quotient_pos_one`.
2. **Simplicity of all eigenvalues of `Q_S`**:
   - `seidelQuotientMatrix_count_roots_le_one`, `theorem_3_4_seidelQuotientMatrix_simple`,
     `card_toFinset_roots_seidelQuotientMatrix`.

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`:
- Section 3.1 (``, lines 356–408): `seidelQuotientNegOneEigvec`,
  `seidelQuotientMatrix_neg_one_simple_of_last_eq_one`,
  `seidelQuotientMatrix_not_isRoot_neg_one_of_one_lt_last`, `theorem_3_2_quotient_neg_one`.
- Section 3.1 (``, lines 412–460): `seidelQuotientPosOneEigvec`,
  `seidelQuotientMatrix_pos_one_simple_of_head_eq_one`,
  `seidelQuotientMatrix_not_isRoot_pos_one_of_one_lt_head`, `theorem_3_3_quotient_pos_one`.
- Section 3.1 (``, lines 470–503):
  `seidelQuotientMatrix_count_roots_le_one`, `theorem_3_4_seidelQuotientMatrix_simple`,
  `card_toFinset_roots_seidelQuotientMatrix`.

## Formalization notes

- Theorems in Section 3.1 use the positive block-run representation
  `0^{s_1} 1^{t_1} ... 0^{s_k} 1^{t_k}` with `1 ≤ k`, `1 ≤ s i`, and `1 ≤ t i`.
- Routine typographical slips inside the source proofs (such as `(b)` and `t_k > 1` on
  lines 454 and 459, and `-x_{2k}` on line 488) do not affect the theorem statements.
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Boundary Eigenvalues `-1` and `+1` of `Q_S` -/

section QuotientBoundaryEigenvalues

private lemma seidelQuotientMatrix_apply_lt {k : ℕ} (s t : Fin k → ℕ) {m n : Fin (2 * k)}
    (hmn : m < n) :
    seidelQuotientMatrix s t m n =
      if Even n.1 then (blockPartSize s t n : ℝ) else -(blockPartSize s t n : ℝ) := by
  rw [seidelQuotientMatrix_apply]; simp [hmn.ne, max_eq_right (le_of_lt (Fin.lt_def.mp hmn))]

private lemma seidelQuotientMatrix_apply_gt {k : ℕ} (s t : Fin k → ℕ) {m n : Fin (2 * k)}
    (hnm : n < m) :
    seidelQuotientMatrix s t m n =
      if Even m.1 then (blockPartSize s t n : ℝ) else -(blockPartSize s t n : ℝ) := by
  rw [seidelQuotientMatrix_apply]; simp [hnm.ne', max_eq_left (le_of_lt (Fin.lt_def.mp hnm))]

private lemma seidelQuotientMatrix_apply_diag {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (m : Fin (2 * k)) :
    seidelQuotientMatrix s t m m =
      if Even m.1 then (blockPartSize s t m : ℝ) - 1 else 1 - (blockPartSize s t m : ℝ) := by
  rw [seidelQuotientMatrix_apply]
  have hm : 1 ≤ blockPartSize s t m := one_le_blockPartSize hs ht m
  by_cases hev : Even m.1 <;> simp [hev, Nat.cast_sub hm]

private lemma seidelQuotientMatrix_row_sub_add_two {k : ℕ} {s t : Fin k → ℕ}
    {X : Fin (2 * k) → ℝ} {lam : ℝ} (hX : seidelQuotientMatrix s t *ᵥ X = lam • X)
    {m : ℕ} (hm : m + 2 < 2 * k) :
    let r₁ : Fin (2 * k) := ⟨m, by omega⟩
    let r₂ : Fin (2 * k) := ⟨m + 1, by omega⟩
    let r₃ : Fin (2 * k) := ⟨m + 2, hm⟩
    (seidelQuotientMatrix s t r₁ r₁ - seidelQuotientMatrix s t r₃ r₁) * X r₁ +
        (seidelQuotientMatrix s t r₁ r₂ - seidelQuotientMatrix s t r₃ r₂) * X r₂ +
        (seidelQuotientMatrix s t r₁ r₃ - seidelQuotientMatrix s t r₃ r₃) * X r₃ =
      lam * (X r₁ - X r₃) := by
  intro r₁ r₂ r₃
  have h12 : r₁ < r₂ := by change m < m + 1; omega
  have h23 : r₂ < r₃ := by change m + 1 < m + 2; omega
  have h13 : r₁ < r₃ := lt_trans h12 h23
  have hev : Even r₁.1 ↔ Even r₃.1 := by dsimp [r₁, r₃]; simp [Nat.even_add]
  have hdiff : ∑ n : Fin (2 * k),
      (seidelQuotientMatrix s t r₁ n - seidelQuotientMatrix s t r₃ n) * X n =
      lam * (X r₁ - X r₃) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    change (seidelQuotientMatrix s t *ᵥ X) r₁ - (seidelQuotientMatrix s t *ᵥ X) r₃ = _
    rw [congrFun hX r₁, congrFun hX r₃]; simp; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₃),
    ← Finset.add_sum_erase (Finset.univ.erase r₃) _
      (Finset.mem_erase.mpr ⟨h23.ne, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase ((Finset.univ.erase r₃).erase r₂) _
      (Finset.mem_erase.mpr ⟨h12.ne, Finset.mem_erase.mpr ⟨h13.ne, Finset.mem_univ _⟩⟩)] at hdiff
  have hzero : ∑ n ∈ ((Finset.univ.erase r₃).erase r₂).erase r₁,
      (seidelQuotientMatrix s t r₁ n - seidelQuotientMatrix s t r₃ n) * X n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hv1 : n.1 ≠ m := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
    have hv2 : n.1 ≠ m + 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
    have hv3 : n.1 ≠ m + 2 := Fin.val_ne_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).2).1
    rcases (by omega : n.1 < m ∨ m + 2 < n.1) with hlt1 | hgt3
    · have hnr₁ : n < r₁ := hlt1
      rw [seidelQuotientMatrix_apply_gt s t hnr₁,
        seidelQuotientMatrix_apply_gt s t (lt_trans hnr₁ h13)]
      by_cases hr1 : Even r₁.1
      · simp [hr1, hev.mp hr1]
      · simp [hr1, mt hev.mpr hr1]
    · have hr₃n : r₃ < n := hgt3
      rw [seidelQuotientMatrix_apply_lt s t (lt_trans h13 hr₃n),
        seidelQuotientMatrix_apply_lt s t hr₃n, sub_self, zero_mul]
  rw [hzero, add_zero] at hdiff; linarith

private lemma seidelQuotientMatrix_row_even_sub_next_even {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {X : Fin (2 * k) → ℝ} {lam : ℝ}
    (hX : seidelQuotientMatrix s t *ᵥ X = lam • X) {p : ℕ} (hp : p + 1 < k) :
    -X ⟨2 * p, by omega⟩ - 2 * (t ⟨p, by omega⟩ : ℝ) * X ⟨2 * p + 1, by omega⟩ +
        X ⟨2 * (p + 1), by omega⟩ =
      lam * (X ⟨2 * p, by omega⟩ - X ⟨2 * (p + 1), by omega⟩) := by
  have hrow := seidelQuotientMatrix_row_sub_add_two hX (m := 2 * p) (by omega)
  dsimp only at hrow
  have h12 : (⟨2 * p, by omega⟩ : Fin (2 * k)) < ⟨2 * p + 1, by omega⟩ := by simp
  have h23 : (⟨2 * p + 1, by omega⟩ : Fin (2 * k)) < ⟨2 * p + 2, by omega⟩ := by simp
  have h13 : (⟨2 * p, by omega⟩ : Fin (2 * k)) < ⟨2 * p + 2, by omega⟩ := by simp
  rw [seidelQuotientMatrix_apply_diag hs ht, seidelQuotientMatrix_apply_gt s t h13,
    seidelQuotientMatrix_apply_lt s t h12, seidelQuotientMatrix_apply_gt s t h23,
    seidelQuotientMatrix_apply_lt s t h13, seidelQuotientMatrix_apply_diag hs ht] at hrow
  simp only [show Even (⟨2 * p, by omega⟩ : Fin (2 * k)).1 from ⟨p, by dsimp; omega⟩,
    Nat.not_even_two_mul_add_one p,
    show Even (⟨2 * p + 2, by omega⟩ : Fin (2 * k)).1 from ⟨p + 1, by dsimp; omega⟩,
    ↓reduceIte, blockPartSize_two_mul_add_one s t ⟨p, by omega⟩] at hrow
  rw [← (Fin.ext (by dsimp; omega) :
    (⟨2 * p + 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (p + 1), by omega⟩)]; linarith

private lemma seidelQuotientMatrix_row_odd_sub_next_odd {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {X : Fin (2 * k) → ℝ} {lam : ℝ}
    (hX : seidelQuotientMatrix s t *ᵥ X = lam • X) {p : ℕ} (hp : p + 1 < k) :
    X ⟨2 * p + 1, by omega⟩ + 2 * (s ⟨p + 1, hp⟩ : ℝ) * X ⟨2 * (p + 1), by omega⟩ -
        X ⟨2 * (p + 1) + 1, by omega⟩ =
      lam * (X ⟨2 * p + 1, by omega⟩ - X ⟨2 * (p + 1) + 1, by omega⟩) := by
  have hrow := seidelQuotientMatrix_row_sub_add_two hX (m := 2 * p + 1) (by omega)
  dsimp only at hrow
  have h12 : (⟨2 * p + 1, by omega⟩ : Fin (2 * k)) < ⟨2 * p + 1 + 1, by omega⟩ := by simp
  have h23 : (⟨2 * p + 1 + 1, by omega⟩ : Fin (2 * k)) < ⟨2 * p + 1 + 2, by omega⟩ := by simp
  have h13 : (⟨2 * p + 1, by omega⟩ : Fin (2 * k)) < ⟨2 * p + 1 + 2, by omega⟩ := by simp
  have hr2 : (⟨2 * p + 1 + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * (p + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hr3 : (⟨2 * p + 1 + 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (p + 1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hb2 : blockPartSize s t ⟨2 * p + 1 + 1, by omega⟩ = s ⟨p + 1, hp⟩ :=
    hr2 ▸ blockPartSize_two_mul s t ⟨p + 1, hp⟩
  have hno3 : ¬ Even (2 * p + 1 + 2) := Nat.not_even_iff_odd.mpr ⟨p + 1, by omega⟩
  rw [seidelQuotientMatrix_apply_diag hs ht, seidelQuotientMatrix_apply_gt s t h13,
    seidelQuotientMatrix_apply_lt s t h12, seidelQuotientMatrix_apply_gt s t h23,
    seidelQuotientMatrix_apply_lt s t h13, seidelQuotientMatrix_apply_diag hs ht] at hrow
  simp only [Nat.not_even_two_mul_add_one p,
    show Even (⟨2 * p + 1 + 1, by omega⟩ : Fin (2 * k)).1 from ⟨p + 1, by dsimp; omega⟩,
    hno3, ↓reduceIte, hb2] at hrow; rw [← hr2, ← hr3]; linarith

private lemma seidelQuotientMatrix_row_pair_sum {k : ℕ} {s t : Fin k → ℕ}
    {X : Fin (2 * k) → ℝ} {lam : ℝ} (hX : seidelQuotientMatrix s t *ᵥ X = lam • X)
    {r₁ r₂ : Fin (2 * k)} (h12 : r₁ < r₂) (c : ℝ) :
    (seidelQuotientMatrix s t r₁ r₁ + c * seidelQuotientMatrix s t r₂ r₁) * X r₁ +
        (seidelQuotientMatrix s t r₁ r₂ + c * seidelQuotientMatrix s t r₂ r₂) * X r₂ +
        ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
          (seidelQuotientMatrix s t r₁ n + c * seidelQuotientMatrix s t r₂ n) * X n =
      lam * (X r₁ + c * X r₂) := by
  have hsum : ∑ n : Fin (2 * k),
      (seidelQuotientMatrix s t r₁ n + c * seidelQuotientMatrix s t r₂ n) * X n =
      lam * (X r₁ + c * X r₂) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (seidelQuotientMatrix s t *ᵥ X) r₁ + c * (seidelQuotientMatrix s t *ᵥ X) r₂ = _
    rw [congrFun hX r₁, congrFun hX r₂]; simp; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₂), ← Finset.add_sum_erase
    (Finset.univ.erase r₂) _ (Finset.mem_erase.mpr ⟨h12.ne, Finset.mem_univ _⟩)] at hsum
  linarith

private lemma seidelQuotientMatrix_row_even_sub_odd_of_prefix_zero {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {X : Fin (2 * k) → ℝ} {lam : ℝ}
    (hX : seidelQuotientMatrix s t *ᵥ X = lam • X) {p : ℕ} (hp : p < k)
    (hpre : ∀ n : Fin (2 * k), n.1 < 2 * p → X n = 0) :
    (2 * (s ⟨p, hp⟩ : ℝ) - 1) * X ⟨2 * p, by omega⟩ - X ⟨2 * p + 1, by omega⟩ =
      lam * (X ⟨2 * p, by omega⟩ - X ⟨2 * p + 1, by omega⟩) := by
  let r₁ : Fin (2 * k) := ⟨2 * p, by omega⟩; let r₂ : Fin (2 * k) := ⟨2 * p + 1, by omega⟩
  have h12 : r₁ < r₂ := by change 2 * p < 2 * p + 1; omega
  have he1 : Even r₁.1 := ⟨p, by dsimp [r₁]; omega⟩
  have hno2 : ¬ Even r₂.1 := Nat.not_even_two_mul_add_one p
  have hb1 : blockPartSize s t r₁ = s ⟨p, hp⟩ := blockPartSize_two_mul s t ⟨p, hp⟩
  have hpair := seidelQuotientMatrix_row_pair_sum hX h12 (-1)
  have hzero : ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
      (seidelQuotientMatrix s t r₁ n + (-1) * seidelQuotientMatrix s t r₂ n) * X n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hv1 : n.1 ≠ 2 * p := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
      have hv2 : n.1 ≠ 2 * p + 1 :=
        Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      rcases (by omega : n.1 < 2 * p ∨ 2 * p + 1 < n.1) with hn_lt | h2n
      · rw [hpre n hn_lt, mul_zero]
      · rw [seidelQuotientMatrix_apply_lt s t (lt_trans h12 (h2n : r₂ < n)),
          seidelQuotientMatrix_apply_lt s t (h2n : r₂ < n)]; ring
  rw [hzero, add_zero, seidelQuotientMatrix_apply_diag hs ht r₁,
    seidelQuotientMatrix_apply_gt s t h12, seidelQuotientMatrix_apply_lt s t h12,
    seidelQuotientMatrix_apply_diag hs ht r₂] at hpair
  simp only [he1, hno2, ↓reduceIte, hb1] at hpair; linarith

private lemma seidelQuotientMatrix_row_even_add_odd_of_suffix_zero {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {X : Fin (2 * k) → ℝ} {lam : ℝ}
    (hX : seidelQuotientMatrix s t *ᵥ X = lam • X) {p : ℕ} (hp : p < k)
    (hpost : ∀ n : Fin (2 * k), 2 * p + 1 < n.1 → X n = 0) :
    -X ⟨2 * p, by omega⟩ + (1 - 2 * (t ⟨p, hp⟩ : ℝ)) * X ⟨2 * p + 1, by omega⟩ =
      lam * (X ⟨2 * p, by omega⟩ + X ⟨2 * p + 1, by omega⟩) := by
  let r₁ : Fin (2 * k) := ⟨2 * p, by omega⟩; let r₂ : Fin (2 * k) := ⟨2 * p + 1, by omega⟩
  have h12 : r₁ < r₂ := by change 2 * p < 2 * p + 1; omega
  have he1 : Even r₁.1 := ⟨p, by dsimp [r₁]; omega⟩
  have hno2 : ¬ Even r₂.1 := Nat.not_even_two_mul_add_one p
  have hb2 : blockPartSize s t r₂ = t ⟨p, hp⟩ := blockPartSize_two_mul_add_one s t ⟨p, hp⟩
  have hpair := seidelQuotientMatrix_row_pair_sum hX h12 1
  have hzero : ∑ n ∈ (Finset.univ.erase r₂).erase r₁,
      (seidelQuotientMatrix s t r₁ n + 1 * seidelQuotientMatrix s t r₂ n) * X n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hv1 : n.1 ≠ 2 * p := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
      have hv2 : n.1 ≠ 2 * p + 1 :=
        Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      rcases (by omega : n.1 < 2 * p ∨ 2 * p + 1 < n.1) with hn_lt | h2n
      · rw [seidelQuotientMatrix_apply_gt s t (hn_lt : n < r₁),
          seidelQuotientMatrix_apply_gt s t (lt_trans (hn_lt : n < r₁) h12)]; simp [he1, hno2]
      · rw [hpost n h2n, mul_zero]
  rw [hzero, add_zero, seidelQuotientMatrix_apply_diag hs ht r₁,
    seidelQuotientMatrix_apply_gt s t h12, seidelQuotientMatrix_apply_lt s t h12,
    seidelQuotientMatrix_apply_diag hs ht r₂] at hpair
  simp only [he1, hno2, ↓reduceIte, hb2] at hpair; linarith

private lemma finrank_ker_eq_one_of_span {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {lam : ℝ} {v : n → ℝ} (hv_ne : v ≠ 0) (hv_eig : A *ᵥ v = lam • v)
    (hspan : ∀ x : n → ℝ, A *ᵥ x = lam • x → ∃ c : ℝ, x = c • v) :
    Module.finrank ℝ (LinearMap.ker (A.mulVecLin - lam • LinearMap.id)) = 1 := by
  have hker : LinearMap.ker (A.mulVecLin - lam • LinearMap.id) = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨c, rfl⟩ := hspan x (sub_eq_zero.mp (LinearMap.mem_ker.mp hx))
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Matrix.mulVecLin_apply, hv_eig, sub_self]
  rw [hker, finrank_span_singleton hv_ne]

private lemma finrank_ker_eq_zero_of_forall_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {lam : ℝ} (hzero : ∀ x : n → ℝ, A *ᵥ x = lam • x → x = 0) :
    Module.finrank ℝ (LinearMap.ker (A.mulVecLin - lam • LinearMap.id)) = 0 := by
  have hker : LinearMap.ker (A.mulVecLin - lam • LinearMap.id) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ hzero x (sub_eq_zero.mp (LinearMap.mem_ker.mp hx))
  rw [hker, finrank_bot]

private lemma ker_neg_one_coords_zero_and_rel {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {X : Fin (2 * k) → ℝ}
    (hX : seidelQuotientMatrix s t *ᵥ X = (-1 : ℝ) • X) :
    (∀ m : Fin (2 * k), m.1 < 2 * k - 2 → X m = 0) ∧
      X ⟨2 * k - 1, by omega⟩ = (s ⟨k - 1, by omega⟩ : ℝ) * X ⟨2 * k - 2, by omega⟩ ∧
      (1 - (t ⟨k - 1, by omega⟩ : ℝ)) * X ⟨2 * k - 1, by omega⟩ = 0 := by
  have hodd_zero : ∀ p : ℕ, ∀ (hp : p < k - 1), X ⟨2 * p + 1, by omega⟩ = 0 := by
    intro p hp
    have hrow := seidelQuotientMatrix_row_even_sub_next_even hs ht hX (by omega : p + 1 < k)
    have ht_pos : (t ⟨p, by omega⟩ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := ht ⟨p, by omega⟩; omega)
    exact (mul_eq_zero.mp (by linarith :
      (t ⟨p, by omega⟩ : ℝ) * X ⟨2 * p + 1, by omega⟩ = 0)).resolve_left ht_pos
  have heven_zero : ∀ p : ℕ, ∀ (hp : p < k - 1), X ⟨2 * p, by omega⟩ = 0 := by
    intro p; induction p using Nat.strongRecOn with
    | ind p ih =>
      intro hp
      have hpre : ∀ n : Fin (2 * k), n.1 < 2 * p → X n = 0 := fun n hn ↦ by
        have hn_lt := n.isLt
        rcases Nat.even_or_odd n.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * q, by omega⟩) ▸ ih q (by omega) (by omega)
        · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * q + 1, by omega⟩) ▸ hodd_zero q (by omega)
      have hrow := seidelQuotientMatrix_row_even_sub_odd_of_prefix_zero hs ht hX (by omega : p < k)
        hpre
      rw [hodd_zero p hp] at hrow
      have hs_pos : (s ⟨p, by omega⟩ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hs ⟨p, by omega⟩; omega)
      exact (mul_eq_zero.mp (by linarith :
        (s ⟨p, by omega⟩ : ℝ) * X ⟨2 * p, by omega⟩ = 0)).resolve_left hs_pos
  have hlt_zero : ∀ m : Fin (2 * k), m.1 < 2 * k - 2 → X m = 0 := fun m hm ↦ by
    have hm_lt := m.isLt
    rcases Nat.even_or_odd m.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact (Fin.ext (by dsimp; omega) : m = ⟨2 * q, by omega⟩) ▸ heven_zero q (by omega)
    · exact (Fin.ext (by dsimp; omega) : m = ⟨2 * q + 1, by omega⟩) ▸ hodd_zero q (by omega)
  let penult : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
  let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hrel1 : X last = (s ⟨k - 1, by omega⟩ : ℝ) * X penult := by
    have hrow := seidelQuotientMatrix_row_even_sub_odd_of_prefix_zero hs ht hX
      (by omega : k - 1 < k) (fun n hn ↦ hlt_zero n (by omega))
    rw [(Fin.ext (by dsimp [penult]; omega) :
        (⟨2 * (k - 1), by omega⟩ : Fin (2 * k)) = penult),
      (Fin.ext (by dsimp [last]; omega) :
        (⟨2 * (k - 1) + 1, by omega⟩ : Fin (2 * k)) = last)] at hrow; linarith
  have hrel2 : (1 - (t ⟨k - 1, by omega⟩ : ℝ)) * X last = 0 := by
    have hrow := congrFun hX last
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at hrow
    have hne_pl : penult ≠ last := Fin.ne_of_val_ne (by dsimp [penult, last]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
      ← Finset.add_sum_erase (Finset.univ.erase last) _
        (Finset.mem_erase.mpr ⟨hne_pl, Finset.mem_univ _⟩)] at hrow
    have hzero : ∑ n ∈ (Finset.univ.erase last).erase penult,
        seidelQuotientMatrix s t last n * X n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hv1 : n.1 ≠ 2 * k - 2 := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
        have hv2 : n.1 ≠ 2 * k - 1 :=
          Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        rw [hlt_zero n (by have := n.isLt; omega), mul_zero]
    have hpl : penult < last := by change penult.1 < last.1; dsimp [penult, last]; omega
    rw [hzero, add_zero, seidelQuotientMatrix_apply_diag hs ht last,
      seidelQuotientMatrix_apply_gt s t hpl] at hrow
    have hnot_ev : ¬ Even last.1 := Nat.not_even_iff_odd.mpr ⟨k - 1, by dsimp [last]; omega⟩
    have hbps : blockPartSize s t penult = s ⟨k - 1, by omega⟩ :=
      (Fin.ext (by dsimp [penult]; omega) :
        penult = ⟨2 * (⟨k - 1, by omega⟩ : Fin k).1, by omega⟩) ▸ blockPartSize_two_mul s t _
    have hbpt : blockPartSize s t last = t ⟨k - 1, by omega⟩ :=
      (Fin.ext (by dsimp [last]; omega) :
        last = ⟨2 * (⟨k - 1, by omega⟩ : Fin k).1 + 1, by omega⟩) ▸
      blockPartSize_two_mul_add_one s t _
    simp only [hnot_ev, ↓reduceIte, hbps, hbpt] at hrow; linarith
  exact ⟨hlt_zero, hrel1, hrel2⟩

private lemma mulVec_of_support_two {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {a b : n} (hab : a ≠ b) (v : n → ℝ)
    (hv : ∀ j, j ≠ a → j ≠ b → v j = 0) (m : n) :
    (A *ᵥ v) m = A m a * v a + A m b * v b := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase (Finset.univ.erase b) _
      (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩)]
  have hzero : ∑ j ∈ (Finset.univ.erase b).erase a, A m j * v j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hv j (Finset.mem_erase.mp hj).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, mul_zero]
  rw [hzero, add_zero]; ring

/-- Explicit eigenvector `[0, ..., 0, 1, s_{k-1}]ᵀ` of `seidelQuotientMatrix s t` for eigenvalue
`-1` when `1 ≤ k` and `t ⟨k - 1, _⟩ = 1`. -/
def seidelQuotientNegOneEigvec {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) : Fin (2 * k) → ℝ :=
  fun m ↦ if m.1 = 2 * k - 2 then 1
    else if m.1 = 2 * k - 1 then (s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) else 0

/-- Definitional unfolding of `seidelQuotientNegOneEigvec`. -/
theorem seidelQuotientNegOneEigvec_def {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) :
    seidelQuotientNegOneEigvec hk s =
      fun m ↦ if m.1 = 2 * k - 2 then 1
        else if m.1 = 2 * k - 1 then (s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) else 0 := by
  delta seidelQuotientNegOneEigvec; rfl

/-- Entrywise formula for `seidelQuotientNegOneEigvec`. -/
@[simp, grind =]
theorem seidelQuotientNegOneEigvec_apply {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ)
    (m : Fin (2 * k)) :
    seidelQuotientNegOneEigvec hk s m =
      if m.1 = 2 * k - 2 then 1
      else if m.1 = 2 * k - 1 then (s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) else 0 := by
  rw [seidelQuotientNegOneEigvec_def]

/-- `seidelQuotientNegOneEigvec hk s` is nonzero whenever `1 ≤ k`. -/
theorem seidelQuotientNegOneEigvec_ne_zero {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ) :
    seidelQuotientNegOneEigvec hk s ≠ 0 := by
  refine Function.ne_iff.mpr ⟨⟨2 * k - 2, by omega⟩, ?_⟩; simp

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `t ⟨k - 1, _⟩ = 1`,
`seidelQuotientNegOneEigvec hk s` is a `-1`-eigenvector of `seidelQuotientMatrix s t`. -/
theorem seidelQuotientMatrix_mulVec_negOneEigvec {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i)
    (htk : t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 1) :
    seidelQuotientMatrix s t *ᵥ seidelQuotientNegOneEigvec hk s =
      (-1 : ℝ) • seidelQuotientNegOneEigvec hk s := by
  let penult : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
  let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hne_pl : penult ≠ last := Fin.ne_of_val_ne (by dsimp [penult, last]; omega)
  have hbps : blockPartSize s t penult = s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
    rw [(Fin.ext (by dsimp [penult]; omega) :
      penult = ⟨2 * (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).1, by omega⟩),
      blockPartSize_two_mul]
  have hbpt : blockPartSize s t last = 1 := by
    rw [(Fin.ext (by dsimp [last]; omega) :
      last = ⟨2 * (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).1 + 1, by omega⟩),
      blockPartSize_two_mul_add_one, htk]
  have hpl_lt : penult < last := by change penult.1 < last.1; dsimp [penult, last]; omega
  have hpen_ev : Even penult.1 := ⟨k - 1, by dsimp [penult]; omega⟩
  have hlast_not_ev : ¬ Even last.1 := Nat.not_even_iff_odd.mpr ⟨k - 1, by dsimp [last]; omega⟩
  have hx_pen : seidelQuotientNegOneEigvec hk s penult = 1 := by simp [penult]
  have hx_last : seidelQuotientNegOneEigvec hk s last =
      (s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) := by
    have hne : (2 * k - 1) ≠ (2 * k - 2) := by omega
    simp [last, hne]
  ext m
  rw [mulVec_of_support_two _ hne_pl _ (fun n h1 h2 ↦ by
    have hv1 : n.1 ≠ 2 * k - 2 := Fin.val_ne_of_ne h1
    have hv2 : n.1 ≠ 2 * k - 1 := Fin.val_ne_of_ne h2
    simp [hv1, hv2]), Pi.smul_apply, smul_eq_mul, hx_pen, hx_last, mul_one]
  rcases lt_trichotomy m penult with hlt | rfl | hgt
  · have hlt2 : m < last := lt_trans hlt hpl_lt
    have hm1 : m.1 ≠ 2 * k - 2 := by have : m.1 < penult.1 := hlt; dsimp [penult] at this; omega
    have hm2 : m.1 ≠ 2 * k - 1 := by have : m.1 < last.1 := hlt2; dsimp [last] at this; omega
    rw [seidelQuotientMatrix_apply_lt s t hlt, seidelQuotientMatrix_apply_lt s t hlt2,
      seidelQuotientNegOneEigvec_apply]; simp [hpen_ev, hlast_not_ev, hbps, hbpt, hm1, hm2]
  · rw [seidelQuotientMatrix_apply_diag hs ht penult, seidelQuotientMatrix_apply_lt s t hpl_lt,
      hx_pen]; simp only [hpen_ev, ↓reduceIte, hlast_not_ev, hbps, hbpt, Nat.cast_one]; ring
  · obtain rfl : m = last := Fin.ext (by
      have := m.isLt; have : penult.1 < m.1 := hgt; dsimp [penult, last] at this ⊢; omega)
    rw [seidelQuotientMatrix_apply_gt s t hpl_lt, seidelQuotientMatrix_apply_diag hs ht last,
      hx_last]; simp [hlast_not_ev, hbps, hbpt]

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `t ⟨k - 1, _⟩ = 1`, the `-1`-eigenspace
of `seidelQuotientMatrix s t` has dimension `1`. -/
theorem finrank_ker_seidelQuotientMatrix_neg_one_of_last_eq_one {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i)
    (htk : t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 1) :
    Module.finrank ℝ
        (LinearMap.ker ((seidelQuotientMatrix s t).mulVecLin - (-1 : ℝ) • LinearMap.id)) =
      1 := by
  refine finrank_ker_eq_one_of_span (seidelQuotientNegOneEigvec_ne_zero hk s)
    (seidelQuotientMatrix_mulVec_negOneEigvec hk hs ht htk) fun X hX ↦ ?_
  obtain ⟨hlt, hrel1, _⟩ := ker_neg_one_coords_zero_and_rel hk hs ht hX
  refine ⟨X ⟨2 * k - 2, by omega⟩, funext fun m ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, seidelQuotientNegOneEigvec_apply]
  split_ifs with h1 h2
  · rw [(Fin.ext h1 : m = ⟨2 * k - 2, by omega⟩), mul_one]
  · rw [(Fin.ext h2 : m = ⟨2 * k - 1, by omega⟩), hrel1, mul_comm]
  · rw [hlt m (by have := m.isLt; omega), mul_zero]

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `t ⟨k - 1, _⟩ = 1`, `-1` is a simple
eigenvalue (root multiplicity `1`) of `seidelQuotientMatrix s t`. -/
theorem seidelQuotientMatrix_neg_one_simple_of_last_eq_one {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i)
    (htk : t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 1) :
    (seidelQuotientMatrix s t).charpoly.roots.count (-1) = 1 := by
  rw [seidelQuotientMatrix_count_roots_eq_finrank_ker hs ht,
    finrank_ker_seidelQuotientMatrix_neg_one_of_last_eq_one hk hs ht htk]

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `1 < t ⟨k - 1, _⟩`, `-1` has root
multiplicity `0` in `(seidelQuotientMatrix s t).charpoly`. -/
theorem seidelQuotientMatrix_count_roots_neg_one_of_one_lt_last {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i)
    (htk : 1 < t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    (seidelQuotientMatrix s t).charpoly.roots.count (-1) = 0 := by
  rw [seidelQuotientMatrix_count_roots_eq_finrank_ker hs ht]
  refine finrank_ker_eq_zero_of_forall_eq_zero fun X hX ↦ funext fun m ↦ ?_
  obtain ⟨hlt, hrel1, hrel2⟩ := ker_neg_one_coords_zero_and_rel hk hs ht hX
  have h1mt : (1 - (t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast htk))
  have hlast0 : X ⟨2 * k - 1, by omega⟩ = 0 := (mul_eq_zero.mp hrel2).resolve_left h1mt
  have hs_pos : (s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := hs ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩; omega)
  have hpen0 : X ⟨2 * k - 2, by omega⟩ = 0 := by
    rw [hlast0] at hrel1; exact (mul_eq_zero.mp hrel1.symm).resolve_left hs_pos
  rcases (by have := m.isLt; omega : m.1 < 2 * k - 2 ∨ m.1 = 2 * k - 2 ∨ m.1 = 2 * k - 1)
      with hm | hm | hm
  · exact hlt m hm
  · exact (Fin.ext hm : m = ⟨2 * k - 2, by omega⟩) ▸ hpen0
  · exact (Fin.ext hm : m = ⟨2 * k - 1, by omega⟩) ▸ hlast0

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `1 < t ⟨k - 1, _⟩`, `-1` is not a root
of `(seidelQuotientMatrix s t).charpoly`. -/
theorem seidelQuotientMatrix_not_isRoot_neg_one_of_one_lt_last {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i)
    (htk : 1 < t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    ¬ (seidelQuotientMatrix s t).charpoly.IsRoot (-1) := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Multiset.count_pos,
    seidelQuotientMatrix_count_roots_neg_one_of_one_lt_last hk hs ht htk]; omega

/-- Theorem 3.2 of Mandal–Mehatari: for a threshold graph `0^{s_1} 1^{t_1} ... 0^{s_k} 1^{t_k}`
with `1 ≤ k`, `∀ i, 1 ≤ s i`, and `∀ i, 1 ≤ t i`, `-1` is a simple eigenvalue of
`seidelQuotientMatrix s t` if `t_{k-1} = 1`, and is not an eigenvalue if `1 < t_{k-1}`. -/
theorem theorem_3_2_quotient_neg_one {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = 1 →
        (seidelQuotientMatrix s t).charpoly.roots.count (-1) = 1) ∧
      (1 < t ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ →
        ¬ (seidelQuotientMatrix s t).charpoly.IsRoot (-1)) :=
  ⟨seidelQuotientMatrix_neg_one_simple_of_last_eq_one hk hs ht,
    seidelQuotientMatrix_not_isRoot_neg_one_of_one_lt_last hk hs ht⟩

private lemma ker_pos_one_coords_zero_and_rel {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {X : Fin (2 * k) → ℝ}
    (hX : seidelQuotientMatrix s t *ᵥ X = (1 : ℝ) • X) :
    (∀ m : Fin (2 * k), 2 ≤ m.1 → X m = 0) ∧
      X ⟨0, by omega⟩ = -((t ⟨0, hk⟩ : ℝ) * X ⟨1, by omega⟩) ∧
      (1 - (s ⟨0, hk⟩ : ℝ)) * X ⟨0, by omega⟩ = 0 := by
  have heven_zero : ∀ p : ℕ, 1 ≤ p → ∀ (hp : p < k), X ⟨2 * p, by omega⟩ = 0 := by
    intro p hp1 hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hrow := seidelQuotientMatrix_row_odd_sub_next_odd hs ht hX hp
    have hs_pos : (s ⟨q + 1, hp⟩ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := hs ⟨q + 1, hp⟩; omega)
    exact (mul_eq_zero.mp (by linarith :
      (s ⟨q + 1, hp⟩ : ℝ) * X ⟨2 * (q + 1), by omega⟩ = 0)).resolve_left hs_pos
  have hodd_desc : ∀ d : ℕ, ∀ (hd : d < k - 1), X ⟨2 * (k - 1 - d) + 1, by omega⟩ = 0 := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      let p : ℕ := k - 1 - d
      have hp1 : 1 ≤ p := by dsimp [p]; omega
      have hpk : p < k := by dsimp [p]; omega
      have hpost : ∀ n : Fin (2 * k), 2 * p + 1 < n.1 → X n = 0 := fun n hn ↦ by
        have hn_lt := n.isLt
        rcases Nat.even_or_odd n.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact (Fin.ext (by dsimp; omega) : n = ⟨2 * q, by omega⟩) ▸
            heven_zero q (by omega) (by omega)
        · let d' : ℕ := k - 1 - q
          have hd'_lt : d' < d := by dsimp [d', p]; omega
          exact (Fin.ext (by dsimp [d']; omega) : n = ⟨2 * (k - 1 - d') + 1, by omega⟩) ▸
            ih d' hd'_lt (by dsimp [d']; omega)
      have hrow := seidelQuotientMatrix_row_even_add_odd_of_suffix_zero hs ht hX hpk hpost
      rw [heven_zero p hp1 hpk] at hrow
      have ht_pos : (t ⟨p, hpk⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ht ⟨p, hpk⟩; omega)
      exact (mul_eq_zero.mp (by linarith :
        (t ⟨p, hpk⟩ : ℝ) * X ⟨2 * p + 1, by omega⟩ = 0)).resolve_left ht_pos
  have hodd_zero : ∀ p : ℕ, 1 ≤ p → ∀ (hp : p < k), X ⟨2 * p + 1, by omega⟩ = 0 :=
    fun p hp1 hp ↦ by
      rw [(Fin.ext (by dsimp; omega) :
        (⟨2 * p + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * (k - 1 - (k - 1 - p)) + 1, by omega⟩)]
      exact hodd_desc (k - 1 - p) (by omega)
  have hge_zero : ∀ m : Fin (2 * k), 2 ≤ m.1 → X m = 0 := fun m hm ↦ by
    have hm_lt := m.isLt
    rcases Nat.even_or_odd m.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [(Fin.ext (by dsimp; omega) : m = ⟨2 * q, by omega⟩)]
      exact heven_zero q (by omega) (by omega)
    · rw [(Fin.ext (by dsimp; omega) : m = ⟨2 * q + 1, by omega⟩)]
      exact hodd_zero q (by omega) (by omega)
  let i0 : Fin (2 * k) := ⟨0, by omega⟩; let i1 : Fin (2 * k) := ⟨1, by omega⟩
  have hrel1 : X i0 = -((t ⟨0, hk⟩ : ℝ) * X i1) := by
    have hrow := seidelQuotientMatrix_row_even_add_odd_of_suffix_zero hs ht hX hk
      (fun n hn ↦ hge_zero n (by omega)); linarith
  have hrel2 : (1 - (s ⟨0, hk⟩ : ℝ)) * X i0 = 0 := by
    have h01_ne : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
    have hrow := congrFun hX i0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at hrow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), ← Finset.add_sum_erase
      (Finset.univ.erase i1) _ (Finset.mem_erase.mpr ⟨h01_ne, Finset.mem_univ _⟩)] at hrow
    have hzero : ∑ n ∈ (Finset.univ.erase i1).erase i0, seidelQuotientMatrix s t i0 n * X n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hv0 : n.1 ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hn).1
        have hv1 : n.1 ≠ 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        rw [hge_zero n (by omega), mul_zero]
    rw [hzero, add_zero, seidelQuotientMatrix_apply_diag hs ht i0,
      seidelQuotientMatrix_apply_lt s t (by change i0.1 < i1.1; dsimp [i0, i1]; omega)] at hrow
    have hb0 : blockPartSize s t i0 = s ⟨0, hk⟩ := blockPartSize_two_mul s t ⟨0, hk⟩
    have hb1 : blockPartSize s t i1 = t ⟨0, hk⟩ := blockPartSize_two_mul_add_one s t ⟨0, hk⟩
    have hi0_ev : Even i0.1 := ⟨0, rfl⟩; have hi1_not_ev : ¬ Even i1.1 := Nat.not_even_one
    simp only [hi0_ev, hi1_not_ev, ↓reduceIte, hb0, hb1] at hrow; linarith
  exact ⟨hge_zero, hrel1, hrel2⟩

/-- Explicit eigenvector `[t_0, -1, 0, ..., 0]ᵀ` of `seidelQuotientMatrix s t` for eigenvalue `1`
when `1 ≤ k` and `s ⟨0, hk⟩ = 1`. -/
def seidelQuotientPosOneEigvec {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℕ) : Fin (2 * k) → ℝ :=
  fun m ↦ if m.1 = 0 then (t ⟨0, hk⟩ : ℝ) else if m.1 = 1 then -1 else 0

/-- Definitional unfolding of `seidelQuotientPosOneEigvec`. -/
theorem seidelQuotientPosOneEigvec_def {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℕ) :
    seidelQuotientPosOneEigvec hk t =
      fun m ↦ if m.1 = 0 then (t ⟨0, hk⟩ : ℝ) else if m.1 = 1 then -1 else 0 := by
  delta seidelQuotientPosOneEigvec; rfl

/-- Entrywise formula for `seidelQuotientPosOneEigvec`. -/
@[simp, grind =]
theorem seidelQuotientPosOneEigvec_apply {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℕ)
    (m : Fin (2 * k)) :
    seidelQuotientPosOneEigvec hk t m =
      if m.1 = 0 then (t ⟨0, hk⟩ : ℝ) else if m.1 = 1 then -1 else 0 := by
  rw [seidelQuotientPosOneEigvec_def]

/-- `seidelQuotientPosOneEigvec hk t` is nonzero whenever `1 ≤ k`. -/
theorem seidelQuotientPosOneEigvec_ne_zero {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℕ) :
    seidelQuotientPosOneEigvec hk t ≠ 0 := by
  refine Function.ne_iff.mpr ⟨⟨1, by omega⟩, ?_⟩; simp

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `s ⟨0, hk⟩ = 1`,
`seidelQuotientPosOneEigvec hk t` is a `1`-eigenvector of `seidelQuotientMatrix s t`. -/
theorem seidelQuotientMatrix_mulVec_posOneEigvec {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hs0 : s ⟨0, hk⟩ = 1) :
    seidelQuotientMatrix s t *ᵥ seidelQuotientPosOneEigvec hk t =
      (1 : ℝ) • seidelQuotientPosOneEigvec hk t := by
  let i0 : Fin (2 * k) := ⟨0, by omega⟩; let i1 : Fin (2 * k) := ⟨1, by omega⟩
  have h01_ne : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
  have h01_lt : i0 < i1 := by change i0.1 < i1.1; dsimp [i0, i1]; omega
  have hb0 : blockPartSize s t i0 = 1 := (blockPartSize_two_mul s t ⟨0, hk⟩).trans hs0
  have hb1 : blockPartSize s t i1 = t ⟨0, hk⟩ := blockPartSize_two_mul_add_one s t ⟨0, hk⟩
  have hx0 : seidelQuotientPosOneEigvec hk t i0 = (t ⟨0, hk⟩ : ℝ) := by simp [i0]
  have hx1 : seidelQuotientPosOneEigvec hk t i1 = -1 := by simp [i1]
  have hi0_ev : Even i0.1 := ⟨0, rfl⟩; have hi1_not_ev : ¬ Even i1.1 := Nat.not_even_one
  ext m
  rw [mulVec_of_support_two _ h01_ne _ (fun n h0 h1 ↦ by
    have hv0 : n.1 ≠ 0 := Fin.val_ne_of_ne h0; have hv1 : n.1 ≠ 1 := Fin.val_ne_of_ne h1
    simp [hv0, hv1]), Pi.smul_apply, smul_eq_mul, one_mul, hx0, hx1]
  rcases lt_trichotomy m i1 with hlt | rfl | hgt
  · obtain rfl : m = i0 :=
      Fin.ext (by have : m.1 < i1.1 := hlt; dsimp [i0, i1] at this ⊢; omega)
    rw [seidelQuotientMatrix_apply_diag hs ht i0, seidelQuotientMatrix_apply_lt s t h01_lt, hx0]
    simp [hi0_ev, hi1_not_ev, hb0, hb1]
  · rw [seidelQuotientMatrix_apply_gt s t h01_lt, seidelQuotientMatrix_apply_diag hs ht i1, hx1]
    simp only [hi1_not_ev, ↓reduceIte, hb0, hb1, Nat.cast_one]; ring
  · have h0m : i0 < m := lt_trans h01_lt hgt
    have hm0 : m.1 ≠ 0 := by have : i0.1 < m.1 := h0m; dsimp [i0] at this; omega
    have hm1 : m.1 ≠ 1 := by have : i1.1 < m.1 := hgt; dsimp [i1] at this; omega
    rw [seidelQuotientMatrix_apply_gt s t h0m, seidelQuotientMatrix_apply_gt s t hgt,
      seidelQuotientPosOneEigvec_apply]
    by_cases hm_ev : Even m.1
    · simp [hm_ev, hb0, hb1, hm0, hm1]
    · simp only [hm_ev, ↓reduceIte, hb0, hb1, Nat.cast_one, hm0, hm1]; ring

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `s ⟨0, hk⟩ = 1`, the `1`-eigenspace
of `seidelQuotientMatrix s t` has dimension `1`. -/
theorem finrank_ker_seidelQuotientMatrix_pos_one_of_head_eq_one {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hs0 : s ⟨0, hk⟩ = 1) :
    Module.finrank ℝ
        (LinearMap.ker ((seidelQuotientMatrix s t).mulVecLin - (1 : ℝ) • LinearMap.id)) =
      1 := by
  refine finrank_ker_eq_one_of_span (seidelQuotientPosOneEigvec_ne_zero hk t)
    (seidelQuotientMatrix_mulVec_posOneEigvec hk hs ht hs0) fun X hX ↦ ?_
  obtain ⟨hge, hrel1, _⟩ := ker_pos_one_coords_zero_and_rel hk hs ht hX
  refine ⟨-(X ⟨1, by omega⟩), funext fun m ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, seidelQuotientPosOneEigvec_apply]
  split_ifs with h0 h1
  · rw [(Fin.ext h0 : m = ⟨0, by omega⟩), hrel1]; ring
  · rw [(Fin.ext h1 : m = ⟨1, by omega⟩)]; ring
  · rw [hge m (by omega), mul_zero]

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `s ⟨0, hk⟩ = 1`, `1` is a simple
eigenvalue (root multiplicity `1`) of `seidelQuotientMatrix s t`. -/
theorem seidelQuotientMatrix_pos_one_simple_of_head_eq_one {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hs0 : s ⟨0, hk⟩ = 1) :
    (seidelQuotientMatrix s t).charpoly.roots.count 1 = 1 := by
  rw [seidelQuotientMatrix_count_roots_eq_finrank_ker hs ht,
    finrank_ker_seidelQuotientMatrix_pos_one_of_head_eq_one hk hs ht hs0]

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `1 < s ⟨0, hk⟩`, `1` has root
multiplicity `0` in `(seidelQuotientMatrix s t).charpoly`. -/
theorem seidelQuotientMatrix_count_roots_pos_one_of_one_lt_head {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hs0 : 1 < s ⟨0, hk⟩) :
    (seidelQuotientMatrix s t).charpoly.roots.count 1 = 0 := by
  rw [seidelQuotientMatrix_count_roots_eq_finrank_ker hs ht]
  refine finrank_ker_eq_zero_of_forall_eq_zero fun X hX ↦ funext fun m ↦ ?_
  obtain ⟨hge, hrel1, hrel2⟩ := ker_pos_one_coords_zero_and_rel hk hs ht hX
  have h1ms : (1 - (s ⟨0, hk⟩ : ℝ)) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast hs0))
  have hi0 : X ⟨0, by omega⟩ = 0 := (mul_eq_zero.mp hrel2).resolve_left h1ms
  have ht0_pos : (t ⟨0, hk⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ht ⟨0, hk⟩; omega)
  have hi1 : X ⟨1, by omega⟩ = 0 := by
    rw [hi0] at hrel1; exact (mul_eq_zero.mp (by linarith)).resolve_left ht0_pos
  rcases (by omega : m.1 = 0 ∨ m.1 = 1 ∨ 2 ≤ m.1) with hm | hm | hm
  · exact (Fin.ext hm : m = ⟨0, by omega⟩) ▸ hi0
  · exact (Fin.ext hm : m = ⟨1, by omega⟩) ▸ hi1
  · exact hge m hm

/-- When `1 ≤ k`, `∀ i, 1 ≤ s i`, `∀ i, 1 ≤ t i`, and `1 < s ⟨0, hk⟩`, `1` is not a root of
`(seidelQuotientMatrix s t).charpoly`. -/
theorem seidelQuotientMatrix_not_isRoot_pos_one_of_one_lt_head {k : ℕ} (hk : 1 ≤ k)
    {s t : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (hs0 : 1 < s ⟨0, hk⟩) :
    ¬ (seidelQuotientMatrix s t).charpoly.IsRoot 1 := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Multiset.count_pos,
    seidelQuotientMatrix_count_roots_pos_one_of_one_lt_head hk hs ht hs0]; omega

/-- Theorem 3.3 of Mandal–Mehatari: for a threshold graph `0^{s_1} 1^{t_1} ... 0^{s_k} 1^{t_k}`
with `1 ≤ k`, `∀ i, 1 ≤ s i`, and `∀ i, 1 ≤ t i`, `1` is a simple eigenvalue of
`seidelQuotientMatrix s t` if `s_0 = 1`, and is not an eigenvalue if `1 < s_0`. -/
theorem theorem_3_3_quotient_pos_one {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (s ⟨0, hk⟩ = 1 → (seidelQuotientMatrix s t).charpoly.roots.count 1 = 1) ∧
      (1 < s ⟨0, hk⟩ → ¬ (seidelQuotientMatrix s t).charpoly.IsRoot 1) :=
  ⟨seidelQuotientMatrix_pos_one_simple_of_head_eq_one hk hs ht,
    seidelQuotientMatrix_not_isRoot_pos_one_of_one_lt_head hk hs ht⟩

end QuotientBoundaryEigenvalues

/-! ### 2. Simplicity of All Eigenvalues of `Q_S` -/

section QuotientSimplicity

private lemma ker_eq_zero_of_eval_zero_of_ne_pm_one {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {lam : ℝ} (hneg : lam ≠ -1) (hpos : lam ≠ 1)
    {X : Fin (2 * k) → ℝ} (hX : seidelQuotientMatrix s t *ᵥ X = lam • X)
    (hX0 : X ⟨0, by omega⟩ = 0) :
    X = 0 := by
  have hcoord : ∀ r : ℕ, ∀ (hr : r < 2 * k), X ⟨r, hr⟩ = 0 := by
    intro r; induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      rcases r with _ | r'
      · exact hX0
      · have hpre : ∀ n : Fin (2 * k), n.1 < r' + 1 → X n = 0 := fun n hn ↦
          (Fin.ext rfl : n = ⟨n.1, n.isLt⟩) ▸ ih n.1 hn n.isLt
        rcases Nat.even_or_odd (r' + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
          have hrow := seidelQuotientMatrix_row_even_sub_next_even hs ht hX (by omega : p + 1 < k)
          rw [hpre ⟨2 * p, by omega⟩ (by dsimp; omega),
            hpre ⟨2 * p + 1, by omega⟩ (by dsimp; omega)] at hrow
          exact (Fin.ext (by dsimp; omega) :
              (⟨r' + 1, hr⟩ : Fin (2 * k)) = ⟨2 * (p + 1), by omega⟩) ▸
            (mul_eq_zero.mp (by linarith : (lam + 1) * X ⟨2 * (p + 1), by omega⟩ = 0)).resolve_left
              (fun h ↦ hneg (by linarith))
        · have hrow := seidelQuotientMatrix_row_even_sub_odd_of_prefix_zero hs ht hX
            (by omega : m < k) (fun n hn ↦ hpre n (by omega))
          rw [hpre ⟨2 * m, by omega⟩ (by dsimp; omega)] at hrow
          exact (Fin.ext (by dsimp; omega) :
              (⟨r' + 1, hr⟩ : Fin (2 * k)) = ⟨2 * m + 1, by omega⟩) ▸
            (mul_eq_zero.mp (by linarith : (lam - 1) * X ⟨2 * m + 1, by omega⟩ = 0)).resolve_left
              (sub_ne_zero.mpr hpos)
  ext i; exact hcoord i.1 i.isLt

/-- Every real number `lam` occurs as a root of `(seidelQuotientMatrix s t).charpoly` with
multiplicity at most `1` whenever all block sizes satisfy `1 ≤ s i` and `1 ≤ t i`. -/
theorem seidelQuotientMatrix_count_roots_le_one {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (lam : ℝ) :
    (seidelQuotientMatrix s t).charpoly.roots.count lam ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hdeg : (seidelQuotientMatrix s t).charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _) hdeg,
      Polynomial.roots_one]; simp
  · by_cases hneg : lam = -1
    · subst hneg
      rcases lt_or_eq_of_le (ht ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) with hlt | heq
      · rw [seidelQuotientMatrix_count_roots_neg_one_of_one_lt_last hk hs ht hlt]; omega
      · rw [seidelQuotientMatrix_neg_one_simple_of_last_eq_one hk hs ht heq.symm]
    · by_cases hpos : lam = 1
      · subst hpos
        rcases lt_or_eq_of_le (hs ⟨0, hk⟩) with hlt | heq
        · rw [seidelQuotientMatrix_count_roots_pos_one_of_one_lt_head hk hs ht hlt]; omega
        · rw [seidelQuotientMatrix_pos_one_simple_of_head_eq_one hk hs ht heq.symm]
      · rw [seidelQuotientMatrix_count_roots_eq_finrank_ker hs ht]
        let eval0 :
            LinearMap.ker ((seidelQuotientMatrix s t).mulVecLin - lam • LinearMap.id) →ₗ[ℝ] ℝ :=
          { toFun := fun X ↦ X.1 ⟨0, by omega⟩, map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl }
        have hinj : Function.Injective eval0 := by
          rw [injective_iff_map_eq_zero]
          intro X hX0
          exact Subtype.ext (ker_eq_zero_of_eval_zero_of_ne_pm_one hk hs ht hneg hpos
            (sub_eq_zero.mp (LinearMap.mem_ker.mp X.2)) hX0)
        simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

/-- All eigenvalues of `seidelQuotientMatrix s t` are simple (`roots.Nodup`) whenever all block
sizes satisfy `1 ≤ s i` and `1 ≤ t i`. -/
theorem theorem_3_4_seidelQuotientMatrix_simple {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (seidelQuotientMatrix s t).charpoly.roots.Nodup :=
  Multiset.nodup_iff_count_le_one.mpr (seidelQuotientMatrix_count_roots_le_one hs ht)

/-- When `∀ i, 1 ≤ s i` and `∀ i, 1 ≤ t i`, `seidelQuotientMatrix s t` has exactly `2 * k`
distinct real eigenvalues. -/
theorem card_toFinset_roots_seidelQuotientMatrix {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (seidelQuotientMatrix s t).charpoly.roots.toFinset.card = 2 * k := by
  rw [Multiset.toFinset_card_of_nodup (theorem_3_4_seidelQuotientMatrix_simple hs ht),
    ← (splits_charpoly_seidelQuotientMatrix hs ht).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end QuotientSimplicity

end Papers.arxiv_2101_03364
