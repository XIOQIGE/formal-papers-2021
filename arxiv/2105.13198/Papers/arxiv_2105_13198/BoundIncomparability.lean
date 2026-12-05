module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, "On the Sparsity Bound
   for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem",
   arXiv:2105.13198 (v1), https://arxiv.org/abs/2105.13198. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13198.StrictImprovementWitness

/-!
# Two-Row Bound Incomparability and Section 7 Numerical Discrepancy

Formalization of two complementary sharpness and impossibility results for Stankovic (2021),
*On the Sparsity Bound for the Existence of a Unique Solution in Compressive Sensing by the
Gershgorin Theorem* (`arXiv:2105.13198v1`):

1. **Incomparability between Eq. (16) and Eq. (18)** (`Coherence_gersh_T.tex`,
   lines 237–242): `reverseComparisonMatrix` is a real underdetermined (`4 × 5`)
   energy-normalized matrix on which the two-row bound Eq. (18) (`2`) strictly exceeds
   the row-wise Gershgorin bound Eq. (16) (`3 / 2`) at `K = 2`. Combined with
   `strictImprovementMatrix_un2_gt_un4`, neither bound dominates the other across normalized
   underdetermined matrices (`exists_un2_un4_incomparable`).
2. **Section 7 numerical-table discrepancy** (`Coherence_gersh_T.tex`, line 253): for a
   `900 × 1000` Gaussian measurement matrix, Section 7 reports a classical limit `K < 16.63`
   alongside `K < 3.59` for Eq. (17) and `K < 4.84` for Eq. (16). By
   `classical_bound_le_global_bound` and `classical_bound_le_improved_bound`, no `900 × 1000`
   matrix can satisfy those reported values simultaneously (`not_section7_gaussian_bounds`,
   `not_section7_gaussian_bounds_approx`).

## Main declarations

- `reverseComparisonMatrix`, `isEnergyNormalized_reverseComparisonMatrix`,
  `reverseComparisonMatrix_underdetermined_normalized`,
  `reverseComparisonMatrix_coherence_values`, `reverseComparisonMatrix_un4_gt_un2`,
  `exists_un2_un4_incomparable`.
- `not_classical_gt_global_bound`, `not_section7_gaussian_bounds`,
  `not_section7_gaussian_bounds_approx`.

## Source correspondence

- `Coherence_gersh_T.tex` (`arXiv:2105.13198v1`):
  - Section 6 (`Improved Bound`, lines 237–242, Eq. (18)):
    `reverseComparisonMatrix_un4_gt_un2`, `exists_un2_un4_incomparable`.
  - Section 7 (`Numerical Examples`, bullet 2, line 253):
    `not_classical_gt_global_bound`, `not_section7_gaussian_bounds`,
    `not_section7_gaussian_bounds_approx`.

## Formalization notes

Section 7 (bullet 2, line 253) of `arXiv:2105.13198v1` carries over `K < 16.63` from the
preceding `124 × 128` partial DFT bullet as the classical limit of a `900 × 1000` Gaussian
matrix whose Eq. (17) and Eq. (16) bounds are `3.59` and `4.84`; see
`README.md#formalization-notes` and `not_section7_gaussian_bounds`.
-/

public section

namespace Papers.arxiv_2105_13198

open scoped InnerProductSpace Matrix

/-! ### Helper lemmas -/

private lemma sum_take_le_sum_of_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) (p : ℕ) :
    (l.take p).sum ≤ l.sum := by
  have hdrop : 0 ≤ (l.drop p).sum := List.sum_nonneg fun x hx ↦ h x (List.mem_of_mem_drop hx)
  have hsplit : (l.take p).sum + (l.drop p).sum = l.sum := by
    rw [← List.sum_append, List.take_append_drop]
  linarith

private lemma sum_take_le_mul_of_le {l : List ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ l, x ≤ C) :
    ∀ p : ℕ, (l.take p).sum ≤ (p : ℝ) * C
  | 0 => by simp
  | p + 1 => by
    cases l with
    | nil =>
      simp only [List.take_nil, List.sum_nil]
      positivity
    | cons x xs =>
      have hx : x ≤ C := h x (by simp)
      have hxs : (xs.take p).sum ≤ (p : ℝ) * C :=
        sum_take_le_mul_of_le hC (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) p
      simp only [List.take_succ_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma sortedRowOffDiagCoherence_le_one {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    ∀ x ∈ sortedRowOffDiagCoherence A i, x ≤ 1 := by
  intro x hx
  have hmem : x ∈ (sortedRowOffDiagCoherence A i : Multiset ℝ) := hx
  rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact normPairCoherence_le_one A i j

private lemma bddAbove_rowTopAvgSet {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i : n,
      c = ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ)}) := by
  refine ⟨1, ?_⟩
  rintro c (rfl | ⟨i, rfl⟩)
  · exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr hp)]
    simpa only [mul_one] using
      sum_take_le_mul_of_le zero_le_one (sortedRowOffDiagCoherence_le_one A i) p

private lemma rowTopAvgCoherence_le_of_forall {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : n, ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ) ≤ C) :
    rowTopAvgCoherence A p ≤ C := by
  rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro c (rfl | ⟨i, rfl⟩)
  exacts [hC, hrow i]

private lemma le_rowTopAvgCoherence_of_exists {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) (i : n) :
    ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ) ≤ rowTopAvgCoherence A p := by
  rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  exact le_csSup (bddAbove_rowTopAvgSet A hp) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)

private lemma secondRowTopAvgCoherence_le_of_forall {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ i₁ i₂ : n, i₁ ≠ i₂ →
      min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
          (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ)) ≤ C) :
    secondRowTopAvgCoherence A p ≤ C := by
  rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro c (rfl | ⟨i₁, i₂, hij, rfl⟩)
  exacts [hC, hpair i₁ i₂ hij]

private lemma le_secondRowTopAvgCoherence_of_exists {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) {i₁ i₂ : n}
    (hij : i₁ ≠ i₂) :
    min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
        (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ)) ≤
      secondRowTopAvgCoherence A p := by
  rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  exact le_csSup (bddAbove_secondRowTopAvgCoherence_set A p)
    (Set.mem_insert_of_mem 0 ⟨i₁, i₂, hij, rfl⟩)

private lemma real_inner_frameCol {I J : Type*} [Fintype I] (A : Matrix I J ℝ) (j₁ j₂ : J) :
    ⟪A.frameCol j₁, A.frameCol j₂⟫_ℝ = ∑ i : I, A i j₁ * A i j₂ := by
  simp [PiLp.inner_apply, mul_comm]

private lemma sum_rowOffDiag_eq {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (i : n) :
    (sortedRowOffDiagCoherence A i).sum = ∑ j ∈ Finset.univ.erase i, normPairCoherence A i j := by
  have hcoe : ((sortedRowOffDiagCoherence A i : Multiset ℝ).sum) =
      (sortedRowOffDiagCoherence A i).sum := Multiset.sum_coe _
  rw [← hcoe, sortedRowOffDiagCoherence_perm]
  rfl

/-! ### Section 1: Incomparability between Eq. (16) and Eq. (18) -/

/-- A `4 × 5` real underdetermined energy-normalized matrix (`Fin 4` by `Option (Fin 4)`) on which
the two-row coherence bound strictly exceeds the row-wise Gershgorin bound at `K = 2`. -/
noncomputable def reverseComparisonMatrix : Matrix (Fin 4) (Option (Fin 4)) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | none => 1 / 2
    | some k => if i = k then 1 else 0

/-- Definitional characterization of `reverseComparisonMatrix`. -/
theorem reverseComparisonMatrix_def :
    reverseComparisonMatrix = Matrix.of fun (i : Fin 4) (j : Option (Fin 4)) ↦
      match j with
      | none => 1 / 2
      | some k => if i = k then 1 else 0 := by rfl

@[simp]
theorem reverseComparisonMatrix_apply (i : Fin 4) (j : Option (Fin 4)) :
    reverseComparisonMatrix i j =
      match j with
      | none => 1 / 2
      | some k => if i = k then 1 else 0 := by rfl

private lemma reverseComparisonMatrix_inner (j₁ j₂ : Option (Fin 4)) :
    ⟪reverseComparisonMatrix.frameCol j₁, reverseComparisonMatrix.frameCol j₂⟫_ℝ =
      match j₁, j₂ with
      | none, none => 1
      | none, some _ => 1 / 2
      | some _, none => 1 / 2
      | some k₁, some k₂ => if k₁ = k₂ then 1 else 0 := by
  rw [real_inner_frameCol]
  rcases j₁ with _ | k₁ <;> rcases j₂ with _ | k₂
  · simp [reverseComparisonMatrix_apply]; norm_num
  · rw [Finset.sum_eq_single k₂]
    · simp [reverseComparisonMatrix_apply]
    · intro i _ hi; simp [reverseComparisonMatrix_apply, hi]
    · simp
  · rw [Finset.sum_eq_single k₁]
    · simp [reverseComparisonMatrix_apply]
    · intro i _ hi; simp [reverseComparisonMatrix_apply, hi]
    · simp
  · rw [Finset.sum_eq_single k₁]
    · by_cases h : k₁ = k₂ <;> simp [reverseComparisonMatrix_apply, h]
    · intro i _ hi; simp [reverseComparisonMatrix_apply, hi]
    · simp

/-- Every column of `reverseComparisonMatrix` has unit Euclidean norm. -/
theorem isEnergyNormalized_reverseComparisonMatrix :
    IsEnergyNormalized reverseComparisonMatrix := by
  rw [isEnergyNormalized_iff]
  intro j
  have hsq : ‖reverseComparisonMatrix.frameCol j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, reverseComparisonMatrix_inner]
    cases j <;> simp
  nlinarith [norm_nonneg (reverseComparisonMatrix.frameCol j)]

/-- `reverseComparisonMatrix` is a genuinely underdetermined `4 × 5` energy-normalized
measurement matrix. -/
theorem reverseComparisonMatrix_underdetermined_normalized :
    Fintype.card (Fin 4) < Fintype.card (Option (Fin 4)) ∧
      IsEnergyNormalized reverseComparisonMatrix :=
  ⟨by decide, isEnergyNormalized_reverseComparisonMatrix⟩

private lemma normPairCoherence_reverseComparisonMatrix (j₁ j₂ : Option (Fin 4)) :
    normPairCoherence reverseComparisonMatrix j₁ j₂ =
      match j₁, j₂ with
      | none, none => 1
      | none, some _ => 1 / 2
      | some _, none => 1 / 2
      | some k₁, some k₂ => if k₁ = k₂ then 1 else 0 := by
  rw [normPairCoherence_eq_norm_inner_of_isEnergyNormalized
    isEnergyNormalized_reverseComparisonMatrix, reverseComparisonMatrix_inner, Real.norm_eq_abs]
  rcases j₁ with _ | k₁ <;> rcases j₂ with _ | k₂
  · norm_num
  · norm_num
  · norm_num
  · dsimp only
    split_ifs <;> norm_num

private lemma reverseComparisonMatrix_row_sum_some (k : Fin 4) :
    (sortedRowOffDiagCoherence reverseComparisonMatrix (some k)).sum = 1 / 2 := by
  rw [sum_rowOffDiag_eq, Finset.sum_eq_single none]
  · rw [normPairCoherence_reverseComparisonMatrix]
  · intro j hj hne
    have hjk : j ≠ some k := (Finset.mem_erase.mp hj).1
    rcases j with _ | k'
    · exact absurd rfl hne
    · have hkk' : k ≠ k' := fun h ↦ hjk (congrArg some h.symm)
      simp [normPairCoherence_reverseComparisonMatrix, hkk']
  · simp

/-- The row-wise top-`3` and top-`1` off-diagonal coherence averages of `reverseComparisonMatrix`
both equal `1 / 2`, while its second-row top-`2` coherence average equals `1 / 4`. -/
theorem reverseComparisonMatrix_coherence_values :
    rowTopAvgCoherence reverseComparisonMatrix 3 = 1 / 2 ∧
      rowTopAvgCoherence reverseComparisonMatrix 1 = 1 / 2 ∧
      secondRowTopAvgCoherence reverseComparisonMatrix 2 = 1 / 4 := by
  have hle_half : ∀ {j₁ j₂ : Option (Fin 4)}, j₁ ≠ j₂ →
      normPairCoherence reverseComparisonMatrix j₁ j₂ ≤ 1 / 2 := by
    intro j₁ j₂ hne
    rcases j₁ with _ | k₁ <;> rcases j₂ with _ | k₂
    · exact absurd rfl hne
    · simp [normPairCoherence_reverseComparisonMatrix]
    · simp [normPairCoherence_reverseComparisonMatrix]
    · have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg some h)
      simp [normPairCoherence_reverseComparisonMatrix, hk]
  have hrow3 : rowTopAvgCoherence reverseComparisonMatrix 3 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine rowTopAvgCoherence_le_of_forall reverseComparisonMatrix (by norm_num)
        (by norm_num) ?_
      intro i
      have hall : ∀ x ∈ sortedRowOffDiagCoherence reverseComparisonMatrix i, x ≤ 1 / 2 := by
        intro x hx
        have hmem : x ∈ (sortedRowOffDiagCoherence reverseComparisonMatrix i : Multiset ℝ) := hx
        rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
        obtain ⟨j, hj, rfl⟩ := hmem
        exact hle_half (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1.symm
      have hle := sum_take_le_mul_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hall 3
      linarith
    · have hsum := sum_le_sum_take_sortedRowOffDiagCoherence reverseComparisonMatrix none
        (T := {some 0, some 1, some 2}) (by decide) (p := 3) (by decide)
      have hT : ∑ j ∈ ({some 0, some 1, some 2} : Finset (Option (Fin 4))),
          normPairCoherence reverseComparisonMatrix none j = 3 / 2 := by
        have h0 : (some 0 : Option (Fin 4)) ∉ ({some 1, some 2} : Finset _) := by decide
        have h1 : (some 1 : Option (Fin 4)) ∉ ({some 2} : Finset _) := by decide
        rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
        simp [normPairCoherence_reverseComparisonMatrix]; norm_num
      have hle := le_rowTopAvgCoherence_of_exists reverseComparisonMatrix (p := 3) (by norm_num)
        none
      linarith
  have hrow1 : rowTopAvgCoherence reverseComparisonMatrix 1 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine rowTopAvgCoherence_le_of_forall reverseComparisonMatrix (by norm_num)
        (by norm_num) ?_
      intro i
      have hall : ∀ x ∈ sortedRowOffDiagCoherence reverseComparisonMatrix i, x ≤ 1 / 2 := by
        intro x hx
        have hmem : x ∈ (sortedRowOffDiagCoherence reverseComparisonMatrix i : Multiset ℝ) := hx
        rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
        obtain ⟨j, hj, rfl⟩ := hmem
        exact hle_half (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1.symm
      simpa using sum_take_le_mul_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hall 1
    · have hsum := sum_le_sum_take_sortedRowOffDiagCoherence reverseComparisonMatrix none
        (T := {some 0}) (by simp) (p := 1) (by simp)
      simp only [Finset.sum_singleton, normPairCoherence_reverseComparisonMatrix] at hsum
      have hle := le_rowTopAvgCoherence_of_exists reverseComparisonMatrix (p := 1) (by norm_num)
        none
      linarith
  have hsec2 : secondRowTopAvgCoherence reverseComparisonMatrix 2 = 1 / 4 := by
    have hsome (k : Fin 4) :
        ((sortedRowOffDiagCoherence reverseComparisonMatrix (some k)).take 2).sum / 2 ≤
          1 / 4 := by
      calc ((sortedRowOffDiagCoherence reverseComparisonMatrix (some k)).take 2).sum / 2
          ≤ (sortedRowOffDiagCoherence reverseComparisonMatrix (some k)).sum / 2 := by
            gcongr; exact sum_take_le_sum_of_nonneg (sortedRowOffDiagCoherence_nonneg _ _) 2
        _ = (1 / 2) / 2 := by rw [reverseComparisonMatrix_row_sum_some]
        _ = 1 / 4 := by norm_num
    refine le_antisymm ?_ ?_
    · refine secondRowTopAvgCoherence_le_of_forall reverseComparisonMatrix (by norm_num)
        (by norm_num) ?_
      intro i₁ i₂ hne
      rcases i₁ with _ | k₁
      · rcases i₂ with _ | k₂
        · exact absurd rfl hne
        · exact min_le_of_right_le (hsome k₂)
      · exact min_le_of_left_le (hsome k₁)
    · have h0 : (1 / 2 : ℝ) ≤
          ((sortedRowOffDiagCoherence reverseComparisonMatrix (some 0)).take 2).sum := by
        have h := sum_le_sum_take_sortedRowOffDiagCoherence reverseComparisonMatrix (some 0)
          (T := {none}) (by simp) (p := 2) (by simp)
        simpa [normPairCoherence_reverseComparisonMatrix] using h
      have h1 : (1 / 2 : ℝ) ≤
          ((sortedRowOffDiagCoherence reverseComparisonMatrix (some 1)).take 2).sum := by
        have h := sum_le_sum_take_sortedRowOffDiagCoherence reverseComparisonMatrix (some 1)
          (T := {none}) (by simp) (p := 2) (by simp)
        simpa [normPairCoherence_reverseComparisonMatrix] using h
      have hle := le_secondRowTopAvgCoherence_of_exists reverseComparisonMatrix (p := 2)
        (by norm_num) (i₁ := some 0) (i₂ := some 1) (by decide)
      have hmin : (1 / 4 : ℝ) ≤
          min (((sortedRowOffDiagCoherence reverseComparisonMatrix (some 0)).take 2).sum / 2)
              (((sortedRowOffDiagCoherence reverseComparisonMatrix (some 1)).take 2).sum / 2) :=
        le_min (by linarith) (by linarith)
      linarith
  exact ⟨hrow3, hrow1, hsec2⟩

/-- On `reverseComparisonMatrix` at `K = 2`, the two-row coherence bound (`2`) strictly exceeds
the row-wise Gershgorin bound (`3 / 2`), establishing genuine incomparability between the two
criteria across arbitrary normalized matrices. -/
theorem reverseComparisonMatrix_un4_gt_un2 :
    (1 + 1 / rowTopAvgCoherence reverseComparisonMatrix (2 * 2 - 1)) / 2 <
      (1 + rowTopAvgCoherence reverseComparisonMatrix (2 - 1)) /
        (rowTopAvgCoherence reverseComparisonMatrix (2 - 1) +
          secondRowTopAvgCoherence reverseComparisonMatrix 2) := by
  obtain ⟨hrow3, hrow1, hsec2⟩ := reverseComparisonMatrix_coherence_values
  rw [show (2 * 2 - 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, hrow3, hrow1, hsec2]
  norm_num

/-- Packaging of Section 6 incomparability (`Coherence_gersh_T.tex`, lines 237–242): there exist
underdetermined energy-normalized real matrices on which Eq. (16) strictly exceeds Eq.
(18) at `K = 2` (`strictImprovementMatrix`), and underdetermined energy-normalized real
matrices on which Eq. (18) strictly exceeds Eq. (16) at `K = 2`
(`reverseComparisonMatrix`). -/
theorem exists_un2_un4_incomparable :
    (IsEnergyNormalized strictImprovementMatrix ∧
      (1 + rowTopAvgCoherence strictImprovementMatrix (2 - 1)) /
          (rowTopAvgCoherence strictImprovementMatrix (2 - 1) +
            secondRowTopAvgCoherence strictImprovementMatrix 2) <
        (1 + 1 / rowTopAvgCoherence strictImprovementMatrix (2 * 2 - 1)) / 2) ∧
    (IsEnergyNormalized reverseComparisonMatrix ∧
      (1 + 1 / rowTopAvgCoherence reverseComparisonMatrix (2 * 2 - 1)) / 2 <
        (1 + rowTopAvgCoherence reverseComparisonMatrix (2 - 1)) /
          (rowTopAvgCoherence reverseComparisonMatrix (2 - 1) +
            secondRowTopAvgCoherence reverseComparisonMatrix 2)) :=
  ⟨⟨isEnergyNormalized_strictImprovementMatrix, strictImprovementMatrix_un2_gt_un4⟩,
   ⟨isEnergyNormalized_reverseComparisonMatrix, reverseComparisonMatrix_un4_gt_un2⟩⟩

/-! ### Section 2: Numerical-table discrepancy impossibility -/

section NumericalDiscrepancy

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Whenever `0 < globalTopAvgCoherence A p`, the global top-`p` sparsity bound cannot be strictly
smaller than the classical coherence sparsity bound. -/
theorem not_classical_gt_global_bound (A : Matrix m n 𝕜) {p : ℕ}
    (hpos : 0 < globalTopAvgCoherence A p) :
    ¬ ((1 + 1 / globalTopAvgCoherence A p) / 2 < (1 + 1 / colCoherence A) / 2) :=
  not_lt_of_ge (classical_bound_le_global_bound A p hpos)

/-- No `900 × 1000` real matrix can simultaneously attain classical sparsity bound `16.63` and
global top-`p` sparsity bound `3.59`, nor classical `16.63` and row-wise `4.84`. -/
theorem not_section7_gaussian_bounds (A : Matrix (Fin 900) (Fin 1000) ℝ) (p : ℕ) :
    ¬ ((1 + 1 / colCoherence A) / 2 = (1663 / 100 : ℝ) ∧
        (1 + 1 / globalTopAvgCoherence A p) / 2 = (359 / 100 : ℝ)) ∧
      ¬ ((1 + 1 / colCoherence A) / 2 = (1663 / 100 : ℝ) ∧
        (1 + 1 / rowTopAvgCoherence A p) / 2 = (484 / 100 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hcl, hgl⟩
    have hpos : 0 < globalTopAvgCoherence A p := by
      refine lt_of_le_of_ne (globalTopAvgCoherence_nonneg A p) ?_
      intro h0
      rw [← h0] at hgl
      norm_num at hgl
    have hle := classical_bound_le_global_bound A p hpos
    linarith
  · rintro ⟨hcl, hrow⟩
    have hpos : 0 < rowTopAvgCoherence A p := by
      refine lt_of_le_of_ne (rowTopAvgCoherence_nonneg A p) ?_
      intro h0
      rw [← h0] at hrow
      norm_num at hrow
    have hle := classical_bound_le_improved_bound A p hpos
    linarith

/-- Even up to arbitrary positive rounding tolerance within `(3, 5)` vs `> 16`, no `900 × 1000`
real matrix can simultaneously satisfy a classical limit `> 16` and a global limit in `(3, 4)`
or a row-wise limit in `(3, 5)`. -/
theorem not_section7_gaussian_bounds_approx (A : Matrix (Fin 900) (Fin 1000) ℝ) (p : ℕ) :
    ¬ ((16 : ℝ) < (1 + 1 / colCoherence A) / 2 ∧
        (3 : ℝ) < (1 + 1 / globalTopAvgCoherence A p) / 2 ∧
        (1 + 1 / globalTopAvgCoherence A p) / 2 < (4 : ℝ)) ∧
      ¬ ((16 : ℝ) < (1 + 1 / colCoherence A) / 2 ∧
        (3 : ℝ) < (1 + 1 / rowTopAvgCoherence A p) / 2 ∧
        (1 + 1 / rowTopAvgCoherence A p) / 2 < (5 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hcl, hgl_lo, hgl_hi⟩
    have hpos : 0 < globalTopAvgCoherence A p := by
      refine lt_of_le_of_ne (globalTopAvgCoherence_nonneg A p) ?_
      intro h0
      rw [← h0] at hgl_lo
      norm_num at hgl_lo
    have hle := classical_bound_le_global_bound A p hpos
    linarith
  · rintro ⟨hcl, hrow_lo, hrow_hi⟩
    have hpos : 0 < rowTopAvgCoherence A p := by
      refine lt_of_le_of_ne (rowTopAvgCoherence_nonneg A p) ?_
      intro h0
      rw [← h0] at hrow_lo
      norm_num at hrow_lo
    have hle := classical_bound_le_improved_bound A p hpos
    linarith

end NumericalDiscrepancy

end Papers.arxiv_2105_13198
