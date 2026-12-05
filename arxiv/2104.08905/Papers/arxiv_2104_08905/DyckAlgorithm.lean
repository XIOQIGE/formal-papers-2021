module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2104_08905.Optimality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Canonical Dyck-Word Optimality Criterion and Stalling Bounds

This module formalizes Section 3 (`Definitions 3.3(iii)–3.4` through `Examples 3.11`) of
*The Biker-Hiker Problem* (`arXiv:2104.08905`), connecting optimal assignment mappings to
Mathlib's `DyckWord`:

1. **Canonical ordering and words (`Definitions 3.3(iii)–3.4`, `Proposition 3.6(i)`)**: descending
   order `canonicalOrderLE` (`partSet10` before `partSet01` on ties; see Formalization notes),
   `canonicalStepList`, `IsDyckList`, `canonicalDyckWord`, and `dualReverseList`.
2. **Dyck-word decision criteria (`Proposition 3.6(ii)` and `Theorem 3.7`)**:
   `exists_optimalAssignment_iff_isDyckList`, `isOptimalKMatrix_iff_forall_isDyckList`, and
   `decideOptimalKMatrix`.
3. **Boundary cases, stalling horizon, and examples (`Lemma 3.8`–`Examples 3.11`)**:
   `forall_isOptimalAssignment_iff_canonicalList_unsplit`, boundary `j`/`k` optimality (plus
   `lemma3_8_erratum_counterexample`), column-swap invariance, the `c + 2` unstalled horizon
   (`nonStalling_le_add_one_of_noStallBefore` and its `c = 0`, `c = k - 2` corollaries), and
   `exampleM1`/`exampleM2`. (Theorem 3.12's incremental `O(n² log n)` decision algorithm lives in
   `Papers.arxiv_2104_08905.AlgorithmComplexity`.)

## Main declarations

- `TaggedMember`, `canonicalOrderLE`, `canonicalStepList`, `IsDyckList`, `canonicalDyckWord`,
  `flipDyckStep`, `dualReverseList`, `literalDef33OrderLE`, `literalDef33StepList`,
  `def3_3_iii_literal_reverse_erratum_counterexample`
- `exists_optimalAssignment_iff_isDyckList`, `isOptimalKMatrix_iff_forall_isDyckList`,
  `decideOptimalKMatrix`, `forall_isOptimalAssignment_iff_canonicalList_unsplit`
- `isOptimalAssignment_of_boundary_j`, `isOptimalAssignment_of_boundary_k`,
  `lemma3_8_erratum_counterexample`, `isKUniform_optimal_of_n_le_five`,
  `three_le_k_and_le_sub_three_of_not_optimal`, `isOptimalKMatrix_swapCols_zero_one`,
  `isOptimalKMatrix_swapCols_last_two`
- `cycledStagesAtPost`, `rideCompletionPost`, `rideCompletionTime`, `allRidesCompletedTime`,
  `NoStallBefore`, `nonStalling_le_add_one_of_noStallBefore`,
  `nonStalling_le_one_of_isAssignmentMapping`, `isOptimalKMatrix_of_noStallBefore_sub_two`
- `exampleM1`, `exampleM2`, `exampleM1_isOptimalKMatrix`, `exampleM2_not_isOptimalKMatrix`

## Source correspondence

- `main.tex`:
  - Definitions 3.3(iii)–3.4 -> `TaggedMember`, `canonicalOrderLE`, `canonicalStepList`,
    `IsDyckList`, `canonicalDyckWord`, `dualReverseList`, `literalDef33OrderLE`,
    `literalDef33StepList`, `def3_3_iii_literal_reverse_erratum_counterexample`
  - Proposition 3.6(i)–(ii) & Theorem 3.7 -> `IsDyckList.dualReverseList`,
    `exists_optimalAssignment_iff_isDyckList`, `isOptimalKMatrix_iff_forall_isDyckList`,
    `decideOptimalKMatrix`
  - Lemma 3.8 & Corollary 3.9 -> `forall_isOptimalAssignment_iff_canonicalList_unsplit`,
    `isOptimalAssignment_of_boundary_j`, `isOptimalAssignment_of_boundary_k`,
    `lemma3_8_erratum_counterexample`, `isKUniform_optimal_of_n_le_five`,
    `three_le_k_and_le_sub_three_of_not_optimal`, `isOptimalKMatrix_swapCols_zero_one`,
    `isOptimalKMatrix_swapCols_last_two`
  - Proposition 3.10 -> `cycledStagesAtPost`, `rideCompletionPost`, `rideCompletionTime`,
    `allRidesCompletedTime`, `NoStallBefore`, `nonStalling_le_add_one_of_noStallBefore`,
    `nonStalling_le_one_of_isAssignmentMapping`, `isOptimalKMatrix_of_noStallBefore_sub_two`
  - Examples 3.11 -> `exampleM1`, `exampleM2`, `exampleM1_isOptimalKMatrix`,
    `exampleM2_not_isOptimalKMatrix`

## Formalization notes

- Definition 3.3(iii) & Definition 3.4(i) (`main.tex` lines 358–372): reversing the ascending order
  `(Y, ≤)` where `X_{1,0}` precedes `X_{0,1}` on `|S_i| ≤ |S_j|` places `X_{0,1}` before `X_{1,0}`
  on equal partial sums (`literalDef33OrderLE`, `literalDef33StepList`), refuted on a `4 × 4`
  `2`-uniform optimal matrix by `def3_3_iii_literal_reverse_erratum_counterexample`. Theorem 3.7
  Step 2 states the intended rule (`X_{1,0}` precedes `X_{0,1}` on ties in `canonicalOrderLE`; see
  `README.md#formalization-notes`).
- Lemma 3.8(i)–(ii) (`main.tex` lines 469–491): literally states optimality for all assignment
  mappings without explicitly assuming `FixesContinuations` (`Condition (1)` of Theorem 3.2),
  refuted on `4 × 4` block-diagonal `M` at `j = 0, k = 2` by `lemma3_8_erratum_counterexample`;
  part (ii) also omits `k = 0, n` (all `k ∈ {0, 1, 2, n - 2, n - 1, n}` yield optimal assignments).
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

open DyckStep

/-! ### Tagged disjoint union and canonical descending order (Definitions 3.3(iii)–3.4) -/

/-- An element of the tagged disjoint union of `partSet10` (`is10 = true`, corresponding to `U`/`a`)
and `partSet01` (`is10 = false`, corresponding to `D`/`b`) at stage handover `(j, j + 1)`. -/
structure TaggedMember {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : j.val + 1 < n) where
  /-- Row index (traveller) in `Fin n`. -/
  idx : Fin n
  /-- Tag distinguishing `partSet10` (`true`, step `U`) from `partSet01` (`false`, step `D`). -/
  is10 : Bool
  /-- Partial row sum `partialRowSum M idx j` up to column `j`. -/
  psum : ℤ
  /-- Membership proof in `partSet10` or `partSet01` matching `is10`. -/
  mem_spec : if is10 then idx ∈ partSet10 M j hj else idx ∈ partSet01 M j hj
  /-- Consistency of `psum` with `partialRowSum M idx j`. -/
  psum_spec : psum = partialRowSum M idx j

attribute [grind =] TaggedMember.psum_spec

theorem TaggedMember.ext' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} {x y : TaggedMember M j hj} (hidx : x.idx = y.idx)
    (his : x.is10 = y.is10) : x = y := by
  rcases x with ⟨xi, xb, xp, xm, xps⟩; rcases y with ⟨yi, yb, yp, ym, yps⟩
  dsimp only at hidx his; subst hidx his
  obtain rfl : xp = yp := xps.trans yps.symm; rfl

instance instDecidableEqTaggedMember {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : DecidableEq (TaggedMember M j hj) :=
  fun x y ↦ if h : x.idx = y.idx ∧ x.is10 = y.is10
    then isTrue (TaggedMember.ext' h.1 h.2)
    else isFalse fun hxy ↦ h (hxy ▸ ⟨rfl, rfl⟩)

/-- Canonical `DyckStep` associated to a `TaggedMember`: `U` (`a`) for `partSet10`, `D` (`b`) for
`partSet01`. -/
def TaggedMember.toDyckStep {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x : TaggedMember M j hj) : DyckStep := if x.is10 then U else D

@[simp]
theorem TaggedMember.toDyckStep_eq_U_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x : TaggedMember M j hj) :
    x.toDyckStep = U ↔ x.is10 = true := by cases hx : x.is10 <;> simp [TaggedMember.toDyckStep, hx]

@[simp]
theorem TaggedMember.toDyckStep_eq_D_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x : TaggedMember M j hj) :
    x.toDyckStep = D ↔ x.is10 = false := by cases hx : x.is10 <;> simp [TaggedMember.toDyckStep, hx]

/-- Descending canonical total order on `TaggedMember M j hj`: larger partial row sum comes first;
on ties, `partSet10` (`is10 = true`) precedes `partSet01` (`is10 = false`); remaining ties break by
smaller row index `idx`. -/
def canonicalOrderLE {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x y : TaggedMember M j hj) : Bool :=
  if x.psum ≠ y.psum then decide (y.psum < x.psum)
  else if x.is10 ≠ y.is10 then x.is10 else decide (x.idx ≤ y.idx)

theorem canonicalOrderLE_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x y : TaggedMember M j hj) :
    canonicalOrderLE x y = if x.psum ≠ y.psum then decide (y.psum < x.psum)
      else if x.is10 ≠ y.is10 then x.is10 else decide (x.idx ≤ y.idx) := rfl

theorem canonicalOrderLE_refl {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x : TaggedMember M j hj) : canonicalOrderLE x x = true := by
  simp [canonicalOrderLE]

theorem canonicalOrderLE_total {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x y : TaggedMember M j hj) :
    canonicalOrderLE x y = true ∨ canonicalOrderLE y x = true := by
  rw [canonicalOrderLE_def, canonicalOrderLE_def]
  by_cases hp : x.psum = y.psum
  · rw [ite_eq_right (not_not.mpr hp), ite_eq_right (not_not.mpr hp.symm)]
    by_cases hb : x.is10 = y.is10
    · rw [ite_eq_right (not_not.mpr hb), ite_eq_right (not_not.mpr hb.symm),
        decide_eq_true_eq, decide_eq_true_eq]; exact le_total x.idx y.idx
    · rw [ite_eq_left hb, ite_eq_left (Ne.symm hb)]
      cases hx : x.is10 <;> cases hy : y.is10 <;> simp_all
  · rw [ite_eq_left hp, ite_eq_left (Ne.symm hp), decide_eq_true_eq, decide_eq_true_eq]
    rcases lt_trichotomy x.psum y.psum with h | h | h
    · exact Or.inr h
    · exact absurd h hp
    · exact Or.inl h

theorem canonicalOrderLE_trans {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} {x y z : TaggedMember M j hj}
    (hxy : canonicalOrderLE x y = true) (hyz : canonicalOrderLE y z = true) :
    canonicalOrderLE x z = true := by
  rw [canonicalOrderLE_def] at hxy hyz ⊢
  by_cases h1 : x.psum = y.psum <;> by_cases h2 : y.psum = z.psum
  · rw [ite_eq_right (not_not.mpr h1)] at hxy; rw [ite_eq_right (not_not.mpr h2)] at hyz
    rw [ite_eq_right (not_not.mpr (h1.trans h2))]
    by_cases b1 : x.is10 = y.is10 <;> by_cases b2 : y.is10 = z.is10
    · rw [ite_eq_right (not_not.mpr b1), decide_eq_true_eq] at hxy
      rw [ite_eq_right (not_not.mpr b2), decide_eq_true_eq] at hyz
      rw [ite_eq_right (not_not.mpr (b1.trans b2)), decide_eq_true_eq]; exact le_trans hxy hyz
    · rw [ite_eq_left b2] at hyz; rw [ite_eq_left (fun h ↦ b2 (b1.symm.trans h)), b1]; exact hyz
    · rw [ite_eq_left b1] at hxy; rw [ite_eq_left (fun h ↦ b1 (h.trans b2.symm))]; exact hxy
    · cases hx : x.is10 <;> cases hy : y.is10 <;> cases hz : z.is10 <;> simp_all
  · rw [ite_eq_left h2, decide_eq_true_eq] at hyz
    have hxz : z.psum < x.psum := h1 ▸ hyz; rw [ite_eq_left hxz.ne', decide_eq_true_eq]; exact hxz
  · rw [ite_eq_left h1, decide_eq_true_eq] at hxy
    have hxz : z.psum < x.psum := h2 ▸ hxy; rw [ite_eq_left hxz.ne', decide_eq_true_eq]; exact hxz
  · rw [ite_eq_left h1, decide_eq_true_eq] at hxy; rw [ite_eq_left h2, decide_eq_true_eq] at hyz
    have hxz : z.psum < x.psum := lt_trans hyz hxy
    rw [ite_eq_left hxz.ne', decide_eq_true_eq]; exact hxz

theorem canonicalOrderLE_antisymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} {x y : TaggedMember M j hj}
    (hxy : canonicalOrderLE x y = true) (hyx : canonicalOrderLE y x = true) : x = y := by
  rw [canonicalOrderLE_def] at hxy hyx
  by_cases hp : x.psum = y.psum
  · rw [ite_eq_right (not_not.mpr hp)] at hxy; rw [ite_eq_right (not_not.mpr hp.symm)] at hyx
    by_cases hb : x.is10 = y.is10
    · rw [ite_eq_right (not_not.mpr hb), decide_eq_true_eq] at hxy
      rw [ite_eq_right (not_not.mpr hb.symm), decide_eq_true_eq] at hyx
      exact TaggedMember.ext' (le_antisymm hxy hyx) hb
    · rw [ite_eq_left hb] at hxy; rw [ite_eq_left (Ne.symm hb)] at hyx
      cases hx : x.is10 <;> cases hy : y.is10 <;> simp_all
  · rw [ite_eq_left hp, decide_eq_true_eq] at hxy
    rw [ite_eq_left (Ne.symm hp), decide_eq_true_eq] at hyx
    exact absurd (lt_trans hxy hyx) (lt_irrefl _)

/-- All tagged members of `partSet10 ∪ partSet01` at stage handover `(j, j + 1)`. -/
def taggedMembersList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : List (TaggedMember M j hj) :=
  (List.finRange n).flatMap fun i ↦
    (if h10 : i ∈ partSet10 M j hj
      then [⟨i, true, partialRowSum M i j, h10, rfl⟩] else []) ++
    (if h01 : i ∈ partSet01 M j hj
      then [⟨i, false, partialRowSum M i j, h01, rfl⟩] else [])

theorem taggedMembersList_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    taggedMembersList M j hj =
      (List.finRange n).flatMap fun i ↦
        (if h10 : i ∈ partSet10 M j hj
          then [⟨i, true, partialRowSum M i j, h10, rfl⟩] else []) ++
        (if h01 : i ∈ partSet01 M j hj
          then [⟨i, false, partialRowSum M i j, h01, rfl⟩] else []) := rfl

theorem mem_taggedMembersList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (x : TaggedMember M j hj) : x ∈ taggedMembersList M j hj := by
  simp only [taggedMembersList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
  refine ⟨x.idx, ?_⟩; cases hx : x.is10
  · right; have h01 : x.idx ∈ partSet01 M j hj := by simpa [hx] using x.mem_spec
    simp only [h01, ↓reduceDIte, List.mem_singleton]; exact TaggedMember.ext' rfl hx
  · left; have h10 : x.idx ∈ partSet10 M j hj := by simpa [hx] using x.mem_spec
    simp only [h10, ↓reduceDIte, List.mem_singleton]; exact TaggedMember.ext' rfl hx

theorem nodup_taggedMembersList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : (taggedMembersList M j hj).Nodup := by
  rw [taggedMembersList, List.nodup_flatMap]
  have hmem_idx : ∀ i (x : TaggedMember M j hj),
      x ∈ (if h10 : i ∈ partSet10 M j hj
            then [⟨i, true, partialRowSum M i j, h10, rfl⟩] else []) ++
          (if h01 : i ∈ partSet01 M j hj
            then [⟨i, false, partialRowSum M i j, h01, rfl⟩] else []) → x.idx = i := by
    intro i x hx; simp only [List.mem_append] at hx
    rcases hx with hx | hx <;> split_ifs at hx <;> simp_all
  refine ⟨fun i _ ↦ ?_, (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_⟩
  · by_cases h10 : i ∈ partSet10 M j hj <;> by_cases h01 : i ∈ partSet01 M j hj
    · exfalso; exact Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj) h10 h01
    all_goals simp [h10, h01]
  · change List.Disjoint _ _; rw [List.disjoint_left]; intro x hx₁ hx₂
    exact hne ((hmem_idx i₁ x hx₁).symm.trans (hmem_idx i₂ x hx₂))

/-- Sorted list of tagged members under `canonicalOrderLE` (via mergeSort). -/
def canonicalMemberList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : List (TaggedMember M j hj) :=
  (taggedMembersList M j hj).mergeSort (fun x y ↦ canonicalOrderLE x y)

theorem mem_canonicalMemberList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (x : TaggedMember M j hj) : x ∈ canonicalMemberList M j hj := by
  rw [canonicalMemberList, List.mem_mergeSort]; exact mem_taggedMembersList M j hj x

theorem nodup_canonicalMemberList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : (canonicalMemberList M j hj).Nodup :=
  (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (nodup_taggedMembersList M j hj)

theorem sorted_canonicalMemberList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    (canonicalMemberList M j hj).Pairwise (fun x y ↦ canonicalOrderLE x y = true) :=
  List.pairwise_mergeSort (le := fun x y : TaggedMember M j hj ↦ canonicalOrderLE x y)
    (fun _ _ _ ↦ canonicalOrderLE_trans)
    (fun a b ↦ Bool.or_eq_true_iff.mpr (canonicalOrderLE_total a b)) (taggedMembersList M j hj)

/-- Canonical `DyckStep` word (`canonicalStepList M j hj : List DyckStep`) at handover `(j, j + 1)`.
Its letters are `U` (`a`) for `partSet10` and `D` (`b`) for `partSet01`, ordered by
`canonicalOrderLE`. -/
def canonicalStepList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : List DyckStep := (canonicalMemberList M j hj).map TaggedMember.toDyckStep

theorem canonicalStepList_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    canonicalStepList M j hj = (canonicalMemberList M j hj).map TaggedMember.toDyckStep := rfl

private theorem count_map_toDyckStep_U {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (L : List (TaggedMember M j hj)) :
    (L.map TaggedMember.toDyckStep).count U = L.countP (fun x ↦ x.is10) := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases hx : x.is10 <;>
      simp [TaggedMember.toDyckStep, hx, List.count_cons_of_ne (by decide : D ≠ U), ih]

private theorem count_map_toDyckStep_D {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (L : List (TaggedMember M j hj)) :
    (L.map TaggedMember.toDyckStep).count D = L.countP (fun x ↦ !x.is10) := by
  induction L with
  | nil => rfl
  | cons x t ih =>
    cases hx : x.is10 <;>
      simp [TaggedMember.toDyckStep, hx, List.count_cons_of_ne (by decide : U ≠ D), ih]

theorem count_U_canonicalStepList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : (canonicalStepList M j hj).count U = (partSet10 M j hj).card := by
  rw [canonicalStepList, count_map_toDyckStep_U, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_canonicalMemberList M j hj).filter _)]
  refine Finset.card_bij (fun x _ ↦ x.idx) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hidx ↦ ?_)
    (fun i hi ↦ ⟨⟨i, true, partialRowSum M i j, hi, rfl⟩, ?_, rfl⟩)
  · simp only [List.mem_toFinset, List.mem_filter] at hx; simpa [hx.2] using x.mem_spec
  · simp only [List.mem_toFinset, List.mem_filter] at hx₁ hx₂
    exact TaggedMember.ext' hidx (hx₁.2.trans hx₂.2.symm)
  · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_canonicalMemberList M j hj _, rfl⟩)

theorem count_D_canonicalStepList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : (canonicalStepList M j hj).count D = (partSet01 M j hj).card := by
  rw [canonicalStepList, count_map_toDyckStep_D, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_canonicalMemberList M j hj).filter _)]
  refine Finset.card_bij (fun x _ ↦ x.idx) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hidx ↦ ?_)
    (fun i hi ↦ ⟨⟨i, false, partialRowSum M i j, hi, rfl⟩, ?_, rfl⟩)
  · simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at hx
    simpa [hx.2] using x.mem_spec
  · simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at hx₁ hx₂
    exact TaggedMember.ext' hidx (hx₁.2.trans hx₂.2.symm)
  · simp only [List.mem_toFinset, List.mem_filter]; exact ⟨mem_canonicalMemberList M j hj _, rfl⟩

/-! ### Dyck list predicate, dual reverse word, and Proposition 3.6(i) -/

/-- A list of `DyckStep`s is a Dyck word (`IsDyckList`) if it has equal counts of `U` and `D` and
every prefix has at least as many `U`s as `D`s. -/
def IsDyckList (w : List DyckStep) : Prop :=
  w.count U = w.count D ∧ ∀ r : ℕ, (w.take r).count D ≤ (w.take r).count U

theorem isDyckList_def (w : List DyckStep) :
    IsDyckList w ↔ w.count U = w.count D ∧ ∀ r : ℕ, (w.take r).count D ≤ (w.take r).count U :=
  Iff.rfl

instance instDecidableIsDyckList (w : List DyckStep) : Decidable (IsDyckList w) :=
  decidable_of_iff (w.count U = w.count D ∧
      ∀ r ∈ List.range (w.length + 1), (w.take r).count D ≤ (w.take r).count U)
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r ↦ if hr : r ≤ w.length
      then h2 r (List.mem_range.mpr (Nat.lt_succ_of_le hr))
      else by rw [List.take_of_length_le (Nat.le_of_not_ge hr), h1]⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1, fun r _ ↦ h2 r⟩⟩

/-- Conversion between `IsDyckList w` and Mathlib's `DyckWord`. -/
def IsDyckList.toDyckWord {w : List DyckStep} (hw : IsDyckList w) : DyckWord := ⟨w, hw.1, hw.2⟩

@[simp]
theorem IsDyckList.toList_toDyckWord {w : List DyckStep} (hw : IsDyckList w) :
    hw.toDyckWord.toList = w := rfl

theorem isDyckList_toList (p : DyckWord) : IsDyckList p.toList :=
  ⟨p.count_U_eq_count_D, p.count_D_le_count_U⟩

/-- Swap `U` and `D` in a `DyckStep`. -/
def flipDyckStep : DyckStep → DyckStep
  | U => D
  | D => U

@[simp] theorem flipDyckStep_U : flipDyckStep U = D := rfl
@[simp] theorem flipDyckStep_D : flipDyckStep D = U := rfl
@[simp] theorem flipDyckStep_flipDyckStep (s : DyckStep) : flipDyckStep (flipDyckStep s) = s := by
  cases s <;> rfl

private theorem count_map_flipDyckStep (w : List DyckStep) :
    (w.map flipDyckStep).count U = w.count D ∧ (w.map flipDyckStep).count D = w.count U := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons s t ih =>
    cases s <;> simp [ih.1, ih.2, List.count_cons_of_ne (by decide : D ≠ U),
      List.count_cons_of_ne (by decide : U ≠ D)]

/-- Dual reverse word `w̄` (`Definition 3.4(vi)`): reverse `w` and swap `U` and `D`. -/
def dualReverseList (w : List DyckStep) : List DyckStep := w.reverse.map flipDyckStep

theorem dualReverseList_def (w : List DyckStep) :
    dualReverseList w = w.reverse.map flipDyckStep := rfl

@[simp]
theorem dualReverseList_dualReverseList (w : List DyckStep) :
    dualReverseList (dualReverseList w) = w := by
  rw [dualReverseList, dualReverseList, List.map_reverse, List.map_map,
    show flipDyckStep ∘ flipDyckStep = _root_.id from funext flipDyckStep_flipDyckStep,
    List.map_id, List.reverse_reverse]

@[simp]
theorem dualReverseList_append (u v : List DyckStep) :
    dualReverseList (u ++ v) = dualReverseList v ++ dualReverseList u := by
  simp [dualReverseList, List.reverse_append, List.map_append]

/-- **Proposition 3.6(i)**: the dual reverse word of a Dyck word is a Dyck word. -/
theorem IsDyckList.dualReverseList {w : List DyckStep} (hw : IsDyckList w) :
    IsDyckList (Papers.arxiv_2104_08905.dualReverseList w) := by
  have hbal : (Papers.arxiv_2104_08905.dualReverseList w).count U =
      (Papers.arxiv_2104_08905.dualReverseList w).count D := by
    rw [dualReverseList_def, (count_map_flipDyckStep _).1, (count_map_flipDyckStep _).2,
      List.count_reverse, List.count_reverse, hw.1]
  refine ⟨hbal, fun r ↦ ?_⟩
  by_cases hr : r ≤ w.length
  · set u := w.take (w.length - r)
    set v := w.drop (w.length - r)
    have huv : u ++ v = w := List.take_append_drop _ _
    have hvr : v.reverse.length = r := by simp [v]; omega
    have htake : (Papers.arxiv_2104_08905.dualReverseList w).take r =
        v.reverse.map flipDyckStep := by
      rw [dualReverseList_def, ← List.map_take, ← huv, List.reverse_append, List.take_left' hvr]
    rw [htake, (count_map_flipDyckStep _).2, (count_map_flipDyckStep _).1,
      List.count_reverse, List.count_reverse]
    have hU : u.count U + v.count U = w.count U := by rw [← List.count_append, huv]
    have hD : u.count D + v.count D = w.count D := by rw [← List.count_append, huv]
    have hu : u.count D ≤ u.count U := hw.2 (w.length - r)
    have hw1 : w.count U = w.count D := hw.1
    omega
  · rw [List.take_of_length_le (by simp [dualReverseList_def]; omega), hbal]

/-! ### Proposition 3.6(ii) and Theorem 3.7: Dyck-word optimality criterion -/

private theorem take_canonicalMemberList_count_U_D {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) (r : ℕ) :
    ((canonicalStepList M j hj).take r).count U =
        ((canonicalMemberList M j hj).take r).countP (fun x ↦ x.is10) ∧
      ((canonicalStepList M j hj).take r).count D =
        ((canonicalMemberList M j hj).take r).countP (fun x ↦ !x.is10) := by
  rw [canonicalStepList, ← List.map_take]
  exact ⟨count_map_toDyckStep_U _, count_map_toDyckStep_D _⟩

private theorem list_filter_split_of_sorted {α : Type*} (le : α → α → Bool) (Q : α → Bool)
    (hmonoQ : ∀ a b, le a b = true → Q b = true → Q a = true) :
    ∀ l : List α, l.Pairwise (fun x y ↦ le x y = true) →
      ∃ r : ℕ, l.take r = l.filter Q ∧ ∀ x ∈ l.drop r, Q x = false := by
  intro l hsorted; induction l with
  | nil => exact ⟨0, rfl, fun _ h ↦ by simp at h⟩
  | cons a t ih =>
    obtain ⟨r, hr_take, hr_drop⟩ := ih (List.pairwise_cons.mp hsorted).2
    have ha_le : ∀ b ∈ t, le a b = true := (List.pairwise_cons.mp hsorted).1
    by_cases ha : Q a = true
    · exact ⟨r + 1, by simp [List.take_succ_cons, ha, hr_take],
        fun x hx ↦ by simpa [List.drop_succ_cons] using hr_drop x hx⟩
    · have hall : ∀ b ∈ a :: t, Q b = false := fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Bool.eq_false_iff.mpr ha
        · exact Bool.eq_false_iff.mpr fun hqb ↦ ha (hmonoQ a b (ha_le b hb) hqb)
      exact ⟨0, (List.filter_eq_nil_iff.mpr (fun b hb ↦ by simp [hall b hb])).symm,
        fun x hx ↦ hall x (by simpa using hx)⟩

private theorem prefix_canonical_eq_filter_threshold {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (hj : j.val + 1 < n) (s : ℤ) :
    ∃ r : ℕ,
      ((canonicalStepList M j hj).take r).count U =
        ((partSet10 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card ∧
      ((canonicalStepList M j hj).take r).count D =
        ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card := by
  let L := canonicalMemberList M j hj
  let Q : TaggedMember M j hj → Bool := fun x ↦ decide (s ≤ x.psum)
  have hmonoQ : ∀ a b, canonicalOrderLE a b = true → Q b = true → Q a = true := by
    intro a b hab hb; simp only [Q, decide_eq_true_eq] at hb ⊢; rw [canonicalOrderLE_def] at hab
    by_cases hp : a.psum = b.psum
    · rwa [hp]
    · rw [ite_eq_left hp, decide_eq_true_eq] at hab; exact le_trans hb hab.le
  obtain ⟨r, hr_take, _⟩ :=
    list_filter_split_of_sorted canonicalOrderLE Q hmonoQ L (sorted_canonicalMemberList M j hj)
  have hnd := nodup_canonicalMemberList M j hj
  refine ⟨r, ?_, ?_⟩
  · rw [(take_canonicalMemberList_count_U_D M j hj r).1, hr_take, List.countP_eq_length_filter,
      List.filter_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    refine Finset.card_bij (fun x _ ↦ x.idx) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hidx ↦ ?_)
      (fun i hi ↦ ⟨⟨i, true, partialRowSum M i j, (Finset.mem_filter.mp hi).1, rfl⟩, ?_, rfl⟩)
    · simp only [Q, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact Finset.mem_filter.mpr
        ⟨by simpa [hx.2.1] using x.mem_spec, by simpa [x.psum_spec] using hx.2.2⟩
    · simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hx₁ hx₂
      exact TaggedMember.ext' hidx (hx₁.2.1.trans hx₂.2.1.symm)
    · simp only [Q, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨mem_canonicalMemberList M j hj _, trivial, (Finset.mem_filter.mp hi).2⟩
  · rw [(take_canonicalMemberList_count_U_D M j hj r).2, hr_take, List.countP_eq_length_filter,
      List.filter_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    refine Finset.card_bij (fun x _ ↦ x.idx) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hidx ↦ ?_)
      (fun i hi ↦ ⟨⟨i, false, partialRowSum M i j, (Finset.mem_filter.mp hi).1, rfl⟩, ?_, rfl⟩)
    · simp only [Q, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hx
      exact Finset.mem_filter.mpr
        ⟨by simpa [hx.2.1] using x.mem_spec, by simpa [x.psum_spec] using hx.2.2⟩
    · simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true'] at hx₁ hx₂
      exact TaggedMember.ext' hidx (hx₁.2.1.trans hx₂.2.1.symm)
    · simp only [Q, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      exact ⟨mem_canonicalMemberList M j hj _, trivial, (Finset.mem_filter.mp hi).2⟩

/-- **Proposition 3.6(ii)**: there exists an optimal assignment mapping at handover `(j, j + 1)`
if and only if `canonicalStepList M j hj` is a Dyck word (`IsDyckList`). -/
theorem exists_optimalAssignment_iff_isDyckList {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsColKUniform k M) {j : Fin n} (hj : j.val + 1 < n) :
    (∃ φ : Fin n ≃. Fin n, IsOptimalAssignment M j hj φ) ↔
      IsDyckList (canonicalStepList M j hj) := by
  rw [exists_optimalAssignment_iff_forall_card_le hM hj, isDyckList_def]
  refine ⟨fun hdom ↦ ⟨?_, fun r ↦ ?_⟩, fun hdyck s ↦ ?_⟩
  · rw [count_U_canonicalStepList, count_D_canonicalStepList]
    exact card_partSet10_eq_card_partSet01 hM j hj
  · rw [(take_canonicalMemberList_count_U_D M j hj r).1,
      (take_canonicalMemberList_count_U_D M j hj r).2]
    let T := (canonicalMemberList M j hj).take r
    let T₀ := T.filter fun x ↦ !x.is10; let T₁ := T.filter fun x ↦ x.is10
    by_cases hT₀ : T₀.toFinset.Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := T₀.toFinset.exists_min_image (fun x ↦ x.psum) hT₀
      let s : ℤ := y₀.psum
      have hy₀_in_T : y₀ ∈ T := (List.mem_filter.mp (List.mem_toFinset.mp hy₀_mem)).1
      have hy₀_false : y₀.is10 = false := by
        simpa using (List.mem_filter.mp (List.mem_toFinset.mp hy₀_mem)).2
      have hT₀_le :
          T₀.length ≤ ((partSet01 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card := by
        rw [← List.toFinset_card_of_nodup (((nodup_canonicalMemberList M j hj).take).filter _)]
        refine Finset.card_le_card_of_injOn (fun x ↦ x.idx)
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hidx ↦ ?_)
        · have hx_false : x.is10 = false := by
            simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
          exact Finset.mem_filter.mpr
            ⟨by simpa [hx_false] using x.mem_spec, by simpa [x.psum_spec] using hy₀_min x hx⟩
        · have hx₁_f : x₁.is10 = false := by
            simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx₁)).2
          have hx₂_f : x₂.is10 = false := by
            simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx₂)).2
          exact TaggedMember.ext' hidx (hx₁_f.trans hx₂_f.symm)
      have h_ord_T : ∀ x ∈ canonicalMemberList M j hj, ∀ y ∈ T,
          canonicalOrderLE x y = true → x ∈ T := fun x hx y hy hxy ↦ by
        have hsorted := sorted_canonicalMemberList M j hj
        rw [← List.take_append_drop r (canonicalMemberList M j hj)] at hsorted hx
        rcases List.mem_append.mp hx with hxT | hxD
        · exact hxT
        · exact canonicalOrderLE_antisymm hxy
            ((List.pairwise_append.mp hsorted).2.2 y hy x hxD) ▸ hy
      have hT₁_ge : ((partSet10 M j hj).filter fun i ↦ s ≤ partialRowSum M i j).card ≤
          T₁.length := by
        rw [← List.toFinset_card_of_nodup (((nodup_canonicalMemberList M j hj).take).filter _)]
        refine Finset.card_le_card_of_injOn
          (fun i ↦ if h : i ∈ partSet10 M j hj
            then ⟨i, true, partialRowSum M i j, h, rfl⟩ else y₀)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        · simp only [Finset.mem_coe, Finset.mem_filter] at hi; dsimp only; split_ifs with h10
          · let x : TaggedMember M j hj := ⟨i, true, partialRowSum M i j, h10, rfl⟩
            have hord : canonicalOrderLE x y₀ = true := by
              rw [canonicalOrderLE_def]; by_cases hne : partialRowSum M i j = y₀.psum
              · rw [ite_eq_right (not_not.mpr hne), ite_eq_left (by simp [x, hy₀_false])]
              · rw [ite_eq_left hne, decide_eq_true_eq]; exact lt_of_le_of_ne hi.2 (Ne.symm hne)
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
            exact ⟨h_ord_T x (mem_canonicalMemberList M j hj x) y₀ hy₀_in_T hord, trivial⟩
          · exact absurd hi.1 h10
        · simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂; dsimp only at h
          split_ifs at h with h1 h2
          · exact congrArg TaggedMember.idx h
          all_goals first | exact absurd hi₂.1 h2 | exact absurd hi₁.1 h1
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      exact hT₀_le.trans ((hdom s).trans hT₁_ge)
    · have hT₀_empty : T₀ = [] := by
        by_contra hne; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil T₀ hne
        exact hT₀ ⟨x, List.mem_toFinset.mpr hx⟩
      rw [List.countP_eq_length_filter]; change T₀.length ≤ _
      rw [hT₀_empty, List.length_nil]; exact Nat.zero_le _
  · obtain ⟨r, hrU, hrD⟩ := prefix_canonical_eq_filter_threshold M j hj s
    rw [← hrD, ← hrU]; exact hdyck.2 r

/-- Lift `canonicalStepList M j hj` directly to Mathlib's `DyckWord` whenever an optimal
assignment mapping exists (or equivalently `IsDyckList (canonicalStepList M j hj)`). -/
def canonicalDyckWord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (h : IsDyckList (canonicalStepList M j hj)) : DyckWord := h.toDyckWord

@[simp]
theorem toList_canonicalDyckWord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) (h : IsDyckList (canonicalStepList M j hj)) :
    (canonicalDyckWord M j hj h).toList = canonicalStepList M j hj := rfl

/-- **Theorem 3.7**: A matrix `M` is `k`-optimal (for `k ≤ n`) if and only if `M` is `k`-uniform
and every canonical word `canonicalStepList M j hj` (`j.val + 1 < n`) is a Dyck word. -/
theorem isOptimalKMatrix_iff_forall_isDyckList_of_le {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} :
    IsOptimalKMatrix k M ↔ IsKUniform k M ∧
      ∀ (j : Fin n) (hj : j.val + 1 < n), IsDyckList (canonicalStepList M j hj) := by
  rw [isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk]
  exact and_congr_right fun hK ↦ forall₂_congr fun j hj ↦
    exists_optimalAssignment_iff_isDyckList hK.isColKUniform hj

/-- **Theorem 3.7 (nonempty `n`)**: `M` is `k`-optimal iff `M` is `k`-uniform and every canonical
word `canonicalStepList M j hj` is a Dyck word. -/
theorem isOptimalKMatrix_iff_forall_isDyckList {n k : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℤ} :
    IsOptimalKMatrix k M ↔ IsKUniform k M ∧
      ∀ (j : Fin n) (hj : j.val + 1 < n), IsDyckList (canonicalStepList M j hj) :=
  ⟨fun hopt ↦ (isOptimalKMatrix_iff_forall_isDyckList_of_le hopt.k_le).mp hopt,
   fun ⟨hK, hd⟩ ↦ (isOptimalKMatrix_iff_forall_isDyckList_of_le hK.k_le).mpr ⟨hK, hd⟩⟩

private def decideIsDyckListGo (bal : ℤ) : List DyckStep → Bool
  | [] => bal == 0
  | U :: t => decideIsDyckListGo (bal + 1) t
  | D :: t => if bal ≤ 0 then false else decideIsDyckListGo (bal - 1) t

/-- Decidable `Bool` optimality check for `IsKUniform k M` implementing Theorem 3.7. -/
@[no_expose]
def decideIsDyckList (w : List DyckStep) : Bool := decideIsDyckListGo 0 w

private theorem decideIsDyckList_go_iff (w : List DyckStep) (bal : ℤ) (hbal : 0 ≤ bal) :
    decideIsDyckListGo bal w = true ↔
      bal + (w.count U : ℤ) = (w.count D : ℤ) ∧
        ∀ r : ℕ, ((w.take r).count D : ℤ) ≤ bal + ((w.take r).count U : ℤ) := by
  have hUD : U ≠ D := by decide
  have hDU : D ≠ U := by decide
  induction w generalizing bal with
  | nil =>
    simp only [decideIsDyckListGo, beq_iff_eq, List.count_nil, Nat.cast_zero, add_zero,
      List.take_nil]
    exact ⟨fun h ↦ ⟨h, fun _ ↦ hbal⟩, fun h ↦ h.1⟩
  | cons s t ih =>
    cases s with
    | U =>
      rw [decideIsDyckListGo]
      exact (ih (bal + 1) (by omega)).trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by
          simp [List.count_cons_of_ne hUD]; omega,
        fun | 0 => by simp [hbal]
            | r + 1 => by
              have := h2 r
              simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hUD]
              omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by
            simp only [List.count_cons_self, List.count_cons_of_ne hUD] at h1; omega,
          fun r ↦ by
            have hr := h2 (r + 1)
            simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hUD] at hr
            omega⟩⟩
    | D =>
      rw [decideIsDyckListGo]
      by_cases hb0 : bal ≤ 0
      · simp only [hb0, ↓reduceIte, Bool.false_eq_true, false_iff]; rintro ⟨_, h2⟩
        have h1 := h2 1
        simp only [List.take_succ_cons, List.take_zero, List.count_cons_self, List.count_nil,
          List.count_cons_of_ne hDU, Nat.cast_zero, add_zero] at h1; omega
      · simp only [hb0, ↓reduceIte]
        exact (ih (bal - 1) (by omega)).trans ⟨fun ⟨h1, h2⟩ ↦ ⟨by
              simp only [List.count_cons_self, List.count_cons_of_ne hDU] at h1 ⊢; omega,
            fun | 0 => by simp [hbal]
                | r + 1 => by
                  have := h2 r
                  simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hDU]
                  omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by
              simp only [List.count_cons_self, List.count_cons_of_ne hDU] at h1; omega,
            fun r ↦ by
              have hr := h2 (r + 1)
              simp only [List.take_succ_cons, List.count_cons_self, List.count_cons_of_ne hDU] at hr
              omega⟩⟩

theorem decideIsDyckList_eq_true_iff (w : List DyckStep) :
    decideIsDyckList w = true ↔ IsDyckList w := by
  rw [decideIsDyckList, decideIsDyckList_go_iff w 0 le_rfl, isDyckList_def]
  simp only [zero_add, Nat.cast_inj, Nat.cast_le]

/-- Decidable `Bool` decision procedure for `k`-optimality of `M`. -/
def decideOptimalKMatrix {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  decide (k ≤ n) &&
    (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦ M i j == 0 || M i j == 1) &&
    (List.finRange n).all (fun i ↦ ∑ j, M i j == (k : ℤ)) &&
    (List.finRange n).all (fun j ↦ ∑ i, M i j == (k : ℤ)) &&
    (List.finRange n).all fun j ↦
      if hj : j.val + 1 < n then decideIsDyckList (canonicalStepList M j hj) else true

theorem decideOptimalKMatrix_eq_true_iff {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    decideOptimalKMatrix k M = true ↔ IsOptimalKMatrix k M := by
  rw [decideOptimalKMatrix]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hk, hbin⟩, hr⟩, hc⟩, hall⟩
    refine (isOptimalKMatrix_iff_forall_isDyckList_of_le hk).mpr
      ⟨⟨fun i j ↦ hbin i j, hr, hc⟩, fun j hj ↦ ?_⟩
    have h := hall j; simp only [hj, ↓reduceDIte, decideIsDyckList_eq_true_iff] at h; exact h
  · intro hopt
    obtain ⟨hK, hall⟩ := (isOptimalKMatrix_iff_forall_isDyckList_of_le hopt.k_le).mp hopt
    refine ⟨⟨⟨⟨hopt.k_le, fun i j ↦ hK.1 i j⟩, hK.2.1⟩, hK.2.2⟩, fun j ↦ ?_⟩
    by_cases hj : j.val + 1 < n
    · simp only [hj, ↓reduceDIte, decideIsDyckList_eq_true_iff]; exact hall j hj
    · simp [hj]

/-- Descending order on `TaggedMember M j hj` obtained by literally reversing the ascending order
where `partSet10` precedes `partSet01` on `|S_i| ≤ |S_{i'}|`: reversing places `partSet01`
(`!x.is10`) before `partSet10` on equal partial row sums. -/
def literalDef33OrderLE {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x y : TaggedMember M j hj) : Bool :=
  if x.psum ≠ y.psum then decide (y.psum < x.psum)
  else if x.is10 ≠ y.is10 then !x.is10 else decide (x.idx ≤ y.idx)

theorem literalDef33OrderLE_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {j : Fin n}
    {hj : j.val + 1 < n} (x y : TaggedMember M j hj) :
    literalDef33OrderLE x y = if x.psum ≠ y.psum then decide (y.psum < x.psum)
      else if x.is10 ≠ y.is10 then !x.is10 else decide (x.idx ≤ y.idx) := rfl

/-- Step word formed by sorting `taggedMembersList M j hj` under `literalDef33OrderLE`. -/
def literalDef33StepList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) : List DyckStep :=
  ((taggedMembersList M j hj).mergeSort (fun x y ↦ literalDef33OrderLE x y)).map
    TaggedMember.toDyckStep

theorem literalDef33StepList_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n)
    (hj : j.val + 1 < n) :
    literalDef33StepList M j hj =
      ((taggedMembersList M j hj).mergeSort (fun x y ↦ literalDef33OrderLE x y)).map
        TaggedMember.toDyckStep := rfl

/-! ### Lemma 3.8, Corollary 3.9, Proposition 3.10, and Examples 3.11 -/

private noncomputable def assignmentOfPartSetEquiv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} (hj : j.val + 1 < n)
    (e : { x : Fin n // x ∈ partSet10 M j hj } ≃ { x : Fin n // x ∈ partSet01 M j hj }) :
    { φ : Fin n ≃. Fin n //
      IsAssignmentMapping M j hj φ ∧ FixesContinuations M j hj φ ∧
        ∀ i (hi : i ∈ partSet10 M j hj), φ i = some (e ⟨i, hi⟩).1 } := by
  classical
  let C₁ := { i : Fin n // i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj }
  let C₂ := { i' : Fin n // i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj }
  let toC₂ : C₁ → C₂ := fun x ↦ if h11 : x.1 ∈ partSet11 M j hj then ⟨x.1, Or.inl h11⟩
    else ⟨(e ⟨x.1, x.2.resolve_left h11⟩).1, Or.inr (e ⟨x.1, x.2.resolve_left h11⟩).2⟩
  let invC₁ : C₂ → C₁ := fun x ↦ if h11 : x.1 ∈ partSet11 M j hj then ⟨x.1, Or.inl h11⟩
    else ⟨(e.symm ⟨x.1, x.2.resolve_left h11⟩).1, Or.inr (e.symm ⟨x.1, x.2.resolve_left h11⟩).2⟩
  have toC₂_inl : ∀ {i} (hi : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj)
      (h11 : i ∈ partSet11 M j hj), toC₂ ⟨i, hi⟩ = ⟨i, Or.inl h11⟩ := fun _ h11 ↦ dite_eq_left h11
  have toC₂_inr : ∀ {i} (hi : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj)
      (h11 : i ∉ partSet11 M j hj),
      toC₂ ⟨i, hi⟩ = ⟨(e ⟨i, hi.resolve_left h11⟩).1, Or.inr (e ⟨i, hi.resolve_left h11⟩).2⟩ :=
    fun _ h11 ↦ dite_eq_right h11
  have invC₁_inl : ∀ {i'} (hi' : i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj)
      (h11 : i' ∈ partSet11 M j hj), invC₁ ⟨i', hi'⟩ = ⟨i', Or.inl h11⟩ :=
    fun _ h11 ↦ dite_eq_left h11
  have invC₁_inr : ∀ {i'} (hi' : i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj)
      (h11 : i' ∉ partSet11 M j hj), invC₁ ⟨i', hi'⟩ =
        ⟨(e.symm ⟨i', hi'.resolve_left h11⟩).1, Or.inr (e.symm ⟨i', hi'.resolve_left h11⟩).2⟩ :=
    fun _ h11 ↦ dite_eq_right h11
  let efull : C₁ ≃ C₂ :=
    { toFun := toC₂, invFun := invC₁
      left_inv := fun ⟨i, hi⟩ ↦ by
        by_cases h11 : i ∈ partSet11 M j hj
        · rw [toC₂_inl hi h11, invC₁_inl (Or.inl h11) h11]
        · have h10 := hi.resolve_left h11
          have hnot : (e ⟨i, h10⟩).1 ∉ partSet11 M j hj := fun hm ↦
            Finset.disjoint_left.mp (disjoint_partSet11_partSet01 M j hj) hm (e ⟨i, h10⟩).2
          rw [toC₂_inr hi h11, invC₁_inr _ hnot]
          exact Subtype.ext (by simp only [Subtype.coe_eta, e.symm_apply_apply])
      right_inv := fun ⟨i', hi'⟩ ↦ by
        by_cases h11 : i' ∈ partSet11 M j hj
        · rw [invC₁_inl hi' h11, toC₂_inl (Or.inl h11) h11]
        · have h01 := hi'.resolve_left h11
          have hnot : (e.symm ⟨i', h01⟩).1 ∉ partSet11 M j hj := fun hm ↦
            Finset.disjoint_left.mp (disjoint_partSet11_partSet10 M j hj) hm (e.symm ⟨i', h01⟩).2
          rw [invC₁_inr hi' h11, toC₂_inr _ hnot]
          exact Subtype.ext (by simp only [Subtype.coe_eta, e.apply_symm_apply]) }
  let φ : Fin n ≃. Fin n :=
    { toFun := fun i ↦ if h : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj
        then some (efull ⟨i, h⟩).1 else none
      invFun := fun i' ↦ if h' : i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj
        then some (efull.symm ⟨i', h'⟩).1 else none
      inv := fun i i' ↦ by
        by_cases hi : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj <;>
          by_cases hi' : i' ∈ partSet11 M j hj ∨ i' ∈ partSet01 M j hj
        · simp only [hi, ↓reduceDIte, hi', Option.some.injEq]
          exact ⟨fun h ↦ congrArg Subtype.val
              ((efull.eq_symm_apply).mp (Subtype.ext h.symm : (⟨i, hi⟩ : C₁) = _)),
            fun h ↦ congrArg Subtype.val
              ((efull.eq_symm_apply).mpr (Subtype.ext h : efull ⟨i, hi⟩ = _)).symm⟩
        · simp only [hi, ↓reduceDIte, hi', Option.some.injEq, reduceCtorEq, false_iff]
          exact fun h ↦ hi' (h ▸ (efull ⟨i, hi⟩).2)
        · simp only [hi, ↓reduceDIte, hi', Option.some.injEq, reduceCtorEq, iff_false]
          exact fun h ↦ hi (h ▸ (efull.symm ⟨i', hi'⟩).2)
        · simp only [hi, ↓reduceDIte, hi', reduceCtorEq] }
  refine ⟨φ, ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun x ↦ ?_, fun i hi10 ↦ ?_⟩
  · change (if h : x ∈ partSet11 M j hj ∨ x ∈ partSet10 M j hj
      then some (efull ⟨x, h⟩).1 else none).isSome = true ↔ M x j = 1
    split_ifs with hx
    · rcases hx with hx11 | hx10 <;>
        [exact iff_of_true rfl ((mem_partSet11 M j hj x).mp hx11).1;
         exact iff_of_true rfl ((mem_partSet10 M j hj x).mp hx10).1]
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; intro hm
      rcases hbin x ⟨j.val + 1, hj⟩ with h0 | h1 <;>
        [exact hx (Or.inr ((mem_partSet10 M j hj x).mpr ⟨hm, h0⟩));
         exact hx (Or.inl ((mem_partSet11 M j hj x).mpr ⟨hm, h1⟩))]
  · change (if h' : y ∈ partSet11 M j hj ∨ y ∈ partSet01 M j hj
      then some (efull.symm ⟨y, h'⟩).1 else none).isSome = true ↔ M y ⟨j.val + 1, hj⟩ = 1
    split_ifs with hy
    · rcases hy with hy11 | hy01 <;>
        [exact iff_of_true rfl ((mem_partSet11 M j hj y).mp hy11).2;
         exact iff_of_true rfl ((mem_partSet01 M j hj y).mp hy01).2]
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; intro hm
      rcases hbin y j with h0 | h1 <;>
        [exact hy (Or.inr ((mem_partSet01 M j hj y).mpr ⟨h0, hm⟩));
         exact hy (Or.inl ((mem_partSet11 M j hj y).mpr ⟨h1, hm⟩))]
  · change (if h : x ∈ partSet11 M j hj ∨ x ∈ partSet10 M j hj
      then some (efull ⟨x, h⟩).1 else none) = some x ↔ M x j = 1 ∧ M x ⟨j.val + 1, hj⟩ = 1
    split_ifs with hx
    · change some (toC₂ ⟨x, hx⟩).1 = some x ↔ M x j = 1 ∧ M x ⟨j.val + 1, hj⟩ = 1
      by_cases h11 : x ∈ partSet11 M j hj
      · rw [toC₂_inl hx h11]; simp [(mem_partSet11 M j hj x).mp h11]
      · have h10 := hx.resolve_left h11; rw [toC₂_inr hx h11, Option.some.injEq]
        exact ⟨fun h ↦ absurd (h ▸ (e ⟨x, h10⟩).2)
            (Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj) h10),
          fun hm ↦ absurd ((mem_partSet11 M j hj x).mpr hm) h11⟩
    · simp only [false_iff, not_and]
      exact fun hm1 hm2 ↦ hx (Or.inl ((mem_partSet11 M j hj x).mpr ⟨hm1, hm2⟩))
  · have hnot11 : i ∉ partSet11 M j hj :=
      Finset.disjoint_left.mp (disjoint_partSet11_partSet10 M j hj).symm hi10
    change (if h : i ∈ partSet11 M j hj ∨ i ∈ partSet10 M j hj
      then some (efull ⟨i, h⟩).1 else none) = some (e ⟨i, hi10⟩).1
    split_ifs with hor
    · exact congrArg (some ∘ Subtype.val) (toC₂_inr hor hnot11)
    · exact absurd (Or.inr hi10) hor

private theorem isOptimalAssignment_of_forall_psum_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} (hj : j.val + 1 < n)
    (hle : ∀ i₁ ∈ partSet10 M j hj, ∀ i₂ ∈ partSet01 M j hj,
      partialRowSum M i₂ j ≤ partialRowSum M i₁ j) :
    ∀ φ : Fin n ≃. Fin n, IsAssignmentMapping M j hj φ →
      FixesContinuations M j hj φ → IsOptimalAssignment M j hj φ := by
  refine fun φ hφ_a hφ_fix ↦ ⟨hφ_a, hφ_fix, fun i i' h ↦ ?_⟩
  rcases eq_or_ne i i' with rfl | hne
  · exact le_rfl
  · have h1 : M i j = 1 := (hφ_a.eq_one_of_eq_some h).1
    have h2 : M i' ⟨j.val + 1, hj⟩ = 1 := (hφ_a.eq_one_of_eq_some h).2
    have hi10 : i ∈ partSet10 M j hj := (mem_partSet10 M j hj i).mpr ⟨h1, by
      rcases hbin i ⟨j.val + 1, hj⟩ with h0 | h1'
      · exact h0
      · exact absurd (Option.some.inj (h.symm.trans ((hφ_fix i).mpr ⟨h1, h1'⟩))) hne.symm⟩
    have hi'01 : i' ∈ partSet01 M j hj := (mem_partSet01 M j hj i').mpr ⟨by
      rcases hbin i' j with h0 | h1'
      · exact h0
      · have hfix := (hφ_fix i').mpr ⟨h1', h2⟩
        exact absurd (Option.some.inj (((φ.eq_some_iff).mpr h).symm.trans
          ((φ.eq_some_iff).mpr hfix))) hne, h2⟩
    exact hle i hi10 i' hi'01

/-- **Lemma 3.8(i)**: every assignment mapping at `(j, j + 1)` is optimal iff
`partialRowSum M i₂ j ≤ partialRowSum M i₁ j` for all `i₁ ∈ partSet10` and `i₂ ∈ partSet01`,
which is equivalent to `canonicalStepList M j hj` having the unsplit form `U^p ++ D^p`. -/
theorem forall_isOptimalAssignment_iff_canonicalList_unsplit {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsColKUniform k M) {j : Fin n} (hj : j.val + 1 < n) :
    (∀ φ : Fin n ≃. Fin n, IsAssignmentMapping M j hj φ →
        FixesContinuations M j hj φ → IsOptimalAssignment M j hj φ) ↔
      canonicalStepList M j hj =
        List.replicate (partSet10 M j hj).card U ++ List.replicate (partSet01 M j hj).card D := by
  have hchar : (∀ φ : Fin n ≃. Fin n, IsAssignmentMapping M j hj φ →
      FixesContinuations M j hj φ → IsOptimalAssignment M j hj φ) ↔
      ∀ i₁ ∈ partSet10 M j hj, ∀ i₂ ∈ partSet01 M j hj,
        partialRowSum M i₂ j ≤ partialRowSum M i₁ j := by
    refine ⟨fun hall i₁ hi₁ i₂ hi₂ ↦ ?_, isOptimalAssignment_of_forall_psum_le hM.1 hj⟩
    let A := { x : Fin n // x ∈ partSet10 M j hj }; let B := { x : Fin n // x ∈ partSet01 M j hj }
    have hcard_eq : Fintype.card A = Fintype.card B := by
      simp only [A, B, Fintype.card_coe]; exact card_partSet10_eq_card_partSet01 hM j hj
    classical
    let e₀ : A ≃ B := Fintype.equivOfCardEq hcard_eq
    let e : A ≃ B := Equiv.trans e₀ (Equiv.swap (e₀ ⟨i₁, hi₁⟩) ⟨i₂, hi₂⟩)
    obtain ⟨φ, hφ_a, hφ_fix, hφ_map⟩ := assignmentOfPartSetEquiv hM.1 hj e
    exact (hall φ hφ_a hφ_fix).2.2 i₁ i₂ (by simpa [e] using hφ_map i₁ hi₁)
  rw [hchar]
  have hsplit_len : ∀ w : List DyckStep, w.length = w.count U + w.count D := fun w ↦ by
    induction w with | nil => rfl | cons s t ih => cases s <;> simp [ih] <;> omega
  have hlist_eq_rep : ∀ w : List DyckStep, (w.take (w.count U)).count D = 0 →
      w = List.replicate (w.count U) U ++ List.replicate (w.count D) D := fun w hw ↦ by
    have htake_len : (w.take (w.count U)).length = w.count U := by
      rw [List.length_take, min_eq_left (by rw [hsplit_len]; omega)]
    have hdrop_len : (w.drop (w.count U)).length = w.count D := by
      rw [List.length_drop, hsplit_len]; omega
    have htake_U : w.take (w.count U) = List.replicate (w.count U) U :=
      List.eq_replicate_iff.mpr ⟨htake_len, fun a ha ↦ by
        cases a with | U => rfl | D => exfalso; have := List.count_pos_iff.mpr ha; omega⟩
    have hdrop_U : (w.drop (w.count U)).count U = 0 := by
      have heq := congrArg (List.count U) (List.take_append_drop (w.count U) w)
      rw [List.count_append, htake_U, List.count_replicate] at heq
      simp only [beq_self_eq_true, ↓reduceIte] at heq; omega
    have hdrop_D : w.drop (w.count U) = List.replicate (w.count D) D :=
      List.eq_replicate_iff.mpr ⟨hdrop_len, fun a ha ↦ by
        cases a with | U => exfalso; have := List.count_pos_iff.mpr ha; omega | D => rfl⟩
    exact (List.take_append_drop (w.count U) w).symm.trans (by rw [htake_U, hdrop_D])
  have hex_countP : ∀ (p : TaggedMember M j hj → Bool) (l : List (TaggedMember M j hj)),
      0 < l.countP p → ∃ a ∈ l, p a = true := fun p l hl ↦ by
    induction l with
    | nil => simp at hl
    | cons a t ih =>
      by_cases ha : p a = true
      · exact ⟨a, List.mem_cons_self, ha⟩
      · simp only [List.countP_cons, Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte,
          add_zero] at hl
        obtain ⟨b, hb, hpb⟩ := ih hl; exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩
  constructor
  · intro hall
    have hU : ∀ x ∈ canonicalMemberList M j hj, x.is10 = true →
        ∀ y ∈ canonicalMemberList M j hj, y.is10 = false → canonicalOrderLE x y = true := by
      intro x _ hx10 y _ hy0
      have hle := hall x.idx (by simpa [hx10] using x.mem_spec) y.idx
        (by simpa [hy0] using y.mem_spec)
      simp only [canonicalOrderLE, hx10, hy0, ne_eq, Bool.true_eq_false,
        not_false_eq_true, ↓reduceIte]
      by_cases hp : x.psum = y.psum
      · simp [hp]
      · rw [x.psum_spec, y.psum_spec] at hp ⊢; simp [hp, lt_of_le_of_ne hle (Ne.symm hp)]
    have hnoD : ((canonicalStepList M j hj).take (partSet10 M j hj).card).count D = 0 := by
      rw [← count_U_canonicalStepList M j hj]; by_contra hpos
      let r := (canonicalStepList M j hj).count U
      have hr_le : r ≤ (canonicalMemberList M j hj).length := by
        dsimp [r]; rw [canonicalStepList_def, ← List.length_map TaggedMember.toDyckStep]
        exact List.count_le_length
      have hD_pos : 0 < ((canonicalMemberList M j hj).take r).countP (fun x ↦ !x.is10) := by
        rw [← (take_canonicalMemberList_count_U_D M j hj r).2]; exact Nat.pos_of_ne_zero hpos
      have hdrop_has_U : 0 < ((canonicalMemberList M j hj).drop r).countP (fun x ↦ x.is10) := by
        have hsum : ((canonicalMemberList M j hj).take r).countP (fun x ↦ x.is10) +
            ((canonicalMemberList M j hj).drop r).countP (fun x ↦ x.is10) =
            (canonicalMemberList M j hj).countP (fun x ↦ x.is10) := by
          rw [← List.countP_append, List.take_append_drop]
        have htot : (canonicalMemberList M j hj).countP (fun x ↦ x.is10) = r := by
          have h := (take_canonicalMemberList_count_U_D M j hj
            (canonicalMemberList M j hj).length).1
          rw [List.take_of_length_le le_rfl,
            List.take_of_length_le (by rw [canonicalStepList_def, List.length_map])] at h
          exact h.symm
        have htake_sum : ((canonicalMemberList M j hj).take r).countP (fun x ↦ x.is10) +
            ((canonicalMemberList M j hj).take r).countP (fun x ↦ !x.is10) =
            ((canonicalMemberList M j hj).take r).length := by
          clear hD_pos htot hsum; generalize ((canonicalMemberList M j hj).take r) = T
          induction T with | nil => rfl | cons a t ih => cases ha : a.is10 <;> simp [ha] <;> omega
        rw [List.length_take, min_eq_left hr_le] at htake_sum; omega
      obtain ⟨y, hy_take, hy_false⟩ := hex_countP (fun x ↦ !x.is10) _ hD_pos
      obtain ⟨x, hx_drop, hx_true⟩ := hex_countP (fun x ↦ x.is10) _ hdrop_has_U
      have hsort := sorted_canonicalMemberList M j hj
      rw [← List.take_append_drop r (canonicalMemberList M j hj)] at hsort
      have hyx := (List.pairwise_append.mp hsort).2.2 y hy_take x hx_drop
      have hxy := hU x (List.mem_of_mem_drop hx_drop) (by simpa using hx_true)
        y (List.mem_of_mem_take hy_take) (by simpa using hy_false)
      have : x.is10 = y.is10 := congrArg TaggedMember.is10 (canonicalOrderLE_antisymm hxy hyx)
      simp_all
    have hrep := hlist_eq_rep (canonicalStepList M j hj)
      (by rwa [count_U_canonicalStepList M j hj])
    rwa [count_U_canonicalStepList M j hj, count_D_canonicalStepList M j hj] at hrep
  · intro heq i₁ hi₁ i₂ hi₂; by_contra hlt
    let x : TaggedMember M j hj := ⟨i₁, true, partialRowSum M i₁ j, hi₁, rfl⟩
    let y : TaggedMember M j hj := ⟨i₂, false, partialRowSum M i₂ j, hi₂, rfl⟩
    have hsort := sorted_canonicalMemberList M j hj
    have hlt' : partialRowSum M i₁ j < partialRowSum M i₂ j := not_le.mp hlt
    have hyx : canonicalOrderLE y x = true := by simp [canonicalOrderLE, y, x, hlt'.ne', hlt']
    obtain ⟨idx_y, hy_lt, hy_get⟩ := List.mem_iff_getElem.mp (mem_canonicalMemberList M j hj y)
    obtain ⟨idx_x, hx_lt, hx_get⟩ := List.mem_iff_getElem.mp (mem_canonicalMemberList M j hj x)
    have hidx_yx : idx_y < idx_x := by
      rcases lt_trichotomy idx_y idx_x with h | h | h
      · exact h
      · exfalso; have : y = x := hy_get.symm.trans (by subst h; exact hx_get)
        have h10 : y.is10 = x.is10 := congrArg TaggedMember.is10 this; simp [y, x] at h10
      · exfalso; have hrel := List.pairwise_iff_getElem.mp hsort idx_x idx_y hx_lt hy_lt h
        have h10 : x.is10 = y.is10 := congrArg TaggedMember.is10
          (canonicalOrderLE_antisymm (hx_get ▸ hy_get ▸ hrel) hyx); simp [x, y] at h10
    have hstep_y : (canonicalStepList M j hj)[idx_y]'(by
        rw [canonicalStepList_def, List.length_map]; exact hy_lt) = D := by
      simp [canonicalStepList_def, hy_get, y, TaggedMember.toDyckStep]
    have hstep_x : (canonicalStepList M j hj)[idx_x]'(by
        rw [canonicalStepList_def, List.length_map]; exact hx_lt) = U := by
      simp [canonicalStepList_def, hx_get, x, TaggedMember.toDyckStep]
    let p := (partSet10 M j hj).card
    have hstep_y' : (List.replicate p U ++ List.replicate (partSet01 M j hj).card D)[idx_y]'(by
        rw [← heq, canonicalStepList_def, List.length_map]; exact hy_lt) = D := by
      simpa [heq] using hstep_y
    have hstep_x' : (List.replicate p U ++ List.replicate (partSet01 M j hj).card D)[idx_x]'(by
        rw [← heq, canonicalStepList_def, List.length_map]; exact hx_lt) = U := by
      simpa [heq] using hstep_x
    by_cases hxp : idx_x < p
    · rw [List.getElem_append_left (by simp [p, hidx_yx.trans hxp]),
        List.getElem_replicate] at hstep_y'; cases hstep_y'
    · rw [List.getElem_append_right (by simp [p]; omega),
        List.getElem_replicate] at hstep_x'; cases hstep_x'

/-- **Lemma 3.8(ii), first part**: for `j ∈ {0, 1, n - 3, n - 2}`, every assignment mapping at
handover `(j, j + 1)` is optimal. -/
theorem isOptimalAssignment_of_boundary_j {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) {j : Fin n} (hj : j.val + 1 < n)
    (hb : j.val = 0 ∨ j.val = 1 ∨ j.val + 3 = n ∨ j.val + 2 = n) :
    ∀ φ : Fin n ≃. Fin n, IsAssignmentMapping M j hj φ →
      FixesContinuations M j hj φ → IsOptimalAssignment M j hj φ := by
  refine isOptimalAssignment_of_forall_psum_le hM.1 hj fun i₁ hi₁ i₂ hi₂ ↦ ?_
  have hi₁' := (mem_partSet10 M j hj i₁).mp hi₁; have hi₂' := (mem_partSet01 M j hj i₂).mp hi₂
  rcases hb with h0 | h1 | hn3 | hn2
  · rw [partialRowSum_zero M i₁ h0, hi₁'.1, partialRowSum_zero M i₂ h0, hi₂'.1]; omega
  · have h0_lt : (⟨0, by omega⟩ : Fin n).val + 1 < n := by simp; omega
    have hstep1 := partialRowSum_step M i₁ h0_lt; have hstep2 := partialRowSum_step M i₂ h0_lt
    have h0z1 := partialRowSum_zero M i₁ (j := ⟨0, by omega⟩) rfl
    have h0z2 := partialRowSum_zero M i₂ (j := ⟨0, by omega⟩) rfl
    have h1j : (⟨(⟨0, by omega⟩ : Fin n).val + 1, h0_lt⟩ : Fin n) = j := Fin.ext (by simp [h1])
    rw [h1j, h0z1] at hstep1; rw [h1j, h0z2] at hstep2
    have := hM.1.nonneg i₁ ⟨0, by omega⟩; have := hM.1.le_one i₂ ⟨0, by omega⟩; omega
  · have h1 := partialRowSum_ge_rowSum_sub hM.1 i₁ j; rw [hM.isRowKUniform.rowSum i₁] at h1
    have h2 := partialRowSum_step M i₂ hj
    have hle_k := partialRowSum_le_k hM.isRowKUniform i₂ ⟨j.val + 1, hj⟩; rw [h2, hi₂'.2] at hle_k
    have hstep1 := partialRowSum_step M i₁ hj; rw [hi₁'.2, add_zero] at hstep1
    have hge2 := partialRowSum_ge_rowSum_sub hM.1 i₁ ⟨j.val + 1, hj⟩
    rw [hM.isRowKUniform.rowSum i₁, show ((⟨j.val + 1, hj⟩ : Fin n).val : ℤ) = j.val + 1 from rfl]
      at hge2
    omega
  · have : NeZero n := ⟨by omega⟩
    have hstep1 := partialRowSum_step M i₁ hj; have hstep2 := partialRowSum_step M i₂ hj
    have hlast : (⟨j.val + 1, hj⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp; omega
    have hlast1 : partialRowSum M i₁ ⟨j.val + 1, hj⟩ = k := by
      rw [hlast]; simpa [partialRowSum_last M i₁] using hM.isRowKUniform.rowSum i₁
    have hlast2 : partialRowSum M i₂ ⟨j.val + 1, hj⟩ = k := by
      rw [hlast]; simpa [partialRowSum_last M i₂] using hM.isRowKUniform.rowSum i₂
    rw [hlast1, hi₁'.2, add_zero] at hstep1; rw [hlast2, hi₂'.2] at hstep2; omega

/-- **Lemma 3.8(ii), second part**: for `k ≤ 2` or `n - 2 ≤ k`, every assignment mapping at
every handover `(j, j + 1)` is optimal. -/
theorem isOptimalAssignment_of_boundary_k {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) {j : Fin n} (hj : j.val + 1 < n) (hk : k ≤ 2 ∨ n ≤ k + 2) :
    ∀ φ : Fin n ≃. Fin n, IsAssignmentMapping M j hj φ →
      FixesContinuations M j hj φ → IsOptimalAssignment M j hj φ := by
  refine isOptimalAssignment_of_forall_psum_le hM.1 hj fun i₁ hi₁ i₂ hi₂ ↦ ?_
  have hi₁' := (mem_partSet10 M j hj i₁).mp hi₁; have hi₂' := (mem_partSet01 M j hj i₂).mp hi₂
  rcases hk with hk2 | hkn
  · have hj_mem : j ∈ Finset.Iic j := Finset.mem_Iic.mpr le_rfl
    have hpos : partialRowSum M i₁ j = ∑ l ∈ (Finset.Iic j).erase j, M i₁ l + M i₁ j := by
      rw [partialRowSum_def, add_comm, Finset.add_sum_erase _ _ hj_mem]
    have hge : 1 ≤ partialRowSum M i₁ j := by
      linarith [hi₁'.1, Finset.sum_nonneg fun l (_ : l ∈ (Finset.Iic j).erase j) ↦ hM.1.nonneg i₁ l]
    have hstep := partialRowSum_step M i₂ hj
    have hlek := partialRowSum_le_k hM.isRowKUniform i₂ ⟨j.val + 1, hj⟩
    rw [hstep, hi₂'.2] at hlek; omega
  · have hstep := partialRowSum_step M i₁ hj; rw [hi₁'.2, add_zero] at hstep
    have hsub := partialRowSum_ge_rowSum_sub hM.1 i₁ ⟨j.val + 1, hj⟩
    rw [hM.isRowKUniform.rowSum i₁, show ((⟨j.val + 1, hj⟩ : Fin n).val : ℤ) = j.val + 1 from rfl]
      at hsub
    have hj_mem : j ∈ Finset.Iic j := Finset.mem_Iic.mpr le_rfl
    have hpos : partialRowSum M i₂ j = ∑ l ∈ (Finset.Iic j).erase j, M i₂ l + M i₂ j := by
      rw [partialRowSum_def, add_comm, Finset.add_sum_erase _ _ hj_mem]
    have hsum : ∑ l ∈ (Finset.Iic j).erase j, M i₂ l ≤
        ∑ _l ∈ (Finset.Iic j).erase j, (1 : ℤ) := Finset.sum_le_sum fun l _ ↦ hM.1.le_one i₂ l
    rw [Finset.sum_const, Finset.card_erase_of_mem hj_mem, Fin.card_Iic,
      nsmul_eq_mul, mul_one] at hsum
    have hcard : ((j.val + 1 - 1 : ℕ) : ℤ) = (j.val : ℤ) := by omega
    linarith [hi₂'.1]

private noncomputable def someAssignment {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) {j : Fin n} (hj : j.val + 1 < n) :
    { φ : Fin n ≃. Fin n // IsAssignmentMapping M j hj φ ∧ FixesContinuations M j hj φ } := by
  have hcard_eq : Fintype.card { x : Fin n // x ∈ partSet10 M j hj } =
      Fintype.card { x : Fin n // x ∈ partSet01 M j hj } := by
    simp only [Fintype.card_coe]; exact card_partSet10_eq_card_partSet01 hM.isColKUniform j hj
  classical
  obtain ⟨φ, ha, hf, _⟩ := assignmentOfPartSetEquiv hM.1 hj (Fintype.equivOfCardEq hcard_eq)
  exact ⟨φ, ha, hf⟩

private theorem exists_optimalAssignment_of_kUniform_boundary {n k : ℕ}
    (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsKUniform k M)
    (hcrit : ∀ (j : Fin n) (_hj : j.val + 1 < n),
      (j.val = 0 ∨ j.val = 1 ∨ j.val + 3 = n ∨ j.val + 2 = n) ∨ (k ≤ 2 ∨ n ≤ k + 2)) :
    IsOptimalKMatrix k M := by
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mpr ⟨hM, fun j hj ↦ ?_⟩
  obtain ⟨φ, ha, hf⟩ := someAssignment hM hj
  rcases hcrit j hj with hb | hkb
  · exact ⟨φ, isOptimalAssignment_of_boundary_j hM hj hb φ ha hf⟩
  · exact ⟨φ, isOptimalAssignment_of_boundary_k hM hj hkb φ ha hf⟩

/-- **Corollary 3.9(i)**: every `k`-uniform `n × n` matrix with `n ≤ 5` (and `k ≤ n`) is optimal. -/
theorem isKUniform_optimal_of_n_le_five {n k : ℕ} (hn : n ≤ 5) (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsKUniform k M) : IsOptimalKMatrix k M :=
  exists_optimalAssignment_of_kUniform_boundary hk hM fun j _hj ↦ Or.inl (by omega)

/-- Concrete `4 × 4` `2`-uniform optimal matrix witnessing that under `literalDef33OrderLE`
(`partSet01` preceding `partSet10` on equal partial sums), an optimal scheme with an optimal
assignment mapping at handover `j = 1` produces `[D, U]` (not a Dyck word), whereas
`canonicalStepList` produces `[U, D]` (a Dyck word). -/
theorem def3_3_iii_literal_reverse_erratum_counterexample :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℤ),
      let j : Fin 4 := ⟨1, by decide⟩; let hj : j.val + 1 < 4 := by decide
      IsKUniform 2 M ∧ IsOptimalKMatrix 2 M ∧ (∃ φ : Fin 4 ≃. Fin 4, IsOptimalAssignment M j hj φ) ∧
        canonicalStepList M j hj = [U, D] ∧ IsDyckList (canonicalStepList M j hj) ∧
        literalDef33StepList M j hj = [D, U] ∧ ¬ IsDyckList (literalDef33StepList M j hj) := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦
    if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 2)) ∨ (i.val = 1 ∧ (j.val = 1 ∨ j.val = 3)) ∨
       (i.val = 2 ∧ (j.val = 0 ∨ j.val = 3)) ∨ (i.val = 3 ∧ (j.val = 1 ∨ j.val = 2))
    then 1 else 0
  let j : Fin 4 := ⟨1, by decide⟩
  have hj : j.val + 1 < 4 := by decide
  have hK : IsKUniform 2 M := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      [fin_cases i <;> fin_cases j <;> decide; fin_cases i <;> decide; fin_cases j <;> decide]
  have hopt : IsOptimalKMatrix 2 M := isKUniform_optimal_of_n_le_five (by omega) (by omega) hK
  have hex := (isOptimalKMatrix_iff_exists_optimalAssignment.mp hopt).2 j hj
  have hp10 : partSet10 M j hj = {1} := by ext i; fin_cases i <;> simp [M, j]
  have hp01 : partSet01 M j hj = {0} := by ext i; fin_cases i <;> simp [M, j]
  have hcan : canonicalStepList M j hj = [U, D] := by
    simpa [hp10, hp01] using (forall_isOptimalAssignment_iff_canonicalList_unsplit
      hK.isColKUniform hj).mp (isOptimalAssignment_of_boundary_j hK hj (Or.inr (Or.inl rfl)))
  have hIic : Finset.Iic j = {0, 1} := by ext l; fin_cases l <;> decide
  have hp0 : partialRowSum M 0 j = 1 := by rw [partialRowSum_def, hIic]; decide
  have hp1 : partialRowSum M 1 j = 1 := by rw [partialRowSum_def, hIic]; decide
  let y₀ : TaggedMember M j hj := ⟨0, false, 1, by simp [hp01], hp0.symm⟩
  let x₁ : TaggedMember M j hj := ⟨1, true, 1, by simp [hp10], hp1.symm⟩
  have hz_mem : ∀ z : TaggedMember M j hj, z = y₀ ∨ z = x₁ := fun z ↦ by
    cases hb : z.is10
    · exact Or.inl (TaggedMember.ext'
        (Finset.mem_singleton.mp (hp01 ▸ (by simpa [hb] using z.mem_spec))) hb)
    · exact Or.inr (TaggedMember.ext'
        (Finset.mem_singleton.mp (hp10 ▸ (by simpa [hb] using z.mem_spec))) hb)
  set L' := (taggedMembersList M j hj).mergeSort (fun a b ↦ literalDef33OrderLE a b)
  have hnodup : L'.Nodup :=
    (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (nodup_taggedMembersList M j hj)
  have hyL : y₀ ∈ L' := List.mem_mergeSort.mpr (mem_taggedMembersList M j hj y₀)
  have hxL : x₁ ∈ L' := List.mem_mergeSort.mpr (mem_taggedMembersList M j hj x₁)
  have hpair : L'.Pairwise (fun a b ↦ literalDef33OrderLE a b = true) :=
    List.pairwise_mergeSort (le := fun a b : TaggedMember M j hj ↦ literalDef33OrderLE a b)
      (fun a b c hab hbc ↦ by
        rcases hz_mem a with rfl | rfl <;> rcases hz_mem b with rfl | rfl <;>
          rcases hz_mem c with rfl | rfl <;> simp_all [literalDef33OrderLE, y₀, x₁])
      (fun a b ↦ by
        rcases hz_mem a with rfl | rfl <;> rcases hz_mem b with rfl | rfl <;>
          simp [literalDef33OrderLE, y₀, x₁])
      (taggedMembersList M j hj)
  have hL' : L' = [y₀, x₁] := by
    match L', hnodup, hyL, hxL, hpair with
    | [], _, hyL, _, _ => simp at hyL
    | [a], _, hyL, hxL, _ =>
      rw [List.mem_singleton] at hyL hxL
      exact absurd (congrArg TaggedMember.is10 (hyL.trans hxL.symm)) (by simp [y₀, x₁])
    | [a, b], hnodup, _, _, hpair =>
      rcases hz_mem a with rfl | rfl <;> rcases hz_mem b with rfl | rfl
      · simp at hnodup
      · rfl
      · simp [literalDef33OrderLE, y₀, x₁] at hpair
      · simp at hnodup
    | a :: b :: c :: _, hnodup, _, _, _ =>
      rcases hz_mem a with rfl | rfl <;> rcases hz_mem b with rfl | rfl <;>
        rcases hz_mem c with rfl | rfl <;> simp at hnodup
  have hlit : literalDef33StepList M j hj = [D, U] := by
    change L'.map TaggedMember.toDyckStep = [D, U]; rw [hL']; rfl
  exact ⟨M, hK, hopt, hex, hcan, by rw [hcan]; decide, hlit, by rw [hlit]; decide⟩

/-- Concrete `4 × 4` `2`-uniform optimal matrix `M = diag(1_{2×2}, 1_{2×2})` witnessing that
without `FixesContinuations` (`Condition (1)` of Theorem 3.2), literal Lemma 3.8(i)–(ii) fails:
at `j = 0` (`k = 2`), `canonicalStepList M j hj = [] = U^0 ++ D^0`, yet the assignment mapping
swapping rows `0 ↔ 1` inside `partSet11` is not optimal. -/
theorem lemma3_8_erratum_counterexample :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℤ) (φ : Fin 4 ≃. Fin 4),
      let j : Fin 4 := ⟨0, by decide⟩; let hj : j.val + 1 < 4 := by decide
      IsKUniform 2 M ∧ IsOptimalKMatrix 2 M ∧
        canonicalStepList M j hj =
          List.replicate (partSet10 M j hj).card U ++
            List.replicate (partSet01 M j hj).card D ∧
        IsAssignmentMapping M j hj φ ∧ ¬ IsOptimalAssignment M j hj φ := by
  let M : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j ↦ if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then 1 else 0
  let j : Fin 4 := ⟨0, by decide⟩
  have hj : j.val + 1 < 4 := by decide
  let φ : Fin 4 ≃. Fin 4 :=
    { toFun := fun i ↦ if i.val < 2 then some ⟨1 - i.val, by omega⟩ else none
      invFun := fun i ↦ if i.val < 2 then some ⟨1 - i.val, by omega⟩ else none
      inv := fun i i' ↦ by fin_cases i <;> fin_cases i' <;> decide }
  have hK : IsKUniform 2 M := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      [fin_cases i <;> fin_cases j <;> decide; fin_cases i <;> decide; fin_cases j <;> decide]
  have hopt : IsOptimalKMatrix 2 M := isKUniform_optimal_of_n_le_five (by omega) (by omega) hK
  have hp10 : partSet10 M j hj = ∅ := by ext i; fin_cases i <;> simp [M, j]
  have hp01 : partSet01 M j hj = ∅ := by ext i; fin_cases i <;> simp [M, j]
  have hcan : canonicalStepList M j hj =
      List.replicate (partSet10 M j hj).card U ++
        List.replicate (partSet01 M j hj).card D := by
    simpa [hp10, hp01] using (forall_isOptimalAssignment_iff_canonicalList_unsplit
      hK.isColKUniform hj).mp (isOptimalAssignment_of_boundary_j hK hj (Or.inl rfl))
  have ha : IsAssignmentMapping M j hj φ := by
    refine ⟨fun i ↦ ?_, fun i' ↦ ?_⟩ <;>
      [fin_cases i <;> simp [M, j, φ]; fin_cases i' <;> simp [M, j, φ] <;> rfl]
  have hnot : ¬ IsOptimalAssignment M j hj φ := by
    intro hoptφ
    have hfix := (hoptφ.2.1 0).mpr (by simp [M, j] : M 0 j = 1 ∧ M 0 ⟨j.val + 1, hj⟩ = 1)
    have hval : φ 0 = some 1 := rfl
    rw [hval] at hfix; cases hfix
  exact ⟨M, φ, hK, hopt, hcan, ha, hnot⟩

/-- **Corollary 3.9(ii)**: if a `k`-uniform matrix `M` (with `k ≤ n`) is not `k`-optimal, then
`3 ≤ k` and `k ≤ n - 3`. -/
theorem three_le_k_and_le_sub_three_of_not_optimal {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsKUniform k M) (hnot : ¬ IsOptimalKMatrix k M) :
    3 ≤ k ∧ k ≤ n - 3 :=
  by_contra fun h ↦
    hnot (exists_optimalAssignment_of_kUniform_boundary hk hM fun _ _ ↦ Or.inr (by omega))

/-- **Lemma 3.8(ii) / Corollary 3.9(iii)**: replacing the first two columns `(0, 1)` of a
`k`-uniform matrix with any pair of binary columns preserving `k`-uniformity preserves
`k`-optimality. -/
theorem isOptimalKMatrix_replace_cols_zero_one {n k : ℕ} (hk : k ≤ n)
    {M M' : Matrix (Fin n) (Fin n) ℤ} (hM' : IsKUniform k M')
    (hagree : ∀ i (j : Fin n), 2 ≤ j.val → M' i j = M i j) (hopt : IsOptimalKMatrix k M) :
    IsOptimalKMatrix k M' := by
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mpr ⟨hM', fun j hj ↦ ?_⟩
  by_cases hj2 : j.val < 2
  · obtain ⟨φ, ha, hf⟩ := someAssignment hM' hj
    exact ⟨φ, isOptimalAssignment_of_boundary_j hM' hj (by omega) φ ha hf⟩
  · have hM_opt := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mp hopt
    obtain ⟨φ, hφ⟩ := hM_opt.2 j hj
    have hpart_eq : ∀ i, M' i j = M i j ∧ M' i ⟨j.val + 1, hj⟩ = M i ⟨j.val + 1, hj⟩ :=
      fun i ↦ ⟨hagree i j (by omega), hagree i ⟨j.val + 1, hj⟩ (by change 2 ≤ j.val + 1; omega)⟩
    have hpsum_eq : ∀ i, partialRowSum M' i j = partialRowSum M i j := fun i ↦ by
      have hsplit : ∀ A : Matrix (Fin n) (Fin n) ℤ,
          ∑ l : Fin n, A i l = partialRowSum A i j + ∑ l ∈ (Finset.Iic j)ᶜ, A i l :=
        fun A ↦ by rw [partialRowSum_def, Finset.sum_add_sum_compl]
      have htail : ∑ l ∈ (Finset.Iic j)ᶜ, M' i l = ∑ l ∈ (Finset.Iic j)ᶜ, M i l :=
        Finset.sum_congr rfl fun l hl ↦ hagree i l (by
          simp only [Finset.mem_compl, Finset.mem_Iic, Fin.not_le, Fin.lt_def] at hl; omega)
      linarith [hM_opt.1.rowSum i, hM'.rowSum i, hsplit M, hsplit M']
    exact ⟨φ, ⟨fun i ↦ by rw [hφ.1.1 i, (hpart_eq i).1],
      fun i' ↦ by rw [hφ.1.2 i', (hpart_eq i').2]⟩,
      fun i ↦ by rw [hφ.2.1 i, (hpart_eq i).1, (hpart_eq i).2],
      fun i i' h ↦ by rw [hpsum_eq i, hpsum_eq i']; exact hφ.2.2 i i' h⟩

/-- **Corollary 3.9(iii), first swap**: swapping columns `0` and `1` of a `k`-optimal matrix
preserves `k`-optimality. -/
theorem isOptimalKMatrix_swapCols_zero_one {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) (h01 : 1 < n) :
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, h01⟩
    IsOptimalKMatrix k (Matrix.of fun i j ↦ M i (σ j)) := by
  intro σ; have hK := hopt.isKUniform
  have hK' : IsKUniform k (Matrix.of fun i j ↦ M i (σ j)) := ⟨fun i j ↦ hK.1 i (σ j),
    fun i ↦ by simpa using (Equiv.sum_comp σ (fun j ↦ M i j)).trans (hK.rowSum i),
    fun j ↦ hK.colSum (σ j)⟩
  refine isOptimalKMatrix_replace_cols_zero_one hopt.k_le hK' (fun i j hj ↦ ?_) hopt
  rw [Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))]

/-- **Corollary 3.9(iii), second swap**: replacing the last two columns `(n - 2, n - 1)` of a
`k`-uniform matrix preserving `k`-uniformity preserves `k`-optimality. -/
theorem isOptimalKMatrix_replace_cols_last_two {n k : ℕ} (hk : k ≤ n)
    {M M' : Matrix (Fin n) (Fin n) ℤ} (hM' : IsKUniform k M')
    (hagree : ∀ i (j : Fin n), j.val + 2 < n → M' i j = M i j) (hopt : IsOptimalKMatrix k M) :
    IsOptimalKMatrix k M' := by
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mpr ⟨hM', fun j hj ↦ ?_⟩
  by_cases hlast : j.val + 3 = n ∨ j.val + 2 = n
  · obtain ⟨φ, ha, hf⟩ := someAssignment hM' hj
    exact ⟨φ, isOptimalAssignment_of_boundary_j hM' hj (Or.inr (Or.inr hlast)) φ ha hf⟩
  · have hM_opt := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hk).mp hopt
    obtain ⟨φ, hφ⟩ := hM_opt.2 j hj
    have hpart_eq : ∀ i, M' i j = M i j ∧ M' i ⟨j.val + 1, hj⟩ = M i ⟨j.val + 1, hj⟩ :=
      fun i ↦ ⟨hagree i j (by omega), hagree i ⟨j.val + 1, hj⟩ (by change j.val + 1 + 2 < n; omega)⟩
    have hpsum_eq : ∀ i, partialRowSum M' i j = partialRowSum M i j := fun i ↦
      Finset.sum_congr rfl fun l hl ↦ by
        simp only [Finset.mem_Iic, Fin.le_def] at hl; exact hagree i l (by omega)
    exact ⟨φ, ⟨fun i ↦ by rw [hφ.1.1 i, (hpart_eq i).1],
      fun i' ↦ by rw [hφ.1.2 i', (hpart_eq i').2]⟩,
      fun i ↦ by rw [hφ.2.1 i, (hpart_eq i).1, (hpart_eq i).2],
      fun i i' h ↦ by rw [hpsum_eq i, hpsum_eq i']; exact hφ.2.2 i i' h⟩

/-- **Corollary 3.9(iii), second swap**: swapping columns `n - 2` and `n - 1` of a `k`-optimal
matrix preserves `k`-optimality. -/
theorem isOptimalKMatrix_swapCols_last_two {n k : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hopt : IsOptimalKMatrix k M) :
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
    IsOptimalKMatrix k (Matrix.of fun i j ↦ M i (σ j)) := by
  intro σ; have hK := hopt.isKUniform
  have hK' : IsKUniform k (Matrix.of fun i j ↦ M i (σ j)) := ⟨fun i j ↦ hK.1 i (σ j),
    fun i ↦ by simpa using (Equiv.sum_comp σ (fun j ↦ M i j)).trans (hK.rowSum i),
    fun j ↦ hK.colSum (σ j)⟩
  refine isOptimalKMatrix_replace_cols_last_two hopt.k_le hK' (fun i j hj ↦ ?_) hopt
  rw [Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))]

/-- Cumulative cycled stages completed by traveller `i` upon arriving at post `p : Fin (n + 1)`. -/
def cycledStagesAtPost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n)
    (p : Fin (n + 1)) : ℤ :=
  if hp : p.val = 0 then 0
  else partialRowSum M i ⟨p.val - 1, Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.pos_of_ne_zero hp) Nat.one_pos) (Nat.le_of_lt_succ p.isLt)⟩

theorem cycledStagesAtPost_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n)
    (p : Fin (n + 1)) :
    cycledStagesAtPost M i p = if hp : p.val = 0 then 0
      else partialRowSum M i ⟨p.val - 1, Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.pos_of_ne_zero hp) Nat.one_pos) (Nat.le_of_lt_succ p.isLt)⟩ := rfl

@[simp]
theorem cycledStagesAtPost_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    cycledStagesAtPost M i 0 = 0 := by simp [cycledStagesAtPost]

@[simp]
theorem cycledStagesAtPost_succ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    cycledStagesAtPost M i j.succ = partialRowSum M i j := by
  simp only [cycledStagesAtPost, show j.succ.val ≠ 0 by simp, ↓reduceDIte]
  rw [show (⟨j.succ.val - 1, _⟩ : Fin n) = j by ext; simp]

/-- Traveller `i` completes at least `c` cycled stages (`c ≤ k`) by `Fin.last n`. -/
theorem rideCompletionFilter_nonempty {n k c : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (hc : c ≤ k) (i : Fin n) :
    (Finset.univ.filter fun p : Fin (n + 1) ↦ (c : ℤ) ≤ cycledStagesAtPost M i p).Nonempty := by
  have hn : 0 < n := Nat.zero_le i.val |>.trans_lt i.isLt
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hlast : (Fin.last n : Fin (n + 1)) = (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).succ := by
    ext; simp; omega
  exact ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hlast, cycledStagesAtPost_succ, partialRowSum_last, hM.rowSum i]
    exact Int.ofNat_le.mpr hc⟩⟩

/-- First staging post at which traveller `i` has completed at least `c` cycled stages. -/
def rideCompletionPost {n k c : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (hc : c ≤ k) (i : Fin n) : Fin (n + 1) :=
  (Finset.univ.filter fun p : Fin (n + 1) ↦ (c : ℤ) ≤ cycledStagesAtPost M i p).min'
    (rideCompletionFilter_nonempty hM hc i)

@[simp]
theorem rideCompletionPost_zero {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (hc : 0 ≤ k) (i : Fin n) :
    rideCompletionPost hM hc i = 0 :=
  le_antisymm (Finset.min'_le _ 0 (by simp)) (Fin.zero_le _)

/-- Unstalled arrival time at which traveller `i` completes `c` cycled stages. -/
noncomputable def rideCompletionTime {n k c : ℕ} (vw vc : ℝ) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (hc : c ≤ k) (i : Fin n) : ℝ :=
  unstalledArrival vw vc M i (rideCompletionPost hM hc i)

@[simp]
theorem rideCompletionTime_zero {n k : ℕ} (vw vc : ℝ) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowKUniform k M) (hc : 0 ≤ k) (i : Fin n) :
    rideCompletionTime vw vc hM hc i = 0 := by simp [rideCompletionTime]

/-- Unstalled time at which all `n` travellers have completed at least `c` cycled stages. -/
noncomputable def allRidesCompletedTime {n k c : ℕ} [NeZero n] (vw vc : ℝ)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsRowKUniform k M) (hc : c ≤ k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (rideCompletionTime vw vc hM hc)

@[simp]
theorem allRidesCompletedTime_zero {n k : ℕ} [NeZero n] (vw vc : ℝ)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsRowKUniform k M) :
    allRidesCompletedTime vw vc hM (Nat.zero_le k) = 0 := by simp [allRidesCompletedTime]

/-- Under assignment mappings `φ`, no bicycle handover occurring strictly before time `T` stalls. -/
def NoStallBefore {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (φ : ∀ (j : Fin n), j.val + 1 < n → Fin n ≃. Fin n) (T : ℝ) : Prop :=
  ∀ (j : Fin n) (hj : j.val + 1 < n) (i i' : Fin n),
    (φ j hj) i = some i' → unstalledArrival vw vc M i' j.succ < T →
      unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i' j.succ

theorem noStallBefore_def {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (φ : ∀ (j : Fin n), j.val + 1 < n → Fin n ≃. Fin n) (T : ℝ) :
    NoStallBefore vw vc M φ T ↔
      ∀ (j : Fin n) (hj : j.val + 1 < n) (i i' : Fin n),
        (φ j hj) i = some i' → unstalledArrival vw vc M i' j.succ < T →
          unstalledArrival vw vc M i j.succ ≤ unstalledArrival vw vc M i' j.succ := Iff.rfl

private theorem cycledStagesAtPost_add_one_le_of_lt_succ {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {i j : Fin n}
    (hm : M i j = 1) {p : Fin (n + 1)} (hp : p < j.succ) :
    cycledStagesAtPost M i p + 1 ≤ partialRowSum M i j := by
  have hj_mem : j ∈ Finset.Iic j := Finset.mem_Iic.mpr le_rfl
  rw [partialRowSum_def, ← Finset.add_sum_erase _ _ hj_mem, hm, add_comm (1 : ℤ),
    cycledStagesAtPost_def]
  split_ifs with hp0
  · linarith [Finset.sum_nonneg fun l (_ : l ∈ (Finset.Iic j).erase j) ↦ hbin.nonneg i l]
  · rw [partialRowSum_def]
    refine add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_)
      fun l _ _ ↦ hbin.nonneg i l) 1
    rw [Finset.mem_Iic, Fin.le_def] at hl; rw [Fin.lt_def, Fin.val_succ] at hp
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp at hl; omega),
      Finset.mem_Iic.mpr (Fin.le_def.mpr (by dsimp at hl; omega))⟩

/-- If all travellers complete `c` cycled stages (`c ≤ k`) without stalling under assignment
mappings `φ`, then every handover where stage `j + 1` is at most the `(c + 2)`nd cycled stage of
the incoming rider (`partialRowSum M i' j ≤ c + 1`) is non-stalling. -/
theorem nonStalling_le_add_one_of_noStallBefore {n k c : ℕ} [NeZero n] {vw vc : ℝ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsKUniform k M) (hc : c ≤ k)
    (hvw : 0 < vw) (hvc : vw < vc) (φ : ∀ (j : Fin n), j.val + 1 < n → Fin n ≃. Fin n)
    (hφ : ∀ (j : Fin n) (hj : j.val + 1 < n), IsAssignmentMapping M j hj (φ j hj))
    (hnoStall : NoStallBefore vw vc M φ (allRidesCompletedTime vw vc hM.isRowKUniform hc)) :
    ∀ (j : Fin n) (hj : j.val + 1 < n) (i i' : Fin n),
      (φ j hj) i = some i' → partialRowSum M i' j ≤ (c : ℤ) + 1 →
        partialRowSum M i' j ≤ partialRowSum M i j := by
  intro j hj i i' hmap hle; by_contra hnot
  have hlt : partialRowSum M i j < partialRowSum M i' j := not_le.mp hnot
  have hm : M i j = 1 := ((hφ j hj).eq_one_of_eq_some hmap).1
  have hj_le_post : j.succ ≤ rideCompletionPost hM.isRowKUniform hc i :=
    Finset.le_min' _ _ _ fun p hp ↦ not_lt.mp fun hplt ↦ by
      have hp_ge := (Finset.mem_filter.mp hp).2
      have hp_le := cycledStagesAtPost_add_one_le_of_lt_succ hM.1 hm hplt; omega
  have harr_lt : unstalledArrival vw vc M i' j.succ < unstalledArrival vw vc M i j.succ :=
    (unstalledArrival_succ_lt_iff hvw hvc M i' i j).mpr hlt
  have harr_le : unstalledArrival vw vc M i j.succ ≤
      allRidesCompletedTime vw vc hM.isRowKUniform hc :=
    (unstalledArrival_mono hvw.le (lt_trans hvw hvc).le hM.1 i hj_le_post).trans
      (Finset.le_sup' (rideCompletionTime vw vc hM.isRowKUniform hc) (Finset.mem_univ i))
  exact not_le_of_gt harr_lt (hnoStall j hj i i' hmap (lt_of_lt_of_le harr_lt harr_le))

/-- For any `k`-uniform matrix `M` and any collection of assignment mappings `φ`, every handover
with `partialRowSum M i' j ≤ 1` (prior to riding a third stage) is non-stalling. -/
theorem nonStalling_le_one_of_isAssignmentMapping {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) (φ : ∀ (j : Fin n), j.val + 1 < n → Fin n ≃. Fin n)
    (hφ : ∀ (j : Fin n) (hj : j.val + 1 < n), IsAssignmentMapping M j hj (φ j hj)) :
    ∀ (j : Fin n) (hj : j.val + 1 < n) (i i' : Fin n),
      (φ j hj) i = some i' → partialRowSum M i' j ≤ 1 →
        partialRowSum M i' j ≤ partialRowSum M i j := by
  intro j hj i i' hmap hle; have : NeZero n := ⟨by omega⟩
  have hns0 : NoStallBefore 1 2 M φ
      (allRidesCompletedTime 1 2 hM.isRowKUniform (Nat.zero_le k)) := by
    rw [allRidesCompletedTime_zero]; intro j₀ _ _ x' _ hlt
    linarith [unstalledArrival_nonneg zero_le_one (by norm_num : (0 : ℝ) ≤ 2) hM.1 x' j₀.succ]
  exact nonStalling_le_add_one_of_noStallBefore hM (Nat.zero_le k) zero_lt_one one_lt_two φ hφ
    hns0 j hj i i' hmap (by simpa using hle)

/-- If all travellers complete `k - 2` cycled stages without stalling under assignment mappings
`φ`, then every `φ j hj` is non-stalling across the entire journey and `M` is `k`-optimal. -/
theorem isOptimalKMatrix_of_noStallBefore_sub_two {n k : ℕ} [NeZero n] {vw vc : ℝ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsKUniform k M) (hvw : 0 < vw) (hvc : vw < vc)
    (φ : ∀ (j : Fin n), j.val + 1 < n → Fin n ≃. Fin n)
    (hφ : ∀ (j : Fin n) (hj : j.val + 1 < n), IsAssignmentMapping M j hj (φ j hj))
    (hnoStall : NoStallBefore vw vc M φ
      (allRidesCompletedTime vw vc hM.isRowKUniform (Nat.sub_le k 2))) :
    (∀ (j : Fin n) (hj : j.val + 1 < n), IsNonStallingAssignment M j hj (φ j hj)) ∧
      IsOptimalKMatrix k M := by
  have hns : ∀ (j : Fin n) (hj : j.val + 1 < n), IsNonStallingAssignment M j hj (φ j hj) := by
    intro j hj i i' hmap
    have hm' : M i' ⟨j.val + 1, hj⟩ = 1 := ((hφ j hj).eq_one_of_eq_some hmap).2
    have h0 : 0 ≤ partialRowSum M i' j := partialRowSum_nonneg hM.1 i' j
    have hlek : partialRowSum M i' j + 1 ≤ (k : ℤ) := by
      have := partialRowSum_step M i' hj
      have := partialRowSum_le_k hM.isRowKUniform i' ⟨j.val + 1, hj⟩; omega
    exact nonStalling_le_add_one_of_noStallBefore hM (Nat.sub_le k 2) hvw hvc φ hφ hnoStall
      j hj i i' hmap (by omega)
  exact ⟨hns, isOptimalKMatrix_iff_exists_optimalAssignment.mpr
    ⟨hM, fun j hj ↦ exists_optimalAssignment_of_nonStalling hj (hφ j hj) (hns j hj)⟩⟩

/-- Minimal `6 × 6` 3-uniform optimal matrix `M₁` where the first three travellers cycle the first
three stages and the remaining three travellers cycle the last three stages. -/
def exampleM1 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ if (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) then 1 else 0

/-- Minimal `6 × 6` 3-uniform non-optimal matrix `M₂` obtained by swapping columns `2` and `3` of
`exampleM1`. -/
def exampleM2 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    if i.val < 3 then (if j.val = 0 ∨ j.val = 1 ∨ j.val = 3 then 1 else 0)
    else (if j.val = 2 ∨ j.val = 4 ∨ j.val = 5 then 1 else 0)

private theorem isKUniform_exampleM1 : IsKUniform 3 exampleM1 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩ <;>
    [fin_cases i <;> fin_cases j <;> decide; fin_cases i <;> decide; fin_cases j <;> decide]

/-- `exampleM2` is `3`-uniform. -/
theorem exampleM2_isKUniform : IsKUniform 3 exampleM2 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩ <;>
    [fin_cases i <;> fin_cases j <;> decide; fin_cases i <;> decide; fin_cases j <;> decide]

/-- `exampleM1` is `3`-optimal. -/
theorem exampleM1_isOptimalKMatrix : IsOptimalKMatrix 3 exampleM1 := by
  refine isOptimalKMatrix_iff_exists_optimalAssignment.mpr ⟨isKUniform_exampleM1, fun j hj ↦ ?_⟩
  obtain ⟨φ, ha, hf⟩ := someAssignment isKUniform_exampleM1 hj
  by_cases hb : j.val = 0 ∨ j.val = 1 ∨ j.val + 3 = 6 ∨ j.val + 2 = 6
  · exact ⟨φ, isOptimalAssignment_of_boundary_j isKUniform_exampleM1 hj hb φ ha hf⟩
  · have hj2 : j.val = 2 := by omega
    refine ⟨φ, isOptimalAssignment_of_forall_psum_le isKUniform_exampleM1.1 hj
      (fun i₁ _ i₂ hi₂ ↦ ?_) φ ha hf⟩
    have hp2 : partialRowSum exampleM1 i₂ j = 0 := by
      rw [mem_partSet01] at hi₂
      have hi2_ge : 3 ≤ i₂.val := by
        by_contra hlt; have : exampleM1 i₂ j = 1 := by simp [exampleM1, hj2]; omega
        omega
      rw [partialRowSum_def]; refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp only [Finset.mem_Iic, Fin.le_def] at hl; simp only [exampleM1, Matrix.of_apply]
      split_ifs with hc <;> [exfalso; rfl]; omega
    linarith [partialRowSum_nonneg isKUniform_exampleM1.1 i₁ j]

/-- `exampleM2` is not `3`-optimal. -/
theorem exampleM2_not_isOptimalKMatrix : ¬ IsOptimalKMatrix 3 exampleM2 := by
  intro hopt
  have hj : (2 : Fin 6).val + 1 < 6 := by decide
  have h1 := ((exists_optimalAssignment_iff_forall_card_le exampleM2_isKUniform.isColKUniform hj).mp
    ((isOptimalKMatrix_iff_exists_optimalAssignment.mp hopt).2 2 hj)) 2
  have hIic : Finset.Iic (2 : Fin 6) = {0, 1, 2} := by decide
  have hmem01 : (0 : Fin 6) ∈ (partSet01 exampleM2 2 hj).filter
      fun i ↦ 2 ≤ partialRowSum exampleM2 i 2 := by
    rw [Finset.mem_filter, mem_partSet01, partialRowSum_def, hIic]
    exact ⟨(by decide : exampleM2 0 2 = 0 ∧ exampleM2 0 3 = 1), by decide⟩
  have hemp10 : ((partSet10 exampleM2 2 hj).filter
      fun i ↦ 2 ≤ partialRowSum exampleM2 i 2) = ∅ := by
    ext i; simp only [Finset.mem_filter, mem_partSet10, partialRowSum_def, hIic,
      Finset.notMem_empty, iff_false]
    change ¬ ((exampleM2 i 2 = 1 ∧ exampleM2 i 3 = 0) ∧
      2 ≤ ∑ l ∈ ({0, 1, 2} : Finset (Fin 6)), exampleM2 i l)
    fin_cases i <;> decide
  have hpos := Finset.card_pos.mpr ⟨0, hmem01⟩
  rw [hemp10, Finset.card_empty] at h1; omega

end Papers.arxiv_2104_08905
