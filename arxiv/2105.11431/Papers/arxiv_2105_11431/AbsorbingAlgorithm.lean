module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.BoardAndQueens
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Absorbing Completion Procedure and Inverse Preimage Bound

Deterministic and general-choice formalization of the absorbing completion procedure from Luria
and Simkin (`arXiv:2105.11431v2`):

- **Single absorption replacement**: `absorbReplace`, validity preservation
  (`absorbReplace_isPartialNQueens`), cardinality increment (`absorbReplace_card`), and row/column
  coverage updates (`absorbReplace_image_fst`, `absorbReplace_image_snd`).
- **Absorber-count monotonicity**: `absorbers_erase_card_ge`, `absorbers_insert_card_ge`, and
  `absorbers_absorbReplace_card_ge` (each replacement decreases every square's absorber count by
  at most `9`).
- **Iterative absorption**: `uncoveredRows`, `uncoveredCols`, `absorptionStep`, `runAbsorption`,
  `lem_absorbing_procedure_works`, canonical deterministic `completeByAbsorption`, and
  `completeByAbsorption_eq_some`.
- **Inverse-step preimage bound**: `undoStep`, `undoStep_absorbReplace`, `AbsorbReachable`,
  `card_absorbReachable_le`, and `card_preimage_runAbsorption_le`.

## Source correspondence

* `torus.tex`:
  - Section ``: absorption replacement (`absorbReplace`) and
    Algorithm `` (`absorptionStep`, `runAbsorption`, `completeByAbsorption`).
  - Section ``: Lemma ``
    (`lem_absorbing_procedure_works`, `completeByAbsorption_eq_some`) and its two cardinality-drop
    observations (`absorbers_erase_card_ge`, `absorbers_insert_card_ge`).
  - Section 5 (`torus.tex:608-642`, lines `627-632`): inverse-step preimage bound for the
    absorbing stage (`undoStep`, `card_preimage_runAbsorption_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

/-! ### Single Absorption Replacement -/

/-- Replace the queen `xy` in `Q` with the two queens `(rc.1, xy.2)` and `(xy.1, rc.2)`,
absorbing row `rc.1` and column `rc.2`. -/
def absorbReplace {n : ℕ} (Q : Finset (Board n)) (rc xy : Board n) : Finset (Board n) :=
  insert (rc.1, xy.2) (insert (xy.1, rc.2) (Q.erase xy))

/-- Definitional unfolding of `absorbReplace`. -/
theorem absorbReplace_def {n : ℕ} (Q : Finset (Board n)) (rc xy : Board n) :
    absorbReplace Q rc xy = insert (rc.1, xy.2) (insert (xy.1, rc.2) (Q.erase xy)) := by rfl

@[simp, grind =]
theorem mem_absorbReplace_iff {n : ℕ} {Q : Finset (Board n)} {rc xy p : Board n} :
    p ∈ absorbReplace Q rc xy ↔
      p = (rc.1, xy.2) ∨ p = (xy.1, rc.2) ∨ (p ≠ xy ∧ p ∈ Q) := by
  simp [absorbReplace]

private theorem fst_ne_of_notMem_image_fst {n : ℕ} {Q : Finset (Board n)} {r : Fin n}
    {q : Board n} (hr : r ∉ Q.image Prod.fst) (hq : q ∈ Q) : r ≠ q.1 :=
  fun h => hr (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)

private theorem snd_ne_of_notMem_image_snd {n : ℕ} {Q : Finset (Board n)} {c : Fin n}
    {q : Board n} (hc : c ∉ Q.image Prod.snd) (hq : q ∈ Q) : c ≠ q.2 :=
  fun h => hc (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)

private theorem not_shareDiag_of_disjoint_diags {n : ℕ} {Q : Finset (Board n)} {p q : Board n}
    (hd1 : Disjoint (diag1 p) Q) (hd2 : Disjoint (diag2 p) Q) (hq : q ∈ Q) :
    ¬ShareDiag p q := by
  rw [shareDiag_iff]
  rintro (h | h)
  · exact Finset.disjoint_left.mp hd1 (mem_diag1_iff.mpr h.symm) hq
  · exact Finset.disjoint_left.mp hd2 (mem_diag2_iff.mpr h.symm) hq

private theorem isPartialNQueens_insert_xy_rc {n : ℕ} {Q : Finset (Board n)}
    (hQ : IsPartialNQueens n Q) {rc xy : Board n}
    (hc : rc.2 ∉ Q.image Prod.snd) (hxy : xy ∈ absorbers Q rc) :
    IsPartialNQueens n (insert (xy.1, rc.2) (Q.erase xy)) := by
  obtain ⟨hxyQ, _, _, _, hd1, hd2⟩ := mem_absorbers_iff.mp hxy
  refine (hQ.erase xy).insert fun q hq _ => ?_
  obtain ⟨hqne, hqQ⟩ := Finset.mem_erase.mp hq
  rw [shareNonToroidalLine_iff]
  rintro (hrow | hcol | hdiag)
  · exact hqne (hQ.inj_fst hqQ hxyQ hrow.symm)
  · exact snd_ne_of_notMem_image_snd hc hqQ hcol
  · exact not_shareDiag_of_disjoint_diags hd1 hd2 hqQ hdiag

/-- Performing an absorption replacement using an absorber for an uncovered `(r, c)` preserves
being a partial $n$-queens configuration. -/
theorem absorbReplace_isPartialNQueens {n : ℕ} {Q : Finset (Board n)}
    (hQ : IsPartialNQueens n Q) {rc xy : Board n}
    (hr : rc.1 ∉ Q.image Prod.fst) (hc : rc.2 ∉ Q.image Prod.snd)
    (hxy : xy ∈ absorbers Q rc) :
    IsPartialNQueens n (absorbReplace Q rc xy) := by
  obtain ⟨hxyQ, hdiag_xy_rc, hd1, hd2, _, _⟩ := mem_absorbers_iff.mp hxy
  rw [absorbReplace_def]
  refine (isPartialNQueens_insert_xy_rc hQ hc hxy).insert fun q hq _ => ?_
  rw [Finset.mem_insert] at hq
  rcases hq with rfl | hq
  · rw [shareNonToroidalLine_iff]
    rintro (hrow | hcol | hdiag)
    · exact fst_ne_of_notMem_image_fst hr hxyQ hrow
    · exact snd_ne_of_notMem_image_snd hc hxyQ hcol.symm
    · exact hdiag_xy_rc ((shareDiag_comm rc xy).mp
        ((shareDiag_swap_iff rc.1 rc.2 xy.1 xy.2).mp hdiag))
  · obtain ⟨hqne, hqQ⟩ := Finset.mem_erase.mp hq
    rw [shareNonToroidalLine_iff]
    rintro (hrow | hcol | hdiag)
    · exact fst_ne_of_notMem_image_fst hr hqQ hrow
    · exact hqne (hQ.inj_snd hqQ hxyQ hcol.symm)
    · exact not_shareDiag_of_disjoint_diags hd1 hd2 hqQ hdiag

private theorem absorbReplace_notMem_aux {n : ℕ} {Q : Finset (Board n)} {rc xy : Board n}
    (hr : rc.1 ∉ Q.image Prod.fst) (hc : rc.2 ∉ Q.image Prod.snd) (hxy : xy ∈ Q) :
    (xy.1, rc.2) ∉ Q.erase xy ∧ (rc.1, xy.2) ∉ insert (xy.1, rc.2) (Q.erase xy) := by
  refine ⟨fun h => snd_ne_of_notMem_image_snd hc (Finset.mem_of_mem_erase h) rfl, ?_⟩
  rw [Finset.mem_insert]
  rintro (heq | hmem)
  · exact fst_ne_of_notMem_image_fst hr hxy (Prod.mk.inj heq).1
  · exact fst_ne_of_notMem_image_fst hr (Finset.mem_of_mem_erase hmem) rfl

/-- Replacing a queen `xy ∈ Q` with `(rc.1, xy.2)` and `(xy.1, rc.2)` for uncovered row `rc.1`
and column `rc.2` increases the configuration size by exactly `1`. -/
theorem absorbReplace_card {n : ℕ} {Q : Finset (Board n)} {rc xy : Board n}
    (hr : rc.1 ∉ Q.image Prod.fst) (hc : rc.2 ∉ Q.image Prod.snd) (hxy : xy ∈ Q) :
    (absorbReplace Q rc xy).card = Q.card + 1 := by
  obtain ⟨h1, h2⟩ := absorbReplace_notMem_aux hr hc hxy
  have hpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨xy, hxy⟩
  rw [absorbReplace_def, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
    Finset.card_erase_of_mem hxy]
  omega

/-- Absorption replacement covers row `rc.1` in addition to all rows already covered by `Q`. -/
theorem absorbReplace_image_fst {n : ℕ} {Q : Finset (Board n)} {rc xy : Board n}
    (hxy : xy ∈ Q) :
    (absorbReplace Q rc xy).image Prod.fst = insert rc.1 (Q.image Prod.fst) := by
  ext r
  simp only [Finset.mem_image, mem_absorbReplace_iff, Finset.mem_insert]
  constructor
  · rintro ⟨p, rfl | rfl | ⟨_, hpQ⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨xy, hxy, rfl⟩
    · exact Or.inr ⟨p, hpQ, rfl⟩
  · rintro (rfl | ⟨p, hpQ, rfl⟩)
    · exact ⟨(rc.1, xy.2), Or.inl rfl, rfl⟩
    · by_cases hp : p = xy
      · exact ⟨(xy.1, rc.2), Or.inr (Or.inl rfl), by simp [hp]⟩
      · exact ⟨p, Or.inr (Or.inr ⟨hp, hpQ⟩), rfl⟩

/-- Absorption replacement covers column `rc.2` in addition to all columns already covered by
`Q`. -/
theorem absorbReplace_image_snd {n : ℕ} {Q : Finset (Board n)} {rc xy : Board n}
    (hxy : xy ∈ Q) :
    (absorbReplace Q rc xy).image Prod.snd = insert rc.2 (Q.image Prod.snd) := by
  ext c
  simp only [Finset.mem_image, mem_absorbReplace_iff, Finset.mem_insert]
  constructor
  · rintro ⟨p, rfl | rfl | ⟨_, hpQ⟩, rfl⟩
    · exact Or.inr ⟨xy, hxy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hpQ, rfl⟩
  · rintro (rfl | ⟨p, hpQ, rfl⟩)
    · exact ⟨(xy.1, rc.2), Or.inr (Or.inl rfl), rfl⟩
    · by_cases hp : p = xy
      · exact ⟨(rc.1, xy.2), Or.inl rfl, by simp [hp]⟩
      · exact ⟨p, Or.inr (Or.inr ⟨hp, hpQ⟩), rfl⟩

/-! ### Absorber Count Monotonicity Bounds -/

/-- Removing one queen from a configuration reduces the number of absorbers for any square by at
most `1`. -/
theorem absorbers_erase_card_ge {n : ℕ} (P : Finset (Board n)) (q rc : Board n) :
    (absorbers P rc).card ≤ (absorbers (P.erase q) rc).card + 1 := by
  have hsub : (absorbers P rc).erase q ⊆ absorbers (P.erase q) rc := by
    intro xy hxy
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hxy
    obtain ⟨hxyP, hdiag, hd1, hd2, hd3, hd4⟩ := mem_absorbers_iff.mp hmem
    have her : P.erase q ⊆ P := Finset.erase_subset q P
    exact mem_absorbers_iff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxyP⟩, hdiag,
      hd1.mono_right her, hd2.mono_right her, hd3.mono_right her, hd4.mono_right her⟩
  have h1 : (absorbers P rc).card ≤ ((absorbers P rc).erase q).card + 1 := by
    by_cases hq : q ∈ absorbers P rc
    · rw [Finset.card_erase_add_one hq]
    · rw [Finset.erase_eq_of_notMem hq]; omega
  exact h1.trans (Nat.add_le_add_right (Finset.card_le_card hsub) 1)

/-- Adding one queen to a partial $n$-queens configuration reduces the number of absorbers for any
square by at most `4`. -/
theorem absorbers_insert_card_ge {n : ℕ} {P : Finset (Board n)}
    (hP : IsPartialNQueens n P) (q rc : Board n) :
    (absorbers P rc).card ≤ (absorbers (insert q P) rc).card + 4 := by
  let S₁ : Finset (Board n) := P.filter fun xy => (q.1 : ℤ) + q.2 = (rc.1 : ℤ) + xy.2
  let S₂ : Finset (Board n) := P.filter fun xy => (q.1 : ℤ) - q.2 = (rc.1 : ℤ) - xy.2
  let S₃ : Finset (Board n) := P.filter fun xy => (q.1 : ℤ) + q.2 = (xy.1 : ℤ) + rc.2
  let S₄ : Finset (Board n) := P.filter fun xy => (q.1 : ℤ) - q.2 = (xy.1 : ℤ) - rc.2
  have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨haP, _⟩ := Finset.mem_filter.mp ha; obtain ⟨hbP, _⟩ := Finset.mem_filter.mp hb
    exact hP.inj_snd haP hbP (Fin.ext (by omega))
  have hS₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨haP, _⟩ := Finset.mem_filter.mp ha; obtain ⟨hbP, _⟩ := Finset.mem_filter.mp hb
    exact hP.inj_snd haP hbP (Fin.ext (by omega))
  have hS₃ : S₃.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨haP, _⟩ := Finset.mem_filter.mp ha; obtain ⟨hbP, _⟩ := Finset.mem_filter.mp hb
    exact hP.inj_fst haP hbP (Fin.ext (by omega))
  have hS₄ : S₄.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    obtain ⟨haP, _⟩ := Finset.mem_filter.mp ha; obtain ⟨hbP, _⟩ := Finset.mem_filter.mp hb
    exact hP.inj_fst haP hbP (Fin.ext (by omega))
  have hsdiff : absorbers P rc \ absorbers (insert q P) rc ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro xy hxy
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hxy
    obtain ⟨hxyP, hdiag, hd1, hd2, hd3, hd4⟩ := mem_absorbers_iff.mp hmem
    by_contra hnotin
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃, S₄, not_or] at hnotin
    have hq1 : q ∉ diag1 (rc.1, xy.2) := by
      rw [mem_diag1_iff]; exact fun h => hnotin.1.1.1 ⟨hxyP, h⟩
    have hq2 : q ∉ diag2 (rc.1, xy.2) := by
      rw [mem_diag2_iff]; exact fun h => hnotin.1.1.2 ⟨hxyP, h⟩
    have hq3 : q ∉ diag1 (xy.1, rc.2) := by
      rw [mem_diag1_iff]; exact fun h => hnotin.1.2 ⟨hxyP, h⟩
    have hq4 : q ∉ diag2 (xy.1, rc.2) := by
      rw [mem_diag2_iff]; exact fun h => hnotin.2 ⟨hxyP, h⟩
    exact hnot (mem_absorbers_iff.mpr
      ⟨Finset.mem_insert_of_mem hxyP, hdiag,
        Finset.disjoint_insert_right.mpr ⟨hq1, hd1⟩,
        Finset.disjoint_insert_right.mpr ⟨hq2, hd2⟩,
        Finset.disjoint_insert_right.mpr ⟨hq3, hd3⟩,
        Finset.disjoint_insert_right.mpr ⟨hq4, hd4⟩⟩)
  have hcard_sdiff : (absorbers P rc \ absorbers (insert q P) rc).card ≤ 4 := by
    have hu1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have hu2 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have hu3 := Finset.card_union_le S₁ S₂
    have hle := Finset.card_le_card hsdiff
    omega
  have hle := Finset.card_le_card_sdiff_add_card
    (s := absorbers P rc) (t := absorbers (insert q P) rc)
  omega

/-- A single absorption replacement reduces the number of absorbers for any square `rc'` by at
most `9` (at most `1` from erasing `xy` and at most `4` from each of the two insertions). -/
theorem absorbers_absorbReplace_card_ge {n : ℕ} {Q : Finset (Board n)}
    (hQ : IsPartialNQueens n Q) {rc xy : Board n}
    (hc : rc.2 ∉ Q.image Prod.snd) (hxy : xy ∈ absorbers Q rc) (rc' : Board n) :
    (absorbers Q rc').card ≤ (absorbers (absorbReplace Q rc xy) rc').card + 9 := by
  have h1 := absorbers_erase_card_ge Q xy rc'
  have h2 := absorbers_insert_card_ge (hQ.erase xy) (xy.1, rc.2) rc'
  have hmid := isPartialNQueens_insert_xy_rc hQ hc hxy
  have h3 := absorbers_insert_card_ge hmid (rc.1, xy.2) rc'
  rw [absorbReplace_def]
  omega

/-! ### Uncovered Rows/Columns and the Absorbing Completion Procedure -/

/-- The set of rows not covered by any queen in `Q`. -/
def uncoveredRows {n : ℕ} (Q : Finset (Board n)) : Finset (Fin n) :=
  Finset.univ \ Q.image Prod.fst

/-- The set of columns not covered by any queen in `Q`. -/
def uncoveredCols {n : ℕ} (Q : Finset (Board n)) : Finset (Fin n) :=
  Finset.univ \ Q.image Prod.snd

/-- Definitional unfolding of `uncoveredRows`. -/
theorem uncoveredRows_def {n : ℕ} (Q : Finset (Board n)) :
    uncoveredRows Q = Finset.univ \ Q.image Prod.fst := by rfl

/-- Definitional unfolding of `uncoveredCols`. -/
theorem uncoveredCols_def {n : ℕ} (Q : Finset (Board n)) :
    uncoveredCols Q = Finset.univ \ Q.image Prod.snd := by rfl

@[simp, grind =]
theorem mem_uncoveredRows_iff {n : ℕ} {Q : Finset (Board n)} {r : Fin n} :
    r ∈ uncoveredRows Q ↔ r ∉ Q.image Prod.fst := by
  simp [uncoveredRows]

@[simp, grind =]
theorem mem_uncoveredCols_iff {n : ℕ} {Q : Finset (Board n)} {c : Fin n} :
    c ∈ uncoveredCols Q ↔ c ∉ Q.image Prod.snd := by
  simp [uncoveredCols]

/-- A partial $n$-queens configuration leaves exactly `n - Q.card` uncovered rows. -/
theorem card_uncoveredRows {n : ℕ} {Q : Finset (Board n)} (hQ : IsPartialNQueens n Q) :
    (uncoveredRows Q).card = n - Q.card := by
  rw [uncoveredRows_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin,
    Finset.card_image_of_injOn (fun _ hp _ hq hfst => hQ.inj_fst hp hq hfst)]

/-- A partial $n$-queens configuration leaves exactly `n - Q.card` uncovered columns. -/
theorem card_uncoveredCols {n : ℕ} {Q : Finset (Board n)} (hQ : IsPartialNQueens n Q) :
    (uncoveredCols Q).card = n - Q.card := by
  rw [uncoveredCols_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin,
    Finset.card_image_of_injOn (fun _ hp _ hq hsnd => hQ.inj_snd hp hq hsnd)]

/-- Single step of the absorbing procedure: if `absorbers P rc` is nonempty, replace the chosen
absorber; otherwise abort (`none`). -/
def absorptionStep {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    (P : Finset (Board n)) (rc : Board n) : Option (Finset (Board n)) :=
  if h : (absorbers P rc).Nonempty then
    some (absorbReplace P rc (choice P rc h))
  else
    none

/-- Definitional unfolding of `absorptionStep`. -/
theorem absorptionStep_def {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    (P : Finset (Board n)) (rc : Board n) :
    absorptionStep choice P rc =
      if h : (absorbers P rc).Nonempty then
        some (absorbReplace P rc (choice P rc h))
      else
        none := by rfl

/-- When `absorbers P rc` is nonempty, `absorptionStep` succeeds with `absorbReplace`. -/
theorem absorptionStep_of_nonempty {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    {P : Finset (Board n)} {rc : Board n} (h : (absorbers P rc).Nonempty) :
    absorptionStep choice P rc = some (absorbReplace P rc (choice P rc h)) := by
  rw [absorptionStep_def]
  split_ifs
  rfl

/-- When `absorbers P rc` is empty, `absorptionStep` aborts (`none`). -/
theorem absorptionStep_of_empty {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    {P : Finset (Board n)} {rc : Board n} (h : ¬(absorbers P rc).Nonempty) :
    absorptionStep choice P rc = none := by
  rw [absorptionStep_def]
  split_ifs
  rfl

/-- Iterate `absorptionStep` across a list `M` of uncovered `(row, col)` pairs, returning `none`
if any step encounters an empty absorber set. -/
def runAbsorption {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    (Q : Finset (Board n)) : List (Board n) → Option (Finset (Board n))
  | [] => some Q
  | rc :: rest => (absorptionStep choice Q rc).bind fun Q' => runAbsorption choice Q' rest

/-- Definitional unfolding of `runAbsorption` on an empty matching. -/
@[simp]
theorem runAbsorption_nil {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    (Q : Finset (Board n)) :
    runAbsorption choice Q [] = some Q := by rfl

/-- Definitional unfolding of `runAbsorption` on a cons matching. -/
@[simp]
theorem runAbsorption_cons {n : ℕ}
    (choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n)
    (Q : Finset (Board n)) (rc : Board n) (rest : List (Board n)) :
    runAbsorption choice Q (rc :: rest) =
      (absorptionStep choice Q rc).bind fun Q' => runAbsorption choice Q' rest := by rfl

private theorem uncovered_after_absorbReplace {n : ℕ} {Q : Finset (Board n)}
    {rc xy : Board n} (hxy : xy ∈ Q) {rest : List (Board n)}
    (hmem : ∀ p ∈ rc :: rest, p.1 ∈ uncoveredRows Q ∧ p.2 ∈ uncoveredCols Q)
    (hpair : (rc :: rest).Pairwise fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) :
    ∀ p ∈ rest,
      p.1 ∈ uncoveredRows (absorbReplace Q rc xy) ∧
        p.2 ∈ uncoveredCols (absorbReplace Q rc xy) := by
  intro p hp
  have hrcp := (List.pairwise_cons.mp hpair).1 p hp
  have hpmem := hmem p (List.mem_cons_of_mem rc hp)
  rw [mem_uncoveredRows_iff, mem_uncoveredCols_iff] at hpmem ⊢
  rw [absorbReplace_image_fst hxy, absorbReplace_image_snd hxy,
    Finset.mem_insert, Finset.mem_insert]
  exact ⟨fun h => h.elim (fun heq => hrcp.1 heq.symm) hpmem.1,
    fun h => h.elim (fun heq => hrcp.2 heq.symm) hpmem.2⟩

/-- Inductive invariant for `runAbsorption`: if `Q` is `ℓ`-absorbing with `9 * (M.length - 1) < ℓ`
whenever `M` is nonempty, then `runAbsorption` completes without aborting, increases the queen
count by `M.length`, and leaves an `(ℓ - 9 * M.length)`-absorbing partial $n$-queens
configuration. -/
theorem runAbsorption_eq_some_of_isAbsorbing {n : ℕ}
    {choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n}
    (hchoice : ∀ P rc h, choice P rc h ∈ absorbers P rc) :
    ∀ (M : List (Board n)) (ℓ : ℕ) (Q : Finset (Board n)),
      IsPartialNQueens n Q →
      (∀ p ∈ M, p.1 ∈ uncoveredRows Q ∧ p.2 ∈ uncoveredCols Q) →
      (M.Pairwise fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) →
      IsAbsorbing n (ℓ : ℝ) Q →
      (M ≠ [] → 9 * (M.length - 1) < ℓ) →
      ∃ Qstar, runAbsorption choice Q M = some Qstar ∧
        IsPartialNQueens n Qstar ∧ Qstar.card = Q.card + M.length ∧
        IsAbsorbing n ((ℓ - 9 * M.length : ℕ) : ℝ) Qstar
  | [], ℓ, Q, hQ, _, _, habs, _ =>
      ⟨Q, rfl, hQ, by simp, by simpa using habs⟩
  | rc :: rest, ℓ, Q, hQ, hmem, hpair, habs, hℓ => by
      have hℓ_gt : 9 * rest.length < ℓ := by
        simpa using hℓ (List.cons_ne_nil rc rest)
      have hrc_abs : ℓ ≤ (absorbers Q rc).card := by
        exact_mod_cast (isAbsorbing_iff.mp habs rc)
      have hne : (absorbers Q rc).Nonempty := Finset.card_pos.mp (by omega)
      let xy := choice Q rc hne
      have hxy : xy ∈ absorbers Q rc := hchoice Q rc hne
      have hxyQ : xy ∈ Q := (mem_absorbers_iff.mp hxy).1
      have hrc_unc := hmem rc List.mem_cons_self
      have hr : rc.1 ∉ Q.image Prod.fst := mem_uncoveredRows_iff.mp hrc_unc.1
      have hc : rc.2 ∉ Q.image Prod.snd := mem_uncoveredCols_iff.mp hrc_unc.2
      let Q' := absorbReplace Q rc xy
      have hQ' : IsPartialNQueens n Q' := absorbReplace_isPartialNQueens hQ hr hc hxy
      have hQ'_card : Q'.card = Q.card + 1 := absorbReplace_card hr hc hxyQ
      have hrest_mem := uncovered_after_absorbReplace hxyQ hmem hpair
      have hrest_pair := (List.pairwise_cons.mp hpair).2
      have hQ'_abs : IsAbsorbing n ((ℓ - 9 : ℕ) : ℝ) Q' := by
        rw [isAbsorbing_iff]
        intro rc'
        have hprev : ℓ ≤ (absorbers Q rc').card := by
          exact_mod_cast (isAbsorbing_iff.mp habs rc')
        have hdrop : (absorbers Q rc').card ≤ (absorbers Q' rc').card + 9 :=
          absorbers_absorbReplace_card_ge hQ hc hxy rc'
        exact_mod_cast (show ℓ - 9 ≤ (absorbers Q' rc').card by omega)
      have hℓ' : rest ≠ [] → 9 * (rest.length - 1) < ℓ - 9 := by
        intro hrest_ne
        have hpos : 1 ≤ rest.length := List.length_pos_iff.mpr hrest_ne
        omega
      obtain ⟨Qstar, hrun, hQstar, hcard_star, habs_star⟩ :=
        runAbsorption_eq_some_of_isAbsorbing hchoice rest (ℓ - 9) Q'
          hQ' hrest_mem hrest_pair hQ'_abs hℓ'
      refine ⟨Qstar, ?_, hQstar, ?_, ?_⟩
      · rw [runAbsorption_cons, absorptionStep_of_nonempty choice hne]
        exact hrun
      · simp only [List.length_cons]
        omega
      · have hsub : ℓ - 9 - 9 * rest.length = ℓ - 9 * (rc :: rest).length := by
          simp only [List.length_cons]
          omega
        rwa [← hsub]

/-- Absorbing completion guarantee: if a partial $n$-queens configuration `Q` of size `T` is
`10 * (n - T)`-absorbing, then running the absorbing procedure along any matching `M` of
uncovered rows and columns with any valid absorber-choice rule succeeds without aborting and
produces a complete $n$-queens configuration. -/
theorem lem_absorbing_procedure_works {n T : ℕ}
    {choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n}
    (hchoice : ∀ P rc h, choice P rc h ∈ absorbers P rc)
    {Q : Finset (Board n)} (hQ : IsPartialNQueens n Q) (hcard : Q.card = T)
    (habs : IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) Q)
    {M : List (Board n)} (hM_len : M.length = n - T)
    (hM_mem : ∀ p ∈ M, p.1 ∈ uncoveredRows Q ∧ p.2 ∈ uncoveredCols Q)
    (hM_pair : M.Pairwise fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) :
    ∃ Qstar, runAbsorption choice Q M = some Qstar ∧ IsNQueensConfig n Qstar := by
  have hT_le : T ≤ n := hcard ▸ hQ.card_le
  have habs' : IsAbsorbing n ((10 * (n - T) : ℕ) : ℝ) Q := by
    simpa [Nat.cast_mul] using habs
  have hℓ : M ≠ [] → 9 * (M.length - 1) < 10 * (n - T) := by
    intro hne
    have hpos : 1 ≤ M.length := List.length_pos_iff.mpr hne
    omega
  obtain ⟨Qstar, hrun, hQstar, hcard_star, _⟩ :=
    runAbsorption_eq_some_of_isAbsorbing hchoice M (10 * (n - T)) Q
      hQ hM_mem hM_pair habs' hℓ
  refine ⟨Qstar, hrun, isNQueensConfig_iff.mpr ⟨hQstar, ?_⟩⟩
  omega

/-- Canonical matching pairing uncovered rows and uncovered columns of `Q` in increasing order
of `Fin.val`. -/
def canonicalMatching {n : ℕ} (Q : Finset (Board n)) : List (Board n) :=
  ((uncoveredRows Q).sort (· ≤ ·)).zip ((uncoveredCols Q).sort (· ≤ ·))

/-- Definitional unfolding of `canonicalMatching`. -/
theorem canonicalMatching_def {n : ℕ} (Q : Finset (Board n)) :
    canonicalMatching Q =
      ((uncoveredRows Q).sort (· ≤ ·)).zip ((uncoveredCols Q).sort (· ≤ ·)) := by rfl

/-- Canonical deterministic absorber choice: the lexicographically smallest element of
`absorbers P rc`. -/
def canonicalAbsorberChoice {n : ℕ} (P : Finset (Board n)) (rc : Board n)
    (h : (absorbers P rc).Nonempty) : Board n :=
  ofLex (((absorbers P rc).image toLex).min' (h.image toLex))

/-- Definitional unfolding of `canonicalAbsorberChoice`. -/
theorem canonicalAbsorberChoice_def {n : ℕ} (P : Finset (Board n)) (rc : Board n)
    (h : (absorbers P rc).Nonempty) :
    canonicalAbsorberChoice P rc h =
      ofLex (((absorbers P rc).image toLex).min' (h.image toLex)) := by rfl

/-- The canonical absorber choice always selects an element of `absorbers P rc`. -/
theorem canonicalAbsorberChoice_mem {n : ℕ} (P : Finset (Board n)) (rc : Board n)
    (h : (absorbers P rc).Nonempty) :
    canonicalAbsorberChoice P rc h ∈ absorbers P rc := by
  rw [canonicalAbsorberChoice_def]
  have hmem := Finset.min'_mem ((absorbers P rc).image toLex) (h.image toLex)
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
  rw [← hpeq]
  exact hp

/-- Canonical deterministic absorbing completion using `canonicalMatching` and
`canonicalAbsorberChoice`. -/
def completeByAbsorption {n : ℕ} (Q : Finset (Board n)) : Option (Finset (Board n)) :=
  runAbsorption canonicalAbsorberChoice Q (canonicalMatching Q)

/-- Definitional unfolding of `completeByAbsorption`. -/
theorem completeByAbsorption_def {n : ℕ} (Q : Finset (Board n)) :
    completeByAbsorption Q = runAbsorption canonicalAbsorberChoice Q (canonicalMatching Q) := by
  rfl

private theorem pairwise_zip_of_nodup {α β : Type*} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.Nodup → l₂.Nodup →
      (l₁.zip l₂).Pairwise fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: t₁, b :: t₂, h₁, h₂ => by
      rw [List.zip_cons_cons, List.pairwise_cons]
      obtain ⟨ha, ht₁⟩ := List.nodup_cons.mp h₁
      obtain ⟨hb, ht₂⟩ := List.nodup_cons.mp h₂
      refine ⟨fun p hp => ?_, pairwise_zip_of_nodup ht₁ ht₂⟩
      have hmem := List.of_mem_zip hp
      exact ⟨fun h => ha (by dsimp at h; rw [h]; exact hmem.1),
        fun h => hb (by dsimp at h; rw [h]; exact hmem.2)⟩

/-- Every pair in `canonicalMatching Q` consists of an uncovered row and an uncovered column. -/
theorem mem_canonicalMatching_uncovered {n : ℕ} {Q : Finset (Board n)} {p : Board n}
    (hp : p ∈ canonicalMatching Q) :
    p.1 ∈ uncoveredRows Q ∧ p.2 ∈ uncoveredCols Q := by
  rw [canonicalMatching_def] at hp
  have hmem := List.of_mem_zip hp
  exact ⟨(Finset.mem_sort (· ≤ ·)).mp hmem.1, (Finset.mem_sort (· ≤ ·)).mp hmem.2⟩

/-- Pairs in `canonicalMatching Q` have pairwise distinct rows and pairwise distinct columns. -/
theorem canonicalMatching_pairwise {n : ℕ} (Q : Finset (Board n)) :
    (canonicalMatching Q).Pairwise fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  rw [canonicalMatching_def]
  exact pairwise_zip_of_nodup (Finset.sort_nodup _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))

/-- For a partial $n$-queens configuration `Q`, `canonicalMatching Q` has length `n - Q.card`. -/
theorem canonicalMatching_length {n : ℕ} {Q : Finset (Board n)} (hQ : IsPartialNQueens n Q) :
    (canonicalMatching Q).length = n - Q.card := by
  rw [canonicalMatching_def, List.length_zip, Finset.length_sort, Finset.length_sort,
    card_uncoveredRows hQ, card_uncoveredCols hQ, min_self]

/-- Any `10 * (n - T)`-absorbing partial $n$-queens configuration of size `T` is completed to a
full $n$-queens configuration by `completeByAbsorption`. -/
theorem completeByAbsorption_eq_some {n T : ℕ} {Q : Finset (Board n)}
    (hQ : IsPartialNQueens n Q) (hcard : Q.card = T)
    (habs : IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) Q) :
    ∃ Qstar, completeByAbsorption Q = some Qstar ∧ IsNQueensConfig n Qstar := by
  rw [completeByAbsorption_def]
  exact lem_absorbing_procedure_works canonicalAbsorberChoice_mem hQ hcard habs
    (by rw [canonicalMatching_length hQ, hcard])
    (fun _ hp => mem_canonicalMatching_uncovered hp)
    (canonicalMatching_pairwise Q)

/-! ### Inverse-Step Preimage Upper Bound -/

/-- Invert one absorption replacement: remove queens `p` and `q` from `P` and restore the original
absorber queen `(q.1, p.2)`. -/
def undoStep {n : ℕ} (P : Finset (Board n)) (p q : Board n) : Finset (Board n) :=
  insert (q.1, p.2) ((P.erase p).erase q)

/-- Definitional unfolding of `undoStep`. -/
theorem undoStep_def {n : ℕ} (P : Finset (Board n)) (p q : Board n) :
    undoStep P p q = insert (q.1, p.2) ((P.erase p).erase q) := by rfl

@[simp, grind =]
theorem mem_undoStep_iff {n : ℕ} {P : Finset (Board n)} {p q x : Board n} :
    x ∈ undoStep P p q ↔ x = (q.1, p.2) ∨ (x ≠ q ∧ x ≠ p ∧ x ∈ P) := by
  simp [undoStep]

/-- Inverting an absorption replacement `absorbReplace P rc xy` using the two inserted queens
`(rc.1, xy.2)` and `(xy.1, rc.2)` recovers `P` exactly. -/
theorem undoStep_absorbReplace {n : ℕ} {P : Finset (Board n)} {rc xy : Board n}
    (hr : rc.1 ∉ P.image Prod.fst) (hc : rc.2 ∉ P.image Prod.snd) (hxy : xy ∈ P) :
    (rc.1, xy.2) ∈ absorbReplace P rc xy ∧
      (xy.1, rc.2) ∈ absorbReplace P rc xy ∧
      undoStep (absorbReplace P rc xy) (rc.1, xy.2) (xy.1, rc.2) = P := by
  obtain ⟨h1, h2⟩ := absorbReplace_notMem_aux hr hc hxy
  refine ⟨by simp, by simp, ?_⟩
  rw [undoStep_def, absorbReplace_def, Finset.erase_insert h2, Finset.erase_insert h1,
    Finset.insert_erase hxy]

private theorem card_undoStep_le {n : ℕ} {P : Finset (Board n)} {p q : Board n}
    (hp : p ∈ P) : (undoStep P p q).card ≤ P.card := by
  rw [undoStep_def]
  have h1 : (insert (q.1, p.2) ((P.erase p).erase q)).card ≤ ((P.erase p).erase q).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : ((P.erase p).erase q).card ≤ (P.erase p).card := Finset.card_erase_le
  have h3 : (P.erase p).card + 1 = P.card := Finset.card_erase_add_one hp
  omega

/-- `AbsorbReachable k P P'` holds when `P'` can be reached from `P` via a sequence of `k` valid
absorption replacements. -/
def AbsorbReachable {n : ℕ} : ℕ → Finset (Board n) → Finset (Board n) → Prop
  | 0, P, P' => P = P'
  | k + 1, P, P' =>
      ∃ rc : Board n, ∃ xy : Board n,
        rc.1 ∉ P.image Prod.fst ∧ rc.2 ∉ P.image Prod.snd ∧
        xy ∈ absorbers P rc ∧ AbsorbReachable k (absorbReplace P rc xy) P'

/-- Decidable instance for `AbsorbReachable`. -/
instance instDecidableAbsorbReachable {n : ℕ} :
    ∀ (k : ℕ) (P P' : Finset (Board n)), Decidable (AbsorbReachable k P P')
  | 0, P, P' => inferInstanceAs (Decidable (P = P'))
  | k + 1, P, P' =>
      let _ : ∀ Q, Decidable (AbsorbReachable k Q P') := fun Q =>
        instDecidableAbsorbReachable k Q P'
      inferInstanceAs (Decidable
        (∃ rc : Board n, ∃ xy : Board n,
          rc.1 ∉ P.image Prod.fst ∧ rc.2 ∉ P.image Prod.snd ∧
          xy ∈ absorbers P rc ∧ AbsorbReachable k (absorbReplace P rc xy) P'))

/-- Zero-step reachability holds iff the two configurations are equal. -/
@[simp]
theorem absorbReachable_zero_iff {n : ℕ} {P P' : Finset (Board n)} :
    AbsorbReachable 0 P P' ↔ P = P' := Iff.rfl

/-- Succ-step reachability characterization. -/
theorem absorbReachable_succ_iff {n : ℕ} {k : ℕ} {P P' : Finset (Board n)} :
    AbsorbReachable (k + 1) P P' ↔
      ∃ rc : Board n, ∃ xy : Board n,
        rc.1 ∉ P.image Prod.fst ∧ rc.2 ∉ P.image Prod.snd ∧
        xy ∈ absorbers P rc ∧ AbsorbReachable k (absorbReplace P rc xy) P' := Iff.rfl

private theorem absorbReachable_succ_exists_undo {n : ℕ} :
    ∀ {k : ℕ} {P Qstar : Finset (Board n)},
      AbsorbReachable (k + 1) P Qstar →
        ∃ p ∈ Qstar, ∃ q ∈ Qstar, AbsorbReachable k P (undoStep Qstar p q)
  | 0, P, Qstar, h => by
      obtain ⟨rc, xy, hr, hc, hxy, heq⟩ := absorbReachable_succ_iff.mp h
      rw [absorbReachable_zero_iff] at heq
      subst heq
      obtain ⟨hp, hq, hundo⟩ := undoStep_absorbReplace hr hc (mem_absorbers_iff.mp hxy).1
      exact ⟨_, hp, _, hq, hundo.symm ▸ (absorbReachable_zero_iff.mpr rfl)⟩
  | k + 1, P, Qstar, h => by
      obtain ⟨rc, xy, hr, hc, hxy, hrest⟩ := absorbReachable_succ_iff.mp h
      obtain ⟨p, hp, q, hq, hreach⟩ := absorbReachable_succ_exists_undo hrest
      exact ⟨p, hp, q, hq, absorbReachable_succ_iff.mpr ⟨rc, xy, hr, hc, hxy, hreach⟩⟩

private theorem absorbReachable_of_runAbsorption {n : ℕ}
    {choice : ∀ (P : Finset (Board n)) (rc : Board n), (absorbers P rc).Nonempty → Board n}
    (hchoice : ∀ P rc h, choice P rc h ∈ absorbers P rc) :
    ∀ (M : List (Board n)) (Q Qstar : Finset (Board n)),
      IsPartialNQueens n Q →
      (∀ p ∈ M, p.1 ∈ uncoveredRows Q ∧ p.2 ∈ uncoveredCols Q) →
      (M.Pairwise fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) →
      runAbsorption choice Q M = some Qstar →
      AbsorbReachable M.length Q Qstar ∧ IsPartialNQueens n Qstar ∧
        Qstar.card = Q.card + M.length
  | [], Q, Qstar, hQ, _, _, hrun => by
      rw [runAbsorption_nil, Option.some.injEq] at hrun
      subst hrun
      exact ⟨absorbReachable_zero_iff.mpr rfl, hQ, by simp⟩
  | rc :: rest, Q, Qstar, hQ, hmem, hpair, hrun => by
      rw [runAbsorption_cons] at hrun
      by_cases hne : (absorbers Q rc).Nonempty
      · rw [absorptionStep_of_nonempty choice hne, Option.bind_some] at hrun
        let xy := choice Q rc hne
        have hxy : xy ∈ absorbers Q rc := hchoice Q rc hne
        have hxyQ : xy ∈ Q := (mem_absorbers_iff.mp hxy).1
        have hrc_unc := hmem rc List.mem_cons_self
        have hr : rc.1 ∉ Q.image Prod.fst := mem_uncoveredRows_iff.mp hrc_unc.1
        have hc : rc.2 ∉ Q.image Prod.snd := mem_uncoveredCols_iff.mp hrc_unc.2
        let Q' := absorbReplace Q rc xy
        have hQ' : IsPartialNQueens n Q' := absorbReplace_isPartialNQueens hQ hr hc hxy
        have hQ'_card : Q'.card = Q.card + 1 := absorbReplace_card hr hc hxyQ
        have hrest_mem := uncovered_after_absorbReplace hxyQ hmem hpair
        have hrest_pair := (List.pairwise_cons.mp hpair).2
        obtain ⟨hreach, hQstar, hcard_star⟩ :=
          absorbReachable_of_runAbsorption hchoice rest Q' Qstar hQ' hrest_mem hrest_pair hrun
        refine ⟨absorbReachable_succ_iff.mpr ⟨rc, xy, hr, hc, hxy, hreach⟩, hQstar, ?_⟩
        simp only [List.length_cons]
        omega
      · rw [absorptionStep_of_empty choice hne, Option.bind_none] at hrun
        cases hrun

/-- Decidable instance for `IsAbsorbing`. -/
noncomputable instance instDecidablePredIsAbsorbing {n : ℕ} (ℓ : ℝ) :
    DecidablePred (IsAbsorbing n ℓ) :=
  fun Q => decidable_of_iff (∀ rc : Board n, ℓ ≤ ((absorbers Q rc).card : ℝ))
    (isAbsorbing_iff).symm

/-- At most `n ^ (2 * k)` configurations can reach a given configuration `Qstar` of size at most
`n` in `k` valid absorption replacement steps. -/
theorem card_absorbReachable_le {n : ℕ} :
    ∀ (k : ℕ) (Qstar : Finset (Board n)), Qstar.card ≤ n →
      (Finset.univ.filter fun P : Finset (Board n) => AbsorbReachable k P Qstar).card ≤
        n ^ (2 * k)
  | 0, Qstar, _ => by
      have hsub :
          (Finset.univ.filter fun P : Finset (Board n) => AbsorbReachable 0 P Qstar) ⊆
            {Qstar} := by
        intro P hP
        rw [Finset.mem_singleton]
        exact absorbReachable_zero_iff.mp (Finset.mem_filter.mp hP).2
      simpa using Finset.card_le_card hsub
  | k + 1, Qstar, hcard => by
      have hsub :
          (Finset.univ.filter fun P : Finset (Board n) => AbsorbReachable (k + 1) P Qstar) ⊆
            (Qstar ×ˢ Qstar).biUnion fun pq =>
              Finset.univ.filter fun P : Finset (Board n) =>
                AbsorbReachable k P (undoStep Qstar pq.1 pq.2) := by
        intro P hP
        obtain ⟨p, hp, q, hq, hreach⟩ :=
          absorbReachable_succ_exists_undo (Finset.mem_filter.mp hP).2
        exact Finset.mem_biUnion.mpr
          ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ P, hreach⟩⟩
      calc (Finset.univ.filter fun P : Finset (Board n) => AbsorbReachable (k + 1) P Qstar).card
          ≤ ((Qstar ×ˢ Qstar).biUnion fun pq =>
              Finset.univ.filter fun P : Finset (Board n) =>
                AbsorbReachable k P (undoStep Qstar pq.1 pq.2)).card := Finset.card_le_card hsub
        _ ≤ ∑ pq ∈ Qstar ×ˢ Qstar,
              (Finset.univ.filter fun P : Finset (Board n) =>
                AbsorbReachable k P (undoStep Qstar pq.1 pq.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _pq ∈ Qstar ×ˢ Qstar, n ^ (2 * k) := by
            refine Finset.sum_le_sum fun pq hpq => ?_
            have hp : pq.1 ∈ Qstar := (Finset.mem_product.mp hpq).1
            exact card_absorbReachable_le k (undoStep Qstar pq.1 pq.2)
              ((card_undoStep_le hp).trans hcard)
        _ = Qstar.card * Qstar.card * n ^ (2 * k) := by
            rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
        _ ≤ n * n * n ^ (2 * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hcard hcard)
        _ = n ^ (2 * (k + 1)) := by
            rw [Nat.mul_succ, Nat.pow_add, sq, mul_comm (n ^ (2 * k))]

/-- Preimage upper bound for `completeByAbsorption`: for any fixed board configuration `Qstar` and
initial size `T`, at most `n ^ (2 * (n - T))` partial $n$-queens configurations `Q` of size `T`
that are `10 * (n - T)`-absorbing complete to `Qstar` under `completeByAbsorption`. -/
theorem card_preimage_runAbsorption_le {n : ℕ} (Qstar : Finset (Board n)) (T : ℕ) :
    (Finset.univ.filter fun Q : Finset (Board n) =>
      IsPartialNQueens n Q ∧ Q.card = T ∧
        IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) Q ∧
        completeByAbsorption Q = some Qstar).card ≤
      n ^ (2 * (n - T)) := by
  set S := Finset.univ.filter fun Q : Finset (Board n) =>
    IsPartialNQueens n Q ∧ Q.card = T ∧
      IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) Q ∧
      completeByAbsorption Q = some Qstar
  by_cases hS : S.Nonempty
  · obtain ⟨Q₀, hQ₀⟩ := hS
    obtain ⟨_, hQ₀_part, _, _, hQ₀_comp⟩ := Finset.mem_filter.mp hQ₀
    rw [completeByAbsorption_def] at hQ₀_comp
    obtain ⟨_, hQstar_part, _⟩ :=
      absorbReachable_of_runAbsorption canonicalAbsorberChoice_mem
        (canonicalMatching Q₀) Q₀ Qstar hQ₀_part
        (fun _ hp => mem_canonicalMatching_uncovered hp)
        (canonicalMatching_pairwise Q₀) hQ₀_comp
    have hsub :
        S ⊆ Finset.univ.filter fun P : Finset (Board n) => AbsorbReachable (n - T) P Qstar := by
      intro Q hQ
      obtain ⟨_, hQ_part, hQ_card, _, hQ_comp⟩ := Finset.mem_filter.mp hQ
      rw [completeByAbsorption_def] at hQ_comp
      obtain ⟨hreach, _, _⟩ :=
        absorbReachable_of_runAbsorption canonicalAbsorberChoice_mem
          (canonicalMatching Q) Q Qstar hQ_part
          (fun _ hp => mem_canonicalMatching_uncovered hp)
          (canonicalMatching_pairwise Q) hQ_comp
      rw [canonicalMatching_length hQ_part, hQ_card] at hreach
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hreach⟩
    exact (Finset.card_le_card hsub).trans
      (card_absorbReachable_le (n - T) Qstar hQstar_part.card_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

end Papers.arxiv_2105_11431
