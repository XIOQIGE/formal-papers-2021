module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.DyckCompleteAndVinculoids

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!
# Inflatability Points of Dyck Words

Formalization of inflatability points (`def:inflatability_points`, worked examples, and
`thm:SufficiencyOfInfPoints`) from Childress, *Recursive Prime Factorizations: Dyck Words as
Numbers* (`arXiv:2102.02777v4`), unconditionally under standard Lean axioms.

## Main declarations

* `IsInflatabilityPoint`, `IsInternalInflatabilityPoint`, `IsTerminalInflatabilityPoint`:
  definitions of inflatability points (internal and terminal) in nontrivial Dyck words.
* `inflatabilityPoint_iff_trailing_or_DD`: exact positional characterization as either the
  terminal position `k = w.toList.length` or an internal position between two consecutive closing
  parentheses `D, D`.
* `inflatabilityPoints_emptyPair`, `inflatabilityPoints_eight`,
  `inflatabilityPoints_eight_inflated`: worked examples from `RPFs.tex`.
* `sufficiency_of_inflatability_points`: proof of `thm:SufficiencyOfInfPoints`.
-/

public section

namespace Papers.arxiv_2102_02777

private lemma toList_zero_eq : ((0 : DyckWord) : List DyckStep) = [] := rfl
private lemma toList_add_eq (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl

/-! ### Definitions and basic insertion helper -/

/-- Position `k` is an inflatability point of a nontrivial `DyckWord` `w` when
`k ≤ w.toList.length`, `w.toList.drop k` does not start with `()`, and inserting `()` at `k` yields
an inflation of `w`. -/
def IsInflatabilityPoint (w : DyckWord) (k : ℕ) : Prop :=
  w ≠ 0 ∧ k ≤ w.toList.length ∧ ¬ ([DyckStep.U, DyckStep.D] <+: w.toList.drop k) ∧
    ∃ w' : DyckWord,
      w'.toList = w.toList.take k ++ [DyckStep.U, DyckStep.D] ++ w.toList.drop k ∧
        IsInflationOf w' w

theorem isInflatabilityPoint_def (w : DyckWord) (k : ℕ) :
    IsInflatabilityPoint w k =
      (w ≠ 0 ∧ k ≤ w.toList.length ∧ ¬ ([DyckStep.U, DyckStep.D] <+: w.toList.drop k) ∧
        ∃ w' : DyckWord,
          w'.toList = w.toList.take k ++ [DyckStep.U, DyckStep.D] ++ w.toList.drop k ∧
            IsInflationOf w' w) := by rfl

/-- An internal inflatability point lies strictly before the end of `w`. -/
def IsInternalInflatabilityPoint (w : DyckWord) (k : ℕ) : Prop :=
  IsInflatabilityPoint w k ∧ k < w.toList.length

theorem isInternalInflatabilityPoint_def (w : DyckWord) (k : ℕ) :
    IsInternalInflatabilityPoint w k = (IsInflatabilityPoint w k ∧ k < w.toList.length) := by rfl

/-- The terminal (external) inflatability point lies immediately after the last symbol of `w`. -/
def IsTerminalInflatabilityPoint (w : DyckWord) (k : ℕ) : Prop :=
  IsInflatabilityPoint w k ∧ k = w.toList.length

theorem isTerminalInflatabilityPoint_def (w : DyckWord) (k : ℕ) :
    IsTerminalInflatabilityPoint w k = (IsInflatabilityPoint w k ∧ k = w.toList.length) := by rfl

private def insertEmptyPairs (w : DyckWord) (k m : ℕ) : DyckWord where
  toList := w.toList.take k ++ (contiguousEmptyPairs m).toList ++ w.toList.drop k
  count_U_eq_count_D := by
    have hw := w.count_U_eq_count_D
    have hm := (contiguousEmptyPairs m).count_U_eq_count_D
    have hsp : w.toList = w.toList.take k ++ w.toList.drop k := (List.take_append_drop k _).symm
    rw [hsp, List.count_append, List.count_append] at hw
    simp only [List.count_append]; omega
  count_D_le_count_U i := by
    set tk := w.toList.take k
    set mid := (contiguousEmptyPairs m).toList
    by_cases hi : i ≤ tk.length
    · rw [List.append_assoc, List.take_append_of_le_length hi, List.take_take,
        Nat.min_eq_left (le_trans hi (List.length_take_le k _))]
      exact w.count_D_le_count_U i
    · by_cases hi2 : i ≤ tk.length + mid.length
      · have h1 : (tk ++ mid ++ w.toList.drop k).take i = tk ++ mid.take (i - tk.length) := by
          rw [List.take_append_of_le_length (by rw [List.length_append]; exact hi2),
            List.take_append, List.take_of_length_le (by omega)]
        rw [h1, List.count_append, List.count_append]
        have hpref : tk.count DyckStep.D ≤ tk.count DyckStep.U := w.count_D_le_count_U k
        have hmid : (mid.take (i - tk.length)).count DyckStep.D ≤
            (mid.take (i - tk.length)).count DyckStep.U :=
          (contiguousEmptyPairs m).count_D_le_count_U (i - tk.length)
        omega
      · have hm : mid.count DyckStep.U = mid.count DyckStep.D :=
          (contiguousEmptyPairs m).count_U_eq_count_D
        set d := i - (tk.length + mid.length)
        have h1 : (tk ++ mid ++ w.toList.drop k).take i = tk ++ mid ++ (w.toList.drop k).take d :=
          by rw [List.take_append, List.take_of_length_le (by rw [List.length_append]; omega),
              List.length_append]
        have h2 : w.toList.take (k + d) = tk ++ (w.toList.drop k).take d := by
          by_cases hk : k ≤ w.toList.length
          · have hkl : tk.length = k := List.length_take_of_le hk
            conv_lhs => rw [← List.take_append_drop k w.toList]
            rw [List.take_append, List.take_of_length_le (by rw [hkl]; omega), hkl,
              Nat.add_sub_cancel_left]
          · have hdrop : w.toList.drop k = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop, List.take_nil, List.append_nil, List.take_of_length_le (by omega)]
            exact (List.take_of_length_le (by omega : w.toList.length ≤ k)).symm
        have hpref := w.count_D_le_count_U (k + d)
        rw [h2, List.count_append, List.count_append] at hpref
        rw [h1, List.count_append, List.count_append, List.count_append, List.count_append]; omega

private lemma insertEmptyPairs_toList (w : DyckWord) (k m : ℕ) :
    (insertEmptyPairs w k m).toList =
      w.toList.take k ++ (contiguousEmptyPairs m).toList ++ w.toList.drop k := rfl

/-! ### Structural evaluation and positional lemmas -/

private lemma rpfNatEval_nest_add_eq_iff (u r₁ r₂ : DyckWord) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    rpfNatEval (u.nest + r₁) = rpfNatEval (u.nest + r₂) ↔ rpfNatEval r₁ = rpfNatEval r₂ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · apply Nat.eq_of_factorization_eq (rpfNatEval_pos hr₁).ne' (rpfNatEval_pos hr₂).ne'
    intro p
    by_cases hp : p.Prime
    · set j := Nat.count Nat.Prime p with hj
      rw [← Nat.nth_count hp, ← hj]
      have h1 := rpfNatEval_factorization_nthPrime (by simp [DyckWord.nest_ne_zero] :
        u.nest + r₁ ≠ 0) (j + 1)
      have h2 := rpfNatEval_factorization_nthPrime (by simp [DyckWord.nest_ne_zero] :
        u.nest + r₂ ≠ 0) (j + 1)
      have hc1 : (chunkExps (u.nest + r₁))[j + 1]? = (chunkExps r₁)[j]? := by
        simp [chunkExps_add, chunkExps_nest]
      have hc2 : (chunkExps (u.nest + r₂))[j + 1]? = (chunkExps r₂)[j]? := by
        simp [chunkExps_add, chunkExps_nest]
      rw [rpfNatEval_factorization_nthPrime hr₁ j, rpfNatEval_factorization_nthPrime hr₂ j,
        ← hc1, ← hc2, ← h1, ← h2, heq]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · apply Nat.eq_of_factorization_eq (rpfNatEval_pos (by simp [DyckWord.nest_ne_zero])).ne'
      (rpfNatEval_pos (by simp [DyckWord.nest_ne_zero])).ne'
    intro p
    by_cases hp : p.Prime
    · set j := Nat.count Nat.Prime p with hj
      rw [← Nat.nth_count hp, ← hj,
        rpfNatEval_factorization_nthPrime (by simp [DyckWord.nest_ne_zero]),
        rpfNatEval_factorization_nthPrime (by simp [DyckWord.nest_ne_zero])]
      rcases j with _ | j
      · simp [chunkExps_add, chunkExps_nest]
      · have h1 : (chunkExps (u.nest + r₁))[j + 1]? = (chunkExps r₁)[j]? := by
          simp [chunkExps_add, chunkExps_nest]
        have h2 : (chunkExps (u.nest + r₂))[j + 1]? = (chunkExps r₂)[j]? := by
          simp [chunkExps_add, chunkExps_nest]
        rw [h1, h2, ← rpfNatEval_factorization_nthPrime hr₁ j,
          ← rpfNatEval_factorization_nthPrime hr₂ j, heq]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma rpfNatEval_nest_left_eq_iff (u₁ u₂ rest : DyckWord) :
    rpfNatEval (u₁.nest + rest) = rpfNatEval (u₂.nest + rest) ↔ rpfNatEval u₁ = rpfNatEval u₂ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := rpfNatEval_factorization_nthPrime (by simp [DyckWord.nest_ne_zero] :
      u₁.nest + rest ≠ 0) 0
    have h2 := rpfNatEval_factorization_nthPrime (by simp [DyckWord.nest_ne_zero] :
      u₂.nest + rest ≠ 0) 0
    rw [heq, h2] at h1; simpa [chunkExps_add, chunkExps_nest] using h1.symm
  · exact rpfNatEval_eq_of_chunkExps_eq (by simp [DyckWord.nest_ne_zero])
      (by simp [DyckWord.nest_ne_zero]) (by simp [chunkExps_add, chunkExps_nest, heq])

private lemma balanced_insert_eval_iff (dx dy : DyckWord) {m : ℕ} (hm : 1 ≤ m)
    (hne : dx + dy ≠ 0) :
    rpfNatEval (dx + contiguousEmptyPairs m + dy) = rpfNatEval (dx + dy) ↔
      ∃ r : ℕ, dy = contiguousEmptyPairs r := by
  refine ⟨fun heval ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · rcases trailingEmptyCount_split dy with ⟨r, rfl, _⟩ | ⟨u, hu, hlast, hdy⟩
    · exact ⟨r, rfl⟩
    · exfalso
      rw [hdy, ← add_assoc, ← add_assoc, rpfNatEval_add_contiguousEmptyPairs (by simp [hu]),
        rpfNatEval_add_contiguousEmptyPairs (by simp [hu])] at heval
      set A := dx + u; set B := dx + contiguousEmptyPairs m + u
      have hA_ne : A ≠ 0 := by simp [A, hu]
      have hB_ne : B ≠ 0 := by simp [B, hu]
      have hlen_u : 0 < (dyckChunks u).length := List.length_pos_iff.mpr (by simpa using hu)
      set idx := (chunkExps B).length - 1
      have hlen_A : (chunkExps A).length = (dyckChunks dx).length + (dyckChunks u).length := by
        simp [A, chunkExps_def]
      have hlen_B : (chunkExps B).length =
          (dyckChunks dx).length + m + (dyckChunks u).length := by
        simp only [B, chunkExps_def, List.length_map, dyckChunks_add, List.length_append,
          dyckChunks_contiguousEmptyPairs, List.length_replicate]
      have hfA : (rpfNatEval A).factorization (Nat.nth Nat.Prime idx) = 0 := by
        rw [rpfNatEval_factorization_nthPrime hA_ne idx,
          List.getElem?_eq_none (by omega : (chunkExps A).length ≤ idx), Option.getD_none]
      have hfB : (rpfNatEval B).factorization (Nat.nth Nat.Prime idx) ≠ 0 := by
        rw [rpfNatEval_factorization_nthPrime hB_ne idx,
          List.getElem?_eq_getElem (by omega : idx < (chunkExps B).length), Option.getD_some]
        have hsp : chunkExps B = chunkExps (dx + contiguousEmptyPairs m) ++ chunkExps u :=
          chunkExps_add _ _
        have hlen_ce : (chunkExps (dx + contiguousEmptyPairs m)).length =
            (dyckChunks dx).length + m := by simp [chunkExps_def]
        have hg1 : (chunkExps B)[idx]'(by omega) =
            (chunkExps u)[(dyckChunks u).length - 1]'(by simp [chunkExps_def]; omega) := by
          simp only [hsp, List.getElem_append_right (by omega :
            (chunkExps (dx + contiguousEmptyPairs m)).length ≤ idx)]
          congr 1; omega
        rw [hg1]; simp only [chunkExps_def, List.getElem_map]
        rw [← List.getLast_eq_getElem (by simpa using hu)]
        refine (rpfNatEval_pos fun h0 ↦ hlast ?_).ne'
        conv_lhs => rw [chunk_eq_insidePart_nest (List.getLast_mem (by simpa using hu)), h0,
          ← emptyPair_def]
      exact hfB (heval ▸ hfA)
  · subst hr
    by_cases hdx : dx = 0
    · subst hdx
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
      rw [zero_add, zero_add, ← contiguousEmptyPairs_add, rpfNatEval_contiguousEmptyPairs,
        rpfNatEval_contiguousEmptyPairs]
      simp [show r ≠ 0 by omega]
    · rw [add_assoc, ← contiguousEmptyPairs_add,
        rpfNatEval_add_contiguousEmptyPairs hdx, rpfNatEval_add_contiguousEmptyPairs hdx]

private def IsTrailingOrDD (w : DyckWord) (k : ℕ) : Prop :=
  k = w.toList.length ∨
    (k < w.toList.length ∧ w.toList[k - 1]? = some DyckStep.D ∧
      w.toList[k]? = some DyckStep.D ∧ 0 < k)

private lemma ud_prefix_nest_append_iff {u : DyckWord} (hu : u ≠ 0) (rest : DyckWord)
    {j : ℕ} :
    [DyckStep.U, DyckStep.D] <+: u.toList.drop j ++ [DyckStep.D] ++ rest.toList ↔
      [DyckStep.U, DyckStep.D] <+: u.toList.drop j := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨t ++ [DyckStep.D] ++ rest.toList, by
    simpa [List.append_assoc] using congrArg (· ++ [DyckStep.D] ++ rest.toList) ht⟩⟩
  rcases h with ⟨t, ht⟩
  rcases hdrop : u.toList.drop j with _ | ⟨a, as⟩
  · rw [hdrop] at ht; simp at ht
  · rcases as with _ | ⟨b, bs⟩
    · have hne : u.toList ≠ [] := DyckWord.toList_ne_nil.mpr hu
      have hlast : (u.toList.drop j).getLast (by simp [hdrop]) = DyckStep.D :=
        (List.getLast_drop _).trans (DyckWord.getLast_eq_D u hne)
      have ha : a = DyckStep.D := by simpa [hdrop] using hlast
      rw [hdrop, ha] at ht; simp at ht
    · rw [hdrop] at ht
      simp only [List.cons_append, List.cons.injEq] at ht
      exact ⟨bs, by rw [ht.1, ht.2.1]; rfl⟩

private lemma insertEmptyPairs_nest_add_left (u rest : DyckWord) {j m : ℕ}
    (hj : j ≤ u.toList.length) :
    insertEmptyPairs (u.nest + rest) (j + 1) m = (insertEmptyPairs u j m).nest + rest := by
  apply DyckWord.ext
  have hl : (u.nest + rest).toList = (DyckStep.U :: (u.toList ++ [DyckStep.D])) ++ rest.toList :=
    rfl
  have hL : (DyckStep.U :: (u.toList ++ [DyckStep.D])).length = u.toList.length + 2 := by simp
  have htk : (u.nest + rest).toList.take (j + 1) = [DyckStep.U] ++ u.toList.take j := by
    rw [hl, List.take_append_of_le_length (by omega), List.take_succ_cons,
      List.take_append_of_le_length hj]; rfl
  have hdk : (u.nest + rest).toList.drop (j + 1) = u.toList.drop j ++ [DyckStep.D] ++ rest.toList :=
    by rw [hl, List.drop_append_of_le_length (by omega), List.drop_succ_cons,
        List.drop_append_of_le_length hj, List.append_assoc]
  rw [insertEmptyPairs_toList, htk, hdk]
  change _ = ([DyckStep.U] ++ (insertEmptyPairs u j m).toList ++ [DyckStep.D]) ++ rest.toList
  simp [insertEmptyPairs_toList, List.append_assoc]

private lemma insertEmptyPairs_nest_add_right (u rest : DyckWord) (j m : ℕ) :
    insertEmptyPairs (u.nest + rest) (u.nest.toList.length + j) m =
      u.nest + insertEmptyPairs rest j m := by
  apply DyckWord.ext
  have hl : (u.nest + rest).toList = u.nest.toList ++ rest.toList := rfl
  rw [insertEmptyPairs_toList, hl, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]
  change _ = u.nest.toList ++ (insertEmptyPairs rest j m).toList
  simp [insertEmptyPairs_toList, List.append_assoc]

private lemma isTrailingOrDD_nest_add_left_iff {u : DyckWord} (hu : u ≠ 0) (rest : DyckWord)
    {j : ℕ} (hj : j ≤ u.toList.length) :
    IsTrailingOrDD (u.nest + rest) (j + 1) ↔ IsTrailingOrDD u j := by
  have hl : (u.nest + rest).toList = (DyckStep.U :: (u.toList ++ [DyckStep.D])) ++ rest.toList :=
    rfl
  have hlen : (u.nest + rest).toList.length = u.toList.length + 2 + rest.toList.length := by
    rw [hl, List.length_append]; simp
  have hget : ∀ t < u.toList.length, (u.nest + rest).toList[t + 1]? = u.toList[t]? := fun t ht ↦ by
    rw [hl, List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
      List.getElem?_append_left ht]
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · have hne : u.toList ≠ [] := DyckWord.toList_ne_nil.mpr hu
    have hpos : 0 < u.toList.length := List.length_pos_iff.mpr hne
    refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr ⟨by omega, ?_, ?_, by omega⟩⟩
    · rw [Nat.add_sub_cancel, show u.toList.length = (u.toList.length - 1) + 1 by omega,
        hget _ (by omega), List.getElem?_eq_getElem (Nat.sub_lt hpos one_pos),
        ← List.getLast_eq_getElem hne]
      exact congrArg some (DyckWord.getLast_eq_D u hne)
    · rw [hl, List.getElem?_append_left (by simp), List.getElem?_cons_succ,
        List.getElem?_append_right le_rfl]; simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have h0 : (u.nest + rest).toList[0]? = some DyckStep.U := by rw [hl]; rfl
      constructor
      · rintro (h | ⟨_, h1, _, _⟩); · omega
        · simp [h0] at h1
      · rintro (h | ⟨_, _, _, h⟩) <;> omega
    · have h1 : (u.nest + rest).toList[j + 1 - 1]? = u.toList[j - 1]? := by
        rw [Nat.add_sub_cancel, show j = (j - 1) + 1 by omega]; exact hget _ (by omega)
      simp only [IsTrailingOrDD, hlen, h1, hget j hj_lt, show j + 1 ≠ u.toList.length + 2 +
        rest.toList.length by omega, false_or, show j + 1 < u.toList.length + 2 +
        rest.toList.length by omega, true_and, Nat.succ_pos, and_true, hj_lt.ne, hj_lt, hj_pos]

private lemma isTrailingOrDD_nest_add_right_iff (u rest : DyckWord) {j : ℕ} (hj : 0 < j) :
    IsTrailingOrDD (u.nest + rest) (u.nest.toList.length + j) ↔ IsTrailingOrDD rest j := by
  have hl : (u.nest + rest).toList = u.nest.toList ++ rest.toList := rfl
  have hlen : (u.nest + rest).toList.length = u.nest.toList.length + rest.toList.length := by
    rw [hl, List.length_append]
  have h1 : (u.nest + rest).toList[u.nest.toList.length + j - 1]? = rest.toList[j - 1]? := by
    rw [hl, List.getElem?_append_right (by omega)]; congr 1; omega
  have h2 : (u.nest + rest).toList[u.nest.toList.length + j]? = rest.toList[j]? := by
    rw [hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [IsTrailingOrDD, hlen, h1, h2, hj, show 0 < u.nest.toList.length + j by omega, and_true]
  constructor <;> rintro (h | ⟨h1, h2, h3⟩)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, h2, h3⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, h2, h3⟩

private lemma insertEmptyPairs_master :
    ∀ n : ℕ, ∀ w : DyckWord, w.semilength = n → w ≠ 0 →
      ∀ k ≤ w.toList.length, ∀ m : ℕ, 1 ≤ m →
        ((¬ ([DyckStep.U, DyckStep.D] <+: w.toList.drop k) ∧
            rpfNatEval (insertEmptyPairs w k m) = rpfNatEval w) ↔ IsTrailingOrDD w k) ∧
        (rpfNatEval (insertEmptyPairs w k m) = rpfNatEval w →
          ∃ j : ℕ, j ≤ w.toList.length ∧ IsTrailingOrDD w j ∧
            insertEmptyPairs w k m = insertEmptyPairs w j m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw k hk m hm
    set x := w.toList.take k
    set y := w.toList.drop k
    have hx_bal : x.count DyckStep.D ≤ x.count DyckStep.U := w.count_D_le_count_U k
    rcases eq_or_lt_of_le hx_bal with hbal_eq | hbal_lt
    · set dx := w.take k hbal_eq.symm
      set dy := w.drop k hbal_eq.symm
      have hw_eq : w = dx + dy := DyckWord.ext (List.take_append_drop k w.toList).symm
      have hins_eq : insertEmptyPairs w k m = dx + contiguousEmptyPairs m + dy := DyckWord.ext rfl
      have heval_iff : rpfNatEval (insertEmptyPairs w k m) = rpfNatEval w ↔
          ∃ r : ℕ, dy = contiguousEmptyPairs r := by
        rw [hins_eq, hw_eq]; exact balanced_insert_eval_iff dx dy hm (hw_eq ▸ hw)
      refine ⟨?_, fun hev ↦ ?_⟩
      · constructor
        · rintro ⟨hnotud, hev⟩
          obtain ⟨r, hr⟩ := heval_iff.mp hev
          rcases r with _ | r
          · left
            have hy0 : y = [] := by
              change dy.toList = []; rw [hr, contiguousEmptyPairs_zero]; rfl
            have hlt : w.toList.length = k + y.length := by
              rw [← List.length_take_of_le hk, ← List.length_append, List.take_append_drop]
            simp [hy0] at hlt; omega
          · exfalso; apply hnotud
            change [DyckStep.U, DyckStep.D] <+: dy.toList
            rw [hr, contiguousEmptyPairs_succ_left, toList_add_eq, emptyPair_toList]
            exact ⟨_, rfl⟩
        · rintro (rfl | ⟨hlt, _, hkD, _⟩)
          · refine ⟨by simp [y], heval_iff.mpr ⟨0, DyckWord.ext ?_⟩⟩
            rw [contiguousEmptyPairs_zero, toList_zero_eq]; exact List.drop_eq_nil_of_le le_rfl
          · exfalso
            have hne : dy.toList ≠ [] := by
              change y ≠ []; intro h0; have : y.length = 0 := by simp [h0]
              simp [y] at this; omega
            have hwk : w.toList[k]? = dy.toList[0]? := by
              change w.toList[k]? = (w.toList.drop k)[0]?; rw [List.getElem?_drop, add_zero]
            have hhead : dy.toList[0]? = some DyckStep.U := by
              rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr hne)]
              exact congrArg some (by simpa [List.head_eq_getElem] using DyckWord.head_eq_U dy hne)
            rw [hkD, hhead] at hwk; cases hwk
      · obtain ⟨r, hr⟩ := heval_iff.mp hev
        have hterm : insertEmptyPairs w w.toList.length m = w + contiguousEmptyPairs m :=
          DyckWord.ext (by rw [insertEmptyPairs_toList, List.take_of_length_le le_rfl,
            List.drop_eq_nil_of_le le_rfl, List.append_nil]; rfl)
        refine ⟨w.toList.length, le_rfl, Or.inl rfl, ?_⟩
        rw [hins_eq, hterm, hw_eq, hr, add_assoc, ← contiguousEmptyPairs_add, add_comm m r,
          contiguousEmptyPairs_add, ← add_assoc]
    · set u := w.insidePart
      set rest := w.outsidePart
      have hw_d : u.nest + rest = w := DyckWord.nest_insidePart_add_outsidePart hw
      have hw_l : w.toList = u.nest.toList ++ rest.toList := by rw [← hw_d]; rfl
      set L := u.nest.toList.length
      have hL_eq : L = u.toList.length + 2 := by simp [L, DyckWord.nest]
      have hL_le : L ≤ w.toList.length := by rw [hw_l, List.length_append]; omega
      have hk_ne_L : k ≠ L := fun h ↦ by
        have hc := u.nest.count_U_eq_count_D
        have ht : w.toList.take L = u.nest.toList := by
          rw [hw_l, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        rw [← ht, ← h] at hc; change x.count .U = x.count .D at hc; omega
      have hk_pos : 0 < k := by
        by_contra h0; have hk0 : k = 0 := by omega
        subst hk0; change (w.toList.take 0).count .D < (w.toList.take 0).count .U at hbal_lt
        simp at hbal_lt
      rcases lt_or_gt_of_ne hk_ne_L with hlt_L | hgt_L
      · set j := k - 1
        have hj_le : j ≤ u.toList.length := by omega
        have hk_eq : k = j + 1 := by omega
        have hins_eq : insertEmptyPairs w k m = (insertEmptyPairs u j m).nest + rest := by
          rw [← hw_d, hk_eq]; exact insertEmptyPairs_nest_add_left u rest hj_le
        have heval_iff : rpfNatEval (insertEmptyPairs w k m) = rpfNatEval w ↔
            rpfNatEval (insertEmptyPairs u j m) = rpfNatEval u := by
          rw [hins_eq, ← hw_d]; exact rpfNatEval_nest_left_eq_iff _ _ _
        by_cases hu : u = 0
        · have hk1 : k = 1 := by rw [hu, toList_zero_eq, List.length_nil] at hj_le; omega
          have hnot_ev : rpfNatEval (insertEmptyPairs w k m) ≠ rpfNatEval w := by
            rw [ne_eq, heval_iff, hu, rpfNatEval_zero]
            refine (rpfNatEval_pos fun h0 ↦ ?_).ne'
            have hl := congrArg (fun d : DyckWord ↦ d.toList.length) h0
            simp only [insertEmptyPairs_toList, List.length_append,
              length_toList_contiguousEmptyPairs, toList_zero_eq, List.length_nil] at hl; omega
          have hnot_tr : ¬ IsTrailingOrDD w k := by
            rintro (heq | ⟨_, hkm1, _, _⟩); · omega
            · have h0 : w.toList[0]? = some DyckStep.U := by
                rw [hw_l]; change (DyckStep.U :: _)[0]? = _; rfl
              rw [hk1] at hkm1; simp [h0] at hkm1
          exact ⟨⟨fun ⟨_, h⟩ ↦ absurd h hnot_ev, fun h ↦ absurd h hnot_tr⟩,
            fun h ↦ absurd h hnot_ev⟩
        · have hih := ih u.semilength (hlen ▸ DyckWord.semilength_insidePart_lt hw) u rfl hu j
            hj_le m hm
          have hdk : w.toList.drop k = u.toList.drop j ++ [DyckStep.D] ++ rest.toList := by
            rw [hw_l, List.drop_append_of_le_length (by omega), hk_eq]
            change (DyckStep.U :: (u.toList ++ [DyckStep.D])).drop (j + 1) ++ rest.toList = _
            rw [List.drop_succ_cons, List.drop_append_of_le_length hj_le, List.append_assoc]
          have htr : IsTrailingOrDD w k ↔ IsTrailingOrDD u j := by
            rw [← hw_d, hk_eq]; exact isTrailingOrDD_nest_add_left_iff hu rest hj_le
          refine ⟨?_, fun hev ↦ ?_⟩
          · change ¬ ([DyckStep.U, DyckStep.D] <+: w.toList.drop k) ∧ _ ↔ _
            rw [heval_iff, hdk, ud_prefix_nest_append_iff hu rest, htr]; exact hih.1
          · obtain ⟨j', hj'_le, hj'_tr, hj'_eq⟩ := hih.2 (heval_iff.mp hev)
            refine ⟨j' + 1, by rw [hw_l, List.length_append]; omega,
              hw_d ▸ (isTrailingOrDD_nest_add_left_iff hu rest hj'_le).mpr hj'_tr, ?_⟩
            rw [hins_eq, hj'_eq, ← insertEmptyPairs_nest_add_left u rest hj'_le, hw_d]
      · set j := k - L
        have hrest_ne : rest ≠ 0 := fun h0 ↦ by
          have : w.toList.length = L := by rw [hw_l, h0, toList_zero_eq, List.append_nil]
          omega
        have hj_le : j ≤ rest.toList.length := by rw [hw_l, List.length_append] at hk; omega
        have hj_pos : 0 < j := by omega
        have hk_eq : k = L + j := by omega
        have hins_eq : insertEmptyPairs w k m = u.nest + insertEmptyPairs rest j m := by
          rw [← hw_d, hk_eq]; exact insertEmptyPairs_nest_add_right u rest j m
        have hins_rest_ne : insertEmptyPairs rest j m ≠ 0 := fun h0 ↦ by
          have hl := congrArg (fun d : DyckWord ↦ d.toList.length) h0
          simp only [insertEmptyPairs_toList, List.length_append,
            length_toList_contiguousEmptyPairs, toList_zero_eq, List.length_nil] at hl; omega
        have heval_iff : rpfNatEval (insertEmptyPairs w k m) = rpfNatEval w ↔
            rpfNatEval (insertEmptyPairs rest j m) = rpfNatEval rest := by
          rw [hins_eq, ← hw_d]; exact rpfNatEval_nest_add_eq_iff u _ _ hins_rest_ne hrest_ne
        have hih := ih rest.semilength (hlen ▸ DyckWord.semilength_outsidePart_lt hw) rest rfl
          hrest_ne j hj_le m hm
        have hdk : w.toList.drop k = rest.toList.drop j := by
          rw [hw_l, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        have htr : IsTrailingOrDD w k ↔ IsTrailingOrDD rest j := by
          rw [← hw_d, hk_eq]; exact isTrailingOrDD_nest_add_right_iff u rest hj_pos
        refine ⟨?_, fun hev ↦ ?_⟩
        · change ¬ ([DyckStep.U, DyckStep.D] <+: w.toList.drop k) ∧ _ ↔ _
          rw [heval_iff, hdk, htr]; exact hih.1
        · obtain ⟨j', hj'_le, hj'_tr, hj'_eq⟩ := hih.2 (heval_iff.mp hev)
          have hj'_pos : 0 < j' := by
            rcases hj'_tr with rfl | ⟨_, _, _, hp⟩
            · exact List.length_pos_iff.mpr (DyckWord.toList_ne_nil.mpr hrest_ne)
            · exact hp
          refine ⟨L + j', by rw [hw_l, List.length_append]; omega,
            hw_d ▸ (isTrailingOrDD_nest_add_right_iff u rest hj'_pos).mpr hj'_tr, ?_⟩
          rw [hins_eq, hj'_eq, ← insertEmptyPairs_nest_add_right u rest j' m, hw_d]

/-! ### Characterization, worked examples, and sufficiency theorem -/

/-- Exact positional characterization of inflatability points of a nontrivial `DyckWord`: either the
terminal position `k = w.toList.length` or an internal position strictly between two consecutive
closing steps `D, D`. -/
theorem inflatabilityPoint_iff_trailing_or_DD {w : DyckWord} (hw : w ≠ 0) (k : ℕ) :
    IsInflatabilityPoint w k ↔
      k = w.toList.length ∨
        (k < w.toList.length ∧ w.toList[k - 1]? = some DyckStep.D ∧
          w.toList[k]? = some DyckStep.D ∧ 0 < k) := by
  change IsInflatabilityPoint w k ↔ IsTrailingOrDD w k
  by_cases hk : k ≤ w.toList.length
  · have hm := (insertEmptyPairs_master w.semilength w rfl hw k hk 1 le_rfl).1
    rw [← hm, isInflatabilityPoint_def]
    refine ⟨fun ⟨_, _, hnot, w', hw'l, hinf⟩ ↦ ⟨hnot, ?_⟩, fun ⟨hnot, hev⟩ ↦ ?_⟩
    · have hw'_eq : insertEmptyPairs w k 1 = w' := DyckWord.ext (by
        rw [insertEmptyPairs_toList, contiguousEmptyPairs_one, emptyPair_toList, hw'l])
      rw [hw'_eq]; exact ((isInflationOf_iff w' w).mp hinf).1
    · refine ⟨hw, hk, hnot, insertEmptyPairs w k 1, ?_, (isInflationOf_iff _ _).mpr ⟨hev, ?_⟩⟩
      · rw [insertEmptyPairs_toList, contiguousEmptyPairs_one, emptyPair_toList]
      · rw [insertEmptyPairs_toList, List.length_append, List.length_append,
          length_toList_contiguousEmptyPairs, List.length_take_of_le hk, List.length_drop]; omega
  · constructor
    · intro h; exact absurd h.2.1 hk
    · rintro (rfl | ⟨hlt, _⟩) <;> omega

/-- Worked example (`RPFs.tex` L1630): `()` has only the terminal inflatability point `{2}`. -/
theorem inflatabilityPoints_emptyPair :
    { k : ℕ | IsInflatabilityPoint emptyPair k } = {2} := by
  ext k
  change IsInflatabilityPoint emptyPair k ↔ k ∈ ({2} : Set ℕ)
  rw [inflatabilityPoint_iff_trailing_or_DD emptyPair_ne_zero, emptyPair_toList,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hlt, h1, _, _⟩)
    · rfl
    · have : k = 1 := by simp at hlt; omega
      subst this; simp at h1
  · rintro rfl; exact Or.inl rfl

/-- Worked example (`RPFs.tex` L1634): `(()(()))` has inflatability points `{6, 7, 8}`. -/
theorem inflatabilityPoints_eight :
    { k : ℕ | IsInflatabilityPoint ((0 : DyckWord).nest + (0 : DyckWord).nest.nest).nest k } =
      {6, 7, 8} := by
  set w : DyckWord := ((0 : DyckWord).nest + (0 : DyckWord).nest.nest).nest
  have hwl : w.toList = [.U, .U, .D, .U, .U, .D, .D, .D] := rfl
  ext k
  change IsInflatabilityPoint w k ↔ k ∈ ({6, 7, 8} : Set ℕ)
  rw [inflatabilityPoint_iff_trailing_or_DD DyckWord.nest_ne_zero, hwl]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hlt, h1, h2, hpos⟩)
    · exact Or.inr (Or.inr rfl)
    · simp only [List.length_cons, List.length_nil] at hlt
      interval_cases k <;> simp at h1 h2 ⊢
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl

/-- Worked example (`RPFs.tex` L1638): `(()(()))()()()` has inflatability points `{6, 7, 14}`. -/
theorem inflatabilityPoints_eight_inflated :
    { k : ℕ | IsInflatabilityPoint
        (((0 : DyckWord).nest + (0 : DyckWord).nest.nest).nest + contiguousEmptyPairs 3) k } =
      {6, 7, 14} := by
  set w : DyckWord :=
    ((0 : DyckWord).nest + (0 : DyckWord).nest.nest).nest + contiguousEmptyPairs 3
  have hw_ne : w ≠ 0 := by simp [w, DyckWord.nest_ne_zero]
  have hwl : w.toList = [.U, .U, .D, .U, .U, .D, .D, .D, .U, .D, .U, .D, .U, .D] := by
    rw [toList_add_eq, contiguousEmptyPairs_succ, contiguousEmptyPairs_succ,
      contiguousEmptyPairs_one, toList_add_eq, toList_add_eq, emptyPair_toList]; rfl
  ext k
  change IsInflatabilityPoint w k ↔ k ∈ ({6, 7, 14} : Set ℕ)
  rw [inflatabilityPoint_iff_trailing_or_DD hw_ne, hwl]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hlt, h1, h2, hpos⟩)
    · exact Or.inr (Or.inr rfl)
    · simp only [List.length_cons, List.length_nil] at hlt
      interval_cases k <;> simp at h1 h2 ⊢
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl

/-- Theorem (`RPFs.tex` `thm:SufficiencyOfInfPoints`): (a) inserting `m ≥ 1` contiguous empty pairs
at any inflatability point of `w ≠ 0` yields an inflation of `w`; (b) conversely, every insertion
of `m ≥ 1` contiguous empty pairs into `w ≠ 0` preserving `rpfNatEval` yields the exact same
`DyckWord` as inserting at some inflatability point of `w`. -/
theorem sufficiency_of_inflatability_points {w : DyckWord} (hw : w ≠ 0) {k m : ℕ} (hm : 1 ≤ m) :
    (IsInflatabilityPoint w k →
      ∃ w' : DyckWord,
        w'.toList = w.toList.take k ++ (contiguousEmptyPairs m).toList ++ w.toList.drop k ∧
          IsInflationOf w' w) ∧
    (k ≤ w.toList.length → ∀ w' : DyckWord,
      w'.toList = w.toList.take k ++ (contiguousEmptyPairs m).toList ++ w.toList.drop k →
        rpfNatEval w' = rpfNatEval w →
          ∃ j : ℕ, IsInflatabilityPoint w j ∧
            w'.toList = w.toList.take j ++ (contiguousEmptyPairs m).toList ++ w.toList.drop j) := by
  refine ⟨fun hinf ↦ ?_, fun hk w' hw'l hev ↦ ?_⟩
  · have hk : k ≤ w.toList.length := hinf.2.1
    have htr : IsTrailingOrDD w k := (inflatabilityPoint_iff_trailing_or_DD hw k).mp hinf
    have hev := ((insertEmptyPairs_master w.semilength w rfl hw k hk m hm).1.mpr htr).2
    refine ⟨insertEmptyPairs w k m, insertEmptyPairs_toList w k m,
      (isInflationOf_iff _ _).mpr ⟨hev, ?_⟩⟩
    rw [insertEmptyPairs_toList, List.length_append, List.length_append,
      length_toList_contiguousEmptyPairs, List.length_take_of_le hk, List.length_drop]; omega
  · have hw'_eq : insertEmptyPairs w k m = w' :=
    DyckWord.ext (by rw [insertEmptyPairs_toList, hw'l])
    obtain ⟨j, _, hj_tr, hj_eq⟩ :=
      (insertEmptyPairs_master w.semilength w rfl hw k hk m hm).2 (hw'_eq ▸ hev)
    refine ⟨j, (inflatabilityPoint_iff_trailing_or_DD hw j).mpr hj_tr, ?_⟩
    rw [← hw'_eq, hj_eq, insertEmptyPairs_toList]

end Papers.arxiv_2102_02777
