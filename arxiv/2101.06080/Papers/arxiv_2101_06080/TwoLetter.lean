module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06080.Defs
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage

/-!
# Two-Letter RSK Bracketing, Young Partitions, Totality, and Ergodicity

Complete formalization of the two-letter (`k = 2`) analysis from A. M. Vershik and
N. V. Tsilevich, *Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080`), using standard Lean axioms.

## Main declarations

* `wordBracketPairs`, `isPairedIdx`, `isFreeIdx`, `wordRank`, `freeSubword_form`,
  `bracketRound`, `iterBracket`, `iterBracket_pairs_perm`:
  `21`-bracketing pairs, free/paired indices, rank `r(w)`, and equivalence with iterative
  adjacent `(1, 0)`-factor removal.
* `twoLetter_rsk_rank_and_Q`, `firstRowCount_one_eq_count_sub_rank`,
  `firstRowCount_one_append_zero`, `firstRowCount_one_append_one`, `wordRank_append_zero`,
  `wordRank_append_one`: RSK shape `sh(w)`, recording tableau `Q(w)`, and Lindley recurrences.
* `twoLetterGoodSet`, `measurableSet_twoLetterGoodSet`,
  `bernoulliMeasure_twoLetterGoodSet_compl`, `twoLetterGoodSet_eventually_paired`:
  Full-measure recurrence set via a finite-sum stopped random-walk bound.
* `twoLetter_youngCylRel_iff`, `twoLetter_rskP_eq_iff`,
  `twoLetter_youngTailRel_iff_on_goodSet`, `twoLetter_youngTailRel_iff_rskP_on_goodSet`,
  `twoLetter_tail_refinements`, `twoLetter_youngCyl_isTotal`,
  `twoLetter_deFinetti_imp_exists_youngTail`, `twoLetter_youngTail_isErgodic`, `prop_k2`:
  Explicit descriptions of `\bar{ξ}_n` and `\bar{η}_n`, tail refinements
  `τ_n ≺ ζ_n ≺ \bar{η}_n` mod 0, totality, and ergodicity for `k = 2`.

## Source correspondence

* Section 4.1 (`\label{sec:2}`, lines 163–172): bracketing and random-walk recurrence.
* Section 4.1, Lemma 1 (lines 176–178, sharp repaired statement): `twoLetter_rsk_rank_and_Q`.
* Section 4.1, Proposition 1 (`\label{prop:young2}`, lines 182–194): `twoLetter_youngCylRel_iff`,
  `twoLetter_rskP_eq_iff`, `twoLetter_youngTailRel_iff_on_goodSet`.
* Section 4.1, Corollary 2 (`\label{cor:tails}`, lines 196–201): `twoLetter_tail_refinements`.
* Section 4.1, Proposition 2 (`\label{prop:k2}`, lines 204–215): `twoLetter_youngCyl_isTotal`,
  `twoLetter_deFinetti_imp_exists_youngTail`, `twoLetter_youngTail_isErgodic`, `prop_k2`.

## Formalization notes

In Section 4.1, Lemma 1 (line 177 of `arXiv:2101.06080v1`), the paper writes that the second row
of `Q([x]_n)` contains the indices of the *free* `1`'s. In fact (with `0` = letter `1`,
`1` = letter `2`), the second row of `Q(w)` contains precisely the indices of the *paired* `0`'s
(`twoLetter_rsk_rank_and_Q`).
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory

/-! ### Iterative `21`-bracketing on two-letter words -/

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma count_zero_add_count_one (w : List (Fin 2)) : w.count 0 + w.count 1 = w.length := by
  induction w with
  | nil => simp
  | cons a _ ih => rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp <;> omega

private lemma count_fin2_00 : ([0] : List (Fin 2)).count 0 = 1 := by decide
private lemma count_fin2_01 : ([0] : List (Fin 2)).count 1 = 0 := by decide
private lemma count_fin2_10 : ([1] : List (Fin 2)).count 0 = 0 := by decide
private lemma count_fin2_11 : ([1] : List (Fin 2)).count 1 = 1 := by decide

private def bracketStep (st : List ℕ × List (ℕ × ℕ)) (idx : ℕ) (a : Fin 2) :
    List ℕ × List (ℕ × ℕ) :=
  if a = 1 then (idx :: st.1, st.2)
  else match st.1 with
    | [] => ([], st.2)
    | i :: rest => (rest, st.2 ++ [(i, idx)])

private def stackFoldIdx :
    List (ℕ × Fin 2) → List ℕ × List (ℕ × ℕ) → List ℕ × List (ℕ × ℕ)
  | [], st => st
  | (idx, a) :: rest, st => stackFoldIdx rest (bracketStep st idx a)

private lemma stackFoldIdx_append (l₁ l₂ : List (ℕ × Fin 2)) (st : List ℕ × List (ℕ × ℕ)) :
    stackFoldIdx (l₁ ++ l₂) st = stackFoldIdx l₂ (stackFoldIdx l₁ st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons x rest ih => rcases x with ⟨i, a⟩; exact ih (bracketStep st i a)

private def indexedWord (w : List (Fin 2)) : List (ℕ × Fin 2) :=
  List.ofFn fun i : Fin w.length ↦ (i.val, w[i])

private lemma indexedWord_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    indexedWord (w ++ [a]) = indexedWord w ++ [(w.length, a)] := by
  apply List.ext_getElem (by simp [indexedWord])
  intro i hi _
  simp only [indexedWord, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hin
  · exact Prod.ext rfl (List.getElem_append_left hin)
  · have hEq : i = w.length := by simp [indexedWord] at hi; omega
    subst hEq; simp

private def bracketState (w : List (Fin 2)) : List ℕ × List (ℕ × ℕ) :=
  stackFoldIdx (indexedWord w) ([], [])

private lemma bracketState_nil : bracketState [] = ([], []) := by rfl

private lemma bracketState_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    bracketState (w ++ [a]) = bracketStep (bracketState w) w.length a := by
  simp [bracketState, indexedWord_append_singleton, stackFoldIdx_append, stackFoldIdx]

/-- The list of matched `(i, j)` pairs produced by bracketing `(1, 0)` (`21` in 1-indexed
notation) factors in a two-letter word `w : List (Fin 2)`. -/
def wordBracketPairs (w : List (Fin 2)) : List (ℕ × ℕ) := (bracketState w).2

@[simp]
lemma wordBracketPairs_nil : wordBracketPairs [] = [] := by rfl

/-- An index `i` is *paired* in `w` if it occurs in some matched pair of `wordBracketPairs w`. -/
def isPairedIdx (w : List (Fin 2)) (i : ℕ) : Prop :=
  ∃ p ∈ wordBracketPairs w, i = p.1 ∨ i = p.2

lemma isPairedIdx_iff (w : List (Fin 2)) (i : ℕ) :
    isPairedIdx w i ↔ ∃ p ∈ wordBracketPairs w, i = p.1 ∨ i = p.2 := by rfl

/-- An index `i < w.length` is *free* in `w` if it is not paired in `w`. -/
def isFreeIdx (w : List (Fin 2)) (i : ℕ) : Prop := i < w.length ∧ ¬ isPairedIdx w i

lemma isFreeIdx_iff (w : List (Fin 2)) (i : ℕ) :
    isFreeIdx w i ↔ i < w.length ∧ ¬ isPairedIdx w i := by rfl

lemma isFreeIdx_lt_length {w : List (Fin 2)} {i : ℕ} (hi : isFreeIdx w i) : i < w.length :=
  ((isFreeIdx_iff w i).mp hi).1

/-- The bracketing rank `r(w)` of a two-letter word: the total number of matched pairs. -/
def wordRank (w : List (Fin 2)) : ℕ := (wordBracketPairs w).length

lemma wordRank_def (w : List (Fin 2)) : wordRank w = (wordBracketPairs w).length := by rfl

@[simp]
lemma wordRank_nil : wordRank [] = 0 := by rfl

private lemma bracketState_invariants (w : List (Fin 2)) :
    (∀ p ∈ (bracketState w).2, ∃ h1 : p.1 < w.length, ∃ h2 : p.2 < w.length,
      p.1 < p.2 ∧ w[p.1]'h1 = 1 ∧ w[p.2]'h2 = 0) ∧
    (∀ i, i ∈ (bracketState w).1 ↔
      ∃ hi : i < w.length, ¬ isPairedIdx w i ∧ w[i]'hi = 1) ∧
    (∀ i j (hi : i < w.length), ¬ isPairedIdx w i → w[i]'hi = 0 →
      j ∈ (bracketState w).1 → i < j) ∧
    (bracketState w).1.Pairwise (· > ·) ∧
    (bracketState w).1.length + wordRank w = w.count 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨by simp [bracketState_nil], fun _ ↦ by simp [bracketState_nil],
      fun _ _ hi ↦ by simp at hi, by simp [bracketState_nil], by simp [bracketState_nil]⟩
  | append_singleton w a ih =>
    rcases ih with ⟨hpairs, hstack, hfree0, hpw, hcnt⟩
    have hstep := bracketState_append_singleton w a
    have hlift : ∀ p ∈ (bracketState w).2,
        ∃ h1 : p.1 < (w ++ [a]).length, ∃ h2 : p.2 < (w ++ [a]).length,
          p.1 < p.2 ∧ (w ++ [a])[p.1]'h1 = 1 ∧ (w ++ [a])[p.2]'h2 = 0 := fun p hp ↦ by
      rcases hpairs p hp with ⟨h1, h2, hlt, hw1, hw2⟩
      exact ⟨by simp; omega, by simp; omega, hlt, by rwa [List.getElem_append_left h1],
        by rwa [List.getElem_append_left h2]⟩
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases hS : (bracketState w).1 with
      | nil =>
        have hst : bracketState (w ++ [0]) = ([], (bracketState w).2) := by
          rw [hstep, bracketStep, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hS]
        have hpairEq : ∀ i, isPairedIdx (w ++ [0]) i ↔ isPairedIdx w i :=
          fun i ↦ by simp [isPairedIdx, wordBracketPairs, hst]
        refine ⟨fun p hp ↦ hlift p (by simpa [hst] using hp), ?_,
          fun _ _ _ _ _ hj ↦ by simp [hst] at hj, by simp [hst], ?_⟩
        · intro i; rw [hst]; simp only [List.not_mem_nil, false_iff]; rintro ⟨hi, hnp, hwi⟩
          by_cases hlt : i < w.length
          · rw [List.getElem_append_left hlt] at hwi
            exact List.not_mem_nil (hS ▸ (hstack i).mpr ⟨hlt, (hpairEq i).not.mp hnp, hwi⟩)
          · have heq : i = w.length := by simp at hi; omega
            subst heq; simp at hwi
        · simp only [hst, wordRank, wordBracketPairs, List.length_nil, List.count_append,
            count_fin2_01]
          rw [hS, List.length_nil, wordRank_def, wordBracketPairs] at hcnt; omega
      | cons top rest =>
        have hst : bracketState (w ++ [0]) = (rest, (bracketState w).2 ++ [(top, w.length)]) := by
          rw [hstep, bracketStep, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hS]
        rcases (hstack top).mp (by rw [hS]; simp) with ⟨htop_lt, _, htop_val⟩
        have hpair_iff : ∀ i, isPairedIdx (w ++ [0]) i ↔
            isPairedIdx w i ∨ i = top ∨ i = w.length := fun i ↦ by
          simp only [isPairedIdx, wordBracketPairs, hst, List.mem_append, List.mem_singleton]
          exact ⟨fun ⟨p, hp, hi⟩ ↦ hp.elim (fun h ↦ Or.inl ⟨p, h, hi⟩)
              (fun h ↦ Or.inr (by subst h; exact hi)),
            fun h ↦ h.elim (fun ⟨p, hp, hi⟩ ↦ ⟨p, Or.inl hp, hi⟩)
              (fun hi ↦ ⟨(top, w.length), Or.inr rfl, hi⟩)⟩
        rw [hS, List.pairwise_cons] at hpw
        have htop_not : top ∉ rest := fun hm ↦ lt_irrefl top (hpw.1 top hm)
        refine ⟨?_, ?_, ?_, by rw [hst]; exact hpw.2, ?_⟩
        · intro p hp; rw [hst, List.mem_append, List.mem_singleton] at hp
          exact hp.elim (hlift p) fun h ↦ h ▸ ⟨by simp; omega, by simp, htop_lt,
            by rwa [List.getElem_append_left htop_lt], by simp⟩
        · intro i; rw [hst]; constructor
          · intro hir
            rcases (hstack i).mp (by rw [hS]; exact List.mem_cons_of_mem top hir) with
              ⟨hi_lt, hi_np, hi_val⟩
            refine ⟨by simp; omega, ?_, by rwa [List.getElem_append_left hi_lt]⟩
            rw [hpair_iff]
            exact fun h ↦ h.elim hi_np fun h ↦ h.elim (fun e ↦ htop_not (e ▸ hir)) (by omega)
          · rintro ⟨hi_lt, hi_np, hi_val⟩
            rw [hpair_iff] at hi_np; push Not at hi_np
            have hi' : i < w.length := by simp at hi_lt; omega
            rw [List.getElem_append_left hi'] at hi_val
            have hiS := (hstack i).mpr ⟨hi', hi_np.1, hi_val⟩
            rw [hS, List.mem_cons] at hiS; exact hiS.resolve_left hi_np.2.1
        · intro i j hi hnp hwi hj
          rw [hst] at hj; rw [hpair_iff] at hnp; push Not at hnp
          have hi' : i < w.length := by simp at hi; omega
          rw [List.getElem_append_left hi'] at hwi
          exact hfree0 i j hi' hnp.1 hwi (hS ▸ List.mem_cons_of_mem top hj)
        · simp only [hst, wordRank, wordBracketPairs, List.length_append, List.length_singleton,
            List.count_append, count_fin2_01]
          rw [hS, List.length_cons, wordRank_def, wordBracketPairs] at hcnt; omega
    · have hst :
          bracketState (w ++ [1]) = (w.length :: (bracketState w).1, (bracketState w).2) := by
        rw [hstep, bracketStep, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hpairEq : ∀ i, isPairedIdx (w ++ [1]) i ↔ isPairedIdx w i :=
        fun i ↦ by simp [isPairedIdx, wordBracketPairs, hst]
      refine ⟨fun p hp ↦ hlift p (by simpa [hst] using hp), ?_, ?_, ?_, ?_⟩
      · intro i; rw [hst, List.mem_cons]; constructor
        · rintro (rfl | hiS)
          · refine ⟨by simp, ?_, by simp⟩
            rw [hpairEq]; rintro ⟨p, hp, hEq | hEq⟩
            · rcases hpairs p hp with ⟨h1, _⟩; omega
            · rcases hpairs p hp with ⟨_, h2, _⟩; omega
          · rcases (hstack i).mp hiS with ⟨hi_lt, hi_np, hi_val⟩
            exact ⟨by simp; omega, (hpairEq i).not.mpr hi_np,
              by rwa [List.getElem_append_left hi_lt]⟩
        · rintro ⟨hi_lt, hi_np, hi_val⟩
          by_cases hEq : i = w.length
          · exact Or.inl hEq
          · have hi' : i < w.length := by simp at hi_lt; omega
            rw [List.getElem_append_left hi'] at hi_val
            exact Or.inr ((hstack i).mpr ⟨hi', (hpairEq i).not.mp hi_np, hi_val⟩)
      · intro i j hi hnp hwi hj
        rw [hst, List.mem_cons] at hj
        have hi' : i < w.length := by
          by_contra hge; have heq : i = w.length := by simp at hi; omega
          subst heq; simp at hwi
        rw [List.getElem_append_left hi'] at hwi
        exact hj.elim (fun h ↦ h ▸ hi') (hfree0 i j hi' ((hpairEq i).not.mp hnp) hwi)
      · rw [hst, List.pairwise_cons]; exact ⟨fun j hj ↦ ((hstack j).mp hj).1, hpw⟩
      · simp only [hst, wordRank, wordBracketPairs, List.length_cons, List.count_append,
          count_fin2_11]
        rw [wordRank_def, wordBracketPairs] at hcnt; omega

lemma wordBracketPairs_spec {w : List (Fin 2)} {p : ℕ × ℕ} (hp : p ∈ wordBracketPairs w) :
    ∃ h1 : p.1 < w.length, ∃ h2 : p.2 < w.length, p.1 < p.2 ∧ w[p.1]'h1 = 1 ∧ w[p.2]'h2 = 0 :=
  (bracketState_invariants w).1 p hp

lemma isPairedIdx_lt_length {w : List (Fin 2)} {i : ℕ} (hi : isPairedIdx w i) : i < w.length :=
  hi.elim fun _ ⟨hp, h⟩ ↦ h.elim (fun e ↦ e ▸ (wordBracketPairs_spec hp).1)
    (fun e ↦ e ▸ (wordBracketPairs_spec hp).2.1)

lemma wordRank_le_count_one (w : List (Fin 2)) : wordRank w ≤ w.count 1 := by
  have h := (bracketState_invariants w).2.2.2.2; omega

lemma wordRank_le_count_zero (w : List (Fin 2)) : wordRank w ≤ w.count 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    have hstep := bracketState_append_singleton w a
    rw [wordRank_def, wordBracketPairs] at ih
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases hS : (bracketState w).1 <;>
        simp [wordRank, wordBracketPairs, hstep, bracketStep, hS, List.count_append] <;> omega
    · simp [wordRank, wordBracketPairs, hstep, bracketStep, List.count_append]; omega

/-- Every free `0` appears strictly before every free `1`: the free subword has the form
`0^a 1^b`. -/
theorem freeSubword_form (w : List (Fin 2)) {i j : ℕ} (hij : i < j)
    (hi : isFreeIdx w i) (hj : isFreeIdx w j) :
    w[i]'(isFreeIdx_lt_length hi) ≤ w[j]'(isFreeIdx_lt_length hj) := by
  rcases (isFreeIdx_iff w i).mp hi with ⟨hi_lt, hi_np⟩
  rcases (isFreeIdx_iff w j).mp hj with ⟨hj_lt, hj_np⟩
  by_contra hlt; push Not at hlt
  have hwi : w[i]'hi_lt = 1 := (fin2_eq_zero_or_one _).resolve_left fun h ↦ by
    rw [h] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
  have hwj : w[j]'hj_lt = 0 := (fin2_eq_zero_or_one _).resolve_right fun h ↦ by
    rw [h] at hlt; exact not_lt_of_ge (Fin.le_last _) hlt
  have hji : j < i := (bracketState_invariants w).2.2.1 j i hj_lt hj_np hwj
    (((bracketState_invariants w).2.1 i).mpr ⟨hi_lt, hi_np, hwi⟩)
  omega

/-! #### Equivalence with iterative adjacent `(1, 0)`-factor removal -/

/-- One round of bracketing all adjacent `(1, 0)` (`21` in 1-indexed notation) factors in an
indexed subword, returning `(remainingSubword, newlyBracketedPairs)`. -/
def bracketRound : List (ℕ × Fin 2) → List (ℕ × Fin 2) × List (ℕ × ℕ)
  | [] => ([], [])
  | [x] => ([x], [])
  | (i, a) :: (j, b) :: rest =>
      if a = 1 ∧ b = 0 then
        let res := bracketRound rest; (res.1, (i, j) :: res.2)
      else
        let res := bracketRound ((j, b) :: rest); ((i, a) :: res.1, res.2)

private lemma bracketRound_props (l : List (ℕ × Fin 2)) :
    List.Sublist (bracketRound l).1 l ∧
    ((bracketRound l).2 ≠ [] → (bracketRound l).1.length < l.length) ∧
    ((bracketRound l).2 = [] → (l.map Prod.snd).SortedLE ∧ (bracketRound l).1 = l) ∧
    (∀ q ∈ (bracketRound l).2, (q.1, (1 : Fin 2)) ∈ l ∧ (q.2, (0 : Fin 2)) ∈ l) ∧
    (∀ p ∈ l, p ∈ (bracketRound l).1 ∨ ∃ q ∈ (bracketRound l).2, p.1 = q.1 ∨ p.1 = q.2) ∧
    ((l.map Prod.fst).Nodup →
      ∀ p ∈ (bracketRound l).1, ∀ q ∈ (bracketRound l).2, p.1 ≠ q.1 ∧ p.1 ≠ q.2) := by
  match l with
  | [] => simp [bracketRound, List.sortedLE_iff_pairwise]
  | [x] => simp [bracketRound, List.sortedLE_iff_pairwise]
  | (i, a) :: (j, b) :: rest =>
    simp only [bracketRound]
    by_cases hab : a = 1 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
      rcases bracketRound_props rest with ⟨hsub, _, _, hq_mem, hp_cov, hdisj⟩
      refine ⟨(hsub.cons (j, 0)).cons (i, 1), fun _ ↦ by have := hsub.length_le; simp; omega,
        fun h ↦ by simp at h, fun q hq ↦ ?_, fun p hp ↦ ?_, fun hnd p hp q hq ↦ ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'; · simp
        rcases hq_mem q hq' with ⟨h1, h2⟩; simp [h1, h2]
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inr ⟨(i, j), List.mem_cons_self .., Or.inl rfl⟩
        rcases List.mem_cons.mp hp' with rfl | hp''
        · exact Or.inr ⟨(i, j), List.mem_cons_self .., Or.inr rfl⟩
        exact (hp_cov p hp'').imp id fun ⟨q, hq, hEq⟩ ↦ ⟨q, List.mem_cons_of_mem _ hq, hEq⟩
      · rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd
        have hp_fst : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, hsub.subset hp, rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨fun h ↦ hnd.1 (List.mem_cons_of_mem _ (by simpa [h] using hp_fst)),
            fun h ↦ hnd.2.1 (by simpa [h] using hp_fst)⟩
        · exact hdisj hnd.2.2 p hp q hq'
    · simp only [hab, ↓reduceIte]
      rcases bracketRound_props ((j, b) :: rest) with ⟨hsub, hlt, hnil, hq_mem, hp_cov, hdisj⟩
      refine ⟨hsub.cons_cons (i, a), fun h ↦ by have := hlt h; simp at this ⊢; omega,
        fun h ↦ ?_, fun q hq ↦ by rcases hq_mem q hq with ⟨h1, h2⟩; simp [h1, h2],
        fun p hp ↦ ?_, fun hnd p hp q hq ↦ ?_⟩
      · rcases hnil h with ⟨hsort, hrem⟩; refine ⟨?_, by simp [hrem]⟩
        simp only [List.map_cons, List.sortedLE_iff_pairwise, List.pairwise_cons] at hsort ⊢
        have hle : a ≤ b := by
          rcases fin2_eq_zero_or_one a with rfl | rfl <;>
          rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp_all
        refine ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hle)
          (fun hx' ↦ le_trans hle (hsort.1 x hx')), hsort.1, hsort.2⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inl (List.mem_cons_self ..)
        exact (hp_cov p hp').imp (List.mem_cons_of_mem _) id
      · rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hp with rfl | hp'
        · rcases hq_mem q hq with ⟨h1, h2⟩
          exact ⟨fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(q.1, 1), h1, rfl⟩),
            fun h ↦ hnd.1 (h ▸ List.mem_map.mpr ⟨(q.2, 0), h2, rfl⟩)⟩
        · exact hdisj hnd.2 p hp' q hq

private def iterBracketAux (l : List (ℕ × Fin 2)) : List (ℕ × Fin 2) × List (ℕ × ℕ) :=
  let res := bracketRound l
  if _h : res.2 = [] then (res.1, [])
  else
    let recRes := iterBracketAux res.1
    (recRes.1, res.2 ++ recRes.2)
termination_by l.length
decreasing_by exact (bracketRound_props l).2.1 _h

/-- Iterated adjacent `(1, 0)`-factor bracketing on `w : List (Fin 2)`, returning
`(freeIndexedLetters, allBracketedPairs)`. -/
def iterBracket (w : List (Fin 2)) : List (ℕ × Fin 2) × List (ℕ × ℕ) :=
  iterBracketAux (indexedWord w)

private lemma stackFoldIdx_snd_shift (l : List (ℕ × Fin 2)) (s : List ℕ) (p : List (ℕ × ℕ)) :
    (stackFoldIdx l (s, p)).1 = (stackFoldIdx l (s, [])).1 ∧
    (stackFoldIdx l (s, p)).2 = p ++ (stackFoldIdx l (s, [])).2 := by
  induction l generalizing s p with
  | nil => simp [stackFoldIdx]
  | cons x rest ih =>
    rcases x with ⟨idx, a⟩; simp only [stackFoldIdx, bracketStep]; split_ifs
    · exact ih (idx :: s) p
    · cases s with
      | nil => exact ih [] p
      | cons top s' =>
        have h1 := ih s' (p ++ [(top, idx)]); have h2 := ih s' [(top, idx)]
        exact ⟨h1.1.trans h2.1.symm, by simp [h1.2, h2.2, List.append_assoc]⟩

private lemma stackFoldIdx_bracketRound (l : List (ℕ × Fin 2)) (st : List ℕ × List (ℕ × ℕ)) :
    (stackFoldIdx l st).1 = (stackFoldIdx (bracketRound l).1 st).1 ∧
    (stackFoldIdx l st).2.Perm ((bracketRound l).2 ++ (stackFoldIdx (bracketRound l).1 st).2) := by
  match l with
  | [] => simp [bracketRound, stackFoldIdx]
  | [x] => simp [bracketRound, stackFoldIdx]
  | (i, a) :: (j, b) :: rest =>
    simp only [bracketRound]; split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩
      have hstep2 : bracketStep (bracketStep st i 1) j 0 = (st.1, st.2 ++ [(i, j)]) := by
        simp [bracketStep]
      have hsh1 := stackFoldIdx_snd_shift rest st.1 (st.2 ++ [(i, j)])
      have hsh2 := stackFoldIdx_snd_shift rest st.1 st.2
      have ih := stackFoldIdx_bracketRound rest st
      simp only [stackFoldIdx, hstep2]
      refine ⟨hsh1.1.trans (hsh2.1.symm.trans ih.1), ?_⟩
      rw [hsh1.2]
      have hperm1 : ((st.2 ++ [(i, j)]) ++ (stackFoldIdx rest (st.1, [])).2).Perm
          ((i, j) :: (st.2 ++ (stackFoldIdx rest (st.1, [])).2)) := by
        rw [List.append_assoc]; exact List.perm_middle
      rw [← hsh2.2] at hperm1; exact hperm1.trans (List.Perm.cons (i, j) ih.2)
    · simp only [stackFoldIdx]
      exact stackFoldIdx_bracketRound ((j, b) :: rest) (bracketStep st i a)

private lemma stackFoldIdx_eq_nil_of_sorted (l : List (ℕ × Fin 2))
    (hs : (l.map Prod.snd).SortedLE) : (stackFoldIdx l ([], [])).2 = [] := by
  suffices ∀ s, (∀ x ∈ l, s ≠ [] → x.2 = 1) → (stackFoldIdx l (s, [])).2 = [] from
    this [] (fun _ _ h ↦ absurd rfl h)
  induction l with
  | nil => intro _ _; simp [stackFoldIdx]
  | cons x rest ih =>
    rcases x with ⟨i, a⟩; intro s hcond
    rw [List.map_cons, List.sortedLE_iff_pairwise, List.pairwise_cons] at hs
    have hrest : (rest.map Prod.snd).SortedLE := List.sortedLE_iff_pairwise.mpr hs.2
    simp only [stackFoldIdx, bracketStep]
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · have hs0 : s = [] := by
        by_contra hne; have h1 := hcond (i, 0) (List.mem_cons_self ..) hne; simp at h1
      subst hs0; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
      exact ih hrest [] (fun _ _ h ↦ absurd rfl h)
    · simp only [↓reduceIte]
      exact ih hrest (i :: s) fun y hy _ ↦
        le_antisymm (Fin.le_last _) (hs.1 y.2 (List.mem_map.mpr ⟨y, hy, rfl⟩))

private lemma iterBracketAux_spec (l : List (ℕ × Fin 2)) (hnd : (l.map Prod.fst).Nodup) :
    ((iterBracketAux l).1.map Prod.snd).SortedLE ∧
    (iterBracketAux l).2.Perm (stackFoldIdx l ([], [])).2 ∧
    (∀ p, p ∈ (iterBracketAux l).1 ↔
      p ∈ l ∧ ∀ q ∈ (iterBracketAux l).2, p.1 ≠ q.1 ∧ p.1 ≠ q.2) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    subst hn; rw [iterBracketAux]
    rcases bracketRound_props l with ⟨hsub, hlt, hnil_fn, _, hp_cov, hdisj⟩
    by_cases hnil : (bracketRound l).2 = []
    · simp only [hnil, ↓reduceDIte]
      rcases hnil_fn hnil with ⟨hsort, hrem⟩; rw [hrem]
      exact ⟨hsort, by simp [stackFoldIdx_eq_nil_of_sorted l hsort], fun _ ↦ by simp⟩
    · simp only [hnil, ↓reduceDIte]
      rcases ih _ (hlt hnil) _ (hnd.sublist (hsub.map Prod.fst)) rfl with
        ⟨hsort, hperm_rec, hfree_rec⟩
      have hbr := stackFoldIdx_bracketRound l ([], [])
      refine ⟨hsort, (List.Perm.append_left _ hperm_rec).trans hbr.2.symm, fun p ↦ ?_⟩
      rw [hfree_rec]; constructor
      · rintro ⟨hp1, hno_rec⟩
        exact ⟨hsub.subset hp1, fun q hq ↦ (List.mem_append.mp hq).elim
          (hdisj hnd p hp1 q) (hno_rec q)⟩
      · rintro ⟨hpl, hno_all⟩
        refine ⟨(hp_cov p hpl).elim id fun ⟨q, hq, h⟩ ↦ ?_,
          fun q hq ↦ hno_all q (List.mem_append_right _ hq)⟩
        exact h.elim (fun h1 ↦ absurd h1 (hno_all q (List.mem_append_left _ hq)).1)
          (fun h2 ↦ absurd h2 (hno_all q (List.mem_append_left _ hq)).2)

private lemma nodup_fst_indexedWord (w : List (Fin 2)) :
    ((indexedWord w).map Prod.fst).Nodup := by
  rw [indexedWord, List.map_ofFn]; exact List.nodup_ofFn.mpr fun _ _ h ↦ Fin.ext h

/-- Iterated adjacent `(1, 0)`-factor bracketing produces the exact same multiset of matched pairs
as `wordBracketPairs w`. -/
theorem iterBracket_pairs_perm (w : List (Fin 2)) :
    (iterBracket w).2.Perm (wordBracketPairs w) :=
  (iterBracketAux_spec _ (nodup_fst_indexedWord w)).2.1

/-- Iterated adjacent `(1, 0)`-factor bracketing yields the same rank as `wordRank w`. -/
theorem iterBracket_rank_eq (w : List (Fin 2)) : (iterBracket w).2.length = wordRank w :=
  (iterBracket_pairs_perm w).length_eq

/-- Iterated adjacent `(1, 0)`-factor bracketing pairs the exact same indices as `isPairedIdx w`. -/
theorem iterBracket_paired_iff (w : List (Fin 2)) (i : ℕ) :
    (∃ p ∈ (iterBracket w).2, i = p.1 ∨ i = p.2) ↔ isPairedIdx w i := by
  have hperm := iterBracket_pairs_perm w
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hperm.subset hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hperm.symm.subset hp, h⟩⟩

/-- The subword remaining after iterated adjacent `(1, 0)`-factor removal is sorted (`0^a 1^b`). -/
theorem iterBracket_free_sorted (w : List (Fin 2)) :
    ((iterBracket w).1.map Prod.snd).SortedLE :=
  (iterBracketAux_spec _ (nodup_fst_indexedWord w)).1

/-- The indices remaining after iterated adjacent `(1, 0)`-factor removal are precisely the free
indices of `w`. -/
theorem iterBracket_free_iff (w : List (Fin 2)) (i : ℕ) :
    (∃ a, (i, a) ∈ (iterBracket w).1) ↔ isFreeIdx w i := by
  have hspec := (iterBracketAux_spec _ (nodup_fst_indexedWord w)).2.2
  have hpair := iterBracket_paired_iff w i
  constructor
  · rintro ⟨a, ha⟩
    rcases (hspec (i, a)).mp ha with ⟨hmem, hno⟩
    rcases List.mem_ofFn.mp hmem with ⟨idx, hidx⟩
    have hi : i < w.length := by have : idx.val = i := congrArg Prod.fst hidx; omega
    refine ⟨hi, fun hp ↦ ?_⟩
    rcases hpair.mpr hp with ⟨q, hq, h1 | h2⟩
    · exact (hno q hq).1 h1
    · exact (hno q hq).2 h2
  · rintro ⟨hi, hnp⟩
    refine ⟨w[i]'hi, (hspec (i, w[i]'hi)).mpr ⟨List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩, fun q hq ↦ ?_⟩⟩
    exact ⟨fun h1 ↦ hnp (hpair.mp ⟨q, hq, Or.inl h1⟩),
      fun h2 ↦ hnp (hpair.mp ⟨q, hq, Or.inr h2⟩)⟩

/-! ### Explicit two-letter RSK tableaux, rank, `Q(w)`, and Lindley recurrences -/

private def twoLetterTableau (c0 c1 r : ℕ) : List (List (Fin 2)) :=
  if c0 + c1 = 0 then []
  else if r = 0 then [List.replicate c0 0 ++ List.replicate c1 1]
  else [List.replicate c0 0 ++ List.replicate c1 1, List.replicate r 1]

private lemma rowInsert_twoLetterTableau_one (c0 c1 r : ℕ) (h0 : c0 + c1 = 0 → r = 0) :
    TauCeti.rowInsert (1 : Fin 2) (twoLetterTableau c0 c1 r) =
      twoLetterTableau c0 (c1 + 1) r ∧
    TauCeti.rowInsertIndex (1 : Fin 2) (twoLetterTableau c0 c1 r) = 0 := by
  have hall : ∀ z ∈ (twoLetterTableau c0 c1 r).headD [], z ≤ (1 : Fin 2) := fun z _ ↦ Fin.le_last z
  rw [TauCeti.rowInsert_of_forall_le hall, TauCeti.rowInsertIndex_of_forall_le hall]
  refine ⟨?_, rfl⟩
  unfold twoLetterTableau; simp only [show c0 + (c1 + 1) ≠ 0 by omega, ↓reduceIte]
  by_cases hsum : c0 + c1 = 0
  · obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ c0 = 0 ∧ c1 = 0 := ⟨h0 hsum, by omega, by omega⟩
    simp
  · simp only [hsum, ↓reduceIte]
    split_ifs <;> simp [TauCeti.appendToRow_zero_cons, List.replicate_succ', List.append_assoc]

private lemma rowInsert_twoLetterTableau_zero_empty (c0 r : ℕ) (h0 : c0 = 0 → r = 0) :
    TauCeti.rowInsert (0 : Fin 2) (twoLetterTableau c0 0 r) =
      twoLetterTableau (c0 + 1) 0 r ∧
    TauCeti.rowInsertIndex (0 : Fin 2) (twoLetterTableau c0 0 r) = 0 := by
  have hall : ∀ z ∈ (twoLetterTableau c0 0 r).headD [], z ≤ (0 : Fin 2) := fun z hz ↦ by
    unfold twoLetterTableau at hz; split_ifs at hz <;> simp_all
  rw [TauCeti.rowInsert_of_forall_le hall, TauCeti.rowInsertIndex_of_forall_le hall]
  refine ⟨?_, rfl⟩
  unfold twoLetterTableau; simp only [show c0 + 1 + 0 ≠ 0 by omega, ↓reduceIte]
  by_cases hsum : c0 + 0 = 0
  · obtain ⟨rfl, rfl⟩ : c0 = 0 ∧ r = 0 := ⟨by omega, h0 (by omega)⟩
    simp
  · simp only [hsum, ↓reduceIte]
    split_ifs <;> simp [TauCeti.appendToRow_zero_cons, List.replicate_succ']

private lemma rowInsert_twoLetterTableau_zero_pos (c0 c1 r : ℕ) :
    TauCeti.rowInsert (0 : Fin 2) (twoLetterTableau c0 (c1 + 1) r) =
      twoLetterTableau (c0 + 1) c1 (r + 1) ∧
    TauCeti.rowInsertIndex (0 : Fin 2) (twoLetterTableau c0 (c1 + 1) r) = 1 := by
  have hbump : TauCeti.rowBump (0 : Fin 2) (List.replicate c0 0 ++ List.replicate (c1 + 1) 1) =
      (List.replicate (c0 + 1) 0 ++ List.replicate c1 1, some 1) := by
    rw [List.replicate_succ, TauCeti.rowBump_append 0 (List.replicate c0 0) _ (by simp),
      TauCeti.rowBump_cons_of_lt _ (by decide)]
    simp [List.replicate_succ', List.append_assoc]
  have hbf : (TauCeti.rowBump (0 : Fin 2) _).1 = _ := congrArg Prod.fst hbump
  have hbs : (TauCeti.rowBump (0 : Fin 2) _).2 = some 1 := congrArg Prod.snd hbump
  unfold twoLetterTableau
  simp only [show c0 + (c1 + 1) ≠ 0 by omega, show c0 + 1 + c1 ≠ 0 by omega, ↓reduceIte,
    Nat.add_eq_zero_iff, one_ne_zero, and_false]
  split_ifs with hr
  · subst hr
    rw [TauCeti.rowInsert_cons_of_eq_some _ hbs, TauCeti.rowInsertIndex_cons_of_eq_some _ hbs, hbf,
      TauCeti.rowInsert_nil, TauCeti.rowInsertIndex_nil]; simp
  · rw [TauCeti.rowInsert_cons_of_eq_some _ hbs, TauCeti.rowInsertIndex_cons_of_eq_some _ hbs, hbf]
    have hall : ∀ z ∈ ([List.replicate r (1 : Fin 2)]).headD [], z ≤ (1 : Fin 2) :=
      fun z _ ↦ Fin.le_last z
    rw [TauCeti.rowInsert_of_forall_le hall, TauCeti.rowInsertIndex_of_forall_le hall,
      TauCeti.appendToRow_zero_cons]
    simp [List.replicate_succ']

private lemma rskP_eq_twoLetterTableau (w : List (Fin 2)) :
    rskP w = twoLetterTableau (w.count 0) (bracketState w).1.length (wordRank w) := by
  induction w using List.reverseRecOn with
  | nil => simp [twoLetterTableau, bracketState_nil]
  | append_singleton w a ih =>
    have hstep := bracketState_append_singleton w a
    have h0 : w.count 0 + (bracketState w).1.length = 0 → wordRank w = 0 := fun _ ↦ by
      have := wordRank_le_count_zero w; omega
    rw [rskP_append_singleton, ih]
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases hS : (bracketState w).1 with
      | nil =>
        simpa [wordRank, wordBracketPairs, hstep, bracketStep, hS, List.count_append] using
          (rowInsert_twoLetterTableau_zero_empty (w.count 0) (wordRank w)
            (fun h ↦ h0 (by rw [hS]; simp [h]))).1
      | cons _ rest =>
        simpa [wordRank, wordBracketPairs, hstep, bracketStep, hS, List.count_append] using
          (rowInsert_twoLetterTableau_zero_pos (w.count 0) rest.length (wordRank w)).1
    · simpa [wordRank, wordBracketPairs, hstep, bracketStep, List.count_append] using
        (rowInsert_twoLetterTableau_one (w.count 0) (bracketState w).1.length (wordRank w) h0).1

/-- Every `0` of a two-letter word sits in the first row of `P(w)`. -/
theorem firstRowCount_zero_eq_count (w : List (Fin 2)) : firstRowCount 0 w = w.count 0 := by
  rw [firstRowCount_def, rskP_eq_twoLetterTableau]; unfold twoLetterTableau
  split_ifs <;> simp [List.count_append, List.count_replicate]; omega

private lemma firstRowCount_one_eq_stack_length (w : List (Fin 2)) :
    firstRowCount 1 w = (bracketState w).1.length := by
  rw [firstRowCount_def, rskP_eq_twoLetterTableau]; unfold twoLetterTableau
  split_ifs <;> simp [List.count_append, List.count_replicate]; omega

/-- The number of `1`'s in the first row of `P(w)` equals `w.count 1 - wordRank w`. -/
theorem firstRowCount_one_eq_count_sub_rank (w : List (Fin 2)) :
    firstRowCount 1 w = w.count 1 - wordRank w := by
  rw [firstRowCount_one_eq_stack_length]
  have h := (bracketState_invariants w).2.2.2.2; omega

/-- Reflected-walk recurrence for `firstRowCount 1` upon appending `0`. -/
theorem firstRowCount_one_append_zero (w : List (Fin 2)) :
    firstRowCount 1 (w ++ [0]) = firstRowCount 1 w - 1 := by
  rw [firstRowCount_one_eq_stack_length, firstRowCount_one_eq_stack_length,
    bracketState_append_singleton, bracketStep, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  cases (bracketState w).1 <;> simp

/-- Reflected-walk recurrence for `firstRowCount 1` upon appending `1`. -/
theorem firstRowCount_one_append_one (w : List (Fin 2)) :
    firstRowCount 1 (w ++ [1]) = firstRowCount 1 w + 1 := by
  rw [firstRowCount_one_eq_stack_length, firstRowCount_one_eq_stack_length,
    bracketState_append_singleton, bracketStep, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp

/-- Rank recurrence upon appending `0`: the rank increments by `1` iff a free `1` is available. -/
theorem wordRank_append_zero (w : List (Fin 2)) :
    wordRank (w ++ [0]) = wordRank w + if 0 < firstRowCount 1 w then 1 else 0 := by
  rw [firstRowCount_one_eq_stack_length, wordRank_def, wordRank_def, wordBracketPairs,
    wordBracketPairs, bracketState_append_singleton, bracketStep,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  cases (bracketState w).1 <;> simp

/-- Rank recurrence upon appending `1`: the rank does not change. -/
theorem wordRank_append_one (w : List (Fin 2)) : wordRank (w ++ [1]) = wordRank w := by
  rw [wordRank_def, wordRank_def, wordBracketPairs, wordBracketPairs,
    bracketState_append_singleton, bracketStep, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma rowInsertIndex_twoLetter (w : List (Fin 2)) (a : Fin 2) :
    TauCeti.rowInsertIndex a (rskP w) = if a = 0 ∧ 0 < firstRowCount 1 w then 1 else 0 := by
  rw [firstRowCount_one_eq_stack_length, rskP_eq_twoLetterTableau]
  have h0 : w.count 0 + (bracketState w).1.length = 0 → wordRank w = 0 := fun _ ↦ by
    have := wordRank_le_count_zero w; omega
  rcases fin2_eq_zero_or_one a with rfl | rfl
  · cases hS : (bracketState w).1 with
    | nil =>
      simpa using (rowInsert_twoLetterTableau_zero_empty (w.count 0) (wordRank w)
        (fun h ↦ h0 (by rw [hS]; simp [h]))).2
    | cons _ rest =>
      simpa using (rowInsert_twoLetterTableau_zero_pos (w.count 0) rest.length (wordRank w)).2
  · simpa using
      (rowInsert_twoLetterTableau_one (w.count 0) (bracketState w).1.length (wordRank w) h0).2

private lemma rskQWord_getElem_le_one (w : List (Fin 2)) (i : ℕ) (hi : i < w.length) :
    (rskQWord w)[i]'(by simpa using hi) ≤ 1 := by
  have hEq : (rskQWord w)[i]'(by simpa using hi) =
      TauCeti.rowInsertIndex (w[i]'hi) (rskP (w.take i)) := by
    simpa [rskQWord_def, rskP_def] using
      TauCeti.getElem_robinsonSchensted_snd w i (by simpa using hi)
  rw [hEq, rowInsertIndex_twoLetter]; split_ifs <;> omega

private lemma rskQWord_eq_one_iff (w : List (Fin 2)) (i : ℕ) (hi : i < w.length) :
    (rskQWord w)[i]'(by simpa using hi) = 1 ↔ isPairedIdx w i ∧ w[i]'hi = 0 := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp at hi
  | append_singleton w a ih =>
    have hstep := bracketState_append_singleton w a
    by_cases hlt : i < w.length
    · have hq : (rskQWord (w ++ [a]))[i]'(by simpa using hi) =
          (rskQWord w)[i]'(by simpa using hlt) := by
        simp only [rskQWord_append_singleton]; rw [List.getElem_append_left (by simpa using hlt)]
      rw [hq, ih i hlt, List.getElem_append_left hlt]
      constructor
      · rintro ⟨⟨p, hpmem, hEq⟩, hwi⟩
        refine ⟨⟨p, ?_, hEq⟩, hwi⟩
        rw [wordBracketPairs, hstep, bracketStep]; split_ifs
        · exact hpmem
        · cases (bracketState w).1 with
          | nil => exact hpmem
          | cons _ _ => exact List.mem_append_left _ hpmem
      · rintro ⟨⟨p, hpmem, hEq⟩, hwi⟩
        rw [wordBracketPairs, hstep, bracketStep] at hpmem; split_ifs at hpmem
        · exact ⟨⟨p, hpmem, hEq⟩, hwi⟩
        · cases hS : (bracketState w).1 with
          | nil => rw [hS] at hpmem; exact ⟨⟨p, hpmem, hEq⟩, hwi⟩
          | cons top rest =>
            rw [hS] at hpmem
            rcases List.mem_append.mp hpmem with hp_old | hp_new
            · exact ⟨⟨p, hp_old, hEq⟩, hwi⟩
            · simp only [List.mem_singleton] at hp_new; subst hp_new
              rcases hEq with rfl | h2
              · rcases ((bracketState_invariants w).2.1 i).mp (by rw [hS]; simp) with ⟨_, _, hv⟩
                rw [hv] at hwi; exact absurd hwi (by decide)
              · omega
    · obtain rfl : i = w.length := by simp at hi; omega
      have hq : (rskQWord (w ++ [a]))[w.length]'(by simp) = TauCeti.rowInsertIndex a (rskP w) := by
        simp only [rskQWord_append_singleton]; rw [List.getElem_append_right (by simp)]; simp
      rw [hq, rowInsertIndex_twoLetter, firstRowCount_one_eq_stack_length,
        List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · cases hS : (bracketState w).1 with
        | nil =>
          simp only [List.length_nil, lt_self_iff_false, and_false, ↓reduceIte,
            show (0 : ℕ) ≠ 1 by decide, false_iff, not_and]
          rintro ⟨p, hpmem, hEq⟩ _
          rw [wordBracketPairs, hstep, bracketStep,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hS] at hpmem
          rcases wordBracketPairs_spec hpmem with ⟨h1, h2, _⟩; rcases hEq with hEq | hEq <;> omega
        | cons top rest =>
          simp only [List.length_cons, Nat.succ_pos, and_self, ↓reduceIte, true_iff, and_true]
          exact ⟨(top, w.length), by
            rw [wordBracketPairs, hstep, bracketStep,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hS]; simp, Or.inr rfl⟩
      · simp

/-- Sharp characterization of the two-letter RSK shape `sh(w)` and recording tableau `Q(w)`:
the second row has length `wordRank w`, the first row has length `w.length - wordRank w`, all
rows `r ≥ 2` are empty, and the second row of `Q(w)` records precisely the indices of the
*paired* `0`'s. -/
theorem twoLetter_rsk_rank_and_Q (w : List (Fin 2)) :
    (rskShape w).rowLen 1 = wordRank w ∧
    (rskShape w).rowLen 0 = w.length - wordRank w ∧
    (∀ r ≥ 2, (rskShape w).rowLen r = 0) ∧
    (∀ i (hi : i < w.length),
      (rskQWord w)[i]'(by simpa using hi) = 1 ↔ isPairedIdx w i ∧ w[i]'hi = 0) := by
  refine ⟨?_, ?_, ?_, rskQWord_eq_one_iff w⟩
  · rw [rowLen_rskShape, rskP_eq_twoLetterTableau]; unfold twoLetterTableau
    have := wordRank_le_count_zero w; split_ifs <;> simp_all
  · rw [rowLen_rskShape, rskP_eq_twoLetterTableau]
    have := count_zero_add_count_one w; have := (bracketState_invariants w).2.2.2.2
    unfold twoLetterTableau; split_ifs <;> simp <;> omega
  · intro r hr; rw [rowLen_rskShape, rskP_eq_twoLetterTableau]
    have hlen :
        (twoLetterTableau (w.count 0) (bracketState w).1.length (wordRank w)).length ≤ 2 := by
      unfold twoLetterTableau; split_ifs <;> simp
    rw [List.getD_eq_default _ _ (by omega)]; rfl

lemma rowLen_one_rskShape (w : List (Fin 2)) : (rskShape w).rowLen 1 = wordRank w :=
  (twoLetter_rsk_rank_and_Q w).1

lemma rowLen_zero_rskShape (w : List (Fin 2)) : (rskShape w).rowLen 0 = w.length - wordRank w :=
  (twoLetter_rsk_rank_and_Q w).2.1

/-! ### Two-letter random walk and full-measure recurrence set -/

/-- The set of two-letter infinite words for which the first row of `P([x]_N)` contains no `1`'s
for arbitrarily large `N`. -/
def twoLetterGoodSet : Set (ℕ → Fin 2) :=
  {x | ∀ q, ∃ N ≥ q, firstRowCount 1 (initSeg x N) = 0}

lemma mem_twoLetterGoodSet_iff {x : ℕ → Fin 2} :
    x ∈ twoLetterGoodSet ↔ ∀ q, ∃ N ≥ q, firstRowCount 1 (initSeg x N) = 0 := by rfl

private def twoLetterExcessSet : Set (ℕ → Fin 2) :=
  {x | ∀ c : ℕ, ∃ N : ℕ, (initSeg x N).count 1 + c ≤ (initSeg x N).count 0}

private lemma measurable_initSeg_fun {β : Type*} [MeasurableSpace β]
    (N : ℕ) (f : List (Fin 2) → β) : Measurable (fun x : ℕ → Fin 2 ↦ f (initSeg x N)) := by
  have hEq : (fun x : ℕ → Fin 2 ↦ f (initSeg x N)) =
      (fun w : Fin N → Fin 2 ↦ f (List.ofFn w)) ∘ (fun x i ↦ x i.val) :=
    funext fun x ↦ by simp [initSeg_def]
  rw [hEq]
  exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)

theorem measurableSet_twoLetterGoodSet : MeasurableSet twoLetterGoodSet := by
  have hEq : twoLetterGoodSet =
      ⋂ q : ℕ, ⋃ N : ℕ, ⋃ (_ : q ≤ N), {x : ℕ → Fin 2 | firstRowCount 1 (initSeg x N) = 0} := by
    ext x; simp [twoLetterGoodSet]
  rw [hEq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun _ ↦
    measurable_initSeg_fun N (firstRowCount 1) (measurableSet_singleton 0)

private lemma measurableSet_twoLetterExcessSet : MeasurableSet twoLetterExcessSet := by
  have hEq : twoLetterExcessSet = ⋂ c : ℕ, ⋃ N : ℕ,
      {x : ℕ → Fin 2 | decide ((initSeg x N).count 1 + c ≤ (initSeg x N).count 0) = true} := by
    ext x; simp [twoLetterExcessSet]
  rw [hEq]
  exact MeasurableSet.iInter fun c ↦ MeasurableSet.iUnion fun N ↦
    measurable_initSeg_fun N (fun w ↦ decide (w.count 1 + c ≤ w.count 0))
      (measurableSet_singleton true)

private lemma twoLetterExcessSet_subset_goodSet : twoLetterExcessSet ⊆ twoLetterGoodSet := by
  intro x hx q
  rcases hx (2 * q + 1) with ⟨N, hN⟩
  have hqN : q ≤ N := by
    have := List.count_le_length (a := (0 : Fin 2)) (l := initSeg x N); simp at this; omega
  by_contra hnone; push Not at hnone
  have hinv : ∀ k, k ≤ N - q →
      firstRowCount 1 (initSeg x (q + k)) + (initSeg x (q + k)).count 0 + (initSeg x q).count 1 =
        firstRowCount 1 (initSeg x q) + (initSeg x q).count 0 + (initSeg x (q + k)).count 1 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := Nat.pos_of_ne_zero (hnone (q + k) (by omega))
      rw [show q + (k + 1) = (q + k) + 1 by omega, initSeg_succ]
      rcases fin2_eq_zero_or_one (x (q + k)) with h0 | h1
      · rw [h0, firstRowCount_one_append_zero, List.count_append, List.count_append,
          count_fin2_00, count_fin2_01]; omega
      · rw [h1, firstRowCount_one_append_one, List.count_append, List.count_append,
          count_fin2_10, count_fin2_11]; omega
  have hfinal := hinv (N - q) le_rfl; rw [Nat.add_sub_cancel' hqN] at hfinal
  have hfq : firstRowCount 1 (initSeg x q) ≤ q := by
    rw [firstRowCount_def, ← rowCount_def]
    simpa using rowCount_le_length 0 (1 : Fin 2) (initSeg x q)
  have hcq : (initSeg x q).count 0 ≤ q := by
    simpa using List.count_le_length (a := (0 : Fin 2)) (l := initSeg x q)
  omega

/-! #### Finite-sum stopped random-walk bound -/

private def stoppedWalkStep (M : ℕ) (z : ℕ) (a : Fin 2) : ℕ :=
  if z = 0 ∨ M ≤ z then z else if a = 0 then z - 1 else z + 1

private def walkVal (M c : ℕ) {n : ℕ} (w : Fin n → Fin 2) : ℕ :=
  (List.ofFn w).foldl (stoppedWalkStep M) c

private lemma foldl_stoppedWalkStep_absorbed (M : ℕ) {z : ℕ} (hz : z = 0 ∨ M ≤ z)
    (v : List (Fin 2)) : v.foldl (stoppedWalkStep M) z = z := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, stoppedWalkStep, hz, ↓reduceIte]; exact ih

private lemma foldl_stoppedWalkStep_replicate_zero (M : ℕ) :
    ∀ (m z : ℕ), z ≤ m → z < M → (List.replicate m (0 : Fin 2)).foldl (stoppedWalkStep M) z = 0
  | 0, _, hzm, _ => by rw [Nat.eq_zero_of_le_zero hzm]; rfl
  | m + 1, z, hzm, hzM => by
    simp only [List.replicate_succ, List.foldl_cons, stoppedWalkStep]
    by_cases hz0 : z = 0
    · subst hz0; simp only [true_or, ↓reduceIte]
      exact foldl_stoppedWalkStep_replicate_zero M m 0 (Nat.zero_le m) hzM
    · simp only [show ¬ (z = 0 ∨ M ≤ z) by omega, ↓reduceIte]
      exact foldl_stoppedWalkStep_replicate_zero M m (z - 1) (by omega) (by omega)

private def prefixProb (p : Fin 2 → ℝ) {n : ℕ} (w : Fin n → Fin 2) : ℝ := ∏ i : Fin n, p (w i)

private lemma prefixProb_nonneg {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) {n : ℕ}
    (w : Fin n → Fin 2) : 0 ≤ prefixProb p w :=
  Finset.prod_nonneg fun i _ ↦ hp.nonneg (w i)

private lemma sum_prefixProb {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    ∑ w : Fin n → Fin 2, prefixProb p w = 1 := by
  unfold prefixProb; rw [← Fintype.prod_sum]; simp [hp.sum_eq_one]

private def snocEquiv (n : ℕ) : (Fin n → Fin 2) × Fin 2 ≃ (Fin (n + 1) → Fin 2) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last n))
  left_inv p := Prod.ext (funext fun _ ↦ by simp [Fin.init_snoc]) (by simp)
  right_inv w := funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) i

private lemma list_ofFn_snoc {n : ℕ} (w : Fin n → Fin 2) (a : Fin 2) :
    List.ofFn (Fin.snoc w a) = List.ofFn w ++ [a] := by
  apply List.ext_getElem (by simp); intro i hi _
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with hin
  · simp [Fin.snoc, hin]
  · have hEq : i = n := by simp at hi; omega
    rw [show (⟨i, by simp at hi; omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hEq,
      Fin.snoc_last]; simp [hEq]

private def appendEquiv (n m : ℕ) :
    (Fin n → Fin 2) × (Fin m → Fin 2) ≃ (Fin (n + m) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i ↦ w (Fin.castAdd m i), fun j ↦ w (Fin.natAdd n j))
  left_inv p := Prod.ext (funext fun _ ↦ by simp [Fin.append_left])
    (funext fun _ ↦ by simp [Fin.append_right])
  right_inv w := funext fun i ↦ Fin.addCases (fun _ ↦ by simp [Fin.append_left])
    (fun _ ↦ by simp [Fin.append_right]) i

private lemma bernoulliMeasure_prefixEvent {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ)
    (Q : (Fin n → Fin 2) → Prop) [DecidablePred Q] :
    bernoulliMeasure p {x : ℕ → Fin 2 | Q (fun i : Fin n ↦ x i)} =
      ENNReal.ofReal (∑ w ∈ Finset.univ.filter Q, prefixProb p w) := by
  have := isProbabilityMeasure_bernoulliSingleMeasure hp
  let cyl : (Fin n → Fin 2) → Set (ℕ → Fin 2) := fun w ↦ {x | ∀ i : Fin n, x i = w i}
  have hEq : {x : ℕ → Fin 2 | Q (fun i : Fin n ↦ x i)} = ⋃ w ∈ Finset.univ.filter Q, cyl w := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, cyl]
    exact ⟨fun hQ ↦ ⟨fun i ↦ x i, hQ, fun _ ↦ rfl⟩, fun ⟨w, hQ, hw⟩ ↦ by rwa [funext hw]⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter Q : Set (Fin n → Fin 2)) cyl :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (funext fun i ↦ (h1 i).symm.trans (h2 i))
  have hcyl_meas : ∀ w : Fin n → Fin 2, MeasurableSet (cyl w) := fun w ↦ by
    have : cyl w = ⋂ i : Fin n, (fun x : ℕ → Fin 2 ↦ x i.val) ⁻¹' {w i} := by ext x; simp [cyl]
    exact this ▸ MeasurableSet.iInter fun i ↦ measurable_pi_apply i.val (measurableSet_singleton _)
  have hcyl_val : ∀ w : Fin n → Fin 2,
      bernoulliMeasure p (cyl w) = ENNReal.ofReal (prefixProb p w) := fun w ↦ by
    let t : ℕ → Set (Fin 2) := fun i ↦ if hi : i < n then {w ⟨i, hi⟩} else Set.univ
    have hcyl_pi : cyl w = (Finset.range n : Set ℕ).pi t := by
      ext x; simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
      exact ⟨fun hx i hi ↦ by simp [hi, hx ⟨i, hi⟩],
        fun hx i ↦ by simpa [i.isLt] using hx i.val i.isLt⟩
    rw [hcyl_pi, bernoulliMeasure_def, Measure.infinitePi_pi]
    · have hprod : ∏ i ∈ Finset.range n, bernoulliSingleMeasure p (t i) =
          ∏ i : Fin n, ENNReal.ofReal (p (w i)) := by
        rw [← Fin.prod_univ_eq_prod_range (fun i ↦ bernoulliSingleMeasure p (t i)) n]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt]
      rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp.nonneg (w i))]; rfl
    · intro i hi
      simp only [t, Finset.mem_range.mp hi, ↓reduceDIte]; exact measurableSet_singleton _
  rw [hEq, measure_biUnion_finset hdisj (fun w _ ↦ hcyl_meas w),
    ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ prefixProb_nonneg hp w)]
  exact Finset.sum_congr rfl fun w _ ↦ hcyl_val w

private lemma stoppedWalk_expectation_le {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (M c t : ℕ) :
    ∑ w : Fin t → Fin 2, prefixProb p w * (walkVal M c w : ℝ) ≤ c := by
  have hp_le : p 1 ≤ p 0 := hp.antitone (by decide)
  have hp_sum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one
  induction t with
  | zero => simp [prefixProb, walkVal]
  | succ t ih =>
    refine le_trans ?_ ih
    rw [← Equiv.sum_comp (snocEquiv t), Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hsnoc : ∀ a : Fin 2, prefixProb p (Fin.snoc w a) = prefixProb p w * p a := fun a ↦ by
      unfold prefixProb; rw [Fin.prod_univ_castSucc]; simp
    simp only [snocEquiv, Equiv.coe_fn_mk, hsnoc, walkVal, list_ofFn_snoc,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_two]
    set z : ℕ := (List.ofFn w).foldl (stoppedWalkStep M) c
    have hpw := prefixProb_nonneg hp w
    by_cases habs : z = 0 ∨ M ≤ z
    · simp only [stoppedWalkStep, habs, ↓reduceIte]
      have : prefixProb p w * p 0 * (z : ℝ) + prefixProb p w * p 1 * (z : ℝ) =
          prefixProb p w * ((p 0 + p 1) * (z : ℝ)) := by ring
      rw [this, hp_sum, one_mul]
    · simp only [stoppedWalkStep, habs, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_add, Nat.cast_one]
      have : prefixProb p w * p 0 * ((z : ℝ) - 1) + prefixProb p w * p 1 * ((z : ℝ) + 1) =
          prefixProb p w * ((p 0 + p 1) * (z : ℝ) + (p 1 - p 0)) := by ring
      rw [this, hp_sum, one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) hpw

private lemma stoppedWalk_hit_bound {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (M c t : ℕ)
    (hM : 0 < M) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin 2 ↦ M ≤ walkVal M c w), prefixProb p w ≤
      (c : ℝ) / M := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hM), Finset.sum_mul]
  refine le_trans ?_ (stoppedWalk_expectation_le hp M c t)
  refine le_trans (Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.mem_filter.mp hw).2) (prefixProb_nonneg hp w))
    (Finset.sum_le_univ_sum_of_nonneg fun w ↦
      mul_nonneg (prefixProb_nonneg hp w) (Nat.cast_nonneg _))

private def activeProb (p : Fin 2 → ℝ) (M c t : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin 2 ↦ 0 < walkVal M c w ∧ walkVal M c w < M),
    prefixProb p w

private lemma activeProb_step {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (M c t : ℕ) :
    activeProb p M c (t + M) ≤ (1 - (p 0) ^ M) * activeProb p M c t := by
  unfold activeProb
  rw [Finset.sum_filter, ← Equiv.sum_comp (appendEquiv t M), Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have happ : ∀ u : Fin M → Fin 2,
      prefixProb p (Fin.append w u) = prefixProb p w * prefixProb p u := fun u ↦ by
    unfold prefixProb; rw [Fin.prod_univ_add]; congr 1 <;>
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [Fin.append_left, Fin.append_right]
  have hwalk : ∀ u : Fin M → Fin 2,
      walkVal M c (Fin.append w u) = (List.ofFn u).foldl (stoppedWalkStep M) (walkVal M c w) :=
    fun u ↦ by simp [walkVal, List.foldl_append]
  set z : ℕ := walkVal M c w
  let P : (Fin M → Fin 2) → Prop := fun u ↦
    0 < (List.ofFn u).foldl (stoppedWalkStep M) z ∧ (List.ofFn u).foldl (stoppedWalkStep M) z < M
  by_cases hact : 0 < z ∧ z < M
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hact h)]
    have hkill : ¬ P (fun _ ↦ 0) := by
      have hrep : List.ofFn (fun _ : Fin M ↦ (0 : Fin 2)) = List.replicate M 0 :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      simp only [P, hrep, foldl_stoppedWalkStep_replicate_zero M M z (le_of_lt hact.2) hact.2]
      omega
    have hrew : ∑ u : Fin M → Fin 2,
          (if 0 < walkVal M c (appendEquiv t M (w, u)) ∧ walkVal M c (appendEquiv t M (w, u)) < M
            then prefixProb p (appendEquiv t M (w, u)) else 0) =
        prefixProb p w * ∑ u : Fin M → Fin 2, (if P u then prefixProb p u else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [appendEquiv, Equiv.coe_fn_mk, happ, hwalk, P]; split_ifs <;> ring
    rw [hrew, mul_comm (1 - (p 0) ^ M)]
    refine mul_le_mul_of_nonneg_left ?_ (prefixProb_nonneg hp w)
    have hsub : (∑ u : Fin M → Fin 2, if P u then prefixProb p u else 0) +
        prefixProb p (fun _ : Fin M ↦ 0) ≤ ∑ u : Fin M → Fin 2, prefixProb p u := by
      let f : (Fin M → Fin 2) → ℝ := fun u ↦ if P u then prefixProb p u else 0
      rw [← Finset.add_sum_erase Finset.univ (prefixProb p) (Finset.mem_univ (fun _ : Fin M ↦ 0)),
        ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (fun _ : Fin M ↦ 0)),
        show f (fun _ ↦ 0) = 0 from ite_eq_right_iff.mpr (fun h ↦ absurd h hkill), zero_add,
        add_comm]
      gcongr; simp only [f]; split_ifs
      · exact le_rfl
      · exact prefixProb_nonneg hp _
    rw [sum_prefixProb hp M, show prefixProb p (fun _ : Fin M ↦ 0) = (p 0) ^ M by simp [prefixProb]]
      at hsub
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hact)]
    have habs : z = 0 ∨ M ≤ z := by omega
    have hzero : ∀ u : Fin M → Fin 2,
        ¬ (0 < walkVal M c (appendEquiv t M (w, u)) ∧
          walkVal M c (appendEquiv t M (w, u)) < M) := fun u ↦ by
      simp only [appendEquiv, Equiv.coe_fn_mk, hwalk, foldl_stoppedWalkStep_absorbed M habs]; omega
    exact le_of_eq (Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hzero u)))

private lemma activeProb_iter {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (M c k : ℕ) :
    activeProb p M c (k * M) ≤ (1 - (p 0) ^ M) ^ k := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]; unfold activeProb
    exact (Finset.sum_le_univ_sum_of_nonneg fun w ↦ prefixProb_nonneg hp w).trans_eq
      (sum_prefixProb hp 0)
  | succ k ih =>
    have h1sub : 0 ≤ 1 - (p 0) ^ M := by
      have : (p 0) ^ M ≤ 1 := pow_le_one₀ (hp.nonneg 0) (hp.le_one 0); linarith
    rw [Nat.succ_mul, pow_succ']
    exact (activeProb_step hp M c (k * M)).trans (mul_le_mul_of_nonneg_left ih h1sub)

private lemma bernoulliMeasure_twoLetterExcessSet_compl {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) :
    bernoulliMeasure p twoLetterExcessSetᶜ = 0 := by
  have := isProbabilityMeasure_bernoulliMeasure hp
  have hEq : twoLetterExcessSetᶜ =
      ⋃ c : ℕ, {x : ℕ → Fin 2 | ∀ N, (initSeg x N).count 0 < (initSeg x N).count 1 + c} := by
    ext x; simp [twoLetterExcessSet]
  rw [hEq, measure_iUnion_null_iff]; intro c
  set B : Set (ℕ → Fin 2) := {x | ∀ N, (initSeg x N).count 0 < (initSeg x N).count 1 + c}
  suffices hzero : (bernoulliMeasure p B).toReal ≤ 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hzero ENNReal.toReal_nonneg)).resolve_right
      (measure_ne_top _ _)
  by_contra hpos; push Not at hpos
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((2 * (c : ℝ)) / (bernoulliMeasure p B).toReal)
  set M : ℕ := max (c + 1) M0
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.succ_pos c) (le_max_left _ _)
  have hcM : (c : ℝ) / M < (bernoulliMeasure p B).toReal / 2 := by
    have hM_gt : 2 * (c : ℝ) / (bernoulliMeasure p B).toReal < M :=
      lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_lt_iff₀ hpos] at hM_gt; rw [div_lt_iff₀ (Nat.cast_pos.mpr hMpos)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hpos)
    (show 1 - (p 0) ^ M < 1 by have := pow_pos (hp.pos 0) M; linarith)
  set t : ℕ := k * M
  have hB_sub : B ⊆
      {x : ℕ → Fin 2 | 0 < walkVal M c (fun i : Fin t ↦ x i) ∧
        walkVal M c (fun i : Fin t ↦ x i) < M} ∪
      {x : ℕ → Fin 2 | M ≤ walkVal M c (fun i : Fin t ↦ x i)} := by
    intro x hx
    have hinv : ∀ s, M ≤ (initSeg x s).foldl (stoppedWalkStep M) c ∨
        (initSeg x s).foldl (stoppedWalkStep M) c + (initSeg x s).count 0 =
          c + (initSeg x s).count 1 := by
      intro s; induction s with
      | zero => exact Or.inr (by simp)
      | succ s ih =>
        rw [initSeg_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases ih with hge | hbal
        · left; simp only [stoppedWalkStep, hge, or_true, ↓reduceIte]
        · by_cases hge : M ≤ (initSeg x s).foldl (stoppedWalkStep M) c
          · left; simp only [stoppedWalkStep, hge, or_true, ↓reduceIte]
          · have := hx s
            have hnot : ¬ ((initSeg x s).foldl (stoppedWalkStep M) c = 0 ∨
                M ≤ (initSeg x s).foldl (stoppedWalkStep M) c) := by omega
            right; simp only [stoppedWalkStep, hnot, ↓reduceIte]
            rcases fin2_eq_zero_or_one (x s) with h0 | h1
            · rw [h0, List.count_append, List.count_append, count_fin2_00, count_fin2_01]
              simp only [↓reduceIte]; omega
            · rw [h1, List.count_append, List.count_append, count_fin2_10, count_fin2_11]
              simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; omega
    have hpos_t : 0 < walkVal M c (fun i : Fin t ↦ x i) := by
      rw [show walkVal M c (fun i : Fin t ↦ x i) = (initSeg x t).foldl (stoppedWalkStep M) c by
        simp [walkVal, initSeg_def]]
      exact (hinv t).elim (fun _ ↦ by omega) (fun _ ↦ by have := hx t; omega)
    exact (lt_or_ge (walkVal M c fun i : Fin t ↦ x i) M).imp (fun hlt ↦ ⟨hpos_t, hlt⟩) id
  have h1 := bernoulliMeasure_prefixEvent hp t (fun w : Fin t → Fin 2 ↦
    0 < walkVal M c w ∧ walkVal M c w < M)
  have h2 := bernoulliMeasure_prefixEvent hp t (fun w : Fin t → Fin 2 ↦ M ≤ walkVal M c w)
  have hmeas_le : bernoulliMeasure p B ≤
      ENNReal.ofReal (activeProb p M c t) +
      ENNReal.ofReal (∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin 2 ↦ M ≤ walkVal M c w),
        prefixProb p w) :=
    ((measure_mono hB_sub).trans (measure_union_le _ _)).trans_eq (by rw [h1, h2]; rfl)
  have hn1 : 0 ≤ activeProb p M c t := Finset.sum_nonneg fun w _ ↦ prefixProb_nonneg hp w
  have hn2 : 0 ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin 2 ↦ M ≤ walkVal M c w),
      prefixProb p w := Finset.sum_nonneg fun w _ ↦ prefixProb_nonneg hp w
  rw [← ENNReal.ofReal_add hn1 hn2] at hmeas_le
  have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rw [ENNReal.toReal_ofReal (add_nonneg hn1 hn2)] at hreal_le
  linarith [activeProb_iter hp M c k, stoppedWalk_hit_bound hp M c t hMpos]

/-- Under a monotone Bernoulli product measure (`p 0 ≥ p 1 > 0`), almost every two-letter infinite
word hits `firstRowCount 1 (initSeg x N) = 0` infinitely often. -/
theorem bernoulliMeasure_twoLetterGoodSet_compl {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) :
    bernoulliMeasure p twoLetterGoodSetᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr twoLetterExcessSet_subset_goodSet)
    (bernoulliMeasure_twoLetterExcessSet_compl hp)

/-- On `twoLetterGoodSet`, every occurrence of `1` (= letter `2`) eventually becomes paired. -/
theorem twoLetterGoodSet_eventually_paired {x : ℕ → Fin 2} (hx : x ∈ twoLetterGoodSet)
    (m : ℕ) (hm : x m = 1) :
    ∃ N > m, isPairedIdx (initSeg x N) m := by
  rcases hx (m + 1) with ⟨N, hNm, hzero⟩
  refine ⟨N, by omega, ?_⟩; by_contra hnp
  have hlen : (bracketState (initSeg x N)).1.length = 0 :=
    (firstRowCount_one_eq_stack_length _).symm.trans hzero
  have hmem : m ∈ (bracketState (initSeg x N)).1 :=
    ((bracketState_invariants (initSeg x N)).2.1 m).mpr ⟨by simp; omega, hnp, by simp [hm]⟩
  exact List.not_mem_nil (List.eq_nil_of_length_eq_zero hlen ▸ hmem)

/-! ### Explicit descriptions of the two-letter Young cylinder and tail partitions -/

private def qPairStep (st : List ℕ × List (ℕ × ℕ)) (idx : ℕ) (r : ℕ) :
    List ℕ × List (ℕ × ℕ) :=
  if r = 0 then (idx :: st.1, st.2)
  else match st.1 with
    | [] => ([], st.2)
    | i :: rest => (rest, st.2 ++ [(i, idx)])

private def qPairFold : List ℕ → ℕ → List ℕ × List (ℕ × ℕ) → List ℕ × List (ℕ × ℕ)
  | [], _, st => st
  | r :: rest, idx, st => qPairFold rest (idx + 1) (qPairStep st idx r)

private lemma qPairFold_append_singleton (q : List ℕ) (r n : ℕ) (st : List ℕ × List (ℕ × ℕ)) :
    qPairFold (q ++ [r]) n st = qPairStep (qPairFold q n st) (n + q.length) r := by
  induction q generalizing n st with
  | nil => simp [qPairFold]
  | cons a rest ih => simp only [List.cons_append, qPairFold, ih, List.length_cons]; congr 1; omega

private lemma qPairFold_rskQWord (w : List (Fin 2)) :
    ∃ freeZeros : List ℕ,
      qPairFold (rskQWord w) 0 ([], []) =
        ((bracketState w).1 ++ freeZeros, (bracketState w).2) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], by simp [qPairFold, bracketState_nil]⟩
  | append_singleton w a ih =>
    rcases ih with ⟨fz, hfz⟩
    rw [rskQWord_append_singleton, qPairFold_append_singleton, hfz, zero_add, length_rskQWord,
      rowInsertIndex_twoLetter, firstRowCount_one_eq_stack_length, bracketState_append_singleton,
      bracketStep]
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · cases (bracketState w).1 with
      | nil => exact ⟨w.length :: fz, by simp [qPairStep]⟩
      | cons _ _ => exact ⟨fz, by simp [qPairStep]⟩
    · exact ⟨fz, by simp [qPairStep]⟩

private lemma pairsFromQWord_rskQWord (w : List (Fin 2)) :
    (qPairFold (rskQWord w) 0 ([], [])).2 = wordBracketPairs w := by
  rcases qPairFold_rskQWord w with ⟨_, hfz⟩; simp [wordBracketPairs, hfz]

/-- Explicit characterization of the two-letter Young cylinder partition:
`youngCylRel n x y` holds iff `[x]_n` and `[y]_n` have the same paired coordinates and agree on
all paired coordinates. -/
theorem twoLetter_youngCylRel_iff (n : ℕ) (x y : ℕ → Fin 2) :
    youngCylRel n x y ↔
      (∀ i < n, isPairedIdx (initSeg x n) i ↔ isPairedIdx (initSeg y n) i) ∧
      (∀ i (_ : i < n), isPairedIdx (initSeg x n) i → x i = y i) := by
  rw [youngCylRel_iff_rskQWord]
  constructor
  · intro hq
    have hpairs : wordBracketPairs (initSeg x n) = wordBracketPairs (initSeg y n) := by
      rw [← pairsFromQWord_rskQWord, ← pairsFromQWord_rskQWord, hq]
    refine ⟨fun i _ ↦ by simp [isPairedIdx, hpairs], fun i _ hp ↦ ?_⟩
    rcases hp with ⟨p, hpmem, rfl | rfl⟩
    · have hx := (wordBracketPairs_spec hpmem).2.2.2.1
      have hy := (wordBracketPairs_spec (hpairs ▸ hpmem)).2.2.2.1
      simpa using hx.trans hy.symm
    · have hx := (wordBracketPairs_spec hpmem).2.2.2.2
      have hy := (wordBracketPairs_spec (hpairs ▸ hpmem)).2.2.2.2
      simpa using hx.trans hy.symm
  · rintro ⟨hiff, hval⟩
    apply List.ext_getElem (by simp); intro i hi _
    have hin : i < n := by simpa using hi
    have hq1 := rskQWord_getElem_le_one (initSeg x n) i (by simpa using hin)
    have hq2 := rskQWord_getElem_le_one (initSeg y n) i (by simpa using hin)
    have h1 : (rskQWord (initSeg x n))[i]'hi = 1 ↔
        (rskQWord (initSeg y n))[i]'(by simpa using hin) = 1 := by
      rw [rskQWord_eq_one_iff (initSeg x n) i (by simpa using hin),
        rskQWord_eq_one_iff (initSeg y n) i (by simpa using hin)]
      simp only [getElem_initSeg]
      exact ⟨fun ⟨hp, hxi⟩ ↦ ⟨(hiff i hin).mp hp, (hval i hin hp).symm.trans hxi⟩,
        fun ⟨hp, hyi⟩ ↦ ⟨(hiff i hin).mpr hp, (hval i hin ((hiff i hin).mpr hp)).trans hyi⟩⟩
    omega

/-- Two equal-length words in `Fin 2` have the same RSK insertion tableau `P` iff they have the
same bracketing rank and the same letter multiplicities. -/
theorem twoLetter_rskP_eq_iff (u v : List (Fin 2)) (hlen : u.length = v.length) :
    rskP u = rskP v ↔ wordRank u = wordRank v ∧ u.count 0 = v.count 0 ∧ u.count 1 = v.count 1 := by
  constructor
  · intro hP
    have hr : wordRank u = wordRank v := by
      rw [← rowLen_one_rskShape, ← rowLen_one_rskShape, rowLen_rskShape, rowLen_rskShape, hP]
    have hc0 : u.count 0 = v.count 0 := by
      rw [← firstRowCount_zero_eq_count, ← firstRowCount_zero_eq_count,
        firstRowCount_def, firstRowCount_def, hP]
    have := count_zero_add_count_one u; have := count_zero_add_count_one v
    exact ⟨hr, hc0, by omega⟩
  · rintro ⟨hr, hc0, hc1⟩
    rw [rskP_eq_twoLetterTableau, rskP_eq_twoLetterTableau]
    have hs : (bracketState u).1.length = (bracketState v).1.length := by
      rw [← firstRowCount_one_eq_stack_length, ← firstRowCount_one_eq_stack_length,
        firstRowCount_one_eq_count_sub_rank, firstRowCount_one_eq_count_sub_rank, hr, hc1]
    rw [hc0, hs, hr]

private lemma firstRowCount_lt_invariant {x y : ℕ → Fin 2} {M : ℕ}
    (htail : youngTailRel M x y)
    (hlt : firstRowCount 1 (initSeg x M) < firstRowCount 1 (initSeg y M)) :
    ∀ k, firstRowCount 1 (initSeg x (M + k)) < firstRowCount 1 (initSeg y (M + k)) := by
  rw [youngTailRel_iff] at htail
  intro k; induction k with
  | zero => simpa using hlt
  | succ k ih =>
    set N := M + k
    have hrN : wordRank (initSeg x N) = wordRank (initSeg y N) := by
      rw [← rowLen_one_rskShape, ← rowLen_one_rskShape, htail N (Nat.le_add_right M k)]
    have hrS : wordRank (initSeg x (N + 1)) = wordRank (initSeg y (N + 1)) := by
      rw [← rowLen_one_rskShape, ← rowLen_one_rskShape,
        htail (N + 1) (Nat.le_succ_of_le (Nat.le_add_right M k))]
    rw [show M + (k + 1) = N + 1 by omega, initSeg_succ, initSeg_succ]
    rw [initSeg_succ, initSeg_succ] at hrS
    rcases fin2_eq_zero_or_one (x N) with hx0 | hx1 <;>
    rcases fin2_eq_zero_or_one (y N) with hy0 | hy1
    · rw [hx0, hy0] at hrS ⊢
      rw [wordRank_append_zero, wordRank_append_zero, hrN] at hrS
      rw [firstRowCount_one_append_zero, firstRowCount_one_append_zero]
      simp only [show 0 < firstRowCount 1 (initSeg y N) by omega, ↓reduceIte] at hrS
      have : 0 < firstRowCount 1 (initSeg x N) := by by_contra h0; simp [h0] at hrS
      omega
    · rw [hx0, hy1, firstRowCount_one_append_zero, firstRowCount_one_append_one]; omega
    · rw [hx1, hy0, wordRank_append_one, wordRank_append_zero, hrN] at hrS
      simp [show 0 < firstRowCount 1 (initSeg y N) by omega] at hrS
    · rw [hx1, hy1, firstRowCount_one_append_one, firstRowCount_one_append_one]; omega

private lemma rskP_eq_imp_youngTailRel {x y : ℕ → Fin 2} {n : ℕ}
    (hP : rskP (initSeg x n) = rskP (initSeg y n))
    (htail : wordTail x n = wordTail y n) : youngTailRel n x y := by
  have hPk : ∀ k, rskP (initSeg x (n + k)) = rskP (initSeg y (n + k)) := by
    intro k; induction k with
    | zero => simpa using hP
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, initSeg_succ, initSeg_succ,
        rskP_append_singleton, rskP_append_singleton, ih,
        show x (n + k) = y (n + k) by simpa [wordTail_apply] using congrFun htail k]
  rw [youngTailRel_iff]; intro N hN
  have hPN : rskP (initSeg x N) = rskP (initSeg y N) := by
    have := hPk (N - n); rwa [Nat.add_sub_cancel' hN] at this
  ext ⟨i, j⟩
  change (i, j) ∈ rskShape (initSeg x N) ↔ (i, j) ∈ rskShape (initSeg y N)
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_rskShape, rowLen_rskShape, hPN]

/-- Explicit characterization of the two-letter Young tail partition on `twoLetterGoodSet`:
`youngTailRel n x y` holds iff `[x]_n` and `[y]_n` have the same rank and letter multiplicities
and `{x}_{n+1} = {y}_{n+1}`. -/
theorem twoLetter_youngTailRel_iff_on_goodSet {x y : ℕ → Fin 2}
    (hx : x ∈ twoLetterGoodSet) (hy : y ∈ twoLetterGoodSet) (n : ℕ) :
    youngTailRel n x y ↔
      wordRank (initSeg x n) = wordRank (initSeg y n) ∧
      (initSeg x n).count 0 = (initSeg y n).count 0 ∧
      (initSeg x n).count 1 = (initSeg y n).count 1 ∧
      wordTail x n = wordTail y n := by
  constructor
  · intro h
    have hfrc_le : ∀ M ≥ n, ∀ (a b : ℕ → Fin 2), b ∈ twoLetterGoodSet → youngTailRel M a b →
        firstRowCount 1 (initSeg b M) ≤ firstRowCount 1 (initSeg a M) := by
      intro M _ a b hb hab; by_contra hlt; push Not at hlt
      rcases hb M with ⟨N, hNM, hN0⟩
      have hstrict := firstRowCount_lt_invariant hab hlt (N - M)
      rw [Nat.add_sub_cancel' hNM, hN0] at hstrict; omega
    have hfrc_eq : ∀ M ≥ n, firstRowCount 1 (initSeg x M) = firstRowCount 1 (initSeg y M) := by
      intro M hMn; have hM := youngTailRel_mono hMn h
      exact le_antisymm (hfrc_le M hMn y x hx ((youngTailRel_iff M y x).mpr fun N hN ↦
        ((youngTailRel_iff M x y).mp hM N hN).symm)) (hfrc_le M hMn x y hy hM)
    have htail : wordTail x n = wordTail y n := by
      rw [wordTail_eq_iff]; intro M hMn
      have hfM := hfrc_eq M hMn; have hfS := hfrc_eq (M + 1) (Nat.le_succ_of_le hMn)
      rw [initSeg_succ, initSeg_succ] at hfS
      rcases fin2_eq_zero_or_one (x M) with hx0 | hx1 <;>
      rcases fin2_eq_zero_or_one (y M) with hy0 | hy1
      · exact hx0.trans hy0.symm
      · rw [hx0, hy1, firstRowCount_one_append_zero, firstRowCount_one_append_one] at hfS; omega
      · rw [hx1, hy0, firstRowCount_one_append_one, firstRowCount_one_append_zero] at hfS; omega
      · exact hx1.trans hy1.symm
    have hr : wordRank (initSeg x n) = wordRank (initSeg y n) := by
      rw [← rowLen_one_rskShape, ← rowLen_one_rskShape, (youngTailRel_iff n x y).mp h n le_rfl]
    have hf := hfrc_eq n le_rfl
    rw [firstRowCount_one_eq_count_sub_rank, firstRowCount_one_eq_count_sub_rank] at hf
    have := wordRank_le_count_one (initSeg x n); have := wordRank_le_count_one (initSeg y n)
    have hcx := count_zero_add_count_one (initSeg x n)
    have hcy := count_zero_add_count_one (initSeg y n)
    simp only [length_initSeg] at hcx hcy
    exact ⟨hr, by omega, by omega, htail⟩
  · rintro ⟨hr, hc0, hc1, htail⟩
    exact rskP_eq_imp_youngTailRel
      ((twoLetter_rskP_eq_iff (initSeg x n) (initSeg y n) (by simp)).mpr ⟨hr, hc0, hc1⟩) htail

/-- Equivalent formulation of `twoLetter_youngTailRel_iff_on_goodSet` in terms of `P([x]_n)` and
the `(n + 1)`-tail. -/
theorem twoLetter_youngTailRel_iff_rskP_on_goodSet {x y : ℕ → Fin 2}
    (hx : x ∈ twoLetterGoodSet) (hy : y ∈ twoLetterGoodSet) (n : ℕ) :
    youngTailRel n x y ↔
      rskP (initSeg x n) = rskP (initSeg y n) ∧ wordTail x n = wordTail y n := by
  rw [twoLetter_youngTailRel_iff_on_goodSet hx hy n,
    twoLetter_rskP_eq_iff (initSeg x n) (initSeg y n) (by simp)]
  tauto

/-! ### Refinement chain `τ_n ≺ ζ_n ≺ \bar{η}_n` mod 0 -/

/-- The Bernoulli, de Finetti, and Young tail partitions on `ℕ → Fin 2` satisfy
`τ_n ≺ ζ_n ≺ \bar{η}_n` modulo `0`. -/
theorem twoLetter_tail_refinements {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) (n : ℕ) :
    RefinesModZero (bernoulliMeasure p) (bernoulliTailRel n) (deFinettiRel n) ∧
    RefinesModZero (bernoulliMeasure p) (deFinettiRel n) (youngTailRel n) := by
  constructor
  · exact Refines.refinesModZero ((refines_iff _ _).mpr fun _ _ h ↦
      (bernoulliTailRel_iff _ _ _).mpr ((deFinettiRel_iff _ _ _).mp h).1)
  · rw [refinesModZero_iff]
    refine ⟨twoLetterGoodSet, measurableSet_twoLetterGoodSet,
      bernoulliMeasure_twoLetterGoodSet_compl hp, fun x hx y hy hxy ↦ ?_⟩
    rcases (twoLetter_youngTailRel_iff_on_goodSet hx hy n).mp hxy with ⟨_, hc0, hc1, htail⟩
    exact (deFinettiRel_iff _ _ _).mpr ⟨htail, List.perm_iff_count.mpr fun a ↦
      (fin2_eq_zero_or_one a).elim (fun h ↦ h ▸ hc0) (fun h ↦ h ▸ hc1)⟩

/-! ### Totality of `\bar{ξ}_n` and ergodicity of `\bar{η}_n` for `k = 2` -/

/-- The sequence of Young cylinder partitions is total on `(ℕ → Fin 2, bernoulliMeasure p)`. -/
theorem twoLetter_youngCyl_isTotal {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) :
    IsTotalPartitionSeq (bernoulliMeasure p) (youngCylRel (α := Fin 2)) := by
  rw [isTotalPartitionSeq_iff]
  refine ⟨twoLetterGoodSet, measurableSet_twoLetterGoodSet,
    bernoulliMeasure_twoLetterGoodSet_compl hp, fun x hx y hy hcyl ↦ ?_⟩
  funext n; by_contra hne
  have hcontra : ∀ a b : ℕ → Fin 2, b ∈ twoLetterGoodSet → (∀ N, youngCylRel N a b) →
      a n = 0 → b n = 1 → False := by
    intro a b hb hab ha0 hb1
    rcases twoLetterGoodSet_eventually_paired hb n hb1 with ⟨N, hNn, hpair⟩
    have hiff := (twoLetter_youngCylRel_iff N a b).mp (hab N)
    have hEq := hiff.2 n hNn ((hiff.1 n hNn).mpr hpair)
    rw [ha0, hb1] at hEq; exact absurd hEq (by decide)
  rcases fin2_eq_zero_or_one (x n) with hx0 | hx1 <;>
  rcases fin2_eq_zero_or_one (y n) with hy0 | hy1
  · exact hne (hx0.trans hy0.symm)
  · exact hcontra x y hy hcyl hx0 hy1
  · exact hcontra y x hx (fun N ↦ (youngCylRel_iff N y x).mpr fun m hm ↦
      ((youngCylRel_iff N x y).mp (hcyl N) m hm).symm) hy0 hx1
  · exact hne (hx1.trans hy1.symm)

private lemma initSeg_perm_of_deFinetti {x y : ℕ → Fin 2} {n N : ℕ} (hNn : n ≤ N)
    (htail : wordTail x n = wordTail y n) (hperm : (initSeg x n).Perm (initSeg y n)) :
    (initSeg x N).Perm (initSeg y N) := by
  have hsplit : ∀ z : ℕ → Fin 2,
      initSeg z N = initSeg z n ++ List.ofFn (fun i : Fin (N - n) ↦ z (n + i)) := fun z ↦ by
    apply List.ext_getElem (by simp; omega); intro i hi _
    simp only [getElem_initSeg, List.getElem_append, length_initSeg]
    split_ifs
    · simp
    · simp only [List.getElem_ofFn]; congr 1; omega
  rw [hsplit x, hsplit y, show List.ofFn (fun i : Fin (N - n) ↦ x (n + i)) =
      List.ofFn (fun i : Fin (N - n) ↦ y (n + i)) from
    congrArg List.ofFn (funext fun i ↦ by simpa [wordTail_apply] using congrFun htail i)]
  exact hperm.append_right _

/-- On `twoLetterGoodSet`, any two de Finetti-equivalent sequences eventually become Young
tail-equivalent. -/
theorem twoLetter_deFinetti_imp_exists_youngTail {x y : ℕ → Fin 2}
    (hx : x ∈ twoLetterGoodSet) (hy : y ∈ twoLetterGoodSet) {n : ℕ}
    (h : deFinettiRel n x y) :
    ∃ N ≥ n, youngTailRel N x y := by
  rcases (deFinettiRel_iff n x y).mp h with ⟨htail, hperm⟩
  have hmono : ∀ (a b : ℕ → Fin 2), wordTail a n = wordTail b n →
      firstRowCount 1 (initSeg a n) ≤ firstRowCount 1 (initSeg b n) →
      ∀ k, firstRowCount 1 (initSeg a (n + k)) ≤ firstRowCount 1 (initSeg b (n + k)) := by
    intro a b hab hle k; induction k with
    | zero => simpa using hle
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, initSeg_succ, initSeg_succ,
        show a (n + k) = b (n + k) by simpa [wordTail_apply] using congrFun hab k]
      rcases fin2_eq_zero_or_one (b (n + k)) with h0 | h1
      · rw [h0, firstRowCount_one_append_zero, firstRowCount_one_append_zero]; omega
      · rw [h1, firstRowCount_one_append_one, firstRowCount_one_append_one]; omega
  have hzero_both : ∃ N ≥ n,
      firstRowCount 1 (initSeg x N) = 0 ∧ firstRowCount 1 (initSeg y N) = 0 := by
    rcases le_total (firstRowCount 1 (initSeg x n)) (firstRowCount 1 (initSeg y n)) with hle | hle
    · rcases hy n with ⟨N, hNn, hy0⟩
      have hxle := hmono x y htail hle (N - n); rw [Nat.add_sub_cancel' hNn, hy0] at hxle
      exact ⟨N, hNn, Nat.eq_zero_of_le_zero hxle, hy0⟩
    · rcases hx n with ⟨N, hNn, hx0⟩
      have hyle := hmono y x htail.symm hle (N - n); rw [Nat.add_sub_cancel' hNn, hx0] at hyle
      exact ⟨N, hNn, hx0, Nat.eq_zero_of_le_zero hyle⟩
  rcases hzero_both with ⟨N, hNn, hx0, hy0⟩
  have hpermN := initSeg_perm_of_deFinetti hNn htail hperm
  have hc0 := hpermN.count_eq 0; have hc1 := hpermN.count_eq 1
  rw [firstRowCount_one_eq_count_sub_rank] at hx0 hy0
  have := wordRank_le_count_one (initSeg x N); have := wordRank_le_count_one (initSeg y N)
  exact ⟨N, hNn, (twoLetter_youngTailRel_iff_on_goodSet hx hy N).mpr
    ⟨by omega, hc0, hc1,
      wordTail_eq_iff.mpr fun i hi ↦ (wordTail_eq_iff.mp htail) i (le_trans hNn hi)⟩⟩

private lemma deFinettiRel_of_finiteSupportPerm (π : Equiv.Perm ℕ)
    (hπ : (MulAction.fixedBy ℕ π)ᶜ.Finite) (x : ℕ → Fin 2) :
    ∃ n, deFinettiRel n x (TauCeti.Probability.permReindex π x) := by
  let n : ℕ := hπ.toFinset.sup (· + 1)
  have hfix : ∀ i ≥ n, π i = i := fun i hi ↦ MulAction.mem_fixedBy.mp (by
    by_contra hnf
    have := Finset.le_sup (b := i) (f := (· + 1)) (hπ.mem_toFinset.mpr hnf); omega)
  refine ⟨n, (deFinettiRel_iff _ _ _).mpr ⟨wordTail_eq_iff.mpr fun i hi ↦ by
      rw [TauCeti.Probability.permReindex_apply, hfix i hi], ?_⟩⟩
  have hlt : ∀ i < n, π i < n := fun i hi ↦ by
    by_contra hge; have := π.injective (hfix (π i) (not_lt.mp hge)); omega
  have hsym : ∀ i < n, π.symm i < n := fun i hi ↦ by
    by_contra hge; have h1 := hfix (π.symm i) (not_lt.mp hge)
    rw [Equiv.apply_symm_apply] at h1; omega
  let e : Fin n ≃ Fin n :=
    ⟨fun i ↦ ⟨π i.val, hlt i.val i.isLt⟩, fun i ↦ ⟨π.symm i.val, hsym i.val i.isLt⟩,
     fun i ↦ Fin.ext (π.symm_apply_apply i.val), fun i ↦ Fin.ext (π.apply_symm_apply i.val)⟩
  rw [List.perm_iff_count]; intro a
  have hcnt : ∀ z : ℕ → Fin 2,
      (initSeg z n).count a = (Finset.univ.filter fun i : Fin n ↦ z i = a).card := fun z ↦ by
    rw [initSeg_def, List.count_eq_countP, List.countP_ofFn]; simp
  rw [hcnt, hcnt]
  refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [TauCeti.Probability.permReindex_apply]
    simpa [show π (e.symm i).val = i.val from π.apply_symm_apply i.val] using hi
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨e j, ?_, e.symm_apply_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
    rwa [TauCeti.Probability.permReindex_apply] at hj

private lemma permReindex_mem_excessSet_iff (π : Equiv.Perm ℕ)
    (hπ : (MulAction.fixedBy ℕ π)ᶜ.Finite) (x : ℕ → Fin 2) :
    TauCeti.Probability.permReindex π x ∈ twoLetterExcessSet ↔ x ∈ twoLetterExcessSet := by
  have haux : ∀ (σ : Equiv.Perm ℕ), (MulAction.fixedBy ℕ σ)ᶜ.Finite → ∀ z : ℕ → Fin 2,
      z ∈ twoLetterExcessSet → TauCeti.Probability.permReindex σ z ∈ twoLetterExcessSet := by
    intro σ hσ z hz c
    rcases deFinettiRel_of_finiteSupportPerm σ hσ z with ⟨n, hdef⟩
    rcases (deFinettiRel_iff _ _ _).mp hdef with ⟨htail, hperm⟩
    rcases hz (c + n) with ⟨N, hN⟩
    have hnN : n ≤ N := by
      have := List.count_le_length (a := (0 : Fin 2)) (l := initSeg z N); simp at this; omega
    have hpermN := initSeg_perm_of_deFinetti hnN htail hperm
    exact ⟨N, by rw [← hpermN.count_eq 0, ← hpermN.count_eq 1]; omega⟩
  refine ⟨fun h ↦ ?_, haux π hπ x⟩
  have hsymm : (MulAction.fixedBy ℕ π.symm)ᶜ.Finite := by
    rwa [show (MulAction.fixedBy ℕ π.symm)ᶜ = (MulAction.fixedBy ℕ π)ᶜ by
      ext i; simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Equiv.Perm.smul_def]
      exact ⟨fun h1 h2 ↦ h1 (π.symm_apply_eq.mpr h2.symm),
        fun h1 h2 ↦ h1 (π.eq_symm_apply.mp h2.symm)⟩]
  have hback := haux π.symm hsymm (TauCeti.Probability.permReindex π x) h
  rwa [show TauCeti.Probability.permReindex π.symm (TauCeti.Probability.permReindex π x) = x from
    funext fun i ↦ by simp [TauCeti.Probability.permReindex_apply]] at hback

/-- The Young tail filtration is ergodic on `(ℕ → Fin 2, bernoulliMeasure p)`. -/
theorem twoLetter_youngTail_isErgodic {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) :
    IsErgodicFiltration (bernoulliMeasure p) (youngTailRel (α := Fin 2)) := by
  have := isProbabilityMeasure_bernoulliSingleMeasure hp
  have := isProbabilityMeasure_bernoulliMeasure hp
  rw [isErgodicFiltration_iff]; intro A hA_meas hA_inv
  let s : Set (ℕ → Fin 2) := A ∩ twoLetterExcessSet
  have hs_exch : MeasurableSet[TauCeti.Probability.exchangeableSigma (Fin 2)] s := by
    refine TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex
      (hA_meas.inter measurableSet_twoLetterExcessSet) fun π hπ ↦ ?_
    ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, s]
    have hexch_iff := permReindex_mem_excessSet_iff π hπ x
    by_cases hx : x ∈ twoLetterExcessSet
    · have hpx := hexch_iff.mpr hx
      rcases deFinettiRel_of_finiteSupportPerm π hπ x with ⟨n, hdef⟩
      rcases twoLetter_deFinetti_imp_exists_youngTail (twoLetterExcessSet_subset_goodSet hx)
        (twoLetterExcessSet_subset_goodSet hpx) hdef with ⟨N, _, hyt⟩
      simp [hx, hpx, (hA_inv N x _ hyt).symm]
    · simp [hx, show TauCeti.Probability.permReindex π x ∉ twoLetterExcessSet from
        fun h ↦ hx (hexch_iff.mp h)]
  let P : ProbabilityMeasure (Fin 2) := ⟨bernoulliSingleMeasure p, inferInstance⟩
  have htriv := TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi P hs_exch
  have hmeas_eq : bernoulliMeasure p s = bernoulliMeasure p A := by
    have hdiff : bernoulliMeasure p (A \ twoLetterExcessSet) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl A twoLetterExcessSet)
        (bernoulliMeasure_twoLetterExcessSet_compl hp)
    rw [← Set.inter_union_sdiff A twoLetterExcessSet,
      measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        (hA_meas.diff measurableSet_twoLetterExcessSet), hdiff, add_zero]
  rw [show (Measure.infinitePi fun _ : ℕ ↦ (P : Measure (Fin 2))) = bernoulliMeasure p by
    rw [bernoulliMeasure_def]; rfl, hmeas_eq] at htriv
  exact htriv.elim Or.inl fun h1 ↦ Or.inr (by
    have hcompl := prob_compl_eq_one_sub hA_meas (μ := bernoulliMeasure p)
    rw [h1] at hcompl; simpa using hcompl)

/-- In the two-letter case, the Young cylinder partitions are total and the Young tail filtration
is ergodic. -/
theorem prop_k2 {p : Fin 2 → ℝ} (hp : IsMonotoneProbVec p) :
    IsTotalPartitionSeq (bernoulliMeasure p) (youngCylRel (α := Fin 2)) ∧
    IsErgodicFiltration (bernoulliMeasure p) (youngTailRel (α := Fin 2)) :=
  ⟨twoLetter_youngCyl_isTotal hp, twoLetter_youngTail_isErgodic hp⟩

end Papers.arxiv_2101_06080
