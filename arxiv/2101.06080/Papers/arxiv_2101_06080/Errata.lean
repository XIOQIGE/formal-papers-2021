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
public import Papers.arxiv_2101_06080.TwoLetter

/-!
# Source-Paper Errata Counterexamples

Compiling counterexamples on canonical RSK carriers for the two discrepancies identified in
A. M. Vershik and N. V. Tsilevich, *Ergodicity and totality of partitions associated with the
RSK correspondence* (`arXiv:2101.06080v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.06080».errata_lemma1_word21`,
  `Papers.«arxiv-2101.06080».errata_lemma1_word12`,
  `Papers.«arxiv-2101.06080».not_lemma1_free_ones_in_second_row`:
  Concrete counterexamples (`21` and `12`, encoded as `[1, 0]` and `[0, 1]` in `List (Fin 2)`)
  refuting the claim in Section 4.1, Lemma 1 (`arXiv:2101.06080v1`) that the second row of
  `Q([x]_n)` contains the indices of the *free* `1`'s rather than the *paired* `1`'s.
* `Papers.«arxiv-2101.06080».counterexampleX`,
  `Papers.«arxiv-2101.06080».counterexampleY`,
  `Papers.«arxiv-2101.06080».errata_definetti_step_counterexample`,
  `Papers.«arxiv-2101.06080».errata_definetti_not_multiset_insert`:
  Concrete `k = 4` counterexample (`3, 4, 1, 2, 1, 1, ...` vs `3, 4, 2, 1, 1, 1, ...`) refuting
  the intermediate claim in the proof of Section 4.2, Lemma 4 (`arXiv:2101.06080v1`)
  that whenever an adjacent transposition `(i, i + 1)` with `x_i = u < v = x_{i+1}` changes the
  first row `R^{(i+1)}`, one must have `max R^{(i)}(x) = u` and
  `R^{(i+1)}(x) = R^{(i+1)}(y) ∪ {v}` as multisets.

## Source correspondence

* Section 4.1, Lemma 1 (`arXiv:2101.06080v1`): `errata_lemma1_word21`, `errata_lemma1_word12`,
  `not_lemma1_free_ones_in_second_row`.
* Section 4.2, Proof of Lemma 4 (`arXiv:2101.06080v1`): `counterexampleX`,
  `counterexampleY`, `errata_definetti_step_counterexample`,
  `errata_definetti_not_multiset_insert`.
-/

public section

namespace Papers.arxiv_2101_06080

/-! ### Discrepancy 1: Section 4.1, Lemma 1 (`Q([x]_n)` records paired `1`'s, not free `1`'s) -/

private lemma rskQWord_word21 : rskQWord ([1, 0] : List (Fin 2)) = [0, 1] := by
  have hP1 : rskP ([1] : List (Fin 2)) = [[1]] := by
    simpa [rskP_nil, TauCeti.rowInsert_nil] using rskP_append_singleton [] (1 : Fin 2)
  have hQ1 : rskQWord ([1] : List (Fin 2)) = [0] := by
    simpa [rskQWord_nil, rskP_nil, TauCeti.rowInsertIndex_nil] using
      rskQWord_append_singleton [] (1 : Fin 2)
  have hbump : TauCeti.rowBump (0 : Fin 2) [1] = ([0], some 1) := by
    rw [TauCeti.rowBump_cons_of_lt _ (by decide)]
  simpa [hQ1, hP1, TauCeti.rowInsertIndex_cons_of_eq_some [] (congrArg Prod.snd hbump),
    TauCeti.rowInsertIndex_nil] using rskQWord_append_singleton ([1] : List (Fin 2)) 0

private lemma wordRank_word21 : wordRank ([1, 0] : List (Fin 2)) = 1 := by
  have hr1 : wordRank ([1] : List (Fin 2)) = 0 := by
    simpa [wordRank_nil] using wordRank_append_one []
  have hc1 : firstRowCount 1 ([1] : List (Fin 2)) = 1 := by
    simpa [firstRowCount_nil] using firstRowCount_one_append_one []
  simpa [hr1, hc1] using wordRank_append_zero ([1] : List (Fin 2))

private lemma rskQWord_word12 : rskQWord ([0, 1] : List (Fin 2)) = [0, 0] := by
  have hP1 : rskP ([0] : List (Fin 2)) = [[0]] := by
    simpa [rskP_nil, TauCeti.rowInsert_nil] using rskP_append_singleton [] (0 : Fin 2)
  have hQ1 : rskQWord ([0] : List (Fin 2)) = [0] := by
    simpa [rskQWord_nil, rskP_nil, TauCeti.rowInsertIndex_nil] using
      rskQWord_append_singleton [] (0 : Fin 2)
  have hle : ∀ z ∈ ([[0]] : List (List (Fin 2))).headD [], z ≤ (1 : Fin 2) :=
    fun z _ ↦ Fin.le_last z
  simpa [hQ1, hP1, TauCeti.rowInsertIndex_of_forall_le hle] using
    rskQWord_append_singleton ([0] : List (Fin 2)) 1

private lemma wordRank_word12 : wordRank ([0, 1] : List (Fin 2)) = 0 := by
  have hr0 : wordRank ([0] : List (Fin 2)) = 0 := by
    simpa [wordRank_nil, firstRowCount_nil] using wordRank_append_zero []
  simpa [hr0] using wordRank_append_one ([0] : List (Fin 2))

/-- Counterexample word `21` (`[1, 0] : List (Fin 2)`) for Section 4.1, Lemma 1 of
`arXiv:2101.06080v1`: its rank and second-row length are `1`, index `1` (carrying letter `0`,
i.e., `1` in 1-indexed notation) enters the second row of `Q`, yet index `1` is *paired* rather
than free, and the word has no free indices at all. -/
theorem errata_lemma1_word21 :
    (rskShape ([1, 0] : List (Fin 2))).rowLen 1 = 1 ∧
    wordRank ([1, 0] : List (Fin 2)) = 1 ∧
    rskQWord ([1, 0] : List (Fin 2)) = [0, 1] ∧
    ([1, 0] : List (Fin 2))[1]'(by decide) = 0 ∧
    ¬ isFreeIdx ([1, 0] : List (Fin 2)) 1 ∧
    isPairedIdx ([1, 0] : List (Fin 2)) 1 ∧
    ∀ i < ([1, 0] : List (Fin 2)).length, ¬ isFreeIdx ([1, 0] : List (Fin 2)) i := by
  have hlen : (wordBracketPairs ([1, 0] : List (Fin 2))).length = 1 := by
    rw [← wordRank_def, wordRank_word21]
  have hne : wordBracketPairs ([1, 0] : List (Fin 2)) ≠ [] := by
    intro h
    simp [h] at hlen
  rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩
  rcases wordBracketPairs_spec hp with ⟨h1, h2, hlt, _, _⟩
  simp only [List.length_cons, List.length_nil] at h1 h2
  have hp1 : p.1 = 0 := by omega
  have hp2 : p.2 = 1 := by omega
  have hpair0 : isPairedIdx ([1, 0] : List (Fin 2)) 0 :=
    (isPairedIdx_iff _ 0).mpr ⟨p, hp, Or.inl hp1.symm⟩
  have hpair1 : isPairedIdx ([1, 0] : List (Fin 2)) 1 :=
    (isPairedIdx_iff _ 1).mpr ⟨p, hp, Or.inr hp2.symm⟩
  have hnfree1 : ¬ isFreeIdx ([1, 0] : List (Fin 2)) 1 :=
    fun h ↦ ((isFreeIdx_iff _ 1).mp h).2 hpair1
  refine ⟨by rw [rowLen_one_rskShape, wordRank_word21], wordRank_word21, rskQWord_word21, rfl,
    hnfree1, hpair1, fun i hi hfree ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · exact ((isFreeIdx_iff _ 0).mp hfree).2 hpair0
  · exact hnfree1 hfree

/-- Counterexample word `12` (`[0, 1] : List (Fin 2)`) for Section 4.1, Lemma 1 of
`arXiv:2101.06080v1`: index `0` is a free `1` (`0 : Fin 2`), yet `Q([0, 1])` has lattice word
`[0, 0]`, placing index `0` in the first row rather than the second row. -/
theorem errata_lemma1_word12 :
    isFreeIdx ([0, 1] : List (Fin 2)) 0 ∧
    ([0, 1] : List (Fin 2))[0]'(by decide) = 0 ∧
    rskQWord ([0, 1] : List (Fin 2)) = [0, 0] := by
  have hlen : (wordBracketPairs ([0, 1] : List (Fin 2))).length = 0 := by
    rw [← wordRank_def, wordRank_word12]
  have hnil : wordBracketPairs ([0, 1] : List (Fin 2)) = [] := List.eq_nil_of_length_eq_zero hlen
  have hfree0 : isFreeIdx ([0, 1] : List (Fin 2)) 0 := by
    rw [isFreeIdx_iff, isPairedIdx_iff, hnil]
    simp
  exact ⟨hfree0, rfl, rskQWord_word12⟩

/-- Direct refutation of the literal wording of Section 4.1, Lemma 1 (`arXiv:2101.06080v1`):
it is false that the second row of `Q(w)` contains precisely the indices of the free `0`'s. -/
theorem not_lemma1_free_ones_in_second_row :
    ¬ ∀ (w : List (Fin 2)) (i : ℕ) (hi : i < w.length),
      (rskQWord w)[i]'(by simpa using hi) = 1 ↔ isFreeIdx w i ∧ w[i]'hi = 0 := by
  intro h
  have h21 := errata_lemma1_word21
  have hq := (h ([1, 0] : List (Fin 2)) 1 (by decide)).mp (by simp [h21.2.2.1])
  exact h21.2.2.2.2.1 hq.1

/-! ### Discrepancy 2: Section 4.2, Proof of Lemma 4 (`k = 4` counterexample) -/

/-- Infinite word `3, 4, 1, 2, 1, 1, ...` (0-indexed: `2, 3, 0, 1, 0, 0, ...`) over `Fin 4`. -/
def counterexampleX : ℕ → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | _ => 0

/-- Infinite word `3, 4, 2, 1, 1, 1, ...` (0-indexed: `2, 3, 1, 0, 0, 0, ...`) over `Fin 4`,
obtained from `counterexampleX` by transposing positions `2` and `3` (1-indexed `3` and `4`). -/
def counterexampleY : ℕ → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 0
  | _ => 0

@[simp]
lemma counterexampleX_zero : counterexampleX 0 = 2 := by rfl

@[simp]
lemma counterexampleX_one : counterexampleX 1 = 3 := by rfl

@[simp]
lemma counterexampleX_two : counterexampleX 2 = 0 := by rfl

@[simp]
lemma counterexampleX_three : counterexampleX 3 = 1 := by rfl

lemma counterexampleX_ge_four {n : ℕ} (hn : 4 ≤ n) : counterexampleX n = 0 := by
  match n with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

@[simp]
lemma counterexampleY_zero : counterexampleY 0 = 2 := by rfl

@[simp]
lemma counterexampleY_one : counterexampleY 1 = 3 := by rfl

@[simp]
lemma counterexampleY_two : counterexampleY 2 = 1 := by rfl

@[simp]
lemma counterexampleY_three : counterexampleY 3 = 0 := by rfl

lemma counterexampleY_ge_four {n : ℕ} (hn : 4 ≤ n) : counterexampleY n = 0 := by
  match n with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

private lemma initSeg_counterexampleX_three :
    initSeg counterexampleX 3 = [(2 : Fin 4), 3, 0] := by
  rw [initSeg_succ, initSeg_succ, initSeg_succ, initSeg_zero]
  rfl

private lemma initSeg_counterexampleX_four :
    initSeg counterexampleX 4 = [(2 : Fin 4), 3, 0, 1] := by
  rw [initSeg_succ, initSeg_counterexampleX_three]
  rfl

private lemma initSeg_counterexampleY_three :
    initSeg counterexampleY 3 = [(2 : Fin 4), 3, 1] := by
  rw [initSeg_succ, initSeg_succ, initSeg_succ, initSeg_zero]
  rfl

private lemma initSeg_counterexampleY_four :
    initSeg counterexampleY 4 = [(2 : Fin 4), 3, 1, 0] := by
  rw [initSeg_succ, initSeg_counterexampleY_three]
  rfl

private lemma rskP_fin4_23 : rskP ([(2 : Fin 4), 3]) = [[2, 3]] := by
  have hP1 : rskP ([(2 : Fin 4)]) = [[2]] := by
    simpa [rskP_nil, TauCeti.rowInsert_nil] using rskP_append_singleton [] (2 : Fin 4)
  have hle : ∀ z ∈ ([[(2 : Fin 4)]]).headD [], z ≤ (3 : Fin 4) :=
    fun z _ ↦ Fin.le_last z
  simpa [hP1, TauCeti.rowInsert_of_forall_le hle, TauCeti.appendToRow_zero_cons] using
    rskP_append_singleton ([(2 : Fin 4)]) 3

private lemma rskP_fin4_230 : rskP ([(2 : Fin 4), 3, 0]) = [[0, 3], [2]] := by
  have hbump : TauCeti.rowBump (0 : Fin 4) [2, 3] = ([0, 3], some 2) := by
    rw [TauCeti.rowBump_cons_of_lt _ (by decide)]
  simpa [rskP_fin4_23, TauCeti.rowInsert_cons_of_eq_some [] (congrArg Prod.snd hbump),
    congrArg Prod.fst hbump, TauCeti.rowInsert_nil] using
    rskP_append_singleton ([(2 : Fin 4), 3]) 0

private lemma rskP_fin4_2301 : rskP ([(2 : Fin 4), 3, 0, 1]) = [[0, 1], [2, 3]] := by
  have hbump : TauCeti.rowBump (1 : Fin 4) [0, 3] = ([0, 1], some 3) := by
    rw [TauCeti.rowBump_cons_of_le _ (by decide), TauCeti.rowBump_cons_of_lt _ (by decide)]
  have hle : ∀ z ∈ ([[(2 : Fin 4)]]).headD [], z ≤ (3 : Fin 4) :=
    fun z _ ↦ Fin.le_last z
  simpa [rskP_fin4_230, TauCeti.rowInsert_cons_of_eq_some [[2]] (congrArg Prod.snd hbump),
    congrArg Prod.fst hbump, TauCeti.rowInsert_of_forall_le hle,
    TauCeti.appendToRow_zero_cons] using rskP_append_singleton ([(2 : Fin 4), 3, 0]) 1

private lemma rskP_fin4_231 : rskP ([(2 : Fin 4), 3, 1]) = [[1, 3], [2]] := by
  have hbump : TauCeti.rowBump (1 : Fin 4) [2, 3] = ([1, 3], some 2) := by
    rw [TauCeti.rowBump_cons_of_lt _ (by decide)]
  simpa [rskP_fin4_23, TauCeti.rowInsert_cons_of_eq_some [] (congrArg Prod.snd hbump),
    congrArg Prod.fst hbump, TauCeti.rowInsert_nil] using
    rskP_append_singleton ([(2 : Fin 4), 3]) 1

private lemma rskP_fin4_2310 : rskP ([(2 : Fin 4), 3, 1, 0]) = [[0, 3], [1], [2]] := by
  have hbump0 : TauCeti.rowBump (0 : Fin 4) [1, 3] = ([0, 3], some 1) := by
    rw [TauCeti.rowBump_cons_of_lt _ (by decide)]
  have hbump1 : TauCeti.rowBump (1 : Fin 4) [2] = ([1], some 2) := by
    rw [TauCeti.rowBump_cons_of_lt _ (by decide)]
  simpa [rskP_fin4_231, TauCeti.rowInsert_cons_of_eq_some [[2]] (congrArg Prod.snd hbump0),
    congrArg Prod.fst hbump0, TauCeti.rowInsert_cons_of_eq_some [] (congrArg Prod.snd hbump1),
    congrArg Prod.fst hbump1, TauCeti.rowInsert_nil] using
    rskP_append_singleton ([(2 : Fin 4), 3, 1]) 0

/-- Counterexample for the intermediate step in the proof of Section 4.2, Lemma 4
(`arXiv:2101.06080v1`): `counterexampleX` (`3, 4, 1, 2, 1, ...`) and `counterexampleY`
(`3, 4, 2, 1, 1, ...`) differ by the adjacent transposition `(2, 3)` with
`x_2 = 0 < 1 = x_3` and satisfy `deFinettiRel 4`, their first rows at time `4` are distinct
(`[0, 1] ≠ [0, 3]`), yet:
* `R^{(3)}(x) = [0, 3]` contains `3 > 0 = u`, contradicting `max R^{(3)}(x) = u`; and
* `R^{(4)}(x)` and `R^{(4)}(y)` both have length `2`, so `R^{(4)}(x)` cannot equal the multiset
  `R^{(4)}(y) ∪ {v}`. -/
theorem errata_definetti_step_counterexample :
    deFinettiRel 4 counterexampleX counterexampleY ∧
    counterexampleX 2 = 0 ∧
    counterexampleX 3 = 1 ∧
    counterexampleY 2 = 1 ∧
    counterexampleY 3 = 0 ∧
    (∀ j, j ≠ 2 → j ≠ 3 → counterexampleX j = counterexampleY j) ∧
    (rskP (initSeg counterexampleX 4)).getD 0 [] = [(0 : Fin 4), 1] ∧
    (rskP (initSeg counterexampleY 4)).getD 0 [] = [(0 : Fin 4), 3] ∧
    (rskP (initSeg counterexampleX 4)).getD 0 [] ≠
      (rskP (initSeg counterexampleY 4)).getD 0 [] ∧
    (rskP (initSeg counterexampleX 3)).getD 0 [] = [(0 : Fin 4), 3] ∧
    ((rskP (initSeg counterexampleX 4)).getD 0 []).length =
      ((rskP (initSeg counterexampleY 4)).getD 0 []).length := by
  have htail : wordTail counterexampleX 4 = wordTail counterexampleY 4 := by
    rw [wordTail_eq_iff]
    intro i hi
    rw [counterexampleX_ge_four hi, counterexampleY_ge_four hi]
  have hperm : (initSeg counterexampleX 4).Perm (initSeg counterexampleY 4) := by
    rw [initSeg_counterexampleX_four, initSeg_counterexampleY_four]
    exact List.Perm.cons 2 (List.Perm.cons 3 (List.Perm.swap 1 0 []))
  have hdeF : deFinettiRel 4 counterexampleX counterexampleY :=
    (deFinettiRel_iff 4 counterexampleX counterexampleY).mpr ⟨htail, hperm⟩
  have hother : ∀ j, j ≠ 2 → j ≠ 3 → counterexampleX j = counterexampleY j := by
    intro j hj2 hj3
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact absurd rfl hj2
    | 3 => exact absurd rfl hj3
    | _ + 4 =>
      rw [counterexampleX_ge_four (by omega), counterexampleY_ge_four (by omega)]
  have hRx4 : (rskP (initSeg counterexampleX 4)).getD 0 [] = [(0 : Fin 4), 1] := by
    rw [initSeg_counterexampleX_four, rskP_fin4_2301]
    rfl
  have hRy4 : (rskP (initSeg counterexampleY 4)).getD 0 [] = [(0 : Fin 4), 3] := by
    rw [initSeg_counterexampleY_four, rskP_fin4_2310]
    rfl
  have hRx3 : (rskP (initSeg counterexampleX 3)).getD 0 [] = [(0 : Fin 4), 3] := by
    rw [initSeg_counterexampleX_three, rskP_fin4_230]
    rfl
  have hne : (rskP (initSeg counterexampleX 4)).getD 0 [] ≠
      (rskP (initSeg counterexampleY 4)).getD 0 [] := by
    rw [hRx4, hRy4]
    decide
  have hlen : ((rskP (initSeg counterexampleX 4)).getD 0 []).length =
      ((rskP (initSeg counterexampleY 4)).getD 0 []).length := by
    rw [hRx4, hRy4]
    rfl
  exact ⟨hdeF, rfl, rfl, rfl, rfl, hother, hRx4, hRy4, hne, hRx3, hlen⟩

/-- In the `k = 4` counterexample above, no letter `v : Fin 4` satisfies the multiset identity
`R^{(4)}(x) = R^{(4)}(y) ∪ {v}` claimed in Section 4.2 (`arXiv:2101.06080v1`). -/
theorem errata_definetti_not_multiset_insert :
    ∀ v : Fin 4, ¬ ((rskP (initSeg counterexampleX 4)).getD 0 []).Perm
      (v :: (rskP (initSeg counterexampleY 4)).getD 0 []) := by
  intro v hperm
  have hlen := hperm.length_eq
  rw [errata_definetti_step_counterexample.2.2.2.2.2.2.2.2.2.2] at hlen
  simp at hlen

end Papers.arxiv_2101_06080
