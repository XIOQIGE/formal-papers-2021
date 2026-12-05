module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ennis, William Holland, Omer
   Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino, "Words in
   Random Binary Sequences I", arXiv:2107.01029 (v1), https://arxiv.org/abs/2107.01029. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01029.Defs
public import Mathlib.Data.List.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix

/-!
# Recurrence Relations for Three-Letter Binary Words

This module formalizes Section 3 (Theorem 3.1) and the Section 1 / Section 3 table of first 15
counts and bit-complement dual recurrences from Ennis, Holland, Mujawar, Narayanan, Neubrander,
Neubrander, and Simino, *Words in Random Binary Sequences I* (`arXiv:2107.01029v1`).

## Main declarations

- `firstAppearanceCount_threeLetter_init`: initial values $a_W(1) = a_W(2) = 0$ and $a_W(3) = 1$
  for all three-letter target words $W$.
- `avoidHHHSet` and `firstAppearanceCount_HHH_add_three`: combinatorial bijection with
  `HHH`-avoiding sequences ending in `T` and the Tribonacci recurrence
  $a_{HHH}(n + 3) = a_{HHH}(n + 2) + a_{HHH}(n + 1) + a_{HHH}(n)$ for $n \ge 1$.
- `prependSet`, `earlyPrefixSet`, `firstAppearanceCount_HTT_add_three`, and
  `firstAppearanceCount_HHT_add_three`: the overlap-free recurrence
  $a_W(n + 3) = 2 a_W(n + 2) - a_W(n)$ for $W \in \{HTT, HHT\}$ and $n \ge 1$.
- `firstAppearanceSetHead`, `firstAppearanceSetTail`, and `firstAppearanceCount_HTH_add_three`:
  the overlap decomposition and recurrence
  $a_{HTH}(n + 3) = 2 a_{HTH}(n + 2) - a_{HTH}(n + 1) + a_{HTH}(n)$ for $n \ge 1$.
- `firstAppearanceCount_TTT_add_three`, `firstAppearanceCount_THH_add_three`,
  `firstAppearanceCount_TTH_add_three`, `firstAppearanceCount_THT_add_three`: bit-complement
  dual recurrences for $TTT$, $THH$, $TTH$, and $THT$.
- `firstAppearanceCount_HHH_table15`, `firstAppearanceCount_HTT_table15`,
  `firstAppearanceCount_HHT_table15`, `firstAppearanceCount_HTH_table15` (and duals): exact
  15-term count tables for $1 \le n \le 15$.

## Source correspondence

- Three-letter recurrence table and $H \leftrightarrow T$ duality: `PaperFinalEdits.tex`,
  Section 1 (lines 101–121) and Section 3 (lines 278–296).
- Initial values and Theorem 3.1, Parts (I), (II), and (III): `PaperFinalEdits.tex`, Section 3
  (lines 278–339).

## Formalization Notes

None in the statements of Theorem 3.1 or the table of values. (In the proof of Part (I) at
`PaperFinalEdits.tex` lines 307–310, $\mathcal{N}_n^{HT}$ is a minor typographical slip for
$\mathcal{N}_n^{THT}$ and $\mathcal{N}_n^{HHT}$; the mathematical identities are unaffected.)
-/

public section

namespace Papers.arxiv_2107_01029

private theorem exists_append_singleton_of_ne_nil {α : Type*} :
    ∀ {l : List α}, l ≠ [] → ∃ t : List α, ∃ a : α, l = t ++ [a]
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: xs, _ => by
    obtain ⟨t, c, ht⟩ := exists_append_singleton_of_ne_nil (l := b :: xs) (by simp)
    exact ⟨a :: t, c, by simp [ht]⟩

/-! ### Initial values for three-letter words -/

/-- For any three-letter word `W`, $a_W(0) = 0$. -/
theorem firstAppearanceCount_threeLetter_zero {W : List Bool} (hW : W.length = 3) :
    firstAppearanceCount W 0 = 0 :=
  firstAppearanceCount_eq_zero_of_lt (by omega)

/-- For any three-letter word `W`, $a_W(1) = 0$. -/
theorem firstAppearanceCount_threeLetter_one {W : List Bool} (hW : W.length = 3) :
    firstAppearanceCount W 1 = 0 :=
  firstAppearanceCount_eq_zero_of_lt (by omega)

/-- For any three-letter word `W`, $a_W(2) = 0$. -/
theorem firstAppearanceCount_threeLetter_two {W : List Bool} (hW : W.length = 3) :
    firstAppearanceCount W 2 = 0 :=
  firstAppearanceCount_eq_zero_of_lt (by omega)

/-- For any three-letter word `W`, $a_W(3) = 1$. -/
theorem firstAppearanceCount_threeLetter_three {W : List Bool} (hW : W.length = 3) :
    firstAppearanceCount W 3 = 1 := by
  have hne : W ≠ [] := by
    intro hnil
    simp [hnil] at hW
  simpa [hW] using firstAppearanceCount_length hne

/-- Initial values $a_W(1) = a_W(2) = 0$ and $a_W(3) = 1$ for $W \in \{HHH, HTT, HHT, HTH\}$. -/
theorem firstAppearanceCount_threeLetter_init {W : List Bool}
    (hW : W ∈ ({wordHHH, wordHTT, wordHHT, wordHTH} : Finset (List Bool))) :
    firstAppearanceCount W 1 = 0 ∧
      firstAppearanceCount W 2 = 0 ∧
      firstAppearanceCount W 3 = 1 := by
  have hlen : W.length = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> simp
  exact ⟨firstAppearanceCount_threeLetter_one hlen,
    firstAppearanceCount_threeLetter_two hlen,
    firstAppearanceCount_threeLetter_three hlen⟩

@[simp]
theorem firstAppearanceCount_HHH_one : firstAppearanceCount wordHHH 1 = 0 :=
  firstAppearanceCount_threeLetter_one length_wordHHH

@[simp]
theorem firstAppearanceCount_HHH_two : firstAppearanceCount wordHHH 2 = 0 :=
  firstAppearanceCount_threeLetter_two length_wordHHH

@[simp]
theorem firstAppearanceCount_HHH_three : firstAppearanceCount wordHHH 3 = 1 :=
  firstAppearanceCount_threeLetter_three length_wordHHH

@[simp]
theorem firstAppearanceCount_HTT_one : firstAppearanceCount wordHTT 1 = 0 :=
  firstAppearanceCount_threeLetter_one length_wordHTT

@[simp]
theorem firstAppearanceCount_HTT_two : firstAppearanceCount wordHTT 2 = 0 :=
  firstAppearanceCount_threeLetter_two length_wordHTT

@[simp]
theorem firstAppearanceCount_HTT_three : firstAppearanceCount wordHTT 3 = 1 :=
  firstAppearanceCount_threeLetter_three length_wordHTT

@[simp]
theorem firstAppearanceCount_HHT_one : firstAppearanceCount wordHHT 1 = 0 :=
  firstAppearanceCount_threeLetter_one length_wordHHT

@[simp]
theorem firstAppearanceCount_HHT_two : firstAppearanceCount wordHHT 2 = 0 :=
  firstAppearanceCount_threeLetter_two length_wordHHT

@[simp]
theorem firstAppearanceCount_HHT_three : firstAppearanceCount wordHHT 3 = 1 :=
  firstAppearanceCount_threeLetter_three length_wordHHT

@[simp]
theorem firstAppearanceCount_HTH_one : firstAppearanceCount wordHTH 1 = 0 :=
  firstAppearanceCount_threeLetter_one length_wordHTH

@[simp]
theorem firstAppearanceCount_HTH_two : firstAppearanceCount wordHTH 2 = 0 :=
  firstAppearanceCount_threeLetter_two length_wordHTH

@[simp]
theorem firstAppearanceCount_HTH_three : firstAppearanceCount wordHTH 3 = 1 :=
  firstAppearanceCount_threeLetter_three length_wordHTH

/-! ### Part (I): Recurrence for `W = HHH` -/

/-- The auxiliary set $\mathcal{N}_n$ of binary sequences of length `n` ending in `T` (`false`)
that do not contain the subword `HHH`. -/
def avoidHHHSet (n : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).filter
    fun s ↦ [false] <:+ s ∧ ¬ (wordHHH <:+: s)

theorem avoidHHHSet_def (n : ℕ) :
    avoidHHHSet n =
      ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).filter
        fun s ↦ [false] <:+ s ∧ ¬ (wordHHH <:+: s) := by
  rfl

@[simp]
theorem mem_avoidHHHSet {n : ℕ} {s : List Bool} :
    s ∈ avoidHHHSet n ↔ s.length = n ∧ [false] <:+ s ∧ ¬ (wordHHH <:+: s) := by
  rw [avoidHHHSet_def]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hsuf, hinf⟩
    exact ⟨List.length_ofFn, hsuf, hinf⟩
  · rintro ⟨rfl, hsuf, hinf⟩
    exact ⟨⟨fun i ↦ s[i.1], List.ofFn_getElem⟩, hsuf, hinf⟩

private theorem not_isInfix_wordHHH_append_tail :
    ∀ (s u : List Bool),
      u ∈ ([[false], [false, true], [false, true, false], [false, true, true],
        [false, true, true, false]] : List (List Bool)) →
      ¬ (wordHHH <:+: s) → ¬ (wordHHH <:+: s ++ u)
  | [], u, hu, _ => by
    rw [wordHHH_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
  | [a], u, hu, _ => by
    rw [wordHHH_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    cases a <;> rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
  | [a, b], u, hu, _ => by
    rw [wordHHH_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    cases a <;> cases b <;> rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
  | a :: b :: c :: s', u, hu, hs => by
    rw [List.cons_append, List.infix_cons_iff]
    rintro (hpre | hinf)
    · rw [wordHHH_def] at hpre hs
      rcases hpre with ⟨t, ht⟩
      simp only [List.cons_append] at ht
      injection ht with ha ht₁
      injection ht₁ with hb ht₂
      injection ht₂ with hc _
      subst ha hb hc
      exact hs ⟨[], s', by simp⟩
    · refine not_isInfix_wordHHH_append_tail (b :: c :: s') u hu ?_ hinf
      intro hsub
      exact hs (hsub.trans (List.suffix_cons a (b :: c :: s')).isInfix)

private theorem firstAppearsAt_wordHHH_append_iff {y : List Bool} (hy : 1 ≤ y.length) :
    FirstAppearsAt wordHHH (y ++ [true, true, true]) ↔ [false] <:+ y ∧ ¬ (wordHHH <:+: y) := by
  rw [firstAppearsAt_iff]
  constructor
  · rintro ⟨_, hpre⟩
    have hnot_inf : ¬ (wordHHH <:+: y) :=
      hpre y (List.prefix_append y [true, true, true]) (by simp)
    obtain ⟨t, b, hy_eq⟩ := exists_append_singleton_of_ne_nil (List.ne_nil_of_length_pos hy)
    subst hy_eq
    cases b with
    | false =>
      exact ⟨⟨t, rfl⟩, hnot_inf⟩
    | true =>
      exfalso
      refine hpre (t ++ [true, true, true]) ?_ ?_ ?_
      · refine ⟨[true], ?_⟩
        simp [List.append_assoc]
      · intro heq
        have hlen := congrArg List.length heq
        simp at hlen
      · rw [wordHHH_def]
        exact ⟨t, [], by simp⟩
  · rintro ⟨hsuf, hnot_inf⟩
    refine ⟨⟨y, by rw [wordHHH_def]⟩, fun p hp hne hinf ↦ ?_⟩
    rcases hp with ⟨r, hr⟩
    have hlen_lt : p.length < y.length + 3 := by
      have hlen_eq := congrArg List.length hr
      simp at hlen_eq
      have hr_ne : r ≠ [] := fun hnil ↦ hne (by simpa [hnil] using hr)
      have hr_pos : 1 ≤ r.length := List.length_pos_of_ne_nil hr_ne
      omega
    rcases hsuf with ⟨t, rfl⟩
    by_cases hp_le : p.length ≤ t.length + 1
    · have hp_pre : p <+: t ++ [false] := by
        have htake : (p ++ r).take p.length = p := List.take_left
        rw [hr] at htake
        have htake2 : (t ++ [false] ++ [true, true, true]).take p.length =
            (t ++ [false]).take p.length := by
          rw [List.take_append_of_le_length]
          simp only [List.length_append, List.length_cons, List.length_nil]
          exact hp_le
        rw [htake2] at htake
        rw [← htake]
        exact List.take_prefix p.length (t ++ [false])
      exact hnot_inf (hinf.trans hp_pre.isInfix)
    · have hp_cases : p = t ++ [false, true] ∨ p = t ++ [false, true, true] := by
        have htake : (p ++ r).take p.length = p := List.take_left
        rw [hr] at htake
        have hlen_t : p.length = t.length + 2 ∨ p.length = t.length + 3 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen_lt
          omega
        rcases hlen_t with h2 | h3
        · left
          rw [← htake, h2, List.append_assoc]
          have : (t ++ ([false] ++ [true, true, true])).take (t.length + 2) =
              t ++ ([false] ++ [true, true, true]).take 2 := by
            rw [List.take_append]
            simp
          simpa using this
        · right
          rw [← htake, h3, List.append_assoc]
          have : (t ++ ([false] ++ [true, true, true])).take (t.length + 3) =
              t ++ ([false] ++ [true, true, true]).take 3 := by
            rw [List.take_append]
            simp
          simpa using this
      rcases hp_cases with rfl | rfl
      · have hstep : ¬ (wordHHH <:+: t ++ [false, true]) := by
          simpa [List.append_assoc] using
            not_isInfix_wordHHH_append_tail t [false, true] (by simp)
              (fun hsub ↦ hnot_inf (hsub.trans (List.prefix_append t [false]).isInfix))
        exact hstep hinf
      · have hstep : ¬ (wordHHH <:+: t ++ [false, true, true]) := by
          simpa [List.append_assoc] using
            not_isInfix_wordHHH_append_tail t [false, true, true] (by simp)
              (fun hsub ↦ hnot_inf (hsub.trans (List.prefix_append t [false]).isInfix))
        exact hstep hinf

/-- For all `n ≥ 1`, $a_{HHH}(n + 3) = |\mathcal{N}_n|$ via $y \mapsto y HHH$. -/
theorem firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHHH (n + 3) = (avoidHHHSet n).card := by
  rw [firstAppearanceCount_def]
  symm
  refine Finset.card_bij (fun y _ ↦ y ++ [true, true, true]) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ List.append_inj_left' h rfl) (fun x hx ↦ ?_)
  · rcases mem_avoidHHHSet.mp hy with ⟨rfl, hsuf, hinf⟩
    rw [mem_firstAppearanceSet]
    refine ⟨by simp, ?_⟩
    exact (firstAppearsAt_wordHHH_append_iff hn).mpr ⟨hsuf, hinf⟩
  · rcases mem_firstAppearanceSet.mp hx with ⟨hlen, hfirst⟩
    have hsuf : [true, true, true] <:+ x := by
      simpa [wordHHH_def] using hfirst.isSuffix
    rcases hsuf with ⟨y, rfl⟩
    have hylen : y.length = n := by
      simp at hlen
      omega
    rcases (firstAppearsAt_wordHHH_append_iff (by omega)).mp hfirst with ⟨hy_suf, hy_inf⟩
    exact ⟨y, mem_avoidHHHSet.mpr ⟨hylen, hy_suf, hy_inf⟩, rfl⟩

/-- Subset of $\mathcal{N}_n$ consisting of sequences ending in `TT`. -/
def avoidHHHSetTT (n : ℕ) : Finset (List Bool) :=
  (avoidHHHSet n).filter fun s ↦ [false, false] <:+ s

/-- Subset of $\mathcal{N}_n$ consisting of sequences ending in `THT`. -/
def avoidHHHSetTHT (n : ℕ) : Finset (List Bool) :=
  (avoidHHHSet n).filter fun s ↦ [false, true, false] <:+ s

/-- Subset of $\mathcal{N}_n$ consisting of sequences ending in `HHT` (hence `THHT`). -/
def avoidHHHSetHHT (n : ℕ) : Finset (List Bool) :=
  (avoidHHHSet n).filter fun s ↦ [true, true, false] <:+ s

private theorem avoidHHHSet_decompose_card {n : ℕ} (hn : 3 ≤ n) :
    (avoidHHHSet n).card =
      (avoidHHHSetTT n).card + (avoidHHHSetTHT n).card + (avoidHHHSetHHT n).card := by
  have hunion : avoidHHHSet n = avoidHHHSetTT n ∪ avoidHHHSetTHT n ∪ avoidHHHSetHHT n := by
    ext s
    simp only [avoidHHHSetTT, avoidHHHSetTHT, avoidHHHSetHHT, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · intro hs
      rcases mem_avoidHHHSet.mp hs with ⟨hlen, ⟨t, rfl⟩, _⟩
      have htlen : 2 ≤ t.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      obtain ⟨t₁, b₂, ht_eq⟩ := exists_append_singleton_of_ne_nil
        (List.ne_nil_of_length_pos (l := t) (by omega))
      subst ht_eq
      have ht₁len : 1 ≤ t₁.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at htlen
        omega
      obtain ⟨t₀, b₁, ht₁_eq⟩ := exists_append_singleton_of_ne_nil
        (List.ne_nil_of_length_pos (l := t₁) ht₁len)
      subst ht₁_eq
      cases b₁ <;> cases b₂
      · left; left
        exact ⟨hs, ⟨t₀ ++ [false], by simp [List.append_assoc]⟩⟩
      · left; right
        exact ⟨hs, ⟨t₀, by simp [List.append_assoc]⟩⟩
      · left; left
        exact ⟨hs, ⟨t₀ ++ [true], by simp [List.append_assoc]⟩⟩
      · right
        exact ⟨hs, ⟨t₀, by simp [List.append_assoc]⟩⟩
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
  have hdisj1 : Disjoint (avoidHHHSetTT n) (avoidHHHSetTHT n) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [avoidHHHSetTT, avoidHHHSetTHT, Finset.mem_filter] at hs1 hs2
    rcases hs1.2 with ⟨t₁, rfl⟩
    rcases hs2.2 with ⟨t₂, ht₂⟩
    have hrev := congrArg List.reverse ht₂
    simp at hrev
  have hdisj2 : Disjoint (avoidHHHSetTT n ∪ avoidHHHSetTHT n) (avoidHHHSetHHT n) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [avoidHHHSetTT, avoidHHHSetTHT, avoidHHHSetHHT, Finset.mem_union,
      Finset.mem_filter] at hs1 hs2
    rcases hs2.2 with ⟨t₂, rfl⟩
    rcases hs1 with ⟨_, ⟨t₁, ht₁⟩⟩ | ⟨_, ⟨t₁, ht₁⟩⟩
    · have hrev := congrArg List.reverse ht₁
      simp at hrev
    · have hrev := congrArg List.reverse ht₁
      simp at hrev
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]

private theorem avoidHHHSetTT_card (n : ℕ) :
    (avoidHHHSetTT (n + 3)).card = (avoidHHHSet (n + 2)).card := by
  symm
  refine Finset.card_bij (fun y _ ↦ y ++ [false]) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ List.append_inj_left' h rfl) (fun s hs ↦ ?_)
  · rcases mem_avoidHHHSet.mp hy with ⟨hylen, ⟨t, rfl⟩, hinf⟩
    simp only [avoidHHHSetTT, Finset.mem_filter, mem_avoidHHHSet]
    refine ⟨⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hylen ⊢; omega,
      ⟨t ++ [false], by simp [List.append_assoc]⟩, ?_⟩, ⟨t, by simp [List.append_assoc]⟩⟩
    exact not_isInfix_wordHHH_append_tail (t ++ [false]) [false] (by simp) hinf
  · simp only [avoidHHHSetTT, Finset.mem_filter, mem_avoidHHHSet] at hs
    rcases hs with ⟨⟨hlen, _, hinf⟩, ⟨t, rfl⟩⟩
    refine ⟨t ++ [false], mem_avoidHHHSet.mpr ⟨?_, ⟨t, rfl⟩, ?_⟩, by simp [List.append_assoc]⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
    · intro hsub
      exact hinf (hsub.trans ⟨[], [false], by simp [List.append_assoc]⟩)

private theorem avoidHHHSetTHT_card (n : ℕ) :
    (avoidHHHSetTHT (n + 3)).card = (avoidHHHSet (n + 1)).card := by
  symm
  refine Finset.card_bij (fun y _ ↦ y ++ [true, false]) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ List.append_inj_left' h rfl) (fun s hs ↦ ?_)
  · rcases mem_avoidHHHSet.mp hy with ⟨hylen, ⟨t, rfl⟩, hinf⟩
    simp only [avoidHHHSetTHT, Finset.mem_filter, mem_avoidHHHSet]
    refine ⟨⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hylen ⊢; omega,
      ⟨t ++ [false, true], by simp [List.append_assoc]⟩, ?_⟩, ⟨t, by simp [List.append_assoc]⟩⟩
    simpa [List.append_assoc] using
      not_isInfix_wordHHH_append_tail t [false, true, false] (by simp)
        (fun hsub ↦ hinf (hsub.trans (List.prefix_append t [false]).isInfix))
  · simp only [avoidHHHSetTHT, Finset.mem_filter, mem_avoidHHHSet] at hs
    rcases hs with ⟨⟨hlen, _, hinf⟩, ⟨t, rfl⟩⟩
    refine ⟨t ++ [false], mem_avoidHHHSet.mpr ⟨?_, ⟨t, rfl⟩, ?_⟩, by simp [List.append_assoc]⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
    · intro hsub
      exact hinf (hsub.trans ⟨[], [true, false], by simp [List.append_assoc]⟩)

private theorem avoidHHHSetHHT_card {n : ℕ} (hn : 1 ≤ n) :
    (avoidHHHSetHHT (n + 3)).card = (avoidHHHSet n).card := by
  symm
  refine Finset.card_bij (fun y _ ↦ y ++ [true, true, false]) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ List.append_inj_left' h rfl) (fun s hs ↦ ?_)
  · rcases mem_avoidHHHSet.mp hy with ⟨hylen, ⟨t, rfl⟩, hinf⟩
    simp only [avoidHHHSetHHT, Finset.mem_filter, mem_avoidHHHSet]
    refine ⟨⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hylen ⊢; omega,
      ⟨t ++ [false, true, true], by simp [List.append_assoc]⟩, ?_⟩,
      ⟨t ++ [false], by simp [List.append_assoc]⟩⟩
    simpa [List.append_assoc] using
      not_isInfix_wordHHH_append_tail t [false, true, true, false] (by simp)
        (fun hsub ↦ hinf (hsub.trans (List.prefix_append t [false]).isInfix))
  · simp only [avoidHHHSetHHT, Finset.mem_filter, mem_avoidHHHSet] at hs
    rcases hs with ⟨⟨hlen, _, hinf⟩, ⟨t, rfl⟩⟩
    have ht_pos : 1 ≤ t.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    obtain ⟨t₀, b, ht_eq⟩ := exists_append_singleton_of_ne_nil
      (List.ne_nil_of_length_pos (l := t) ht_pos)
    subst ht_eq
    cases b with
    | false =>
      refine ⟨t₀ ++ [false], mem_avoidHHHSet.mpr ⟨?_, ⟨t₀, rfl⟩, ?_⟩, by simp [List.append_assoc]⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · intro hsub
        exact hinf (hsub.trans ⟨[], [true, true, false], by simp [List.append_assoc]⟩)
    | true =>
      exfalso
      refine hinf ?_
      rw [wordHHH_def]
      exact ⟨t₀, [false], by simp [List.append_assoc]⟩

/-- For all `n ≥ 1`,
$|\mathcal{N}_{n+3}| = |\mathcal{N}_{n+2}| + |\mathcal{N}_{n+1}| + |\mathcal{N}_n|$. -/
theorem avoidHHHSet_add_three_card {n : ℕ} (hn : 1 ≤ n) :
    (avoidHHHSet (n + 3)).card =
      (avoidHHHSet (n + 2)).card + (avoidHHHSet (n + 1)).card + (avoidHHHSet n).card := by
  rw [avoidHHHSet_decompose_card (by omega), avoidHHHSetTT_card,
    avoidHHHSetTHT_card, avoidHHHSetHHT_card hn]

private theorem avoidHHHSet_one_card : (avoidHHHSet 1).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨[false], ?_⟩
  ext s
  simp only [mem_avoidHHHSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, ⟨t, rfl⟩, _⟩
    simp only [List.length_append, List.length_singleton, Nat.add_eq_right] at hlen
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero hlen
    subst ht0
    rfl
  · rintro rfl
    refine ⟨rfl, ⟨[], rfl⟩, ?_⟩
    rw [wordHHH_def]
    decide

private theorem avoidHHHSet_two_card : (avoidHHHSet 2).card = 2 := by
  have heq : avoidHHHSet 2 = {[false, false], [true, false]} := by
    ext s
    simp only [mem_avoidHHHSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, ⟨t, rfl⟩, _⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      obtain ⟨t₀, b, ht_eq⟩ := exists_append_singleton_of_ne_nil
        (List.ne_nil_of_length_pos (l := t) (by omega))
      subst ht_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have ht₀ : t₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht₀
      cases b <;> simp
    · rintro (rfl | rfl)
      · refine ⟨rfl, ⟨[false], rfl⟩, ?_⟩
        rw [wordHHH_def]
        decide
      · refine ⟨rfl, ⟨[true], rfl⟩, ?_⟩
        rw [wordHHH_def]
        decide
  rw [heq]
  decide

private theorem avoidHHHSet_three_card : (avoidHHHSet 3).card = 4 := by
  have heq : avoidHHHSet 3 =
      {[false, false, false], [true, false, false], [false, true, false], [true, true, false]} := by
    ext s
    simp only [mem_avoidHHHSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, ⟨t, rfl⟩, _⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      obtain ⟨t₁, b₂, ht_eq⟩ := exists_append_singleton_of_ne_nil
        (List.ne_nil_of_length_pos (l := t) (by omega))
      subst ht_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      obtain ⟨t₀, b₁, ht₁_eq⟩ := exists_append_singleton_of_ne_nil
        (List.ne_nil_of_length_pos (l := t₁) (by omega))
      subst ht₁_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have ht₀ : t₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht₀
      cases b₁ <;> cases b₂ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨rfl, ⟨[false, false], rfl⟩, by rw [wordHHH_def]; decide⟩
      · refine ⟨rfl, ⟨[true, false], rfl⟩, by rw [wordHHH_def]; decide⟩
      · refine ⟨rfl, ⟨[false, true], rfl⟩, by rw [wordHHH_def]; decide⟩
      · refine ⟨rfl, ⟨[true, true], rfl⟩, by rw [wordHHH_def]; decide⟩
  rw [heq]
  decide

/-- **Theorem 3.1 (I)**: For all $n \ge 1$,
$a_{HHH}(n + 3) = a_{HHH}(n + 2) + a_{HHH}(n + 1) + a_{HHH}(n)$. -/
theorem firstAppearanceCount_HHH_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHHH (n + 3) =
      firstAppearanceCount wordHHH (n + 2) +
        firstAppearanceCount wordHHH (n + 1) +
        firstAppearanceCount wordHHH n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
      avoidHHHSet_one_card, firstAppearanceCount_HHH_three, firstAppearanceCount_HHH_two,
      firstAppearanceCount_HHH_one]
  · have hn2' : 2 ≤ n := by omega
    rcases eq_or_lt_of_le hn2' with rfl | hn3
    · have h4 : firstAppearanceCount wordHHH 4 = 1 := by
        rw [firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega), avoidHHHSet_one_card]
      rw [firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
        avoidHHHSet_two_card, h4, firstAppearanceCount_HHH_three, firstAppearanceCount_HHH_two]
    · have hn3' : 3 ≤ n := by omega
      rcases eq_or_lt_of_le hn3' with rfl | hn4
      · have h4 : firstAppearanceCount wordHHH 4 = 1 := by
          rw [firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
            avoidHHHSet_one_card]
        have h5 : firstAppearanceCount wordHHH 5 = 2 := by
          rw [firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
            avoidHHHSet_two_card]
        rw [firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
          avoidHHHSet_three_card, h5, h4, firstAppearanceCount_HHH_three]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
        have hk : 1 ≤ 1 + k := by omega
        have hstep := avoidHHHSet_add_three_card hk
        have e3 : 4 + k + 3 = (4 + k) + 3 := by omega
        have e2 : 4 + k + 2 = (3 + k) + 3 := by omega
        have e1 : 4 + k + 1 = (2 + k) + 3 := by omega
        have e0 : 4 + k = (1 + k) + 3 := by omega
        conv_lhs =>
          rw [e3, firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega)]
        conv_rhs =>
          rw [e2, e1, e0,
            firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
            firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet (by omega),
            firstAppearanceCount_HHH_add_three_eq_card_avoidHHHSet hk]
        have c3 : (avoidHHHSet (4 + k)).card = (avoidHHHSet (1 + k + 3)).card :=
          congrArg (fun m ↦ (avoidHHHSet m).card) (by omega)
        have c2 : (avoidHHHSet (3 + k)).card = (avoidHHHSet (1 + k + 2)).card :=
          congrArg (fun m ↦ (avoidHHHSet m).card) (by omega)
        have c1 : (avoidHHHSet (2 + k)).card = (avoidHHHSet (1 + k + 1)).card :=
          congrArg (fun m ↦ (avoidHHHSet m).card) (by omega)
        rw [c3, c2, c1]
        exact hstep

/-! ### Part (II): Recurrences for `W = HTT` and `W = HHT` -/

/-- The set $\mathcal{L}_m = \{b :: x \mid b \in \{H, T\},\; x \in \mathcal{M}_W(m - 1)\}$ of
sequences obtained by prepending one coin flip to elements of $\mathcal{M}_W(m - 1)$. -/
def prependSet (W : List Bool) (m : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset Bool) ×ˢ firstAppearanceSet W (m - 1)).image fun p ↦ p.1 :: p.2

theorem prependSet_def (W : List Bool) (m : ℕ) :
    prependSet W m =
      ((Finset.univ : Finset Bool) ×ˢ firstAppearanceSet W (m - 1)).image fun p ↦ p.1 :: p.2 := by
  rfl

@[simp]
theorem mem_prependSet {W : List Bool} {m : ℕ} {s : List Bool} :
    s ∈ prependSet W m ↔ ∃ b : Bool, ∃ x ∈ firstAppearanceSet W (m - 1), b :: x = s := by
  rw [prependSet_def]
  simp

/-- Cardinality $|\mathcal{L}_m| = 2 a_W(m - 1)$. -/
theorem prependSet_card (W : List Bool) (m : ℕ) :
    (prependSet W m).card = 2 * firstAppearanceCount W (m - 1) := by
  rw [prependSet_def, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ,
    Fintype.card_bool, firstAppearanceCount_def]
  intro p₁ p₂ h
  injection h with h1 h2
  exact Prod.ext h1 h2

/-- For $m \ge 4$ and $|W| = 3$, $\mathcal{M}_W(m) \subseteq \mathcal{L}_m$. -/
theorem firstAppearanceSet_subset_prependSet {W : List Bool} (hW : W.length = 3)
    {m : ℕ} (hm : 4 ≤ m) :
    firstAppearanceSet W m ⊆ prependSet W m := by
  intro s hs
  rcases mem_firstAppearanceSet.mp hs with ⟨hlen, hfirst⟩
  cases s with
  | nil =>
    simp at hlen
    omega
  | cons b x =>
    rw [mem_prependSet]
    refine ⟨b, x, mem_firstAppearanceSet.mpr ⟨?_, ?_⟩, rfl⟩
    · simp at hlen
      omega
    · have hWne : W ≠ [] := by
        intro hnil
        simp [hnil] at hW
      refine (firstAppearsAt_cons_of_not_isPrefix hWne ?_).mp hfirst
      intro hpre
      refine hfirst.not_isInfix_properPrefix hpre ?_ (List.infix_refl W)
      intro heq
      have hlen_eq := congrArg List.length heq
      omega

/-- The set $\mathcal{N}_m = \mathcal{L}_m \setminus \mathcal{M}_W(m)$ of sequences in
$\mathcal{L}_m$ that already exhibit an earlier occurrence of `W`. -/
def earlyPrefixSet (W : List Bool) (m : ℕ) : Finset (List Bool) :=
  prependSet W m \ firstAppearanceSet W m

theorem earlyPrefixSet_def (W : List Bool) (m : ℕ) :
    earlyPrefixSet W m = prependSet W m \ firstAppearanceSet W m := by
  rfl

/-- Partition identity $2 a_W(m - 1) = a_W(m) + |\mathcal{N}_m|$ for $m \ge 4$ and $|W| = 3$. -/
theorem two_mul_firstAppearanceCount_eq_add_earlyPrefixSet_card {W : List Bool} (hW : W.length = 3)
    {m : ℕ} (hm : 4 ≤ m) :
    2 * firstAppearanceCount W (m - 1) =
      firstAppearanceCount W m + (earlyPrefixSet W m).card := by
  rw [← prependSet_card, earlyPrefixSet_def, firstAppearanceCount_def, Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card (firstAppearanceSet_subset_prependSet hW hm)).symm

private theorem mem_earlyPrefixSet_iff_prefix {W : List Bool} (hW : W.length = 3)
    {m : ℕ} (hm : 4 ≤ m) {s : List Bool} :
    s ∈ earlyPrefixSet W m ↔
      ∃ y : List Bool, y.length = m - 3 ∧ s = W ++ y ∧ FirstAppearsAt W (W.tail ++ y) := by
  rw [earlyPrefixSet_def, Finset.mem_sdiff, mem_prependSet, mem_firstAppearanceSet]
  have hWne : W ≠ [] := by
    intro hnil
    simp [hnil] at hW
  constructor
  · rintro ⟨⟨b, x, hx, rfl⟩, hnot⟩
    rcases mem_firstAppearanceSet.mp hx with ⟨hxlen, hxfirst⟩
    have hpre : W <+: b :: x := by
      by_contra hnopre
      refine hnot ⟨?_, (firstAppearsAt_cons_of_not_isPrefix hWne hnopre).mpr hxfirst⟩
      simp [hxlen]
      omega
    rcases hpre with ⟨y, hy⟩
    have hylen : y.length = m - 3 := by
      have hlen_eq := congrArg List.length hy
      simp [hxlen, hW] at hlen_eq
      omega
    have htail : x = W.tail ++ y := by
      cases hWeq : W with
      | nil => exact False.elim (hWne hWeq)
      | cons w₀ ws =>
        rw [hWeq, List.cons_append] at hy
        injection hy with _ hrest
        simpa [hWeq] using hrest.symm
    refine ⟨y, hylen, hy.symm, ?_⟩
    rwa [← htail]
  · rintro ⟨y, hylen, rfl, htail_first⟩
    cases hWeq : W with
    | nil => exact False.elim (hWne hWeq)
    | cons w₀ ws =>
      have hws_len : ws.length = 2 := by
        simp [hWeq] at hW
        omega
      refine ⟨⟨w₀, ws ++ y, mem_firstAppearanceSet.mpr ⟨by simp [hws_len, hylen]; omega, ?_⟩,
        by simp⟩, ?_⟩
      · simpa [hWeq] using htail_first
      · rintro ⟨_, hfirst⟩
        refine hfirst.not_isInfix_properPrefix ⟨y, rfl⟩ ?_ (List.infix_refl (w₀ :: ws))
        intro heq
        have hlen_eq := congrArg List.length heq
        simp [hws_len, hylen] at hlen_eq
        omega

private theorem firstAppearsAt_tail_append_of_no_overlap
    {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT)
    {y : List Bool} (hy : FirstAppearsAt W y) :
    FirstAppearsAt W (W.tail ++ y) := by
  have hy_len : 3 ≤ y.length := by
    have hle := hy.length_le
    rcases hW with rfl | rfl <;> simp at hle <;> omega
  have hwt_len : W.tail.length = 2 := by
    rcases hW with rfl | rfl
    · rw [wordHTT_def]; rfl
    · rw [wordHHT_def]; rfl
  rw [firstAppearsAt_iff]
  refine ⟨hy.isSuffix.trans (List.suffix_append W.tail y), fun p hp hne hinf ↦ ?_⟩
  rcases hp with ⟨r, hr⟩
  have hr_ne : r ≠ [] := fun hnil ↦ hne (by simpa [hnil] using hr)
  have hr_pos : 1 ≤ r.length := List.length_pos_of_ne_nil hr_ne
  by_cases hp_le : p.length ≤ 2
  · have hinf_len : 3 ≤ p.length := by
      have hle := hinf.length_le
      rcases hW with rfl | rfl <;> simp at hle <;> omega
    omega
  · have hq_exists : ∃ q : List Bool, q <+: y ∧ q ≠ y ∧ p = W.tail ++ q := by
      have htake : (p ++ r).take p.length = p := List.take_left
      rw [hr, List.take_append] at htake
      have hsub_eq : p.length - W.tail.length = p.length - 2 := by rw [hwt_len]
      have htake_wt : W.tail.take p.length = W.tail :=
        List.take_of_length_le (by omega)
      rw [htake_wt, hsub_eq] at htake
      refine ⟨y.take (p.length - 2), List.take_prefix _ y, fun heq ↦ ?_, htake.symm⟩
      have hlen_eq := congrArg List.length heq
      rw [List.length_take] at hlen_eq
      have hlen_hr := congrArg List.length hr
      simp [hwt_len] at hlen_hr
      omega
    rcases hq_exists with ⟨q, hq_pre, hq_ne, rfl⟩
    have hnot_q : ¬ (W <:+: q) := hy.not_isInfix_properPrefix hq_pre hq_ne
    have hq_pos : 1 ≤ q.length := by
      simp only [List.length_append, hwt_len] at hp_le
      omega
    cases hq_eq : q with
    | nil =>
      simp [hq_eq] at hq_pos
    | cons c q' =>
      subst hq_eq
      rcases hW with rfl | rfl
      · rw [wordHTT_def] at hinf hnot_q
        simp only [List.tail_cons, List.cons_append, List.nil_append] at hinf
        rw [List.infix_cons_iff] at hinf
        rcases hinf with ⟨t, ht⟩ | hinf2
        · simp only [List.cons_append] at ht
          injection ht with hfalse _
          simp at hfalse
        · rw [List.infix_cons_iff] at hinf2
          rcases hinf2 with ⟨t, ht⟩ | hinf3
          · simp only [List.cons_append] at ht
            injection ht with hfalse _
            simp at hfalse
          · exact hnot_q hinf3
      · rw [wordHHT_def] at hinf hnot_q
        simp only [List.tail_cons, List.cons_append, List.nil_append] at hinf
        rw [List.infix_cons_iff] at hinf
        rcases hinf with ⟨t, ht⟩ | hinf2
        · simp only [List.cons_append] at ht
          injection ht with _ ht₁
          injection ht₁ with hfalse _
          simp at hfalse
        · rw [List.infix_cons_iff] at hinf2
          rcases hinf2 with ⟨t, ht⟩ | hinf3
          · simp only [List.cons_append] at ht
            injection ht with hfalse _
            simp at hfalse
          · exact hnot_q hinf3

private theorem firstAppearsAt_of_tail_append_no_overlap
    {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT)
    {y : List Bool} (hy : FirstAppearsAt W (W.tail ++ y)) :
    FirstAppearsAt W y := by
  have hwt_len : W.tail.length = 2 := by
    rcases hW with rfl | rfl
    · rw [wordHTT_def]; rfl
    · rw [wordHHT_def]; rfl
  have hW_len : W.length = 3 := by
    rcases hW with rfl | rfl
    · exact length_wordHTT
    · exact length_wordHHT
  have hy_len3 : 3 ≤ y.length := by
    have hlen_ge : 3 ≤ (W.tail ++ y).length := by
      have hle := hy.length_le
      omega
    simp only [List.length_append, hwt_len] at hlen_ge
    by_cases h1 : y.length = 1
    · exfalso
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h1
      have hsuf := hy.isSuffix
      rcases hW with rfl | rfl
      · rw [wordHTT_def] at hsuf
        rcases hsuf with ⟨u, hu⟩
        have hrev := congrArg List.reverse hu
        simp at hrev
      · rw [wordHHT_def] at hsuf
        rcases hsuf with ⟨u, hu⟩
        have hrev := congrArg List.reverse hu
        simp at hrev
    · by_cases h2 : y.length = 2
      · exfalso
        obtain ⟨c₁, c₂, rfl⟩ := List.length_eq_two.mp h2
        have hsuf := hy.isSuffix
        rcases hW with rfl | rfl
        · rw [wordHTT_def] at hsuf
          rcases hsuf with ⟨u, hu⟩
          have hrev := congrArg List.reverse hu
          simp at hrev
        · rw [wordHHT_def] at hsuf
          rcases hsuf with ⟨u, hu⟩
          have hrev := congrArg List.reverse hu
          simp at hrev
      · omega
  rw [firstAppearsAt_iff]
  refine ⟨?_, fun p hp hne hinf ↦ ?_⟩
  · rcases hy.isSuffix with ⟨t, ht⟩
    have hlen_eq := congrArg List.length ht
    simp [hwt_len, hW_len] at hlen_eq
    have ht_ge2 : 2 ≤ t.length := by omega
    have htake2 : (W.tail ++ y).take 2 = W.tail := by
      simp [hwt_len]
    have htake_t : (t ++ W).take 2 = t.take 2 := List.take_append_of_le_length ht_ge2
    rw [← ht, htake_t] at htake2
    have hdrop2 : (W.tail ++ y).drop 2 = y := by
      simp [hwt_len]
    have hdrop_t : (t ++ W).drop 2 = t.drop 2 ++ W := List.drop_append_of_le_length ht_ge2
    rw [← ht, hdrop_t] at hdrop2
    exact ⟨t.drop 2, hdrop2⟩
  · refine hy.not_isInfix_properPrefix ?_ ?_ (hinf.trans (List.suffix_append W.tail p).isInfix)
    · rcases hp with ⟨r, rfl⟩
      exact ⟨r, by simp [List.append_assoc]⟩
    · intro heq
      exact hne (List.append_cancel_left heq)

/-- For $W \in \{HTT, HHT\}$ and $m \ge 4$, $|\mathcal{N}_m| = a_W(m - 3)$. -/
theorem earlyPrefixSet_card_of_no_overlap
    {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT) {m : ℕ} (hm : 4 ≤ m) :
    (earlyPrefixSet W m).card = firstAppearanceCount W (m - 3) := by
  have hWlen : W.length = 3 := by
    rcases hW with rfl | rfl
    · exact length_wordHTT
    · exact length_wordHHT
  rw [firstAppearanceCount_def]
  symm
  refine Finset.card_bij (fun y _ ↦ W ++ y) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ List.append_cancel_left h) (fun s hs ↦ ?_)
  · rcases mem_firstAppearanceSet.mp hy with ⟨hylen, hyfirst⟩
    rw [mem_earlyPrefixSet_iff_prefix hWlen hm]
    exact ⟨y, hylen, rfl, firstAppearsAt_tail_append_of_no_overlap hW hyfirst⟩
  · rcases (mem_earlyPrefixSet_iff_prefix hWlen hm).mp hs with ⟨y, hylen, rfl, htail⟩
    exact ⟨y, mem_firstAppearanceSet.mpr
      ⟨hylen, firstAppearsAt_of_tail_append_no_overlap hW htail⟩, rfl⟩

/-- **Theorem 3.1 (II), additive form**: For $W \in \{HTT, HHT\}$ and $n \ge 1$,
$a_W(n + 3) + a_W(n) = 2 a_W(n + 2)$. -/
theorem firstAppearanceCount_no_overlap_add_three_sum
    {W : List Bool} (hW : W = wordHTT ∨ W = wordHHT) {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount W (n + 3) + firstAppearanceCount W n =
      2 * firstAppearanceCount W (n + 2) := by
  have hWlen : W.length = 3 := by
    rcases hW with rfl | rfl
    · exact length_wordHTT
    · exact length_wordHHT
  have hpart :=
    two_mul_firstAppearanceCount_eq_add_earlyPrefixSet_card hWlen (m := n + 3) (by omega)
  rw [earlyPrefixSet_card_of_no_overlap hW (by omega)] at hpart
  have hm1 : n + 3 - 1 = n + 2 := by omega
  have hm3 : n + 3 - 3 = n := by omega
  rw [hm1, hm3] at hpart
  exact hpart.symm

/-- **Theorem 3.1 (II), `W = HTT`**: For all $n \ge 1$,
$a_{HTT}(n + 3) = 2 a_{HTT}(n + 2) - a_{HTT}(n)$. -/
theorem firstAppearanceCount_HTT_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHTT (n + 3) =
      2 * firstAppearanceCount wordHTT (n + 2) - firstAppearanceCount wordHTT n := by
  have h := firstAppearanceCount_no_overlap_add_three_sum (Or.inl rfl) hn
  omega

/-- **Theorem 3.1 (II), `W = HHT`**: For all $n \ge 1$,
$a_{HHT}(n + 3) = 2 a_{HHT}(n + 2) - a_{HHT}(n)$. -/
theorem firstAppearanceCount_HHT_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHHT (n + 3) =
      2 * firstAppearanceCount wordHHT (n + 2) - firstAppearanceCount wordHHT n := by
  have h := firstAppearanceCount_no_overlap_add_three_sum (Or.inr rfl) hn
  omega

/-! ### Part (III): Recurrence for `W = HTH` -/

/-- The subset $\mathcal{M}_k^H \subseteq \mathcal{M}_W(k)$ of sequences beginning with `H`
(`true`). -/
def firstAppearanceSetHead (W : List Bool) (k : ℕ) : Finset (List Bool) :=
  (firstAppearanceSet W k).filter fun s ↦ [true] <+: s

/-- The subset $\mathcal{M}_k^T \subseteq \mathcal{M}_W(k)$ of sequences beginning with `T`
(`false`). -/
def firstAppearanceSetTail (W : List Bool) (k : ℕ) : Finset (List Bool) :=
  (firstAppearanceSet W k).filter fun s ↦ [false] <+: s

private theorem firstAppearanceCount_eq_head_add_tail (W : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    firstAppearanceCount W k =
      (firstAppearanceSetHead W k).card + (firstAppearanceSetTail W k).card := by
  rw [firstAppearanceCount_def]
  have hunion :
      firstAppearanceSet W k = firstAppearanceSetHead W k ∪ firstAppearanceSetTail W k := by
    ext s
    simp only [firstAppearanceSetHead, firstAppearanceSetTail, Finset.mem_union,
      Finset.mem_filter, mem_firstAppearanceSet]
    constructor
    · rintro ⟨hlen, hfirst⟩
      cases s with
      | nil =>
        simp at hlen
        omega
      | cons b xs =>
        cases b with
        | true => left; exact ⟨⟨hlen, hfirst⟩, ⟨xs, rfl⟩⟩
        | false => right; exact ⟨⟨hlen, hfirst⟩, ⟨xs, rfl⟩⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (firstAppearanceSetHead W k) (firstAppearanceSetTail W k) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [firstAppearanceSetHead, firstAppearanceSetTail, Finset.mem_filter] at hs1 hs2
    rcases hs1.2 with ⟨t₁, rfl⟩
    rcases hs2.2 with ⟨t₂, ht₂⟩
    simp at ht₂
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem firstAppearanceSetTail_HTH_card {m : ℕ} (hm : 4 ≤ m) :
    (firstAppearanceSetTail wordHTH (m - 2)).card = firstAppearanceCount wordHTH (m - 3) := by
  rw [firstAppearanceCount_def]
  symm
  refine Finset.card_bij (fun y _ ↦ false :: y) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ (List.cons.inj h).2) (fun s hs ↦ ?_)
  · rcases mem_firstAppearanceSet.mp hy with ⟨hylen, hyfirst⟩
    simp only [firstAppearanceSetTail, Finset.mem_filter, mem_firstAppearanceSet]
    refine ⟨⟨by simp [hylen]; omega, ?_⟩, ⟨y, rfl⟩⟩
    refine (firstAppearsAt_cons_of_not_isPrefix wordHTH_ne_nil ?_).mpr hyfirst
    rw [wordHTH_def]
    intro hpre
    rcases hpre with ⟨t, ht⟩
    simp only [List.cons_append] at ht
    injection ht with hfalse _
    simp at hfalse
  · simp only [firstAppearanceSetTail, Finset.mem_filter, mem_firstAppearanceSet] at hs
    rcases hs with ⟨⟨hlen, hfirst⟩, ⟨y, rfl⟩⟩
    have hnot_pre : ¬ (wordHTH <+: false :: y) := by
      rw [wordHTH_def]
      intro hpre
      rcases hpre with ⟨t, ht⟩
      simp only [List.cons_append] at ht
      injection ht with hfalse _
      simp at hfalse
    refine ⟨y, mem_firstAppearanceSet.mpr ⟨by simp at hlen; omega, ?_⟩, rfl⟩
    exact (firstAppearsAt_cons_of_not_isPrefix wordHTH_ne_nil hnot_pre).mp hfirst

private theorem earlyPrefixSet_HTH_card {m : ℕ} (hm : 4 ≤ m) :
    (earlyPrefixSet wordHTH m).card = (firstAppearanceSetHead wordHTH (m - 2)).card := by
  symm
  refine Finset.card_bij (fun z _ ↦ [true, false] ++ z) (fun z hz ↦ ?_)
    (fun z₁ _ z₂ _ h ↦ List.append_cancel_left h) (fun s hs ↦ ?_)
  · simp only [firstAppearanceSetHead, Finset.mem_filter, mem_firstAppearanceSet] at hz
    rcases hz with ⟨⟨hzlen, hzfirst⟩, ⟨y, rfl⟩⟩
    rw [mem_earlyPrefixSet_iff_prefix length_wordHTH hm]
    refine ⟨y, by simp at hzlen; omega, by rw [wordHTH_def]; simp, ?_⟩
    rw [wordHTH_def] at hzfirst ⊢
    simp only [List.tail_cons, List.cons_append, List.nil_append]
    refine (firstAppearsAt_cons_of_not_isPrefix (by decide) ?_).mpr hzfirst
    intro hpre
    rcases hpre with ⟨t, ht⟩
    simp only [List.cons_append] at ht
    injection ht with hfalse _
    simp at hfalse
  · rcases (mem_earlyPrefixSet_iff_prefix length_wordHTH hm).mp hs with ⟨y, hylen, rfl, htail⟩
    rw [wordHTH_def] at htail
    simp only [List.tail_cons, List.cons_append, List.nil_append] at htail
    have hnot_pre : ¬ ([true, false, true] <+: false :: true :: y) := by
      intro hpre
      rcases hpre with ⟨t, ht⟩
      simp only [List.cons_append] at ht
      injection ht with hfalse _
      simp at hfalse
    have hzfirst : FirstAppearsAt wordHTH (true :: y) := by
      rw [wordHTH_def]
      exact (firstAppearsAt_cons_of_not_isPrefix (by decide) hnot_pre).mp htail
    refine ⟨true :: y, ?_, by rw [wordHTH_def]; simp⟩
    simp only [firstAppearanceSetHead, Finset.mem_filter, mem_firstAppearanceSet]
    exact ⟨⟨by simp [hylen]; omega, hzfirst⟩, ⟨y, rfl⟩⟩

private theorem firstAppearanceCount_HTH_le_succ (k : ℕ) :
    firstAppearanceCount wordHTH k ≤ firstAppearanceCount wordHTH (k + 1) := by
  rw [firstAppearanceCount_def, firstAppearanceCount_def]
  refine Finset.card_le_card_of_injOn (fun y ↦ false :: y) (fun y hy ↦ ?_)
    (fun y₁ _ y₂ _ h ↦ (List.cons.inj h).2)
  rcases mem_firstAppearanceSet.mp hy with ⟨hylen, hyfirst⟩
  refine mem_firstAppearanceSet.mpr ⟨by simp [hylen], ?_⟩
  refine (firstAppearsAt_cons_of_not_isPrefix wordHTH_ne_nil ?_).mpr hyfirst
  rw [wordHTH_def]
  intro hpre
  rcases hpre with ⟨t, ht⟩
  simp only [List.cons_append] at ht
  injection ht with hfalse _
  simp at hfalse

/-- **Theorem 3.1 (III), additive form**: For all $n \ge 1$,
$a_{HTH}(n + 3) + a_{HTH}(n + 1) = 2 a_{HTH}(n + 2) + a_{HTH}(n)$. -/
theorem firstAppearanceCount_HTH_add_three_sum {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHTH (n + 3) + firstAppearanceCount wordHTH (n + 1) =
      2 * firstAppearanceCount wordHTH (n + 2) + firstAppearanceCount wordHTH n := by
  have hm : 4 ≤ n + 3 := by omega
  have hpart := two_mul_firstAppearanceCount_eq_add_earlyPrefixSet_card length_wordHTH hm
  rw [earlyPrefixSet_HTH_card hm] at hpart
  have hsplit := firstAppearanceCount_eq_head_add_tail wordHTH (k := n + 3 - 2) (by omega)
  rw [firstAppearanceSetTail_HTH_card hm] at hsplit
  have hm1 : n + 3 - 1 = n + 2 := by omega
  have hm2 : n + 3 - 2 = n + 1 := by omega
  have hm3 : n + 3 - 3 = n := by omega
  rw [hm1, hm2] at hpart
  rw [hm2, hm3] at hsplit
  omega

/-- **Theorem 3.1 (III), `W = HTH`**: For all $n \ge 1$,
$a_{HTH}(n + 3) = 2 a_{HTH}(n + 2) - a_{HTH}(n + 1) + a_{HTH}(n)$. -/
theorem firstAppearanceCount_HTH_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHTH (n + 3) =
      2 * firstAppearanceCount wordHTH (n + 2) -
        firstAppearanceCount wordHTH (n + 1) +
        firstAppearanceCount wordHTH n := by
  have h := firstAppearanceCount_HTH_add_three_sum hn
  have hle : firstAppearanceCount wordHTH (n + 1) ≤ firstAppearanceCount wordHTH (n + 2) := by
    simpa [Nat.add_assoc] using firstAppearanceCount_HTH_le_succ (n + 1)
  omega

/-! ### Bit-complement dual recurrences for `TTT`, `THH`, `TTH`, and `THT` -/

@[simp]
theorem firstAppearanceCount_TTT_eq_HHH (n : ℕ) :
    firstAppearanceCount wordTTT n = firstAppearanceCount wordHHH n := by
  rw [wordTTT_eq_map_not, firstAppearanceCount_compl]

@[simp]
theorem firstAppearanceCount_THH_eq_HTT (n : ℕ) :
    firstAppearanceCount wordTHH n = firstAppearanceCount wordHTT n := by
  rw [wordTHH_eq_map_not, firstAppearanceCount_compl]

@[simp]
theorem firstAppearanceCount_TTH_eq_HHT (n : ℕ) :
    firstAppearanceCount wordTTH n = firstAppearanceCount wordHHT n := by
  rw [wordTTH_eq_map_not, firstAppearanceCount_compl]

@[simp]
theorem firstAppearanceCount_THT_eq_HTH (n : ℕ) :
    firstAppearanceCount wordTHT n = firstAppearanceCount wordHTH n := by
  rw [wordTHT_eq_map_not, firstAppearanceCount_compl]

/-- Initial values $a_W(1) = a_W(2) = 0$ and $a_W(3) = 1$ for $W \in \{TTT, THH, TTH, THT\}$. -/
theorem firstAppearanceCount_threeLetter_dual_init {W : List Bool}
    (hW : W ∈ ({wordTTT, wordTHH, wordTTH, wordTHT} : Finset (List Bool))) :
    firstAppearanceCount W 1 = 0 ∧
      firstAppearanceCount W 2 = 0 ∧
      firstAppearanceCount W 3 = 1 := by
  have hlen : W.length = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> simp
  exact ⟨firstAppearanceCount_threeLetter_one hlen,
    firstAppearanceCount_threeLetter_two hlen,
    firstAppearanceCount_threeLetter_three hlen⟩

/-- Dual recurrence for `W = TTT`: $a_{TTT}(n + 3) = a_{TTT}(n + 2) + a_{TTT}(n + 1) + a_{TTT}(n)$
for all $n \ge 1$. -/
theorem firstAppearanceCount_TTT_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTTT (n + 3) =
      firstAppearanceCount wordTTT (n + 2) +
        firstAppearanceCount wordTTT (n + 1) +
        firstAppearanceCount wordTTT n := by
  simp only [firstAppearanceCount_TTT_eq_HHH]
  exact firstAppearanceCount_HHH_add_three hn

/-- Dual recurrence for `W = THH`: $a_{THH}(n + 3) = 2 a_{THH}(n + 2) - a_{THH}(n)$ for all
$n \ge 1$. -/
theorem firstAppearanceCount_THH_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTHH (n + 3) =
      2 * firstAppearanceCount wordTHH (n + 2) - firstAppearanceCount wordTHH n := by
  simp only [firstAppearanceCount_THH_eq_HTT]
  exact firstAppearanceCount_HTT_add_three hn

/-- Dual recurrence for `W = TTH`: $a_{TTH}(n + 3) = 2 a_{TTH}(n + 2) - a_{TTH}(n)$ for all
$n \ge 1$. -/
theorem firstAppearanceCount_TTH_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTTH (n + 3) =
      2 * firstAppearanceCount wordTTH (n + 2) - firstAppearanceCount wordTTH n := by
  simp only [firstAppearanceCount_TTH_eq_HHT]
  exact firstAppearanceCount_HHT_add_three hn

/-- Dual recurrence for `W = THT`:
$a_{THT}(n + 3) = 2 a_{THT}(n + 2) - a_{THT}(n + 1) + a_{THT}(n)$ for all $n \ge 1$. -/
theorem firstAppearanceCount_THT_add_three {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTHT (n + 3) =
      2 * firstAppearanceCount wordTHT (n + 2) -
        firstAppearanceCount wordTHT (n + 1) +
        firstAppearanceCount wordTHT n := by
  simp only [firstAppearanceCount_THT_eq_HTH]
  exact firstAppearanceCount_HTH_add_three hn

/-! ### Tables of first 15 values for $1 \le n \le 15$ -/

/-- First 15 counts $a_{HHH}(n)$ for $1 \le n \le 15$ (Tribonacci sequence). -/
theorem firstAppearanceCount_HHH_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordHHH) =
      [0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504, 927] := by
  have h1 : firstAppearanceCount wordHHH 1 = 0 := firstAppearanceCount_HHH_one
  have h2 : firstAppearanceCount wordHHH 2 = 0 := firstAppearanceCount_HHH_two
  have h3 : firstAppearanceCount wordHHH 3 = 1 := firstAppearanceCount_HHH_three
  have h4 : firstAppearanceCount wordHHH 4 = 1 := by
    simpa [h3, h2, h1] using firstAppearanceCount_HHH_add_three (n := 1) (by omega)
  have h5 : firstAppearanceCount wordHHH 5 = 2 := by
    simpa [h4, h3, h2] using firstAppearanceCount_HHH_add_three (n := 2) (by omega)
  have h6 : firstAppearanceCount wordHHH 6 = 4 := by
    simpa [h5, h4, h3] using firstAppearanceCount_HHH_add_three (n := 3) (by omega)
  have h7 : firstAppearanceCount wordHHH 7 = 7 := by
    simpa [h6, h5, h4] using firstAppearanceCount_HHH_add_three (n := 4) (by omega)
  have h8 : firstAppearanceCount wordHHH 8 = 13 := by
    simpa [h7, h6, h5] using firstAppearanceCount_HHH_add_three (n := 5) (by omega)
  have h9 : firstAppearanceCount wordHHH 9 = 24 := by
    simpa [h8, h7, h6] using firstAppearanceCount_HHH_add_three (n := 6) (by omega)
  have h10 : firstAppearanceCount wordHHH 10 = 44 := by
    simpa [h9, h8, h7] using firstAppearanceCount_HHH_add_three (n := 7) (by omega)
  have h11 : firstAppearanceCount wordHHH 11 = 81 := by
    simpa [h10, h9, h8] using firstAppearanceCount_HHH_add_three (n := 8) (by omega)
  have h12 : firstAppearanceCount wordHHH 12 = 149 := by
    simpa [h11, h10, h9] using firstAppearanceCount_HHH_add_three (n := 9) (by omega)
  have h13 : firstAppearanceCount wordHHH 13 = 274 := by
    simpa [h12, h11, h10] using firstAppearanceCount_HHH_add_three (n := 10) (by omega)
  have h14 : firstAppearanceCount wordHHH 14 = 504 := by
    simpa [h13, h12, h11] using firstAppearanceCount_HHH_add_three (n := 11) (by omega)
  have h15 : firstAppearanceCount wordHHH 15 = 927 := by
    simpa [h14, h13, h12] using firstAppearanceCount_HHH_add_three (n := 12) (by omega)
  have hico : List.Ico 1 16 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hico]
  simp [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- First 15 counts $a_{HTT}(n)$ for $1 \le n \le 15$. -/
theorem firstAppearanceCount_HTT_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordHTT) =
      [0, 0, 1, 2, 4, 7, 12, 20, 33, 54, 88, 143, 232, 376, 609] := by
  have h1 : firstAppearanceCount wordHTT 1 = 0 := firstAppearanceCount_HTT_one
  have h2 : firstAppearanceCount wordHTT 2 = 0 := firstAppearanceCount_HTT_two
  have h3 : firstAppearanceCount wordHTT 3 = 1 := firstAppearanceCount_HTT_three
  have h4 : firstAppearanceCount wordHTT 4 = 2 := by
    simpa [h3, h1] using firstAppearanceCount_HTT_add_three (n := 1) (by omega)
  have h5 : firstAppearanceCount wordHTT 5 = 4 := by
    simpa [h4, h2] using firstAppearanceCount_HTT_add_three (n := 2) (by omega)
  have h6 : firstAppearanceCount wordHTT 6 = 7 := by
    simpa [h5, h3] using firstAppearanceCount_HTT_add_three (n := 3) (by omega)
  have h7 : firstAppearanceCount wordHTT 7 = 12 := by
    simpa [h6, h4] using firstAppearanceCount_HTT_add_three (n := 4) (by omega)
  have h8 : firstAppearanceCount wordHTT 8 = 20 := by
    simpa [h7, h5] using firstAppearanceCount_HTT_add_three (n := 5) (by omega)
  have h9 : firstAppearanceCount wordHTT 9 = 33 := by
    simpa [h8, h6] using firstAppearanceCount_HTT_add_three (n := 6) (by omega)
  have h10 : firstAppearanceCount wordHTT 10 = 54 := by
    simpa [h9, h7] using firstAppearanceCount_HTT_add_three (n := 7) (by omega)
  have h11 : firstAppearanceCount wordHTT 11 = 88 := by
    simpa [h10, h8] using firstAppearanceCount_HTT_add_three (n := 8) (by omega)
  have h12 : firstAppearanceCount wordHTT 12 = 143 := by
    simpa [h11, h9] using firstAppearanceCount_HTT_add_three (n := 9) (by omega)
  have h13 : firstAppearanceCount wordHTT 13 = 232 := by
    simpa [h12, h10] using firstAppearanceCount_HTT_add_three (n := 10) (by omega)
  have h14 : firstAppearanceCount wordHTT 14 = 376 := by
    simpa [h13, h11] using firstAppearanceCount_HTT_add_three (n := 11) (by omega)
  have h15 : firstAppearanceCount wordHTT 15 = 609 := by
    simpa [h14, h12] using firstAppearanceCount_HTT_add_three (n := 12) (by omega)
  have hico : List.Ico 1 16 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hico]
  simp [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- First 15 counts $a_{HHT}(n)$ for $1 \le n \le 15$. -/
theorem firstAppearanceCount_HHT_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordHHT) =
      [0, 0, 1, 2, 4, 7, 12, 20, 33, 54, 88, 143, 232, 376, 609] := by
  have h1 : firstAppearanceCount wordHHT 1 = 0 := firstAppearanceCount_HHT_one
  have h2 : firstAppearanceCount wordHHT 2 = 0 := firstAppearanceCount_HHT_two
  have h3 : firstAppearanceCount wordHHT 3 = 1 := firstAppearanceCount_HHT_three
  have h4 : firstAppearanceCount wordHHT 4 = 2 := by
    simpa [h3, h1] using firstAppearanceCount_HHT_add_three (n := 1) (by omega)
  have h5 : firstAppearanceCount wordHHT 5 = 4 := by
    simpa [h4, h2] using firstAppearanceCount_HHT_add_three (n := 2) (by omega)
  have h6 : firstAppearanceCount wordHHT 6 = 7 := by
    simpa [h5, h3] using firstAppearanceCount_HHT_add_three (n := 3) (by omega)
  have h7 : firstAppearanceCount wordHHT 7 = 12 := by
    simpa [h6, h4] using firstAppearanceCount_HHT_add_three (n := 4) (by omega)
  have h8 : firstAppearanceCount wordHHT 8 = 20 := by
    simpa [h7, h5] using firstAppearanceCount_HHT_add_three (n := 5) (by omega)
  have h9 : firstAppearanceCount wordHHT 9 = 33 := by
    simpa [h8, h6] using firstAppearanceCount_HHT_add_three (n := 6) (by omega)
  have h10 : firstAppearanceCount wordHHT 10 = 54 := by
    simpa [h9, h7] using firstAppearanceCount_HHT_add_three (n := 7) (by omega)
  have h11 : firstAppearanceCount wordHHT 11 = 88 := by
    simpa [h10, h8] using firstAppearanceCount_HHT_add_three (n := 8) (by omega)
  have h12 : firstAppearanceCount wordHHT 12 = 143 := by
    simpa [h11, h9] using firstAppearanceCount_HHT_add_three (n := 9) (by omega)
  have h13 : firstAppearanceCount wordHHT 13 = 232 := by
    simpa [h12, h10] using firstAppearanceCount_HHT_add_three (n := 10) (by omega)
  have h14 : firstAppearanceCount wordHHT 14 = 376 := by
    simpa [h13, h11] using firstAppearanceCount_HHT_add_three (n := 11) (by omega)
  have h15 : firstAppearanceCount wordHHT 15 = 609 := by
    simpa [h14, h12] using firstAppearanceCount_HHT_add_three (n := 12) (by omega)
  have hico : List.Ico 1 16 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hico]
  simp [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- First 15 counts $a_{HTH}(n)$ for $1 \le n \le 15$. -/
theorem firstAppearanceCount_HTH_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordHTH) =
      [0, 0, 1, 2, 3, 5, 9, 16, 28, 49, 86, 151, 265, 465, 816] := by
  have h1 : firstAppearanceCount wordHTH 1 = 0 := firstAppearanceCount_HTH_one
  have h2 : firstAppearanceCount wordHTH 2 = 0 := firstAppearanceCount_HTH_two
  have h3 : firstAppearanceCount wordHTH 3 = 1 := firstAppearanceCount_HTH_three
  have h4 : firstAppearanceCount wordHTH 4 = 2 := by
    simpa [h3, h2, h1] using firstAppearanceCount_HTH_add_three (n := 1) (by omega)
  have h5 : firstAppearanceCount wordHTH 5 = 3 := by
    simpa [h4, h3, h2] using firstAppearanceCount_HTH_add_three (n := 2) (by omega)
  have h6 : firstAppearanceCount wordHTH 6 = 5 := by
    simpa [h5, h4, h3] using firstAppearanceCount_HTH_add_three (n := 3) (by omega)
  have h7 : firstAppearanceCount wordHTH 7 = 9 := by
    simpa [h6, h5, h4] using firstAppearanceCount_HTH_add_three (n := 4) (by omega)
  have h8 : firstAppearanceCount wordHTH 8 = 16 := by
    simpa [h7, h6, h5] using firstAppearanceCount_HTH_add_three (n := 5) (by omega)
  have h9 : firstAppearanceCount wordHTH 9 = 28 := by
    simpa [h8, h7, h6] using firstAppearanceCount_HTH_add_three (n := 6) (by omega)
  have h10 : firstAppearanceCount wordHTH 10 = 49 := by
    simpa [h9, h8, h7] using firstAppearanceCount_HTH_add_three (n := 7) (by omega)
  have h11 : firstAppearanceCount wordHTH 11 = 86 := by
    simpa [h10, h9, h8] using firstAppearanceCount_HTH_add_three (n := 8) (by omega)
  have h12 : firstAppearanceCount wordHTH 12 = 151 := by
    simpa [h11, h10, h9] using firstAppearanceCount_HTH_add_three (n := 9) (by omega)
  have h13 : firstAppearanceCount wordHTH 13 = 265 := by
    simpa [h12, h11, h10] using firstAppearanceCount_HTH_add_three (n := 10) (by omega)
  have h14 : firstAppearanceCount wordHTH 14 = 465 := by
    simpa [h13, h12, h11] using firstAppearanceCount_HTH_add_three (n := 11) (by omega)
  have h15 : firstAppearanceCount wordHTH 15 = 816 := by
    simpa [h14, h13, h12] using firstAppearanceCount_HTH_add_three (n := 12) (by omega)
  have hico : List.Ico 1 16 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hico]
  simp [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- First 15 counts $a_{TTT}(n)$ for $1 \le n \le 15$ (dual to $HHH$). -/
theorem firstAppearanceCount_TTT_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordTTT) =
      [0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504, 927] := by
  have hfn : firstAppearanceCount wordTTT = firstAppearanceCount wordHHH :=
    funext firstAppearanceCount_TTT_eq_HHH
  rw [hfn]
  exact firstAppearanceCount_HHH_table15

/-- First 15 counts $a_{THH}(n)$ for $1 \le n \le 15$ (dual to $HTT$). -/
theorem firstAppearanceCount_THH_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordTHH) =
      [0, 0, 1, 2, 4, 7, 12, 20, 33, 54, 88, 143, 232, 376, 609] := by
  have hfn : firstAppearanceCount wordTHH = firstAppearanceCount wordHTT :=
    funext firstAppearanceCount_THH_eq_HTT
  rw [hfn]
  exact firstAppearanceCount_HTT_table15

/-- First 15 counts $a_{TTH}(n)$ for $1 \le n \le 15$ (dual to $HHT$). -/
theorem firstAppearanceCount_TTH_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordTTH) =
      [0, 0, 1, 2, 4, 7, 12, 20, 33, 54, 88, 143, 232, 376, 609] := by
  have hfn : firstAppearanceCount wordTTH = firstAppearanceCount wordHHT :=
    funext firstAppearanceCount_TTH_eq_HHT
  rw [hfn]
  exact firstAppearanceCount_HHT_table15

/-- First 15 counts $a_{THT}(n)$ for $1 \le n \le 15$ (dual to $HTH$). -/
theorem firstAppearanceCount_THT_table15 :
    (List.Ico 1 16).map (firstAppearanceCount wordTHT) =
      [0, 0, 1, 2, 3, 5, 9, 16, 28, 49, 86, 151, 265, 465, 816] := by
  have hfn : firstAppearanceCount wordTHT = firstAppearanceCount wordHTH :=
    funext firstAppearanceCount_THT_eq_HTH
  rw [hfn]
  exact firstAppearanceCount_HTH_table15

end Papers.arxiv_2107_01029
