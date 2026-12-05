module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Lakein, Anne Larsen, "A Proof of
   Merca's Conjectures on Sums of Odd Divisor Functions", arXiv:2107.07637,
   https://arxiv.org/abs/2107.07637. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07637.Defs
public import Papers.arxiv_2107_07637.Necessity
public import Papers.arxiv_2107_07637.QSeriesCongruences

/-!
# Merca's Conjectures on Sums of Odd Divisor Functions (`arxiv-2107.07637`)

Main theorem module combining the unconditional $q$-series congruence proofs
(`Papers.arxiv_2107_07637.QSeriesCongruences`) and the necessity proofs and $m = 1$ boundary
witnesses (`Papers.arxiv_2107_07637.Necessity`) to establish the main theorem of Kaya Lakein and
Anne Larsen, *A Proof of Merca's Conjectures on Sums of Odd Divisor Functions*
(`arXiv:2107.07637`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07637.holdsCongruenceOne_iff_eq_five_or_six`,
  `Papers.arxiv_2107_07637.merca_conjecture_one`:
  characterization of Congruence (2) as $m \in \{5, 6\}$.
* `Papers.arxiv_2107_07637.holdsCongruenceTwo_iff_eq_one_or_two_or_three_or_six`,
  `Papers.arxiv_2107_07637.merca_conjecture_two_pos`,
  `Papers.arxiv_2107_07637.merca_conjecture_two`:
  exact positive-integer characterization $m \in \{1, 2, 3, 6\}$ and $m \ge 2$ characterization
  $m \in \{2, 3, 6\}$ of Congruence (3).
* `Papers.arxiv_2107_07637.holdsCongruenceThree_iff_eq_one_or_two_or_four`,
  `Papers.arxiv_2107_07637.merca_conjecture_three_pos`,
  `Papers.arxiv_2107_07637.merca_conjecture_three`:
  exact positive-integer characterization $m \in \{1, 2, 4\}$ and $m \ge 2$ characterization
  $m \in \{2, 4\}$ of Congruence (4).
* `Papers.arxiv_2107_07637.merca_conjectures`,
  `Papers.arxiv_2107_07637.merca_conjectures_pos`:
  unified main theorems combining parts (i), (ii), and (iii).
* `Papers.arxiv_2107_07637.not_unrestricted_merca_conjecture_two`,
  `Papers.arxiv_2107_07637.not_unrestricted_merca_conjecture_three`:
  explicit $m = 1$ counterexamples to the unrestricted $m > 0$ phrasing of (ii) and (iii).

## Source correspondence

* `main.tex` (`arXiv:2107.07637`):
  * Conjecture (i)–(iii) (lines 163–170) and Theorem 1 (lines 173–175):
    `merca_conjecture_one`, `merca_conjecture_two`, `merca_conjecture_three`,
    `merca_conjectures`, `merca_conjectures_pos`.

## Formalization Notes

* Under the paper's stated standing domain $m \in \mathbb{Z}^+$ (`main.tex`, line 143), the
  congruences modulo $m$ in equations (3) and (4) hold trivially for $m = 1$
  (`holdsCongruenceTwo_one`, `holdsCongruenceThree_one`), refuting the unrestricted
  iff claims for $m > 0$ (`not_unrestricted_merca_conjecture_two`,
  `not_unrestricted_merca_conjecture_three`). Both the $m \ge 2$ characterizations
  (`merca_conjecture_two`, `merca_conjecture_three`) and the full $m \ge 1$ characterizations
  (`merca_conjecture_two_pos`, `merca_conjecture_three_pos`) are proved.
-/

public section

namespace Papers.arxiv_2107_07637

/-- Full characterization over $\mathbb{N}$ of `HoldsCongruenceOne`: it holds if and only if
$m = 5$ or $m = 6$. -/
theorem holdsCongruenceOne_iff_eq_five_or_six (m : ℕ) :
    HoldsCongruenceOne m ↔ m = 5 ∨ m = 6 := by
  constructor
  · exact holdsCongruenceOne_mem
  · rintro (rfl | rfl)
    · exact holdsCongruenceOne_five
    · exact holdsCongruenceOne_six

/-- Positive-integer characterization of `HoldsCongruenceOne`: for every $m > 0$,
`HoldsCongruenceOne m` holds if and only if $m \in \{5, 6\}$. -/
theorem merca_conjecture_one {m : ℕ} (hm : 0 < m) :
    HoldsCongruenceOne m ↔ m = 5 ∨ m = 6 := by
  constructor
  · intro h
    have hm1 : 1 ≤ m := hm
    rcases lt_or_ge m 7 with hm7 | hm7
    · interval_cases m
      · exact False.elim (not_holdsCongruenceOne_one h)
      · exact False.elim (not_holdsCongruenceOne_two h)
      · exact False.elim (not_holdsCongruenceOne_three h)
      · exact False.elim (not_holdsCongruenceOne_four h)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact False.elim (not_holdsCongruenceOne_of_seven_le hm7 h)
  · rintro (rfl | rfl)
    · exact holdsCongruenceOne_five
    · exact holdsCongruenceOne_six

/-- Full characterization over $\mathbb{N}$ of `HoldsCongruenceTwo`: it holds if and only if
$m \in \{1, 2, 3, 6\}$. -/
theorem holdsCongruenceTwo_iff_eq_one_or_two_or_three_or_six (m : ℕ) :
    HoldsCongruenceTwo m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
  constructor
  · exact holdsCongruenceTwo_mem
  · rintro (rfl | rfl | rfl | rfl)
    · exact holdsCongruenceTwo_one
    · exact holdsCongruenceTwo_two
    · exact holdsCongruenceTwo_three
    · exact holdsCongruenceTwo_six

/-- Positive-integer characterization of `HoldsCongruenceTwo`: for every $m > 0$,
`HoldsCongruenceTwo m` holds if and only if $m \in \{1, 2, 3, 6\}$. -/
theorem merca_conjecture_two_pos {m : ℕ} (hm : 0 < m) :
    HoldsCongruenceTwo m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
  constructor
  · intro h
    have hm1 : 1 ≤ m := hm
    have hdvd := dvd_six_of_holdsCongruenceTwo h
    have hm6 : m ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact holdsCongruenceTwo_one
    · exact holdsCongruenceTwo_two
    · exact holdsCongruenceTwo_three
    · exact holdsCongruenceTwo_six

/-- Intended $m \ge 2$ characterization of `HoldsCongruenceTwo`: for every $m \ge 2$,
`HoldsCongruenceTwo m` holds if and only if $m \in \{2, 3, 6\}$. -/
theorem merca_conjecture_two {m : ℕ} (hm : 2 ≤ m) :
    HoldsCongruenceTwo m ↔ m = 2 ∨ m = 3 ∨ m = 6 := by
  constructor
  · exact holdsCongruenceTwo_mem_of_two_le hm
  · rintro (rfl | rfl | rfl)
    · exact holdsCongruenceTwo_two
    · exact holdsCongruenceTwo_three
    · exact holdsCongruenceTwo_six

/-- Full characterization over $\mathbb{N}$ of `HoldsCongruenceThree`: it holds if and only if
$m \in \{1, 2, 4\}$. -/
theorem holdsCongruenceThree_iff_eq_one_or_two_or_four (m : ℕ) :
    HoldsCongruenceThree m ↔ m = 1 ∨ m = 2 ∨ m = 4 := by
  constructor
  · exact holdsCongruenceThree_mem
  · rintro (rfl | rfl | rfl)
    · exact holdsCongruenceThree_one
    · exact holdsCongruenceThree_two
    · exact holdsCongruenceThree_four

/-- Positive-integer characterization of `HoldsCongruenceThree`: for every $m > 0$,
`HoldsCongruenceThree m` holds if and only if $m \in \{1, 2, 4\}$. -/
theorem merca_conjecture_three_pos {m : ℕ} (hm : 0 < m) :
    HoldsCongruenceThree m ↔ m = 1 ∨ m = 2 ∨ m = 4 := by
  constructor
  · intro h
    have hm1 : 1 ≤ m := hm
    have hdvd := dvd_four_of_holdsCongruenceThree h
    have hm4 : m ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hdvd (by decide)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact holdsCongruenceThree_one
    · exact holdsCongruenceThree_two
    · exact holdsCongruenceThree_four

/-- Intended $m \ge 2$ characterization of `HoldsCongruenceThree`: for every $m \ge 2$,
`HoldsCongruenceThree m` holds if and only if $m \in \{2, 4\}$. -/
theorem merca_conjecture_three {m : ℕ} (hm : 2 ≤ m) :
    HoldsCongruenceThree m ↔ m = 2 ∨ m = 4 := by
  constructor
  · exact holdsCongruenceThree_mem_of_two_le hm
  · rintro (rfl | rfl)
    · exact holdsCongruenceThree_two
    · exact holdsCongruenceThree_four

/-- Combined classification of the three odd-divisor congruence conditions on the intended
$m \ge 2$ modulus domain for the latter two families:
`HoldsCongruenceOne m ↔ m ∈ {5, 6}` ($m \ge 1$), `HoldsCongruenceTwo m ↔ m ∈ {2, 3, 6}`
($m \ge 2$), and `HoldsCongruenceThree m ↔ m ∈ {2, 4}` ($m \ge 2$). -/
theorem merca_conjectures :
    (∀ {m : ℕ}, 0 < m → (HoldsCongruenceOne m ↔ m = 5 ∨ m = 6)) ∧
      (∀ {m : ℕ}, 2 ≤ m → (HoldsCongruenceTwo m ↔ m = 2 ∨ m = 3 ∨ m = 6)) ∧
      (∀ {m : ℕ}, 2 ≤ m → (HoldsCongruenceThree m ↔ m = 2 ∨ m = 4)) :=
  ⟨fun hm ↦ merca_conjecture_one hm,
    fun hm ↦ merca_conjecture_two hm,
    fun hm ↦ merca_conjecture_three hm⟩

/-- Combined classification of the three odd-divisor congruence conditions over the full
positive-integer domain $m \ge 1$, explicitly including $m = 1$ in `HoldsCongruenceTwo` and
`HoldsCongruenceThree`. -/
theorem merca_conjectures_pos :
    (∀ {m : ℕ}, 0 < m → (HoldsCongruenceOne m ↔ m = 5 ∨ m = 6)) ∧
      (∀ {m : ℕ}, 0 < m → (HoldsCongruenceTwo m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6)) ∧
      (∀ {m : ℕ}, 0 < m → (HoldsCongruenceThree m ↔ m = 1 ∨ m = 2 ∨ m = 4)) :=
  ⟨fun hm ↦ merca_conjecture_one hm,
    fun hm ↦ merca_conjecture_two_pos hm,
    fun hm ↦ merca_conjecture_three_pos hm⟩

/-- Counterexample showing that excluding $m = 1$ fails for `HoldsCongruenceTwo` over all
positive integers $m > 0$. -/
theorem not_unrestricted_merca_conjecture_two :
    ¬ (∀ m : ℕ, 0 < m → (HoldsCongruenceTwo m ↔ m = 2 ∨ m = 3 ∨ m = 6)) := by
  intro h
  have h1 := (h 1 Nat.one_pos).mp holdsCongruenceTwo_one
  omega

/-- Counterexample showing that excluding $m = 1$ fails for `HoldsCongruenceThree` over all
positive integers $m > 0$. -/
theorem not_unrestricted_merca_conjecture_three :
    ¬ (∀ m : ℕ, 0 < m → (HoldsCongruenceThree m ↔ m = 2 ∨ m = 4)) := by
  intro h
  have h1 := (h 1 Nat.one_pos).mp holdsCongruenceThree_one
  omega

/-- Non-vacuity witness confirming both positive and negative instances of all three congruence
families. -/
theorem merca_congruences_witnesses :
    (HoldsCongruenceOne 5 ∧ ¬ HoldsCongruenceOne 3) ∧
      (HoldsCongruenceTwo 6 ∧ ¬ HoldsCongruenceTwo 4) ∧
      (HoldsCongruenceThree 4 ∧ ¬ HoldsCongruenceThree 3) := by
  refine ⟨⟨holdsCongruenceOne_five, not_holdsCongruenceOne_three⟩, ?_, ?_⟩
  · refine ⟨holdsCongruenceTwo_six, fun h ↦ ?_⟩
    rcases holdsCongruenceTwo_mem h with h1 | h2 | h3 | h6 <;> omega
  · refine ⟨holdsCongruenceThree_four, fun h ↦ ?_⟩
    rcases holdsCongruenceThree_mem h with h1 | h2 | h4 <;> omega

end Papers.arxiv_2107_07637
