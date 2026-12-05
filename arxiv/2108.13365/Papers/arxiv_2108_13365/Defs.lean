module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manolis Pitsikalis, Alexei Lisitsa, Shan
   Luo, "Representation and Processing of Instantaneous and Durative Temporal Phenomena",
   arXiv:2108.13365, https://arxiv.org/abs/2108.13365. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Temporal Phenomena Language: Syntax, Grammar, Time Intervals, and Declarative Semantics

This module formalizes Section 2 (`sec:language`, `sec:grammar`, `sec:semantics`,
`main.tex` lines 178–426) of *Representation and Processing of
Instantaneous and Durative Temporal Phenomena* (`arXiv:2108.13365`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2108_13365.TimeInterval`: accepted discrete time intervals `[ts, te]` with
  `ts < te` in `ℕ` or `[ts, ∞)` with `ts : ℕ`, equipped with the lexicographic total order.
* `Papers.arxiv_2108_13365.IsMaximalInterval` and `Papers.arxiv_2108_13365.IsDisjointMaximal`:
  maximal contiguous subintervals of a point set `A ⊆ ℕ` and pairwise strictly separated interval
  families.
* `Papers.arxiv_2108_13365.Term`, `Papers.arxiv_2108_13365.PredSignature`, and
  `Papers.arxiv_2108_13365.Atom`: first-order terms (variables/constants) and typed `n`-ary
  event, state, and dynamic predicate atoms.
* `Papers.arxiv_2108_13365.InstantFormula`, `Papers.arxiv_2108_13365.StateFormula`,
  `Papers.arxiv_2108_13365.DynamicFormula`, `Papers.arxiv_2108_13365.IntervalFormula`, and
  `Papers.arxiv_2108_13365.TemporalFormula`: the three-sorted syntax `Φ^{·}`, `Φ⁻`, `Φ^=` and
  EBNF grammar (`eq:ebnf-all`).
* `Papers.arxiv_2108_13365.Phenomenon`, `Papers.arxiv_2108_13365.PhenomenonDef`: user-defined
  event, state, and dynamic definitions and their subformula dependencies.
* `Papers.arxiv_2108_13365.Model`, `Papers.arxiv_2108_13365.evalInstant`,
  `Papers.arxiv_2108_13365.evalState`, `Papers.arxiv_2108_13365.evalDynamic`: declarative
  semantics for `Φ^{·}`, `Φ⁻`, and `Φ^=`, plus literal source variants (`maxRangeSetLiteral`,
  `tUnionSetLiteral`, `tDiffSetClosed`) retained for counterexample proofs in `Semantics.lean`.
-/

public section

namespace Papers.arxiv_2108_13365

universe u v w

/-! ### Discrete Time Intervals (`sec:semantics`, lines 274–277, 477) -/

/-- An accepted time interval over discrete time `T = ℕ`: either a finite interval `[ts, te]` with
`ts < te` (`te : ℕ`) or a right-unbounded interval `[ts, ∞)` (`te = ⊤` in `ℕ∞`). -/
@[ext]
structure TimeInterval where
  /-- Starting instant `ts ∈ ℕ`. -/
  ts : ℕ
  /-- Ending instant `te ∈ ℕ ∪ {∞}`. -/
  te : ℕ∞
  /-- Strict positivity of interval length: `ts < te`. -/
  lt : (ts : ℕ∞) < te
  deriving DecidableEq

namespace TimeInterval

/-- Construct a finite time interval `[ts, te]` from `ts < te`. -/
@[expose] def finite (ts te : ℕ) (h : ts < te) : TimeInterval :=
  ⟨ts, (te : ℕ∞), ENat.natCast_lt_natCast.mpr h⟩

/-- Construct a right-unbounded time interval `[ts, ∞)`. -/
@[expose] def infinite (ts : ℕ) : TimeInterval :=
  ⟨ts, ⊤, WithTop.coe_lt_top ts⟩

@[simp] theorem finite_ts {ts te : ℕ} (h : ts < te) : (finite ts te h).ts = ts := rfl
@[simp] theorem finite_te {ts te : ℕ} (h : ts < te) : (finite ts te h).te = (te : ℕ∞) := rfl
@[simp] theorem infinite_ts (ts : ℕ) : (infinite ts).ts = ts := rfl
@[simp] theorem infinite_te (ts : ℕ) : (infinite ts).te = ⊤ := rfl

/-- Predicate asserting that an interval has a finite endpoint. -/
def IsFinite (i : TimeInterval) : Prop :=
  i.te ≠ ⊤

instance (i : TimeInterval) : Decidable i.IsFinite :=
  inferInstanceAs (Decidable (i.te ≠ ⊤))

theorem isFinite_iff (i : TimeInterval) : i.IsFinite ↔ ∃ te : ℕ, i.te = te := by
  constructor
  · intro h
    cases hte : i.te with
    | top => exact absurd hte h
    | coe n => exact ⟨n, rfl⟩
  · rintro ⟨n, hn⟩
    simp [IsFinite, hn]

@[simp] theorem isFinite_finite {ts te : ℕ} (h : ts < te) : (finite ts te h).IsFinite := by
  simp [IsFinite]

@[simp] theorem not_isFinite_infinite (ts : ℕ) : ¬ (infinite ts).IsFinite := by
  simp [IsFinite]

/-- For a finite interval, its endpoint as a natural number strictly exceeds `ts`. -/
theorem ts_lt_of_te_eq {i : TimeInterval} {te : ℕ} (h : i.te = te) : i.ts < te := by
  have hlt := i.lt
  rw [h] at hlt
  exact ENat.natCast_lt_natCast.mp hlt

/-- Half-open discrete point set `[ts, te) = {t ∈ ℕ | ts ≤ t < te}` represented by `i`.
This interpretation aligns the state algebra (`⊔`, `⊓`, `\`), Figure 2 (`fig:tempops`), and
Algorithm 3 (`alg:tunion`). -/
def toHalfOpenSet (i : TimeInterval) : Set ℕ :=
  {t : ℕ | i.ts ≤ t ∧ (t : ℕ∞) < i.te}

/-- Closed discrete point set `[ts, te] = {t ∈ ℕ | ts ≤ t ≤ te}` represented by `i`. -/
def toClosedSet (i : TimeInterval) : Set ℕ :=
  {t : ℕ | i.ts ≤ t ∧ (t : ℕ∞) ≤ i.te}

theorem mem_toHalfOpenSet_iff (i : TimeInterval) (t : ℕ) :
    t ∈ i.toHalfOpenSet ↔ i.ts ≤ t ∧ (t : ℕ∞) < i.te := by
  rfl

theorem mem_toClosedSet_iff (i : TimeInterval) (t : ℕ) :
    t ∈ i.toClosedSet ↔ i.ts ≤ t ∧ (t : ℕ∞) ≤ i.te := by
  rfl

@[simp] theorem ts_mem_toHalfOpenSet (i : TimeInterval) : i.ts ∈ i.toHalfOpenSet :=
  ⟨le_rfl, i.lt⟩

@[simp] theorem ts_mem_toClosedSet (i : TimeInterval) : i.ts ∈ i.toClosedSet :=
  ⟨le_rfl, le_of_lt i.lt⟩

theorem toHalfOpenSet_nonempty (i : TimeInterval) : i.toHalfOpenSet.Nonempty :=
  ⟨i.ts, i.ts_mem_toHalfOpenSet⟩

theorem toHalfOpenSet_subset_iff (i j : TimeInterval) :
    i.toHalfOpenSet ⊆ j.toHalfOpenSet ↔ j.ts ≤ i.ts ∧ i.te ≤ j.te := by
  constructor
  · intro hsub
    have hts := hsub i.ts_mem_toHalfOpenSet
    refine ⟨hts.1, ?_⟩
    cases hite : i.te with
    | top =>
      cases hjte : j.te with
      | top => exact le_rfl
      | coe m =>
        have hm : max i.ts m ∈ i.toHalfOpenSet := by
          simp [mem_toHalfOpenSet_iff, hite]
        have hjm := hsub hm
        rw [mem_toHalfOpenSet_iff, hjte] at hjm
        have : max i.ts m < m := ENat.natCast_lt_natCast.mp hjm.2
        omega
    | coe n =>
      have hlt : i.ts < n := ts_lt_of_te_eq hite
      have hpred : n - 1 ∈ i.toHalfOpenSet := by
        rw [mem_toHalfOpenSet_iff, hite]
        exact ⟨by omega, ENat.natCast_lt_natCast.mpr (by omega)⟩
      have hj := hsub hpred
      rw [mem_toHalfOpenSet_iff] at hj
      cases hjte : j.te with
      | top => exact le_top
      | coe m =>
        rw [hjte] at hj
        have hltm : n - 1 < m := ENat.natCast_lt_natCast.mp hj.2
        exact ENat.natCast_le_natCast.mpr (by omega)
  · rintro ⟨hts, hte⟩ t ⟨h1, h2⟩
    exact ⟨le_trans hts h1, lt_of_lt_of_le h2 hte⟩

theorem toHalfOpenSet_eq_iff (i j : TimeInterval) :
    i.toHalfOpenSet = j.toHalfOpenSet ↔ i = j := by
  constructor
  · intro h
    have h1 := (toHalfOpenSet_subset_iff i j).mp h.subset
    have h2 := (toHalfOpenSet_subset_iff j i).mp h.symm.subset
    exact TimeInterval.ext (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2)
  · rintro rfl
    rfl

theorem disjoint_toHalfOpenSet_iff (i j : TimeInterval) :
    Disjoint i.toHalfOpenSet j.toHalfOpenSet ↔ i.te ≤ j.ts ∨ j.te ≤ i.ts := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have hmem : max i.ts j.ts ∈ i.toHalfOpenSet ∩ j.toHalfOpenSet := by
      refine ⟨⟨le_max_left _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩⟩
      · rcases le_total i.ts j.ts with hle | hle
        · simpa [max_eq_right hle] using h1
        · simpa [max_eq_left hle] using i.lt
      · rcases le_total i.ts j.ts with hle | hle
        · simpa [max_eq_right hle] using j.lt
        · simpa [max_eq_left hle] using h2
    exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
  · intro h
    rw [Set.disjoint_left]
    intro t hi hj
    rcases h with hle | hle
    · have : (t : ℕ∞) < (j.ts : ℕ∞) := lt_of_lt_of_le hi.2 hle
      exact absurd (ENat.natCast_lt_natCast.mp this) (not_lt_of_ge hj.1)
    · have : (t : ℕ∞) < (i.ts : ℕ∞) := lt_of_lt_of_le hj.2 hle
      exact absurd (ENat.natCast_lt_natCast.mp this) (not_lt_of_ge hi.1)

/-- Lexicographic order on `TimeInterval`: first by `ts`, then by `te` (line 477). -/
instance : LE TimeInterval where
  le i j := i.ts < j.ts ∨ (i.ts = j.ts ∧ i.te ≤ j.te)

theorem le_iff (i j : TimeInterval) :
    i ≤ j ↔ i.ts < j.ts ∨ (i.ts = j.ts ∧ i.te ≤ j.te) := by
  rfl

instance : DecidableLE TimeInterval := fun i j =>
  inferInstanceAs (Decidable (i.ts < j.ts ∨ (i.ts = j.ts ∧ i.te ≤ j.te)))

instance : LinearOrder TimeInterval where
  le_refl i := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (by rw [h2]; exact lt_irrefl _)
    · exact absurd h2 (by rw [h1]; exact lt_irrefl _)
    · exact TimeInterval.ext h1 (le_antisymm h1' h2')
  le_total a b := by
    rcases lt_trichotomy a.ts b.ts with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.te b.te with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance

theorem lt_iff (i j : TimeInterval) :
    i < j ↔ i.ts < j.ts ∨ (i.ts = j.ts ∧ i.te < j.te) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  constructor
  · rintro ⟨h1 | ⟨h1, h2⟩, hnot⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, lt_of_le_of_ne h2 ?_⟩
      intro heq
      exact hnot (Or.inr ⟨h1.symm, heq.symm.le⟩)
  · rintro (h1 | ⟨h1, h2⟩)
    · refine ⟨Or.inl h1, ?_⟩
      rintro (h2 | ⟨h2, _⟩) <;> omega
    · refine ⟨Or.inr ⟨h1, h2.le⟩, ?_⟩
      rintro (h3 | ⟨_, h3⟩)
      · omega
      · exact not_lt_of_ge h3 h2

instance : Inhabited TimeInterval :=
  ⟨finite 0 1 (by decide)⟩

end TimeInterval

/-! ### Disjoint Maximal Intervals & Point-Set Carriers -/

/-- Two time intervals are strictly separated if one ends strictly before the other starts
(`i.te < j.ts` or `j.te < i.ts`), ensuring they are disjoint and do not even share a boundary. -/
def StrictlySeparated (i j : TimeInterval) : Prop :=
  i.te < (j.ts : ℕ∞) ∨ j.te < (i.ts : ℕ∞)

theorem strictlySeparated_iff (i j : TimeInterval) :
    StrictlySeparated i j ↔ i.te < (j.ts : ℕ∞) ∨ j.te < (i.ts : ℕ∞) := by
  rfl

theorem strictlySeparated_symm {i j : TimeInterval} (h : StrictlySeparated i j) :
    StrictlySeparated j i :=
  h.symm

theorem strictlySeparated_imp_disjoint_halfOpen {i j : TimeInterval}
    (h : StrictlySeparated i j) : Disjoint i.toHalfOpenSet j.toHalfOpenSet := by
  rw [TimeInterval.disjoint_toHalfOpenSet_iff]
  rcases h with h1 | h2
  · exact Or.inl h1.le
  · exact Or.inr h2.le

theorem strictlySeparated_imp_disjoint_closed {i j : TimeInterval}
    (h : StrictlySeparated i j) : Disjoint i.toClosedSet j.toClosedSet := by
  rw [Set.disjoint_left]
  intro t hi hj
  rcases h with h1 | h2
  · have : (t : ℕ∞) < (j.ts : ℕ∞) := lt_of_le_of_lt hi.2 h1
    exact absurd (ENat.natCast_lt_natCast.mp this) (not_lt_of_ge hj.1)
  · have : (t : ℕ∞) < (i.ts : ℕ∞) := lt_of_le_of_lt hj.2 h2
    exact absurd (ENat.natCast_lt_natCast.mp this) (not_lt_of_ge hi.1)

/-- A family of intervals is disjoint and maximal (non-touching) if any two distinct members are
strictly separated (`i.te < j.ts` or `j.te < i.ts`). -/
def IsDisjointMaximal (S : Set TimeInterval) : Prop :=
  ∀ ⦃i j : TimeInterval⦄, i ∈ S → j ∈ S → i ≠ j → StrictlySeparated i j

theorem isDisjointMaximal_iff (S : Set TimeInterval) :
    IsDisjointMaximal S ↔
      ∀ ⦃i j : TimeInterval⦄, i ∈ S → j ∈ S → i ≠ j → StrictlySeparated i j := by
  rfl

/-- The discrete point set covered by a family of time intervals (half-open semantics). -/
def pointsOf (S : Set TimeInterval) : Set ℕ :=
  ⋃ i ∈ S, i.toHalfOpenSet

theorem mem_pointsOf_iff {S : Set TimeInterval} {t : ℕ} :
    t ∈ pointsOf S ↔ ∃ i ∈ S, t ∈ i.toHalfOpenSet := by
  simp only [pointsOf, Set.mem_iUnion, exists_prop]

/-- `i` is a maximal contiguous interval of a discrete point set `A ⊆ ℕ`: every point in
`[i.ts, i.te)` lies in `A`, and `i` cannot be extended to the left (`i.ts - 1 ∉ A` when `i.ts > 0`)
or to the right (`te ∉ A` when `i.te = te`). -/
def IsMaximalInterval (A : Set ℕ) (i : TimeInterval) : Prop :=
  i.toHalfOpenSet ⊆ A ∧
  (0 < i.ts → i.ts - 1 ∉ A) ∧
  (∀ te : ℕ, i.te = te → te ∉ A)

theorem isMaximalInterval_iff (A : Set ℕ) (i : TimeInterval) :
    IsMaximalInterval A i ↔
      i.toHalfOpenSet ⊆ A ∧
      (0 < i.ts → i.ts - 1 ∉ A) ∧
      (∀ te : ℕ, i.te = te → te ∉ A) := by
  rfl

theorem isMaximalInterval_iff_maximal (A : Set ℕ) (i : TimeInterval) :
    IsMaximalInterval A i ↔
      i.toHalfOpenSet ⊆ A ∧
      ∀ j : TimeInterval, j.toHalfOpenSet ⊆ A → i.toHalfOpenSet ⊆ j.toHalfOpenSet → j = i := by
  constructor
  · rintro ⟨hsub, hleft, hright⟩
    refine ⟨hsub, fun j hjsub hij => ?_⟩
    rw [TimeInterval.toHalfOpenSet_subset_iff] at hij
    have hts : j.ts = i.ts := by
      by_contra hne
      have hlt : j.ts < i.ts := lt_of_le_of_ne hij.1 hne
      have hpred_lt : i.ts - 1 < i.ts := by omega
      have hmem : i.ts - 1 ∈ j.toHalfOpenSet := by
        refine ⟨by omega, lt_of_lt_of_le ?_ hij.2⟩
        exact lt_trans (ENat.natCast_lt_natCast.mpr hpred_lt) i.lt
      exact hleft (by omega) (hjsub hmem)
    have hte : j.te = i.te := by
      by_contra hne
      have hlt : i.te < j.te := lt_of_le_of_ne hij.2 (Ne.symm hne)
      cases hite : i.te with
      | top =>
        rw [hite] at hlt
        exact not_top_lt hlt
      | coe n =>
        rw [hite] at hlt
        have hmem : n ∈ j.toHalfOpenSet := by
          refine ⟨?_, hlt⟩
          rw [hts]
          exact le_of_lt (TimeInterval.ts_lt_of_te_eq hite)
        exact hright n hite (hjsub hmem)
    exact TimeInterval.ext hts hte
  · rintro ⟨hsub, hmax⟩
    refine ⟨hsub, ?_, ?_⟩
    · intro hpos hmem
      have hpred_lt : i.ts - 1 < i.ts := by omega
      let j : TimeInterval :=
        ⟨i.ts - 1, i.te, lt_trans (ENat.natCast_lt_natCast.mpr hpred_lt) i.lt⟩
      have hjsub : j.toHalfOpenSet ⊆ A := by
        intro t ⟨h1, h2⟩
        change i.ts - 1 ≤ t at h1
        by_cases ht : t = i.ts - 1
        · exact ht ▸ hmem
        · exact hsub ⟨by omega, h2⟩
      have hij : i.toHalfOpenSet ⊆ j.toHalfOpenSet := by
        rw [TimeInterval.toHalfOpenSet_subset_iff]
        exact ⟨by change i.ts - 1 ≤ i.ts; omega, le_rfl⟩
      have hji := hmax j hjsub hij
      have : j.ts = i.ts := congrArg TimeInterval.ts hji
      change i.ts - 1 = i.ts at this
      omega
    · intro te hite hmem
      have hts_lt : i.ts < te := TimeInterval.ts_lt_of_te_eq hite
      let j : TimeInterval := TimeInterval.finite i.ts (te + 1) (by omega)
      have hjsub : j.toHalfOpenSet ⊆ A := by
        intro t ⟨h1, h2⟩
        change (t : ℕ∞) < ((te + 1 : ℕ) : ℕ∞) at h2
        have hlt : t < te + 1 := ENat.natCast_lt_natCast.mp h2
        by_cases ht : t = te
        · exact ht ▸ hmem
        · exact hsub ⟨h1, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
      have hij : i.toHalfOpenSet ⊆ j.toHalfOpenSet := by
        rw [TimeInterval.toHalfOpenSet_subset_iff]
        refine ⟨le_rfl, ?_⟩
        rw [TimeInterval.finite_te, hite]
        exact ENat.natCast_le_natCast.mpr (Nat.le_succ te)
      have hji := hmax j hjsub hij
      have hte_eq : j.te = i.te := congrArg TimeInterval.te hji
      rw [TimeInterval.finite_te, hite] at hte_eq
      have : te + 1 = te := ENat.natCast_inj.mp hte_eq
      omega

theorem isDisjointMaximal_isMaximalInterval (A : Set ℕ) :
    IsDisjointMaximal {i : TimeInterval | IsMaximalInterval A i} := by
  intro i j hi hj hne
  rcases lt_trichotomy i.ts j.ts with hlt | heq | hgt
  · left
    cases hite : i.te with
    | top =>
      have hmem : j.ts - 1 ∈ i.toHalfOpenSet :=
        ⟨by omega, by rw [hite]; exact WithTop.coe_lt_top _⟩
      exact absurd (hi.1 hmem) (hj.2.1 (by omega))
    | coe n =>
      by_contra hnot
      have hge : j.ts ≤ n := ENat.natCast_le_natCast.mp (not_lt.mp hnot)
      by_cases heqn : j.ts = n
      · have hmem : n ∈ j.toHalfOpenSet := heqn ▸ j.ts_mem_toHalfOpenSet
        exact hi.2.2 n hite (hj.1 hmem)
      · have hmem : j.ts - 1 ∈ i.toHalfOpenSet :=
          ⟨by omega, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
        exact hj.2.1 (by omega) (hi.1 hmem)
  · exfalso
    rcases lt_trichotomy i.te j.te with hlt | heqe | hgt
    · cases hite : i.te with
      | top => rw [hite] at hlt; exact not_top_lt hlt
      | coe n =>
        rw [hite] at hlt
        have hmem : n ∈ j.toHalfOpenSet :=
          ⟨heq ▸ le_of_lt (TimeInterval.ts_lt_of_te_eq hite), hlt⟩
        exact hi.2.2 n hite (hj.1 hmem)
    · exact hne (TimeInterval.ext heq heqe)
    · cases hjte : j.te with
      | top => rw [hjte] at hgt; exact not_top_lt hgt
      | coe n =>
        rw [hjte] at hgt
        have hmem : n ∈ i.toHalfOpenSet :=
          ⟨heq.symm ▸ le_of_lt (TimeInterval.ts_lt_of_te_eq hjte), hgt⟩
        exact hj.2.2 n hjte (hi.1 hmem)
  · right
    cases hjte : j.te with
    | top =>
      have hmem : i.ts - 1 ∈ j.toHalfOpenSet :=
        ⟨by omega, by rw [hjte]; exact WithTop.coe_lt_top _⟩
      exact absurd (hj.1 hmem) (hi.2.1 (by omega))
    | coe n =>
      by_contra hnot
      have hge : i.ts ≤ n := ENat.natCast_le_natCast.mp (not_lt.mp hnot)
      by_cases heqn : i.ts = n
      · have hmem : n ∈ i.toHalfOpenSet := heqn ▸ i.ts_mem_toHalfOpenSet
        exact hj.2.2 n hjte (hi.1 hmem)
      · have hmem : i.ts - 1 ∈ j.toHalfOpenSet :=
          ⟨by omega, by rw [hjte]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
        exact hi.2.1 (by omega) (hj.1 hmem)

/-! ### First-Order Terms and Predicate Signatures (`sec:language`, lines 184–200) -/

/-- Terms of the temporal phenomena language: variables or constants (lines 193–197). -/
inductive Term (Var : Type u) (Const : Type v) where
  /-- A variable term. -/
  | var (x : Var)
  /-- A constant term. -/
  | const (c : Const)
  deriving DecidableEq

/-- Substitute constants for variables in a term according to a variable assignment `σ`. -/
def Term.eval {Var : Type u} {Const : Type v} (σ : Var → Const) : Term Var Const → Const
  | .var x => σ x
  | .const c => c

@[simp] theorem Term.eval_var {Var : Type u} {Const : Type v} (σ : Var → Const) (x : Var) :
    Term.eval σ (.var x) = σ x := by rfl

@[simp] theorem Term.eval_const {Var : Type u} {Const : Type v} (σ : Var → Const) (c : Const) :
    Term.eval σ (.const c) = c := by rfl

/-- A typed predicate signature specifying event, state, and dynamic predicate symbols and their
arities (lines 186, 199). -/
structure PredSignature where
  /-- Event predicate symbols (instantaneous). -/
  EventSym : Type u
  /-- State predicate symbols (durative, disjoint maximal intervals). -/
  StateSym : Type v
  /-- Dynamic temporal phenomenon predicate symbols (durative, possibly non-disjoint intervals). -/
  DynamicSym : Type w
  /-- Arity of each event predicate symbol. -/
  eventArity : EventSym → ℕ
  /-- Arity of each state predicate symbol. -/
  stateArity : StateSym → ℕ
  /-- Arity of each dynamic predicate symbol. -/
  dynamicArity : DynamicSym → ℕ

/-- An atomic predicate application `P(a₁, ..., aₙ)` for a symbol `P` of arity `arity P`. -/
@[ext]
structure Atom {Sym : Type u} (arity : Sym → ℕ) (Arg : Type v) where
  /-- Predicate symbol `P`. -/
  sym : Sym
  /-- Argument tuple `(a₁, ..., aₙ)`. -/
  args : Fin (arity sym) → Arg

/-- Ground an atom over `Term Var Const` under a variable assignment `σ`. -/
@[expose] def Atom.ground {Sym : Type u} {arity : Sym → ℕ} {Var Const : Type*}
    (σ : Var → Const) (a : Atom arity (Term Var Const)) : Atom arity Const where
  sym := a.sym
  args i := Term.eval σ (a.args i)

@[simp] theorem Atom.ground_sym {Sym : Type u} {arity : Sym → ℕ} {Var Const : Type*}
    (σ : Var → Const) (a : Atom arity (Term Var Const)) :
    (a.ground σ).sym = a.sym := rfl

@[simp] theorem Atom.ground_args {Sym : Type u} {arity : Sym → ℕ} {Var Const : Type*}
    (σ : Var → Const) (a : Atom arity (Term Var Const)) (i : Fin (arity a.sym)) :
    (a.ground σ).args i = Term.eval σ (a.args i) := rfl

/-! ### Three-Sorted Syntax & EBNF Grammar (`sec:language` §2.1, `sec:grammar` §2.2) -/

mutual
  /-- Instantaneous formulae `Φ^{·}` (lines 201–209, `⟨instantExpression⟩` in `eq:ebnf-all`). -/
  inductive InstantFormula (E : Type u) (S : Type v) where
    /-- Atomic event predicate `P(a₁, ..., aₙ)`. -/
    | atom (p : E)
    /-- Boolean negation `¬ φ`. -/
    | neg (φ : InstantFormula E S)
    /-- Boolean conjunction `φ ∧ ψ`. -/
    | and (φ ψ : InstantFormula E S)
    /-- Boolean disjunction `φ ∨ ψ`. -/
    | or (φ ψ : InstantFormula E S)
    /-- Starting instant `start(φ)` of a state formula `φ ∈ Φ⁻`. -/
    | start (φ : StateFormula E S)
    /-- Ending instant `end(φ)` of a state formula `φ ∈ Φ⁻`. -/
    | endOf (φ : StateFormula E S)

  /-- State formulae `Φ⁻` (lines 210–215, `⟨intervalOperation⟩` in `eq:ebnf-all`). -/
  inductive StateFormula (E : Type u) (S : Type v) where
    /-- Atomic state predicate `P(a₁, ..., aₙ)`. -/
    | atom (p : S)
    /-- Maximal range `φ ↣ ψ` between instantaneous formulae `φ, ψ ∈ Φ^{·}`. -/
    | maxRange (φ ψ : InstantFormula E S)
    /-- Temporal union `φ ⊔ ψ`. -/
    | tUnion (φ ψ : StateFormula E S)
    /-- Temporal intersection `φ ⊓ ψ`. -/
    | tInter (φ ψ : StateFormula E S)
    /-- Temporal complement / difference `φ \ ψ`. -/
    | tDiff (φ ψ : StateFormula E S)
end

mutual
  /-- Interval expressions `Φ⁻ ∪ Φ^=` (`⟨intervalExpression⟩` in `eq:ebnf-all`, line 248). -/
  inductive IntervalFormula (E : Type u) (S : Type v) (D : Type w) where
    /-- State formula in `Φ⁻`. -/
    | state (φ : StateFormula E S)
    /-- Dynamic formula in `Φ^=`. -/
    | dynamic (φ : DynamicFormula E S D)

  /-- General temporal expressions `Φ^{·} ∪ Φ⁻ ∪ Φ^=` (`⟨temporalExpression⟩`, line 244). -/
  inductive TemporalFormula (E : Type u) (S : Type v) (D : Type w) where
    /-- Instantaneous formula in `Φ^{·}`. -/
    | instant (φ : InstantFormula E S)
    /-- Interval formula in `Φ⁻ ∪ Φ^=`. -/
    | interval (φ : IntervalFormula E S D)

  /-- Dynamic temporal phenomenon formulae `Φ^=` (lines 216–230, `⟨intervalRelation⟩`). -/
  inductive DynamicFormula (E : Type u) (S : Type v) (D : Type w) where
    /-- Atomic dynamic phenomenon predicate `P(a₁, ..., aₙ)`. -/
    | atom (p : D)
    /-- Allen `meets` relation on `Φ⁻ ∪ Φ^=`. -/
    | meets (φ ψ : IntervalFormula E S D)
    /-- Allen `overlaps` relation on `Φ⁻ ∪ Φ^=`. -/
    | overlaps (φ ψ : IntervalFormula E S D)
    /-- Allen `equals` relation on `Φ⁻ ∪ Φ^=`. -/
    | equals (φ ψ : IntervalFormula E S D)
    /-- Allen `finishes` relation on `(Φ^{·} ∪ Φ⁻ ∪ Φ^=) × (Φ⁻ ∪ Φ^=)`. -/
    | finishes (φ : TemporalFormula E S D) (ψ : IntervalFormula E S D)
    /-- Allen `starts` relation on `(Φ^{·} ∪ Φ⁻ ∪ Φ^=) × (Φ⁻ ∪ Φ^=)`. -/
    | starts (φ : TemporalFormula E S D) (ψ : IntervalFormula E S D)
    /-- Allen `contains` relation on `(Φ⁻ ∪ Φ^=) × (Φ^{·} ∪ Φ⁻ ∪ Φ^=)`. -/
    | contains (φ : IntervalFormula E S D) (ψ : TemporalFormula E S D)
    /-- Contiguous Allen `before` relation on `(Φ^{·} ∪ Φ⁻ ∪ Φ^=)²`. -/
    | before (φ ψ : TemporalFormula E S D)
end

/-! ### Phenomenon Definitions & Dependency Extraction (`sec:grammar`, lines 261–270) -/

/-- A temporal phenomenon identifier, partitioned into events, states, and dynamic phenomena. -/
inductive Phenomenon (E : Type u) (S : Type v) (D : Type w) where
  /-- An event predicate. -/
  | event (p : E)
  /-- A state predicate. -/
  | state (p : S)
  /-- A dynamic temporal phenomenon predicate. -/
  | dynamic (p : D)
  deriving DecidableEq

/-- A user definition of an event, state, or dynamic temporal phenomenon (`eq:ebnf-all`,
lines 261–265). -/
inductive PhenomenonDef (E : Type u) (S : Type v) (D : Type w) where
  /-- `event P : φ.` where `φ ∈ Φ^{·}`. -/
  | eventDef (head : E) (body : InstantFormula E S)
  /-- `state P : φ.` where `φ ∈ Φ⁻`. -/
  | stateDef (head : S) (body : StateFormula E S)
  /-- `dynamic P : φ.` where `φ ∈ Φ^=`. -/
  | dynamicDef (head : D) (body : DynamicFormula E S D)

/-- The phenomenon identifier defined by a `PhenomenonDef`. -/
def PhenomenonDef.head {E : Type u} {S : Type v} {D : Type w} :
    PhenomenonDef E S D → Phenomenon E S D
  | .eventDef p _ => .event p
  | .stateDef p _ => .state p
  | .dynamicDef p _ => .dynamic p

@[simp] theorem PhenomenonDef.head_eventDef {E : Type u} {S : Type v} {D : Type w}
    (p : E) (body : InstantFormula E S) :
    (PhenomenonDef.eventDef (D := D) p body).head = .event p := by rfl

@[simp] theorem PhenomenonDef.head_stateDef {E : Type u} {S : Type v} {D : Type w}
    (p : S) (body : StateFormula E S) :
    (PhenomenonDef.stateDef (D := D) p body).head = .state p := by rfl

@[simp] theorem PhenomenonDef.head_dynamicDef {E : Type u} {S : Type v} {D : Type w}
    (p : D) (body : DynamicFormula E S D) :
    (PhenomenonDef.dynamicDef p body).head = .dynamic p := by rfl

mutual
  /-- List of atomic phenomena occurring as subformulae of an instantaneous formula. -/
  def InstantFormula.deps {E : Type u} {S : Type v} {D : Type w} :
      InstantFormula E S → List (Phenomenon E S D)
    | .atom p => [.event p]
    | .neg φ => φ.deps
    | .and φ ψ => φ.deps ++ ψ.deps
    | .or φ ψ => φ.deps ++ ψ.deps
    | .start φ => φ.deps
    | .endOf φ => φ.deps

  /-- List of atomic phenomena occurring as subformulae of a state formula. -/
  def StateFormula.deps {E : Type u} {S : Type v} {D : Type w} :
      StateFormula E S → List (Phenomenon E S D)
    | .atom p => [.state p]
    | .maxRange φ ψ => φ.deps ++ ψ.deps
    | .tUnion φ ψ => φ.deps ++ ψ.deps
    | .tInter φ ψ => φ.deps ++ ψ.deps
    | .tDiff φ ψ => φ.deps ++ ψ.deps
end

mutual
  /-- List of atomic phenomena occurring as subformulae of an interval formula. -/
  def IntervalFormula.deps {E : Type u} {S : Type v} {D : Type w} :
      IntervalFormula E S D → List (Phenomenon E S D)
    | .state φ => φ.deps
    | .dynamic φ => φ.deps

  /-- List of atomic phenomena occurring as subformulae of a temporal formula. -/
  def TemporalFormula.deps {E : Type u} {S : Type v} {D : Type w} :
      TemporalFormula E S D → List (Phenomenon E S D)
    | .instant φ => φ.deps
    | .interval φ => φ.deps

  /-- List of atomic phenomena occurring as subformulae of a dynamic formula. -/
  def DynamicFormula.deps {E : Type u} {S : Type v} {D : Type w} :
      DynamicFormula E S D → List (Phenomenon E S D)
    | .atom p => [.dynamic p]
    | .meets φ ψ => φ.deps ++ ψ.deps
    | .overlaps φ ψ => φ.deps ++ ψ.deps
    | .equals φ ψ => φ.deps ++ ψ.deps
    | .finishes φ ψ => φ.deps ++ ψ.deps
    | .starts φ ψ => φ.deps ++ ψ.deps
    | .contains φ ψ => φ.deps ++ ψ.deps
    | .before φ ψ => φ.deps ++ ψ.deps
end

/-- Direct phenomenon dependencies of a phenomenon definition. -/
def PhenomenonDef.deps {E : Type u} {S : Type v} {D : Type w} :
    PhenomenonDef E S D → List (Phenomenon E S D)
  | .eventDef _ body => body.deps
  | .stateDef _ body => body.deps
  | .dynamicDef _ body => body.deps

section DepsAPI

variable {E : Type u} {S : Type v} {D : Type w}

@[simp] theorem InstantFormula.deps_atom (p : E) :
    (InstantFormula.atom (S := S) p).deps (D := D) = [.event p] := by rfl
@[simp] theorem InstantFormula.deps_neg (φ : InstantFormula E S) :
    φ.neg.deps (D := D) = φ.deps := by rfl
@[simp] theorem InstantFormula.deps_and (φ ψ : InstantFormula E S) :
    (φ.and ψ).deps (D := D) = φ.deps ++ ψ.deps := by rfl
@[simp] theorem InstantFormula.deps_or (φ ψ : InstantFormula E S) :
    (φ.or ψ).deps (D := D) = φ.deps ++ ψ.deps := by rfl
@[simp] theorem InstantFormula.deps_start (φ : StateFormula E S) :
    (InstantFormula.start φ).deps (D := D) = φ.deps := by rfl
@[simp] theorem InstantFormula.deps_endOf (φ : StateFormula E S) :
    (InstantFormula.endOf φ).deps (D := D) = φ.deps := by rfl

@[simp] theorem StateFormula.deps_atom (p : S) :
    (StateFormula.atom (E := E) p).deps (D := D) = [.state p] := by rfl
@[simp] theorem StateFormula.deps_maxRange (φ ψ : InstantFormula E S) :
    (StateFormula.maxRange φ ψ).deps (D := D) = φ.deps ++ ψ.deps := by rfl
@[simp] theorem StateFormula.deps_tUnion (φ ψ : StateFormula E S) :
    (φ.tUnion ψ).deps (D := D) = φ.deps ++ ψ.deps := by rfl
@[simp] theorem StateFormula.deps_tInter (φ ψ : StateFormula E S) :
    (φ.tInter ψ).deps (D := D) = φ.deps ++ ψ.deps := by rfl
@[simp] theorem StateFormula.deps_tDiff (φ ψ : StateFormula E S) :
    (φ.tDiff ψ).deps (D := D) = φ.deps ++ ψ.deps := by rfl

@[simp] theorem IntervalFormula.deps_state (φ : StateFormula E S) :
    (IntervalFormula.state (D := D) φ).deps = φ.deps := by rfl
@[simp] theorem IntervalFormula.deps_dynamic (φ : DynamicFormula E S D) :
    (IntervalFormula.dynamic φ).deps = φ.deps := by rfl
@[simp] theorem TemporalFormula.deps_instant (φ : InstantFormula E S) :
    (TemporalFormula.instant (D := D) φ).deps = φ.deps := by rfl
@[simp] theorem TemporalFormula.deps_interval (φ : IntervalFormula E S D) :
    (TemporalFormula.interval φ).deps = φ.deps := by rfl

@[simp] theorem DynamicFormula.deps_atom (p : D) :
    (DynamicFormula.atom (E := E) (S := S) p).deps = [.dynamic p] := by rfl
@[simp] theorem DynamicFormula.deps_meets (φ ψ : IntervalFormula E S D) :
    (DynamicFormula.meets φ ψ).deps = φ.deps ++ ψ.deps := by rfl
@[simp] theorem DynamicFormula.deps_overlaps (φ ψ : IntervalFormula E S D) :
    (DynamicFormula.overlaps φ ψ).deps = φ.deps ++ ψ.deps := by rfl
@[simp] theorem DynamicFormula.deps_equals (φ ψ : IntervalFormula E S D) :
    (DynamicFormula.equals φ ψ).deps = φ.deps ++ ψ.deps := by rfl
@[simp] theorem DynamicFormula.deps_finishes (φ : TemporalFormula E S D)
    (ψ : IntervalFormula E S D) :
    (DynamicFormula.finishes φ ψ).deps = φ.deps ++ ψ.deps := by rfl
@[simp] theorem DynamicFormula.deps_starts (φ : TemporalFormula E S D)
    (ψ : IntervalFormula E S D) :
    (DynamicFormula.starts φ ψ).deps = φ.deps ++ ψ.deps := by rfl
@[simp] theorem DynamicFormula.deps_contains (φ : IntervalFormula E S D)
    (ψ : TemporalFormula E S D) :
    (DynamicFormula.contains φ ψ).deps = φ.deps ++ ψ.deps := by rfl
@[simp] theorem DynamicFormula.deps_before (φ ψ : TemporalFormula E S D) :
    (DynamicFormula.before φ ψ).deps = φ.deps ++ ψ.deps := by rfl

@[simp] theorem PhenomenonDef.deps_eventDef (p : E) (body : InstantFormula E S) :
    (PhenomenonDef.eventDef (D := D) p body).deps = body.deps := by rfl
@[simp] theorem PhenomenonDef.deps_stateDef (p : S) (body : StateFormula E S) :
    (PhenomenonDef.stateDef (D := D) p body).deps = body.deps := by rfl
@[simp] theorem PhenomenonDef.deps_dynamicDef (p : D) (body : DynamicFormula E S D) :
    (PhenomenonDef.dynamicDef p body).deps = body.deps := by rfl

end DepsAPI

/-! ### Semantic Operators on Time Instant and Interval Sets (`sec:semantics`, lines 294–425) -/

/-- Repaired declarative semantics of maximal range `φ ↣ ψ` (Section 2.3, lines 297–305):
holds at `[ts, te]` (finite) iff `ts ∈ P`, `te ∈ Q \ P` with `ts < te`, every earlier `ts' < ts`
in `P` is terminated by some `te' ∈ (ts', ts)` in `Q \ P`, and no `te'' ∈ (ts, te)` lies in
`Q \ P`; holds at `[ts, ∞)` iff `ts ∈ P`, every earlier `ts' < ts` in `P` is terminated before
`ts`, and no `te > ts` lies in `Q \ P`. -/
def maxRangeSet (P Q : Set ℕ) : Set TimeInterval :=
  {i : TimeInterval |
    i.ts ∈ P ∧
    (∀ ts' : ℕ, ts' < i.ts → ts' ∈ P →
      ∃ te' : ℕ, ts' < te' ∧ te' < i.ts ∧ te' ∈ Q ∧ te' ∉ P) ∧
    match i.te with
    | (te : ℕ) =>
      te ∈ Q ∧ te ∉ P ∧
      ∀ te'' : ℕ, i.ts < te'' → te'' < te → ¬ (te'' ∈ Q ∧ te'' ∉ P)
    | ⊤ =>
      ∀ te : ℕ, i.ts < te → ¬ (te ∈ Q ∧ te ∉ P)}

theorem mem_maxRangeSet_iff (P Q : Set ℕ) (i : TimeInterval) :
    i ∈ maxRangeSet P Q ↔
      i.ts ∈ P ∧
      (∀ ts' : ℕ, ts' < i.ts → ts' ∈ P →
        ∃ te' : ℕ, ts' < te' ∧ te' < i.ts ∧ te' ∈ Q ∧ te' ∉ P) ∧
      match i.te with
      | (te : ℕ) =>
        te ∈ Q ∧ te ∉ P ∧
        ∀ te'' : ℕ, i.ts < te'' → te'' < te → ¬ (te'' ∈ Q ∧ te'' ∉ P)
      | ⊤ =>
        ∀ te : ℕ, i.ts < te → ¬ (te ∈ Q ∧ te ∉ P) := by
  rfl

/-- Literal Condition 3 wording of maximal range `φ ↣ ψ` in `main.tex:301` (with conjunction
`ts' ∈ P ∧ te' ∈ Q \ P` universally quantified over all `ts' ∈ [0, ts)`), retained to state and
prove the discrepancy theorem in `Semantics.lean`. -/
def maxRangeSetLiteral (P Q : Set ℕ) : Set TimeInterval :=
  {i : TimeInterval |
    i.ts ∈ P ∧
    (∀ ts' : ℕ, ts' < i.ts →
      ∃ te' : ℕ, ts' < te' ∧ te' < i.ts ∧ ts' ∈ P ∧ te' ∈ Q ∧ te' ∉ P) ∧
    match i.te with
    | (te : ℕ) =>
      te ∈ Q ∧ te ∉ P ∧
      ∀ te'' : ℕ, i.ts < te'' → te'' < te → ¬ (te'' ∈ Q ∧ te'' ∉ P)
    | ⊤ =>
      ∀ te : ℕ, i.ts < te → ¬ (te ∈ Q ∧ te ∉ P)}

theorem mem_maxRangeSetLiteral_iff (P Q : Set ℕ) (i : TimeInterval) :
    i ∈ maxRangeSetLiteral P Q ↔
      i.ts ∈ P ∧
      (∀ ts' : ℕ, ts' < i.ts →
        ∃ te' : ℕ, ts' < te' ∧ te' < i.ts ∧ ts' ∈ P ∧ te' ∈ Q ∧ te' ∉ P) ∧
      match i.te with
      | (te : ℕ) =>
        te ∈ Q ∧ te ∉ P ∧
        ∀ te'' : ℕ, i.ts < te'' → te'' < te → ¬ (te'' ∈ Q ∧ te'' ∉ P)
      | ⊤ =>
        ∀ te : ℕ, i.ts < te → ¬ (te ∈ Q ∧ te ∉ P) := by
  rfl

/-- Repaired declarative semantics of temporal union `φ ⊔ ψ` (lines 306–316, Algorithm 3):
the maximal contiguous intervals of `pointsOf A ∪ pointsOf B`. -/
def tUnionSet (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval | IsMaximalInterval (pointsOf A ∪ pointsOf B) i}

theorem mem_tUnionSet_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ tUnionSet A B ↔ IsMaximalInterval (pointsOf A ∪ pointsOf B) i := by
  rfl

/-- Literal wording of temporal union `φ ⊔ ψ` in `main.tex:306-315`, where condition (3) and the
singleton branch forbid any interval `i_γ` satisfying `φ` or `ψ` that contains `ts` or `te`
(including the witness interval itself). Retained for the counterexample theorem in
`Semantics.lean`. -/
def tUnionSetLiteral (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    i.IsFinite ∧
    ((∃ (k : ℕ) (hk : 1 < k) (seq : Fin k → TimeInterval),
        (seq ⟨0, by omega⟩).ts = i.ts ∧
        (seq ⟨k - 1, by omega⟩).te = i.te ∧
        (∀ α : ℕ, (hα : α + 1 < k) →
          ∃ teα : ℕ, (seq ⟨α, by omega⟩).te = teα ∧
            teα ∈ (seq ⟨α + 1, hα⟩).toClosedSet ∧
            (seq ⟨α, by omega⟩).ts < (seq ⟨α + 1, hα⟩).ts ∧
            (seq ⟨α, by omega⟩).te < (seq ⟨α + 1, hα⟩).te) ∧
        (∀ β : Fin k, seq β ∈ A ∨ seq β ∈ B) ∧
        ¬ ∃ iγ : TimeInterval, (iγ ∈ A ∨ iγ ∈ B) ∧
          (i.ts ∈ iγ.toClosedSet ∨ ∃ te : ℕ, i.te = te ∧ te ∈ iγ.toClosedSet)) ∨
     ((i ∈ A ∨ i ∈ B) ∧
      ¬ ∃ iγ : TimeInterval, (iγ ∈ A ∨ iγ ∈ B) ∧
        (i.ts ∈ iγ.toClosedSet ∨ ∃ te : ℕ, i.te = te ∧ te ∈ iγ.toClosedSet)))}

theorem mem_tUnionSetLiteral_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ tUnionSetLiteral A B ↔
      i.IsFinite ∧
      ((∃ (k : ℕ) (hk : 1 < k) (seq : Fin k → TimeInterval),
          (seq ⟨0, by omega⟩).ts = i.ts ∧
          (seq ⟨k - 1, by omega⟩).te = i.te ∧
          (∀ α : ℕ, (hα : α + 1 < k) →
            ∃ teα : ℕ, (seq ⟨α, by omega⟩).te = teα ∧
              teα ∈ (seq ⟨α + 1, hα⟩).toClosedSet ∧
              (seq ⟨α, by omega⟩).ts < (seq ⟨α + 1, hα⟩).ts ∧
              (seq ⟨α, by omega⟩).te < (seq ⟨α + 1, hα⟩).te) ∧
          (∀ β : Fin k, seq β ∈ A ∨ seq β ∈ B) ∧
          ¬ ∃ iγ : TimeInterval, (iγ ∈ A ∨ iγ ∈ B) ∧
            (i.ts ∈ iγ.toClosedSet ∨ ∃ te : ℕ, i.te = te ∧ te ∈ iγ.toClosedSet)) ∨
       ((i ∈ A ∨ i ∈ B) ∧
        ¬ ∃ iγ : TimeInterval, (iγ ∈ A ∨ iγ ∈ B) ∧
          (i.ts ∈ iγ.toClosedSet ∨ ∃ te : ℕ, i.te = te ∧ te ∈ iγ.toClosedSet))) := by
  rfl

/-- Declarative semantics of temporal intersection `φ ⊓ ψ` (line 318, Figure 2):
the maximal contiguous intervals of `pointsOf A ∩ pointsOf B`. -/
def tInterSet (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval | IsMaximalInterval (pointsOf A ∩ pointsOf B) i}

theorem mem_tInterSet_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ tInterSet A B ↔ IsMaximalInterval (pointsOf A ∩ pointsOf B) i := by
  rfl

/-- Declarative semantics of temporal complement `φ \ ψ` (line 317, Figure 2):
the maximal contiguous intervals of `pointsOf A \ pointsOf B`. -/
def tDiffSet (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval | IsMaximalInterval (pointsOf A \ pointsOf B) i}

theorem mem_tDiffSet_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ tDiffSet A B ↔ IsMaximalInterval (pointsOf A \ pointsOf B) i := by
  rfl

/-- Literal closed-interval interpretation of temporal difference `φ \ ψ` (`main.tex:317`),
requiring closed-set disjointness `i.toClosedSet ∩ j.toClosedSet = ∅` for all `j ∈ B`.
Retained for the Figure 2 comparison theorem in `Semantics.lean`. -/
def tDiffSetClosed (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    (∃ i' ∈ A, i.toClosedSet ⊆ i'.toClosedSet) ∧
    (∀ j ∈ B, Disjoint i.toClosedSet j.toClosedSet) ∧
    ∀ k : TimeInterval,
      (∃ i' ∈ A, k.toClosedSet ⊆ i'.toClosedSet) →
      (∀ j ∈ B, Disjoint k.toClosedSet j.toClosedSet) →
      i.toClosedSet ⊆ k.toClosedSet → k = i}

theorem mem_tDiffSetClosed_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ tDiffSetClosed A B ↔
      (∃ i' ∈ A, i.toClosedSet ⊆ i'.toClosedSet) ∧
      (∀ j ∈ B, Disjoint i.toClosedSet j.toClosedSet) ∧
      ∀ k : TimeInterval,
        (∃ i' ∈ A, k.toClosedSet ⊆ i'.toClosedSet) →
        (∀ j ∈ B, Disjoint k.toClosedSet j.toClosedSet) →
        i.toClosedSet ⊆ k.toClosedSet → k = i := by
  rfl

/-- Starting instants `start(φ)` of intervals where `φ ∈ Φ⁻` holds (line 287). -/
def startSet (A : Set TimeInterval) : Set ℕ :=
  {t : ℕ | ∃ te : ℕ, ∃ h : t < te, TimeInterval.finite t te h ∈ A}

theorem mem_startSet_iff (A : Set TimeInterval) (t : ℕ) :
    t ∈ startSet A ↔ ∃ (te : ℕ) (h : t < te), TimeInterval.finite t te h ∈ A := by
  rfl

/-- Ending instants `end(φ)` of finite intervals where `φ ∈ Φ⁻` holds (line 288). -/
def endSet (A : Set TimeInterval) : Set ℕ :=
  {t : ℕ | ∃ ts : ℕ, ∃ h : ts < t, TimeInterval.finite ts t h ∈ A}

theorem mem_endSet_iff (A : Set TimeInterval) (t : ℕ) :
    t ∈ endSet A ↔ ∃ (ts : ℕ) (h : ts < t), TimeInterval.finite ts t h ∈ A := by
  rfl

/-- Contiguous `before` (interval–interval, lines 337–340). -/
def beforeII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a b : ℕ) (ha : i.ts < a) (hb : b < te),
        a < b ∧
        TimeInterval.finite i.ts a ha ∈ A ∧
        TimeInterval.finite b te hb ∈ B ∧
        (¬ ∃ (ts' a' : ℕ) (h' : ts' < a'),
          TimeInterval.finite ts' a' h' ∈ A ∧ a < a' ∧ a' < b) ∧
        (¬ ∃ (b' te' : ℕ) (h' : b' < te'),
          TimeInterval.finite b' te' h' ∈ B ∧ a < b' ∧ b' < b)}

theorem mem_beforeII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ beforeII A B ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a b : ℕ) (ha : i.ts < a) (hb : b < te),
          a < b ∧
          TimeInterval.finite i.ts a ha ∈ A ∧
          TimeInterval.finite b te hb ∈ B ∧
          (¬ ∃ (ts' a' : ℕ) (h' : ts' < a'),
            TimeInterval.finite ts' a' h' ∈ A ∧ a < a' ∧ a' < b) ∧
          (¬ ∃ (b' te' : ℕ) (h' : b' < te'),
            TimeInterval.finite b' te' h' ∈ B ∧ a < b' ∧ b' < b) := by
  rfl

/-- Contiguous `before` (instant–interval, lines 345–349). -/
def beforePI (P : Set ℕ) (B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a : ℕ) (ha : a < te),
        i.ts < a ∧
        i.ts ∈ P ∧
        TimeInterval.finite a te ha ∈ B ∧
        (¬ ∃ ts' : ℕ, ts' ∈ P ∧ i.ts < ts' ∧ ts' < a) ∧
        (¬ ∃ (a' te' : ℕ) (h' : a' < te'),
          TimeInterval.finite a' te' h' ∈ B ∧ i.ts < a' ∧ a' < a)}

theorem mem_beforePI_iff (P : Set ℕ) (B : Set TimeInterval) (i : TimeInterval) :
    i ∈ beforePI P B ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a : ℕ) (ha : a < te),
          i.ts < a ∧
          i.ts ∈ P ∧
          TimeInterval.finite a te ha ∈ B ∧
          (¬ ∃ ts' : ℕ, ts' ∈ P ∧ i.ts < ts' ∧ ts' < a) ∧
          (¬ ∃ (a' te' : ℕ) (h' : a' < te'),
            TimeInterval.finite a' te' h' ∈ B ∧ i.ts < a' ∧ a' < a) := by
  rfl

/-- Contiguous `before` (interval–instant, lines 353–357). -/
def beforeIP (A : Set TimeInterval) (Q : Set ℕ) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a : ℕ) (ha : i.ts < a),
        a < te ∧
        TimeInterval.finite i.ts a ha ∈ A ∧
        te ∈ Q ∧
        (¬ ∃ (ts' a' : ℕ) (h' : ts' < a'),
          TimeInterval.finite ts' a' h' ∈ A ∧ a < a' ∧ a' < te) ∧
        (¬ ∃ te' : ℕ, te' ∈ Q ∧ a < te' ∧ te' < te)}

theorem mem_beforeIP_iff (A : Set TimeInterval) (Q : Set ℕ) (i : TimeInterval) :
    i ∈ beforeIP A Q ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a : ℕ) (ha : i.ts < a),
          a < te ∧
          TimeInterval.finite i.ts a ha ∈ A ∧
          te ∈ Q ∧
          (¬ ∃ (ts' a' : ℕ) (h' : ts' < a'),
            TimeInterval.finite ts' a' h' ∈ A ∧ a < a' ∧ a' < te) ∧
          (¬ ∃ te' : ℕ, te' ∈ Q ∧ a < te' ∧ te' < te) := by
  rfl

/-- Contiguous `before` (instant–instant, lines 361–365). -/
def beforePP (P Q : Set ℕ) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      i.ts ∈ P ∧
      te ∈ Q ∧
      (¬ ∃ ts' : ℕ, ts' ∈ P ∧ i.ts < ts' ∧ ts' < te) ∧
      (¬ ∃ te' : ℕ, te' ∈ Q ∧ i.ts < te' ∧ te' < te)}

theorem mem_beforePP_iff (P Q : Set ℕ) (i : TimeInterval) :
    i ∈ beforePP P Q ↔
      ∃ (te : ℕ), i.te = te ∧
        i.ts ∈ P ∧
        te ∈ Q ∧
        (¬ ∃ ts' : ℕ, ts' ∈ P ∧ i.ts < ts' ∧ ts' < te) ∧
        (¬ ∃ te' : ℕ, te' ∈ Q ∧ i.ts < te' ∧ te' < te) := by
  rfl

/-- Allen `meets` (interval–interval, line 371). -/
def meetsII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a : ℕ) (ha : i.ts < a) (hb : a < te),
        TimeInterval.finite i.ts a ha ∈ A ∧
        TimeInterval.finite a te hb ∈ B}

theorem mem_meetsII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ meetsII A B ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a : ℕ) (ha : i.ts < a) (hb : a < te),
          TimeInterval.finite i.ts a ha ∈ A ∧
          TimeInterval.finite a te hb ∈ B := by
  rfl

/-- Allen `overlaps` (interval–interval, line 375). -/
def overlapsII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a b : ℕ) (ha : i.ts < a) (hb : b < te),
        i.ts < b ∧ b < a ∧ a < te ∧
        TimeInterval.finite i.ts a ha ∈ A ∧
        TimeInterval.finite b te hb ∈ B}

theorem mem_overlapsII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ overlapsII A B ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a b : ℕ) (ha : i.ts < a) (hb : b < te),
          i.ts < b ∧ b < a ∧ a < te ∧
          TimeInterval.finite i.ts a ha ∈ A ∧
          TimeInterval.finite b te hb ∈ B := by
  rfl

/-- Allen `finishes` (interval–interval, line 384). -/
def finishesII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a : ℕ) (ha : a < te),
        i.ts < a ∧
        TimeInterval.finite a te ha ∈ A ∧
        i ∈ B}

theorem mem_finishesII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ finishesII A B ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a : ℕ) (ha : a < te),
          i.ts < a ∧
          TimeInterval.finite a te ha ∈ A ∧
          i ∈ B := by
  rfl

/-- Allen `finishes` (instant–interval, line 388). -/
def finishesPI (P : Set ℕ) (B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧ te ∈ P ∧ i ∈ B}

theorem mem_finishesPI_iff (P : Set ℕ) (B : Set TimeInterval) (i : TimeInterval) :
    i ∈ finishesPI P B ↔
      ∃ (te : ℕ), i.te = te ∧ te ∈ P ∧ i ∈ B := by
  rfl

/-- Allen `starts` (interval–interval, line 398). -/
def startsII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      ∃ (a : ℕ) (ha : i.ts < a),
        a < te ∧
        TimeInterval.finite i.ts a ha ∈ A ∧
        i ∈ B}

theorem mem_startsII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ startsII A B ↔
      ∃ (te : ℕ), i.te = te ∧
        ∃ (a : ℕ) (ha : i.ts < a),
          a < te ∧
          TimeInterval.finite i.ts a ha ∈ A ∧
          i ∈ B := by
  rfl

/-- Allen `starts` (instant–interval, line 402). -/
def startsPI (P : Set ℕ) (B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval | i.IsFinite ∧ i.ts ∈ P ∧ i ∈ B}

theorem mem_startsPI_iff (P : Set ℕ) (B : Set TimeInterval) (i : TimeInterval) :
    i ∈ startsPI P B ↔ i.IsFinite ∧ i.ts ∈ P ∧ i ∈ B := by
  rfl

/-- Allen `equals` (interval–interval, line 410). -/
def equalsII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval | i.IsFinite ∧ i ∈ A ∧ i ∈ B}

theorem mem_equalsII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ equalsII A B ↔ i.IsFinite ∧ i ∈ A ∧ i ∈ B := by
  rfl

/-- Allen `contains` (interval–interval, line 419). -/
def containsII (A B : Set TimeInterval) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      i ∈ A ∧
      ∃ (a b : ℕ) (hab : a < b),
        i.ts < a ∧ b < te ∧ TimeInterval.finite a b hab ∈ B}

theorem mem_containsII_iff (A B : Set TimeInterval) (i : TimeInterval) :
    i ∈ containsII A B ↔
      ∃ (te : ℕ), i.te = te ∧
        i ∈ A ∧
        ∃ (a b : ℕ) (hab : a < b),
          i.ts < a ∧ b < te ∧ TimeInterval.finite a b hab ∈ B := by
  rfl

/-- Allen `contains` (interval–instant, line 423). -/
def containsIP (A : Set TimeInterval) (Q : Set ℕ) : Set TimeInterval :=
  {i : TimeInterval |
    ∃ (te : ℕ), i.te = te ∧
      i ∈ A ∧ ∃ a : ℕ, i.ts < a ∧ a < te ∧ a ∈ Q}

theorem mem_containsIP_iff (A : Set TimeInterval) (Q : Set ℕ) (i : TimeInterval) :
    i ∈ containsIP A Q ↔
      ∃ (te : ℕ), i.te = te ∧
        i ∈ A ∧ ∃ a : ℕ, i.ts < a ∧ a < te ∧ a ∈ Q := by
  rfl

/-! ### Models and Formula Satisfaction (`sec:semantics`, lines 277–425) -/

/-- A temporal model `𝓜 = ⟨T, I, <, V^{·}, V⁻, V^=⟩` over `T = ℕ` and `TimeInterval`
(line 277). -/
@[ext]
structure Model (E : Type u) (S : Type v) (D : Type w) where
  /-- Valuation of atomic event predicates `V^{·} : Φ^{·}_o → 2^T`. -/
  vInstant : E → Set ℕ
  /-- Valuation of atomic state predicates `V⁻ : Φ⁻_o → 2^I`. -/
  vState : S → Set TimeInterval
  /-- Valuation of atomic dynamic predicates `V^= : Φ^=_o → 2^I`. -/
  vDynamic : D → Set TimeInterval

/-- A model is well-formed if every atomic state predicate holds on disjoint maximal intervals
(lines 191, 695). -/
def Model.IsWellFormed {E : Type u} {S : Type v} {D : Type w} (M : Model E S D) : Prop :=
  ∀ p : S, IsDisjointMaximal (M.vState p)

theorem Model.isWellFormed_iff {E : Type u} {S : Type v} {D : Type w} (M : Model E S D) :
    M.IsWellFormed ↔ ∀ p : S, IsDisjointMaximal (M.vState p) := by
  rfl

mutual
  /-- Declarative evaluation of an instantaneous formula `φ ∈ Φ^{·}` in model `M`
  (lines 281–289). -/
  def evalInstant {E : Type u} {S : Type v} {D : Type w} (M : Model E S D) :
      InstantFormula E S → Set ℕ
    | .atom p => M.vInstant p
    | .neg φ => (evalInstant M φ)ᶜ
    | .and φ ψ => evalInstant M φ ∩ evalInstant M ψ
    | .or φ ψ => evalInstant M φ ∪ evalInstant M ψ
    | .start φ => startSet (evalState M φ)
    | .endOf φ => endSet (evalState M φ)

  /-- Declarative evaluation of a state formula `φ ∈ Φ⁻` in model `M` (lines 294–319). -/
  def evalState {E : Type u} {S : Type v} {D : Type w} (M : Model E S D) :
      StateFormula E S → Set TimeInterval
    | .atom p => M.vState p
    | .maxRange φ ψ => maxRangeSet (evalInstant M φ) (evalInstant M ψ)
    | .tUnion φ ψ => tUnionSet (evalState M φ) (evalState M ψ)
    | .tInter φ ψ => tInterSet (evalState M φ) (evalState M ψ)
    | .tDiff φ ψ => tDiffSet (evalState M φ) (evalState M ψ)
end

mutual
  /-- Declarative evaluation of an interval formula `φ ∈ Φ⁻ ∪ Φ^=` in model `M`. -/
  def evalInterval {E : Type u} {S : Type v} {D : Type w} (M : Model E S D) :
      IntervalFormula E S D → Set TimeInterval
    | .state φ => evalState M φ
    | .dynamic φ => evalDynamic M φ

  /-- Declarative evaluation of a dynamic formula `φ ∈ Φ^=` in model `M` (lines 323–425). -/
  def evalDynamic {E : Type u} {S : Type v} {D : Type w} (M : Model E S D) :
      DynamicFormula E S D → Set TimeInterval
    | .atom p => M.vDynamic p
    | .meets φ ψ => meetsII (evalInterval M φ) (evalInterval M ψ)
    | .overlaps φ ψ => overlapsII (evalInterval M φ) (evalInterval M ψ)
    | .equals φ ψ => equalsII (evalInterval M φ) (evalInterval M ψ)
    | .finishes (.instant φ) ψ => finishesPI (evalInstant M φ) (evalInterval M ψ)
    | .finishes (.interval φ) ψ => finishesII (evalInterval M φ) (evalInterval M ψ)
    | .starts (.instant φ) ψ => startsPI (evalInstant M φ) (evalInterval M ψ)
    | .starts (.interval φ) ψ => startsII (evalInterval M φ) (evalInterval M ψ)
    | .contains φ (.instant ψ) => containsIP (evalInterval M φ) (evalInstant M ψ)
    | .contains φ (.interval ψ) => containsII (evalInterval M φ) (evalInterval M ψ)
    | .before (.instant φ) (.instant ψ) => beforePP (evalInstant M φ) (evalInstant M ψ)
    | .before (.instant φ) (.interval ψ) => beforePI (evalInstant M φ) (evalInterval M ψ)
    | .before (.interval φ) (.instant ψ) => beforeIP (evalInterval M φ) (evalInstant M ψ)
    | .before (.interval φ) (.interval ψ) => beforeII (evalInterval M φ) (evalInterval M ψ)
end

/-! ### Semantic Equation Lemmas -/

section EvalAPI

variable {E : Type u} {S : Type v} {D : Type w} (M : Model E S D)

@[simp] theorem evalInstant_atom (p : E) : evalInstant M (.atom p) = M.vInstant p := by rfl
@[simp] theorem evalInstant_neg (φ : InstantFormula E S) :
    evalInstant M (.neg φ) = (evalInstant M φ)ᶜ := by rfl
@[simp] theorem evalInstant_and (φ ψ : InstantFormula E S) :
    evalInstant M (.and φ ψ) = evalInstant M φ ∩ evalInstant M ψ := by rfl
@[simp] theorem evalInstant_or (φ ψ : InstantFormula E S) :
    evalInstant M (.or φ ψ) = evalInstant M φ ∪ evalInstant M ψ := by rfl
@[simp] theorem evalInstant_start (φ : StateFormula E S) :
    evalInstant M (.start φ) = startSet (evalState M φ) := by rfl
@[simp] theorem evalInstant_endOf (φ : StateFormula E S) :
    evalInstant M (.endOf φ) = endSet (evalState M φ) := by rfl

@[simp] theorem evalState_atom (p : S) : evalState M (.atom p) = M.vState p := by rfl
@[simp] theorem evalState_maxRange (φ ψ : InstantFormula E S) :
    evalState M (.maxRange φ ψ) = maxRangeSet (evalInstant M φ) (evalInstant M ψ) := by rfl
@[simp] theorem evalState_tUnion (φ ψ : StateFormula E S) :
    evalState M (.tUnion φ ψ) = tUnionSet (evalState M φ) (evalState M ψ) := by rfl
@[simp] theorem evalState_tInter (φ ψ : StateFormula E S) :
    evalState M (.tInter φ ψ) = tInterSet (evalState M φ) (evalState M ψ) := by rfl
@[simp] theorem evalState_tDiff (φ ψ : StateFormula E S) :
    evalState M (.tDiff φ ψ) = tDiffSet (evalState M φ) (evalState M ψ) := by rfl

@[simp] theorem evalInterval_state (φ : StateFormula E S) :
    evalInterval M (.state φ) = evalState M φ := by rfl
@[simp] theorem evalInterval_dynamic (φ : DynamicFormula E S D) :
    evalInterval M (.dynamic φ) = evalDynamic M φ := by rfl

@[simp] theorem evalDynamic_atom (p : D) : evalDynamic M (.atom p) = M.vDynamic p := by rfl
@[simp] theorem evalDynamic_meets (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.meets φ ψ) = meetsII (evalInterval M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_overlaps (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.overlaps φ ψ) = overlapsII (evalInterval M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_equals (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.equals φ ψ) = equalsII (evalInterval M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_finishes_instant (φ : InstantFormula E S)
    (ψ : IntervalFormula E S D) :
    evalDynamic M (.finishes (.instant φ) ψ) =
      finishesPI (evalInstant M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_finishes_interval (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.finishes (.interval φ) ψ) =
      finishesII (evalInterval M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_starts_instant (φ : InstantFormula E S)
    (ψ : IntervalFormula E S D) :
    evalDynamic M (.starts (.instant φ) ψ) =
      startsPI (evalInstant M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_starts_interval (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.starts (.interval φ) ψ) =
      startsII (evalInterval M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_contains_instant (φ : IntervalFormula E S D)
    (ψ : InstantFormula E S) :
    evalDynamic M (.contains φ (.instant ψ)) =
      containsIP (evalInterval M φ) (evalInstant M ψ) := by rfl
@[simp] theorem evalDynamic_contains_interval (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.contains φ (.interval ψ)) =
      containsII (evalInterval M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_before_pp (φ ψ : InstantFormula E S) :
    evalDynamic M (.before (.instant φ) (.instant ψ)) =
      beforePP (evalInstant M φ) (evalInstant M ψ) := by rfl
@[simp] theorem evalDynamic_before_pi (φ : InstantFormula E S) (ψ : IntervalFormula E S D) :
    evalDynamic M (.before (.instant φ) (.interval ψ)) =
      beforePI (evalInstant M φ) (evalInterval M ψ) := by rfl
@[simp] theorem evalDynamic_before_ip (φ : IntervalFormula E S D) (ψ : InstantFormula E S) :
    evalDynamic M (.before (.interval φ) (.instant ψ)) =
      beforeIP (evalInterval M φ) (evalInstant M ψ) := by rfl
@[simp] theorem evalDynamic_before_ii (φ ψ : IntervalFormula E S D) :
    evalDynamic M (.before (.interval φ) (.interval ψ)) =
      beforeII (evalInterval M φ) (evalInterval M ψ) := by rfl

end EvalAPI

end Papers.arxiv_2108_13365
