module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Saucan, "Hypernetworks: From Posets to
   Geometry", arXiv:2101.06429, https://arxiv.org/abs/2101.06429. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Grade
public import Mathlib.Order.Grade
public import Papers.arxiv_2101_06429.Hypernetworks

import Mathlib.Tactic.FinCases

/-!
# Ranked Posets, Rank Uniqueness, Powersets, and Directed Acyclic Networks

Formalization of Section 2.2 ("Posets") of Emil Saucan, *Hypernetworks: From Posets to Geometry*
(`arXiv:2101.06429`).

We connect the paper's covering relation to Mathlib's `CovBy` (`q ⋖ p`), define `IsRankFunction`,
`IsRanked`, `posetRank`, rank levels `rankLevel`, and layer cardinalities `rankLevelCard`, prove
uniqueness of the rank function on finite partial orders and equivalence with `GradeMinOrder ℕ`,
establish the canonical powerset `(Finset α, ⊆)` ranking and hypernetwork subset embedding, and
formalize the reachability partial order of finite acyclic directed networks together with the exact
grading condition needed for it to be ranked.

## Main declarations

- `Papers.arxiv_2101_06429.covBy_iff_lt_and_not_exists_between`: covering characterization.
- `Papers.arxiv_2101_06429.IsRankFunction`, `Papers.arxiv_2101_06429.IsRanked`,
  `Papers.arxiv_2101_06429.rankFunction`, `Papers.arxiv_2101_06429.posetRank`,
  `Papers.arxiv_2101_06429.rankLevel`, `Papers.arxiv_2101_06429.rankLevelCard`: rank
  functions, ranked posets, poset rank, and rank layers.
- `Papers.arxiv_2101_06429.IsRankFunction.eq_of_finite`: uniqueness of rank functions on finite
  posets.
- `Papers.arxiv_2101_06429.IsRankFunction.strictMono_of_finite`,
  `Papers.arxiv_2101_06429.IsRankFunction.gradeMinOrder_of_finite`,
  `Papers.arxiv_2101_06429.isRankFunction_grade_of_gradeMinOrder`: equivalence between finite
  ranked posets and `GradeMinOrder ℕ`.
- `Papers.arxiv_2101_06429.isRankFunction_finset_card`,
  `Papers.arxiv_2101_06429.isRanked_finset`,
  `Papers.arxiv_2101_06429.Hypernetwork.hyperedgePoset`: canonical powerset ranking and
  subposet of hypernetwork subsets.
- `Papers.arxiv_2101_06429.dagPartialOrder`,
  `Papers.arxiv_2101_06429.dagPartialOrder_isRanked_of_arcLeveled`,
  `Papers.arxiv_2101_06429.isRanked_iff_minimalCovByChain_length_eq`: acyclic directed network
  reachability poset, arc-leveled ranking criterion, and Jordan–Dedekind chain-length
  characterization of finite ranked posets.

## Source correspondence

- `main.tex` (§2.2, lines 122–151):
  - `` (lines 122–124): `covBy_iff_lt_and_not_exists_between`.
  - Powerset `(Finset α, ⊆)` and hypernetwork subset poset (lines 126–127, 147):
    `isRankFunction_finset_card`, `isRanked_finset`, `rankFunction_finset_eq_card`,
    `Hypernetwork.hyperedgePoset`.
  - `` (lines 133–141): `IsRankFunction`, `IsRanked`, `posetRank`.
  - Uniqueness & rank layers `P_j`, `F_j = |P_j|` (line 145): `IsRankFunction.eq_of_finite`,
    `rankLevel`, `rankLevelCard`.
  - Oriented acyclic networks (`\begin{rem}`, line 150): `dagPartialOrder`,
    `dagPartialOrder_isRanked_of_arcLeveled`,
    `dagPartialOrder_isRanked_iff_minimalCovByChain_length_eq`.

## Formalization Notes

- `main.tex` line 145 writes $F_i = |\mathcal{P}_j|$ with mismatched subscript $i$; formalized as
  `rankLevelCard P hP j`.
- `main.tex` line 150 states that an oriented network with no directed loops always yields a ranked
  poset; in fact acyclicity yields a partial order (`dagPartialOrder`), while ranking additionally
  requires uniform maximal-chain lengths (`dagPartialOrder_isRanked_iff_minimalCovByChain_length_eq`
  and `dagPartialOrder_isRanked_of_arcLeveled`; see `ErrataCounterexamples.lean` for a 5-vertex
  acyclic non-ranked witness).
-/

@[expose] public section

namespace Papers.arxiv_2101_06429

section CoveringAndRank

/-- A poset `P` is *ranked* if it admits a rank function `ρ : P → ℕ` assigning `0` to minimal
elements and increasing by `1` across covering pairs. -/
def IsRanked (P : Type*) [PartialOrder P] : Prop :=
  ∃ ρ : P → ℕ,
    (∀ q : P, IsMin q → ρ q = 0) ∧ (∀ q p : P, q ⋖ p → ρ p = ρ q + 1)

section WithPoset

variable {P : Type*} [PartialOrder P]

/-- `p` covers `q` (`q ⋖ p`) if and only if `q < p` and no element `r` satisfies `q < r < p`. -/
theorem covBy_iff_lt_and_not_exists_between {q p : P} :
    q ⋖ p ↔ q < p ∧ ¬ ∃ r : P, q < r ∧ r < p :=
  ⟨fun h ↦ ⟨h.1, fun ⟨_, hqr, hrp⟩ ↦ h.2 hqr hrp⟩,
    fun ⟨hlt, h⟩ ↦ ⟨hlt, fun r hqr hrp ↦ h ⟨r, hqr, hrp⟩⟩⟩

/-- A *rank function* `ρ : P → ℕ` assigns `0` to every minimal element of `P` and increases by
`1` across every covering relation `q ⋖ p`. -/
def IsRankFunction (ρ : P → ℕ) : Prop :=
  (∀ q : P, IsMin q → ρ q = 0) ∧ (∀ q p : P, q ⋖ p → ρ p = ρ q + 1)

/-- Definitional unfolding of `IsRankFunction`. -/
lemma isRankFunction_def (ρ : P → ℕ) :
    IsRankFunction ρ ↔
      (∀ q : P, IsMin q → ρ q = 0) ∧ (∀ q p : P, q ⋖ p → ρ p = ρ q + 1) := Iff.rfl

/-- Characterization of `IsRankFunction ρ`. -/
@[simp, grind =]
theorem isRankFunction_iff {ρ : P → ℕ} :
    IsRankFunction ρ ↔
      (∀ q : P, IsMin q → ρ q = 0) ∧ (∀ q p : P, q ⋖ p → ρ p = ρ q + 1) := Iff.rfl

/-- Value of a rank function on a minimal element. -/
theorem IsRankFunction.eq_zero_of_isMin {ρ : P → ℕ} (hρ : IsRankFunction ρ) {q : P}
    (hq : IsMin q) : ρ q = 0 :=
  hρ.1 q hq

/-- Value of a rank function across a covering step `q ⋖ p`. -/
theorem IsRankFunction.eq_add_one_of_covBy {ρ : P → ℕ} (hρ : IsRankFunction ρ) {q p : P}
    (hqp : q ⋖ p) : ρ p = ρ q + 1 :=
  hρ.2 q p hqp

/-- Definitional unfolding of `IsRanked`. -/
lemma isRanked_def : IsRanked P ↔ ∃ ρ : P → ℕ, IsRankFunction ρ := Iff.rfl

/-- Characterization of `IsRanked P`. -/
@[simp, grind =]
theorem isRanked_iff : IsRanked P ↔ ∃ ρ : P → ℕ, IsRankFunction ρ := Iff.rfl

private lemma exists_covBy_of_not_isMin_of_finite [Finite P] {p : P} (hp : ¬ IsMin p) :
    ∃ q : P, q ⋖ p := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun q : P ↦ q < p
  have hne : S.Nonempty := by
    by_contra hemp
    apply hp
    intro x hxp
    by_contra hnot
    exact hemp ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_not_ge hxp hnot⟩⟩
  obtain ⟨q, hqS, hqmax⟩ := S.exists_maximal hne
  have hqlt : q < p := (Finset.mem_filter.mp hqS).2
  refine ⟨q, covBy_iff_lt_and_not_exists_between.mpr ⟨hqlt, ?_⟩⟩
  rintro ⟨r, hqr, hrp⟩
  exact hqr.ne (le_antisymm hqr.le (hqmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrp⟩) hqr.le))

/-- **Uniqueness of the rank function on finite posets.** On any finite partial order `P`, two
rank functions `ρ₁, ρ₂ : P → ℕ` are equal. -/
theorem IsRankFunction.eq_of_finite [Finite P] {ρ₁ ρ₂ : P → ℕ}
    (h₁ : IsRankFunction ρ₁) (h₂ : IsRankFunction ρ₂) : ρ₁ = ρ₂ := by
  classical
  funext p
  have wf : WellFounded ((· < ·) : P → P → Prop) := Finite.wellFounded_of_trans_of_irrefl _
  refine wf.induction (C := fun x ↦ ρ₁ x = ρ₂ x) p fun x ih ↦ ?_
  by_cases hmin : IsMin x
  · rw [h₁.eq_zero_of_isMin hmin, h₂.eq_zero_of_isMin hmin]
  · obtain ⟨q, hqx⟩ := exists_covBy_of_not_isMin_of_finite hmin
    rw [h₁.eq_add_one_of_covBy hqx, h₂.eq_add_one_of_covBy hqx, ih q hqx.lt]

private lemma exists_covBy_of_lt_of_finite [Finite P] {a b : P} (hab : a < b) :
    ∃ q : P, a ≤ q ∧ q ⋖ b := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun q : P ↦ a ≤ q ∧ q < b
  have hne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩⟩
  obtain ⟨q, hqS, hqmax⟩ := S.exists_maximal hne
  obtain ⟨haq, hqb⟩ := (Finset.mem_filter.mp hqS).2
  refine ⟨q, haq, covBy_iff_lt_and_not_exists_between.mpr ⟨hqb, ?_⟩⟩
  rintro ⟨r, hqr, hrb⟩
  exact hqr.ne (le_antisymm hqr.le
    (hqmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq.trans hqr.le, hrb⟩) hqr.le))

/-- On any finite partial order, every rank function is strictly monotone. -/
theorem IsRankFunction.strictMono_of_finite [Finite P] {ρ : P → ℕ}
    (hρ : IsRankFunction ρ) : StrictMono ρ := by
  have wf : WellFounded ((· < ·) : P → P → Prop) := Finite.wellFounded_of_trans_of_irrefl _
  intro a b hab
  have hrec : ∀ y : P, ∀ x : P, x < y → ρ x < ρ y := by
    intro y
    refine wf.induction (C := fun z ↦ ∀ x : P, x < z → ρ x < ρ z) y fun z ih x hxz ↦ ?_
    obtain ⟨q, hxq, hqz⟩ := exists_covBy_of_lt_of_finite hxz
    have hle : ρ x ≤ ρ q := by
      rcases hxq.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (ih q hqz.lt x hlt).le
    rw [hρ.eq_add_one_of_covBy hqz]
    omega
  exact hrec b a hab

/-- Every rank function on a finite partial order equips `P` with a `GradeMinOrder ℕ P`. -/
@[instance_reducible]
def IsRankFunction.gradeMinOrder_of_finite [Finite P] {ρ : P → ℕ}
    (hρ : IsRankFunction ρ) : GradeMinOrder ℕ P where
  grade := ρ
  grade_strictMono := hρ.strictMono_of_finite
  covBy_grade _ _ hqp := by
    rw [Nat.covBy_iff_add_one_eq, hρ.eq_add_one_of_covBy hqp]
  isMin_grade q hq := by
    rw [hρ.eq_zero_of_isMin hq]
    exact isMin_bot

/-- Any `GradeMinOrder ℕ P` yields a rank function `grade ℕ` in the paper's sense. -/
theorem isRankFunction_grade_of_gradeMinOrder [GradeMinOrder ℕ P] :
    IsRankFunction (grade ℕ : P → ℕ) := by
  refine ⟨fun q hq ↦ ?_, fun q p hqp ↦ ?_⟩
  · exact Nat.eq_zero_of_le_zero ((hq.grade (𝕆 := ℕ)) (Nat.zero_le _))
  · exact (Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) hqp)).symm

/-- A nonempty covering chain `p₀ ⋖ p₁ ⋖ ... ⋖ pₖ` whose starting element `p₀` is minimal in `P`.
-/
def IsMinimalCovByChain (c : List P) : Prop :=
  ∃ h : c ≠ [], IsMin (c.head h) ∧ c.IsChain (· ⋖ ·)

/-- Definitional unfolding of `IsMinimalCovByChain`. -/
lemma isMinimalCovByChain_def (c : List P) :
    IsMinimalCovByChain c ↔ ∃ h : c ≠ [], IsMin (c.head h) ∧ c.IsChain (· ⋖ ·) := Iff.rfl

/-- Characterization of `IsMinimalCovByChain`. -/
@[simp, grind =]
theorem isMinimalCovByChain_iff {c : List P} :
    IsMinimalCovByChain c ↔ ∃ h : c ≠ [], IsMin (c.head h) ∧ c.IsChain (· ⋖ ·) := Iff.rfl

private lemma isRankFunction_getLast_eq_add_length {ρ : P → ℕ}
    (hρ : IsRankFunction ρ) :
    ∀ (xs : List P) (x : P), (x :: xs).IsChain (· ⋖ ·) →
      ρ ((x :: xs).getLast (List.cons_ne_nil x xs)) = ρ x + xs.length
  | [], _, _ => by simp
  | y :: ys, x, hch => by
    have hxy : x ⋖ y := (List.isChain_cons_cons.mp hch).1
    have hchy : (y :: ys).IsChain (· ⋖ ·) := (List.isChain_cons_cons.mp hch).2
    rw [List.getLast_cons (List.cons_ne_nil y ys),
      isRankFunction_getLast_eq_add_length hρ ys y hchy, hρ.eq_add_one_of_covBy hxy,
      List.length_cons]
    omega

/-- Along any minimal covering chain `c`, any rank function satisfies
`ρ (c.getLast h) + 1 = c.length`. -/
theorem IsRankFunction.getLast_eq_length_sub_one {ρ : P → ℕ} (hρ : IsRankFunction ρ)
    {c : List P} (hne : c ≠ []) (hc : IsMinimalCovByChain c) :
    ρ (c.getLast hne) + 1 = c.length := by
  obtain ⟨_, hmin, hch⟩ := hc
  cases c with
  | nil => exact (hne rfl).elim
  | cons a t =>
    have hmin_a : IsMin a := by simpa using hmin
    rw [isRankFunction_getLast_eq_add_length hρ t a hch, hρ.eq_zero_of_isMin hmin_a, zero_add,
      List.length_cons]

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (hl : l ≠ []) {b : α},
      l.IsChain R → R (l.getLast hl) b → (l ++ [b]).IsChain R
  | [], hl, _, _, _ => (hl rfl).elim
  | [a], _, b, _, hr => by simpa using List.isChain_pair.mpr hr
  | a :: c :: t, _, b, hch, hr => by
    have hac : R a c := (List.isChain_cons_cons.mp hch).1
    have hct : (c :: t).IsChain R := (List.isChain_cons_cons.mp hch).2
    have hlast : (a :: c :: t).getLast (List.cons_ne_nil a (c :: t)) =
        (c :: t).getLast (List.cons_ne_nil c t) :=
      List.getLast_cons (List.cons_ne_nil c t)
    rw [hlast] at hr
    have hrec := isChain_append_singleton (c :: t) (List.cons_ne_nil c t) hct hr
    simpa [List.cons_append] using List.isChain_cons_cons.mpr ⟨hac, hrec⟩

private lemma head_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) (b : α) :
    (l ++ [b]).head (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil b [])) =
      l.head hl := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => rfl

/-- In a finite poset `P`, every element `p` is the endpoint of a minimal covering chain. -/
theorem exists_isMinimalCovByChain_getLast [Finite P] (p : P) :
    ∃ (c : List P) (hne : c ≠ []), IsMinimalCovByChain c ∧ c.getLast hne = p := by
  have wf : WellFounded ((· < ·) : P → P → Prop) := Finite.wellFounded_of_trans_of_irrefl _
  refine wf.induction (C := fun x ↦ ∃ (c : List P) (hne : c ≠ []),
    IsMinimalCovByChain c ∧ c.getLast hne = x) p fun x ih ↦ ?_
  by_cases hmin : IsMin x
  · exact ⟨[x], List.cons_ne_nil _ _, ⟨List.cons_ne_nil _ _, hmin, List.isChain_singleton _⟩,
      List.getLast_singleton _⟩
  · obtain ⟨q, hqx⟩ := exists_covBy_of_not_isMin_of_finite hmin
    obtain ⟨c, hcne, ⟨_, hhead, hch⟩, hlast⟩ := ih q hqx.lt
    have hne' : c ++ [x] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil _ _)
    refine ⟨c ++ [x], hne', ⟨hne', ?_, isChain_append_singleton c hcne hch ?_⟩, ?_⟩
    · rw [head_append_singleton hcne x]
      exact hhead
    · rw [hlast]
      exact hqx
    · simp

private lemma exists_covBy_getLast_of_two_le :
    ∀ (b : P) (ys : List P) (a : P), (a :: b :: ys).IsChain (· ⋖ ·) →
      ∃ w : P, w ⋖ (a :: b :: ys).getLast (List.cons_ne_nil a (b :: ys))
  | _, [], a, hch => ⟨a, by simpa using (List.isChain_cons_cons.mp hch).1⟩
  | b, c :: cs, _, hch => by
    have hbc := exists_covBy_getLast_of_two_le c cs b (List.isChain_cons_cons.mp hch).2
    simpa [List.getLast_cons (List.cons_ne_nil b (c :: cs))] using hbc

/-- **Jordan–Dedekind characterization of finite ranked posets.** A finite partial order `P` is
ranked if and only if any two minimal covering chains ending at the same element have equal
length. -/
theorem isRanked_iff_minimalCovByChain_length_eq [Finite P] :
    IsRanked P ↔
      ∀ (c₁ c₂ : List P) (h₁ : c₁ ≠ []) (h₂ : c₂ ≠ []),
        IsMinimalCovByChain c₁ → IsMinimalCovByChain c₂ →
        c₁.getLast h₁ = c₂.getLast h₂ → c₁.length = c₂.length := by
  classical
  constructor
  · rintro ⟨ρ, hρmin, hρcov⟩ c₁ c₂ h₁ h₂ hc₁ hc₂ heq
    have hρ : IsRankFunction ρ := ⟨hρmin, hρcov⟩
    have e1 := hρ.getLast_eq_length_sub_one h₁ hc₁
    have e2 := hρ.getLast_eq_length_sub_one h₂ hc₂
    rw [heq] at e1
    omega
  · intro heqlen
    choose chain hne hmin hlast using fun p : P ↦ exists_isMinimalCovByChain_getLast (P := P) p
    let ρ : P → ℕ := fun p ↦ (chain p).length - 1
    refine ⟨ρ, fun q hq ↦ ?_, fun q p hqp ↦ ?_⟩
    · obtain ⟨_, _, hch⟩ := hmin q
      cases hcq : chain q with
      | nil => exact (hne q hcq).elim
      | cons a l =>
        cases l with
        | nil => simp [ρ, hcq]
        | cons b ys =>
          have hch' : (a :: b :: ys).IsChain (· ⋖ ·) := hcq ▸ hch
          obtain ⟨w, hwu⟩ := exists_covBy_getLast_of_two_le b ys a hch'
          have hlast_eq : (a :: b :: ys).getLast (List.cons_ne_nil a (b :: ys)) = q := by
            have hs := congrArg List.getLast? hcq
            rw [List.getLast?_eq_some_getLast (hne q), hlast q,
              List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: ys))] at hs
            exact (Option.some.inj hs).symm
          rw [hlast_eq] at hwu
          exact (hwu.ne (le_antisymm hwu.le (hq hwu.le))).elim
    · let c' : List P := chain q ++ [p]
      have hc'ne : c' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hc'min : IsMinimalCovByChain c' := by
        obtain ⟨hqne, hqhead, hqch⟩ := hmin q
        refine ⟨hc'ne, ?_, isChain_append_singleton (chain q) hqne hqch ?_⟩
        · rw [head_append_singleton hqne p]
          exact hqhead
        · rw [hlast q]
          exact hqp
      have hc'last : c'.getLast hc'ne = p := by simp [c']
      have hlen := heqlen c' (chain p) hc'ne (hne p) hc'min (hmin p) (hc'last.trans (hlast p).symm)
      have hpos_q : 0 < (chain q).length := List.length_pos_iff_ne_nil.mpr (hne q)
      have hlen_c' : c'.length = (chain q).length + 1 := by simp [c']
      simp only [ρ]
      omega

end WithPoset

section RankedPosetDefs

variable (P : Type*) [PartialOrder P]

/-- Chosen rank function on a ranked poset `P`. On finite posets this is uniquely determined. -/
noncomputable def rankFunction (hP : IsRanked P) : P → ℕ :=
  Classical.choose hP

/-- Definitional specification of `rankFunction`. -/
theorem isRankFunction_rankFunction (hP : IsRanked P) :
    IsRankFunction (rankFunction P hP) :=
  Classical.choose_spec hP

/-- On a finite ranked poset, `rankFunction P hP` agrees with every rank function `ρ`. -/
theorem rankFunction_eq_of_isRankFunction [Finite P] (hP : IsRanked P) {ρ : P → ℕ}
    (hρ : IsRankFunction ρ) : rankFunction P hP = ρ :=
  (isRankFunction_rankFunction P hP).eq_of_finite hρ

/-- The *rank* `r(P)` of a ranked poset `P`: the maximum value
`sSup (Set.range (rankFunction P hP))` (attained at a maximal element for finite nonempty `P`). -/
noncomputable def posetRank (hP : IsRanked P) : ℕ :=
  sSup (Set.range (rankFunction P hP))

/-- Definitional unfolding of `posetRank`. -/
lemma posetRank_def (hP : IsRanked P) :
    posetRank P hP = sSup (Set.range (rankFunction P hP)) := rfl

/-- On a finite ranked poset, every element has rank at most `posetRank P hP`. -/
theorem rankFunction_le_posetRank [Finite P] (hP : IsRanked P) (p : P) :
    rankFunction P hP p ≤ posetRank P hP :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self p)

/-- On a finite nonempty ranked poset, `posetRank P hP` is attained by some element `p : P`. -/
theorem exists_rankFunction_eq_posetRank [Finite P] [Nonempty P] (hP : IsRanked P) :
    ∃ p : P, rankFunction P hP p = posetRank P hP := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  exact Nat.sSup_mem ⟨rankFunction P hP p₀, Set.mem_range_self p₀⟩
    (Set.finite_range _).bddAbove

/-- The `j`-th rank layer `P_j = {p ∈ P | rankFunction P hP p = j}`. -/
noncomputable def rankLevel (hP : IsRanked P) (j : ℕ) : Set P :=
  {p : P | rankFunction P hP p = j}

/-- Definitional unfolding of `rankLevel`. -/
lemma rankLevel_def (hP : IsRanked P) (j : ℕ) :
    rankLevel P hP j = {p : P | rankFunction P hP p = j} := rfl

/-- Membership characterization for `rankLevel`. -/
@[simp, grind =]
theorem mem_rankLevel_iff (hP : IsRanked P) (j : ℕ) (p : P) :
    p ∈ rankLevel P hP j ↔ rankFunction P hP p = j := Iff.rfl

/-- The layer cardinality `F_j = |P_j|` of elements of rank `j` in a finite ranked poset. -/
noncomputable def rankLevelCard (hP : IsRanked P) (j : ℕ) : ℕ :=
  Nat.card (rankLevel P hP j)

/-- Definitional unfolding of `rankLevelCard`. -/
lemma rankLevelCard_def (hP : IsRanked P) (j : ℕ) :
    rankLevelCard P hP j = Nat.card (rankLevel P hP j) := rfl

/-- In a finite ranked poset, `rankLevelCard` sums to `Nat.card P` over `0 ≤ j ≤ posetRank P hP`. -/
theorem sum_rankLevelCard_eq_card [Finite P] (hP : IsRanked P) :
    ∑ j ∈ Finset.range (posetRank P hP + 1), rankLevelCard P hP j = Nat.card P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card]
  have hcard : ∀ j : ℕ,
      rankLevelCard P hP j = (Finset.univ.filter fun p : P ↦ rankFunction P hP p = j).card := by
    intro j
    rw [rankLevelCard_def, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [rankLevel_def]
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨rankFunction P hP p, Nat.lt_succ_of_le (rankFunction_le_posetRank P hP p), rfl⟩
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    exact hij (((Finset.mem_filter.mp hpi).2).symm.trans (Finset.mem_filter.mp hpj).2)

end RankedPosetDefs

end CoveringAndRank

section PowersetAndHypernetworks

/-- The cardinality function `Finset.card` is a rank function on `(Finset α, ⊆)`. -/
theorem isRankFunction_finset_card (α : Type*) :
    IsRankFunction (Finset.card : Finset α → ℕ) := by
  have h := isRankFunction_grade_of_gradeMinOrder (P := Finset α)
  have hfun : (grade ℕ : Finset α → ℕ) = Finset.card := funext fun s ↦ Finset.grade_eq s
  rwa [hfun] at h

/-- Every powerset `(Finset α, ⊆)` is a ranked poset. -/
theorem isRanked_finset (α : Type*) : IsRanked (Finset α) :=
  ⟨Finset.card, isRankFunction_finset_card α⟩

/-- On a finite ground type `α`, the canonical rank function on `(Finset α, ⊆)` is `Finset.card`.
-/
theorem rankFunction_finset_eq_card (α : Type*) [Finite α] :
    rankFunction (Finset α) (isRanked_finset α) = Finset.card := by
  let _ : Fintype α := Fintype.ofFinite α
  exact rankFunction_eq_of_isRankFunction (Finset α) (isRanked_finset α)
    (isRankFunction_finset_card α)

/-- The subposet of `(Finset α, ⊆)` formed by the active hypernodes and connecting hyperedge
unions of a hypernetwork `H`. -/
def Hypernetwork.hyperedgePoset {α ι E : Type*} (H : Hypernetwork α ι E) : Set (Finset α) :=
  {s : Finset α | (∃ i ∈ H.hypergraph.verts, H.nodeSet i = s) ∨
    ∃ e ∈ H.hypergraph.edges, H.edgeNodeFinset e = s}

/-- Definitional unfolding of `Hypernetwork.hyperedgePoset`. -/
lemma Hypernetwork.hyperedgePoset_def {α ι E : Type*} (H : Hypernetwork α ι E) :
    H.hyperedgePoset =
      {s : Finset α | (∃ i ∈ H.hypergraph.verts, H.nodeSet i = s) ∨
        ∃ e ∈ H.hypergraph.edges, H.edgeNodeFinset e = s} := rfl

/-- The hypernode-and-hyperedge poset `H.hyperedgePoset` of any hypernetwork `H` is finite. -/
theorem Hypernetwork.finite_hyperedgePoset {α ι E : Type*} (H : Hypernetwork α ι E) :
    H.hyperedgePoset.Finite := by
  classical
  have h1 : {s : Finset α | ∃ i ∈ H.hypergraph.verts, H.nodeSet i = s}.Finite :=
    (H.hypergraph.verts.finite_toSet.image H.nodeSet).subset fun s ⟨i, hi, his⟩ ↦ ⟨i, hi, his⟩
  have h2 : {s : Finset α | ∃ e ∈ H.hypergraph.edges, H.edgeNodeFinset e = s}.Finite :=
    (H.hypergraph.edges.finite_toSet.image H.edgeNodeFinset).subset
      fun s ⟨e, he, hes⟩ ↦ ⟨e, he, hes⟩
  exact h1.union h2

end PowersetAndHypernetworks

section AcyclicDirectedNetworks

/-- An acyclic directed relation `R` on `V` (`∀ v, ¬ Relation.TransGen R v v`) induces a canonical
reachability partial order via `Relation.ReflTransGen R`. -/
@[instance_reducible]
def dagPartialOrder {V : Type*} (R : V → V → Prop)
    (hacyc : ∀ v : V, ¬ Relation.TransGen R v v) : PartialOrder V where
  le := Relation.ReflTransGen R
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a b hab hba := by
    by_contra hne
    have hab' : Relation.TransGen R a b :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (Ne.symm hne)
    have hba' : Relation.TransGen R b a :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hba).resolve_left hne
    exact hacyc a (hab'.trans hba')

/-- Every covering step `u ⋖ v` in the reachability poset `dagPartialOrder R hacyc` is an arc
`R u v` of the underlying acyclic directed graph. -/
theorem dagPartialOrder_covBy_imp {V : Type*} {R : V → V → Prop}
    (hacyc : ∀ v : V, ¬ Relation.TransGen R v v) {u v : V}
    (hcov : @CovBy V (dagPartialOrder R hacyc).toLT u v) : R u v := by
  let _ : PartialOrder V := dagPartialOrder R hacyc
  have hlt : u < v := hcov.lt
  have htr : Relation.TransGen R u v :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hlt.le).resolve_left hlt.ne.symm
  obtain ⟨w, huw, hwv⟩ := Relation.TransGen.head'_iff.mp htr
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv'
  · exact huw
  · have huw_lt : u < w := lt_of_le_of_ne (Relation.TransGen.to_reflTransGen
      (Relation.TransGen.single huw)) fun h ↦ by subst h; exact hacyc _ (.single huw)
    have hwv_lt : w < v := lt_of_le_of_ne (Relation.TransGen.to_reflTransGen hwv')
      fun h ↦ by subst h; exact hacyc _ hwv'
    exact (hcov.2 huw_lt hwv_lt).elim

/-- An acyclic digraph admitting an arc-consistent level assignment (`0` at source vertices with no
incoming arcs, and increasing by `1` across every directed arc `R u v`) induces a ranked
reachability poset with `ℓ` as its rank function. -/
theorem dagPartialOrder_isRanked_of_arcLeveled {V : Type*} (R : V → V → Prop)
    (hacyc : ∀ v : V, ¬ Relation.TransGen R v v) (ℓ : V → ℕ)
    (hsrc : ∀ v : V, (∀ u : V, ¬ R u v) → ℓ v = 0)
    (harc : ∀ u v : V, R u v → ℓ v = ℓ u + 1) :
    @IsRanked V (dagPartialOrder R hacyc) := by
  let _ : PartialOrder V := dagPartialOrder R hacyc
  refine ⟨ℓ, fun q hq ↦ hsrc q fun u hur ↦ ?_, fun u v huv ↦ harc u v (dagPartialOrder_covBy_imp
    hacyc huv)⟩
  have hle : u ≤ q := Relation.TransGen.to_reflTransGen (Relation.TransGen.single hur)
  have heq : u = q := le_antisymm hle (hq hle)
  subst heq
  exact hacyc u (Relation.TransGen.single hur)

/-- On a finite acyclic digraph, the reachability poset `dagPartialOrder R hacyc` is ranked if
and only if any two minimal covering chains terminating at the same vertex have equal length. -/
theorem dagPartialOrder_isRanked_iff_minimalCovByChain_length_eq {V : Type*} [Finite V]
    (R : V → V → Prop) (hacyc : ∀ v : V, ¬ Relation.TransGen R v v) :
    @IsRanked V (dagPartialOrder R hacyc) ↔
      let _ : PartialOrder V := dagPartialOrder R hacyc
      ∀ (c₁ c₂ : List V) (h₁ : c₁ ≠ []) (h₂ : c₂ ≠ []),
        IsMinimalCovByChain c₁ → IsMinimalCovByChain c₂ →
        c₁.getLast h₁ = c₂.getLast h₂ → c₁.length = c₂.length :=
  @isRanked_iff_minimalCovByChain_length_eq V (dagPartialOrder R hacyc) _

end AcyclicDirectedNetworks

end Papers.arxiv_2101_06429
