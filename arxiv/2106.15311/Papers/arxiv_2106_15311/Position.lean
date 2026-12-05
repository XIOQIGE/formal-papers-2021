module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Erkens, Jan Friso Groote, "A Set
   Automaton to Locate All Pattern Matches in a Term", arXiv:2106.15311v1,
   https://arxiv.org/abs/2106.15311v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Infix
import TauCeti.Data.List.CommonPrefix

/-!
# Positions and the Position Join-Semilattice

This module formalizes term positions as finite lists of positive natural numbers together with
their prefix-reversed partial order and greatest-common-prefix join-semilattice structure,
following Sections 2 and 5 (Definition of Position join-semilattice and Proposition
`prop:positions`) of Rick Erkens and Jan Friso Groote, *"A Set Automaton to Locate All Pattern
Matches in a Term"* (`arXiv:2106.15311v1`).

## Main definitions

- `Papers.arxiv_2106_15311.Position`: term positions as lists of positive natural numbers.
- `Papers.arxiv_2106_15311.Position.root`: the root position `ε`.
- `Papers.arxiv_2106_15311.Position.append`: position concatenation `p.q`.
- `Papers.arxiv_2106_15311.Position.instSemilatticeSup`: the join-semilattice structure where
  `p ≤ q` means `q` is a prefix of `p` (`∃ q', p = q.q'`) and `p ⊔ q` is the greatest common
  prefix.
- `Papers.arxiv_2106_15311.Position.gcp`: the greatest common prefix of a finite non-empty set
  of positions.
- `Papers.arxiv_2106_15311.Position.stripPrefix`: removes a known prefix from a position.

## Main results

- `Papers.arxiv_2106_15311.Position.append_le_append_left_iff`: `p.q ≤ p.r ↔ q ≤ r`
  (Proposition `prop:positions`, item 1).
- `Papers.arxiv_2106_15311.Position.not_le_append_singleton`: `¬ (p ≤ p.i)`
  (Proposition `prop:positions`, item 2).
- `Papers.arxiv_2106_15311.Position.comparable_of_le_of_le`: `p ≤ q → p ≤ r → Comparable q r`
  (Proposition `prop:positions`, item 3).
- `Papers.arxiv_2106_15311.Position.sup_eq_left_or_right_of_comparable`:
  `Comparable p q → p ⊔ q = p ∨ p ⊔ q = q` (Proposition `prop:positions`, item 4).
- `Papers.arxiv_2106_15311.Position.gcp_union`: `gcp (P ∪ Q) = gcp P ⊔ gcp Q`
  (Proposition `prop:positions`, item 5).
-/

public section

namespace Papers.arxiv_2106_15311

/-- A term position is a finite list of positive natural numbers (`ℕ+`), where the empty list
represents the root position `ε`. -/
@[ext]
structure Position where
  /-- The underlying list of 1-based child indices. -/
  toList : List ℕ+
  deriving DecidableEq

namespace Position

/-- The root position `ε`. -/
@[expose]
def root : Position := ⟨[]⟩

/-- A single-step child position `[i]`. -/
@[expose]
def singleton (i : ℕ+) : Position := ⟨[i]⟩

/-- Concatenation of positions `p.q`. -/
@[expose]
def append (p q : Position) : Position := ⟨p.toList ++ q.toList⟩

/-- The depth (length) of a position. -/
@[expose]
def length (p : Position) : ℕ := p.toList.length

/-- The greatest common prefix of two positions. -/
def gcpTwo (p q : Position) : Position :=
  ⟨p.toList.take (List.commonPrefixLength p.toList q.toList)⟩

/-- Strips the length of `p` from the front of `q`; when `q ≤ p`, this recovers the unique `r`
such that `q = p.append r`. -/
@[expose]
def stripPrefix (p q : Position) : Position :=
  ⟨q.toList.drop p.toList.length⟩

/-- Position `p` is below `q` (`p ≤ q`) iff `q` is a prefix of `p`, i.e., `∃ q', p = q.q'`. -/
instance instLE : LE Position where
  le p q := ∃ q' : Position, p = q.append q'

/-- Position `p` is strictly below `q` (`p < q`) iff `p ≤ q` and `p ≠ q`. -/
instance instLT : LT Position where
  lt p q := p ≤ q ∧ ¬ q ≤ p

/-- Two positions are comparable when one is below the other. -/
def Comparable (p q : Position) : Prop := p ≤ q ∨ q ≤ p

theorem comparable_iff {p q : Position} : Comparable p q ↔ p ≤ q ∨ q ≤ p :=
  Iff.rfl

@[simp]
theorem toList_root : root.toList = [] := rfl

@[simp]
theorem toList_singleton (i : ℕ+) : (singleton i).toList = [i] := rfl

@[simp]
theorem toList_append (p q : Position) : (p.append q).toList = p.toList ++ q.toList := rfl

@[simp]
theorem toList_stripPrefix (p q : Position) :
    (stripPrefix p q).toList = q.toList.drop p.toList.length := rfl

@[simp]
theorem length_root : root.length = 0 := rfl

@[simp]
theorem length_singleton (i : ℕ+) : (singleton i).length = 1 := rfl

@[simp]
theorem length_append (p q : Position) : (p.append q).length = p.length + q.length :=
  List.length_append

@[simp]
theorem root_append (p : Position) : root.append p = p :=
  Position.ext (List.nil_append p.toList)

@[simp]
theorem append_root (p : Position) : p.append root = p :=
  Position.ext (List.append_nil p.toList)

theorem append_assoc (p q r : Position) : (p.append q).append r = p.append (q.append r) :=
  Position.ext (List.append_assoc p.toList q.toList r.toList)

@[simp]
theorem append_cancel_left_iff (p q r : Position) : p.append q = p.append r ↔ q = r := by
  constructor
  · intro h
    exact Position.ext (List.append_cancel_left (congrArg Position.toList h))
  · intro h
    rw [h]

@[simp]
theorem append_cancel_right_iff (p q r : Position) : q.append p = r.append p ↔ q = r := by
  constructor
  · intro h
    exact Position.ext (List.append_cancel_right (congrArg Position.toList h))
  · intro h
    rw [h]

theorem le_iff_exists_append {p q : Position} : p ≤ q ↔ ∃ q' : Position, p = q.append q' :=
  Iff.rfl

theorem le_iff_isPrefix {p q : Position} : p ≤ q ↔ q.toList <+: p.toList := by
  constructor
  · rintro ⟨q', rfl⟩
    exact ⟨q'.toList, rfl⟩
  · rintro ⟨l, hl⟩
    exact ⟨⟨l⟩, Position.ext hl.symm⟩

theorem le_iff_take_eq {p q : Position} :
    p ≤ q ↔ q.toList.length ≤ p.toList.length ∧ p.toList.take q.toList.length = q.toList := by
  rw [le_iff_isPrefix]
  constructor
  · rintro ⟨l, hl⟩
    rw [← hl]
    exact ⟨by simp, by simp⟩
  · rintro ⟨_, htake⟩
    refine ⟨p.toList.drop q.toList.length, ?_⟩
    conv_lhs => arg 1; rw [← htake]
    exact List.take_append_drop q.toList.length p.toList

theorem length_le_of_le {p q : Position} (h : p ≤ q) : q.length ≤ p.length := by
  rcases h with ⟨r, rfl⟩
  simp [length]

theorem append_le_left (p q : Position) : p.append q ≤ p :=
  ⟨q, rfl⟩

@[simp]
theorem le_root (p : Position) : p ≤ root :=
  ⟨p, by simp⟩

theorem eq_root_of_root_le {p : Position} (h : root ≤ p) : p = root := by
  rcases h with ⟨q, hq⟩
  have hlen := congrArg Position.length hq
  rw [length_root, length_append] at hlen
  exact Position.ext (List.eq_nil_of_length_eq_zero (by change p.length = 0; omega))

theorem append_stripPrefix {p q : Position} (h : q ≤ p) : p.append (stripPrefix p q) = q := by
  rcases h with ⟨r, rfl⟩
  exact Position.ext (by simp)

@[simp]
theorem stripPrefix_append (p r : Position) : stripPrefix p (p.append r) = r :=
  Position.ext (by simp)

theorem stripPrefix_root (p : Position) : stripPrefix root p = p :=
  Position.ext (by simp)

theorem stripPrefix_self (p : Position) : stripPrefix p p = root :=
  Position.ext (by simp)

instance instDecidableLE : DecidableRel (fun p q : Position ↦ p ≤ q) := fun p q ↦
  decidable_of_iff (q.toList.length ≤ p.toList.length ∧ p.toList.take q.toList.length = q.toList)
    le_iff_take_eq.symm

instance instPartialOrder : PartialOrder Position where
  le_refl p := ⟨root, by simp⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨u, rfl⟩
    rcases hqr with ⟨v, rfl⟩
    exact ⟨v.append u, by rw [append_assoc]⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with ⟨u, rfl⟩
    have hlen := length_le_of_le hqp
    rw [length_append] at hlen
    have hu : u = root :=
      Position.ext (List.eq_nil_of_length_eq_zero (by change u.length = 0; omega))
    rw [hu, append_root]

/-- Position `p` is strictly below `q` iff `p = q.q'` for a non-root `q'`. -/
theorem lt_iff_exists_append_ne_root {p q : Position} :
    p < q ↔ ∃ q' : Position, q' ≠ root ∧ p = q.append q' := by
  constructor
  · intro hlt
    rcases hlt.1 with ⟨q', rfl⟩
    refine ⟨q', ?_, rfl⟩
    intro hroot
    subst hroot
    exact hlt.2 (by simp)
  · rintro ⟨q', hne, rfl⟩
    refine ⟨⟨q', rfl⟩, ?_⟩
    intro hle
    have hlen := length_le_of_le hle
    rw [length_append] at hlen
    exact hne (Position.ext (List.eq_nil_of_length_eq_zero (by change q'.length = 0; omega)))

theorem lt_iff_exists_cons {p q : Position} :
    p < q ↔ ∃ i : ℕ+, p ≤ q.append (singleton i) := by
  rw [lt_iff_exists_append_ne_root]
  constructor
  · rintro ⟨q', hne, rfl⟩
    cases hq : q'.toList with
    | nil =>
      exfalso
      exact hne (Position.ext hq)
    | cons i rest =>
      refine ⟨i, ⟨⟨rest⟩, Position.ext ?_⟩⟩
      simp [hq]
  · rintro ⟨i, r, rfl⟩
    refine ⟨(singleton i).append r, ?_, by rw [append_assoc]⟩
    intro h
    have hlen := congrArg Position.length h
    simp at hlen

instance instOrderTop : OrderTop Position where
  top := root
  le_top := le_root

/-- The join-semilattice structure on `Position` where `p ⊔ q` is the greatest common prefix of
`p` and `q` (Section 5, Definition *Position join-semilattice*). -/
instance instSemilatticeSup : SemilatticeSup Position where
  sup := gcpTwo
  le_sup_left p q := by
    rw [le_iff_take_eq]
    have hlen : List.commonPrefixLength p.toList q.toList ≤ p.toList.length :=
      List.commonPrefixLength_le_length_left p.toList q.toList
    refine ⟨?_, ?_⟩
    · simp [gcpTwo, List.length_take]
    · simp [gcpTwo, List.length_take, Nat.min_eq_left hlen]
  le_sup_right p q := by
    rw [le_iff_take_eq]
    have hlenp : List.commonPrefixLength p.toList q.toList ≤ p.toList.length :=
      List.commonPrefixLength_le_length_left p.toList q.toList
    have hlenq : List.commonPrefixLength p.toList q.toList ≤ q.toList.length :=
      List.commonPrefixLength_le_length_right p.toList q.toList
    have heq := List.take_commonPrefixLength_eq p.toList q.toList
    refine ⟨?_, ?_⟩
    · simp [gcpTwo, List.length_take, Nat.min_eq_left hlenp, hlenq]
    · simp [gcpTwo, List.length_take, heq]
  sup_le p q r hpr hqr := by
    rw [le_iff_take_eq] at hpr hqr ⊢
    have hle_cpl : r.toList.length ≤ List.commonPrefixLength p.toList q.toList := by
      rw [List.le_commonPrefixLength_iff]
      exact ⟨hpr.1, hqr.1, hpr.2.trans hqr.2.symm⟩
    have hlenp : List.commonPrefixLength p.toList q.toList ≤ p.toList.length :=
      List.commonPrefixLength_le_length_left p.toList q.toList
    refine ⟨?_, ?_⟩
    · simp [gcpTwo, List.length_take, Nat.min_eq_left hlenp, hle_cpl]
    · simp [gcpTwo, List.take_take, Nat.min_eq_left hle_cpl, hpr.2]

/-- The greatest common prefix `gcp(P)` of a finite non-empty set of positions `P`. -/
@[expose]
def gcp (P : Finset Position) (hP : P.Nonempty) : Position :=
  P.sup' hP id

/-- Every element of `P` is below `gcp P`. -/
theorem le_gcp {P : Finset Position} (hP : P.Nonempty) {p : Position} (hp : p ∈ P) :
    p ≤ gcp P hP :=
  Finset.le_sup' (f := id) hp

/-- `gcp P` is below any common prefix of all elements of `P`. -/
theorem gcp_le {P : Finset Position} (hP : P.Nonempty) {r : Position} (hr : ∀ p ∈ P, p ≤ r) :
    gcp P hP ≤ r :=
  Finset.sup'_le hP id hr

@[simp]
theorem gcp_singleton (p : Position) : gcp {p} (Finset.singleton_nonempty p) = p :=
  Finset.sup'_singleton id

/-- Proposition `prop:positions`, item 1: left-concatenation preserves and reflects `≤`. -/
@[simp]
theorem append_le_append_left_iff (p q r : Position) : p.append q ≤ p.append r ↔ q ≤ r := by
  constructor
  · rintro ⟨u, hu⟩
    rw [append_assoc, append_cancel_left_iff] at hu
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, (append_assoc p r u).symm⟩

/-- Proposition `prop:positions`, item 2: no position `p` is below `p.i`. -/
theorem not_le_append_singleton (p : Position) (i : ℕ+) : ¬ p ≤ p.append (singleton i) := by
  intro h
  have hlen := length_le_of_le h
  simp only [length_append, length_singleton] at hlen
  omega

/-- Proposition `prop:positions`, item 3: any two prefixes of a common position are comparable. -/
theorem comparable_of_le_of_le {p q r : Position} (hq : p ≤ q) (hr : p ≤ r) :
    Comparable q r := by
  rw [le_iff_take_eq] at hq hr
  rcases Nat.le_total q.toList.length r.toList.length with hqr | hrq
  · right
    rw [le_iff_take_eq]
    refine ⟨hqr, ?_⟩
    calc r.toList.take q.toList.length
        = (p.toList.take r.toList.length).take q.toList.length := by rw [hr.2]
      _ = p.toList.take q.toList.length := by rw [List.take_take, Nat.min_eq_left hqr]
      _ = q.toList := hq.2
  · left
    rw [le_iff_take_eq]
    refine ⟨hrq, ?_⟩
    calc q.toList.take r.toList.length
        = (p.toList.take q.toList.length).take r.toList.length := by rw [hq.2]
      _ = p.toList.take r.toList.length := by rw [List.take_take, Nat.min_eq_left hrq]
      _ = r.toList := hr.2

/-- Proposition `prop:positions`, item 4: the join of comparable positions is one of them. -/
theorem sup_eq_left_or_right_of_comparable {p q : Position} (h : Comparable p q) :
    p ⊔ q = p ∨ p ⊔ q = q := by
  rcases h with hpq | hqp
  · right
    exact sup_eq_right.mpr hpq
  · left
    exact sup_eq_left.mpr hqp

/-- Proposition `prop:positions`, item 5: `gcp` distributes over finite non-empty unions. -/
theorem gcp_union {P Q : Finset Position} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    gcp (P ∪ Q) (hP.mono Finset.subset_union_left) = gcp P hP ⊔ gcp Q hQ :=
  Finset.sup'_union hP hQ id

theorem comparable_symm {p q : Position} (h : Comparable p q) : Comparable q p :=
  h.symm

theorem comparable_refl (p : Position) : Comparable p p :=
  Or.inl le_rfl

theorem append_singleton_not_comparable {p : Position} {i j : ℕ+} (hij : i ≠ j) :
    ¬ Comparable (p.append (singleton i)) (p.append (singleton j)) := by
  rintro (h | h)
  · rw [append_le_append_left_iff] at h
    rcases h with ⟨u, hu⟩
    have hlist := congrArg Position.toList hu
    simp only [toList_singleton, toList_append, List.singleton_append, List.cons.injEq] at hlist
    exact hij hlist.1
  · rw [append_le_append_left_iff] at h
    rcases h with ⟨u, hu⟩
    have hlist := congrArg Position.toList hu
    simp only [toList_singleton, toList_append, List.singleton_append, List.cons.injEq] at hlist
    exact hij hlist.1.symm

/-- Every position has finitely many prefixes (`{q | p ≤ q}`). -/
def prefixes (p : Position) : Finset Position :=
  (Finset.range (p.toList.length + 1)).image (fun k ↦ ⟨p.toList.take k⟩)

theorem mem_prefixes_iff {p q : Position} : q ∈ prefixes p ↔ p ≤ q := by
  simp only [prefixes, Finset.mem_image, Finset.mem_range, le_iff_take_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ≤ p.toList.length := Nat.lt_succ_iff.mp hk
    refine ⟨?_, ?_⟩
    · simpa [List.length_take, Nat.min_eq_left hk'] using hk'
    · simp [List.length_take, Nat.min_eq_left hk']
  · rintro ⟨hlen, htake⟩
    exact ⟨q.toList.length, Nat.lt_succ_of_le hlen, Position.ext htake⟩

/-- Every position has finitely many suffixes (`{q | ∃ r, r.append q = p}`). -/
def suffixes (p : Position) : Finset Position :=
  (Finset.range (p.toList.length + 1)).image (fun k ↦ ⟨p.toList.drop k⟩)

theorem mem_suffixes_iff {p q : Position} :
    q ∈ suffixes p ↔ ∃ r : Position, r.append q = p := by
  simp only [suffixes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨⟨p.toList.take k⟩, Position.ext (List.take_append_drop k p.toList)⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.toList.length, Nat.lt_succ_of_le (by simp), Position.ext (by simp)⟩

end Position

end Papers.arxiv_2106_15311
