module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2103_13175.RegularExpr

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# Glushkov Automaton Construction, Correctness, and Position Cardinalities

This module formalizes the Glushkov automaton construction of Section 4
(`main.tex:689-709`, `arXiv:2103.13175`) and the inductive position
sets and cardinality functions of Section 4.2 (`main.tex:921-969, 988-1049, 1099-1100`):

* Position marking `markPositions` (`\overline{β}`) and letter projection `posLetter` on
  `Fin (alphaSize r)`.
* The inductive Glushkov position sets `glushkovFirst`, `glushkovLast`, `glushkovFollow`, and
  `glushkovFollowStar` (`main.tex:921-969`), together with the identity
  `Follow*(r) = Follow(r) ∪ (Last(r) × First(r))`.
* The genuine Glushkov automaton `glushkovAutomaton r` on `Cslib`'s canonical
  `Cslib.Automata.NA.FinAcc (Option (Fin (alphaSize r))) α` (`main.tex:701-707`), its language
  correctness theorem `glushkovAutomaton_language`, and the language-theoretic characterizations
  `mem_glushkovFirst_iff`, `mem_glushkovLast_iff`, `mem_glushkovFollow_iff` (`main.tex:696-700`).
* Inductive cardinality functions `firstCount`, `lastCount`, `followCount`, `followStarCount`, and
  `transCount`, matching the exact state and transition counts of `glushkovAutomaton r`.

## Main definitions

* `markPositions`, `posLetter` — position-marked expression `\overline{β}` and letter lookup.
* `glushkovFirst`, `glushkovLast`, `glushkovFollow`, `glushkovFollowStar` — Glushkov position sets.
* `glushkovAutomaton`, `glushkovTransitions` — the Glushkov NFA on `Cslib.Automata.NA.FinAcc`.
* `firstCount`, `lastCount`, `followCount`, `followStarCount`, `transCount` — per-expression
  combinatorial cardinalities.

## Main results

* `glushkovAutomaton_language` — `Cslib.Automata.Acceptor.language (glushkovAutomaton r) =
  r.matches'` for every standard regular expression `r`.
* `mem_glushkovFirst_iff`, `mem_glushkovLast_iff`, `mem_glushkovFollow_iff` — language
  characterizations of `First`, `Last`, and `Follow`.
* `glushkovAutomaton_state_card`, `glushkovTransitions_card` — exact state count `|r|_Σ + 1` and
  transition count `transCount r = firstCount r + followCount r`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2103_13175

/-! ### Position Marking and `matchEpsilon` -/

/-- Position-marked regular expression `\overline{β}` over `Fin (alphaSize r)` (`main.tex:693-695`),
assigning each letter occurrence in `r` its unique left-to-right position. -/
public def markPositions {α : Type*} :
    (r : RegularExpression α) → RegularExpression (Fin (alphaSize r))
  | .zero => .zero
  | .epsilon => .epsilon
  | .char _ => .char ⟨0, Nat.zero_lt_one⟩
  | .plus r s =>
      .plus ((markPositions r).map (Fin.castAdd (alphaSize s)))
        ((markPositions s).map (Fin.natAdd (alphaSize r)))
  | .comp r s =>
      .comp ((markPositions r).map (Fin.castAdd (alphaSize s)))
        ((markPositions s).map (Fin.natAdd (alphaSize r)))
  | .star r => .star (markPositions r)

/-- Original alphabet letter `\overline{\sigma_i}` at position `i` of `r`. -/
public def posLetter {α : Type*} : (r : RegularExpression α) → Fin (alphaSize r) → α
  | .zero => fun i ↦ i.elim0
  | .epsilon => fun i ↦ i.elim0
  | .char a => fun _ ↦ a
  | .plus r s => Fin.addCases (posLetter r) (posLetter s)
  | .comp r s => Fin.addCases (posLetter r) (posLetter s)
  | .star r => posLetter r

/-- Mapping `markPositions r` back by `posLetter r` recovers `r` identically. -/
public theorem map_posLetter_markPositions {α : Type*} (r : RegularExpression α) :
    (markPositions r).map (posLetter r) = r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char a => rfl
  | plus r s ihr ihs =>
      change RegularExpression.plus
        (((markPositions r).map (Fin.castAdd (alphaSize s))).map
          (Fin.addCases (posLetter r) (posLetter s)))
        (((markPositions s).map (Fin.natAdd (alphaSize r))).map
          (Fin.addCases (posLetter r) (posLetter s))) = .plus r s
      rw [RegularExpression.map_map, RegularExpression.map_map]
      have h1 : Fin.addCases (posLetter r) (posLetter s) ∘ Fin.castAdd (alphaSize s) =
          posLetter r := funext fun i ↦ by simp [Fin.addCases_left]
      have h2 : Fin.addCases (posLetter r) (posLetter s) ∘ Fin.natAdd (alphaSize r) =
          posLetter s := funext fun i ↦ by simp [Fin.addCases_right]
      rw [h1, h2, ihr, ihs]
  | comp r s ihr ihs =>
      change RegularExpression.comp
        (((markPositions r).map (Fin.castAdd (alphaSize s))).map
          (Fin.addCases (posLetter r) (posLetter s)))
        (((markPositions s).map (Fin.natAdd (alphaSize r))).map
          (Fin.addCases (posLetter r) (posLetter s))) = .comp r s
      rw [RegularExpression.map_map, RegularExpression.map_map]
      have h1 : Fin.addCases (posLetter r) (posLetter s) ∘ Fin.castAdd (alphaSize s) =
          posLetter r := funext fun i ↦ by simp [Fin.addCases_left]
      have h2 : Fin.addCases (posLetter r) (posLetter s) ∘ Fin.natAdd (alphaSize r) =
          posLetter s := funext fun i ↦ by simp [Fin.addCases_right]
      rw [h1, h2, ihr, ihs]
  | star r ihr =>
      change RegularExpression.star ((markPositions r).map (posLetter r)) = .star r
      rw [ihr]

/-- `r.matchEpsilon = true` if and only if the empty word belongs to `r.matches'`. -/
public theorem matchEpsilon_iff_nil_mem {α : Type*} (r : RegularExpression α) :
    r.matchEpsilon = true ↔ [] ∈ r.matches' := by
  induction r with
  | zero => simp [RegularExpression.matchEpsilon]
  | epsilon => simp [RegularExpression.matchEpsilon]
  | char a =>
      change false = true ↔ [] = [a]
      simp
  | plus r s ihr ihs =>
      change (r.matchEpsilon || s.matchEpsilon) = true ↔ [] ∈ r.matches' + s.matches'
      rw [Bool.or_eq_true, ihr, ihs]
      rfl
  | comp r s ihr ihs =>
      change (r.matchEpsilon && s.matchEpsilon) = true ↔ [] ∈ r.matches' * s.matches'
      rw [Bool.and_eq_true, ihr, ihs, Language.mem_mul]
      constructor
      · rintro ⟨hr, hs⟩; exact ⟨[], hr, [], hs, rfl⟩
      · rintro ⟨u, hu, v, hv, huv⟩
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp huv
        exact ⟨hu, hv⟩
  | star r _ =>
      change true = true ↔ [] ∈ r.matches'∗
      simp only [true_iff, Language.mem_kstar_iff_exists_nonempty]
      exact ⟨[], rfl, by simp⟩

/-- Every standard regular expression has a nonempty language. -/
public theorem exists_mem_matches'_of_isStandardRE {α : Type*} {r : RegularExpression α}
    (hr : isStandardRE r = true) : ∃ w : List α, w ∈ r.matches' := by
  induction r with
  | zero => simp at hr
  | epsilon => exact ⟨[], by simp⟩
  | char a => exact ⟨[a], by simp⟩
  | plus r s ihr _ =>
      simp only [RegularExpression.plus_def, isStandardRE_plus, Bool.and_eq_true] at hr
      obtain ⟨w, hw⟩ := ihr hr.1
      exact ⟨w, Or.inl hw⟩
  | comp r s ihr ihs =>
      simp only [RegularExpression.comp_def, isStandardRE_comp, Bool.and_eq_true] at hr
      obtain ⟨u, hu⟩ := ihr hr.1
      obtain ⟨v, hv⟩ := ihs hr.2
      exact ⟨u ++ v, Language.mem_mul.mpr ⟨u, hu, v, hv, rfl⟩⟩
  | star r _ =>
      exact ⟨[], Language.mem_kstar_iff_exists_nonempty.mpr ⟨[], rfl, by simp⟩⟩

private lemma isStandardRE_map {α β : Type*} (f : α → β) (r : RegularExpression α) :
    isStandardRE (r.map f) = isStandardRE r := by
  induction r with
  | zero | epsilon | char _ => simp
  | plus r s ihr ihs =>
      change isStandardRE (r.map f + s.map f) = isStandardRE (r + s)
      simp only [isStandardRE_plus, ihr, ihs]
  | comp r s ihr ihs =>
      change isStandardRE (r.map f * s.map f) = isStandardRE (r * s)
      simp only [isStandardRE_comp, ihr, ihs]
  | star r ihr =>
      change isStandardRE (.star (r.map f)) = isStandardRE (.star r)
      simp only [isStandardRE_star, ihr]

public lemma isStandardRE_markPositions {α : Type*} (r : RegularExpression α) :
    isStandardRE (markPositions r) = isStandardRE r := by
  induction r with
  | zero | epsilon | char _ => simp [markPositions]
  | plus r s ihr ihs =>
      change isStandardRE (((markPositions r).map (Fin.castAdd (alphaSize s)) +
        (markPositions s).map (Fin.natAdd (alphaSize r))) :
          RegularExpression (Fin (alphaSize r + alphaSize s))) = isStandardRE (r + s)
      rw [isStandardRE_plus, isStandardRE_plus, isStandardRE_map, isStandardRE_map, ihr, ihs]
  | comp r s ihr ihs =>
      change isStandardRE (((markPositions r).map (Fin.castAdd (alphaSize s)) *
        (markPositions s).map (Fin.natAdd (alphaSize r))) :
          RegularExpression (Fin (alphaSize r + alphaSize s))) = isStandardRE (r * s)
      rw [isStandardRE_comp, isStandardRE_comp, isStandardRE_map, isStandardRE_map, ihr, ihs]
  | star r ihr =>
      change isStandardRE (.star (markPositions r)) = isStandardRE (.star r)
      simp only [isStandardRE_star, ihr]

/-! ### `Fin.castAdd` / `Fin.natAdd` Disjointness Helpers -/

private lemma castAdd_ne_natAdd {m n : ℕ} (a : Fin m) (b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd m b := fun h ↦ by
  have hval := congr_arg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma castAdd_inj {m n : ℕ} {a b : Fin m} (h : Fin.castAdd n a = Fin.castAdd n b) :
    a = b :=
  Fin.ext (by simpa [Fin.castAdd] using congr_arg Fin.val h)

private lemma natAdd_inj {m n : ℕ} {a b : Fin n} (h : Fin.natAdd m a = Fin.natAdd m b) :
    a = b :=
  Fin.ext (by have hval := congr_arg Fin.val h; simp only [Fin.val_natAdd] at hval; omega)

private lemma disjoint_map_castAdd_natAdd {m n : ℕ} (s : Finset (Fin m)) (t : Finset (Fin n)) :
    Disjoint (s.map (Fin.castAddEmb n)) (t.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro _ hx1 hx2
  rw [Finset.mem_map] at hx1 hx2
  obtain ⟨i, _, rfl⟩ := hx1
  obtain ⟨j, _, hj⟩ := hx2
  exact castAdd_ne_natAdd i j hj.symm

private lemma disjoint_prodMap_LL_RR {m n : ℕ} (A : Finset (Fin m × Fin m))
    (B : Finset (Fin n × Fin n)) :
    Disjoint
      (A.map (Function.Embedding.prodMap (Fin.castAddEmb n) (Fin.castAddEmb n)))
      (B.map (Function.Embedding.prodMap (Fin.natAddEmb m) (Fin.natAddEmb m))) := by
  rw [Finset.disjoint_left]
  intro _ hp1 hp2
  rw [Finset.mem_map] at hp1 hp2
  obtain ⟨⟨a, _⟩, _, rfl⟩ := hp1
  obtain ⟨⟨b, _⟩, _, hb⟩ := hp2
  exact castAdd_ne_natAdd a b (congr_arg Prod.fst hb).symm

private lemma disjoint_prodMap_LR {m n : ℕ} (A : Finset (Fin m × Fin m))
    (B : Finset (Fin n × Fin n)) (L : Finset (Fin m)) (F : Finset (Fin n)) :
    Disjoint
      (A.map (Function.Embedding.prodMap (Fin.castAddEmb n) (Fin.castAddEmb n)) ∪
       B.map (Function.Embedding.prodMap (Fin.natAddEmb m) (Fin.natAddEmb m)))
      (L.map (Fin.castAddEmb n) ×ˢ F.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro _ hp1 hp2
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_prodMap, Prod.map_apply,
    Prod.exists] at hp1
  simp only [Finset.mem_product, Finset.mem_map] at hp2
  rcases hp1 with ⟨_, b, _, rfl⟩ | ⟨a, _, _, rfl⟩
  · obtain ⟨_, ⟨y, _, hy⟩⟩ := hp2; exact castAdd_ne_natAdd b y hy.symm
  · obtain ⟨⟨x, _, hx⟩, _⟩ := hp2; exact castAdd_ne_natAdd x a hx

private lemma disjoint_prodMap_RL {m n : ℕ} (A : Finset (Fin m × Fin m))
    (B : Finset (Fin n × Fin n)) (L : Finset (Fin n)) (F : Finset (Fin m)) :
    Disjoint
      (A.map (Function.Embedding.prodMap (Fin.castAddEmb n) (Fin.castAddEmb n)) ∪
       B.map (Function.Embedding.prodMap (Fin.natAddEmb m) (Fin.natAddEmb m)))
      (L.map (Fin.natAddEmb m) ×ˢ F.map (Fin.castAddEmb n)) := by
  rw [Finset.disjoint_left]
  intro _ hp1 hp2
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_prodMap, Prod.map_apply,
    Prod.exists] at hp1
  simp only [Finset.mem_product, Finset.mem_map] at hp2
  rcases hp1 with ⟨a, _, _, rfl⟩ | ⟨_, b, _, rfl⟩
  · obtain ⟨⟨x, _, hx⟩, _⟩ := hp2; exact castAdd_ne_natAdd a x hx.symm
  · obtain ⟨_, ⟨y, _, hy⟩⟩ := hp2; exact castAdd_ne_natAdd y b hy

/-! ### Inductive Glushkov Position Sets (`First`, `Last`, `Follow`, `Follow*`) -/

/-- The set `First(r)` of initial positions of a regular expression (`main.tex:921-931`). -/
public def glushkovFirst {α : Type*} : (r : RegularExpression α) → Finset (Fin (alphaSize r))
  | .zero => ∅
  | .epsilon => ∅
  | .char _ => {⟨0, Nat.zero_lt_one⟩}
  | .plus r s =>
      (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))
  | .comp r s =>
      if r.matchEpsilon then
        (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
          (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))
      else
        (glushkovFirst r).map (Fin.castAddEmb (alphaSize s))
  | .star r => glushkovFirst r

/-- The set `Last(r)` of final positions of a regular expression (`main.tex:933-936`). -/
public def glushkovLast {α : Type*} : (r : RegularExpression α) → Finset (Fin (alphaSize r))
  | .zero => ∅
  | .epsilon => ∅
  | .char _ => {⟨0, Nat.zero_lt_one⟩}
  | .plus r s =>
      (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
  | .comp r s =>
      if s.matchEpsilon then
        (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
          (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
      else
        (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
  | .star r => glushkovLast r

/-- Cross-edges `Cross(r, s) = Last(r) × First(s) ∪ Last(s) × First(r)` (`main.tex:967-969`). -/
public def glushkovCross {α : Type*} (r s : RegularExpression α) :
    Finset (Fin (alphaSize r + alphaSize s) × Fin (alphaSize r + alphaSize s)) :=
  ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ×ˢ
      (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))) ∪
    ((glushkovLast s).map (Fin.natAddEmb (alphaSize r)) ×ˢ
      (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)))

/-- Simultaneous inductive definition of `(Follow(r), Follow*(r))` (`main.tex:941-965`). -/
private def glushkovFollowPair {α : Type*} :
    (r : RegularExpression α) →
      Finset (Fin (alphaSize r) × Fin (alphaSize r)) ×
        Finset (Fin (alphaSize r) × Fin (alphaSize r))
  | .zero => (∅, ∅)
  | .epsilon => (∅, ∅)
  | .char _ => (∅, {(⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)})
  | .plus r s =>
      let (fr, fsr) := glushkovFollowPair r
      let (fs, fss) := glushkovFollowPair s
      let eL := Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
        (Fin.castAddEmb (alphaSize s))
      let eR := Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
        (Fin.natAddEmb (alphaSize r))
      (fr.map eL ∪ fs.map eR, fsr.map eL ∪ fss.map eR ∪ glushkovCross r s)
  | .comp r s =>
      let (fr, fsr) := glushkovFollowPair r
      let (fs, fss) := glushkovFollowPair s
      let eL := Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
        (Fin.castAddEmb (alphaSize s))
      let eR := Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
        (Fin.natAddEmb (alphaSize r))
      let fComp := fr.map eL ∪ fs.map eR ∪
        ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ×ˢ
          (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)))
      let leftPart := if s.matchEpsilon then fsr else fr
      let rightPart := if r.matchEpsilon then fss else fs
      (fComp, leftPart.map eL ∪ rightPart.map eR ∪ glushkovCross r s)
  | .star r =>
      let (_, fsr) := glushkovFollowPair r
      (fsr, fsr)

/-- The set `Follow(r)` of adjacent position pairs (`main.tex:943-947`). -/
public def glushkovFollow {α : Type*} (r : RegularExpression α) :
    Finset (Fin (alphaSize r) × Fin (alphaSize r)) :=
  (glushkovFollowPair r).1

/-- The auxiliary set `Follow*(r)` of starred adjacent position pairs (`main.tex:955-965`). -/
public def glushkovFollowStar {α : Type*} (r : RegularExpression α) :
    Finset (Fin (alphaSize r) × Fin (alphaSize r)) :=
  (glushkovFollowPair r).2

private lemma map_prodMap_product {α β γ δ : Type*} (f : α ↪ γ) (g : β ↪ δ)
    (s : Finset α) (t : Finset β) :
    (s ×ˢ t).map (f.prodMap g) = s.map f ×ˢ t.map g := by
  ext ⟨c, d⟩
  simp only [Finset.mem_map, Finset.mem_product, Function.Embedding.coe_prodMap, Prod.map_apply,
    Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h1, h2⟩ ↦ ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩,
    fun ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h1, h2⟩⟩

/-- Exact Glushkov identity `Follow*(r) = Follow(r) ∪ (Last(r) × First(r))`. -/
public theorem glushkovFollowStar_eq_union {α : Type*} (r : RegularExpression α) :
    glushkovFollowStar r = glushkovFollow r ∪ (glushkovLast r ×ˢ glushkovFirst r) := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ =>
      change ({(⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)} : Finset (Fin 1 × Fin 1)) =
        ∅ ∪ ({⟨0, Nat.zero_lt_one⟩} ×ˢ {⟨0, Nat.zero_lt_one⟩})
      ext ⟨i, j⟩; simp
  | plus r s ihr ihs =>
      change (((glushkovFollowPair r).2.map
          (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
            (Fin.castAddEmb (alphaSize s))) ∪
          (glushkovFollowPair s).2.map
          (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
            (Fin.natAddEmb (alphaSize r))) ∪
          glushkovCross r s) : Finset (Fin (alphaSize r + alphaSize s) ×
            Fin (alphaSize r + alphaSize s))) =
        (((glushkovFollowPair r).1.map
          (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
            (Fin.castAddEmb (alphaSize s))) ∪
          (glushkovFollowPair s).1.map
          (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
            (Fin.natAddEmb (alphaSize r)))) ∪
          (((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
            (glushkovLast s).map (Fin.natAddEmb (alphaSize r))) ×ˢ
           ((glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
            (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)))))
      have hr : (glushkovFollowPair r).2 =
          (glushkovFollowPair r).1 ∪ glushkovLast r ×ˢ glushkovFirst r := ihr
      have hs : (glushkovFollowPair s).2 =
          (glushkovFollowPair s).1 ∪ glushkovLast s ×ˢ glushkovFirst s := ihs
      rw [hr, hs, glushkovCross, Finset.map_union, Finset.map_union, map_prodMap_product,
        map_prodMap_product, Finset.union_product, Finset.product_union, Finset.product_union]
      ext p; simp only [Finset.mem_union]; tauto
  | comp r s ihr ihs =>
      change (((if s.matchEpsilon then (glushkovFollowPair r).2
            else (glushkovFollowPair r).1).map
          (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
            (Fin.castAddEmb (alphaSize s))) ∪
          (if r.matchEpsilon then (glushkovFollowPair s).2
            else (glushkovFollowPair s).1).map
          (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
            (Fin.natAddEmb (alphaSize r))) ∪
          glushkovCross r s) : Finset (Fin (alphaSize r + alphaSize s) ×
            Fin (alphaSize r + alphaSize s))) =
        (((glushkovFollowPair r).1.map
          (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
            (Fin.castAddEmb (alphaSize s))) ∪
          (glushkovFollowPair s).1.map
          (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
            (Fin.natAddEmb (alphaSize r))) ∪
          ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ×ˢ
            (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)))) ∪
          ((if s.matchEpsilon then
              (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
                (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
            else (glushkovLast s).map (Fin.natAddEmb (alphaSize r))) ×ˢ
           (if r.matchEpsilon then
              (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
                (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))
            else (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)))))
      have hr2 : (glushkovFollowPair r).2 =
          (glushkovFollowPair r).1 ∪ glushkovLast r ×ˢ glushkovFirst r := ihr
      have hs2 : (glushkovFollowPair s).2 =
          (glushkovFollowPair s).1 ∪ glushkovLast s ×ˢ glushkovFirst s := ihs
      cases hr : r.matchEpsilon <;> cases hs : s.matchEpsilon
      · rw [glushkovCross]; simp only [Bool.false_eq_true, ↓reduceIte]
        ext p; simp only [Finset.mem_union]; tauto
      · rw [glushkovCross]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hr2, Finset.map_union, map_prodMap_product, Finset.union_product]
        ext p; simp only [Finset.mem_union]; tauto
      · rw [glushkovCross]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs2, Finset.map_union, map_prodMap_product, Finset.product_union]
        ext p; simp only [Finset.mem_union]; tauto
      · rw [glushkovCross]; simp only [↓reduceIte]
        rw [hr2, hs2, Finset.map_union, Finset.map_union, map_prodMap_product, map_prodMap_product,
          Finset.union_product, Finset.product_union, Finset.product_union]
        ext p; simp only [Finset.mem_union]; tauto
  | star r ihr =>
      change (glushkovFollowStar r : Finset (Fin (alphaSize r) × Fin (alphaSize r))) =
        glushkovFollowStar r ∪ (glushkovLast r ×ˢ glushkovFirst r)
      have hsub : glushkovLast r ×ˢ glushkovFirst r ⊆ glushkovFollowStar r := by
        rw [ihr]; exact Finset.subset_union_right
      exact (Finset.union_eq_left.mpr hsub).symm

/-! ### The Glushkov Automaton on `Cslib.Automata.NA.FinAcc` and Cardinality Functions -/

/-- The Glushkov automaton `A_pos(r)` on `Cslib`'s canonical `Cslib.Automata.NA.FinAcc`
(`main.tex:701-707`), with state space `Option (Fin (alphaSize r))` (`none` = initial state `0`,
`some i` = letter position `i`). -/
public def glushkovAutomaton {α : Type*} (r : RegularExpression α) :
    Cslib.Automata.NA.FinAcc (Option (Fin (alphaSize r))) α where
  Tr s a s' :=
    ∃ j : Fin (alphaSize r), s' = some j ∧ posLetter r j = a ∧
      ((s = none ∧ j ∈ glushkovFirst r) ∨
        ∃ i : Fin (alphaSize r), s = some i ∧ (i, j) ∈ glushkovFollow r)
  start := {none}
  accept := {s | (s = none ∧ r.matchEpsilon = true) ∨
    ∃ i : Fin (alphaSize r), s = some i ∧ i ∈ glushkovLast r}

/-- Exact finite transition set `δ_pos(r)` of `glushkovAutomaton r` (`main.tex:702-704`). -/
public def glushkovTransitions {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    Finset (Option (Fin (alphaSize r)) × α × Option (Fin (alphaSize r))) :=
  (glushkovFirst r).image (fun j ↦ (none, posLetter r j, some j)) ∪
    (glushkovFollow r).image (fun p ↦ (some p.1, posLetter r p.2, some p.2))

/-- Membership in `glushkovTransitions r` matches `(glushkovAutomaton r).Tr` identically. -/
public theorem mem_glushkovTransitions_iff {α : Type*} [DecidableEq α]
    (r : RegularExpression α) (s : Option (Fin (alphaSize r))) (a : α)
    (s' : Option (Fin (alphaSize r))) :
    (s, a, s') ∈ glushkovTransitions r ↔ (glushkovAutomaton r).Tr s a s' := by
  simp only [glushkovTransitions, glushkovAutomaton, Finset.mem_union, Finset.mem_image,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (⟨j, hj, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩)
    · exact ⟨j, rfl, rfl, Or.inl ⟨rfl, hj⟩⟩
    · exact ⟨j, rfl, rfl, Or.inr ⟨i, rfl, hij⟩⟩
  · rintro ⟨j, rfl, rfl, ⟨rfl, hj⟩ | ⟨i, rfl, hij⟩⟩
    · exact Or.inl ⟨j, hj, rfl, rfl, rfl⟩
    · exact Or.inr ⟨i, j, hij, rfl, rfl, rfl⟩

/-- The state space of `glushkovAutomaton r` has cardinality `|r|_Σ + 1` (`main.tex:692-693`). -/
public theorem glushkovAutomaton_state_card {α : Type*} (r : RegularExpression α) :
    Fintype.card (Option (Fin (alphaSize r))) = alphaSize r + 1 := by
  simp

/-- Cardinality `\first(r) = |First(r)|` (`main.tex:988-996`). -/
public def firstCount {α : Type*} : RegularExpression α → ℕ
  | .zero => 0
  | .epsilon => 0
  | .char _ => 1
  | .plus r s => firstCount r + firstCount s
  | .comp r s => if r.matchEpsilon then firstCount r + firstCount s else firstCount r
  | .star r => firstCount r

/-- Cardinality `\last(r) = |Last(r)|` (`main.tex:1006-1007`). -/
public def lastCount {α : Type*} : RegularExpression α → ℕ
  | .zero => 0
  | .epsilon => 0
  | .char _ => 1
  | .plus r s => lastCount r + lastCount s
  | .comp r s => if s.matchEpsilon then lastCount r + lastCount s else lastCount s
  | .star r => lastCount r

/-- Simultaneous inductive counts `(\edges(r), \edges^\star(r))` (`main.tex:1008-1049`). -/
private def followCountPair {α : Type*} : RegularExpression α → ℕ × ℕ
  | .zero => (0, 0)
  | .epsilon => (0, 0)
  | .char _ => (0, 1)
  | .plus r s =>
      let (er, esr) := followCountPair r
      let (es, ess) := followCountPair s
      (er + es, esr + ess + lastCount r * firstCount s + lastCount s * firstCount r)
  | .comp r s =>
      let (er, esr) := followCountPair r
      let (es, ess) := followCountPair s
      let eComp := er + es + lastCount r * firstCount s
      let eStar :=
        (if s.matchEpsilon then esr else er) + (if r.matchEpsilon then ess else es) +
          lastCount r * firstCount s + lastCount s * firstCount r
      (eComp, eStar)
  | .star r =>
      let (_, esr) := followCountPair r
      (esr, esr)

/-- Cardinality `\edges(r) = |Follow(r)|` (`main.tex:1010-1015`). -/
public def followCount {α : Type*} (r : RegularExpression α) : ℕ :=
  (followCountPair r).1

/-- Cardinality `\edges^\star(r) = |Follow*(r)|` (`main.tex:1020-1044`). -/
public def followStarCount {α : Type*} (r : RegularExpression α) : ℕ :=
  (followCountPair r).2

/-- Total transition count `\trans(r) = \first(r) + \edges(r)` (`main.tex:1100`). -/
public def transCount {α : Type*} (r : RegularExpression α) : ℕ :=
  firstCount r + followCount r

section CountAPI

variable {α : Type*}

@[simp] public lemma firstCount_zero : firstCount (0 : RegularExpression α) = 0 := by rfl
@[simp] public lemma firstCount_epsilon : firstCount (1 : RegularExpression α) = 0 := by rfl
@[simp] public lemma firstCount_char (a : α) : firstCount (.char a) = 1 := by rfl
@[simp] public lemma firstCount_plus (r s : RegularExpression α) :
    firstCount (r + s) = firstCount r + firstCount s := by rfl
@[simp] public lemma firstCount_comp (r s : RegularExpression α) :
    firstCount (r * s) =
      if r.matchEpsilon then firstCount r + firstCount s else firstCount r := by rfl
@[simp] public lemma firstCount_star (r : RegularExpression α) :
    firstCount (.star r) = firstCount r := by rfl

@[simp] public lemma lastCount_zero : lastCount (0 : RegularExpression α) = 0 := by rfl
@[simp] public lemma lastCount_epsilon : lastCount (1 : RegularExpression α) = 0 := by rfl
@[simp] public lemma lastCount_char (a : α) : lastCount (.char a) = 1 := by rfl
@[simp] public lemma lastCount_plus (r s : RegularExpression α) :
    lastCount (r + s) = lastCount r + lastCount s := by rfl
@[simp] public lemma lastCount_comp (r s : RegularExpression α) :
    lastCount (r * s) =
      if s.matchEpsilon then lastCount r + lastCount s else lastCount s := by rfl
@[simp] public lemma lastCount_star (r : RegularExpression α) :
    lastCount (.star r) = lastCount r := by rfl

@[simp] public lemma followCount_zero : followCount (0 : RegularExpression α) = 0 := by rfl
@[simp] public lemma followCount_epsilon :
    followCount (1 : RegularExpression α) = 0 := by rfl
@[simp] public lemma followCount_char (a : α) : followCount (.char a) = 0 := by rfl
@[simp] public lemma followCount_plus (r s : RegularExpression α) :
    followCount (r + s) = followCount r + followCount s := by rfl
@[simp] public lemma followCount_comp (r s : RegularExpression α) :
    followCount (r * s) =
      followCount r + followCount s + lastCount r * firstCount s := by rfl
@[simp] public lemma followCount_star (r : RegularExpression α) :
    followCount (.star r) = followStarCount r := by rfl

@[simp] public lemma followStarCount_zero :
    followStarCount (0 : RegularExpression α) = 0 := by rfl
@[simp] public lemma followStarCount_epsilon :
    followStarCount (1 : RegularExpression α) = 0 := by rfl
@[simp] public lemma followStarCount_char (a : α) : followStarCount (.char a) = 1 := by rfl
@[simp] public lemma followStarCount_plus (r s : RegularExpression α) :
    followStarCount (r + s) =
      followStarCount r + followStarCount s +
        lastCount r * firstCount s + lastCount s * firstCount r := by rfl
@[simp] public lemma followStarCount_comp (r s : RegularExpression α) :
    followStarCount (r * s) =
      (if s.matchEpsilon then followStarCount r else followCount r) +
      (if r.matchEpsilon then followStarCount s else followCount s) +
      lastCount r * firstCount s + lastCount s * firstCount r := by rfl
@[simp] public lemma followStarCount_star (r : RegularExpression α) :
    followStarCount (.star r) = followStarCount r := by rfl

public lemma transCount_eq (r : RegularExpression α) :
    transCount r = firstCount r + followCount r := by rfl

end CountAPI

/-- `(glushkovFirst r).card = firstCount r`. -/
public theorem glushkovFirst_card {α : Type*} (r : RegularExpression α) :
    (glushkovFirst r).card = firstCount r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus r s ihr ihs =>
      change ((glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))).card = firstCount r + firstCount s
      rw [Finset.card_union_of_disjoint (disjoint_map_castAdd_natAdd _ _), Finset.card_map,
        Finset.card_map, ihr, ihs]
  | comp r s ihr ihs =>
      cases hr : r.matchEpsilon
      · change ((if r.matchEpsilon then _ else
          (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)))).card = firstCount (r * s)
        simp only [hr, Bool.false_eq_true, ↓reduceIte, firstCount_comp, Finset.card_map, ihr]
      · change ((if r.matchEpsilon then
          (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
            (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)) else _)).card = firstCount (r * s)
        simp only [hr, ↓reduceIte, firstCount_comp]
        rw [Finset.card_union_of_disjoint (disjoint_map_castAdd_natAdd _ _), Finset.card_map,
          Finset.card_map, ihr, ihs]
  | star r ihr => exact ihr

/-- `(glushkovLast r).card = lastCount r`. -/
public theorem glushkovLast_card {α : Type*} (r : RegularExpression α) :
    (glushkovLast r).card = lastCount r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus r s ihr ihs =>
      change ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovLast s).map (Fin.natAddEmb (alphaSize r))).card = lastCount r + lastCount s
      rw [Finset.card_union_of_disjoint (disjoint_map_castAdd_natAdd _ _), Finset.card_map,
        Finset.card_map, ihr, ihs]
  | comp r s ihr ihs =>
      cases hs : s.matchEpsilon
      · change ((if s.matchEpsilon then _ else
          (glushkovLast s).map (Fin.natAddEmb (alphaSize r)))).card = lastCount (r * s)
        simp only [hs, Bool.false_eq_true, ↓reduceIte, lastCount_comp, Finset.card_map, ihs]
      · change ((if s.matchEpsilon then
          (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
            (glushkovLast s).map (Fin.natAddEmb (alphaSize r)) else _)).card = lastCount (r * s)
        simp only [hs, ↓reduceIte, lastCount_comp]
        rw [Finset.card_union_of_disjoint (disjoint_map_castAdd_natAdd _ _), Finset.card_map,
          Finset.card_map, ihr, ihs]
  | star r ihr => exact ihr

private lemma glushkovCross_card {α : Type*} (r s : RegularExpression α) :
    (glushkovCross r s).card = lastCount r * firstCount s + lastCount s * firstCount r := by
  rw [glushkovCross, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_map, glushkovLast_card, glushkovFirst_card]
  · rw [Finset.disjoint_left]
    intro _ hp1 hp2
    simp only [Finset.mem_product, Finset.mem_map] at hp1 hp2
    obtain ⟨⟨x, _, hx1⟩, _⟩ := hp1
    obtain ⟨⟨y, _, hy2⟩, _⟩ := hp2
    exact castAdd_ne_natAdd x y (hx1.trans hy2.symm)

private lemma glushkovFollowPair_card {α : Type*} (r : RegularExpression α) :
    ((glushkovFollowPair r).1.card, (glushkovFollowPair r).2.card) = followCountPair r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus r s ihr ihs =>
      have h1r : (glushkovFollowPair r).1.card = (followCountPair r).1 := congr_arg Prod.fst ihr
      have h2r : (glushkovFollowPair r).2.card = (followCountPair r).2 := congr_arg Prod.snd ihr
      have h1s : (glushkovFollowPair s).1.card = (followCountPair s).1 := congr_arg Prod.fst ihs
      have h2s : (glushkovFollowPair s).2.card = (followCountPair s).2 := congr_arg Prod.snd ihs
      have hdisjC : Disjoint
          ((glushkovFollowPair r).2.map
            (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
              (Fin.castAddEmb (alphaSize s))) ∪
           (glushkovFollowPair s).2.map
            (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
              (Fin.natAddEmb (alphaSize r))))
          (glushkovCross r s) :=
        Finset.disjoint_union_right.mpr ⟨disjoint_prodMap_LR _ _ _ _, disjoint_prodMap_RL _ _ _ _⟩
      apply Prod.ext
      · change (((glushkovFollowPair r).1.map
            (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
              (Fin.castAddEmb (alphaSize s))) ∪
          (glushkovFollowPair s).1.map
            (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
              (Fin.natAddEmb (alphaSize r)))) :
            Finset (Fin (alphaSize r + alphaSize s) × Fin (alphaSize r + alphaSize s))).card =
          (followCountPair r).1 + (followCountPair s).1
        rw [Finset.card_union_of_disjoint (disjoint_prodMap_LL_RR _ _), Finset.card_map,
          Finset.card_map, h1r, h1s]
      · change (((glushkovFollowPair r).2.map
            (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
              (Fin.castAddEmb (alphaSize s))) ∪
          (glushkovFollowPair s).2.map
            (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
              (Fin.natAddEmb (alphaSize r))) ∪
          glushkovCross r s) :
            Finset (Fin (alphaSize r + alphaSize s) × Fin (alphaSize r + alphaSize s))).card =
          (followCountPair r).2 + (followCountPair s).2 +
            lastCount r * firstCount s + lastCount s * firstCount r
        rw [Finset.card_union_of_disjoint hdisjC,
          Finset.card_union_of_disjoint (disjoint_prodMap_LL_RR _ _), Finset.card_map,
          Finset.card_map, glushkovCross_card, h2r, h2s]
        ring
  | comp r s ihr ihs =>
      have h1r : (glushkovFollowPair r).1.card = (followCountPair r).1 := congr_arg Prod.fst ihr
      have h2r : (glushkovFollowPair r).2.card = (followCountPair r).2 := congr_arg Prod.snd ihr
      have h1s : (glushkovFollowPair s).1.card = (followCountPair s).1 := congr_arg Prod.fst ihs
      have h2s : (glushkovFollowPair s).2.card = (followCountPair s).2 := congr_arg Prod.snd ihs
      apply Prod.ext
      · change (((glushkovFollowPair r).1.map
            (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
              (Fin.castAddEmb (alphaSize s))) ∪
          (glushkovFollowPair s).1.map
            (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
              (Fin.natAddEmb (alphaSize r))) ∪
          ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ×ˢ
            (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)))) :
            Finset (Fin (alphaSize r + alphaSize s) × Fin (alphaSize r + alphaSize s))).card =
          (followCountPair r).1 + (followCountPair s).1 + lastCount r * firstCount s
        rw [Finset.card_union_of_disjoint (disjoint_prodMap_LR _ _ _ _),
          Finset.card_union_of_disjoint (disjoint_prodMap_LL_RR _ _), Finset.card_map,
          Finset.card_map, Finset.card_product, Finset.card_map, Finset.card_map,
          glushkovLast_card, glushkovFirst_card, h1r, h1s]
      · change (((if s.matchEpsilon then (glushkovFollowPair r).2
            else (glushkovFollowPair r).1).map
              (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
                (Fin.castAddEmb (alphaSize s))) ∪
          (if r.matchEpsilon then (glushkovFollowPair s).2
            else (glushkovFollowPair s).1).map
              (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
                (Fin.natAddEmb (alphaSize r))) ∪
          glushkovCross r s) :
            Finset (Fin (alphaSize r + alphaSize s) × Fin (alphaSize r + alphaSize s))).card =
          (if s.matchEpsilon then (followCountPair r).2 else (followCountPair r).1) +
            (if r.matchEpsilon then (followCountPair s).2 else (followCountPair s).1) +
            lastCount r * firstCount s + lastCount s * firstCount r
        have hdisjC : Disjoint
            ((if s.matchEpsilon then (glushkovFollowPair r).2
              else (glushkovFollowPair r).1).map
                (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
                  (Fin.castAddEmb (alphaSize s))) ∪
             (if r.matchEpsilon then (glushkovFollowPair s).2
              else (glushkovFollowPair s).1).map
                (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
                  (Fin.natAddEmb (alphaSize r))))
            (glushkovCross r s) :=
          Finset.disjoint_union_right.mpr
            ⟨disjoint_prodMap_LR _ _ _ _, disjoint_prodMap_RL _ _ _ _⟩
        rw [Finset.card_union_of_disjoint hdisjC,
          Finset.card_union_of_disjoint (disjoint_prodMap_LL_RR _ _), Finset.card_map,
          Finset.card_map, glushkovCross_card]
        cases hr : r.matchEpsilon <;> cases hs : s.matchEpsilon <;>
          simp only [↓reduceIte, Bool.false_eq_true, h1r, h2r, h1s, h2s] <;> ring
  | star r ihr =>
      have h2r : (glushkovFollowPair r).2.card = (followCountPair r).2 := congr_arg Prod.snd ihr
      exact Prod.ext h2r h2r

/-- `(glushkovFollow r).card = followCount r`. -/
public theorem glushkovFollow_card {α : Type*} (r : RegularExpression α) :
    (glushkovFollow r).card = followCount r :=
  congr_arg Prod.fst (glushkovFollowPair_card r)

/-- `(glushkovFollowStar r).card = followStarCount r`. -/
public theorem glushkovFollowStar_card {α : Type*} (r : RegularExpression α) :
    (glushkovFollowStar r).card = followStarCount r :=
  congr_arg Prod.snd (glushkovFollowPair_card r)

/-- Exact transition count of the Glushkov automaton:
`(glushkovTransitions r).card = transCount r = firstCount r + followCount r` (`main.tex:1100`). -/
public theorem glushkovTransitions_card {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    (glushkovTransitions r).card = transCount r := by
  rw [glushkovTransitions, transCount, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact h.2.2),
      Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact Prod.ext h.1 h.2.2),
      glushkovFirst_card, glushkovFollow_card]
  · rw [Finset.disjoint_left]
    intro _ hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    simp at h

/-! ### Local-Language Characterization API for `GlushkovLanguage` -/

/-- Local-language predicate characterizing marked Glushkov words. -/
public def isGlushkovWord {α : Type*} (r : RegularExpression α) :
    List (Fin (alphaSize r)) → Prop
  | [] => r.matchEpsilon = true
  | i :: u =>
      i ∈ glushkovFirst r ∧
        List.IsChain (fun a b ↦ (a, b) ∈ glushkovFollow r) (i :: u) ∧
        (i :: u).getLast (List.cons_ne_nil i u) ∈ glushkovLast r

@[simp] public lemma isGlushkovWord_nil {α : Type*} (r : RegularExpression α) :
    isGlushkovWord r [] ↔ r.matchEpsilon = true := by rfl

public lemma isGlushkovWord_cons {α : Type*} (r : RegularExpression α)
    (i : Fin (alphaSize r)) (u : List (Fin (alphaSize r))) :
    isGlushkovWord r (i :: u) ↔
      i ∈ glushkovFirst r ∧
        List.IsChain (fun a b ↦ (a, b) ∈ glushkovFollow r) (i :: u) ∧
        (i :: u).getLast (List.cons_ne_nil i u) ∈ glushkovLast r := by rfl

@[simp] public lemma markPositions_epsilon {α : Type*} :
    markPositions (1 : RegularExpression α) = 1 := by rfl
@[simp] public lemma markPositions_char {α : Type*} (a : α) :
    markPositions (.char a) = .char ⟨0, Nat.zero_lt_one⟩ := by rfl
@[simp] public lemma markPositions_plus {α : Type*} (r s : RegularExpression α) :
    markPositions (r + s) =
      (markPositions r).map (Fin.castAdd (alphaSize s)) +
        (markPositions s).map (Fin.natAdd (alphaSize r)) := by rfl
@[simp] public lemma markPositions_comp {α : Type*} (r s : RegularExpression α) :
    markPositions (r * s) =
      (markPositions r).map (Fin.castAdd (alphaSize s)) *
        (markPositions s).map (Fin.natAdd (alphaSize r)) := by rfl
@[simp] public lemma markPositions_star {α : Type*} (r : RegularExpression α) :
    markPositions (.star r) = .star (markPositions r) := by rfl

@[simp] public lemma glushkovFirst_epsilon {α : Type*} :
    glushkovFirst (1 : RegularExpression α) = ∅ := by rfl
@[simp] public lemma glushkovFirst_char {α : Type*} (a : α) :
    glushkovFirst (.char a) = {⟨0, Nat.zero_lt_one⟩} := by rfl
@[simp] public lemma glushkovFirst_star {α : Type*} (r : RegularExpression α) :
    glushkovFirst (.star r) = glushkovFirst r := by rfl
@[simp] public lemma glushkovLast_epsilon {α : Type*} :
    glushkovLast (1 : RegularExpression α) = ∅ := by rfl
@[simp] public lemma glushkovLast_char {α : Type*} (a : α) :
    glushkovLast (.char a) = {⟨0, Nat.zero_lt_one⟩} := by rfl
@[simp] public lemma glushkovLast_star {α : Type*} (r : RegularExpression α) :
    glushkovLast (.star r) = glushkovLast r := by rfl
@[simp] public lemma glushkovFollow_epsilon {α : Type*} :
    glushkovFollow (1 : RegularExpression α) = ∅ := by rfl
@[simp] public lemma glushkovFollow_char {α : Type*} (a : α) :
    glushkovFollow (.char a) = ∅ := by rfl
@[simp] public lemma glushkovFollow_star {α : Type*} (r : RegularExpression α) :
    glushkovFollow (.star r) = glushkovFollowStar r := by rfl

private lemma mtr_glushkov_some_iff {α : Type*} (r : RegularExpression α)
    (i : Fin (alphaSize r)) (w : List α) (s' : Option (Fin (alphaSize r))) :
    (glushkovAutomaton r).MTr (some i) w s' ↔
      ∃ u : List (Fin (alphaSize r)),
        u.map (posLetter r) = w ∧
        List.IsChain (fun a b ↦ (a, b) ∈ glushkovFollow r) (i :: u) ∧
        s' = some ((i :: u).getLast (List.cons_ne_nil i u)) := by
  induction w generalizing i with
  | nil =>
      constructor
      · intro h
        have hs := Cslib.LTS.MTr.nil_eq _ h
        exact ⟨[], rfl, List.IsChain.singleton i, hs.symm⟩
      · rintro ⟨u, hu, _, rfl⟩
        cases u with
        | nil => exact Cslib.LTS.MTr.refl
        | cons _ _ => simp at hu
  | cons a w ih =>
      constructor
      · intro h
        cases h with
        | stepL htr hmtr =>
            rcases htr with ⟨j, rfl, rfl, ⟨habs, _⟩ | ⟨i', hi', hij⟩⟩
            · cases habs
            · cases hi'
              obtain ⟨u, hu, hch, hs'⟩ := (ih j).mp hmtr
              exact ⟨j :: u, by simp [hu], List.IsChain.cons_cons hij hch, hs'⟩
      · rintro ⟨u, hu, hch, rfl⟩
        cases u with
        | nil => simp at hu
        | cons j u =>
            simp only [List.map_cons, List.cons.injEq] at hu
            rcases hu with ⟨rfl, hu⟩
            have hij : (i, j) ∈ glushkovFollow r := List.IsChain.rel hch
            have hch' : List.IsChain (fun a b ↦ (a, b) ∈ glushkovFollow r) (j :: u) :=
              List.IsChain.tail hch
            refine Cslib.LTS.MTr.stepL ⟨j, rfl, rfl, Or.inr ⟨i, rfl, hij⟩⟩ ?_
            exact (ih j).mpr ⟨u, hu, hch', rfl⟩

public lemma accepts_glushkovAutomaton_iff {α : Type*} (r : RegularExpression α) (w : List α) :
    w ∈ Cslib.Automata.Acceptor.language (glushkovAutomaton r) ↔
      ∃ u : List (Fin (alphaSize r)), u.map (posLetter r) = w ∧ isGlushkovWord r u := by
  simp only [Cslib.Automata.Acceptor.mem_language, Cslib.Automata.Acceptor.Accepts,
    glushkovAutomaton, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  cases w with
  | nil =>
      constructor
      · rintro ⟨s', hs', hmtr⟩
        have hs := Cslib.LTS.MTr.nil_eq _ hmtr
        subst hs
        rcases hs' with ⟨_, heps⟩ | ⟨_, habs, _⟩
        · exact ⟨[], rfl, heps⟩
        · cases habs
      · rintro ⟨u, hu, hgw⟩
        cases u with
        | nil => exact ⟨none, Or.inl ⟨rfl, hgw⟩, Cslib.LTS.MTr.refl⟩
        | cons _ _ => simp at hu
  | cons a w =>
      constructor
      · rintro ⟨s', hs', hmtr⟩
        cases hmtr with
        | stepL htr hmtr' =>
            rcases htr with ⟨i, rfl, rfl, ⟨_, hi⟩ | ⟨_, habs, _⟩⟩
            · obtain ⟨u, hu, hch, hs'eq⟩ := (mtr_glushkov_some_iff r i w s').mp hmtr'
              subst hs'eq
              rcases hs' with ⟨habs, _⟩ | ⟨j, hj_eq, hj_last⟩
              · cases habs
              · cases hj_eq
                exact ⟨i :: u, by simp [hu], hi, hch, hj_last⟩
            · cases habs
      · rintro ⟨u, hu, hgw⟩
        cases u with
        | nil => simp at hu
        | cons i u =>
            simp only [List.map_cons, List.cons.injEq] at hu
            rcases hu with ⟨rfl, hu⟩
            rcases hgw with ⟨hi, hch, hlast⟩
            refine ⟨some ((i :: u).getLast (List.cons_ne_nil i u)),
              Or.inr ⟨_, rfl, hlast⟩, ?_⟩
            refine Cslib.LTS.MTr.stepL ⟨i, rfl, rfl, Or.inl ⟨rfl, hi⟩⟩ ?_
            exact (mtr_glushkov_some_iff r i w _).mpr ⟨u, hu, hch, rfl⟩

public lemma isChain_map_iff {β γ : Type*} {R : γ → γ → Prop} (f : β → γ) (l : List β) :
    List.IsChain R (l.map f) ↔ List.IsChain (fun a b ↦ R (f a) (f b)) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
          simp only [List.map_cons, List.isChain_cons_cons]
          exact and_congr_right fun _ ↦ ih

public lemma isChain_append_iff {β : Type*} {R : β → β → Prop} {u v : List β}
    (hu : u ≠ []) (hv : v ≠ []) :
    List.IsChain R (u ++ v) ↔
      List.IsChain R u ∧ List.IsChain R v ∧ R (u.getLast hu) (v.head hv) := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a u ih =>
      cases u with
      | nil =>
          cases v with
          | nil => exact absurd rfl hv
          | cons b v => simp [and_comm]
      | cons b u =>
          simp only [List.cons_append, List.isChain_cons_cons,
            List.getLast_cons (List.cons_ne_nil b u)]
          rw [← List.cons_append, ih (List.cons_ne_nil b u)]
          tauto

public lemma list_split_castAdd_natAdd {m n : ℕ} (l : List (Fin (m + n)))
    (hno : List.IsChain (fun x y : Fin (m + n) ↦ ¬(m ≤ x.1 ∧ y.1 < m)) l) :
    ∃ (u : List (Fin m)) (v : List (Fin n)),
      l = u.map (Fin.castAdd n) ++ v.map (Fin.natAdd m) := by
  induction l with
  | nil => exact ⟨[], [], rfl⟩
  | cons x l ih =>
      obtain ⟨u, v, huv⟩ := ih hno.tail
      by_cases hx : x.1 < m
      · refine ⟨⟨x.1, hx⟩ :: u, v, ?_⟩
        rw [huv]; simp [Fin.castAdd]
      · have hxm : m ≤ x.1 := Nat.le_of_not_lt hx
        cases u with
        | nil =>
            refine ⟨[], ⟨x.1 - m, by omega⟩ :: v, ?_⟩
            rw [huv]
            simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq, and_true]
            apply Fin.ext; simp [Fin.natAdd]; omega
        | cons a u =>
            have hrel : ¬(m ≤ x.1 ∧ (Fin.castAdd n a).1 < m) := by
              rw [huv] at hno
              exact List.IsChain.rel hno
            exact absurd ⟨hxm, a.2⟩ hrel

public lemma list_all_left_or_right {m n : ℕ} (l : List (Fin (m + n)))
    (hno : List.IsChain (fun x y : Fin (m + n) ↦ (x.1 < m ∧ y.1 < m) ∨ (m ≤ x.1 ∧ m ≤ y.1)) l) :
    (∃ u : List (Fin m), l = u.map (Fin.castAdd n)) ∨
      (∃ v : List (Fin n), l = v.map (Fin.natAdd m)) := by
  induction l with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons x l ih =>
      cases l with
      | nil =>
          by_cases hx : x.1 < m
          · exact Or.inl ⟨[⟨x.1, hx⟩], by simp [Fin.castAdd]⟩
          · refine Or.inr ⟨[⟨x.1 - m, by omega⟩], ?_⟩
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
            apply Fin.ext; simp [Fin.natAdd]; omega
      | cons y l =>
          have hxy := List.IsChain.rel hno
          rcases ih hno.tail with ⟨u, hu⟩ | ⟨v, hv⟩
          · cases u with
            | nil => simp at hu
            | cons a u =>
                have hy : y.1 < m := by
                  have := congr_arg List.head? hu
                  simp only [List.head?_cons, List.map_cons, Option.some.injEq] at this
                  rw [this]; exact a.2
                have hx : x.1 < m := by omega
                left
                refine ⟨⟨x.1, hx⟩ :: a :: u, ?_⟩
                rw [hu]; simp [Fin.castAdd]
          · cases v with
            | nil => simp at hv
            | cons b v =>
                have hy : m ≤ y.1 := by
                  have := congr_arg List.head? hv
                  simp only [List.head?_cons, List.map_cons, Option.some.injEq] at this
                  rw [this]; simp [Fin.natAdd]
                have hx : m ≤ x.1 := by omega
                right
                refine ⟨⟨x.1 - m, by omega⟩ :: b :: v, ?_⟩
                rw [hv]
                simp only [List.map_cons, List.cons.injEq, and_true]
                apply Fin.ext; simp [Fin.natAdd]; omega

/-! Membership projection helpers for `glushkovFirst`, `glushkovLast`, and `glushkovFollow` on
`plus` and `comp` constructors. -/

public lemma mem_glushkovFirst_plus_left {α : Type*} (r s : RegularExpression α)
    (a : Fin (alphaSize r)) :
    Fin.castAdd (alphaSize s) a ∈ glushkovFirst (.plus r s) ↔ a ∈ glushkovFirst r := by
  change Fin.castAdd (alphaSize s) a ∈
    (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
      (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)) ↔ _
  simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨_, ha, heq⟩ ↦ castAdd_inj heq ▸ ha)
      (fun ⟨b, _, heq⟩ ↦ absurd heq.symm (castAdd_ne_natAdd a b)),
    fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩

public lemma mem_glushkovFirst_plus_right {α : Type*} (r s : RegularExpression α)
    (b : Fin (alphaSize s)) :
    Fin.natAdd (alphaSize r) b ∈ glushkovFirst (.plus r s) ↔ b ∈ glushkovFirst s := by
  change Fin.natAdd (alphaSize r) b ∈
    (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
      (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)) ↔ _
  simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨a, _, heq⟩ ↦ absurd heq (castAdd_ne_natAdd a b))
      (fun ⟨_, hb, heq⟩ ↦ natAdd_inj heq ▸ hb),
    fun hb ↦ Or.inr ⟨b, hb, rfl⟩⟩

public lemma mem_glushkovLast_plus_left {α : Type*} (r s : RegularExpression α)
    (a : Fin (alphaSize r)) :
    Fin.castAdd (alphaSize s) a ∈ glushkovLast (.plus r s) ↔ a ∈ glushkovLast r := by
  change Fin.castAdd (alphaSize s) a ∈
    (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
      (glushkovLast s).map (Fin.natAddEmb (alphaSize r)) ↔ _
  simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨_, ha, heq⟩ ↦ castAdd_inj heq ▸ ha)
      (fun ⟨b, _, heq⟩ ↦ absurd heq.symm (castAdd_ne_natAdd a b)),
    fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩

public lemma mem_glushkovLast_plus_right {α : Type*} (r s : RegularExpression α)
    (b : Fin (alphaSize s)) :
    Fin.natAdd (alphaSize r) b ∈ glushkovLast (.plus r s) ↔ b ∈ glushkovLast s := by
  change Fin.natAdd (alphaSize r) b ∈
    (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
      (glushkovLast s).map (Fin.natAddEmb (alphaSize r)) ↔ _
  simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨a, _, heq⟩ ↦ absurd heq (castAdd_ne_natAdd a b))
      (fun ⟨_, hb, heq⟩ ↦ natAdd_inj heq ▸ hb),
    fun hb ↦ Or.inr ⟨b, hb, rfl⟩⟩

private lemma mem_glushkovFollow_plus_iff {α : Type*} (r s : RegularExpression α)
    (i j : Fin (alphaSize r + alphaSize s)) :
    (i, j) ∈ glushkovFollow (.plus r s) ↔
      (∃ a b, (a, b) ∈ glushkovFollow r ∧
        Fin.castAdd (alphaSize s) a = i ∧ Fin.castAdd (alphaSize s) b = j) ∨
      (∃ a b, (a, b) ∈ glushkovFollow s ∧
        Fin.natAdd (alphaSize r) a = i ∧ Fin.natAdd (alphaSize r) b = j) := by
  have h : (i, j) ∈ glushkovFollow (.plus r s) ↔
      (i, j) ∈ (glushkovFollow r).map
          (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
            (Fin.castAddEmb (alphaSize s))) ∪
        (glushkovFollow s).map
          (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
            (Fin.natAddEmb (alphaSize r))) := Iff.rfl
  rw [h]
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_prodMap,
    Prod.map_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Prod.mk.injEq, Prod.exists]

public lemma mem_glushkovFollow_plus_left {α : Type*} (r s : RegularExpression α)
    (a b : Fin (alphaSize r)) :
    (Fin.castAdd (alphaSize s) a, Fin.castAdd (alphaSize s) b) ∈ glushkovFollow (.plus r s) ↔
      (a, b) ∈ glushkovFollow r := by
  rw [mem_glushkovFollow_plus_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, _, hab, h1, h2⟩ ↦ castAdd_inj h1 ▸ castAdd_inj h2 ▸ hab)
      (fun ⟨x, _, _, h1, _⟩ ↦ absurd h1.symm (castAdd_ne_natAdd a x)),
    fun hab ↦ Or.inl ⟨a, b, hab, rfl, rfl⟩⟩

public lemma mem_glushkovFollow_plus_right {α : Type*} (r s : RegularExpression α)
    (a b : Fin (alphaSize s)) :
    (Fin.natAdd (alphaSize r) a, Fin.natAdd (alphaSize r) b) ∈ glushkovFollow (.plus r s) ↔
      (a, b) ∈ glushkovFollow s := by
  rw [mem_glushkovFollow_plus_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨x, _, _, h1, _⟩ ↦ absurd h1 (castAdd_ne_natAdd x a))
      (fun ⟨_, _, hab, h1, h2⟩ ↦ natAdd_inj h1 ▸ natAdd_inj h2 ▸ hab),
    fun hab ↦ Or.inr ⟨a, b, hab, rfl, rfl⟩⟩

public lemma mem_glushkovFirst_comp_left {α : Type*} (r s : RegularExpression α)
    (a : Fin (alphaSize r)) :
    Fin.castAdd (alphaSize s) a ∈ glushkovFirst (.comp r s) ↔ a ∈ glushkovFirst r := by
  change Fin.castAdd (alphaSize s) a ∈
    ((if r.matchEpsilon then
      (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))
    else (glushkovFirst r).map (Fin.castAddEmb (alphaSize s))) :
      Finset (Fin (alphaSize r + alphaSize s))) ↔ _
  cases hr : r.matchEpsilon <;>
    simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  · exact ⟨fun ⟨_, ha, heq⟩ ↦ castAdd_inj heq ▸ ha, fun ha ↦ ⟨a, ha, rfl⟩⟩
  · exact ⟨fun h ↦ h.elim (fun ⟨_, ha, heq⟩ ↦ castAdd_inj heq ▸ ha)
        (fun ⟨b, _, heq⟩ ↦ absurd heq.symm (castAdd_ne_natAdd a b)),
      fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩

public lemma mem_glushkovFirst_comp_right {α : Type*} (r s : RegularExpression α)
    (b : Fin (alphaSize s)) :
    Fin.natAdd (alphaSize r) b ∈ glushkovFirst (.comp r s) ↔
      r.matchEpsilon = true ∧ b ∈ glushkovFirst s := by
  change Fin.natAdd (alphaSize r) b ∈
    ((if r.matchEpsilon then
      (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))
    else (glushkovFirst r).map (Fin.castAddEmb (alphaSize s))) :
      Finset (Fin (alphaSize r + alphaSize s))) ↔ _
  cases hr : r.matchEpsilon <;>
    simp only [↓reduceIte, Bool.false_eq_true, false_and, true_and, Finset.mem_union,
      Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  · exact ⟨fun ⟨a, _, heq⟩ ↦ absurd heq (castAdd_ne_natAdd a b), False.elim⟩
  · exact ⟨fun h ↦ h.elim (fun ⟨a, _, heq⟩ ↦ absurd heq (castAdd_ne_natAdd a b))
        (fun ⟨_, hb, heq⟩ ↦ natAdd_inj heq ▸ hb),
      fun hb ↦ Or.inr ⟨b, hb, rfl⟩⟩

public lemma mem_glushkovLast_comp_left {α : Type*} (r s : RegularExpression α)
    (a : Fin (alphaSize r)) :
    Fin.castAdd (alphaSize s) a ∈ glushkovLast (.comp r s) ↔
      s.matchEpsilon = true ∧ a ∈ glushkovLast r := by
  change Fin.castAdd (alphaSize s) a ∈
    ((if s.matchEpsilon then
      (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
    else (glushkovLast s).map (Fin.natAddEmb (alphaSize r))) :
      Finset (Fin (alphaSize r + alphaSize s))) ↔ _
  cases hs : s.matchEpsilon <;>
    simp only [↓reduceIte, Bool.false_eq_true, false_and, true_and, Finset.mem_union,
      Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  · exact ⟨fun ⟨b, _, heq⟩ ↦ absurd heq.symm (castAdd_ne_natAdd a b), False.elim⟩
  · exact ⟨fun h ↦ h.elim (fun ⟨_, ha, heq⟩ ↦ castAdd_inj heq ▸ ha)
        (fun ⟨b, _, heq⟩ ↦ absurd heq.symm (castAdd_ne_natAdd a b)),
      fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩

public lemma mem_glushkovLast_comp_right {α : Type*} (r s : RegularExpression α)
    (b : Fin (alphaSize s)) :
    Fin.natAdd (alphaSize r) b ∈ glushkovLast (.comp r s) ↔ b ∈ glushkovLast s := by
  change Fin.natAdd (alphaSize r) b ∈
    ((if s.matchEpsilon then
      (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
    else (glushkovLast s).map (Fin.natAddEmb (alphaSize r))) :
      Finset (Fin (alphaSize r + alphaSize s))) ↔ _
  cases hs : s.matchEpsilon <;>
    simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_union, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  · exact ⟨fun ⟨_, hb, heq⟩ ↦ natAdd_inj heq ▸ hb, fun hb ↦ ⟨b, hb, rfl⟩⟩
  · exact ⟨fun h ↦ h.elim (fun ⟨a, _, heq⟩ ↦ absurd heq (castAdd_ne_natAdd a b))
        (fun ⟨_, hb, heq⟩ ↦ natAdd_inj heq ▸ hb),
      fun hb ↦ Or.inr ⟨b, hb, rfl⟩⟩

private lemma mem_glushkovFollow_comp_iff {α : Type*} (r s : RegularExpression α)
    (i j : Fin (alphaSize r + alphaSize s)) :
    (i, j) ∈ glushkovFollow (.comp r s) ↔
      (∃ a b, (a, b) ∈ glushkovFollow r ∧
          Fin.castAdd (alphaSize s) a = i ∧ Fin.castAdd (alphaSize s) b = j) ∨
      (∃ a b, (a, b) ∈ glushkovFollow s ∧
          Fin.natAdd (alphaSize r) a = i ∧ Fin.natAdd (alphaSize r) b = j) ∨
      (∃ a ∈ glushkovLast r, ∃ b ∈ glushkovFirst s,
          Fin.castAdd (alphaSize s) a = i ∧ Fin.natAdd (alphaSize r) b = j) := by
  have h : (i, j) ∈ glushkovFollow (.comp r s) ↔
      (i, j) ∈ (glushkovFollow r).map
          (Function.Embedding.prodMap (Fin.castAddEmb (alphaSize s))
            (Fin.castAddEmb (alphaSize s))) ∪
        (glushkovFollow s).map
          (Function.Embedding.prodMap (Fin.natAddEmb (alphaSize r))
            (Fin.natAddEmb (alphaSize r))) ∪
        ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ×ˢ
          (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))) := Iff.rfl
  rw [h]
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_product, Function.Embedding.coe_prodMap,
    Prod.map_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ((h1 | h2) | ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)
  · rintro (h1 | h2 | ⟨a, ha, b, hb, rfl, rfl⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩

public lemma mem_glushkovFollow_comp_left {α : Type*} (r s : RegularExpression α)
    (a b : Fin (alphaSize r)) :
    (Fin.castAdd (alphaSize s) a, Fin.castAdd (alphaSize s) b) ∈ glushkovFollow (.comp r s) ↔
      (a, b) ∈ glushkovFollow r := by
  rw [mem_glushkovFollow_comp_iff]
  constructor
  · rintro (⟨_, _, hab, h1, h2⟩ | ⟨x, _, _, h1, _⟩ | ⟨_, _, y, _, _, h2⟩)
    · exact castAdd_inj h1 ▸ castAdd_inj h2 ▸ hab
    · exact absurd h1.symm (castAdd_ne_natAdd a x)
    · exact absurd h2.symm (castAdd_ne_natAdd b y)
  · intro hab; exact Or.inl ⟨a, b, hab, rfl, rfl⟩

public lemma mem_glushkovFollow_comp_right {α : Type*} (r s : RegularExpression α)
    (a b : Fin (alphaSize s)) :
    (Fin.natAdd (alphaSize r) a, Fin.natAdd (alphaSize r) b) ∈ glushkovFollow (.comp r s) ↔
      (a, b) ∈ glushkovFollow s := by
  rw [mem_glushkovFollow_comp_iff]
  constructor
  · rintro (⟨x, _, _, h1, _⟩ | ⟨_, _, hab, h1, h2⟩ | ⟨x, _, _, _, h1, _⟩)
    · exact absurd h1 (castAdd_ne_natAdd x a)
    · exact natAdd_inj h1 ▸ natAdd_inj h2 ▸ hab
    · exact absurd h1 (castAdd_ne_natAdd x a)
  · intro hab; exact Or.inr (Or.inl ⟨a, b, hab, rfl, rfl⟩)

public lemma mem_glushkovFollow_comp_cross {α : Type*} (r s : RegularExpression α)
    (a : Fin (alphaSize r)) (b : Fin (alphaSize s)) :
    (Fin.castAdd (alphaSize s) a, Fin.natAdd (alphaSize r) b) ∈ glushkovFollow (.comp r s) ↔
      a ∈ glushkovLast r ∧ b ∈ glushkovFirst s := by
  rw [mem_glushkovFollow_comp_iff]
  constructor
  · rintro (⟨_, y, _, _, h2⟩ | ⟨x, _, _, h1, _⟩ | ⟨x, hx, y, hy, h1, h2⟩)
    · exact absurd h2 (castAdd_ne_natAdd y b)
    · exact absurd h1.symm (castAdd_ne_natAdd a x)
    · exact ⟨castAdd_inj h1 ▸ hx, natAdd_inj h2 ▸ hy⟩
  · rintro ⟨ha, hb⟩; exact Or.inr (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)

public lemma mem_glushkovFirst_plus_cases {α : Type*} (r s : RegularExpression α)
    {i : Fin (alphaSize r + alphaSize s)} (hi : i ∈ glushkovFirst (.plus r s)) :
    (∃ a ∈ glushkovFirst r, Fin.castAdd (alphaSize s) a = i) ∨
      (∃ b ∈ glushkovFirst s, Fin.natAdd (alphaSize r) b = i) := by
  change i ∈ ((glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
    (glushkovFirst s).map (Fin.natAddEmb (alphaSize r)) :
      Finset (Fin (alphaSize r + alphaSize s))) at hi
  simpa only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] using hi

public lemma mem_glushkovFirst_comp_cases {α : Type*} (r s : RegularExpression α)
    {i : Fin (alphaSize r + alphaSize s)} (hi : i ∈ glushkovFirst (.comp r s)) :
    (∃ a ∈ glushkovFirst r, Fin.castAdd (alphaSize s) a = i) ∨
      (r.matchEpsilon = true ∧ ∃ b ∈ glushkovFirst s, Fin.natAdd (alphaSize r) b = i) := by
  change i ∈ ((if r.matchEpsilon then
      (glushkovFirst r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovFirst s).map (Fin.natAddEmb (alphaSize r))
    else (glushkovFirst r).map (Fin.castAddEmb (alphaSize s))) :
      Finset (Fin (alphaSize r + alphaSize s))) at hi
  cases hr : r.matchEpsilon
  · simp only [hr, Bool.false_eq_true, ↓reduceIte, Finset.mem_map, Fin.castAddEmb_apply] at hi
    exact Or.inl hi
  · simp only [hr, ↓reduceIte, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply] at hi
    exact hi.imp id (fun h ↦ ⟨rfl, h⟩)

public lemma mem_glushkovLast_plus_cases {α : Type*} (r s : RegularExpression α)
    {i : Fin (alphaSize r + alphaSize s)} (hi : i ∈ glushkovLast (.plus r s)) :
    (∃ a ∈ glushkovLast r, Fin.castAdd (alphaSize s) a = i) ∨
      (∃ b ∈ glushkovLast s, Fin.natAdd (alphaSize r) b = i) := by
  change i ∈ ((glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
    (glushkovLast s).map (Fin.natAddEmb (alphaSize r)) :
      Finset (Fin (alphaSize r + alphaSize s))) at hi
  simpa only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] using hi

public lemma mem_glushkovLast_comp_cases {α : Type*} (r s : RegularExpression α)
    {i : Fin (alphaSize r + alphaSize s)} (hi : i ∈ glushkovLast (.comp r s)) :
    (s.matchEpsilon = true ∧ ∃ a ∈ glushkovLast r, Fin.castAdd (alphaSize s) a = i) ∨
      (∃ b ∈ glushkovLast s, Fin.natAdd (alphaSize r) b = i) := by
  change i ∈ ((if s.matchEpsilon then
      (glushkovLast r).map (Fin.castAddEmb (alphaSize s)) ∪
        (glushkovLast s).map (Fin.natAddEmb (alphaSize r))
    else (glushkovLast s).map (Fin.natAddEmb (alphaSize r))) :
      Finset (Fin (alphaSize r + alphaSize s))) at hi
  cases hs : s.matchEpsilon
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_map, Fin.natAddEmb_apply] at hi
    exact Or.inr hi
  · simp only [hs, ↓reduceIte, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
      Fin.natAddEmb_apply] at hi
    exact hi.imp (fun h ↦ ⟨rfl, h⟩) id

public lemma mem_glushkovFollow_plus_cases {α : Type*} (r s : RegularExpression α)
    {i j : Fin (alphaSize r + alphaSize s)} (hij : (i, j) ∈ glushkovFollow (.plus r s)) :
    (∃ a b, (a, b) ∈ glushkovFollow r ∧
        Fin.castAdd (alphaSize s) a = i ∧ Fin.castAdd (alphaSize s) b = j) ∨
      (∃ a b, (a, b) ∈ glushkovFollow s ∧
        Fin.natAdd (alphaSize r) a = i ∧ Fin.natAdd (alphaSize r) b = j) :=
  (mem_glushkovFollow_plus_iff r s i j).mp hij

public lemma mem_glushkovFollow_comp_cases {α : Type*} (r s : RegularExpression α)
    {i j : Fin (alphaSize r + alphaSize s)} (hij : (i, j) ∈ glushkovFollow (.comp r s)) :
    (∃ a b, (a, b) ∈ glushkovFollow r ∧
        Fin.castAdd (alphaSize s) a = i ∧ Fin.castAdd (alphaSize s) b = j) ∨
    (∃ a b, (a, b) ∈ glushkovFollow s ∧
        Fin.natAdd (alphaSize r) a = i ∧ Fin.natAdd (alphaSize r) b = j) ∨
    (∃ a ∈ glushkovLast r, ∃ b ∈ glushkovFirst s,
        Fin.castAdd (alphaSize s) a = i ∧ Fin.natAdd (alphaSize r) b = j) :=
  (mem_glushkovFollow_comp_iff r s i j).mp hij

end Papers.arxiv_2103_13175
