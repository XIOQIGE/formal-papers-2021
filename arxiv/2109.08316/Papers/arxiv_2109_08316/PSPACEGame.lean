module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.Encoding
import Mathlib.Tactic.Ring

/-!
# Alternating QBFs and the Section 3 Reachability Game Construction

This module defines alternating `(∀ x, ∃ y)` QBF formulas (`AlternatingQBF`), their Skolem and
counter-Skolem strategy characterizations, the parameterized Section 3 reachability game
construction `qbfGameBuilder` (`main.tex:331-505`, Figure 2), its basic structural properties
(well-formedness, size `2k(2r + 1) + 7`, Büchi coloring, absorbing targets, and transition
lookup lemmas), and the compiling counterexample `fig_winf_counterexample` to the literal
Figure 2 transition at `main.tex:450-451`.

## Main definitions

* `Papers.arxiv_2109_08316.AlternatingQBF`: prenex alternating QBF formula in CNF.
* `Papers.arxiv_2109_08316.qbfGameBuilder`, `qbfGame`, `qbfGameLiteral`: repaired and literal
  Figure 2 reachability games `G_ψ`.
* `Papers.arxiv_2109_08316.figWinfCounterexampleQBF`: invalid 1-round QBF witnessing the
  missing post-clause `P₁` exit check in literal Figure 2.

## Main results

* `Papers.arxiv_2109_08316.AlternatingQBF.valid_iff_exists_skolem`,
  `not_valid_iff_exists_counterSkolem`: strategy characterizations of QBF validity.
* `Papers.arxiv_2109_08316.qbfGame_size`: exact vertex count `2k(2r + 1) + 7`.
* `Papers.arxiv_2109_08316.fig_winf_counterexample`: `¬ψ₀.Valid` while `P₂` wins against all
  `2`-transducers in `qbfGameLiteral ψ₀`.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib

/-! ### Alternating `(∀ x, ∃ y)` QBF Formulas -/

/-- A prenex alternating QBF formula `∀ x₀ ∃ y₀ ⋯ ∀ x_{k-1} ∃ y_{k-1}, C₀ ∧ ⋯ ∧ C_{r-1}`
(`main.tex:332`), where each literal `((isY, idx), pol)` refers to `x_idx` (`isY = false`) or
`y_idx` (`isY = true`) with polarity `pol`. -/
@[ext]
structure AlternatingQBF where
  /-- Number of alternating `(∀ xᵢ, ∃ yᵢ)` quantifier rounds `k`. -/
  numRounds : ℕ
  /-- List of clauses `C₀, …, C_{r-1}`. -/
  clauses : List (List ((Bool × ℕ) × Bool))
  deriving DecidableEq

namespace AlternatingQBF

/-- Evaluate a single clause under `(x, y)` truth assignments. -/
@[expose]
def evalClause (xs ys : ℕ → Bool) (c : List ((Bool × ℕ) × Bool)) : Bool :=
  c.any fun l => (if l.1.1 then ys l.1.2 else xs l.1.2) == l.2

/-- Semantic characterization of `evalClause` returning `true`. -/
theorem evalClause_eq_true_iff (xs ys : ℕ → Bool) (c : List ((Bool × ℕ) × Bool)) :
    evalClause xs ys c = true ↔
      ∃ l ∈ c, (if l.1.1 then ys l.1.2 else xs l.1.2) = l.2 := by
  simp only [evalClause, List.any_eq_true, beq_iff_eq]

/-- Evaluate the CNF matrix of an `AlternatingQBF`. -/
@[expose]
def evalMatrix (ψ : AlternatingQBF) (xs ys : ℕ → Bool) : Bool :=
  ψ.clauses.all (evalClause xs ys)

/-- Semantic characterization of `evalMatrix` returning `true`. -/
theorem evalMatrix_eq_true_iff (ψ : AlternatingQBF) (xs ys : ℕ → Bool) :
    ψ.evalMatrix xs ys = true ↔ ∀ c ∈ ψ.clauses, evalClause xs ys c = true := by
  simp only [evalMatrix, List.all_eq_true]

/-- Semantic characterization of `evalMatrix` returning `false`. -/
theorem evalMatrix_eq_false_iff (ψ : AlternatingQBF) (xs ys : ℕ → Bool) :
    ψ.evalMatrix xs ys = false ↔ ∃ c ∈ ψ.clauses, evalClause xs ys c = false := by
  simp only [evalMatrix, List.all_eq_false, Bool.not_eq_true]

/-- Alternating validity from round `i` with `rem` quantifier pairs remaining. -/
def ValidFrom (ψ : AlternatingQBF) (xs ys : ℕ → Bool) (i : ℕ) : ℕ → Prop
  | 0 => ψ.evalMatrix xs ys = true
  | rem + 1 =>
    ∀ bx : Bool, ∃ by_ : Bool,
      ValidFrom ψ (Function.update xs i bx) (Function.update ys i by_) (i + 1) rem

/-- Validity of `ψ = ∀ x₀ ∃ y₀ ⋯ ∀ x_{k-1} ∃ y_{k-1}, matrix` (`main.tex:332`). -/
def Valid (ψ : AlternatingQBF) : Prop :=
  ValidFrom ψ (fun _ => false) (fun _ => false) 0 ψ.numRounds

/-- Semantic unfolding of `ValidFrom` at `0`. -/
theorem validFrom_zero_iff (ψ : AlternatingQBF) (xs ys : ℕ → Bool) (i : ℕ) :
    ValidFrom ψ xs ys i 0 ↔ ψ.evalMatrix xs ys = true := Iff.rfl

/-- Semantic unfolding of `ValidFrom` at `rem + 1`. -/
theorem validFrom_succ_iff (ψ : AlternatingQBF) (xs ys : ℕ → Bool) (i rem : ℕ) :
    ValidFrom ψ xs ys i (rem + 1) ↔
      ∀ bx : Bool, ∃ by_ : Bool,
        ValidFrom ψ (Function.update xs i bx) (Function.update ys i by_) (i + 1) rem := Iff.rfl

/-- Semantic unfolding of `Valid`. -/
theorem valid_iff (ψ : AlternatingQBF) :
    ψ.Valid ↔ ValidFrom ψ (fun _ => false) (fun _ => false) 0 ψ.numRounds := Iff.rfl

/-- Whether every variable index in `ψ` is `< ψ.numRounds`. -/
def InBounds (ψ : AlternatingQBF) : Prop :=
  ∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1.2 < ψ.numRounds

/-- Semantic unfolding of `InBounds`. -/
theorem inBounds_iff (ψ : AlternatingQBF) :
    ψ.InBounds ↔ ∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1.2 < ψ.numRounds := Iff.rfl

private theorem evalClause_congr {xs₁ xs₂ ys₁ ys₂ : ℕ → Bool} {k : ℕ}
    {c : List ((Bool × ℕ) × Bool)}
    (hc : ∀ l ∈ c, l.1.2 < k)
    (hx : ∀ i < k, xs₁ i = xs₂ i) (hy : ∀ i < k, ys₁ i = ys₂ i) :
    evalClause xs₁ ys₁ c = evalClause xs₂ ys₂ c := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause, List.any_eq_true, beq_iff_eq]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  have hlt := hc l hl
  cases hb : l.1.1 <;> simp [hx l.1.2 hlt, hy l.1.2 hlt]

/-- `evalMatrix` depends only on the values of `xs, ys` at indices `< ψ.numRounds`. -/
theorem evalMatrix_congr {ψ : AlternatingQBF} (hb : ψ.InBounds)
    {xs₁ xs₂ ys₁ ys₂ : ℕ → Bool}
    (hx : ∀ i < ψ.numRounds, xs₁ i = xs₂ i) (hy : ∀ i < ψ.numRounds, ys₁ i = ys₂ i) :
    ψ.evalMatrix xs₁ ys₁ = ψ.evalMatrix xs₂ ys₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalMatrix, List.all_eq_true]
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  rw [evalClause_congr (hb c hc) hx hy]

/-- List-update helper assigning `bs[j]` to index `start + j`. -/
@[expose]
def updateRange (σ : ℕ → Bool) (start : ℕ) : List Bool → ℕ → Bool
  | [] => σ
  | b :: bs => updateRange (Function.update σ start b) (start + 1) bs

@[simp]
theorem updateRange_nil (σ : ℕ → Bool) (start : ℕ) : updateRange σ start [] = σ := rfl

@[simp]
theorem updateRange_cons (σ : ℕ → Bool) (start : ℕ) (b : Bool) (bs : List Bool) :
    updateRange σ start (b :: bs) = updateRange (Function.update σ start b) (start + 1) bs := rfl

/-- `updateRange` does not modify indices strictly below `start`. -/
theorem updateRange_lt (σ : ℕ → Bool) (start : ℕ) (bs : List Bool) {j : ℕ}
    (hj : j < start) : updateRange σ start bs j = σ j := by
  induction bs generalizing σ start with
  | nil => rfl
  | cons b bs ih =>
    rw [updateRange_cons, ih (Function.update σ start b) (start + 1) (by omega),
      Function.update_of_ne (by omega)]

/-- `updateRange` does not modify indices at or above `start + bs.length`. -/
theorem updateRange_ge (σ : ℕ → Bool) (start : ℕ) (bs : List Bool) {j : ℕ}
    (hj : start + bs.length ≤ j) : updateRange σ start bs j = σ j := by
  induction bs generalizing σ start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    rw [updateRange_cons, ih (Function.update σ start b) (start + 1) (by omega),
      Function.update_of_ne (by omega)]

/-- `updateRange` reads back `bs[j]` at index `start + j`. -/
theorem updateRange_add (σ : ℕ → Bool) (start : ℕ) (bs : List Bool) {j : ℕ}
    (hj : j < bs.length) : updateRange σ start bs (start + j) = bs[j] := by
  induction bs generalizing σ start j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [updateRange_cons, Nat.add_zero, List.getElem_cons_zero]
      rw [updateRange_lt _ (start + 1) bs (by omega), Function.update_self]
    | succ j =>
      have hj' : j < bs.length := by simpa using hj
      have h1 : start + (j + 1) = (start + 1) + j := by omega
      rw [updateRange_cons, h1, ih (Function.update σ start b) (start + 1) hj']
      rfl

private theorem validFrom_iff_skolem (ψ : AlternatingQBF) (xs ys : ℕ → Bool) (i rem : ℕ) :
    ValidFrom ψ xs ys i rem ↔
      ∃ f : List Bool → Bool, ∀ xbs : List Bool, xbs.length = rem →
        ψ.evalMatrix (updateRange xs i xbs)
          (updateRange ys i ((List.range rem).map fun j => f (xbs.take (j + 1)))) = true := by
  induction rem generalizing xs ys i with
  | zero =>
    simp only [ValidFrom, List.length_eq_zero_iff, List.range_zero, List.map_nil]
    refine ⟨fun h => ⟨fun _ => false, fun xbs hx => by rw [hx]; exact h⟩, ?_⟩
    rintro ⟨_, hf⟩
    exact hf [] rfl
  | succ rem ih =>
    simp only [ValidFrom, ih]
    constructor
    · intro h
      classical
      choose b0 hb0 using h
      choose f0 hf0 using hb0
      refine ⟨fun p => match p with
        | [] => false
        | bx :: rest => if rest.isEmpty then b0 bx else f0 bx rest, ?_⟩
      intro xbs hxlen
      cases xbs with
      | nil => simp at hxlen
      | cons bx rest =>
        have hlen : rest.length = rem := by simpa using hxlen
        have hmap : ((List.range (rem + 1)).map fun j =>
            match (bx :: rest).take (j + 1) with
            | [] => false
            | bx' :: r => if r.isEmpty then b0 bx' else f0 bx' r) =
            b0 bx :: (List.range rem).map (fun j => f0 bx (rest.take (j + 1))) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          apply List.map_congr_left
          intro j hj
          simp only [Function.comp_def, List.take_succ_cons]
          have hne : (rest.take (j + 1)).isEmpty = false := by
            cases rest with
            | nil =>
              have : j < rem := List.mem_range.mp hj
              simp at hlen
              omega
            | cons _ _ => simp
          simp [hne]
        rw [hmap, updateRange_cons, updateRange_cons]
        exact hf0 bx rest hlen
    · rintro ⟨f, hf⟩ bx
      refine ⟨f [bx], fun p => f (bx :: p), fun rest hlen => ?_⟩
      have hspec := hf (bx :: rest) (by simpa using hlen)
      have hmap : ((List.range (rem + 1)).map fun j => f ((bx :: rest).take (j + 1))) =
          f [bx] :: (List.range rem).map (fun j => f (bx :: rest.take (j + 1))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hmap, updateRange_cons, updateRange_cons] at hspec
      exact hspec

private theorem not_validFrom_iff_counterSkolem (ψ : AlternatingQBF) (xs ys : ℕ → Bool)
    (i rem : ℕ) :
    ¬ValidFrom ψ xs ys i rem ↔
      ∃ g : List Bool → Bool, ∀ ybs : List Bool, ybs.length = rem →
        ψ.evalMatrix
          (updateRange xs i ((List.range rem).map fun j => g (ybs.take j)))
          (updateRange ys i ybs) = false := by
  induction rem generalizing xs ys i with
  | zero =>
    simp only [ValidFrom, Bool.not_eq_true, List.length_eq_zero_iff, List.range_zero, List.map_nil]
    refine ⟨fun h => ⟨fun _ => false, fun ybs hy => by rw [hy]; exact h⟩, ?_⟩
    rintro ⟨_, hg⟩
    exact hg [] rfl
  | succ rem ih =>
    simp only [ValidFrom, not_forall, not_exists, ih]
    constructor
    · rintro ⟨bx, hbx⟩
      classical
      choose g0 hg0 using hbx
      refine ⟨fun p => match p with
        | [] => bx
        | by_ :: rest => g0 by_ rest, ?_⟩
      intro ybs hylen
      cases ybs with
      | nil => simp at hylen
      | cons by_ rest =>
        have hlen : rest.length = rem := by simpa using hylen
        have hmap : ((List.range (rem + 1)).map fun j =>
            match (by_ :: rest).take j with
            | [] => bx
            | by_' :: r => g0 by_' r) =
            bx :: (List.range rem).map (fun j => g0 by_ (rest.take j)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          rfl
        rw [hmap, updateRange_cons, updateRange_cons]
        exact hg0 by_ rest hlen
    · rintro ⟨g, hg⟩
      refine ⟨g [], fun by_ => ⟨fun p => g (by_ :: p), fun rest hlen => ?_⟩⟩
      have hspec := hg (by_ :: rest) (by simpa using hlen)
      have hmap : ((List.range (rem + 1)).map fun j => g ((by_ :: rest).take j)) =
          g [] :: (List.range rem).map (fun j => g (by_ :: rest.take j)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hmap, updateRange_cons, updateRange_cons] at hspec
      exact hspec

/-- Skolem-strategy characterization of `AlternatingQBF.Valid`. -/
theorem valid_iff_exists_skolem (ψ : AlternatingQBF) (hb : ψ.InBounds) :
    ψ.Valid ↔
      ∃ f : List Bool → Bool, ∀ xbs : List Bool, xbs.length = ψ.numRounds →
        ψ.evalMatrix (fun i => xbs.getD i false) (fun i => f (xbs.take (i + 1))) = true := by
  rw [Valid, validFrom_iff_skolem]
  constructor <;> rintro ⟨f, hf⟩ <;> refine ⟨f, fun xbs hlen => ?_⟩
  · have hcongr : ψ.evalMatrix (fun i => xbs.getD i false) (fun i => f (xbs.take (i + 1))) =
        ψ.evalMatrix (updateRange (fun _ => false) 0 xbs)
          (updateRange (fun _ => false) 0
            ((List.range ψ.numRounds).map fun j => f (xbs.take (j + 1)))) := by
      apply evalMatrix_congr hb
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0 xbs (hlen.symm ▸ hi)
        rw [Nat.zero_add] at h1
        rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi),
          Option.getD_some]
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0
          ((List.range ψ.numRounds).map fun j => f (xbs.take (j + 1))) (by simpa using hi)
        simp only [Nat.zero_add, List.getElem_map, List.getElem_range] at h1
        exact h1.symm
    rw [hcongr]
    exact hf xbs hlen
  · have hcongr : ψ.evalMatrix (updateRange (fun _ => false) 0 xbs)
          (updateRange (fun _ => false) 0
            ((List.range ψ.numRounds).map fun j => f (xbs.take (j + 1)))) =
        ψ.evalMatrix (fun i => xbs.getD i false) (fun i => f (xbs.take (i + 1))) := by
      apply evalMatrix_congr hb
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0 xbs (hlen.symm ▸ hi)
        rw [Nat.zero_add] at h1
        rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi),
          Option.getD_some]
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0
          ((List.range ψ.numRounds).map fun j => f (xbs.take (j + 1))) (by simpa using hi)
        simp only [Nat.zero_add, List.getElem_map, List.getElem_range] at h1
        exact h1
    rw [hcongr]
    exact hf xbs hlen

/-- Counter-Skolem characterization of `¬AlternatingQBF.Valid`. -/
theorem not_valid_iff_exists_counterSkolem (ψ : AlternatingQBF) (hb : ψ.InBounds) :
    ¬ψ.Valid ↔
      ∃ g : List Bool → Bool, ∀ ybs : List Bool, ybs.length = ψ.numRounds →
        ψ.evalMatrix (fun i => g (ybs.take i)) (fun i => ybs.getD i false) = false := by
  rw [Valid, not_validFrom_iff_counterSkolem]
  constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g, fun ybs hlen => ?_⟩
  · have hcongr : ψ.evalMatrix (fun i => g (ybs.take i)) (fun i => ybs.getD i false) =
        ψ.evalMatrix
          (updateRange (fun _ => false) 0 ((List.range ψ.numRounds).map fun j => g (ybs.take j)))
          (updateRange (fun _ => false) 0 ybs) := by
      apply evalMatrix_congr hb
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0
          ((List.range ψ.numRounds).map fun j => g (ybs.take j)) (by simpa using hi)
        simp only [Nat.zero_add, List.getElem_map, List.getElem_range] at h1
        exact h1.symm
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0 ybs (hlen.symm ▸ hi)
        rw [Nat.zero_add] at h1
        rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi),
          Option.getD_some]
    rw [hcongr]
    exact hg ybs hlen
  · have hcongr : ψ.evalMatrix
          (updateRange (fun _ => false) 0 ((List.range ψ.numRounds).map fun j => g (ybs.take j)))
          (updateRange (fun _ => false) 0 ybs) =
        ψ.evalMatrix (fun i => g (ybs.take i)) (fun i => ybs.getD i false) := by
      apply evalMatrix_congr hb
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0
          ((List.range ψ.numRounds).map fun j => g (ybs.take j)) (by simpa using hi)
        simp only [Nat.zero_add, List.getElem_map, List.getElem_range] at h1
        exact h1
      · intro i hi
        have h1 := updateRange_add (fun _ => false) 0 ybs (hlen.symm ▸ hi)
        rw [Nat.zero_add] at h1
        rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hi),
          Option.getD_some]
    rw [hcongr]
    exact hg ybs hlen

end AlternatingQBF

/-! ### Reachability Game Construction `G_ψ` (Literal `fig:winf` and Repaired) -/

/-- Whether literal `((isY, idx), pol)` occurs in clause `c`. -/
@[expose]
def clauseHasLit (c : List ((Bool × ℕ) × Bool)) (isY : Bool) (idx : ℕ) (pol : Bool) : Bool :=
  c.any fun l => decide (l.1.1 = isY) && decide (l.1.2 = idx) && decide (l.2 = pol)

/-- `clauseHasLit c isY idx pol = true` iff `((isY, idx), pol) ∈ c`. -/
theorem clauseHasLit_eq_true_iff (c : List ((Bool × ℕ) × Bool)) (isY : Bool) (idx : ℕ)
    (pol : Bool) :
    clauseHasLit c isY idx pol = true ↔ ((isY, idx), pol) ∈ c := by
  simp only [clauseHasLit, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨b, j⟩, p⟩, hmem, ⟨rfl, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨((isY, idx), pol), hmem, ⟨rfl, rfl⟩, rfl⟩

/-- Explicit `List.any` form of `clauseHasLit`. -/
theorem clauseHasLit_eq_any (c : List ((Bool × ℕ) × Bool)) (isY : Bool) (idx : ℕ) (pol : Bool) :
    clauseHasLit c isY idx pol =
      c.any fun l => decide (l.1.1 = isY) && decide (l.1.2 = idx) && decide (l.2 = pol) := rfl

/-- `P₁` transition rule for `qbfGameBuilder`. -/
@[expose]
def qbfE1Fn (ψ : AlternatingQBF) (u a : ℕ) : ℕ :=
  let k := ψ.numRounds
  let r := ψ.clauses.length
  let base := 1 + k
  let phase3 := 2 * k * r
  let vEnd := base + phase3
  let p1Win₁ := base + phase3 + 1
  let p1Win₂ := base + phase3
  let p2Win₂ := base + phase3 + 1
  if u = 0 then
    if a = 2 * k then 0 else p2Win₂
  else if u < base then
    let i := u - 1
    if a = 2 * i || a = 2 * i + 1 then u else p2Win₂
  else if u < vEnd then
    let off := u - base
    let pos := off / 2
    let sat := decide (off % 2 = 1)
    let j := pos / k
    let i := pos % k
    if a = 2 * k then
      if off = 0 then p2Win₂ else p1Win₂
    else if a = 2 * i || a = 2 * i + 1 then
      let pol := decide (a = 2 * i + 1)
      let sat' := sat || clauseHasLit (ψ.clauses.getD j []) false i pol
      base + 2 * pos + sat'.toNat
    else p2Win₂
  else if u = vEnd then
    if a = 2 * k then p1Win₂ else p2Win₂
  else if u = p1Win₁ then
    p1Win₂
  else
    p2Win₂

/-- `P₂` transition rule for `qbfGameBuilder`. -/
@[expose]
def qbfE2Fn (hasEndCheck : Bool) (ψ : AlternatingQBF) (v c : ℕ) : ℕ :=
  let k := ψ.numRounds
  let r := ψ.clauses.length
  let base := 1 + k
  let phase3 := 2 * k * r
  let vEnd := base + phase3
  let p1Win₁ := base + phase3 + 1
  let p2Win₁ := base + phase3 + 2
  let p1Win₂ := base + phase3
  if v = 0 then
    1
  else if v < base then
    let i := v - 1
    if c = 2 * i || c = 2 * i + 1 then
      if i + 1 < k then 1 + (i + 1)
      else if r = 0 then p2Win₁
      else base
    else p1Win₁
  else if v < p1Win₂ then
    let off := v - base
    let pos := off / 2
    let sat := decide (off % 2 = 1)
    let j := pos / k
    let i := pos % k
    if c = 2 * i || c = 2 * i + 1 then
      let pol := decide (c = 2 * i + 1)
      let sat' := sat || clauseHasLit (ψ.clauses.getD j []) true i pol
      if i + 1 < k then
        base + 2 * (pos + 1) + sat'.toNat
      else if !sat' then
        p1Win₁
      else if j + 1 < r then
        base + 2 * ((j + 1) * k)
      else if hasEndCheck then
        vEnd
      else
        p2Win₁
    else p1Win₁
  else if v = p1Win₂ then
    p1Win₁
  else
    p2Win₁

/-- Phase 1 `P₁` transition equation for `qbfE1Fn`. -/
theorem qbfE1Fn_phase1 (ψ : AlternatingQBF) (a : ℕ) :
    qbfE1Fn ψ 0 a =
      if a = 2 * ψ.numRounds then 0
      else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE1Fn, ↓reduceIte]

/-- Phase 2 `P₁` transition equation for `qbfE1Fn`. -/
theorem qbfE1Fn_phase2 (ψ : AlternatingQBF) {i : ℕ} (hi : i < ψ.numRounds) (a : ℕ) :
    qbfE1Fn ψ (1 + i) a =
      if (decide (a = 2 * i) || decide (a = 2 * i + 1)) = true then 1 + i
      else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE1Fn]
  have h0 : 1 + i ≠ 0 := by omega
  have h1 : 1 + i < 1 + ψ.numRounds := by omega
  have h2 : 1 + i - 1 = i := by omega
  simp only [h0, ↓reduceIte, h1, h2]

/-- Phase 3 `P₁` transition equation for `qbfE1Fn`. -/
theorem qbfE1Fn_phase3 (ψ : AlternatingQBF) {pos : ℕ}
    (hpos : pos < ψ.numRounds * ψ.clauses.length) (sat : Bool) (a : ℕ) :
    qbfE1Fn ψ (1 + ψ.numRounds + 2 * pos + sat.toNat) a =
      if a = 2 * ψ.numRounds then
        if 2 * pos + sat.toNat = 0 then
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1
        else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length
      else if (decide (a = 2 * (pos % ψ.numRounds)) ||
          decide (a = 2 * (pos % ψ.numRounds) + 1)) = true then
        1 + ψ.numRounds + 2 * pos +
          (sat || clauseHasLit (ψ.clauses.getD (pos / ψ.numRounds) []) false
            (pos % ψ.numRounds) (decide (a = 2 * (pos % ψ.numRounds) + 1))).toNat
      else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE1Fn]
  have hmul : 2 * ψ.numRounds * ψ.clauses.length = 2 * (ψ.numRounds * ψ.clauses.length) :=
    Nat.mul_assoc 2 _ _
  have hsat : sat.toNat ≤ 1 := by cases sat <;> decide
  have h0 : 1 + ψ.numRounds + 2 * pos + sat.toNat ≠ 0 := by omega
  have h1 : ¬(1 + ψ.numRounds + 2 * pos + sat.toNat < 1 + ψ.numRounds) := by omega
  have h2 : 1 + ψ.numRounds + 2 * pos + sat.toNat <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by omega
  have hoff : 1 + ψ.numRounds + 2 * pos + sat.toNat - (1 + ψ.numRounds) =
      2 * pos + sat.toNat := by omega
  have hdiv : (2 * pos + sat.toNat) / 2 = pos := by cases sat <;> simp; omega
  have hmod : decide ((2 * pos + sat.toNat) % 2 = 1) = sat := by cases sat <;> simp
  simp only [h0, ↓reduceIte, h1, h2, hoff, hdiv, hmod]

/-- Enforcement action `e = 2k` from any non-initial Phase 3 vertex enters `P₁`'s sink. -/
theorem qbfE1Fn_phase3_enforce (ψ : AlternatingQBF) {u : ℕ}
    (hlo : 1 + ψ.numRounds < u)
    (hhi : u < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) :
    qbfE1Fn ψ u (2 * ψ.numRounds) =
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by
  simp only [qbfE1Fn]
  have h0 : u ≠ 0 := by omega
  have h1 : ¬(u < 1 + ψ.numRounds) := by omega
  have hoff : u - (1 + ψ.numRounds) ≠ 0 := by omega
  simp only [h0, ↓reduceIte, h1, hhi, hoff]

/-- Post-clause exit-check `P₁` transition equation for `qbfE1Fn`. -/
theorem qbfE1Fn_vEnd (ψ : AlternatingQBF) (a : ℕ) :
    qbfE1Fn ψ (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) a =
      if a = 2 * ψ.numRounds then 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length
      else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE1Fn]
  have h0 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length ≠ 0 := by omega
  have h1 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length < 1 + ψ.numRounds) := by omega
  have h2 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) := by omega
  simp only [h0, ↓reduceIte, h1, h2]

/-- Phase 1 `P₂` transition equation for `qbfE2Fn`. -/
theorem qbfE2Fn_phase1 (h : Bool) (ψ : AlternatingQBF) (c : ℕ) :
    qbfE2Fn h ψ 0 c = 1 := by
  simp only [qbfE2Fn, ↓reduceIte]

/-- Phase 2 `P₂` transition equation for `qbfE2Fn`. -/
theorem qbfE2Fn_phase2 (h : Bool) (ψ : AlternatingQBF) {i : ℕ} (hi : i < ψ.numRounds) (c : ℕ) :
    qbfE2Fn h ψ (1 + i) c =
      if (decide (c = 2 * i) || decide (c = 2 * i + 1)) = true then
        if i + 1 < ψ.numRounds then 1 + (i + 1)
        else if ψ.clauses.length = 0 then
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2
        else 1 + ψ.numRounds
      else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE2Fn]
  have h0 : 1 + i ≠ 0 := by omega
  have h1 : 1 + i < 1 + ψ.numRounds := by omega
  have h2 : 1 + i - 1 = i := by omega
  simp only [h0, ↓reduceIte, h1, h2]

/-- Phase 3 `P₂` transition equation for `qbfE2Fn true` (repaired Figure 2 with exit-check). -/
theorem qbfE2Fn_phase3_true (ψ : AlternatingQBF) {pos : ℕ}
    (hpos : pos < ψ.numRounds * ψ.clauses.length) (sat : Bool) (c : ℕ) :
    qbfE2Fn true ψ (1 + ψ.numRounds + 2 * pos + sat.toNat) c =
      if (decide (c = 2 * (pos % ψ.numRounds)) ||
          decide (c = 2 * (pos % ψ.numRounds) + 1)) = true then
        let sat' := sat || clauseHasLit (ψ.clauses.getD (pos / ψ.numRounds) []) true
          (pos % ψ.numRounds) (decide (c = 2 * (pos % ψ.numRounds) + 1))
        if pos % ψ.numRounds + 1 < ψ.numRounds then
          1 + ψ.numRounds + 2 * (pos + 1) + sat'.toNat
        else if !sat' then
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1
        else if pos / ψ.numRounds + 1 < ψ.clauses.length then
          1 + ψ.numRounds + 2 * ((pos / ψ.numRounds + 1) * ψ.numRounds)
        else
          1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length
      else 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE2Fn]
  have hmul : 2 * ψ.numRounds * ψ.clauses.length = 2 * (ψ.numRounds * ψ.clauses.length) :=
    Nat.mul_assoc 2 _ _
  have hsat : sat.toNat ≤ 1 := by cases sat <;> decide
  have h0 : 1 + ψ.numRounds + 2 * pos + sat.toNat ≠ 0 := by omega
  have h1 : ¬(1 + ψ.numRounds + 2 * pos + sat.toNat < 1 + ψ.numRounds) := by omega
  have h2 : 1 + ψ.numRounds + 2 * pos + sat.toNat <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by omega
  have hoff : 1 + ψ.numRounds + 2 * pos + sat.toNat - (1 + ψ.numRounds) =
      2 * pos + sat.toNat := by omega
  have hdiv : (2 * pos + sat.toNat) / 2 = pos := by cases sat <;> simp; omega
  have hmod : decide ((2 * pos + sat.toNat) % 2 = 1) = sat := by cases sat <;> simp
  simp only [h0, ↓reduceIte, h1, h2, hoff, hdiv, hmod]

/-- Parameterized game builder `G_ψ` for Section 3 (`main.tex:331-505`, Figure 2). When
`hasEndCheck = true`, an extra post-clause `P₁` exit-check vertex `v_end` is inserted before
`P₂`'s paradise (repaired construction); when `hasEndCheck = false`, the last clause jumps
directly to `P₂`'s paradise as depicted literally in Figure 2 (`main.tex:450-451`). -/
def qbfGameBuilder (hasEndCheck : Bool) (ψ : AlternatingQBF) : FinGameInstance :=
  let k := ψ.numRounds
  let r := ψ.clauses.length
  let base := 1 + k
  let phase3 := 2 * k * r
  let p2Win₁ := base + phase3 + 2
  let numV₁ := base + phase3 + 3
  let p2Win₂ := base + phase3 + 1
  let numV₂ := base + phase3 + 2
  let numSigma := 2 * k + 1
  let numGamma := 2 * k
  { numV₁ := numV₁
    numV₂ := numV₂
    numSigma := numSigma
    numGamma := numGamma
    init := 0
    e₁ := (List.range numV₁).map fun u => (List.range numSigma).map fun a => qbfE1Fn ψ u a
    e₂ := (List.range numV₂).map fun v => (List.range numGamma).map fun c =>
      qbfE2Fn hasEndCheck ψ v c
    color₁ := (List.range numV₁).map fun u => if u = p2Win₁ then 2 else 1
    color₂ := (List.range numV₂).map fun v => if v = p2Win₂ then 2 else 1
    k := k + 1 }

/-- The repaired Section 3 reachability/Büchi game `G_ψ` (with post-clause `P₁` exit check). -/
abbrev qbfGame (ψ : AlternatingQBF) : FinGameInstance := qbfGameBuilder true ψ

/-- The literal Figure 2 (`main.tex:450-451`) reachability game without the post-clause `P₁` exit
check (used to witness the source discrepancy in `fig_winf_counterexample`). -/
abbrev qbfGameLiteral (ψ : AlternatingQBF) : FinGameInstance := qbfGameBuilder false ψ

/-- Dimension accessors for `qbfGameBuilder`. -/
@[simp]
theorem qbfGameBuilder_numV₁ (h : Bool) (ψ : AlternatingQBF) :
    (qbfGameBuilder h ψ).numV₁ = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3 := by
  unfold qbfGameBuilder; rfl

@[simp]
theorem qbfGameBuilder_numV₂ (h : Bool) (ψ : AlternatingQBF) :
    (qbfGameBuilder h ψ).numV₂ = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
  unfold qbfGameBuilder; rfl

@[simp]
theorem qbfGameBuilder_numSigma (h : Bool) (ψ : AlternatingQBF) :
    (qbfGameBuilder h ψ).numSigma = 2 * ψ.numRounds + 1 := by
  unfold qbfGameBuilder; rfl

@[simp]
theorem qbfGameBuilder_numGamma (h : Bool) (ψ : AlternatingQBF) :
    (qbfGameBuilder h ψ).numGamma = 2 * ψ.numRounds := by
  unfold qbfGameBuilder; rfl

@[simp]
theorem qbfGameBuilder_init (h : Bool) (ψ : AlternatingQBF) :
    (qbfGameBuilder h ψ).init = 0 := by
  unfold qbfGameBuilder; rfl

@[simp]
theorem qbfGameBuilder_k (h : Bool) (ψ : AlternatingQBF) :
    (qbfGameBuilder h ψ).k = ψ.numRounds + 1 := by
  unfold qbfGameBuilder; rfl

/-- Explicit table formula for `qbfGameBuilder`. -/
theorem qbfGameBuilder_eq (h : Bool) (ψ : AlternatingQBF) :
    qbfGameBuilder h ψ =
      { numV₁ := 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3
        numV₂ := 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2
        numSigma := 2 * ψ.numRounds + 1
        numGamma := 2 * ψ.numRounds
        init := 0
        e₁ := (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)).map
          fun u => (List.range (2 * ψ.numRounds + 1)).map fun a => qbfE1Fn ψ u a
        e₂ := (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)).map
          fun v => (List.range (2 * ψ.numRounds)).map fun c => qbfE2Fn h ψ v c
        color₁ := (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)).map
          fun u => if u = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 then 2 else 1
        color₂ := (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)).map
          fun v => if v = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 then 2 else 1
        k := ψ.numRounds + 1 } := by
  unfold qbfGameBuilder; rfl

/-- Vertex count of `qbfGame ψ` is `O(k · (r + 1))` (`main.tex:333`): explicitly
`|V₁| + |V₂| = 2k(2r + 1) + 7`. -/
theorem qbfGame_size (ψ : AlternatingQBF) :
    (qbfGame ψ).numV₁ + (qbfGame ψ).numV₂ = 2 * ψ.numRounds * (2 * ψ.clauses.length + 1) + 7 := by
  simp only [qbfGame, qbfGameBuilder_numV₁, qbfGameBuilder_numV₂]
  ring

/-- `qbfGameBuilder` is well-formed whenever `ψ.numRounds > 0`. -/
theorem qbfGameBuilder_wellFormed (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds) :
    (qbfGameBuilder hasEndCheck ψ).WellFormed := by
  set k := ψ.numRounds
  set r := ψ.clauses.length
  refine
    { numV₁_pos := by simp
      numV₂_pos := by simp
      numSigma_pos := by simp
      numGamma_pos := by simp; omega
      init_lt := by simp
      e₁_length := by simp [qbfGameBuilder]
      e₁_rows := ?_
      e₂_length := by simp [qbfGameBuilder]
      e₂_rows := ?_
      color₁_length := by simp [qbfGameBuilder]
      color₂_length := by simp [qbfGameBuilder] }
  · intro row hrow
    simp only [qbfGameBuilder, List.mem_map, List.mem_range] at hrow
    obtain ⟨u, hu, rfl⟩ := hrow
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    simp only [qbfE1Fn, qbfGameBuilder_numV₂]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte]; split_ifs <;> omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : u < 1 + ψ.numRounds
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : u < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length
        · simp only [h2, ↓reduceIte]
          by_cases ha2k : a = 2 * ψ.numRounds
          · simp only [ha2k, ↓reduceIte]; split_ifs <;> omega
          · simp only [ha2k, ↓reduceIte]
            split_ifs
            · have hmul2 : 2 * ψ.numRounds * ψ.clauses.length =
                  2 * (ψ.numRounds * ψ.clauses.length) := Nat.mul_assoc 2 _ _
              have hoff : (u - (1 + ψ.numRounds)) / 2 < ψ.numRounds * ψ.clauses.length := by omega
              have hbool : (decide ((u - (1 + ψ.numRounds)) % 2 = 1) ||
                  clauseHasLit (ψ.clauses.getD ((u - (1 + ψ.numRounds)) / 2 / ψ.numRounds) [])
                    false ((u - (1 + ψ.numRounds)) / 2 % ψ.numRounds)
                    (decide (a = 2 * ((u - (1 + ψ.numRounds)) / 2 % ψ.numRounds) + 1))).toNat ≤
                  1 := by
                cases _ : (decide ((u - (1 + ψ.numRounds)) % 2 = 1) ||
                  clauseHasLit (ψ.clauses.getD ((u - (1 + ψ.numRounds)) / 2 / ψ.numRounds) [])
                    false ((u - (1 + ψ.numRounds)) / 2 % ψ.numRounds)
                    (decide (a = 2 * ((u - (1 + ψ.numRounds)) / 2 % ψ.numRounds) + 1))) <;> decide
              omega
            · omega
        · simp only [h2, ↓reduceIte]; split_ifs <;> omega
  · intro row hrow
    simp only [qbfGameBuilder, List.mem_map, List.mem_range] at hrow
    obtain ⟨v, hv, rfl⟩ := hrow
    refine ⟨by simp, fun u hu => ?_⟩
    simp only [List.mem_map, List.mem_range] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    simp only [qbfE2Fn, qbfGameBuilder_numV₁]
    by_cases h0 : v = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : v < 1 + ψ.numRounds
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length
        · simp only [h2, ↓reduceIte]
          by_cases hc_leg : (decide (c = 2 * ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds)) ||
              decide (c = 2 * ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds) + 1)) = true
          · simp only [hc_leg, ↓reduceIte]
            have hmul2 : 2 * ψ.numRounds * ψ.clauses.length =
                2 * (ψ.numRounds * ψ.clauses.length) := Nat.mul_assoc 2 _ _
            have hpos : (v - (1 + ψ.numRounds)) / 2 < ψ.numRounds * ψ.clauses.length := by omega
            by_cases hrem : (v - (1 + ψ.numRounds)) / 2 % ψ.numRounds + 1 < ψ.numRounds
            · simp only [hrem, ↓reduceIte]
              have hdiv : (v - (1 + ψ.numRounds)) / 2 / ψ.numRounds < ψ.clauses.length :=
                Nat.div_lt_of_lt_mul (Nat.mul_comm ψ.numRounds ψ.clauses.length ▸ hpos)
              have hnext : (v - (1 + ψ.numRounds)) / 2 + 1 < ψ.numRounds * ψ.clauses.length := by
                have hdecomp := Nat.div_add_mod ((v - (1 + ψ.numRounds)) / 2) ψ.numRounds
                have hmul : ((v - (1 + ψ.numRounds)) / 2 / ψ.numRounds + 1) * ψ.numRounds ≤
                    ψ.clauses.length * ψ.numRounds := Nat.mul_le_mul_right ψ.numRounds hdiv
                nlinarith
              have hbool : (decide ((v - (1 + ψ.numRounds)) % 2 = 1) ||
                  clauseHasLit (ψ.clauses.getD ((v - (1 + ψ.numRounds)) / 2 / ψ.numRounds) [])
                    true ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds)
                    (decide (c = 2 * ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds) + 1))).toNat ≤
                  1 := by
                cases _ : (decide ((v - (1 + ψ.numRounds)) % 2 = 1) ||
                  clauseHasLit (ψ.clauses.getD ((v - (1 + ψ.numRounds)) / 2 / ψ.numRounds) [])
                    true ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds)
                    (decide (c = 2 * ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds) + 1))) <;> decide
              omega
            · simp only [hrem, ↓reduceIte]
              by_cases hsat : (!(decide ((v - (1 + ψ.numRounds)) % 2 = 1) ||
                  clauseHasLit (ψ.clauses.getD ((v - (1 + ψ.numRounds)) / 2 / ψ.numRounds) [])
                    true ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds)
                    (decide (c = 2 * ((v - (1 + ψ.numRounds)) / 2 % ψ.numRounds) + 1)))) = true
              · simp only [hsat, ↓reduceIte]; omega
              · simp only [hsat, Bool.false_eq_true, ↓reduceIte]
                by_cases hj : (v - (1 + ψ.numRounds)) / 2 / ψ.numRounds + 1 < ψ.clauses.length
                · simp only [hj, ↓reduceIte]
                  have hmul : ((v - (1 + ψ.numRounds)) / 2 / ψ.numRounds + 1) * ψ.numRounds ≤
                      (ψ.clauses.length - 1) * ψ.numRounds :=
                    Nat.mul_le_mul_right ψ.numRounds (by omega)
                  have hr1 : 1 ≤ ψ.clauses.length :=
                    Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hj.le
                  have hkr : (ψ.clauses.length - 1) * ψ.numRounds + ψ.numRounds =
                      ψ.clauses.length * ψ.numRounds := by
                    calc (ψ.clauses.length - 1) * ψ.numRounds + ψ.numRounds
                        = (ψ.clauses.length - 1 + 1) * ψ.numRounds := by ring
                      _ = ψ.clauses.length * ψ.numRounds := by rw [Nat.sub_add_cancel hr1]
                  nlinarith
                · simp only [hj, ↓reduceIte]; split_ifs <;> omega
          · simp only [hc_leg, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h2, ↓reduceIte]; split_ifs <;> omega

/-- Lookup lemma for `e₁` in `qbfGameBuilder`. -/
theorem qbfGameBuilder_e₁_val (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hwf : (qbfGameBuilder hasEndCheck ψ).WellFormed)
    (u : Fin (qbfGameBuilder hasEndCheck ψ).numV₁)
    (a : Fin (qbfGameBuilder hasEndCheck ψ).numSigma) :
    (((qbfGameBuilder hasEndCheck ψ).toParityGame hwf).e₁ u a).val = qbfE1Fn ψ u.val a.val := by
  rw [FinGameInstance.toParityGame_e₁_val]
  have hu : u.val < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3 := by
    simpa using u.isLt
  have ha : a.val < 2 * ψ.numRounds + 1 := by simpa using a.isLt
  simp only [qbfGameBuilder, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, List.getElem?_range ha, Option.map_some, Option.getD_some]

/-- Lookup lemma for `e₂` in `qbfGameBuilder`. -/
theorem qbfGameBuilder_e₂_val (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hwf : (qbfGameBuilder hasEndCheck ψ).WellFormed)
    (v : Fin (qbfGameBuilder hasEndCheck ψ).numV₂)
    (b : Fin (qbfGameBuilder hasEndCheck ψ).numGamma) :
    (((qbfGameBuilder hasEndCheck ψ).toParityGame hwf).e₂ v b).val =
      qbfE2Fn hasEndCheck ψ v.val b.val := by
  rw [FinGameInstance.toParityGame_e₂_val]
  have hv : v.val < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
    simpa using v.isLt
  have hb : b.val < 2 * ψ.numRounds := by simpa using b.isLt
  simp only [qbfGameBuilder, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, List.getElem?_range hb, Option.map_some, Option.getD_some]

/-- Lookup lemma for `color₁` in `qbfGameBuilder`. -/
theorem qbfGameBuilder_color₁ (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hwf : (qbfGameBuilder hasEndCheck ψ).WellFormed)
    (u : Fin (qbfGameBuilder hasEndCheck ψ).numV₁) :
    ((qbfGameBuilder hasEndCheck ψ).toParityGame hwf).color₁ u =
      if u.val = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 then 2 else 1 := by
  rw [FinGameInstance.toParityGame_color₁]
  have hu : u.val < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3 := by
    simpa using u.isLt
  simp only [qbfGameBuilder, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some]

/-- Lookup lemma for `color₂` in `qbfGameBuilder`. -/
theorem qbfGameBuilder_color₂ (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hwf : (qbfGameBuilder hasEndCheck ψ).WellFormed)
    (v : Fin (qbfGameBuilder hasEndCheck ψ).numV₂) :
    ((qbfGameBuilder hasEndCheck ψ).toParityGame hwf).color₂ v =
      if v.val = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 then 2 else 1 := by
  rw [FinGameInstance.toParityGame_color₂]
  have hv : v.val < 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
    simpa using v.isLt
  simp only [qbfGameBuilder, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some]

/-- `qbfGameBuilder` is a Büchi game (`color ∈ {1, 2}`). -/
theorem qbfGameBuilder_isBuchi (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds) :
    ((qbfGameBuilder hasEndCheck ψ).toParityGame
      (qbfGameBuilder_wellFormed hasEndCheck ψ hk)).IsBuchiGame := by
  rw [ParityGame.isBuchiGame_iff]
  constructor
  · intro u
    rw [qbfGameBuilder_color₁]
    split_ifs <;> simp
  · intro v
    rw [qbfGameBuilder_color₂]
    split_ifs <;> simp

private lemma qbfE1Fn_p1Win₁ (ψ : AlternatingQBF) (a : ℕ) :
    qbfE1Fn ψ (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1) a =
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by
  simp only [qbfE1Fn]
  have h1 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 ≠ 0 := by omega
  have h2 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 < 1 + ψ.numRounds) := by
    omega
  have h3 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) := by omega
  have h4 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 ≠
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

private lemma qbfE1Fn_p2Win₁ (ψ : AlternatingQBF) (a : ℕ) :
    qbfE1Fn ψ (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2) a =
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE1Fn]
  have h1 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 ≠ 0 := by omega
  have h2 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 < 1 + ψ.numRounds) := by
    omega
  have h3 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) := by omega
  have h4 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 ≠
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by omega
  have h5 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 ≠
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]

private lemma qbfE2Fn_p1Win₂ (h : Bool) (ψ : AlternatingQBF) (b : ℕ) :
    qbfE2Fn h ψ (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) b =
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
  simp only [qbfE2Fn]
  have h1 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length ≠ 0 := by omega
  have h2 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length < 1 + ψ.numRounds) := by omega
  have h3 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private lemma qbfE2Fn_p2Win₂ (h : Bool) (ψ : AlternatingQBF) (b : ℕ) :
    qbfE2Fn h ψ (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1) b =
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
  simp only [qbfE2Fn]
  have h1 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 ≠ 0 := by omega
  have h2 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 < 1 + ψ.numRounds) := by
    omega
  have h3 : ¬(1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 <
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length) := by omega
  have h4 : 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 ≠
      1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- `qbfGameBuilder` has an absorbing color-`2` target (`P₂`'s paradise). -/
theorem qbfGameBuilder_isAbsorbing (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds) :
    ((qbfGameBuilder hasEndCheck ψ).toParityGame
      (qbfGameBuilder_wellFormed hasEndCheck ψ hk)).IsAbsorbingTarget := by
  have hwf := qbfGameBuilder_wellFormed hasEndCheck ψ hk
  rw [ParityGame.isAbsorbingTarget_iff]
  constructor
  · intro u a hcol
    rw [qbfGameBuilder_color₁] at hcol
    have hu_eq : u.val = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 := by
      by_contra hne; simp [hne] at hcol
    rw [qbfGameBuilder_color₂, qbfGameBuilder_e₁_val, hu_eq, qbfE1Fn_p2Win₁]
    simp
  · intro v b hcol
    rw [qbfGameBuilder_color₂] at hcol
    have hv_eq : v.val = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 := by
      by_contra hne; simp [hne] at hcol
    rw [qbfGameBuilder_color₁, qbfGameBuilder_e₂_val, hv_eq, qbfE2Fn_p2Win₂]
    simp

/-! ### Absorbing-Paradise Lemmas for `qbfGameBuilder` -/

/-- `P₁`'s paradise `(p1Win₁, p1Win₂)` is absorbing in `qbfGameBuilder`. -/
theorem qbfGame_p1Win_absorbing (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds) :
    let inst := qbfGameBuilder hasEndCheck ψ
    let G := inst.toParityGame (qbfGameBuilder_wellFormed hasEndCheck ψ hk)
    let p1₁ : Fin inst.numV₁ := ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1,
      by simp [inst]⟩
    let p1₂ : Fin inst.numV₂ := ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length,
      by simp [inst]⟩
    (∀ a, G.e₁ p1₁ a = p1₂) ∧ (∀ b, G.e₂ p1₂ b = p1₁) := by
  intro inst G p1₁ p1₂
  constructor
  · intro a
    apply Fin.ext
    rw [qbfGameBuilder_e₁_val]
    exact qbfE1Fn_p1Win₁ ψ a.val
  · intro b
    apply Fin.ext
    rw [qbfGameBuilder_e₂_val]
    exact qbfE2Fn_p1Win₂ hasEndCheck ψ b.val

/-- `P₂`'s paradise `(p2Win₁, p2Win₂)` is absorbing and color-`2` in `qbfGameBuilder`. -/
theorem qbfGame_p2Win_absorbing (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds) :
    let inst := qbfGameBuilder hasEndCheck ψ
    let G := inst.toParityGame (qbfGameBuilder_wellFormed hasEndCheck ψ hk)
    let p2₁ : Fin inst.numV₁ := ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2,
      by simp [inst]⟩
    let p2₂ : Fin inst.numV₂ := ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1,
      by simp [inst]⟩
    (∀ a, G.e₁ p2₁ a = p2₂) ∧ (∀ b, G.e₂ p2₂ b = p2₁) ∧
    G.color₁ p2₁ = 2 ∧ G.color₂ p2₂ = 2 := by
  intro inst G p2₁ p2₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    apply Fin.ext
    rw [qbfGameBuilder_e₁_val]
    exact qbfE1Fn_p2Win₁ ψ a.val
  · intro b
    apply Fin.ext
    rw [qbfGameBuilder_e₂_val]
    exact qbfE2Fn_p2Win₂ hasEndCheck ψ b.val
  · rw [qbfGameBuilder_color₁]; simp [p2₁]
  · rw [qbfGameBuilder_color₂]; simp [p2₂]

/-- Once at `P₁`'s paradise `p1Win₁`, any finite sequence of rounds stays at `p1Win₁`. -/
theorem qbfGame_p1Win_stays (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds)
    (w : List (Fin (qbfGameBuilder hasEndCheck ψ).numSigma ×
      Fin (qbfGameBuilder hasEndCheck ψ).numGamma)) :
    let inst := qbfGameBuilder hasEndCheck ψ
    let G := inst.toParityGame (qbfGameBuilder_wellFormed hasEndCheck ψ hk)
    let p1₁ : Fin inst.numV₁ := ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1,
      by simp [inst]⟩
    G.runFrom₁ p1₁ w = p1₁ := by
  intro inst G p1₁
  have hAbs := qbfGame_p1Win_absorbing hasEndCheck ψ hk
  induction w with
  | nil => rfl
  | cons ab w ih =>
    rw [ParityGame.runFrom₁_cons, ParityGame.step₁_eq_e₂, hAbs.1 ab.1, hAbs.2 ab.2, ih]

/-- No play starting from `P₁`'s paradise `p1Win₁` is reachability-winning for `P₂`. -/
theorem qbfGame_p1Win_not_reachWins (hasEndCheck : Bool) (ψ : AlternatingQBF)
    (hk : 0 < ψ.numRounds)
    (w : Cslib.ωSequence (Fin (qbfGameBuilder hasEndCheck ψ).numSigma ×
      Fin (qbfGameBuilder hasEndCheck ψ).numGamma)) :
    let inst := qbfGameBuilder hasEndCheck ψ
    let G := inst.toParityGame (qbfGameBuilder_wellFormed hasEndCheck ψ hk)
    let p1₁ : Fin inst.numV₁ := ⟨1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1,
      by simp [inst]⟩
    ¬G.ReachWins (G.playFrom p1₁ w) := by
  intro inst G p1₁
  have hAbs := qbfGame_p1Win_absorbing hasEndCheck ψ hk
  rw [ParityGame.reachWins_iff]
  rintro ⟨n, hn⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m, ParityGame.playFrom_even, ParityGame.color_inl,
      qbfGame_p1Win_stays hasEndCheck ψ hk] at hn
    rw [qbfGameBuilder_color₁] at hn
    simp at hn
  · rw [ParityGame.playFrom_odd, ParityGame.color_inr,
      qbfGame_p1Win_stays hasEndCheck ψ hk, hAbs.1] at hn
    rw [qbfGameBuilder_color₂] at hn
    simp at hn

/-! ### Formalization Note: Counterexample to Literal Figure 2 (`main.tex:450-451`) -/

/-- Counterexample QBF `ψ₀ = ∀ x₀ ∃ y₀, (y₀) ∧ (¬y₀)` witnessing the missing post-clause `P₁`
exit-check vertex in literal Figure 2 (`main.tex:450-451`). -/
@[expose]
def figWinfCounterexampleQBF : AlternatingQBF where
  numRounds := 1
  clauses := [[((true, 0), true)], [((true, 0), false)]]

private theorem figWinf_run₁_val
    (hwf : (qbfGameLiteral figWinfCounterexampleQBF).WellFormed)
    (u : Fin (qbfGameLiteral figWinfCounterexampleQBF).numV₁)
    (l : List (Fin (qbfGameLiteral figWinfCounterexampleQBF).numSigma ×
      Fin (qbfGameLiteral figWinfCounterexampleQBF).numGamma)) :
    (((qbfGameLiteral figWinfCounterexampleQBF).toParityGame hwf).runFrom₁ u l).val =
      l.foldl (fun cur ab =>
        qbfE2Fn false figWinfCounterexampleQBF
          (qbfE1Fn figWinfCounterexampleQBF cur ab.1.val) ab.2.val) u.val := by
  induction l generalizing u with
  | nil => rfl
  | cons ab l ih =>
    rw [ParityGame.runFrom₁_cons, List.foldl_cons, ih]
    congr 1
    rw [ParityGame.step₁_eq_e₂, qbfGameBuilder_e₂_val, qbfGameBuilder_e₁_val]

/-- `ψ₀ = ∀ x₀ ∃ y₀, (y₀) ∧ (¬y₀)` is NOT valid, yet in the literal Figure 2 reachability game
`qbfGameLiteral ψ₀` (`main.tex:450-451`), `P₂` has a winning strategy against EVERY `2`-transducer
(by playing `y₀ = true` in Phase 2 and Clause 1, then deviating to `y₀ = false` on the final move
of Clause 2, which transitions straight to `P₂`'s paradise before `P₁` can play `e`). -/
theorem fig_winf_counterexample :
    ¬figWinfCounterexampleQBF.Valid ∧
      ((qbfGameLiteral figWinfCounterexampleQBF).toParityGame
        (qbfGameBuilder_wellFormed false figWinfCounterexampleQBF (by decide))).P2WinsAgainstKReach
        2 := by
  have hwf := qbfGameBuilder_wellFormed false figWinfCounterexampleQBF (by decide)
  constructor
  · intro hval
    have h0 := hval false
    obtain ⟨by_, hby⟩ := h0
    cases by_ <;> simp [AlternatingQBF.ValidFrom, AlternatingQBF.evalMatrix,
      AlternatingQBF.evalClause, figWinfCounterexampleQBF] at hby
  · let inst := qbfGameLiteral figWinfCounterexampleQBF
    let σ₂ : P2Strategy (Fin inst.numSigma) (Fin inst.numGamma) := fun hist _ =>
      if hist.length = 3 then ⟨0, by simp [inst, figWinfCounterexampleQBF]⟩
      else ⟨1, by simp [inst, figWinfCounterexampleQBF]⟩
    rw [ParityGame.p2WinsAgainstKReach_iff]
    refine ⟨σ₂, fun T => ?_⟩
    set G := inst.toParityGame hwf
    set w := outcome T.toStrategy σ₂
    have hP1 := (agreesWithP1_iff _ _).mp (outcome_agreesWithP1 T.toStrategy σ₂)
    have hP2 := (agreesWithP2_iff _ _).mp (outcome_agreesWithP2 T.toStrategy σ₂)
    have hinit : G.init.val = 0 := by
      rw [FinGameInstance.toParityGame_init_val, qbfGameBuilder_init]
    have hstep0 : (w 0).1 = T.label T.start ∧ (w 0).2.val = 1 := by
      have ha := hP1 0
      have hb := hP2 0
      simp only [ωSequence.take_zero, FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq,
        List.map_nil, Cslib.FLTS.mtr, List.foldl_nil] at ha
      simp only [ωSequence.take_zero, σ₂, List.length_nil, OfNat.zero_ne_ofNat, ↓reduceIte] at hb
      exact ⟨ha, congrArg Fin.val hb⟩
    by_cases h0 : (w 0).1.val = 2
    · set m1 := T.tr T.start (w 0).2
      have hstep1 : (w 1).1 = T.label m1 ∧ (w 1).2.val = 1 := by
        have ha := hP1 1
        have hb := hP2 1
        simp only [ωSequence.take_one, FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq,
          List.map_cons, List.map_nil, Cslib.FLTS.mtr, List.foldl_cons, List.foldl_nil] at ha
        simp only [ωSequence.take_one, σ₂, List.length_cons, List.length_nil,
          Nat.reduceEqDiff, ↓reduceIte] at hb
        exact ⟨ha, congrArg Fin.val hb⟩
      by_cases h1 : (w 1).1.val = 0 ∨ (w 1).1.val = 1
      · have hne : m1 ≠ T.start := by
          intro heq
          have hl : (w 1).1 = (w 0).1 := by rw [hstep1.1, heq, ← hstep0.1]
          rw [hl] at h1
          omega
        set m2 := T.tr m1 (w 1).2
        have hstep2 : (w 2).1 = T.label m2 ∧ (w 2).2.val = 1 := by
          have ha := hP1 2
          have hb := hP2 2
          have ht2 : w.take 2 = [w 0, w 1] := by simp [ωSequence.take_succ']
          rw [ht2] at ha hb
          simp only [FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq, List.map_cons,
            List.map_nil, Cslib.FLTS.mtr, List.foldl_cons, List.foldl_nil] at ha
          simp only [σ₂, List.length_cons, List.length_nil, Nat.reduceEqDiff, ↓reduceIte] at hb
          exact ⟨ha, congrArg Fin.val hb⟩
        by_cases h2 : m2 = m1
        · have hb2_eq : (w 2).2 = (w 1).2 := Fin.ext (by rw [hstep2.2, hstep1.2])
          have hstep3 : (w 3).1 = T.label m1 ∧ (w 3).2.val = 0 := by
            have ha := hP1 3
            have hb := hP2 3
            have ht3 : w.take 3 = [w 0, w 1, w 2] := by simp [ωSequence.take_succ']
            rw [ht3] at ha hb
            simp only [FiniteTransducer.toStrategy_eq, FiniteTransducer.extLabel_eq, List.map_cons,
              List.map_nil, Cslib.FLTS.mtr, List.foldl_cons, List.foldl_nil] at ha
            have htr : T.tr (T.tr (T.tr T.start (w 0).2) (w 1).2) (w 2).2 = m1 := by
              change T.tr m2 (w 2).2 = m1
              rw [h2, hb2_eq]
              exact h2
            rw [htr] at ha
            simp only [σ₂, List.length_cons, List.length_nil, ↓reduceIte] at hb
            exact ⟨ha, congrArg Fin.val hb⟩
          rw [ParityGame.reachWins_iff]
          refine ⟨8, ?_⟩
          have htake4 : w.take 4 = [w 0, w 1, w 2, w 3] := by
            simp [ωSequence.take_succ']
          have h8 : G.play w 8 = Sum.inl (G.runFrom₁ G.init (w.take 4)) :=
            G.playFrom_even G.init w 4
          have ha2 : (w 2).1.val = (w 1).1.val := by rw [hstep2.1, h2, ← hstep1.1]
          have ha3 : (w 3).1.val = (w 1).1.val := by rw [hstep3.1, ← hstep1.1]
          have hrun : (G.runFrom₁ G.init (w.take 4)).val = 8 := by
            rw [figWinf_run₁_val, htake4]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [hinit, h0, hstep0.2, hstep1.2, ha2, hstep2.2, ha3, hstep3.2]
            rcases h1 with h1 | h1 <;> (rw [h1]; decide)
          rw [h8, ParityGame.color_inl, qbfGameBuilder_color₁, hrun]
          decide
        · have hm2 : m2 = T.start := by omega
          have ha2 : (w 2).1.val = 2 := by rw [hstep2.1, hm2, ← hstep0.1]; exact h0
          rw [ParityGame.reachWins_iff]
          refine ⟨5, ?_⟩
          have h5 : G.play w 5 = Sum.inr (G.e₁ (G.runFrom₁ G.init (w.take 2)) (w 2).1) :=
            G.playFrom_odd G.init w 2
          have htake2 : w.take 2 = [w 0, w 1] := by simp [ωSequence.take_succ']
          have hv : (G.e₁ (G.runFrom₁ G.init (w.take 2)) (w 2).1).val = 7 := by
            rw [qbfGameBuilder_e₁_val, figWinf_run₁_val, htake2]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [hinit, h0, hstep0.2, hstep1.2, ha2]
            rcases h1 with h1 | h1 <;> (rw [h1]; decide)
          rw [h5, ParityGame.color_inr, qbfGameBuilder_color₂, hv]
          decide
      · have hlt1 : (w 1).1.val < 3 := by
          simpa [inst, figWinfCounterexampleQBF] using (w 1).1.isLt
        have ha1 : (w 1).1.val = 2 := by omega
        rw [ParityGame.reachWins_iff]
        refine ⟨3, ?_⟩
        have h3 : G.play w 3 = Sum.inr (G.e₁ (G.runFrom₁ G.init (w.take 1)) (w 1).1) :=
          G.playFrom_odd G.init w 1
        have hv : (G.e₁ (G.runFrom₁ G.init (w.take 1)) (w 1).1).val = 7 := by
          rw [qbfGameBuilder_e₁_val, figWinf_run₁_val, ωSequence.take_one]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [hinit, h0, hstep0.2, ha1]
          decide
        rw [h3, ParityGame.color_inr, qbfGameBuilder_color₂, hv]
        decide
    · have hlt0 : (w 0).1.val < 3 := by
        simpa [inst, figWinfCounterexampleQBF] using (w 0).1.isLt
      have h01 : (w 0).1.val = 0 ∨ (w 0).1.val = 1 := by omega
      rw [ParityGame.reachWins_iff]
      refine ⟨1, ?_⟩
      have h1 : G.play w 1 = Sum.inr (G.e₁ G.init (w 0).1) := G.playFrom_odd G.init w 0
      have hv : (G.e₁ G.init (w 0).1).val = 7 := by
        rw [qbfGameBuilder_e₁_val, hinit]
        rcases h01 with hval | hval <;> (rw [hval]; decide)
      rw [h1, ParityGame.color_inr, qbfGameBuilder_color₂, hv]
      decide

end Papers.arxiv_2109_08316
