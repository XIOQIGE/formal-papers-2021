module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.MatchExprComplete
public import Mathlib.Logic.Relation
public import Mathlib.Order.SetNotation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Function.Basic

/-!
# MatchKAT: Syntax, Packet Filtering Semantics, Axioms, and Soundness

This module formalizes Sections 3.1–3.2 (`main.tex:350-427`) of
Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374`).

## Main definitions

* `Papers.«arxiv-2102.07374».Packet`: `n`-bit packet headers `Fin n → Bool`.
* `Papers.«arxiv-2102.07374».MatchKAT`: syntax of MatchKAT terms over match-expression tests
  and bit-assignment actions `i ← k`, closed under `+`, `·`, and Kleene star `*`.
* `Papers.«arxiv-2102.07374».evalMatchKAT`: packet filtering semantics
  `⟦e⟧ : Set (Packet n) → Set (Packet n)` (`main.tex:411-418`, with test complementation
  `⟦ā⟧(P) = P ∩ ⟪ā⟫ = P \ ⟦a⟧(P)`).
* `Papers.«arxiv-2102.07374».MatchKATEquiv`: full equational theory of MatchKAT (KAT axioms,
  match-expression axioms, and all 5 `dup`-free packet algebra axioms including `PA-MOD-MOD`:
  `i ← k · i ← k' ≡ i ← k'`).
* `Papers.«arxiv-2102.07374».MatchKATEquivLiteral`: literal 4-axiom packet-algebra system
  printed in Section 3.1 (`main.tex:380-385`, omitting `PA-MOD-MOD`).

## Main results

* `Papers.«arxiv-2102.07374».MatchKATEquiv.sound`: soundness of `MatchKATEquiv` with respect
  to `evalMatchKAT`.
* `Papers.«arxiv-2102.07374».literal_incompleteness_counterexample`: public counterexample
  showing `MatchKATEquivLiteral` is incomplete without `PA-MOD-MOD`.
* `Papers.«arxiv-2102.07374».literal_compl_semantics_counterexample`: public counterexample
  showing `Pk \ ⟦p⟧(P)` at `main.tex:415` violates `⟦⊥̄⟧(∅) = ⟦⊤⟧(∅)`.
-/

public section

namespace Papers.arxiv_2102_07374

/-- Packet of width `n`: a binary string of length `n`, represented as `Fin n → Bool`. -/
abbrev Packet (n : ℕ) : Type := Fin n → Bool

/-- Syntax of MatchKAT terms (Section 3.1, `main.tex:357-374`). Complementation lives on tests
(`MatchExpr.compl`), as in Kleene algebras with tests. -/
inductive MatchKAT where
  /-- Primitive test: a match expression `a ∈ E_n`. -/
  | test (a : MatchExpr)
  /-- Primitive action: bit assignment `i ← b` (0-indexed). -/
  | assign (i : ℕ) (b : Bool)
  /-- Nondeterministic choice `p + q`. -/
  | add (p q : MatchKAT)
  /-- Sequential composition `p · q`. -/
  | mul (p q : MatchKAT)
  /-- Kleene star iteration `p*`. -/
  | star (p : MatchKAT)
  deriving @[expose] DecidableEq

namespace MatchKAT

/-- Well-formedness of a MatchKAT term at packet size `n`. -/
@[expose] def WellFormed (n : ℕ) : MatchKAT → Prop
  | .test a => a.WellFormed ∧ a.width = n
  | .assign i _ => i < n
  | .add p q => p.WellFormed n ∧ q.WellFormed n
  | .mul p q => p.WellFormed n ∧ q.WellFormed n
  | .star p => p.WellFormed n

theorem wellFormed_test_iff (n : ℕ) (a : MatchExpr) :
    (MatchKAT.test a).WellFormed n ↔ a.WellFormed ∧ a.width = n := Iff.rfl
theorem wellFormed_assign_iff (n i : ℕ) (b : Bool) :
    (MatchKAT.assign i b).WellFormed n ↔ i < n := Iff.rfl
theorem wellFormed_add_iff (n : ℕ) (p q : MatchKAT) :
    (p.add q).WellFormed n ↔ p.WellFormed n ∧ q.WellFormed n := Iff.rfl
theorem wellFormed_mul_iff (n : ℕ) (p q : MatchKAT) :
    (p.mul q).WellFormed n ↔ p.WellFormed n ∧ q.WellFormed n := Iff.rfl
theorem wellFormed_star_iff (n : ℕ) (p : MatchKAT) :
    p.star.WellFormed n ↔ p.WellFormed n := Iff.rfl

/-- Computable Boolean checker for `MatchKAT.WellFormed`. -/
@[expose] def checkWellFormed (n : ℕ) : MatchKAT → Bool
  | .test a => a.checkWellFormed && decide (a.width = n)
  | .assign i _ => decide (i < n)
  | .add p q => p.checkWellFormed n && q.checkWellFormed n
  | .mul p q => p.checkWellFormed n && q.checkWellFormed n
  | .star p => p.checkWellFormed n

@[simp] theorem checkWellFormed_test (n : ℕ) (a : MatchExpr) :
    (MatchKAT.test a).checkWellFormed n = (a.checkWellFormed && decide (a.width = n)) := rfl
@[simp] theorem checkWellFormed_assign (n i : ℕ) (b : Bool) :
    (MatchKAT.assign i b).checkWellFormed n = decide (i < n) := rfl
@[simp] theorem checkWellFormed_add (n : ℕ) (p q : MatchKAT) :
    (p.add q).checkWellFormed n = (p.checkWellFormed n && q.checkWellFormed n) := rfl
@[simp] theorem checkWellFormed_mul (n : ℕ) (p q : MatchKAT) :
    (p.mul q).checkWellFormed n = (p.checkWellFormed n && q.checkWellFormed n) := rfl
@[simp] theorem checkWellFormed_star (n : ℕ) (p : MatchKAT) :
    p.star.checkWellFormed n = p.checkWellFormed n := rfl

theorem checkWellFormed_eq_true_iff (n : ℕ) (e : MatchKAT) :
    e.checkWellFormed n = true ↔ e.WellFormed n := by
  induction e with
  | test a => simp [checkWellFormed, WellFormed, MatchExpr.checkWellFormed_eq_true_iff]
  | assign i b => simp [checkWellFormed, WellFormed]
  | add p q ihp ihq => simp [checkWellFormed, WellFormed, ihp, ihq]
  | mul p q ihp ihq => simp [checkWellFormed, WellFormed, ihp, ihq]
  | star p ihp => exact ihp

instance instDecidableWellFormed (n : ℕ) (e : MatchKAT) : Decidable (e.WellFormed n) :=
  decidable_of_iff (e.checkWellFormed n = true) (checkWellFormed_eq_true_iff n e)

/-- Drop term `⊥` at width `n`. -/
@[expose] def bot (n : ℕ) : MatchKAT := .test (.bot n)

theorem bot_eq_test (n : ℕ) : bot n = .test (.bot n) := rfl

/-- Identity term `⊤_n` at width `n`. -/
@[expose] def top (n : ℕ) : MatchKAT := .test (.top n)

theorem top_eq_test (n : ℕ) : top n = .test (.top n) := rfl

/-- Single-bit test `i ≃ b` (`main.tex:360`). -/
@[expose] def bitTest (n i : ℕ) (b : Bool) : MatchKAT := .test (.bitTest n i b)

theorem bitTest_eq_test (n i : ℕ) (b : Bool) : bitTest n i b = .test (.bitTest n i b) := rfl

/-- Finite sum of MatchKAT terms at width `n`. -/
@[expose] def sumList (n : ℕ) : List MatchKAT → MatchKAT
  | [] => bot n
  | p :: ps => .add p (sumList n ps)

@[simp] theorem sumList_nil (n : ℕ) : sumList n [] = bot n := rfl
@[simp] theorem sumList_cons (n : ℕ) (p : MatchKAT) (ps : List MatchKAT) :
    sumList n (p :: ps) = .add p (sumList n ps) := rfl

/-- Finite sequential product of MatchKAT terms at width `n`. -/
@[expose] def prodList (n : ℕ) : List MatchKAT → MatchKAT
  | [] => top n
  | p :: ps => .mul p (prodList n ps)

@[simp] theorem prodList_nil (n : ℕ) : prodList n [] = top n := rfl
@[simp] theorem prodList_cons (n : ℕ) (p : MatchKAT) (ps : List MatchKAT) :
    prodList n (p :: ps) = .mul p (prodList n ps) := rfl

/-- Complete test matching exactly the packet `π`. -/
@[expose] def completeTest (n : ℕ) (π : Packet n) : MatchKAT :=
  .test (.literal (List.ofFn π))

theorem completeTest_eq_test (n : ℕ) (π : Packet n) :
    completeTest n π = .test (.literal (List.ofFn π)) := rfl

/-- Complete assignment setting every bit `i` to `π i`. -/
@[expose] def completeAssign (n : ℕ) (π : Packet n) : MatchKAT :=
  prodList n ((List.finRange n).map fun i => .assign i.val (π i))

/-- Finite power `p^k` in MatchKAT at width `n`. -/
@[expose] def pow (n : ℕ) (p : MatchKAT) : ℕ → MatchKAT
  | 0 => top n
  | k + 1 => .mul p (pow n p k)

@[simp] theorem pow_zero (n : ℕ) (p : MatchKAT) : pow n p 0 = top n := rfl
@[simp] theorem pow_succ (n : ℕ) (p : MatchKAT) (k : ℕ) :
    pow n p (k + 1) = .mul p (pow n p k) := rfl

theorem wellFormed_bot (n : ℕ) : (bot n).WellFormed n := ⟨trivial, rfl⟩

theorem wellFormed_top (n : ℕ) : (top n).WellFormed n :=
  ⟨MatchExpr.wellFormed_top n, MatchExpr.width_top n⟩

theorem wellFormed_bitTest {n i : ℕ} (hi : i < n) (b : Bool) :
    (bitTest n i b).WellFormed n :=
  ⟨MatchExpr.wellFormed_bitTest n i b, MatchExpr.width_bitTest hi b⟩

theorem wellFormed_completeTest (n : ℕ) (π : Packet n) :
    (completeTest n π).WellFormed n :=
  ⟨MatchExpr.wellFormed_literal _, by simp⟩

theorem wellFormed_sumList (n : ℕ) (ps : List MatchKAT) (h : ∀ p ∈ ps, p.WellFormed n) :
    (sumList n ps).WellFormed n := by
  induction ps with
  | nil => exact wellFormed_bot n
  | cons p ps ih => exact ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

theorem wellFormed_prodList (n : ℕ) (ps : List MatchKAT) (h : ∀ p ∈ ps, p.WellFormed n) :
    (prodList n ps).WellFormed n := by
  induction ps with
  | nil => exact wellFormed_top n
  | cons p ps ih => exact ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

theorem wellFormed_completeAssign (n : ℕ) (π : Packet n) :
    (completeAssign n π).WellFormed n := by
  refine wellFormed_prodList n _ (fun p hp => ?_)
  rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  exact i.isLt

theorem wellFormed_pow {n : ℕ} {p : MatchKAT} (hp : p.WellFormed n) (k : ℕ) :
    (pow n p k).WellFormed n := by
  induction k with
  | zero => exact wellFormed_top n
  | succ k ih => exact ⟨hp, ih⟩

end MatchKAT

/-- Packet filtering semantics `⟦e⟧ : Set (Packet n) → Set (Packet n)` of MatchKAT
(Section 3.2, `main.tex:411-418`). Test complementation is represented via `MatchExpr.compl`
inside `.test`, giving `⟦ā⟧(P) = P ∩ ⟪ā⟫ = P \ ⟦a⟧(P)`. -/
@[expose] def evalMatchKAT (n : ℕ) : MatchKAT → Set (Packet n) → Set (Packet n)
  | .test a, P => P ∩ a.evalFin n
  | .assign i b, P =>
    if hi : i < n then (fun π : Packet n => Function.update π ⟨i, hi⟩ b) '' P else P
  | .add p q, P => evalMatchKAT n p P ∪ evalMatchKAT n q P
  | .mul p q, P => evalMatchKAT n q (evalMatchKAT n p P)
  | .star p, P => ⋃ k : ℕ, (evalMatchKAT n p)^[k] P

@[simp] theorem evalMatchKAT_test (n : ℕ) (a : MatchExpr) (P : Set (Packet n)) :
    evalMatchKAT n (.test a) P = P ∩ a.evalFin n := rfl
@[simp] theorem evalMatchKAT_assign (n i : ℕ) (b : Bool) (P : Set (Packet n)) :
    evalMatchKAT n (.assign i b) P =
      if hi : i < n then (fun π : Packet n => Function.update π ⟨i, hi⟩ b) '' P else P := rfl
@[simp] theorem evalMatchKAT_add (n : ℕ) (p q : MatchKAT) (P : Set (Packet n)) :
    evalMatchKAT n (.add p q) P = evalMatchKAT n p P ∪ evalMatchKAT n q P := rfl
@[simp] theorem evalMatchKAT_mul (n : ℕ) (p q : MatchKAT) (P : Set (Packet n)) :
    evalMatchKAT n (.mul p q) P = evalMatchKAT n q (evalMatchKAT n p P) := rfl
@[simp] theorem evalMatchKAT_star (n : ℕ) (p : MatchKAT) (P : Set (Packet n)) :
    evalMatchKAT n (.star p) P = ⋃ k : ℕ, (evalMatchKAT n p)^[k] P := rfl

/-- Input-output relation induced by a MatchKAT term: `(π, π') ∈ rel n e ↔ π' ∈ ⟦e⟧({π})`. -/
@[expose] def MatchKAT.rel (n : ℕ) (e : MatchKAT) (π π' : Packet n) : Prop :=
  π' ∈ evalMatchKAT n e {π}

theorem MatchKAT.rel_iff_mem (n : ℕ) (e : MatchKAT) (π π' : Packet n) :
    MatchKAT.rel n e π π' ↔ π' ∈ evalMatchKAT n e {π} := Iff.rfl

@[simp] theorem evalMatchKAT_bitTest (n i : ℕ) (b : Bool) (P : Set (Packet n)) :
    evalMatchKAT n (.bitTest n i b) P = P ∩ (MatchExpr.bitTest n i b).evalFin n := rfl

theorem MatchKAT.rel_bitTest {n i : ℕ} (hi : i < n) (b : Bool) (π π' : Packet n) :
    MatchKAT.rel n (.bitTest n i b) π π' ↔ π' = π ∧ π ⟨i, hi⟩ = b := by
  simp only [MatchKAT.rel, evalMatchKAT_bitTest, Set.mem_inter_iff, Set.mem_singleton_iff,
    MatchExpr.mem_evalFin_bitTest hi]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

@[simp] theorem evalMatchKAT_bot (n : ℕ) (P : Set (Packet n)) :
    evalMatchKAT n (.bot n) P = ∅ := by
  ext π
  simp [MatchKAT.bot]

@[simp] theorem evalMatchKAT_top (n : ℕ) (P : Set (Packet n)) :
    evalMatchKAT n (.top n) P = P := by
  ext π
  simp [MatchKAT.top]

/-- Test complementation filters out matching packets from `P`: `⟦ā⟧(P) = P \ ⟦a⟧(P)`. -/
theorem evalMatchKAT_test_compl {n : ℕ} {a : MatchExpr} (hw : a.width = n) (P : Set (Packet n)) :
    evalMatchKAT n (.test (.compl a)) P = P \ evalMatchKAT n (.test a) P := by
  ext π
  simp only [evalMatchKAT, MatchExpr.mem_evalFin, MatchExpr.eval_compl, Set.mem_inter_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq, List.length_ofFn, hw, true_and]
  tauto

/-- Literal complementation formula `Pk \ ⟦p⟧(P)` from `main.tex:415` (used to exhibit the
counterexample at `P = ∅`). -/
@[expose] def literalComplEval (n : ℕ) (e : MatchKAT) (P : Set (Packet n)) : Set (Packet n) :=
  Set.univ \ evalMatchKAT n e P

/-- Counterexample (`## Formalization Notes`): the literal formula `Pk \ ⟦p⟧(P)` at
`main.tex:415` yields `Pk \ ⟦⊥⟧(∅) = Pk ≠ ∅ = ⟦⊤⟧(∅)` for every packet width `n`, violating
soundness of `⊥̄ ≡ ⊤` and Theorem 9 at `P = ∅`. -/
theorem literal_compl_semantics_counterexample (n : ℕ) :
    literalComplEval n (.bot n) ∅ ≠ evalMatchKAT n (.top n) ∅ := by
  intro h
  have hmem : (fun _ : Fin n => false) ∈ literalComplEval n (.bot n) ∅ := by
    simp [literalComplEval]
  rw [h] at hmem
  simp at hmem

/-- Additivity of `evalMatchKAT`: `⟦e⟧(⋃ i, S i) = ⋃ i, ⟦e⟧(S i)`. -/
theorem evalMatchKAT_iUnion {ι : Sort*} (n : ℕ) (e : MatchKAT) (S : ι → Set (Packet n)) :
    evalMatchKAT n e (⋃ i, S i) = ⋃ i, evalMatchKAT n e (S i) := by
  induction e generalizing S with
  | test a =>
    ext π
    simp [evalMatchKAT]
  | assign i b =>
    dsimp only [evalMatchKAT]
    split_ifs with hi
    · exact Set.image_iUnion
    · rfl
  | add p q ihp ihq =>
    simp only [evalMatchKAT, ihp, ihq]
    ext π
    simp [exists_or]
  | mul p q ihp ihq =>
    simp only [evalMatchKAT, ihp, ihq]
  | star p ihp =>
    have hiter : ∀ k : ℕ,
        (evalMatchKAT n p)^[k] (⋃ i, S i) = ⋃ i, (evalMatchKAT n p)^[k] (S i) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [Function.iterate_succ_apply', ihk, ihp]
    simp only [evalMatchKAT, hiter]
    exact Set.iUnion_comm _

/-- Pointwise additivity: `⟦e⟧(P) = ⋃ π ∈ P, ⟦e⟧({π})`. -/
theorem evalMatchKAT_eq_biUnion (n : ℕ) (e : MatchKAT) (P : Set (Packet n)) :
    evalMatchKAT n e P = ⋃ π ∈ P, evalMatchKAT n e {π} := by
  have hP : P = ⋃ π ∈ P, ({π} : Set (Packet n)) := by ext x; simp
  conv_lhs => rw [hP]
  rw [evalMatchKAT_iUnion]
  exact Set.iUnion_congr fun π =>
    evalMatchKAT_iUnion n e (fun (_ : π ∈ P) => ({π} : Set (Packet n)))

theorem evalMatchKAT_mono {n : ℕ} (e : MatchKAT) {P Q : Set (Packet n)} (hPQ : P ⊆ Q) :
    evalMatchKAT n e P ⊆ evalMatchKAT n e Q := by
  rw [evalMatchKAT_eq_biUnion n e P, evalMatchKAT_eq_biUnion n e Q]
  exact Set.biUnion_subset_biUnion_left hPQ

/-- Two MatchKAT terms have equal packet-filtering semantics iff they induce the same binary
relation on packets. -/
theorem evalMatchKAT_eq_iff_rel_eq (n : ℕ) (p q : MatchKAT) :
    evalMatchKAT n p = evalMatchKAT n q ↔ MatchKAT.rel n p = MatchKAT.rel n q := by
  constructor
  · intro h
    funext π π'
    exact propext (by simp [MatchKAT.rel, h])
  · intro h
    funext P
    rw [evalMatchKAT_eq_biUnion n p P, evalMatchKAT_eq_biUnion n q P]
    ext π'
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr fun π => and_congr_right fun _ => (congrFun (congrFun h π) π').to_iff

theorem MatchKAT.rel_test (n : ℕ) (a : MatchExpr) (π π' : Packet n) :
    MatchKAT.rel n (.test a) π π' ↔ π' = π ∧ π ∈ a.evalFin n := by
  simp only [MatchKAT.rel, evalMatchKAT, Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

theorem MatchKAT.rel_assign {n i : ℕ} (hi : i < n) (b : Bool) (π π' : Packet n) :
    MatchKAT.rel n (.assign i b) π π' ↔ π' = Function.update π ⟨i, hi⟩ b := by
  simp [MatchKAT.rel, evalMatchKAT, hi]

theorem MatchKAT.rel_add (n : ℕ) (p q : MatchKAT) (π π' : Packet n) :
    MatchKAT.rel n (.add p q) π π' ↔ MatchKAT.rel n p π π' ∨ MatchKAT.rel n q π π' :=
  Iff.rfl

theorem MatchKAT.rel_mul (n : ℕ) (p q : MatchKAT) (π π' : Packet n) :
    MatchKAT.rel n (.mul p q) π π' ↔ ∃ σ, MatchKAT.rel n p π σ ∧ MatchKAT.rel n q σ π' := by
  simp only [MatchKAT.rel, evalMatchKAT]
  rw [evalMatchKAT_eq_biUnion n q (evalMatchKAT n p {π})]
  simp

theorem MatchKAT.rel_star (n : ℕ) (p : MatchKAT) (π π' : Packet n) :
    MatchKAT.rel n (.star p) π π' ↔ Relation.ReflTransGen (MatchKAT.rel n p) π π' := by
  constructor
  · intro h
    simp only [MatchKAT.rel, evalMatchKAT, Set.mem_iUnion] at h
    rcases h with ⟨k, hk⟩
    induction k generalizing π' with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Set.mem_singleton_iff] at hk
      subst hk
      exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk
      rw [evalMatchKAT_eq_biUnion n p ((evalMatchKAT n p)^[k] {π})] at hk
      simp only [Set.mem_iUnion] at hk
      rcases hk with ⟨σ, hσ, hstep⟩
      exact .tail (ih σ hσ) hstep
  · intro h
    induction h with
    | refl =>
      simp only [MatchKAT.rel, evalMatchKAT, Set.mem_iUnion]
      exact ⟨0, by simp⟩
    | tail _ hstep ih =>
      simp only [MatchKAT.rel, evalMatchKAT, Set.mem_iUnion] at ih ⊢
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', evalMatchKAT_eq_biUnion n p]
      exact Set.mem_biUnion hk hstep

theorem evalMatchKAT_pow (n : ℕ) (p : MatchKAT) (k : ℕ) (P : Set (Packet n)) :
    evalMatchKAT n (MatchKAT.pow n p k) P = (evalMatchKAT n p)^[k] P := by
  induction k generalizing P with
  | zero => simp [MatchKAT.pow]
  | succ k ih =>
    simp only [MatchKAT.pow, evalMatchKAT, ih, Function.iterate_succ_apply]

/-! ### Equational Theories of MatchKAT -/

/-- Full equational theory of MatchKAT at packet width `n`: all KAT axioms (idempotent semiring,
Kleene star unfold and induction), match-expression axioms lifted through `.test`, and all 5
`dup`-free packet algebra axioms (including `pa_mod_mod`: `i ← k · i ← k' ≡ i ← k'`). -/
inductive MatchKATEquiv (n : ℕ) : MatchKAT → MatchKAT → Prop where
  | refl {p : MatchKAT} (hp : p.WellFormed n) : MatchKATEquiv n p p
  | symm {p q : MatchKAT} : MatchKATEquiv n p q → MatchKATEquiv n q p
  | trans {p q r : MatchKAT} : MatchKATEquiv n p q → MatchKATEquiv n q r → MatchKATEquiv n p r
  | add_congr {p p' q q' : MatchKAT} :
      MatchKATEquiv n p p' → MatchKATEquiv n q q' → MatchKATEquiv n (.add p q) (.add p' q')
  | mul_congr {p p' q q' : MatchKAT} :
      MatchKATEquiv n p p' → MatchKATEquiv n q q' → MatchKATEquiv n (.mul p q) (.mul p' q')
  | star_congr {p p' : MatchKAT} :
      MatchKATEquiv n p p' → MatchKATEquiv n (.star p) (.star p')
  -- Match expression subalgebra axioms
  | test_equiv {a b : MatchExpr} (h : MatchExprEquiv a b) (hw : a.width = n) :
      MatchKATEquiv n (.test a) (.test b)
  | test_add {a b : MatchExpr} (ha : a.WellFormed) (hb : b.WellFormed)
      (hwa : a.width = n) (hwb : b.width = n) :
      MatchKATEquiv n (.test (.add a b)) (.add (.test a) (.test b))
  | test_inter {a b : MatchExpr} (ha : a.WellFormed) (hb : b.WellFormed)
      (hwa : a.width = n) (hwb : b.width = n) :
      MatchKATEquiv n (.test (.inter a b)) (.mul (.test a) (.test b))
  -- Kleene algebra axioms
  | add_comm {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n) :
      MatchKATEquiv n (.add p q) (.add q p)
  | add_assoc {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquiv n (.add (.add p q) r) (.add p (.add q r))
  | add_bot {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.add p (.bot n)) p
  | add_idem {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.add p p) p
  | mul_assoc {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquiv n (.mul (.mul p q) r) (.mul p (.mul q r))
  | top_mul {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.mul (.top n) p) p
  | mul_top {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.mul p (.top n)) p
  | bot_mul {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.mul (.bot n) p) (.bot n)
  | mul_bot {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.mul p (.bot n)) (.bot n)
  | mul_add_distrib {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquiv n (.mul p (.add q r)) (.add (.mul p q) (.mul p r))
  | add_mul_distrib {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquiv n (.mul (.add p q) r) (.add (.mul p r) (.mul q r))
  | star_unfold_left {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.add (.add (.top n) (.mul p (.star p))) (.star p)) (.star p)
  | star_unfold_right {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquiv n (.add (.add (.top n) (.mul (.star p) p)) (.star p)) (.star p)
  | star_ind_left {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquiv n (.add (.add q (.mul p r)) r) r →
      MatchKATEquiv n (.add (.mul (.star p) q) r) r
  | star_ind_right {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquiv n (.add (.add q (.mul r p)) r) r →
      MatchKATEquiv n (.add (.mul q (.star p)) r) r
  -- Packet algebra axioms (Section 3.1 + NetKAT PA-MOD-MOD)
  | pa_mod_mod_comm {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (k k' : Bool) :
      MatchKATEquiv n (.mul (.assign i k) (.assign j k')) (.mul (.assign j k') (.assign i k))
  | pa_mod_filter_comm {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (k k' : Bool) :
      MatchKATEquiv n (.mul (.assign i k) (.bitTest n j k'))
        (.mul (.bitTest n j k') (.assign i k))
  | pa_mod_filter {i : ℕ} (hi : i < n) (k : Bool) :
      MatchKATEquiv n (.mul (.assign i k) (.bitTest n i k)) (.assign i k)
  | pa_filter_mod {i : ℕ} (hi : i < n) (k : Bool) :
      MatchKATEquiv n (.mul (.bitTest n i k) (.assign i k)) (.bitTest n i k)
  | pa_mod_mod {i : ℕ} (hi : i < n) (k k' : Bool) :
      MatchKATEquiv n (.mul (.assign i k) (.assign i k')) (.assign i k')

/-- Literal 4-axiom packet-algebra system printed in Section 3.1 (`main.tex:380-385`), omitting
`PA-MOD-MOD` (`i ← k · i ← k' ≡ i ← k'`). Used to formalize the incompleteness counterexample. -/
inductive MatchKATEquivLiteral (n : ℕ) : MatchKAT → MatchKAT → Prop where
  | refl {p : MatchKAT} (hp : p.WellFormed n) : MatchKATEquivLiteral n p p
  | symm {p q : MatchKAT} : MatchKATEquivLiteral n p q → MatchKATEquivLiteral n q p
  | trans {p q r : MatchKAT} :
      MatchKATEquivLiteral n p q → MatchKATEquivLiteral n q r → MatchKATEquivLiteral n p r
  | add_congr {p p' q q' : MatchKAT} :
      MatchKATEquivLiteral n p p' → MatchKATEquivLiteral n q q' →
      MatchKATEquivLiteral n (.add p q) (.add p' q')
  | mul_congr {p p' q q' : MatchKAT} :
      MatchKATEquivLiteral n p p' → MatchKATEquivLiteral n q q' →
      MatchKATEquivLiteral n (.mul p q) (.mul p' q')
  | star_congr {p p' : MatchKAT} :
      MatchKATEquivLiteral n p p' → MatchKATEquivLiteral n (.star p) (.star p')
  | test_equiv {a b : MatchExpr} (h : MatchExprEquiv a b) (hw : a.width = n) :
      MatchKATEquivLiteral n (.test a) (.test b)
  | test_add {a b : MatchExpr} (ha : a.WellFormed) (hb : b.WellFormed)
      (hwa : a.width = n) (hwb : b.width = n) :
      MatchKATEquivLiteral n (.test (.add a b)) (.add (.test a) (.test b))
  | test_inter {a b : MatchExpr} (ha : a.WellFormed) (hb : b.WellFormed)
      (hwa : a.width = n) (hwb : b.width = n) :
      MatchKATEquivLiteral n (.test (.inter a b)) (.mul (.test a) (.test b))
  | add_comm {p q : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n) :
      MatchKATEquivLiteral n (.add p q) (.add q p)
  | add_assoc {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquivLiteral n (.add (.add p q) r) (.add p (.add q r))
  | add_bot {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.add p (.bot n)) p
  | add_idem {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.add p p) p
  | mul_assoc {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquivLiteral n (.mul (.mul p q) r) (.mul p (.mul q r))
  | top_mul {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.mul (.top n) p) p
  | mul_top {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.mul p (.top n)) p
  | bot_mul {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.mul (.bot n) p) (.bot n)
  | mul_bot {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.mul p (.bot n)) (.bot n)
  | mul_add_distrib {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquivLiteral n (.mul p (.add q r)) (.add (.mul p q) (.mul p r))
  | add_mul_distrib {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquivLiteral n (.mul (.add p q) r) (.add (.mul p r) (.mul q r))
  | star_unfold_left {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.add (.add (.top n) (.mul p (.star p))) (.star p)) (.star p)
  | star_unfold_right {p : MatchKAT} (hp : p.WellFormed n) :
      MatchKATEquivLiteral n (.add (.add (.top n) (.mul (.star p) p)) (.star p)) (.star p)
  | star_ind_left {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquivLiteral n (.add (.add q (.mul p r)) r) r →
      MatchKATEquivLiteral n (.add (.mul (.star p) q) r) r
  | star_ind_right {p q r : MatchKAT} (hp : p.WellFormed n) (hq : q.WellFormed n)
      (hr : r.WellFormed n) :
      MatchKATEquivLiteral n (.add (.add q (.mul r p)) r) r →
      MatchKATEquivLiteral n (.add (.mul q (.star p)) r) r
  | pa_mod_mod_comm {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (k k' : Bool) :
      MatchKATEquivLiteral n (.mul (.assign i k) (.assign j k'))
        (.mul (.assign j k') (.assign i k))
  | pa_mod_filter_comm {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (k k' : Bool) :
      MatchKATEquivLiteral n (.mul (.assign i k) (.bitTest n j k'))
        (.mul (.bitTest n j k') (.assign i k))
  | pa_mod_filter {i : ℕ} (hi : i < n) (k : Bool) :
      MatchKATEquivLiteral n (.mul (.assign i k) (.bitTest n i k)) (.assign i k)
  | pa_filter_mod {i : ℕ} (hi : i < n) (k : Bool) :
      MatchKATEquivLiteral n (.mul (.bitTest n i k) (.assign i k)) (.bitTest n i k)

namespace MatchKATEquiv

/-- Every derivable MatchKAT equivalence relates well-formed terms of width `n`. -/
theorem wellFormed {n : ℕ} {p q : MatchKAT} (h : MatchKATEquiv n p q) :
    p.WellFormed n ∧ q.WellFormed n := by
  induction h with
  | refl hp => exact ⟨hp, hp⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | add_congr _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩
  | mul_congr _ _ ih₁ ih₂ => exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2, ih₂.2⟩⟩
  | star_congr _ ih => exact ih
  | test_equiv h hw =>
    have hww := MatchExprEquiv.wellFormed_and_width h
    exact ⟨⟨hww.1, hw⟩, ⟨hww.2.1, hww.2.2.symm.trans hw⟩⟩
  | test_add ha hb hwa hwb => exact ⟨⟨⟨ha, hb, hwa.trans hwb.symm⟩, hwa⟩, ⟨⟨ha, hwa⟩, ⟨hb, hwb⟩⟩⟩
  | test_inter ha hb hwa hwb => exact ⟨⟨⟨ha, hb, hwa.trans hwb.symm⟩, hwa⟩, ⟨⟨ha, hwa⟩, ⟨hb, hwb⟩⟩⟩
  | add_comm hp hq => exact ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
  | add_assoc hp hq hr => exact ⟨⟨⟨hp, hq⟩, hr⟩, ⟨hp, ⟨hq, hr⟩⟩⟩
  | add_bot hp => exact ⟨⟨hp, MatchKAT.wellFormed_bot n⟩, hp⟩
  | add_idem hp => exact ⟨⟨hp, hp⟩, hp⟩
  | mul_assoc hp hq hr => exact ⟨⟨⟨hp, hq⟩, hr⟩, ⟨hp, ⟨hq, hr⟩⟩⟩
  | top_mul hp => exact ⟨⟨MatchKAT.wellFormed_top n, hp⟩, hp⟩
  | mul_top hp => exact ⟨⟨hp, MatchKAT.wellFormed_top n⟩, hp⟩
  | bot_mul hp => exact ⟨⟨MatchKAT.wellFormed_bot n, hp⟩, MatchKAT.wellFormed_bot n⟩
  | mul_bot hp => exact ⟨⟨hp, MatchKAT.wellFormed_bot n⟩, MatchKAT.wellFormed_bot n⟩
  | mul_add_distrib hp hq hr => exact ⟨⟨hp, ⟨hq, hr⟩⟩, ⟨⟨hp, hq⟩, ⟨hp, hr⟩⟩⟩
  | add_mul_distrib hp hq hr => exact ⟨⟨⟨hp, hq⟩, hr⟩, ⟨⟨hp, hr⟩, ⟨hq, hr⟩⟩⟩
  | star_unfold_left hp => exact ⟨⟨⟨MatchKAT.wellFormed_top n, ⟨hp, hp⟩⟩, hp⟩, hp⟩
  | star_unfold_right hp => exact ⟨⟨⟨MatchKAT.wellFormed_top n, ⟨hp, hp⟩⟩, hp⟩, hp⟩
  | star_ind_left hp hq hr _ => exact ⟨⟨⟨hp, hq⟩, hr⟩, hr⟩
  | star_ind_right hp hq hr _ => exact ⟨⟨⟨hq, hp⟩, hr⟩, hr⟩
  | pa_mod_mod_comm hi hj _ _ _ => exact ⟨⟨hi, hj⟩, ⟨hj, hi⟩⟩
  | pa_mod_filter_comm hi hj _ _ _ =>
    exact ⟨⟨hi, MatchKAT.wellFormed_bitTest hj _⟩, ⟨MatchKAT.wellFormed_bitTest hj _, hi⟩⟩
  | pa_mod_filter hi _ => exact ⟨⟨hi, MatchKAT.wellFormed_bitTest hi _⟩, hi⟩
  | pa_filter_mod hi _ =>
    exact ⟨⟨MatchKAT.wellFormed_bitTest hi _, hi⟩, MatchKAT.wellFormed_bitTest hi _⟩
  | pa_mod_mod hi _ _ => exact ⟨⟨hi, hi⟩, hi⟩

/-- Soundness of `MatchKATEquiv` with respect to `evalMatchKAT`. -/
theorem sound {n : ℕ} {p q : MatchKAT} (h : MatchKATEquiv n p q) :
    evalMatchKAT n p = evalMatchKAT n q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ =>
    funext P; simp [evalMatchKAT, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ =>
    funext P; simp [evalMatchKAT, ih₁, ih₂]
  | star_congr _ ih =>
    funext P; simp [evalMatchKAT, ih]
  | test_equiv h _ =>
    funext P
    ext π
    simp [evalMatchKAT, MatchExpr.mem_evalFin, MatchExprEquiv.sound h]
  | test_add _ _ _ _ =>
    funext P
    ext π
    simp only [evalMatchKAT, MatchExpr.mem_evalFin, MatchExpr.eval_add, Set.mem_inter_iff,
      Set.mem_union]
    tauto
  | test_inter _ _ _ _ =>
    funext P
    ext π
    simp [evalMatchKAT, MatchExpr.mem_evalFin, Set.inter_assoc]
  | add_comm _ _ => funext P; exact Set.union_comm _ _
  | add_assoc _ _ _ => funext P; exact Set.union_assoc _ _ _
  | add_bot _ => funext P; simp [evalMatchKAT]
  | add_idem _ => funext P; exact Set.union_self _
  | mul_assoc _ _ _ => rfl
  | top_mul _ => funext P; simp [evalMatchKAT]
  | mul_top _ => funext P; simp [evalMatchKAT]
  | bot_mul _ =>
    funext P
    simp only [evalMatchKAT, evalMatchKAT_bot]
    rw [evalMatchKAT_eq_biUnion]
    simp
  | mul_bot _ => funext P; simp [evalMatchKAT]
  | mul_add_distrib _ _ _ => funext P; rfl
  | add_mul_distrib _ _ _ =>
    funext P
    simp only [evalMatchKAT]
    rw [evalMatchKAT_eq_biUnion n _ (_ ∪ _), evalMatchKAT_eq_biUnion n _ (evalMatchKAT n _ P),
      evalMatchKAT_eq_biUnion n _ (evalMatchKAT n _ P)]
    ext π
    simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
    constructor
    · rintro ⟨σ, hσ | hσ, hπ⟩
      · exact Or.inl ⟨σ, hσ, hπ⟩
      · exact Or.inr ⟨σ, hσ, hπ⟩
    · rintro (⟨σ, hσ, hπ⟩ | ⟨σ, hσ, hπ⟩)
      · exact ⟨σ, Or.inl hσ, hπ⟩
      · exact ⟨σ, Or.inr hσ, hπ⟩
  | @star_unfold_left p _ =>
    funext P
    ext π
    simp only [evalMatchKAT, evalMatchKAT_top, Set.mem_union]
    constructor
    · rintro ((hP | hstep) | hstar)
      · exact Set.mem_iUnion.mpr ⟨0, hP⟩
      · rcases Set.mem_iUnion.mp hstep with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
      · exact hstar
    · exact Or.inr
  | @star_unfold_right p _ =>
    funext P
    ext π
    simp only [evalMatchKAT, evalMatchKAT_top, Set.mem_union]
    constructor
    · rintro ((hP | hstep) | hstar)
      · exact Set.mem_iUnion.mpr ⟨0, hP⟩
      · rw [evalMatchKAT_iUnion] at hstep
        rcases Set.mem_iUnion.mp hstep with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k + 1, by simpa [Function.iterate_succ_apply'] using hk⟩
      · exact hstar
    · exact Or.inr
  | @star_ind_left p q r _ _ _ _ ih =>
    have hsub : ∀ P, evalMatchKAT n q P ∪ evalMatchKAT n r (evalMatchKAT n p P) ⊆
        evalMatchKAT n r P := by
      intro P x hx
      have heq := congrFun ih P
      simp only [evalMatchKAT] at heq
      rw [← heq]
      exact Or.inl hx
    have hiter : ∀ k P, evalMatchKAT n q ((evalMatchKAT n p)^[k] P) ⊆ evalMatchKAT n r P := by
      intro k
      induction k with
      | zero =>
        intro P
        exact Set.subset_union_left.trans (hsub P)
      | succ k ihk =>
        intro P
        rw [Function.iterate_succ_apply]
        exact (ihk (evalMatchKAT n p P)).trans (Set.subset_union_right.trans (hsub P))
    funext P
    ext π
    simp only [evalMatchKAT, Set.mem_union]
    constructor
    · rintro (h | h)
      · rw [evalMatchKAT_iUnion] at h
        simp only [Set.mem_iUnion] at h
        rcases h with ⟨k, hk⟩
        exact hiter k P hk
      · exact h
    · exact Or.inr
  | @star_ind_right p q r _ _ _ _ ih =>
    have hsub : ∀ P, evalMatchKAT n q P ∪ evalMatchKAT n p (evalMatchKAT n r P) ⊆
        evalMatchKAT n r P := by
      intro P x hx
      have heq := congrFun ih P
      simp only [evalMatchKAT] at heq
      rw [← heq]
      exact Or.inl hx
    have hiter : ∀ k P, (evalMatchKAT n p)^[k] (evalMatchKAT n q P) ⊆ evalMatchKAT n r P := by
      intro k
      induction k with
      | zero =>
        intro P
        exact Set.subset_union_left.trans (hsub P)
      | succ k ihk =>
        intro P
        rw [Function.iterate_succ_apply']
        exact (evalMatchKAT_mono p (ihk P)).trans (Set.subset_union_right.trans (hsub P))
    funext P
    ext π
    simp only [evalMatchKAT, Set.mem_union]
    constructor
    · rintro (h | h)
      · simp only [Set.mem_iUnion] at h
        rcases h with ⟨k, hk⟩
        exact hiter k P hk
      · exact h
    · exact Or.inr
  | @pa_mod_mod_comm i j hi hj hne k k' =>
    funext P
    ext π
    simp only [evalMatchKAT, hi, hj, ↓reduceDIte, Set.mem_image]
    have hne' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
    constructor
    · rintro ⟨_, ⟨π₀, hπ₀, rfl⟩, rfl⟩
      exact ⟨Function.update π₀ ⟨j, hj⟩ k', ⟨π₀, hπ₀, rfl⟩,
        (Function.update_comm hne' k k' π₀).symm⟩
    · rintro ⟨_, ⟨π₀, hπ₀, rfl⟩, rfl⟩
      exact ⟨Function.update π₀ ⟨i, hi⟩ k, ⟨π₀, hπ₀, rfl⟩,
        Function.update_comm hne' k k' π₀⟩
  | @pa_mod_filter_comm i j hi hj hne k k' =>
    funext P
    ext π
    simp only [evalMatchKAT, MatchKAT.bitTest, hi, ↓reduceDIte, Set.mem_inter_iff, Set.mem_image,
      MatchExpr.mem_evalFin_bitTest hj]
    have hne' : (⟨j, hj⟩ : Fin n) ≠ ⟨i, hi⟩ := fun h => hne (congrArg Fin.val h).symm
    constructor
    · rintro ⟨⟨π₀, hπ₀, rfl⟩, hbit⟩
      refine ⟨π₀, ⟨hπ₀, ?_⟩, rfl⟩
      simpa [Function.update_of_ne hne'] using hbit
    · rintro ⟨π₀, ⟨hπ₀, hbit⟩, rfl⟩
      exact ⟨⟨π₀, hπ₀, rfl⟩, by simpa [Function.update_of_ne hne'] using hbit⟩
  | @pa_mod_filter i hi k =>
    funext P
    ext π
    simp only [evalMatchKAT, MatchKAT.bitTest, hi, ↓reduceDIte, Set.mem_inter_iff, Set.mem_image,
      MatchExpr.mem_evalFin_bitTest hi, and_iff_left_iff_imp]
    rintro ⟨π₀, _, rfl⟩
    simp
  | @pa_filter_mod i hi k =>
    funext P
    ext π
    simp only [evalMatchKAT, MatchKAT.bitTest, hi, ↓reduceDIte, Set.mem_inter_iff, Set.mem_image,
      MatchExpr.mem_evalFin_bitTest hi]
    constructor
    · rintro ⟨π₀, ⟨hπ₀, hbit⟩, rfl⟩
      have hupd : Function.update π₀ ⟨i, hi⟩ k = π₀ := by
        ext j
        by_cases hji : j = ⟨i, hi⟩
        · subst hji; simp [hbit]
        · simp [Function.update_of_ne hji]
      rw [hupd]
      exact ⟨hπ₀, hbit⟩
    · rintro ⟨hπ, hbit⟩
      refine ⟨π, ⟨hπ, hbit⟩, ?_⟩
      ext j
      by_cases hji : j = ⟨i, hi⟩
      · subst hji; simp [hbit]
      · simp [Function.update_of_ne hji]
  | @pa_mod_mod i hi k k' =>
    funext P
    ext π
    simp only [evalMatchKAT, hi, ↓reduceDIte, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨π₀, hπ₀, rfl⟩, rfl⟩
      exact ⟨π₀, hπ₀, (Function.update_idem ..).symm⟩
    · rintro ⟨π₀, hπ₀, rfl⟩
      exact ⟨Function.update π₀ ⟨i, hi⟩ k, ⟨π₀, hπ₀, rfl⟩, Function.update_idem ..⟩

end MatchKATEquiv

/-! ### Counterexample for the Literal 4-Axiom System (`main.tex:380-385`) -/

/-- Countermodel interpreting every MatchKAT term into the Boolean algebra `Set (Packet n)`
(with `i ← k ↦ ⟪i ≃ k⟫` and `p* ↦ Set.univ`). This model satisfies all KAT axioms, all
match-expression axioms, and all four packet algebra axioms printed in `main.tex:380-385`,
while refuting `i ← 0 · i ← 1 ≡ i ← 1`. -/
@[expose] def literalCountermodel (n : ℕ) : MatchKAT → Set (Packet n)
  | .test a => a.evalFin n
  | .assign i b => (MatchExpr.bitTest n i b).evalFin n
  | .add p q => literalCountermodel n p ∪ literalCountermodel n q
  | .mul p q => literalCountermodel n p ∩ literalCountermodel n q
  | .star _ => Set.univ

private theorem literalCountermodel_sound {n : ℕ} {p q : MatchKAT}
    (h : MatchKATEquivLiteral n p q) :
    literalCountermodel n p = literalCountermodel n q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => simp [literalCountermodel, ih₁, ih₂]
  | mul_congr _ _ ih₁ ih₂ => simp [literalCountermodel, ih₁, ih₂]
  | star_congr _ _ => rfl
  | test_equiv h _ =>
    ext π
    simp [literalCountermodel, MatchExpr.mem_evalFin, MatchExprEquiv.sound h]
  | test_add _ _ _ _ => rfl
  | test_inter _ _ _ _ => rfl
  | add_comm _ _ => exact Set.union_comm _ _
  | add_assoc _ _ _ => exact Set.union_assoc _ _ _
  | add_bot _ =>
    simp [literalCountermodel, MatchKAT.bot]
  | add_idem _ => exact Set.union_self _
  | mul_assoc _ _ _ => exact Set.inter_assoc _ _ _
  | top_mul _ => simp [literalCountermodel, MatchKAT.top]
  | mul_top _ => simp [literalCountermodel, MatchKAT.top]
  | bot_mul _ =>
    simp [literalCountermodel, MatchKAT.bot]
  | mul_bot _ =>
    simp [literalCountermodel, MatchKAT.bot]
  | mul_add_distrib _ _ _ => exact Set.inter_union_distrib_left _ _ _
  | add_mul_distrib _ _ _ => exact Set.union_inter_distrib_right _ _ _
  | star_unfold_left _ => simp [literalCountermodel, MatchKAT.top]
  | star_unfold_right _ => simp [literalCountermodel, MatchKAT.top]
  | star_ind_left _ _ _ _ ih =>
    simp only [literalCountermodel] at ih ⊢
    rw [Set.univ_inter]
    ext π
    have hmem := congrFun (congrArg Set.Mem ih) π
    simp only [Set.mem_union] at hmem ⊢
    tauto
  | star_ind_right _ _ _ _ ih =>
    simp only [literalCountermodel] at ih ⊢
    rw [Set.inter_univ]
    ext π
    have hmem := congrFun (congrArg Set.Mem ih) π
    simp only [Set.mem_union] at hmem ⊢
    tauto
  | pa_mod_mod_comm _ _ _ _ _ => exact Set.inter_comm _ _
  | pa_mod_filter_comm _ _ _ _ _ => exact Set.inter_comm _ _
  | pa_mod_filter _ _ => exact Set.inter_self _
  | pa_filter_mod _ _ => exact Set.inter_self _

/-- Counterexample (`## Formalization Notes`): for any positive packet size `n > 0`,
`0 ← 0 · 0 ← 1` and `0 ← 1` are well-formed and have identical packet filtering semantics,
yet are NOT provably equal in the literal 4-axiom system `MatchKATEquivLiteral` of
Section 3.1 (`main.tex:380-385`, which omits `PA-MOD-MOD`). -/
theorem literal_incompleteness_counterexample {n : ℕ} (hn : 0 < n) :
    (MatchKAT.mul (.assign 0 false) (.assign 0 true)).WellFormed n ∧
    (MatchKAT.assign 0 true).WellFormed n ∧
    evalMatchKAT n (.mul (.assign 0 false) (.assign 0 true)) = evalMatchKAT n (.assign 0 true) ∧
    ¬ MatchKATEquivLiteral n (.mul (.assign 0 false) (.assign 0 true)) (.assign 0 true) := by
  refine ⟨⟨hn, hn⟩, hn, ?_, ?_⟩
  · exact MatchKATEquiv.sound (MatchKATEquiv.pa_mod_mod hn false true)
  · intro hlit
    have hmod := literalCountermodel_sound hlit
    have hmem : (fun _ : Fin n => true) ∈ literalCountermodel n (.assign 0 true) := by
      simp [literalCountermodel, MatchExpr.mem_evalFin_bitTest hn]
    rw [← hmod] at hmem
    simp [literalCountermodel, MatchExpr.mem_evalFin_bitTest hn] at hmem

end Papers.arxiv_2102_07374
