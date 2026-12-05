module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Chromý, Markus Sinnl, "On Solving the
   Minimum Common String Partition Problem by Decision Diagrams", arXiv:2110.05168,
   https://arxiv.org/abs/2110.05168. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2110_05168.DecisionDiagram
public import Papers.arxiv_2110_05168.MCSP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Model and Exact Decision Diagram for MCSP

This module formalizes Section 3.1 (``, `main.tex:163-200`) and Section 3.2
(``, `main.tex:201-227`) of Chromý and Sinnl (`arXiv:2110.05168`):

- Bitstring pair states `MCSPState n = BitString n × BitString n`, root state `(1^n, 1^n)`,
  terminal state `(0^n, 0^n)`, uncovered-block test `blockUncovered`, and transition clearing
  `clearBlock`.
- The Boolean minimization formulation `mcspBoolProblem` over variables indexed by `I_λ`
  (`Fin (blocks.length + 1)`) with non-overlap constraints `¬(x_i ∧ x_j)` and terminal covering
  decision `x_λ = 1`.
- The MCSP dynamic program `mcspDP` and exact decision diagram `mcspExactDD := mcspDP.toDD`.
- The partial-path bitstring coverage and weight invariants (`main.tex:182-184, 230`), showing
  that any partial path weight equals `|T| + onesCount bs₁ = |T| + onesCount bs₂`.
- **Theorem 1 (`main.tex:208-227`)**: exactness (`Sol(D) = Sol(P)`), exact bijection between
  Boolean MCSP solutions and `r`-`T` paths preserving weights, optimality equivalence
  `Opt(D) = Opt(P)`, and full soundness, completeness, and optimality equivalence with the
  substring-multiset MCSP formulation of §2.4.
-/

public section

namespace Papers.arxiv_2110_05168

open Cslib

/-! ## Bitstring Pair States and Transitions (§3.1, `main.tex:182-199`) -/

/-- A state `(bs¹, bs²)` of the MCSP dynamic program (`main.tex:182`), consisting of two bitstrings
of length `n` (`Cslib.BitString n`). Bit `true` (`1`) indicates an uncovered position and `false`
(`0`) indicates a position already covered by a selected block. -/
abbrev MCSPState (n : ℕ) : Type := BitString n × BitString n

/-- The all-ones bitstring `1^n` (`main.tex:153, 185`). -/
@[expose]
def allOnes (n : ℕ) : BitString n := fun _ ↦ true

/-- The all-zeros bitstring `0^n` (`main.tex:153, 185`). -/
@[expose]
def allZeros (n : ℕ) : BitString n := fun _ ↦ false

/-- The root state `(1^n, 1^n)` where no position is yet covered (`main.tex:185`). -/
@[expose]
def rootState (n : ℕ) : MCSPState n := (allOnes n, allOnes n)

lemma rootState_fst (n : ℕ) (p : Fin n) : (rootState n).1 p = true := by
  rfl

lemma rootState_snd (n : ℕ) (p : Fin n) : (rootState n).2 p = true := by
  rfl

/-- The terminal state `(0^n, 0^n)` where all positions are covered (`main.tex:185`). -/
@[expose]
def terminalState (n : ℕ) : MCSPState n := (allZeros n, allZeros n)

/-- Test whether all positions covered by block `b` in both `s₁` and `s₂` are currently uncovered
(`1`) in state `st` (`main.tex:191-192`). -/
@[expose]
def blockUncovered {n : ℕ} (st : MCSPState n) (b : BlockSpec) : Bool :=
  decide
    ((∀ p : Fin n, b.k₁ ≤ p.1 → p.1 < b.k₁ + b.len → st.1 p = true) ∧
     (∀ p : Fin n, b.k₂ ≤ p.1 → p.1 < b.k₂ + b.len → st.2 p = true))

lemma blockUncovered_eq_true_iff {n : ℕ} (st : MCSPState n) (b : BlockSpec) :
    blockUncovered st b = true ↔
      (∀ p : Fin n, b.k₁ ≤ p.1 → p.1 < b.k₁ + b.len → st.1 p = true) ∧
      (∀ p : Fin n, b.k₂ ≤ p.1 → p.1 < b.k₂ + b.len → st.2 p = true) := by
  simp [blockUncovered]

/-- Mark all positions of block `b` as covered (`0`) in both bitstrings (`main.tex:191`). -/
@[expose]
def clearBlock {n : ℕ} (st : MCSPState n) (b : BlockSpec) : MCSPState n :=
  (fun p ↦ if b.k₁ ≤ p.1 ∧ p.1 < b.k₁ + b.len then false else st.1 p,
   fun p ↦ if b.k₂ ≤ p.1 ∧ p.1 < b.k₂ + b.len then false else st.2 p)

lemma clearBlock_fst {n : ℕ} (st : MCSPState n) (b : BlockSpec) (p : Fin n) :
    (clearBlock st b).1 p = if b.k₁ ≤ p.1 ∧ p.1 < b.k₁ + b.len then false else st.1 p := by
  rfl

lemma clearBlock_snd {n : ℕ} (st : MCSPState n) (b : BlockSpec) (p : Fin n) :
    (clearBlock st b).2 p = if b.k₂ ≤ p.1 ∧ p.1 < b.k₂ + b.len then false else st.2 p := by
  rfl

/-- Number of `1`-bits (uncovered positions) in a bitstring `bs : BitString n`. -/
def onesCount {n : ℕ} (bs : BitString n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n ↦ bs p = true)).card

lemma onesCount_allOnes (n : ℕ) : onesCount (allOnes n) = n := by
  simp [onesCount, allOnes]

lemma onesCount_allZeros (n : ℕ) : onesCount (allZeros n) = 0 := by
  simp [onesCount, allZeros]

private lemma card_interval_fin {n k t : ℕ} (hkt : k + t ≤ n) :
    (Finset.univ.filter (fun p : Fin n ↦ k ≤ p.1 ∧ p.1 < k + t)).card = t := by
  have hbij : (Finset.univ.filter (fun p : Fin n ↦ k ≤ p.1 ∧ p.1 < k + t)).card =
      (Finset.univ : Finset (Fin t)).card := by
    refine Finset.card_bij (fun p hp ↦ ⟨p.1 - k, by
      have h := (Finset.mem_filter.mp hp).2
      omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hv : p₁.1 - k = p₂.1 - k := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨k + r.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Fin.ext (by simp)
  simpa using hbij

lemma onesCount_clearBlock_fst {n : ℕ} {st : MCSPState n} {b : BlockSpec}
    (hb : b.k₁ + b.len ≤ n) (hunc : blockUncovered st b = true) :
    onesCount (clearBlock st b).1 + b.len = onesCount st.1 := by
  have hall := (blockUncovered_eq_true_iff st b).mp hunc |>.1
  let I : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ b.k₁ ≤ p.1 ∧ p.1 < b.k₁ + b.len)
  let S : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ st.1 p = true)
  let S' : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ (clearBlock st b).1 p = true)
  have hsub : I ⊆ S := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p h.1 h.2⟩
  have hdisj : Disjoint S' I := by
    rw [Finset.disjoint_left]
    intro p hpS' hpI
    have h1 := (Finset.mem_filter.mp hpS').2
    have h2 := (Finset.mem_filter.mp hpI).2
    simp [clearBlock, h2] at h1
  have hunion : S' ∪ I = S := by
    ext p
    rw [Finset.mem_union]
    dsimp only [S', I, S]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, clearBlock]
    split_ifs with hp
    · exact ⟨fun _ ↦ hall p hp.1 hp.2, fun _ ↦ Or.inr hp⟩
    · exact ⟨fun h ↦ h.elim id (fun h' ↦ absurd h' hp), Or.inl⟩
  have hcard : S'.card + I.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hI : I.card = b.len := card_interval_fin hb
  simpa [onesCount, S', S, hI] using hcard

lemma onesCount_clearBlock_snd {n : ℕ} {st : MCSPState n} {b : BlockSpec}
    (hb : b.k₂ + b.len ≤ n) (hunc : blockUncovered st b = true) :
    onesCount (clearBlock st b).2 + b.len = onesCount st.2 := by
  have hall := (blockUncovered_eq_true_iff st b).mp hunc |>.2
  let I : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ b.k₂ ≤ p.1 ∧ p.1 < b.k₂ + b.len)
  let S : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ st.2 p = true)
  let S' : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ (clearBlock st b).2 p = true)
  have hsub : I ⊆ S := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall p h.1 h.2⟩
  have hdisj : Disjoint S' I := by
    rw [Finset.disjoint_left]
    intro p hpS' hpI
    have h1 := (Finset.mem_filter.mp hpS').2
    have h2 := (Finset.mem_filter.mp hpI).2
    simp [clearBlock, h2] at h1
  have hunion : S' ∪ I = S := by
    ext p
    rw [Finset.mem_union]
    dsimp only [S', I, S]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, clearBlock]
    split_ifs with hp
    · exact ⟨fun _ ↦ hall p hp.1 hp.2, fun _ ↦ Or.inr hp⟩
    · exact ⟨fun h ↦ h.elim id (fun h' ↦ absurd h' hp), Or.inl⟩
  have hcard : S'.card + I.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hI : I.card = b.len := card_interval_fin hb
  simpa [onesCount, S', S, hI] using hcard

/-! ## §3.1 Boolean Minimization Problem for MCSP (`main.tex:176-181`) -/

/-- The Boolean minimization formulation of MCSP over variables indexed by `I_λ`
(`Fin (blocks.length + 1)`), with non-overlap constraints `¬(x_i ∧ x_j)` for distinct overlapping
blocks `b_i, b_j` and final covering decision `x_λ = 1` (`main.tex:178-180, 195`). -/
def mcspBoolProblem (n : ℕ) (blocks : List BlockSpec) (W : Type*) [Ring W] :
    MinimizationProblem (blocks.length + 1) W where
  numConstraints := blocks.length * blocks.length + 1
  constraint c x :=
    if h0 : c.1 = 0 then
      x (Fin.last blocks.length) = true
    else
      let idx := c.1 - 1
      let i : Fin blocks.length := ⟨idx / blocks.length, by
        have hm : 0 < blocks.length := by
          by_contra hm0
          have heq0 : blocks.length = 0 := by omega
          have hlt1 : c.1 < 1 := by simpa [heq0] using c.2
          omega
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let j : Fin blocks.length := ⟨idx % blocks.length, by
        have hm : 0 < blocks.length := by
          by_contra hm0
          have heq0 : blocks.length = 0 := by omega
          have hlt1 : c.1 < 1 := by simpa [heq0] using c.2
          omega
        exact Nat.mod_lt idx hm⟩
      i ≠ j → BlocksOverlap blocks[i.1] blocks[j.1] →
        ¬ (x i.castSucc = true ∧ x j.castSucc = true)
  obj x :=
    (n : W) + ∑ i : Fin blocks.length,
      if x i.castSucc = true then (1 : W) - (blocks[i.1].len : W) else 0

/-- Exact characterization of `Sol(mcspBoolProblem n blocks W)`. -/
theorem mem_mcspBoolProblem_sol_iff {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    {x : BitString (blocks.length + 1)} :
    x ∈ (mcspBoolProblem n blocks W).sol ↔
      x (Fin.last blocks.length) = true ∧
      ∀ i j : Fin blocks.length, i ≠ j → BlocksOverlap blocks[i.1] blocks[j.1] →
        ¬ (x i.castSucc = true ∧ x j.castSucc = true) := by
  rw [MinimizationProblem.mem_sol_iff]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have h0 := hx ⟨0, Nat.zero_lt_succ _⟩
      simpa [mcspBoolProblem] using h0
    · intro i j hne hov
      have hc_lt : i.1 * blocks.length + j.1 + 1 < blocks.length * blocks.length + 1 := by
        have hi : i.1 + 1 ≤ blocks.length := i.2
        have hj : j.1 < blocks.length := j.2
        nlinarith
      have hc := hx ⟨i.1 * blocks.length + j.1 + 1, hc_lt⟩
      dsimp only [mcspBoolProblem] at hc
      have hpos : 0 < blocks.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hne0 : i.1 * blocks.length + j.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hne0, ↓reduceDIte] at hc
      have hdiv : (i.1 * blocks.length + j.1 + 1 - 1) / blocks.length = i.1 := by
        rw [Nat.add_sub_cancel, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (i.1 * blocks.length + j.1 + 1 - 1) % blocks.length = j.1 := by
        rw [Nat.add_sub_cancel, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have hi_eq : (⟨(i.1 * blocks.length + j.1 + 1 - 1) / blocks.length,
          Nat.div_lt_of_lt_mul (by omega)⟩ : Fin blocks.length) = i := Fin.ext hdiv
      have hj_eq : (⟨(i.1 * blocks.length + j.1 + 1 - 1) % blocks.length,
          Nat.mod_lt _ hpos⟩ : Fin blocks.length) = j := Fin.ext hmod
      rw [hi_eq, hj_eq] at hc
      simp only [hdiv, hmod] at hc
      exact hc hne hov
  · rintro ⟨hlast, hno⟩ c
    dsimp [mcspBoolProblem]
    split_ifs with h0
    · exact hlast
    · exact hno _ _

/-- The finite set `T(x) = {i ∈ I | x_i = 1}` of block indices selected by assignment `x`. -/
def chosenIndices {m : ℕ} (x : BitString (m + 1)) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦ x i.castSucc = true)

lemma mem_chosenIndices_iff {m : ℕ} {x : BitString (m + 1)} {i : Fin m} :
    i ∈ chosenIndices x ↔ x i.castSucc = true := by
  simp [chosenIndices]

/-- The list of blocks selected by assignment `x`. -/
def chosenBlocks (blocks : List BlockSpec) (x : BitString (blocks.length + 1)) : List BlockSpec :=
  ((List.finRange blocks.length).filter (fun i ↦ x i.castSucc)).map (fun i ↦ blocks[i.1])

/-- Closed-form objective formula `f(x) = n + |T| - ∑_{i ∈ T} t_i` (`main.tex:222`). -/
theorem mcspBoolProblem_obj_eq {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    (x : BitString (blocks.length + 1)) :
    (mcspBoolProblem n blocks W).obj x =
      (n : W) + ((chosenIndices x).card : W) -
        ∑ i ∈ chosenIndices x, (blocks[i.1].len : W) := by
  dsimp [mcspBoolProblem]
  rw [← Finset.sum_filter]
  change (n : W) + ∑ i ∈ chosenIndices x, ((1 : W) - (blocks[i.1].len : W)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, add_sub_assoc]

/-! ## §3.1–3.2 MCSP Dynamic Program and Exact Decision Diagram (`main.tex:182-207`) -/

/-- State type at stage `k ∈ {0, ..., m + 1}` of the MCSP dynamic program: a bitstring pair
`(bs¹, bs²)` constrained to `rootState n = (1^n, 1^n)` at `k = 0` and to
`terminalState n = (0^n, 0^n)` at `k = m + 1` (`main.tex:122, 185`). -/
@[ext]
structure MCSPStageState (n m : ℕ) (k : Fin (m + 2)) where
  /-- Underlying pair of bitstrings `(bs¹, bs²)`. -/
  bits : MCSPState n
  /-- At stage `0`, the only state is the root state `(1^n, 1^n)`. -/
  eq_root : k.1 = 0 → bits = rootState n
  /-- At stage `m + 1`, the only state is the terminal state `(0^n, 0^n)`. -/
  eq_term : k.1 = m + 1 → bits = terminalState n

/-- Projection from a stage state to its underlying bitstring pair `(bs¹, bs²)`. -/
@[expose]
def stageBits {n m : ℕ} {k : Fin (m + 2)} (u : MCSPStageState n m k) : MCSPState n :=
  u.bits

/-- Construct a stage state at stage `k` from a bitstring pair satisfying endpoint invariants. -/
@[expose]
def mkStageState {n m : ℕ} (k : Fin (m + 2)) (st : MCSPState n)
    (h0 : k.1 = 0 → st = rootState n) (hlast : k.1 = m + 1 → st = terminalState n) :
    MCSPStageState n m k :=
  ⟨st, h0, hlast⟩

@[simp]
lemma stageBits_mkStageState {n m : ℕ} (k : Fin (m + 2)) (st : MCSPState n)
    (h0 : k.1 = 0 → st = rootState n) (hlast : k.1 = m + 1 → st = terminalState n) :
    stageBits (mkStageState k st h0 hlast) = st := by
  rfl

lemma stageBits_injective {n m : ℕ} {k : Fin (m + 2)} :
    Function.Injective (@stageBits n m k) := by
  intro a b hab
  exact MCSPStageState.ext hab

/-- The MCSP dynamic program (`main.tex:182-200`) for string length `n` and block list `blocks`,
with transition costs in any ring `W` (e.g. `ℤ` or `ℝ`). -/
@[expose]
def mcspDP (n : ℕ) (blocks : List BlockSpec) (W : Type*) [Ring W] :
    DynamicProgram (blocks.length + 1) W where
  State := MCSPStageState n blocks.length
  root := mkStageState 0 (rootState n) (fun _ ↦ rfl) (by simp)
  root_unique u := MCSPStageState.ext (u.eq_root rfl)
  terminal := mkStageState (Fin.last (blocks.length + 1)) (terminalState n)
    (by simp) (fun _ ↦ rfl)
  terminal_unique u := MCSPStageState.ext (u.eq_term rfl)
  trans j u d :=
    if hj : j.1 < blocks.length then
      let b := blocks[j.1]
      if d = false then
        some (mkStageState j.succ (stageBits u) (by simp) (by
          rw [Fin.val_succ]; omega))
      else if blockUncovered (stageBits u) b then
        some (mkStageState j.succ (clearBlock (stageBits u) b) (by simp) (by
          rw [Fin.val_succ]; omega))
      else
        none
    else
      if d = true then
        some (mkStageState j.succ (terminalState n) (by simp) (fun _ ↦ rfl))
      else
        none
  trans_total j u := by
    dsimp only
    by_cases hj : j.1 < blocks.length
    · left
      simp [hj]
    · right
      simp [hj]
  cost j _ d :=
    if hj : j.1 < blocks.length then
      if d = true then (1 : W) - (blocks[j.1].len : W) else 0
    else
      0
  rootVal := (n : W)

/-- The exact decision diagram `D` for MCSP constructed from `mcspDP` (`main.tex:204-207`). -/
@[expose]
def mcspExactDD (n : ℕ) (blocks : List BlockSpec) (W : Type*) [Ring W] :
    DecisionDiagram (blocks.length + 1) W :=
  (mcspDP n blocks W).toDD

lemma mcspExactDD_root_bits (n : ℕ) (blocks : List BlockSpec) (W : Type*) [Ring W] :
    stageBits (mcspExactDD n blocks W).root = rootState n := by
  rfl

lemma mcspExactDD_terminal_bits (n : ℕ) (blocks : List BlockSpec) (W : Type*) [Ring W] :
    stageBits (mcspExactDD n blocks W).terminal = terminalState n := by
  rfl

lemma mkStageState_bits {n m : ℕ} (k : Fin (m + 2)) (bs : MCSPState n)
    (h0 : k.1 = 0 → bs = rootState n) (hT : k.1 = m + 1 → bs = terminalState n) :
    (mkStageState k bs h0 hT).bits = bs := by
  rfl

lemma mcspExactDD_rootWeight (n : ℕ) (blocks : List BlockSpec) (W : Type*) [Ring W] :
    (mcspExactDD n blocks W).rootWeight = (n : W) := by
  rw [mcspExactDD, DynamicProgram.toDD_rootWeight]
  rfl

lemma mcspExactDD_arcWeight_block_false {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    {j : Fin (blocks.length + 1)} (hj : j.1 < blocks.length)
    (u : (mcspExactDD n blocks W).Node j.castSucc) :
    (mcspExactDD n blocks W).arcWeight j u false = 0 := by
  refine (DynamicProgram.toDD_arcWeight (mcspDP n blocks W) j u false).trans ?_
  simp [mcspDP, hj]

lemma mcspExactDD_arcWeight_block_true {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    {j : Fin (blocks.length + 1)} (hj : j.1 < blocks.length)
    (u : (mcspExactDD n blocks W).Node j.castSucc) :
    (mcspExactDD n blocks W).arcWeight j u true = (1 : W) - (blocks[j.1].len : W) := by
  refine (DynamicProgram.toDD_arcWeight (mcspDP n blocks W) j u true).trans ?_
  simp [mcspDP, hj]

lemma mcspExactDD_arcWeight_last {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    (u : (mcspExactDD n blocks W).Node (Fin.last blocks.length).castSucc) (d : Bool) :
    (mcspExactDD n blocks W).arcWeight (Fin.last blocks.length) u d = 0 := by
  refine (DynamicProgram.toDD_arcWeight (mcspDP n blocks W) (Fin.last blocks.length) u d).trans ?_
  simp [mcspDP]

lemma mcspExactDD_arcTarget_block {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    {j : Fin (blocks.length + 1)} (hj : j.1 < blocks.length)
    (u : (mcspExactDD n blocks W).Node j.castSucc) (d : Bool) :
    (mcspExactDD n blocks W).arcTarget j u d =
      if d = false then
        some (mkStageState j.succ (stageBits u) (by simp) (by rw [Fin.val_succ]; omega))
      else if blockUncovered (stageBits u) blocks[j.1] then
        some (mkStageState j.succ (clearBlock (stageBits u) blocks[j.1]) (by simp)
          (by rw [Fin.val_succ]; omega))
      else none := by
  refine (DynamicProgram.toDD_arcTarget (mcspDP n blocks W) j u d).trans ?_
  simp only [mcspDP, hj, ↓reduceDIte]
  rfl

lemma mcspExactDD_arcTarget_last {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]
    (u : (mcspExactDD n blocks W).Node (Fin.last blocks.length).castSucc) (d : Bool) :
    (mcspExactDD n blocks W).arcTarget (Fin.last blocks.length) u d =
      if d = true then some (mcspExactDD n blocks W).terminal else none := by
  have hnot : ¬ (Fin.last blocks.length : Fin (blocks.length + 1)).1 < blocks.length := by simp
  refine (DynamicProgram.toDD_arcTarget (mcspDP n blocks W) (Fin.last blocks.length) u d).trans ?_
  rw [show (mcspExactDD n blocks W).terminal = (mcspDP n blocks W).terminal from
    DynamicProgram.toDD_terminal (mcspDP n blocks W)]
  simp only [mcspDP, hnot, ↓reduceDIte]
  split_ifs
  · congr 1
  · rfl

private lemma fin_lt_of_succ_le {m : ℕ} {j : Fin (m + 1)} (hk : j.succ.1 ≤ m) :
    j.1 < m ∧ j.castSucc.1 ≤ m := by
  rw [Fin.val_succ] at hk
  rw [Fin.val_castSucc]
  omega

/-! ## Partial-Path Bitstring and Weight Invariants (`main.tex:182-184, 230`) -/

section PartialPathInvariants

variable {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]

/-- Indices of blocks selected (`1`-arcs) along a partial path up to layer `k ≤ blocks.length`. -/
def partialChosen {k : Fin (blocks.length + 2)}
    {u : (mcspExactDD n blocks W).Node k}
    (p : (mcspExactDD n blocks W).PartialPath k u) : Finset (Fin blocks.length) :=
  Finset.univ.filter (fun i : Fin blocks.length ↦
    ∃ hi : i.castSucc.1 < k.1, p.decision i.castSucc hi = true)

private lemma mem_partialChosen_snoc {j : Fin (blocks.length + 1)}
    {u' : (mcspExactDD n blocks W).Node j.castSucc}
    {v : (mcspExactDD n blocks W).Node j.succ}
    (p : (mcspExactDD n blocks W).PartialPath j.castSucc u')
    (d : Bool) (harc : (mcspExactDD n blocks W).arcTarget j u' d = some v)
    (i : Fin blocks.length) :
    i ∈ partialChosen (p.snoc d harc) ↔ i ∈ partialChosen p ∨ (i.1 = j.1 ∧ d = true) := by
  simp only [partialChosen, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
    Fin.val_succ]
  constructor
  · rintro ⟨hi, hdec⟩
    by_cases hlt : i.1 < j.1
    · left
      exact ⟨hlt, by rwa [DecisionDiagram.PartialPath.decision_snoc_lt p d harc hlt] at hdec⟩
    · right
      have hij : i.1 = j.1 := by omega
      refine ⟨hij, ?_⟩
      rwa [DecisionDiagram.PartialPath.decision_snoc_eq p d harc hi hlt] at hdec
  · rintro (⟨hlt, hdec⟩ | ⟨hij, rfl⟩)
    · refine ⟨by omega, ?_⟩
      rwa [DecisionDiagram.PartialPath.decision_snoc_lt p d harc hlt]
    · have hi : i.castSucc.1 < j.succ.1 := by rw [Fin.val_castSucc, Fin.val_succ]; omega
      have hnot : ¬ i.castSucc.1 < j.1 := by rw [Fin.val_castSucc]; omega
      refine ⟨by omega, ?_⟩
      exact DecisionDiagram.PartialPath.decision_snoc_eq p true harc hi hnot

/-- Bitstring coverage invariant (`main.tex:183`): along any partial path `p` ending at layer
`k ≤ blocks.length`, `bs¹[pos] = 0` iff position `pos` is covered by a selected block `b_i` with
`i < k`, and `bs²[pos] = 0` iff position `pos` is covered in `s₂` by a selected block `b_i`. -/
theorem mcspExactDD_partialPath_bits_invariant
    {k : Fin (blocks.length + 2)} {u : (mcspExactDD n blocks W).Node k}
    (p : (mcspExactDD n blocks W).PartialPath k u) (hk : k.1 ≤ blocks.length) :
    (∀ pos : Fin n, (stageBits u).1 pos = false ↔
      ∃ i ∈ partialChosen p,
        blocks[i.1].k₁ ≤ pos.1 ∧ pos.1 < blocks[i.1].k₁ + blocks[i.1].len) ∧
    (∀ pos : Fin n, (stageBits u).2 pos = false ↔
      ∃ i ∈ partialChosen p,
        blocks[i.1].k₂ ≤ pos.1 ∧ pos.1 < blocks[i.1].k₂ + blocks[i.1].len) := by
  induction p with
  | nil =>
    constructor <;> intro pos <;> simp [mcspExactDD_root_bits, rootState, allOnes, partialChosen]
  | @snoc j u' v p d harc ih =>
    obtain ⟨hj, hk'⟩ := fin_lt_of_succ_le hk
    obtain ⟨ih1, ih2⟩ := ih hk'
    have hchosen := mem_partialChosen_snoc p d harc
    rw [mcspExactDD_arcTarget_block hj] at harc
    cases d with
    | false =>
      simp only [↓reduceIte] at harc
      have hvbits : stageBits v = stageBits u' := by
        have hv := Option.some.inj harc
        rw [← hv, stageBits_mkStageState]
      rw [hvbits]
      constructor
      · intro pos
        rw [ih1 pos]
        constructor
        · rintro ⟨i, hi, hrange⟩
          exact ⟨i, (hchosen i).mpr (Or.inl hi), hrange⟩
        · rintro ⟨i, hi, hrange⟩
          rcases (hchosen i).mp hi with hi' | ⟨_, hfalse⟩
          · exact ⟨i, hi', hrange⟩
          · exact absurd hfalse Bool.false_ne_true
      · intro pos
        rw [ih2 pos]
        constructor
        · rintro ⟨i, hi, hrange⟩
          exact ⟨i, (hchosen i).mpr (Or.inl hi), hrange⟩
        · rintro ⟨i, hi, hrange⟩
          rcases (hchosen i).mp hi with hi' | ⟨_, hfalse⟩
          · exact ⟨i, hi', hrange⟩
          · exact absurd hfalse Bool.false_ne_true
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte] at harc
      split_ifs at harc with hunc
      have hvbits : stageBits v = clearBlock (stageBits u') blocks[j.1] := by
        have hv := Option.some.inj harc
        rw [← hv, stageBits_mkStageState]
      rw [hvbits]
      constructor
      · intro pos
        simp only [clearBlock]
        split_ifs with hrange
        · simp only [true_iff]
          exact ⟨⟨j.1, hj⟩, (hchosen ⟨j.1, hj⟩).mpr (Or.inr ⟨rfl, rfl⟩), hrange⟩
        · rw [ih1 pos]
          constructor
          · rintro ⟨i, hi, hr⟩
            exact ⟨i, (hchosen i).mpr (Or.inl hi), hr⟩
          · rintro ⟨i, hi, hr⟩
            rcases (hchosen i).mp hi with hi' | ⟨hij, _⟩
            · exact ⟨i, hi', hr⟩
            · simp only [hij] at hr
              exact absurd hr hrange
      · intro pos
        simp only [clearBlock]
        split_ifs with hrange
        · simp only [true_iff]
          exact ⟨⟨j.1, hj⟩, (hchosen ⟨j.1, hj⟩).mpr (Or.inr ⟨rfl, rfl⟩), hrange⟩
        · rw [ih2 pos]
          constructor
          · rintro ⟨i, hi, hr⟩
            exact ⟨i, (hchosen i).mpr (Or.inl hi), hr⟩
          · rintro ⟨i, hi, hr⟩
            rcases (hchosen i).mp hi with hi' | ⟨hij, _⟩
            · exact ⟨i, hi', hr⟩
            · simp only [hij] at hr
              exact absurd hr hrange

/-- Along any partial path `p` up to layer `k ≤ blocks.length`, all selected blocks are pairwise
non-overlapping (`main.tex:214-222`). -/
theorem mcspExactDD_partialPath_nonOverlapping
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n)
    {k : Fin (blocks.length + 2)} {u : (mcspExactDD n blocks W).Node k}
    (p : (mcspExactDD n blocks W).PartialPath k u) (hk : k.1 ≤ blocks.length) :
    ∀ i₁ ∈ partialChosen p, ∀ i₂ ∈ partialChosen p,
      i₁ ≠ i₂ → ¬ BlocksOverlap blocks[i₁.1] blocks[i₂.1] := by
  induction p with
  | nil =>
    intro i₁ hi₁
    simp [partialChosen] at hi₁
  | @snoc j u' v p d harc ih =>
    obtain ⟨hj, hk'⟩ := fin_lt_of_succ_le hk
    have hih := ih hk'
    have hbits := mcspExactDD_partialPath_bits_invariant p hk'
    have hchosen := mem_partialChosen_snoc p d harc
    rw [mcspExactDD_arcTarget_block hj] at harc
    intro i₁ hi₁ i₂ hi₂ hne hov
    rcases (hchosen i₁).mp hi₁ with h1p | ⟨h1j, rfl⟩
    · rcases (hchosen i₂).mp hi₂ with h2p | ⟨h2j, rfl⟩
      · exact hih i₁ h1p i₂ h2p hne hov
      · simp only [Bool.true_eq_false, ↓reduceIte] at harc
        split_ifs at harc with hunc
        have hunc' := (blockUncovered_eq_true_iff (stageBits u') blocks[j.1]).mp hunc
        have hb1 := hbounds blocks[i₁.1] (List.getElem_mem i₁.2)
        have hb2 := hbounds blocks[i₂.1] (List.getElem_mem i₂.2)
        rcases (blocksOverlap_iff_exists_pos hb1.1 hb2.1).mp hov with
          ⟨pos, hr1, hr2⟩ | ⟨pos, hr1, hr2⟩
        · have hposlt : pos < n := by omega
          have hfalse : (stageBits u').1 ⟨pos, hposlt⟩ = false :=
            (hbits.1 ⟨pos, hposlt⟩).mpr ⟨i₁, h1p, hr1⟩
          have htrue : (stageBits u').1 ⟨pos, hposlt⟩ = true := by
            apply hunc'.1 ⟨pos, hposlt⟩
            · simpa [h2j] using hr2.1
            · simpa [h2j] using hr2.2
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue
        · have hposlt : pos < n := by omega
          have hfalse : (stageBits u').2 ⟨pos, hposlt⟩ = false :=
            (hbits.2 ⟨pos, hposlt⟩).mpr ⟨i₁, h1p, hr1⟩
          have htrue : (stageBits u').2 ⟨pos, hposlt⟩ = true := by
            apply hunc'.2 ⟨pos, hposlt⟩
            · simpa [h2j] using hr2.1
            · simpa [h2j] using hr2.2
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue
    · rcases (hchosen i₂).mp hi₂ with h2p | ⟨h2j, _⟩
      · simp only [Bool.true_eq_false, ↓reduceIte] at harc
        split_ifs at harc with hunc
        have hunc' := (blockUncovered_eq_true_iff (stageBits u') blocks[j.1]).mp hunc
        have hb1 := hbounds blocks[i₁.1] (List.getElem_mem i₁.2)
        have hb2 := hbounds blocks[i₂.1] (List.getElem_mem i₂.2)
        rcases (blocksOverlap_iff_exists_pos hb1.1 hb2.1).mp hov with
          ⟨pos, hr1, hr2⟩ | ⟨pos, hr1, hr2⟩
        · have hposlt : pos < n := by omega
          have hfalse : (stageBits u').1 ⟨pos, hposlt⟩ = false :=
            (hbits.1 ⟨pos, hposlt⟩).mpr ⟨i₂, h2p, hr2⟩
          have htrue : (stageBits u').1 ⟨pos, hposlt⟩ = true := by
            apply hunc'.1 ⟨pos, hposlt⟩
            · simpa [h1j] using hr1.1
            · simpa [h1j] using hr1.2
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue
        · have hposlt : pos < n := by omega
          have hfalse : (stageBits u').2 ⟨pos, hposlt⟩ = false :=
            (hbits.2 ⟨pos, hposlt⟩).mpr ⟨i₂, h2p, hr2⟩
          have htrue : (stageBits u').2 ⟨pos, hposlt⟩ = true := by
            apply hunc'.2 ⟨pos, hposlt⟩
            · simpa [h1j] using hr1.1
            · simpa [h1j] using hr1.2
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue
      · exact absurd (Fin.ext (h1j.trans h2j.symm)) hne

/-- Partial-path bit count and weight invariant (`main.tex:230`): at any layer `k ≤ blocks.length`,
`bs¹` and `bs²` have the same number of `1`-bits `n - ∑_{i ∈ T} t_i`, and the partial path weight
equals `|T| + onesCount bs¹ = |T| + onesCount bs²`. -/
theorem mcspExactDD_partialPath_weight_and_ones
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n)
    {k : Fin (blocks.length + 2)} {u : (mcspExactDD n blocks W).Node k}
    (p : (mcspExactDD n blocks W).PartialPath k u) (hk : k.1 ≤ blocks.length) :
    onesCount (stageBits u).1 + ∑ i ∈ partialChosen p, blocks[i.1].len = n ∧
    onesCount (stageBits u).2 = onesCount (stageBits u).1 ∧
    p.weight = ((partialChosen p).card : W) + (onesCount (stageBits u).1 : W) := by
  induction p with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · simp [mcspExactDD_root_bits, rootState, onesCount_allOnes, partialChosen]
    · simp [mcspExactDD_root_bits, rootState]
    · rw [DecisionDiagram.PartialPath.weight_nil, mcspExactDD_rootWeight, mcspExactDD_root_bits]
      simp [rootState, onesCount_allOnes, partialChosen]
  | @snoc j u' v p d harc ih =>
    obtain ⟨hj, hk'⟩ := fin_lt_of_succ_le hk
    obtain ⟨ihSum, ihEq, ihW⟩ := ih hk'
    have hj_not_mem : (⟨j.1, hj⟩ : Fin blocks.length) ∉ partialChosen p := by
      simp [partialChosen]
    have hchosen_eq :
        partialChosen (p.snoc d harc) =
          if d = true then insert ⟨j.1, hj⟩ (partialChosen p) else partialChosen p := by
      ext i
      rw [mem_partialChosen_snoc]
      cases d with
      | false =>
        simp
      | true =>
        simp only [↓reduceIte, Finset.mem_insert, and_true, or_comm]
        constructor
        · rintro (hij | hip)
          · left; exact Fin.ext hij
          · right; exact hip
        · rintro (rfl | hip)
          · left; rfl
          · right; exact hip
    rw [mcspExactDD_arcTarget_block hj] at harc
    cases d with
    | false =>
      simp only [↓reduceIte] at harc
      have hvbits : stageBits v = stageBits u' := by
        have hv := Option.some.inj harc
        rw [← hv, stageBits_mkStageState]
      simp only [Bool.false_eq_true, ↓reduceIte] at hchosen_eq
      rw [hvbits, hchosen_eq]
      refine ⟨ihSum, ihEq, ?_⟩
      rw [DecisionDiagram.PartialPath.weight_snoc, ihW, mcspExactDD_arcWeight_block_false hj,
        add_zero]
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte] at harc
      split_ifs at harc with hunc
      have hvbits : stageBits v = clearBlock (stageBits u') blocks[j.1] := by
        have hv := Option.some.inj harc
        rw [← hv, stageBits_mkStageState]
      simp only [↓reduceIte] at hchosen_eq
      have hbj := hbounds blocks[j.1] (List.getElem_mem hj)
      have h1 := onesCount_clearBlock_fst hbj.2.1 hunc
      have h2 := onesCount_clearBlock_snd hbj.2.2 hunc
      rw [hvbits, hchosen_eq, Finset.sum_insert hj_not_mem, Finset.card_insert_of_notMem hj_not_mem]
      dsimp only
      refine ⟨by omega, by omega, ?_⟩
      rw [DecisionDiagram.PartialPath.weight_snoc, ihW, mcspExactDD_arcWeight_block_true hj]
      have hones_cast : (onesCount (stageBits u').1 : W) =
          (onesCount (clearBlock (stageBits u') blocks[j.1]).1 : W) + (blocks[j.1].len : W) := by
        have hW := congrArg (Nat.cast (R := W)) h1.symm
        simpa [Nat.cast_add] using hW
      rw [hones_cast, Nat.cast_add, Nat.cast_one]
      abel

end PartialPathInvariants

/-! ## Theorem 1: Exactness and Optimality of the Exact DD for MCSP (`main.tex:208-227`) -/

section ExactnessTheorem

variable {n : ℕ} {blocks : List BlockSpec} {W : Type*} [Ring W]

/-- Construct the unique `r`-`T` path in `mcspExactDD` corresponding to any feasible Boolean
solution `x ∈ Sol(mcspBoolProblem n blocks W)` (`main.tex:224`). -/
private def buildPartialPathOfSol
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n)
    {x : BitString (blocks.length + 1)}
    (hx : x ∈ (mcspBoolProblem n blocks W).sol) :
    (k : Fin (blocks.length + 1)) →
      Σ u : (mcspExactDD n blocks W).Node k.castSucc,
        { p : (mcspExactDD n blocks W).PartialPath k.castSucc u //
          ∀ (i : Fin blocks.length) (hi : i.castSucc.1 < k.castSucc.1),
            p.decision i.castSucc hi = x i.castSucc } :=
  Fin.induction
    ⟨(mcspExactDD n blocks W).root, ⟨DecisionDiagram.PartialPath.nil,
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
    (fun j ⟨u, ⟨p, hpdec⟩⟩ ↦ by
      have hsol := mem_mcspBoolProblem_sol_iff.mp hx
      have hbits := mcspExactDD_partialPath_bits_invariant p (Nat.le_of_lt j.2)
      cases hxj : x j.castSucc with
      | false =>
        let v := mkStageState j.castSucc.succ (stageBits u) (by simp)
          (by have := j.2; rw [Fin.val_succ, Fin.val_castSucc]; omega)
        have harc : (mcspExactDD n blocks W).arcTarget j.castSucc u false = some v := by
          rw [mcspExactDD_arcTarget_block (by rw [Fin.val_castSucc]; exact j.2)]
          rfl
        refine ⟨v, ⟨DecisionDiagram.PartialPath.snoc p false harc, ?_⟩⟩
        intro i hi
        by_cases hlt : i.1 < j.1
        · have hlt' : i.castSucc.1 < j.castSucc.1 := hlt
          rw [DecisionDiagram.PartialPath.decision_snoc_lt p false harc hlt']
          exact hpdec i hlt'
        · have hij : i = j := Fin.ext (by
            have h1 : i.1 < j.1 + 1 := by simpa [Fin.val_castSucc, Fin.val_succ] using hi
            omega)
          subst hij
          have hnot : ¬ i.castSucc.1 < i.castSucc.1 := Nat.lt_irrefl _
          rw [DecisionDiagram.PartialPath.decision_snoc_eq p false harc hi hnot]
          exact hxj.symm
      | true =>
        have hunc : blockUncovered (stageBits u) blocks[j.1] = true := by
          rw [blockUncovered_eq_true_iff]
          constructor
          · intro pos hlo hhi
            by_contra hne
            have hfalse : (stageBits u).1 pos = false := Bool.eq_false_iff.mpr hne
            obtain ⟨i, hi_mem, hi_range⟩ := (hbits.1 pos).mp hfalse
            simp only [partialChosen, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
            rcases hi_mem with ⟨hi_lt, hi_dec⟩
            have hxi : x i.castSucc = true := by rw [← hpdec i hi_lt]; exact hi_dec
            have hine : i ≠ j := by
              intro heq; subst heq; exact Nat.lt_irrefl _ hi_lt
            have hbi := hbounds blocks[i.1] (List.getElem_mem i.2)
            have hbj := hbounds blocks[j.1] (List.getElem_mem j.2)
            have hov : BlocksOverlap blocks[i.1] blocks[j.1] :=
              (blocksOverlap_iff_exists_pos hbi.1 hbj.1).mpr
                (Or.inl ⟨pos.1, hi_range, hlo, hhi⟩)
            exact hsol.2 i j hine hov ⟨hxi, hxj⟩
          · intro pos hlo hhi
            by_contra hne
            have hfalse : (stageBits u).2 pos = false := Bool.eq_false_iff.mpr hne
            obtain ⟨i, hi_mem, hi_range⟩ := (hbits.2 pos).mp hfalse
            simp only [partialChosen, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
            rcases hi_mem with ⟨hi_lt, hi_dec⟩
            have hxi : x i.castSucc = true := by rw [← hpdec i hi_lt]; exact hi_dec
            have hine : i ≠ j := by
              intro heq; subst heq; exact Nat.lt_irrefl _ hi_lt
            have hbi := hbounds blocks[i.1] (List.getElem_mem i.2)
            have hbj := hbounds blocks[j.1] (List.getElem_mem j.2)
            have hov : BlocksOverlap blocks[i.1] blocks[j.1] :=
              (blocksOverlap_iff_exists_pos hbi.1 hbj.1).mpr
                (Or.inr ⟨pos.1, hi_range, hlo, hhi⟩)
            exact hsol.2 i j hine hov ⟨hxi, hxj⟩
        let v := mkStageState j.castSucc.succ (clearBlock (stageBits u) blocks[j.1])
          (by simp) (by have := j.2; rw [Fin.val_succ, Fin.val_castSucc]; omega)
        have harc : (mcspExactDD n blocks W).arcTarget j.castSucc u true = some v := by
          rw [mcspExactDD_arcTarget_block (by rw [Fin.val_castSucc]; exact j.2)]
          simp only [Bool.true_eq_false, ↓reduceIte, Fin.val_castSucc, hunc]
          rfl
        refine ⟨v, ⟨DecisionDiagram.PartialPath.snoc p true harc, ?_⟩⟩
        intro i hi
        by_cases hlt : i.1 < j.1
        · have hlt' : i.castSucc.1 < j.castSucc.1 := hlt
          rw [DecisionDiagram.PartialPath.decision_snoc_lt p true harc hlt']
          exact hpdec i hlt'
        · have hij : i = j := Fin.ext (by
            have h1 : i.1 < j.1 + 1 := by simpa [Fin.val_castSucc, Fin.val_succ] using hi
            omega)
          subst hij
          have hnot : ¬ i.castSucc.1 < i.castSucc.1 := Nat.lt_irrefl _
          rw [DecisionDiagram.PartialPath.decision_snoc_eq p true harc hi hnot]
          exact hxj.symm)

/-- Validity of the MCSP dynamic programming formulation `mcspDP` for `mcspBoolProblem`
(`main.tex:137, 182-200`). -/
theorem mcspDP_isValidFor
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n) :
    (mcspDP n blocks W).IsValidFor (mcspBoolProblem n blocks W) := by
  rw [DynamicProgram.isValidFor_iff]
  constructor
  · intro x
    constructor
    · intro hx
      rw [← DynamicProgram.toDD_sol, DecisionDiagram.mem_sol_iff]
      have hsol := mem_mcspBoolProblem_sol_iff.mp hx
      obtain ⟨u, ⟨p, hpdec⟩⟩ := buildPartialPathOfSol (W := W) hbounds hx (Fin.last blocks.length)
      have harc : (mcspExactDD n blocks W).arcTarget (Fin.last blocks.length) u true =
          some (mcspExactDD n blocks W).terminal := by
        rw [mcspExactDD_arcTarget_last]
        rfl
      let pfull := DecisionDiagram.PartialPath.snoc p true harc
      refine ⟨DecisionDiagram.Path.ofPartialPath pfull, ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change (DecisionDiagram.Path.ofPartialPath pfull).assignment (Fin.last blocks.length) =
          x (Fin.last blocks.length)
        rw [DecisionDiagram.Path.ofPartialPath_assignment]
        exact (DecisionDiagram.PartialPath.decision_snoc_self p true harc).trans hsol.1.symm
      · intro j
        have hjlt : j.castSucc.1 < (Fin.last blocks.length).1 := j.2
        change (DecisionDiagram.Path.ofPartialPath pfull).assignment j.castSucc = x j.castSucc
        rw [DecisionDiagram.Path.ofPartialPath_assignment]
        dsimp only [pfull]
        rw [DecisionDiagram.PartialPath.decision_snoc_lt p true harc hjlt]
        exact hpdec j hjlt
    · intro hx
      rw [← DynamicProgram.toDD_sol] at hx
      change x ∈ (mcspExactDD n blocks W).sol at hx
      rw [DecisionDiagram.mem_sol_iff] at hx
      obtain ⟨p, rfl⟩ := hx
      rw [mem_mcspBoolProblem_sol_iff]
      constructor
      · have hlast := p.step (Fin.last blocks.length)
        rw [mcspExactDD_arcTarget_last] at hlast
        cases h : p.assignment (Fin.last blocks.length) with
        | true => rfl
        | false => simp [h] at hlast
      · intro i j hne hov ⟨hxi, hxj⟩
        let pref := p.toPartialPathPrefix (Fin.last blocks.length).castSucc
        have hno := mcspExactDD_partialPath_nonOverlapping hbounds pref (by simp)
        have hdec : ∀ (r : Fin blocks.length)
            (hr : r.castSucc.1 < (Fin.last blocks.length).castSucc.1),
            pref.decision r.castSucc hr = p.assignment r.castSucc := by
          intro r hr
          have hgen : ∀ (k : Fin (blocks.length + 2)) (m : Fin (blocks.length + 1))
              (hm : m.1 < k.1), (p.toPartialPathPrefix k).decision m hm = p.assignment m := by
            intro k
            refine Fin.induction ?_ ?_ k
            · intro _ hm; exact absurd hm (Nat.not_lt_zero _)
            · intro s ih m hm
              rw [DecisionDiagram.Path.toPartialPathPrefix_succ]
              by_cases hlt : m.1 < s.1
              · rw [DecisionDiagram.PartialPath.decision_snoc_lt _ _ _ hlt]
                exact ih m hlt
              · have hms : m = s := Fin.ext (by
                  have h1 : m.1 < s.1 + 1 := by simpa [Fin.val_succ] using hm
                  omega)
                subst hms
                exact DecisionDiagram.PartialPath.decision_snoc_self _ _ _
          exact hgen _ r.castSucc hr
        have hi_lt : i.castSucc.1 < (Fin.last blocks.length).castSucc.1 := i.2
        have hj_lt : j.castSucc.1 < (Fin.last blocks.length).castSucc.1 := j.2
        have hi_mem : i ∈ partialChosen pref := by
          simp only [partialChosen, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hi_lt, by rw [hdec i hi_lt, hxi]⟩
        have hj_mem : j ∈ partialChosen pref := by
          simp only [partialChosen, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj_lt, by rw [hdec j hj_lt, hxj]⟩
        exact hno i hi_mem j hj_mem hne hov
  · intro x s _
    rw [DynamicProgram.evalTrajectory_eq]
    dsimp [mcspDP, mcspBoolProblem]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.2]

/-- **Theorem 1 (Boolean exactness, `main.tex:208-210`)**: `mcspExactDD` is an exact
weight-preserving decision diagram for `mcspBoolProblem`. -/
theorem mcspExactDD_isExactWeightedFor
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n) :
    (mcspExactDD n blocks W).IsExactWeightedFor (mcspBoolProblem n blocks W) :=
  DynamicProgram.toDD_isExactWeightedFor (mcspDP_isValidFor hbounds)

/-- **Theorem 1 (`Sol(D) = Sol(MCSP)`, `main.tex:208-210`)**: `mcspExactDD` is an exact decision
diagram for the Boolean MCSP formulation. -/
theorem mcspExactDD_exact
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n) :
    (mcspExactDD n blocks W).IsExactFor (mcspBoolProblem n blocks W) :=
  (mcspExactDD_isExactWeightedFor hbounds).isExactFor

/-- **Theorem 1 (`Opt(D) = Opt(MCSP)`, `main.tex:208-210`)**: the optimal assignment sets of
`mcspExactDD` and `mcspBoolProblem` coincide. -/
theorem mcspExactDD_opt_eq [LE W]
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n) :
    (mcspExactDD n blocks W).opt = (mcspBoolProblem n blocks W).opt :=
  (mcspExactDD_isExactWeightedFor hbounds).opt_eq

/-- Weight formula for every `r`-`T` path in `mcspExactDD` (`main.tex:222`):
`h(p) = n + |T| - ∑_{i ∈ T} t_i`. -/
theorem mcspExactDD_path_weight_eq
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n)
    (p : (mcspExactDD n blocks W).Path) :
    p.weight = (n : W) + ((chosenIndices p.assignment).card : W) -
      ∑ i ∈ chosenIndices p.assignment, (blocks[i.1].len : W) := by
  rw [(mcspExactDD_isExactWeightedFor hbounds).path_weight_eq p, mcspBoolProblem_obj_eq]

/-- **Theorem 1 (bijection, `main.tex:212`)**: explicit weight-preserving equivalence between
`r`-`T` paths in `mcspExactDD` and feasible solutions of `mcspBoolProblem`. -/
noncomputable def mcspExactDD_path_equiv_sol
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n) :
    (mcspExactDD n blocks W).Path ≃ {x // x ∈ (mcspBoolProblem n blocks W).sol} where
  toFun p := ⟨p.assignment, by
    rw [← (mcspExactDD_isExactWeightedFor (W := W) hbounds).sol_eq, DecisionDiagram.mem_sol_iff]
    exact ⟨p, rfl⟩⟩
  invFun x := by
    have hx : x.1 ∈ (mcspExactDD n blocks W).sol := by
      rw [(mcspExactDD_isExactWeightedFor (W := W) hbounds).sol_eq]
      exact x.2
    exact Classical.choose ((DecisionDiagram.mem_sol_iff _).mp hx)
  left_inv p := by
    apply DecisionDiagram.Path.ext_assignment
    have hx : p.assignment ∈ (mcspExactDD n blocks W).sol :=
      (DecisionDiagram.mem_sol_iff _).mpr ⟨p, rfl⟩
    exact Classical.choose_spec ((DecisionDiagram.mem_sol_iff _).mp hx)
  right_inv x := by
    apply Subtype.ext
    have hx : x.1 ∈ (mcspExactDD n blocks W).sol := by
      rw [(mcspExactDD_isExactWeightedFor (W := W) hbounds).sol_eq]
      exact x.2
    exact Classical.choose_spec ((DecisionDiagram.mem_sol_iff _).mp hx)

lemma mcspExactDD_path_equiv_sol_apply
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n)
    (p : (mcspExactDD n blocks W).Path) :
    (mcspExactDD_path_equiv_sol (W := W) hbounds p).1 = p.assignment := by
  rfl

lemma mcspExactDD_path_equiv_sol_symm_assignment
    (hbounds : ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ n ∧ b.k₂ + b.len ≤ n)
    (x : {x // x ∈ (mcspBoolProblem n blocks W).sol}) :
    ((mcspExactDD_path_equiv_sol (W := W) hbounds).symm x).assignment = x.1 := by
  have h := congrArg Subtype.val ((mcspExactDD_path_equiv_sol (W := W) hbounds).apply_symm_apply x)
  rw [mcspExactDD_path_equiv_sol_apply] at h
  exact h

/-! ## Direct Equivalence with Substring-Multiset MCSP (§2.4 ↔ §3.2) -/

section SubstringBridge

variable {α : Type*} {s₁ s₂ : List α}

private lemma chosenBlocks_length (blocks : List BlockSpec) (x : BitString (blocks.length + 1)) :
    (chosenBlocks blocks x).length = (chosenIndices x).card := by
  unfold chosenBlocks chosenIndices
  rw [List.length_map]
  have hperm : (Finset.univ.filter (fun i : Fin blocks.length ↦ x i.castSucc = true)).toList.Perm
      ((List.finRange blocks.length).filter (fun i ↦ x i.castSucc)) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((List.nodup_finRange blocks.length).filter _)]
    intro i
    simp
  rw [← hperm.length_eq, Finset.length_toList]

private lemma chosenBlocks_len_sum (blocks : List BlockSpec) (x : BitString (blocks.length + 1)) :
    ((chosenBlocks blocks x).map BlockSpec.len).sum =
      ∑ i ∈ chosenIndices x, blocks[i.1].len := by
  unfold chosenBlocks chosenIndices
  rw [List.map_map]
  have hperm : (Finset.univ.filter (fun i : Fin blocks.length ↦ x i.castSucc = true)).toList.Perm
      ((List.finRange blocks.length).filter (fun i ↦ x i.castSucc)) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((List.nodup_finRange blocks.length).filter _)]
    intro i
    simp
  rw [← Finset.sum_map_toList]
  exact (hperm.symm.map (fun i : Fin blocks.length ↦ blocks[i.1].len)).sum_eq

/-- **Theorem 1 (soundness into §2.4 MCSP, `main.tex:214-222`)**: every `r`-`T` path `p` in
`mcspExactDD` yields a valid `CommonStringPartition s₁ s₂` of size `p.weight`. -/
theorem mcspExactDD_path_to_partition {blocks : List BlockSpec}
    (hrel : StringsRelated s₁ s₂)
    (hvalid : ∀ b ∈ blocks, IsValidBlock s₁ s₂ b)
    (p : (mcspExactDD s₁.length blocks W).Path) :
    ∃ P : CommonStringPartition s₁ s₂, (P.size : W) = p.weight := by
  have hbounds :
      ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ s₁.length ∧ b.k₂ + b.len ≤ s₁.length := by
    intro b hb
    have hv := hvalid b hb
    exact ⟨hv.1, hv.2.1, hrel.length_eq ▸ hv.2.2.1⟩
  have hsol : p.assignment ∈ (mcspBoolProblem s₁.length blocks W).sol := by
    rw [← (mcspExactDD_isExactWeightedFor (W := W) hbounds).sol_eq, DecisionDiagram.mem_sol_iff]
    exact ⟨p, rfl⟩
  have hno := (mem_mcspBoolProblem_sol_iff.mp hsol).2
  let L := chosenBlocks blocks p.assignment
  have hLvalid : ∀ b ∈ L, IsValidBlock s₁ s₂ b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    exact hvalid _ (List.getElem_mem i.2)
  have hLdisj : L.Pairwise (fun b₁ b₂ ↦ ¬ BlocksOverlap b₁ b₂) := by
    refine List.pairwise_map.mpr ?_
    have hnd : ((List.finRange blocks.length).filter (fun i ↦ p.assignment i.castSucc)).Pairwise
        (· ≠ ·) := (List.nodup_finRange blocks.length).filter _
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro i j hi hj hne
    have hxi : p.assignment i.castSucc = true := (List.mem_filter.mp hi).2
    have hxj : p.assignment j.castSucc = true := (List.mem_filter.mp hj).2
    intro hov
    exact hno i j hne hov ⟨hxi, hxj⟩
  obtain ⟨P, hPsize, _⟩ := commonStringPartitionOfBlocks_exists hrel L hLvalid hLdisj
  refine ⟨P, ?_⟩
  rw [mcspExactDD_path_weight_eq hbounds p]
  have hcast : (P.size : W) + (∑ i ∈ chosenIndices p.assignment, (blocks[i.1].len : W)) =
      (s₁.length : W) + ((chosenIndices p.assignment).card : W) := by
    have hnat : P.size + ∑ i ∈ chosenIndices p.assignment, blocks[i.1].len =
        s₁.length + (chosenIndices p.assignment).card := by
      simpa [L, chosenBlocks_length, chosenBlocks_len_sum] using hPsize
    have hW := congrArg (Nat.cast (R := W)) hnat
    simpa [Nat.cast_add, Nat.cast_sum] using hW
  exact eq_sub_of_add_eq hcast

private lemma pairwise_nonOverlapping_of_ne {L : List BlockSpec}
    (hL : L.Pairwise (fun b₁ b₂ ↦ ¬ BlocksOverlap b₁ b₂)) {b₁ b₂ : BlockSpec}
    (hb₁ : b₁ ∈ L) (hb₂ : b₂ ∈ L) (hne : b₁ ≠ b₂) : ¬ BlocksOverlap b₁ b₂ := by
  induction L with
  | nil => cases hb₁
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp hb₁ with rfl | hb₁'
    · rcases List.mem_cons.mp hb₂ with rfl | hb₂'
      · exact absurd rfl hne
      · exact hL.1 b₂ hb₂'
    · rcases List.mem_cons.mp hb₂ with rfl | hb₂'
      · exact fun h ↦ hL.1 b₁ hb₁' h.symm
      · exact ih hL.2 hb₁' hb₂'

/-- **Theorem 1 (completeness from §2.4 MCSP, `main.tex:224`)**: when `blocks` enumerates all valid
blocks of length at least `2` without duplicates, every valid `CommonStringPartition s₁ s₂` yields
an `r`-`T` path `p` in `mcspExactDD` with `p.weight = P.size`. -/
theorem mcspExactDD_partition_to_path {blocks : List BlockSpec}
    (hrel : StringsRelated s₁ s₂)
    (hcomplete : ∀ b, b ∈ blocks ↔ IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len)
    (P : CommonStringPartition s₁ s₂) :
    ∃ p : (mcspExactDD s₁.length blocks W).Path, p.weight = (P.size : W) := by
  classical
  have hbounds :
      ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ s₁.length ∧ b.k₂ + b.len ≤ s₁.length := by
    intro b hb
    have hv := ((hcomplete b).mp hb).1
    exact ⟨hv.1, hv.2.1, hrel.length_eq ▸ hv.2.2.1⟩
  obtain ⟨L, hLvalid, hLdisj, hLsize⟩ := exists_blocks_of_commonStringPartition P
  have hLnodup : L.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hLdisj
    intro a b ha _ hno heq
    subst heq
    exact hno (blocksOverlap_self (hLvalid a ha).1.1)
  have hsub : ∀ b ∈ L, b ∈ blocks := fun b hb ↦ (hcomplete b).mpr (hLvalid b hb)
  let idxSet : Finset (Fin blocks.length) :=
    (L.attach.map (fun ⟨b, hb⟩ ↦
      (⟨blocks.idxOf b, List.idxOf_lt_length_iff.mpr (hsub b hb)⟩ : Fin blocks.length))).toFinset
  have hget_idx : ∀ (b : BlockSpec) (hb : b ∈ L),
      blocks[blocks.idxOf b]'(List.idxOf_lt_length_iff.mpr (hsub b hb)) = b := fun b hb ↦
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hsub b hb))
  have hmem_idxSet : ∀ i : Fin blocks.length, i ∈ idxSet ↔
      ∃ b ∈ L, i.1 = blocks.idxOf b := by
    intro i
    simp only [idxSet, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨b, hb, hi⟩
      exact ⟨b, hb, (congrArg Fin.val hi).symm⟩
    · rintro ⟨b, hb, hi⟩
      exact ⟨b, hb, Fin.ext hi.symm⟩
  let x : BitString (blocks.length + 1) :=
    Fin.lastCases true (fun i ↦ decide (i ∈ idxSet))
  have hx_chosen : chosenIndices x = idxSet := by
    ext i
    simp [chosenIndices, x]
  have hx_sol : x ∈ (mcspBoolProblem s₁.length blocks W).sol := by
    rw [mem_mcspBoolProblem_sol_iff]
    refine ⟨by simp [x], ?_⟩
    intro i j hne hov ⟨hxi, hxj⟩
    have hi : i ∈ idxSet := of_decide_eq_true (by simpa [x] using hxi)
    have hj : j ∈ idxSet := of_decide_eq_true (by simpa [x] using hxj)
    obtain ⟨b₁, hb₁, hi_eq⟩ := (hmem_idxSet i).mp hi
    obtain ⟨b₂, hb₂, hj_eq⟩ := (hmem_idxSet j).mp hj
    have hget1 : blocks[i.1] = b₁ := by
      simp [hi_eq, hget_idx b₁ hb₁]
    have hget2 : blocks[j.1] = b₂ := by
      simp [hj_eq, hget_idx b₂ hb₂]
    have hbne : b₁ ≠ b₂ := by
      intro heq
      apply hne
      exact Fin.ext (by rw [hi_eq, hj_eq, heq])
    have hov' : BlocksOverlap b₁ b₂ := by rwa [← hget1, ← hget2]
    exact pairwise_nonOverlapping_of_ne hLdisj hb₁ hb₂ hbne hov'
  have hxDD : x ∈ (mcspExactDD s₁.length blocks W).sol := by
    rw [(mcspExactDD_isExactWeightedFor (W := W) hbounds).sol_eq]
    exact hx_sol
  obtain ⟨p, hp⟩ := (DecisionDiagram.mem_sol_iff _).mp hxDD
  refine ⟨p, ?_⟩
  rw [mcspExactDD_path_weight_eq hbounds p, hp, hx_chosen]
  let f : {b // b ∈ L} → Fin blocks.length := fun ⟨b, hb⟩ ↦
    ⟨blocks.idxOf b, List.idxOf_lt_length_iff.mpr (hsub b hb)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have hv : blocks.idxOf b₁ = blocks.idxOf b₂ := congrArg Fin.val heq
    have h1 := hget_idx b₁ hb₁
    have h2 := hget_idx b₂ hb₂
    apply Subtype.ext
    dsimp only
    rw [← h1, ← h2]
    simp [hv]
  have hL_nodup_map : (L.attach.map f).Nodup :=
    List.Nodup.map hf_inj (List.nodup_attach.mpr hLnodup)
  have hcard : idxSet.card = L.length := by
    change (L.attach.map f).toFinset.card = L.length
    rw [List.toFinset_card_of_nodup hL_nodup_map, List.length_map, List.length_attach]
  have hsum : ∑ i ∈ idxSet, blocks[i.1].len = (L.map BlockSpec.len).sum := by
    change ∑ i ∈ (L.attach.map f).toFinset, blocks[i.1].len = (L.map BlockSpec.len).sum
    rw [List.sum_toFinset _ hL_nodup_map, List.map_map]
    have hmap_eq : L.attach.map ((fun i : Fin blocks.length ↦ blocks[i.1].len) ∘ f) =
        L.map BlockSpec.len := by
      have h1 : L.attach.map ((fun i : Fin blocks.length ↦ blocks[i.1].len) ∘ f) =
          L.attach.map (fun ⟨b, _⟩ ↦ b.len) := by
        apply List.map_congr_left
        rintro ⟨b, hb⟩ _
        simp only [Function.comp_apply, f]
        exact congrArg BlockSpec.len (hget_idx b hb)
      rw [h1, List.map_attach_eq_pmap]
      simp [List.pmap_eq_map]
    rw [hmap_eq]
  have hcast : (P.size : W) + (∑ i ∈ idxSet, (blocks[i.1].len : W)) =
      (s₁.length : W) + (idxSet.card : W) := by
    have hnat : P.size + ∑ i ∈ idxSet, blocks[i.1].len = s₁.length + idxSet.card := by
      rw [hsum, hcard]
      exact hLsize
    have hW := congrArg (Nat.cast (R := W)) hnat
    simpa [Nat.cast_add, Nat.cast_sum] using hW
  exact (eq_sub_of_add_eq hcast).symm

end SubstringBridge

end ExactnessTheorem

section OptimalityEquivalence

variable {α : Type*} {s₁ s₂ : List α}

/-- **Theorem 1 (MCSP optimality equivalence, `main.tex:208-210`)**: over any strictly ordered ring
`W` (in particular `W = ℝ` and `W = ℤ`), an `r`-`T` path in `mcspExactDD` is optimal iff its weight
equals the optimal MCSP partition size `mcspOptVal s₁ s₂ hrel`. -/
theorem mcspExactDD_opt_iff_mcspOptVal
    {W : Type*} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]
    {blocks : List BlockSpec}
    (hrel : StringsRelated s₁ s₂)
    (hcomplete : ∀ b, b ∈ blocks ↔ IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len)
    (p : (mcspExactDD s₁.length blocks W).Path) :
    p.assignment ∈ (mcspExactDD s₁.length blocks W).opt ↔
      p.weight = (mcspOptVal s₁ s₂ hrel : W) := by
  have hvalid : ∀ b ∈ blocks, IsValidBlock s₁ s₂ b := fun b hb ↦ ((hcomplete b).mp hb).1
  rw [DecisionDiagram.mem_opt_iff]
  constructor
  · rintro ⟨p', hp', hmin⟩
    have hpeq : p = p' := DecisionDiagram.Path.ext_assignment hp'.symm
    subst hpeq
    obtain ⟨P, hP⟩ := mcspExactDD_path_to_partition hrel hvalid p
    have hge : (mcspOptVal s₁ s₂ hrel : W) ≤ p.weight := by
      rw [← hP]
      exact_mod_cast mcspOptVal_le hrel P
    obtain ⟨Popt, hPopt⟩ := exists_commonStringPartition_optVal hrel
    obtain ⟨q, hq⟩ := mcspExactDD_partition_to_path (W := W) hrel hcomplete Popt
    have hle : p.weight ≤ (mcspOptVal s₁ s₂ hrel : W) := by
      calc p.weight ≤ q.weight := hmin q
        _ = (Popt.size : W) := hq
        _ = (mcspOptVal s₁ s₂ hrel : W) := by rw [hPopt]
    exact le_antisymm hle hge
  · intro hw
    refine ⟨p, rfl, ?_⟩
    intro q
    obtain ⟨Q, hQ⟩ := mcspExactDD_path_to_partition hrel hvalid q
    rw [hw, ← hQ]
    exact_mod_cast mcspOptVal_le hrel Q

/-- Existence of an optimal `r`-`T` path in `mcspExactDD` achieving `mcspOptVal s₁ s₂ hrel`. -/
theorem mcspExactDD_exists_opt_path
    {W : Type*} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]
    {blocks : List BlockSpec}
    (hrel : StringsRelated s₁ s₂)
    (hcomplete : ∀ b, b ∈ blocks ↔ IsValidBlock s₁ s₂ b ∧ 2 ≤ b.len) :
    ∃ p : (mcspExactDD s₁.length blocks W).Path,
      p.assignment ∈ (mcspExactDD s₁.length blocks W).opt ∧
      p.weight = (mcspOptVal s₁ s₂ hrel : W) := by
  obtain ⟨Popt, hPopt⟩ := exists_commonStringPartition_optVal hrel
  obtain ⟨p, hp⟩ := mcspExactDD_partition_to_path (W := W) hrel hcomplete Popt
  have hw : p.weight = (mcspOptVal s₁ s₂ hrel : W) := by rw [hp, hPopt]
  exact ⟨p, (mcspExactDD_opt_iff_mcspOptVal hrel hcomplete p).mpr hw, hw⟩

end OptimalityEquivalence

end Papers.arxiv_2110_05168
