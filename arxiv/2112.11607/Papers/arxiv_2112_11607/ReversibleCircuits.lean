module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.Perm.Sign

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Section 2: Invertibility, Reversibility, and Reversible Logic

This module formalizes Section 2 of David Eppstein, *The Complexity of Iterated Reversible
Computation* (`arXiv:2112.11607`):

* Length-preserving bijections of bitstrings, polynomial-time bijections, polynomial-time
  invertible bijections, reversible logic gates and circuits, and polynomial-time reversible
  functions.
* **Observation 1 (`obs_non_universal`)**: For every `n > 1`, 2's-complement negation on `n`-bit
  binary numbers is an odd permutation and therefore cannot be computed by any `n`-input `n`-output
  reversible logic circuit with gates of arity `< n`; in particular, it is a polynomial-time
  invertible bijection that is not a polynomial-time reversible function.
* Shared bitstring list helpers (`getD_set_eq`, `getD_set_ne`) and universal reversible circuit
  API lemmas used by downstream reduction and completeness modules.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Bitstring bijections and padding -/

/-- A bijection of bitstrings: a length-preserving bijection on `List Bool`. -/
@[expose] def BitBijection (f : List Bool → List Bool) : Prop :=
  (∀ x : List Bool, (f x).length = x.length) ∧ Function.Bijective f

/-- A polynomial-time bijection of bitstrings. -/
@[expose] def IsPolyTimeBijection (f : List Bool → List Bool) : Prop :=
  BitBijection f ∧ ComputableInPolyTime f encBits encBits

/-- A polynomial-time invertible bijection: a polynomial-time bijection whose inverse is also
computable in polynomial time. -/
@[expose] def IsPolyTimeInvertibleBijection (f : List Bool → List Bool) : Prop :=
  IsPolyTimeBijection f ∧
    ∃ finv : List Bool → List Bool,
      Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      ComputableInPolyTime finv encBits encBits

/-- Prepending `k` zero-bits (`false`) to a binary string `x`. -/
@[expose] def pad (k : ℕ) (x : List Bool) : List Bool :=
  List.replicate k false ++ x

theorem pad_def (k : ℕ) (x : List Bool) : pad k x = List.replicate k false ++ x := rfl

@[simp] theorem length_pad (k : ℕ) (x : List Bool) : (pad k x).length = k + x.length := by
  simp [pad]

/-! ### General reversible logic gates and circuits (arity-bounded) -/

/-- A reversible logic gate on `n` wires of arbitrary arity `arity`: it selects `arity` distinct
wires via `wires` and applies a bijection `perm` to their truth assignment, leaving all other wires
unchanged. -/
structure RevGate (n : ℕ) where
  /-- Number of input and output wires of the gate. -/
  arity : ℕ
  /-- Distinct wire indices acted upon by the gate. -/
  wires : Fin arity ↪ Fin n
  /-- Bijection computed by the gate on its `arity` wires. -/
  perm : Equiv.Perm (Fin arity → Bool)

/-- The wire-assignment equivalence induced by a single reversible gate `g` on `n` wires. -/
@[expose] noncomputable def RevGate.evalPerm {n : ℕ} (g : RevGate n) :
    Equiv.Perm (Fin n → Bool) := by
  classical
  let e : Fin n ≃ Fin g.arity ⊕ {i : Fin n // i ∉ Set.range g.wires} :=
    { toFun := fun i =>
        if h : i ∈ Set.range g.wires then
          Sum.inl (Classical.choose h)
        else
          Sum.inr ⟨i, h⟩
      invFun := fun s => s.elim g.wires Subtype.val
      left_inv := fun i => by
        by_cases h : i ∈ Set.range g.wires
        · simp [h, Classical.choose_spec h]
        · simp [h]
      right_inv := fun s => by
        cases s with
        | inl j =>
          have h : g.wires j ∈ Set.range g.wires := ⟨j, rfl⟩
          simp only [Sum.elim_inl, h, ↓reduceDIte, Sum.inl.injEq]
          exact g.wires.injective (Classical.choose_spec h)
        | inr j =>
          simp [j.2] }
  let eFun : (Fin n → Bool) ≃ (Fin g.arity → Bool) × ({i : Fin n // i ∉ Set.range g.wires} →
    Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  exact eFun.trans ((g.perm.prodCongr (Equiv.refl _)).trans eFun.symm)

/-- A reversible logic circuit on `n` wires is a finite list of reversible logic gates applied in
topological order (left-to-right). -/
abbrev RevCircuit (n : ℕ) : Type := List (RevGate n)

/-- The permutation on `Fin n → Bool` computed by a reversible circuit `c`, composing its gates
in topological order from left to right (`c.foldl`). -/
@[expose] noncomputable def RevCircuit.evalPerm {n : ℕ} :
    RevCircuit n → Equiv.Perm (Fin n → Bool)
  | [] => 1
  | g :: gs => (RevCircuit.evalPerm gs) * g.evalPerm

/-! ### Permutation parity of arity-`< n` reversible circuits -/

private theorem sign_prodCongr_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (π : Equiv.Perm α) (heven : Even (Fintype.card β)) :
    Equiv.Perm.sign (π.prodCongr (Equiv.refl β)) = 1 := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : (1 : Equiv.Perm α).prodCongr (Equiv.refl β) = 1 := by
      ext ⟨a, b⟩ <;> rfl
    rw [h1, map_one]
  | swap_mul f x y hxy ih =>
    have hmul :
        (Equiv.swap x y * f).prodCongr (Equiv.refl β) =
        ((Equiv.swap x y).prodCongr (Equiv.refl β)) * (f.prodCongr (Equiv.refl β)) := by
      ext ⟨a, b⟩ <;> rfl
    rw [hmul, map_mul, ih, mul_one]
    have hprod :
        (Equiv.swap x y).prodCongr (Equiv.refl β) =
          (Finset.univ : Finset β).toList.foldr
            (fun b acc => Equiv.swap (x, b) (y, b) * acc) 1 := by
      have hfold : ∀ (l : List β) (hl : l.Nodup) (p : α × β),
          (l.foldr (fun b acc => Equiv.swap (x, b) (y, b) * acc) 1) p =
            if p.2 ∈ l then (Equiv.swap x y p.1, p.2) else p := by
        intro l hl p
        induction l with
        | nil => simp
        | cons b bs ihs =>
          rw [List.nodup_cons] at hl
          simp only [List.foldr_cons, Equiv.Perm.mul_apply, ihs hl.2]
          by_cases hp : p.2 ∈ bs
          · have hpb : p.2 ≠ b := fun h => hl.1 (h ▸ hp)
            simp only [hp, ↓reduceIte, List.mem_cons, or_true]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · intro h; exact hpb (congrArg Prod.snd h)
            · intro h; exact hpb (congrArg Prod.snd h)
          · simp only [hp, ↓reduceIte, List.mem_cons, or_false]
            by_cases hpb : p.2 = b
            · subst hpb
              simp only [↓reduceIte]
              by_cases hpx : p.1 = x
              · subst hpx; simp [Equiv.swap_apply_left]
              · by_cases hpy : p.1 = y
                · subst hpy; simp [Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne hpx hpy,
                    Equiv.swap_apply_of_ne_of_ne (fun h => hpx (congrArg Prod.fst h))
                      (fun h => hpy (congrArg Prod.fst h))]
            · simp only [hpb, ↓reduceIte]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h => hpb (congrArg Prod.snd h))
                (fun h => hpb (congrArg Prod.snd h))]
      ext ⟨a, b⟩
      · have := congrArg Prod.fst
          (hfold (Finset.univ : Finset β).toList (Finset.nodup_toList _) (a, b))
        simpa using this.symm
      · have := congrArg Prod.snd
          (hfold (Finset.univ : Finset β).toList (Finset.nodup_toList _) (a, b))
        simpa using this.symm
    rw [hprod]
    have hsign_fold : ∀ (l : List β),
        Equiv.Perm.sign (l.foldr (fun b acc => Equiv.swap (x, b) (y, b) * acc) 1) =
          (-1 : ℤˣ) ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ihs =>
        simp only [List.foldr_cons, map_mul, ihs, List.length_cons, pow_succ']
        rw [Equiv.Perm.sign_swap (by intro h; exact hxy (congrArg Prod.fst h))]
    rw [hsign_fold, Finset.length_toList, Finset.card_univ]
    obtain ⟨m, hm⟩ := heven
    rw [hm, ← two_mul, pow_mul]
    simp

/-- Every reversible gate of arity strictly less than `n` induces an even permutation on
`Fin n → Bool`. -/
theorem RevGate.sign_evalPerm_eq_one {n : ℕ} (g : RevGate n) (h : g.arity < n) :
    Equiv.Perm.sign g.evalPerm = 1 := by
  classical
  unfold RevGate.evalPerm
  let e : Fin n ≃ Fin g.arity ⊕ {i : Fin n // i ∉ Set.range g.wires} :=
    { toFun := fun i =>
        if h' : i ∈ Set.range g.wires then Sum.inl (Classical.choose h') else Sum.inr ⟨i, h'⟩
      invFun := fun s => s.elim g.wires Subtype.val
      left_inv := fun i => by
        by_cases h' : i ∈ Set.range g.wires
        · simp [h', Classical.choose_spec h']
        · simp [h']
      right_inv := fun s => by
        cases s with
        | inl j =>
          have h' : g.wires j ∈ Set.range g.wires := ⟨j, rfl⟩
          simp only [Sum.elim_inl, h', ↓reduceDIte, Sum.inl.injEq]
          exact g.wires.injective (Classical.choose_spec h')
        | inr j => simp [j.2] }
  let eFun : (Fin n → Bool) ≃ (Fin g.arity → Bool) × ({i : Fin n // i ∉ Set.range g.wires} →
    Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  have hconj : eFun.trans ((g.perm.prodCongr (Equiv.refl _)).trans eFun.symm) =
      eFun.symm.permCongr (g.perm.prodCongr (Equiv.refl _)) := by
    ext x; rfl
  change Equiv.Perm.sign (eFun.trans ((g.perm.prodCongr (Equiv.refl _)).trans eFun.symm)) = 1
  rw [hconj, Equiv.Perm.sign_permCongr]
  have hcard_sum : Fintype.card (Fin g.arity) + Fintype.card {i : Fin n // i ∉ Set.range g.wires} =
      Fintype.card (Fin n) := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr e).symm
  have hpos : 0 < Fintype.card {i : Fin n // i ∉ Set.range g.wires} := by
    simp only [Fintype.card_fin] at hcard_sum
    omega
  have heven : Even (Fintype.card ({i : Fin n // i ∉ Set.range g.wires} → Bool)) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm, pow_succ']
    exact even_two_mul _
  exact sign_prodCongr_left g.perm heven

/-- Every reversible logic circuit on `n` wires whose gates all have arity `< n` computes an even
permutation on `Fin n → Bool`. -/
theorem RevCircuit.sign_evalPerm_eq_one {n : ℕ} (c : RevCircuit n)
    (hc : ∀ g ∈ c, g.arity < n) : Equiv.Perm.sign c.evalPerm = 1 := by
  induction c with
  | nil => simp [RevCircuit.evalPerm]
  | cons g gs ih =>
    simp only [RevCircuit.evalPerm, map_mul]
    rw [ih (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')),
      g.sign_evalPerm_eq_one (hc g List.mem_cons_self), one_mul]

/-- Any odd permutation on `Fin n → Bool` cannot be computed by any reversible logic circuit on `n`
wires whose gates all have arity `< n`. -/
theorem odd_perm_not_computable_by_smaller_arity {n : ℕ} (π : Equiv.Perm (Fin n → Bool))
    (hodd : Equiv.Perm.sign π = -1) (c : RevCircuit n) (hc : ∀ g ∈ c, g.arity < n) :
    c.evalPerm ≠ π := by
  intro heq
  have h1 := c.sign_evalPerm_eq_one hc
  rw [heq, hodd] at h1
  exact absurd h1 (by decide)

/-! ### Universal fixed-arity reversible logic circuits -/

/-- Universal fixed-arity reversible logic gates (all of arity at most `3` and self-inverse):
* `not t`: flips wire `t` (arity 1);
* `cnot c t`: flips wire `t` if wire `c` is `true` (arity 2);
* `toffoli c₁ c₂ t`: flips wire `t` if both `c₁` and `c₂` are `true` (arity 3);
* `fredkin c a b`: swaps wires `a` and `b` if wire `c` is `true` (arity 3). -/
inductive UnivRevGate where
  | not (t : ℕ)
  | cnot (c t : ℕ)
  | toffoli (c₁ c₂ t : ℕ)
  | fredkin (c a b : ℕ)
  deriving DecidableEq, Repr

/-- Well-formedness of a universal reversible gate on `n` wires: all referenced wires are `< n`
and pairwise distinct. -/
@[expose] def UnivRevGate.wf (n : ℕ) : UnivRevGate → Bool
  | .not t => decide (t < n)
  | .cnot c t => decide (c < n) && decide (t < n) && decide (c ≠ t)
  | .toffoli c₁ c₂ t =>
      decide (c₁ < n) && decide (c₂ < n) && decide (t < n) &&
      decide (c₁ ≠ c₂) && decide (c₁ ≠ t) && decide (c₂ ≠ t)
  | .fredkin c a b =>
      decide (c < n) && decide (a < n) && decide (b < n) &&
      decide (c ≠ a) && decide (c ≠ b) && decide (a ≠ b)

/-- Well-formedness of a universal reversible circuit on `n` wires. -/
@[expose] def UnivRevCircuitWF (n : ℕ) (gs : List UnivRevGate) : Bool :=
  gs.all (UnivRevGate.wf n)

/-- Toggle bit `i` of a bit list (leaving out-of-range indices unchanged). -/
@[expose] def toggleBit (x : List Bool) (i : ℕ) : List Bool :=
  x.set i (!(x.getD i false))

/-- Swap bits `a` and `b` of a bit list. -/
@[expose] def swapBits (x : List Bool) (a b : ℕ) : List Bool :=
  (x.set a (x.getD b false)).set b (x.getD a false)

/-- Evaluate a single universal reversible gate on a bit list. -/
@[expose] def UnivRevGate.eval : UnivRevGate → List Bool → List Bool
  | .not t, x => toggleBit x t
  | .cnot c t, x => if x.getD c false then toggleBit x t else x
  | .toffoli c₁ c₂ t, x => if x.getD c₁ false && x.getD c₂ false then toggleBit x t else x
  | .fredkin c a b, x => if x.getD c false then swapBits x a b else x

/-- Evaluate a universal reversible circuit (gate list) on a bit list. -/
@[expose] def evalRevCircuit (gs : List UnivRevGate) (x : List Bool) : List Bool :=
  gs.foldl (fun acc g => g.eval acc) x

theorem UnivRevGate.wf_not (n t : ℕ) : (UnivRevGate.not t).wf n = decide (t < n) := rfl

theorem UnivRevGate.wf_cnot (n c t : ℕ) :
    (UnivRevGate.cnot c t).wf n = (decide (c < n) && decide (t < n) && decide (c ≠ t)) := rfl

theorem UnivRevGate.wf_toffoli (n c₁ c₂ t : ℕ) :
    (UnivRevGate.toffoli c₁ c₂ t).wf n =
      (decide (c₁ < n) && decide (c₂ < n) && decide (t < n) &&
        decide (c₁ ≠ c₂) && decide (c₁ ≠ t) && decide (c₂ ≠ t)) := rfl

theorem UnivRevGate.wf_fredkin (n c a b : ℕ) :
    (UnivRevGate.fredkin c a b).wf n =
      (decide (c < n) && decide (a < n) && decide (b < n) &&
        decide (c ≠ a) && decide (c ≠ b) && decide (a ≠ b)) := rfl

theorem UnivRevCircuitWF_def (n : ℕ) (gs : List UnivRevGate) :
    UnivRevCircuitWF n gs = gs.all (UnivRevGate.wf n) := rfl

theorem toggleBit_def (x : List Bool) (i : ℕ) : toggleBit x i = x.set i (!(x.getD i false)) := rfl

theorem swapBits_def (x : List Bool) (a b : ℕ) :
    swapBits x a b = (x.set a (x.getD b false)).set b (x.getD a false) := rfl

theorem UnivRevGate.eval_not (t : ℕ) (x : List Bool) :
    (UnivRevGate.not t).eval x = toggleBit x t := rfl

theorem UnivRevGate.eval_cnot (c t : ℕ) (x : List Bool) :
    (UnivRevGate.cnot c t).eval x = if x.getD c false then toggleBit x t else x := rfl

theorem UnivRevGate.eval_toffoli (c₁ c₂ t : ℕ) (x : List Bool) :
    (UnivRevGate.toffoli c₁ c₂ t).eval x =
      if x.getD c₁ false && x.getD c₂ false then toggleBit x t else x := rfl

theorem UnivRevGate.eval_fredkin (c a b : ℕ) (x : List Bool) :
    (UnivRevGate.fredkin c a b).eval x = if x.getD c false then swapBits x a b else x := rfl

theorem evalRevCircuit_def (gs : List UnivRevGate) (x : List Bool) :
    evalRevCircuit gs x = gs.foldl (fun acc g => g.eval acc) x := rfl

theorem evalRevCircuit_nil (x : List Bool) : evalRevCircuit [] x = x := rfl

theorem evalRevCircuit_cons (g : UnivRevGate) (gs : List UnivRevGate) (x : List Bool) :
    evalRevCircuit (g :: gs) x = evalRevCircuit gs (g.eval x) := rfl

theorem UnivRevGate.wf_def (n : ℕ) (g : UnivRevGate) :
    g.wf n = match g with
      | .not t => decide (t < n)
      | .cnot c t => decide (c < n) && decide (t < n) && decide (c ≠ t)
      | .toffoli c₁ c₂ t =>
          decide (c₁ < n) && decide (c₂ < n) && decide (t < n) &&
          decide (c₁ ≠ c₂) && decide (c₁ ≠ t) && decide (c₂ ≠ t)
      | .fredkin c a b =>
          decide (c < n) && decide (a < n) && decide (b < n) &&
          decide (c ≠ a) && decide (c ≠ b) && decide (a ≠ b) := by
  cases g <;> rfl

theorem UnivRevGate.eval_def (g : UnivRevGate) (x : List Bool) :
    g.eval x = match g with
      | .not t => toggleBit x t
      | .cnot c t => if x.getD c false then toggleBit x t else x
      | .toffoli c₁ c₂ t => if x.getD c₁ false && x.getD c₂ false then toggleBit x t else x
      | .fredkin c a b => if x.getD c false then swapBits x a b else x := by
  cases g <;> rfl

@[simp] theorem length_toggleBit (x : List Bool) (i : ℕ) : (toggleBit x i).length = x.length := by
  simp [toggleBit]

@[simp] theorem length_swapBits (x : List Bool) (a b : ℕ) : (swapBits x a b).length = x.length := by
  simp [swapBits]

@[simp] theorem UnivRevGate.length_eval (g : UnivRevGate) (x : List Bool) :
    (g.eval x).length = x.length := by
  cases g <;> simp [UnivRevGate.eval] <;> split_ifs <;> simp

@[simp] theorem length_evalRevCircuit (gs : List UnivRevGate) (x : List Bool) :
    (evalRevCircuit gs x).length = x.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [evalRevCircuit, List.foldl_cons]
    exact (ih (g.eval x)).trans (g.length_eval x)

theorem evalRevCircuit_append (gs₁ gs₂ : List UnivRevGate) (x : List Bool) :
    evalRevCircuit (gs₁ ++ gs₂) x = evalRevCircuit gs₂ (evalRevCircuit gs₁ x) := by
  simp [evalRevCircuit, List.foldl_append]

theorem getD_set_eq {α : Type*} (l : List α) (i : ℕ) (v d : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne {α : Type*} (l : List α) (i j : ℕ) (v d : α) (hij : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

theorem getD_toggleBit_eq (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (toggleBit x i).getD i false = !(x.getD i false) :=
  getD_set_eq x i _ false hi

theorem getD_toggleBit_ne (x : List Bool) {i j : ℕ} (hij : i ≠ j) :
    (toggleBit x i).getD j false = x.getD j false :=
  getD_set_ne x i j _ false hij

theorem toggleBit_toggleBit (x : List Bool) (i : ℕ) :
    toggleBit (toggleBit x i) i = x := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hget : ∀ (l : List Bool) (k : ℕ) (hk : k < l.length), l[k] = l.getD k false :=
    fun l k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hget _ j hj₁, hget _ j hj₂]
  by_cases hji : i = j
  · subst hji
    rw [getD_toggleBit_eq _ (by simpa using hj₂), getD_toggleBit_eq _ hj₂, Bool.not_not]
  · rw [getD_toggleBit_ne _ hji, getD_toggleBit_ne _ hji]

theorem swapBits_swapBits (x : List Bool) {a b : ℕ} (ha : a < x.length) (hb : b < x.length) :
    swapBits (swapBits x a b) a b = x := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hget : ∀ (l : List Bool) (k : ℕ) (hk : k < l.length), l[k] = l.getD k false :=
    fun l k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hget _ j hj₁, hget _ j hj₂]
  by_cases hab : a = b
  · subst hab
    by_cases hja : a = j
    · subst hja
      rw [swapBits, getD_set_eq _ _ _ _ (by simpa using ha),
        swapBits, getD_set_eq _ _ _ _ (by simpa using ha)]
    · rw [swapBits, getD_set_ne _ _ _ _ _ hja, getD_set_ne _ _ _ _ _ hja,
        swapBits, getD_set_ne _ _ _ _ _ hja, getD_set_ne _ _ _ _ _ hja]
  · have hsa : (swapBits x a b).getD a false = x.getD b false := by
      rw [swapBits, getD_set_ne _ _ _ _ _ (Ne.symm hab), getD_set_eq _ _ _ _ ha]
    have hsb : (swapBits x a b).getD b false = x.getD a false := by
      rw [swapBits, getD_set_eq _ _ _ _ (by simpa using hb)]
    by_cases hjb : b = j
    · subst hjb
      rw [swapBits, getD_set_eq _ _ _ _ (by simpa using hb), hsa]
    · by_cases hja : a = j
      · subst hja
        rw [swapBits, getD_set_ne _ _ _ _ _ (Ne.symm hab), getD_set_eq _ _ _ _ (by simpa using ha),
          hsb]
      · rw [swapBits, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja,
          swapBits, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja]

/-- Every well-formed universal reversible gate is an involution on strings of length `n`. -/
theorem UnivRevGate.eval_eval {g : UnivRevGate} {x : List Bool}
    (hwf : g.wf x.length = true) : g.eval (g.eval x) = x := by
  cases g with
  | not t => exact toggleBit_toggleBit x t
  | cnot c t =>
    simp only [UnivRevGate.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨_, _⟩, hct⟩
    simp only [UnivRevGate.eval]
    by_cases hc : x.getD c false = true
    · simp only [hc, ↓reduceIte, getD_toggleBit_ne x hct.symm, toggleBit_toggleBit]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | toffoli c₁ c₂ t =>
    simp only [UnivRevGate.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h1t⟩, h2t⟩
    simp only [UnivRevGate.eval]
    by_cases hc : (x.getD c₁ false && x.getD c₂ false) = true
    · simp only [hc, ↓reduceIte, getD_toggleBit_ne x h1t.symm, getD_toggleBit_ne x h2t.symm,
        toggleBit_toggleBit]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | fredkin c a b =>
    simp only [UnivRevGate.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨_, ha⟩, hb⟩, hca⟩, hcb⟩, _⟩
    simp only [UnivRevGate.eval]
    by_cases hc : x.getD c false = true
    · have hget : (swapBits x a b).getD c false = true := by
        rw [swapBits, getD_set_ne _ _ _ _ _ hcb.symm, getD_set_ne _ _ _ _ _ hca.symm, hc]
      simp only [hc, ↓reduceIte, hget, swapBits_swapBits x ha hb]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Reversing a well-formed universal reversible circuit computes its exact inverse. -/
theorem evalRevCircuit_reverse {gs : List UnivRevGate} {x : List Bool}
    (hwf : UnivRevCircuitWF x.length gs = true) :
    evalRevCircuit gs.reverse (evalRevCircuit gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [UnivRevCircuitWF, List.all_cons, Bool.and_eq_true] at hwf
    rw [List.reverse_cons, evalRevCircuit_append]
    change evalRevCircuit [g] (evalRevCircuit gs.reverse (evalRevCircuit gs (g.eval x))) = x
    have hlen : (g.eval x).length = x.length := g.length_eval x
    rw [ih (x := g.eval x) (by simpa [UnivRevCircuitWF, hlen] using hwf.2)]
    exact g.eval_eval hwf.1

theorem evalRevCircuit_reverse_left {gs : List UnivRevGate} {x : List Bool}
    (hwf : UnivRevCircuitWF x.length gs = true) :
    evalRevCircuit gs (evalRevCircuit gs.reverse x) = x := by
  have hrev : UnivRevCircuitWF x.length gs.reverse = true := by
    simpa [UnivRevCircuitWF] using hwf
  simpa using evalRevCircuit_reverse (gs := gs.reverse) (x := x) hrev

/-- Binary encoding of a `UnivRevGate` as a pair of a 2-bit tag and 3 binary wire indices. -/
@[expose] def univRevGateTuple : UnivRevGate → Fin 4 × ℕ × ℕ × ℕ
  | .not t => (0, t, 0, 0)
  | .cnot c t => (1, c, t, 0)
  | .toffoli c₁ c₂ t => (2, c₁, c₂, t)
  | .fredkin c a b => (3, c, a, b)

theorem univRevGateTuple_injective : Function.Injective univRevGateTuple := by
  intro a b h
  cases a <;> cases b <;>
    simp only [univRevGateTuple, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, false_and,
      true_and, and_true] at h
  · rw [h]
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Canonical binary encoding of `UnivRevGate`. -/
@[expose] def encUnivRevGate : UnivRevGate ↪ List Bool :=
  ⟨fun g => encPair (encFinEnum (Fin 4)) (encPair encNat (encPair encNat encNat))
      (univRevGateTuple g),
    (encPair _ _).injective.comp univRevGateTuple_injective⟩

/-- A polynomial-time reversible function: a bijection of bitstrings that, for each input length
`n`, is computed by a well-formed universal reversible circuit constructible from `n` in time
polynomial in `n`. -/
@[expose] def IsPolyTimeReversible (f : List Bool → List Bool) : Prop :=
  BitBijection f ∧
    ∃ C : ℕ → List UnivRevGate,
      ComputableInPolyTime C encUnary (encList encUnivRevGate) ∧
      (∀ n : ℕ, UnivRevCircuitWF n (C n) = true) ∧
      (∀ x : List Bool, evalRevCircuit (C x.length) x = f x)

/-! ### Polynomial-time evaluation of universal reversible circuits -/

/-- Read bit `i` (given in binary `encNat`) from a bit list `x` in polynomial time. -/
theorem computableInPolyTime_bitsGetD_nat {α : Type} {encIn : α ↪ List Bool}
    {x : α → List Bool} {i : α → ℕ}
    (hx : ComputableInPolyTime x encIn encBits)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => (x a).getD (i a) false) encIn encBool := by
  have hchar : ∀ (l : List Bool) (k : ℕ),
      l.getD k false = (l.zipIdx).any (fun p => decide (p.2 = k) && p.1) := by
    intro l k
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · intro h
      by_cases hk : k < l.length
      · refine ⟨(l[k], k), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?]; simp [hk]
        · simpa [List.getD_eq_getElem?_getD, hk] using h
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)] at h
    · rintro ⟨⟨b, idx⟩, hmem, hb⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [hb.1, hb.2] at hmem
      simp [List.getD_eq_getElem?_getD, hmem]
  have hzip :
      ComputableInPolyTime (fun a => (x a).zipIdx) encIn (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp (ComputableInPolyTime.bitsToList.comp hx)
  have htest : ComputableInPolyTime
      (fun q : α × (Bool × ℕ) => decide (q.2.2 = i q.1) && q.2.1)
      (encPair encIn (encPair encBool encUnary)) encBool := by
    have hp1 : ComputableInPolyTime (fun q : α × (Bool × ℕ) => q.2.1)
        (encPair encIn (encPair encBool encUnary)) encBool :=
      (ComputableInPolyTime.fst encBool encUnary).comp (.snd encIn _)
    have hp2 : ComputableInPolyTime (fun q : α × (Bool × ℕ) => q.2.2)
        (encPair encIn (encPair encBool encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encBool encUnary).comp (.snd encIn _))
    have hia : ComputableInPolyTime (fun q : α × (Bool × ℕ) => i q.1)
        (encPair encIn (encPair encBool encUnary)) encNat :=
      hi.comp (.fst encIn _)
    exact (hp2.decide_eq' hia).bool_and' hp1
  exact (ComputableInPolyTime.anyWithInput (test := fun a p => decide (p.2 = i a) && p.1)
    hzip htest).of_enc_eq fun a => by
    rw [hchar (x a) (i a)]

private theorem computableInPolyTime_setBit {α : Type} {encIn : α ↪ List Bool}
    {x : α → List Bool} {i : α → ℕ} {v : α → Bool}
    (hx : ComputableInPolyTime x encIn encBits)
    (hi : ComputableInPolyTime i encIn encNat)
    (hv : ComputableInPolyTime v encIn encBool) :
    ComputableInPolyTime (fun a => (x a).set (i a) (v a)) encIn encBits := by
  have h1 : ∀ (l : List Bool) (k : ℕ) (b : Bool),
      l.set k b =
        (l.zipIdx).map (fun p => if decide (p.2 = k) then b else p.1) := by
    intro l k b
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    simp only [List.length_set] at hj₁
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
    by_cases hjk : j = k
    · subst hjk; simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hjk), hjk]
  have hzip :
      ComputableInPolyTime (fun a => (x a).zipIdx) encIn (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp (ComputableInPolyTime.bitsToList.comp hx)
  have hmap : ComputableInPolyTime
      (fun a => ((x a).zipIdx).map (fun p => if decide (p.2 = i a) then v a else p.1))
      encIn encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput hzip ?_
    have hp1 : ComputableInPolyTime (fun p : α × (Bool × ℕ) => p.2.1)
        (encPair encIn (encPair encBool encUnary)) encBool :=
      (ComputableInPolyTime.fst encBool encUnary).comp (.snd encIn _)
    have hp2 : ComputableInPolyTime (fun p : α × (Bool × ℕ) => p.2.2)
        (encPair encIn (encPair encBool encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encBool encUnary).comp (.snd encIn _))
    have hia : ComputableInPolyTime (fun p : α × (Bool × ℕ) => i p.1)
        (encPair encIn (encPair encBool encUnary)) encNat :=
      hi.comp (.fst encIn _)
    have hva : ComputableInPolyTime (fun p : α × (Bool × ℕ) => v p.1)
        (encPair encIn (encPair encBool encUnary)) encBool :=
      hv.comp (.fst encIn _)
    exact (hp2.decide_eq' hia).ite hva hp1
  exact hmap.of_enc_eq fun a => by
    simp only [encBits_apply, h1 (x a) (i a) (v a)]

private theorem computableInPolyTime_toggleBit {α : Type} {encIn : α ↪ List Bool}
    {x : α → List Bool} {i : α → ℕ}
    (hx : ComputableInPolyTime x encIn encBits)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun a => toggleBit (x a) (i a)) encIn encBits :=
  computableInPolyTime_setBit hx hi
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitsGetD_nat hx hi))

private theorem computableInPolyTime_swapBits {α : Type} {encIn : α ↪ List Bool}
    {x : α → List Bool} {a b : α → ℕ}
    (hx : ComputableInPolyTime x encIn encBits)
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun p => swapBits (x p) (a p) (b p)) encIn encBits :=
  computableInPolyTime_setBit
    (computableInPolyTime_setBit hx ha (computableInPolyTime_bitsGetD_nat hx hb))
    hb (computableInPolyTime_bitsGetD_nat hx ha)

/-- Polynomial-time evaluation of a single `UnivRevGate` on a bit list. -/
theorem computableInPolyTime_evalGate :
    ComputableInPolyTime (fun p : List Bool × UnivRevGate => p.2.eval p.1)
      (encPair encBits encUnivRevGate) encBits := by
  let E := encPair encBits encUnivRevGate
  have hx : ComputableInPolyTime (fun p : List Bool × UnivRevGate => p.1) E encBits := .fst _ _
  have hgt : ComputableInPolyTime (fun p : List Bool × UnivRevGate => univRevGateTuple p.2) E
      (encPair (encFinEnum (Fin 4)) (encPair encNat (encPair encNat encNat))) :=
    (ComputableInPolyTime.snd encBits encUnivRevGate).of_enc_eq fun _ => rfl
  have htag : ComputableInPolyTime (fun p : List Bool × UnivRevGate => (univRevGateTuple p.2).1)
      E (encFinEnum (Fin 4)) := (ComputableInPolyTime.fst _ _).comp hgt
  have h1 : ComputableInPolyTime (fun p : List Bool × UnivRevGate => (univRevGateTuple p.2).2.1)
      E encNat := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hgt)
  have h2 : ComputableInPolyTime (fun p : List Bool × UnivRevGate => (univRevGateTuple p.2).2.2.1)
      E encNat := (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hgt))
  have h3 : ComputableInPolyTime (fun p : List Bool × UnivRevGate => (univRevGateTuple p.2).2.2.2)
      E encNat := (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hgt))
  have hnot := computableInPolyTime_toggleBit hx h1
  have hcnot := (computableInPolyTime_bitsGetD_nat hx h1).ite
    (computableInPolyTime_toggleBit hx h2) hx
  have htof := ((computableInPolyTime_bitsGetD_nat hx h1).bool_and'
    (computableInPolyTime_bitsGetD_nat hx h2)).ite
    (computableInPolyTime_toggleBit hx h3) hx
  have hfred := (computableInPolyTime_bitsGetD_nat hx h1).ite
    (computableInPolyTime_swapBits hx h2 h3) hx
  have h0 : ComputableInPolyTime (fun p => decide ((univRevGateTuple p.2).1 = 0)) E encBool :=
    (ComputableInPolyTime.of_finite (fun t : Fin 4 => decide (t = 0))).comp htag
  have h1t : ComputableInPolyTime (fun p => decide ((univRevGateTuple p.2).1 = 1)) E encBool :=
    (ComputableInPolyTime.of_finite (fun t : Fin 4 => decide (t = 1))).comp htag
  have h2t : ComputableInPolyTime (fun p => decide ((univRevGateTuple p.2).1 = 2)) E encBool :=
    (ComputableInPolyTime.of_finite (fun t : Fin 4 => decide (t = 2))).comp htag
  exact (h0.ite hnot (h1t.ite hcnot (h2t.ite htof hfred))).of_enc_eq fun p => by
    rcases p with ⟨x, g⟩
    cases g <;> simp [UnivRevGate.eval, univRevGateTuple]

/-- Polynomial-time evaluation of a universal reversible circuit on a bit list. -/
theorem computableInPolyTime_evalRevCircuit :
    ComputableInPolyTime (fun p : List UnivRevGate × List Bool => evalRevCircuit p.1 p.2)
      (encPair (encList encUnivRevGate) encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : ((List UnivRevGate × List Bool) × List Bool) × UnivRevGate => q.2.eval q.1.2)
      (encPair (encPair (encPair (encList encUnivRevGate) encBits) encBits) encUnivRevGate)
      encBits :=
    computableInPolyTime_evalGate.comp
      (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := encPair (encList encUnivRevGate) encBits)
    (encA := encUnivRevGate) (encB := encBits)
    (list := Prod.fst) (init := Prod.snd)
    (step := fun _ acc g => g.eval acc)
    (.snd _ _) ⟨.fst _ _, hstep, inferInstance, inferInstance⟩
    (growth := fun _ => 0)
    ⟨PolyBounded.const 0, fun _ acc g _ => by
      simp [encBits_apply, UnivRevGate.length_eval]⟩).of_enc_eq fun _ => rfl

/-- Polynomial-time well-formedness check for a universal reversible circuit on `n` wires. -/
theorem computableInPolyTime_univRevCircuitWF :
    ComputableInPolyTime (fun p : ℕ × List UnivRevGate => UnivRevCircuitWF p.1 p.2)
      (encPair encNat (encList encUnivRevGate)) encBool := by
  let E := encPair encNat encUnivRevGate
  have hn : ComputableInPolyTime (fun p : ℕ × UnivRevGate => p.1) E encNat := .fst _ _
  have hgt : ComputableInPolyTime (fun p : ℕ × UnivRevGate => univRevGateTuple p.2) E
      (encPair (encFinEnum (Fin 4)) (encPair encNat (encPair encNat encNat))) :=
    (ComputableInPolyTime.snd encNat encUnivRevGate).of_enc_eq fun _ => rfl
  have htag : ComputableInPolyTime (fun p : ℕ × UnivRevGate => (univRevGateTuple p.2).1) E
      (encFinEnum (Fin 4)) := ((ComputableInPolyTime.fst _ _).comp hgt).of_enc_eq fun _ => rfl
  have ha : ComputableInPolyTime (fun p : ℕ × UnivRevGate => (univRevGateTuple p.2).2.1) E
      encNat := ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp hgt)).of_enc_eq fun _ => rfl
  have hb : ComputableInPolyTime (fun p : ℕ × UnivRevGate => (univRevGateTuple p.2).2.2.1) E
      encNat := ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hgt))).of_enc_eq
      fun _ => rfl
  have hc : ComputableInPolyTime (fun p : ℕ × UnivRevGate => (univRevGateTuple p.2).2.2.2) E
      encNat := ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hgt))).of_enc_eq
      fun _ => rfl
  have hltA := ComputableInPolyTime.binary_lt' ha hn
  have hltB := ComputableInPolyTime.binary_lt' hb hn
  have hltC := ComputableInPolyTime.binary_lt' hc hn
  have hneAB := ComputableInPolyTime.decide_ne ha hb
  have hneAC := ComputableInPolyTime.decide_ne ha hc
  have hneBC := ComputableInPolyTime.decide_ne hb hc
  have h0 : ComputableInPolyTime (fun p : ℕ × UnivRevGate => decide ((univRevGateTuple p.2).1 = 0))
      E encBool := ((ComputableInPolyTime.of_finite (encOut := encBool)
    (fun t : Fin 4 => decide (t = 0))).comp htag).of_enc_eq fun _ => rfl
  have h1t : ComputableInPolyTime (fun p : ℕ × UnivRevGate => decide ((univRevGateTuple p.2).1 = 1))
      E encBool := ((ComputableInPolyTime.of_finite (encOut := encBool)
    (fun t : Fin 4 => decide (t = 1))).comp htag).of_enc_eq fun _ => rfl
  have h2t : ComputableInPolyTime (fun p : ℕ × UnivRevGate => decide ((univRevGateTuple p.2).1 = 2))
      E encBool := ((ComputableInPolyTime.of_finite (encOut := encBool)
    (fun t : Fin 4 => decide (t = 2))).comp htag).of_enc_eq fun _ => rfl
  have hwf1 : ComputableInPolyTime (fun p : ℕ × UnivRevGate => p.2.wf p.1) E encBool :=
    (h0.ite hltA (h1t.ite ((hltA.bool_and' hltB).bool_and' hneAB)
      (h2t.ite (((((hltA.bool_and' hltB).bool_and' hltC).bool_and' hneAB).bool_and' hneAC).bool_and'
          hneBC)
        (((((hltA.bool_and' hltB).bool_and' hltC).bool_and' hneAB).bool_and' hneAC).bool_and'
          hneBC)))).of_enc_eq fun p => by
      rcases p with ⟨n, g⟩
      apply congrArg encBool
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.ite_eq_true_distrib, Bool.and_eq_true, decide_eq_true_eq]
      cases g <;> simp [UnivRevGate.wf, univRevGateTuple]
  exact ComputableInPolyTime.allWith hwf1 (.fst _ _) (.snd _ _)

/-- Every polynomial-time reversible function is a polynomial-time invertible bijection. -/
theorem IsPolyTimeReversible.isPolyTimeInvertibleBijection {f : List Bool → List Bool}
    (hf : IsPolyTimeReversible f) : IsPolyTimeInvertibleBijection f := by
  rcases hf with ⟨hbij, C, hC, hwf, heval⟩
  have hlenU : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hf_pt : ComputableInPolyTime f encBits encBits :=
    (computableInPolyTime_evalRevCircuit.comp ((hC.comp hlenU).prod .id')).of_enc_eq fun x => by
      simp [heval x]
  let finv : List Bool → List Bool := fun x => evalRevCircuit (C x.length).reverse x
  have hfinv_pt : ComputableInPolyTime finv encBits encBits :=
    (computableInPolyTime_evalRevCircuit.comp
      (((ComputableInPolyTime.listReverse encUnivRevGate).comp (hC.comp hlenU)).prod .id'))
  refine ⟨⟨hbij, hf_pt⟩, finv, fun x => ?_, fun x => ?_, hfinv_pt⟩
  · dsimp only [finv]
    rw [← heval x, length_evalRevCircuit]
    exact evalRevCircuit_reverse (hwf x.length)
  · dsimp only [finv]
    rw [← heval _, length_evalRevCircuit]
    exact evalRevCircuit_reverse_left (hwf x.length)

/-- Embedding a well-formed `UnivRevGate` on `n` wires into a general `RevGate n` of arity `≤ 3`. -/
noncomputable def UnivRevGate.toRevGate {n : ℕ} :
    (g : UnivRevGate) → g.wf n = true → RevGate n
  | .not t, hwf =>
    have ht : t < n := by simpa [UnivRevGate.wf] using hwf
    let φ : (Fin 1 → Bool) → (Fin 1 → Bool) := fun f _ => !(f 0)
    have hinv : Function.Involutive φ := fun f => by funext i; fin_cases i; simp [φ]
    let w : Fin 1 ↪ Fin n := ⟨fun _ => ⟨t, ht⟩, fun i j _ => Subsingleton.elim i j⟩
    ⟨1, w, hinv.toPerm φ⟩
  | .cnot c t, hwf =>
    have h : (c < n ∧ t < n) ∧ c ≠ t := by
      simpa [UnivRevGate.wf, Bool.and_eq_true] using hwf
    let w : Fin 2 ↪ Fin n := ⟨fun i => if i = 0 then ⟨c, h.1.1⟩ else ⟨t, h.1.2⟩, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega⟩
    let φ : (Fin 2 → Bool) → (Fin 2 → Bool) := fun f i =>
      if i = 0 then f 0 else xor (f 0) (f 1)
    have hinv : Function.Involutive φ := fun f => by
      funext i; fin_cases i <;> simp [φ]
    ⟨2, w, hinv.toPerm φ⟩
  | .toffoli c₁ c₂ t, hwf =>
    have h : ((((c₁ < n ∧ c₂ < n) ∧ t < n) ∧ c₁ ≠ c₂) ∧ c₁ ≠ t) ∧ c₂ ≠ t := by
      simpa [UnivRevGate.wf, Bool.and_eq_true] using hwf
    let w : Fin 3 ↪ Fin n :=
      ⟨fun i => if i = 0 then ⟨c₁, h.1.1.1.1.1⟩ else if i = 1 then ⟨c₂, h.1.1.1.1.2⟩ else
          ⟨t, h.1.1.1.2⟩, by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega⟩
    let φ : (Fin 3 → Bool) → (Fin 3 → Bool) := fun f i =>
      if i = 0 then f 0 else if i = 1 then f 1 else xor (f 0 && f 1) (f 2)
    have hinv : Function.Involutive φ := fun f => by
      funext i; fin_cases i <;> simp [φ]
    ⟨3, w, hinv.toPerm φ⟩
  | .fredkin c a b, hwf =>
    have h : ((((c < n ∧ a < n) ∧ b < n) ∧ c ≠ a) ∧ c ≠ b) ∧ a ≠ b := by
      simpa [UnivRevGate.wf, Bool.and_eq_true] using hwf
    let w : Fin 3 ↪ Fin n :=
      ⟨fun i => if i = 0 then ⟨c, h.1.1.1.1.1⟩ else if i = 1 then ⟨a, h.1.1.1.1.2⟩ else
          ⟨b, h.1.1.1.2⟩, by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega⟩
    let φ : (Fin 3 → Bool) → (Fin 3 → Bool) := fun f i =>
      if i = 0 then f 0 else if i = 1 then (if f 0 then f 2 else f 1) else
        (if f 0 then f 1 else f 2)
    have hinv : Function.Involutive φ := fun f => by
      funext i; fin_cases i <;> simp [φ] <;> split_ifs <;> rfl
    ⟨3, w, hinv.toPerm φ⟩

theorem UnivRevGate.toRevGate_arity_le {n : ℕ} (g : UnivRevGate) (hwf : g.wf n = true) :
    (g.toRevGate hwf).arity ≤ 3 := by
  cases g <;> simp [UnivRevGate.toRevGate]

private theorem RevGate.evalPerm_apply_wires {n : ℕ} (rg : RevGate n) (y : Fin n → Bool)
    (k : Fin rg.arity) :
    rg.evalPerm y (rg.wires k) = rg.perm (fun j => y (rg.wires j)) k := by
  classical
  simp [RevGate.evalPerm, Equiv.sumArrowEquivProdArrow, Prod.map, Function.comp_def,
    Equiv.arrowCongr_apply]

private theorem RevGate.evalPerm_mk_apply_wires {n a : ℕ} (w : Fin a ↪ Fin n)
    (p : Equiv.Perm (Fin a → Bool)) (y : Fin n → Bool) {i : Fin n} (k : Fin a) (h : w k = i) :
    (RevGate.mk a w p).evalPerm y i = p (fun j => y (w.toFun j)) k := by
  rw [← h]; exact (RevGate.mk a w p).evalPerm_apply_wires y k

private theorem RevGate.evalPerm_apply_not_mem {n : ℕ} (rg : RevGate n) (y : Fin n → Bool)
    {i : Fin n} (hi : i ∉ Set.range rg.wires) :
    rg.evalPerm y i = y i := by
  classical
  have hne : ¬ ∃ y, rg.wires y = i := hi
  simp [RevGate.evalPerm, hne, Equiv.sumArrowEquivProdArrow, Prod.map]

private theorem UnivRevGate.evalPerm_toRevGate {n : ℕ} (g : UnivRevGate) (hwf : g.wf n = true)
    (x : Fin n → Bool) :
    List.ofFn ((g.toRevGate hwf).evalPerm x) = g.eval (List.ofFn x) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hj_lt : j < n := by simpa using hj₁
  rw [List.getElem_ofFn]
  have hget : ∀ (l : List Bool) (k : ℕ) (hk : k < l.length), l[k] = l.getD k false :=
    fun l k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hget _ j hj₂]
  cases g with
  | not t =>
    dsimp only [UnivRevGate.eval, UnivRevGate.toRevGate]
    by_cases hjt : j = t
    · subst hjt
      refine (RevGate.evalPerm_mk_apply_wires _ _ _ (0 : Fin 1) rfl).trans ?_
      rw [getD_toggleBit_eq _ (by simpa using hj_lt)]
      simp [Function.Involutive.toPerm, List.getD_eq_getElem?_getD, hj_lt]
    · rw [RevGate.evalPerm_apply_not_mem]
      · rw [getD_toggleBit_ne _ (Ne.symm hjt)]
        simp [List.getD_eq_getElem?_getD, hj_lt]
      · rintro ⟨k, hk⟩; exact hjt (congrArg Fin.val hk).symm
  | cnot c t =>
    have hwf' := hwf
    simp only [UnivRevGate.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf'
    rcases hwf' with ⟨⟨hc, ht⟩, hct⟩
    dsimp only [UnivRevGate.eval, UnivRevGate.toRevGate]
    have hgc : (List.ofFn x).getD c false = x ⟨c, hc⟩ := by simp [List.getD_eq_getElem?_getD, hc]
    rw [hgc]
    by_cases hjc : j = c
    · subst hjc
      refine (RevGate.evalPerm_mk_apply_wires _ _ _ (0 : Fin 2) rfl).trans ?_
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte]
      split_ifs
      · rw [getD_toggleBit_ne _ hct.symm]; simp [List.getD_eq_getElem?_getD, hj_lt]
      · simp [List.getD_eq_getElem?_getD, hj_lt]
    · by_cases hjt : j = t
      · subst hjt
        refine (RevGate.evalPerm_mk_apply_wires _ _ _ (1 : Fin 2) rfl).trans ?_
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, h10, ↓reduceIte]
        split_ifs with hx
        · rw [getD_toggleBit_eq _ (by simpa using hj_lt)]
          simp [List.getD_eq_getElem?_getD, hj_lt, hx]
        · simp [List.getD_eq_getElem?_getD, hj_lt, hx]
      · rw [RevGate.evalPerm_apply_not_mem]
        · split_ifs
          · rw [getD_toggleBit_ne _ (Ne.symm hjt)]; simp [List.getD_eq_getElem?_getD, hj_lt]
          · simp [List.getD_eq_getElem?_getD, hj_lt]
        · rintro ⟨k, hk⟩; fin_cases k
          · exact hjc (congrArg Fin.val hk).symm
          · exact hjt (congrArg Fin.val hk).symm
  | toffoli c₁ c₂ t =>
    have hwf' := hwf
    simp only [UnivRevGate.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf'
    rcases hwf' with ⟨⟨⟨⟨⟨h1, h2⟩, ht⟩, h12⟩, h1t⟩, h2t⟩
    dsimp only [UnivRevGate.eval, UnivRevGate.toRevGate]
    have hg1 : (List.ofFn x).getD c₁ false = x ⟨c₁, h1⟩ := by simp [List.getD_eq_getElem?_getD, h1]
    have hg2 : (List.ofFn x).getD c₂ false = x ⟨c₂, h2⟩ := by simp [List.getD_eq_getElem?_getD, h2]
    rw [hg1, hg2]
    by_cases hj1 : j = c₁
    · subst hj1
      refine (RevGate.evalPerm_mk_apply_wires _ _ _ (0 : Fin 3) rfl).trans ?_
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte]
      split_ifs
      · rw [getD_toggleBit_ne _ h1t.symm]; simp [List.getD_eq_getElem?_getD, hj_lt]
      · simp [List.getD_eq_getElem?_getD, hj_lt]
    · by_cases hj2 : j = c₂
      · subst hj2
        refine (RevGate.evalPerm_mk_apply_wires _ _ _ (1 : Fin 3) rfl).trans ?_
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, h10, ↓reduceIte]
        split_ifs
        · rw [getD_toggleBit_ne _ h2t.symm]; simp [List.getD_eq_getElem?_getD, hj_lt]
        · simp [List.getD_eq_getElem?_getD, hj_lt]
      · by_cases hjt : j = t
        · subst hjt
          refine (RevGate.evalPerm_mk_apply_wires _ _ _ (2 : Fin 3) rfl).trans ?_
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, h10, h20, h21, ↓reduceIte]
          split_ifs with hx
          · rw [getD_toggleBit_eq _ (by simpa using hj_lt)]
            simp [List.getD_eq_getElem?_getD, hj_lt, hx]
          · simp [List.getD_eq_getElem?_getD, hj_lt, hx]
        · rw [RevGate.evalPerm_apply_not_mem]
          · split_ifs
            · rw [getD_toggleBit_ne _ (Ne.symm hjt)]; simp [List.getD_eq_getElem?_getD, hj_lt]
            · simp [List.getD_eq_getElem?_getD, hj_lt]
          · rintro ⟨k, hk⟩; fin_cases k
            · exact hj1 (congrArg Fin.val hk).symm
            · exact hj2 (congrArg Fin.val hk).symm
            · exact hjt (congrArg Fin.val hk).symm
  | fredkin c a b =>
    have hwf' := hwf
    simp only [UnivRevGate.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf'
    rcases hwf' with ⟨⟨⟨⟨⟨hc, ha⟩, hb⟩, hca⟩, hcb⟩, hab⟩
    dsimp only [UnivRevGate.eval, UnivRevGate.toRevGate]
    have hgc : (List.ofFn x).getD c false = x ⟨c, hc⟩ := by simp [List.getD_eq_getElem?_getD, hc]
    rw [hgc]
    by_cases hjc : j = c
    · subst hjc
      refine (RevGate.evalPerm_mk_apply_wires _ _ _ (0 : Fin 3) rfl).trans ?_
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, ↓reduceIte]
      split_ifs
      · rw [swapBits, getD_set_ne _ _ _ _ _ hcb.symm, getD_set_ne _ _ _ _ _ hca.symm]
        simp [List.getD_eq_getElem?_getD, hj_lt]
      · simp [List.getD_eq_getElem?_getD, hj_lt]
    · by_cases hja : j = a
      · subst hja
        refine (RevGate.evalPerm_mk_apply_wires _ _ _ (1 : Fin 3) rfl).trans ?_
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, h10, h20, h21, ↓reduceIte]
        split_ifs
        · rw [swapBits, getD_set_ne _ _ _ _ _ (Ne.symm hab),
            getD_set_eq _ _ _ _ (by simpa using hj_lt)]
          simp [List.getD_eq_getElem?_getD, hb]
        · simp [List.getD_eq_getElem?_getD, hj_lt]
      · by_cases hjb : j = b
        · subst hjb
          refine (RevGate.evalPerm_mk_apply_wires _ _ _ (2 : Fin 3) rfl).trans ?_
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, h10, h20, h21, ↓reduceIte]
          split_ifs
          · rw [swapBits, getD_set_eq _ _ _ _ (by simpa using hj_lt)]
            simp [List.getD_eq_getElem?_getD, ha]
          · simp [List.getD_eq_getElem?_getD, hj_lt]
        · rw [RevGate.evalPerm_apply_not_mem]
          · split_ifs
            · rw [swapBits, getD_set_ne _ _ _ _ _ (Ne.symm hjb),
                getD_set_ne _ _ _ _ _ (Ne.symm hja)]
              simp [List.getD_eq_getElem?_getD, hj_lt]
            · simp [List.getD_eq_getElem?_getD, hj_lt]
          · rintro ⟨k, hk⟩; fin_cases k
            · exact hjc (congrArg Fin.val hk).symm
            · exact hja (congrArg Fin.val hk).symm
            · exact hjb (congrArg Fin.val hk).symm

/-- Convert a well-formed universal reversible circuit on `n` wires into a general `RevCircuit n`
whose gates all have arity `≤ 3`. -/
noncomputable def toRevCircuit {n : ℕ} :
    (gs : List UnivRevGate) → UnivRevCircuitWF n gs = true → RevCircuit n
  | [], _ => []
  | g :: gs, hwf =>
      have h : (g.wf n && UnivRevCircuitWF n gs) = true := by
        simpa [UnivRevCircuitWF] using hwf
      have h1 : g.wf n = true := (Bool.and_eq_true _ _).mp h |>.1
      have h2 : UnivRevCircuitWF n gs = true := (Bool.and_eq_true _ _).mp h |>.2
      g.toRevGate h1 :: toRevCircuit gs h2

theorem toRevCircuit_arity_le {n : ℕ} (gs : List UnivRevGate)
    (hwf : UnivRevCircuitWF n gs = true) :
    ∀ g ∈ toRevCircuit gs hwf, g.arity ≤ 3 := by
  induction gs with
  | nil => intro g hg; cases hg
  | cons hd tl ih =>
    intro g hg
    simp only [toRevCircuit, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hd.toRevGate_arity_le _
    · exact ih _ g hg

theorem evalPerm_toRevCircuit {n : ℕ} (gs : List UnivRevGate)
    (hwf : UnivRevCircuitWF n gs = true) (x : Fin n → Bool) :
    List.ofFn ((toRevCircuit gs hwf).evalPerm x) = evalRevCircuit gs (List.ofFn x) := by
  induction gs generalizing x with
  | nil => simp [toRevCircuit, RevCircuit.evalPerm, evalRevCircuit]
  | cons hd tl ih =>
    simp only [toRevCircuit, RevCircuit.evalPerm, Equiv.Perm.mul_apply]
    change List.ofFn ((toRevCircuit tl _).evalPerm ((hd.toRevGate _).evalPerm x)) =
      evalRevCircuit tl (hd.eval (List.ofFn x))
    rw [ih, UnivRevGate.evalPerm_toRevGate]

/-! ### Observation 1: 2's-complement negation is not polynomial-time reversible -/

/-- Auxiliary carry-tracking pass for LSB-first 2's-complement negation: preserves bits up to and
including the first `true` bit, and flips all strictly higher bits. -/
@[expose] def twosCompNegAux : Bool → List Bool → List Bool
  | _, [] => []
  | false, b :: rest => b :: twosCompNegAux b rest
  | true, b :: rest => (!b) :: twosCompNegAux true rest

/-- 2's-complement negation on LSB-first binary strings (`x ↦ -x mod 2 ^ x.length`), fixing `0`
and `2 ^ (n - 1)` (the unique two self-negating `n`-bit values). -/
@[expose] def twosCompNeg (x : List Bool) : List Bool :=
  twosCompNegAux false x

@[simp] theorem length_twosCompNegAux (seen : Bool) (x : List Bool) :
    (twosCompNegAux seen x).length = x.length := by
  induction x generalizing seen with
  | nil => rfl
  | cons b rest ih => cases seen <;> simp [twosCompNegAux, ih]

@[simp] theorem length_twosCompNeg (x : List Bool) : (twosCompNeg x).length = x.length :=
  length_twosCompNegAux false x

theorem twosCompNegAux_involutive (seen : Bool) (x : List Bool) :
    twosCompNegAux seen (twosCompNegAux seen x) = x := by
  induction x generalizing seen with
  | nil => rfl
  | cons b rest ih =>
    cases seen
    · simp [twosCompNegAux, ih]
    · simp [twosCompNegAux, ih]

theorem twosCompNeg_involutive : Function.Involutive twosCompNeg :=
  twosCompNegAux_involutive false

/-- Semantic verification: `twosCompNeg x` computes `-ofBits x mod 2 ^ x.length`. -/
theorem ofBits_twosCompNeg (x : List Bool) :
    (ofBits (twosCompNeg x) + ofBits x) % 2 ^ x.length = 0 := by
  have hcons : ∀ (b : Bool) (l : List Bool), ofBits (b :: l) = 2 * ofBits l + b.toNat := by
    intro b l; cases b <;> simp [ofBits]
  have haux : ∀ (seen : Bool) (l : List Bool),
      ofBits (twosCompNegAux seen l) + ofBits l =
        if seen then 2 ^ l.length - 1
        else if l.any id then 2 ^ l.length else 0 := by
    intro seen l
    induction l generalizing seen with
    | nil => cases seen <;> simp [twosCompNegAux, ofBits]
    | cons b rest ih =>
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      cases seen
      · cases b
        · have h := ih false
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          simp only [twosCompNegAux, hcons, Bool.toNat_false,
            Bool.false_eq_true, ↓reduceIte, List.any_cons, id_eq, Bool.false_or,
            List.length_cons, pow_succ']
          split_ifs at h ⊢ <;> omega
        · have h := ih true
          simp only [↓reduceIte] at h
          simp only [twosCompNegAux, hcons, Bool.toNat_true, Bool.false_eq_true,
            ↓reduceIte, List.any_cons, id_eq, Bool.true_or, List.length_cons, pow_succ']
          omega
      · cases b
        · have h := ih true
          simp only [↓reduceIte] at h
          simp only [twosCompNegAux, Bool.not_false, hcons, Bool.toNat_true, Bool.toNat_false,
            ↓reduceIte, List.length_cons, pow_succ']
          omega
        · have h := ih true
          simp only [↓reduceIte] at h
          simp only [twosCompNegAux, Bool.not_true, hcons, Bool.toNat_true, Bool.toNat_false,
            ↓reduceIte, List.length_cons, pow_succ']
          omega
  have h := haux false x
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [twosCompNeg, h]
  split_ifs <;> simp

/-- `twosCompNeg` is a polynomial-time invertible bijection. -/
theorem twosCompNeg_isPolyTimeInvertibleBijection :
    IsPolyTimeInvertibleBijection twosCompNeg := by
  have hchar : ∀ (x : List Bool),
      twosCompNeg x = (List.range x.length).map (fun i =>
        if (x.take i).any id then !(x.getD i false) else x.getD i false) := by
    have haux : ∀ (seen : Bool) (l : List Bool) (j : ℕ) (hj : j < l.length),
        (twosCompNegAux seen l)[j]'(by simpa using hj) =
          if seen || (l.take j).any id then !(l.getD j false) else l.getD j false := by
      intro seen l
      induction l generalizing seen with
      | nil => intro j hj; simp at hj
      | cons b rest ih =>
        intro j hj
        cases j with
        | zero =>
          cases seen <;> simp [twosCompNegAux, List.getD_eq_getElem?_getD]
        | succ k =>
          simp only [List.length_cons] at hj
          cases seen
          · simp only [twosCompNegAux, List.getElem_cons_succ, ih b k (by omega),
              Bool.false_or, List.take_succ_cons, List.any_cons, id_eq]
            simp [List.getD_eq_getElem?_getD]
          · simp only [twosCompNegAux, List.getElem_cons_succ, ih true k (by omega),
              Bool.true_or, ↓reduceIte]
            simp [List.getD_eq_getElem?_getD]
    intro x
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    simp only [length_twosCompNeg] at hj₁
    simp only [List.getElem_map, List.getElem_range]
    simpa [twosCompNeg] using haux false x j hj₁
  have hpt : ComputableInPolyTime twosCompNeg encBits encBits := by
    have hrange : ComputableInPolyTime (fun x : List Bool => List.range x.length)
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp ComputableInPolyTime.length_bits
    have hbody : ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          if (p.1.take p.2).any id then !(p.1.getD p.2 false) else p.1.getD p.2 false)
        (encPair encBits encUnary) encBool := by
      let E := encPair encBits encUnary
      have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) E encBits := .fst _ _
      have hiU : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) E encUnary := .snd _ _
      have htake : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.take p.2) E encBits :=
        ComputableInPolyTime.bitsTakeWithInput hx hiU
      have hany : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1.take p.2).any id) E encBool :=
        ComputableInPolyTime.anyWithInput (ComputableInPolyTime.bitsToList.comp htake)
          (.snd _ _)
      have hget : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false) E encBool :=
        ComputableInPolyTime.bitsGetDWithInput hx hiU false
      exact hany.ite (ComputableInPolyTime.bool_not.comp hget) hget
    exact (ComputableInPolyTime.mapToBitsWithInput
      (f := fun x i => if (x.take i).any id then !(x.getD i false) else x.getD i false)
      hrange hbody).of_enc_eq fun x => by
      simp [encBits_apply, hchar x]
  exact ⟨⟨⟨length_twosCompNeg, twosCompNeg_involutive.bijective⟩, hpt⟩,
    twosCompNeg, twosCompNeg_involutive.leftInverse, twosCompNeg_involutive.rightInverse, hpt⟩

/-- The permutation on `Fin n → Bool` given by 2's-complement negation. -/
@[expose] def twosCompNegPerm (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun x i =>
    (twosCompNeg (List.ofFn x)).getD i.val false
  have hinv : Function.Involutive φ := by
    intro x; funext i
    have h1 : List.ofFn (φ x) = twosCompNeg (List.ofFn x) := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp [φ, List.getD_eq_getElem?_getD]
    dsimp only [φ]
    rw [h1, twosCompNeg_involutive]
    simp [List.getD_eq_getElem?_getD, i.isLt]
  hinv.toPerm φ

/-- Sign of an involution on a finite type: `(-1) ^ (number of swapped pairs)`. -/
private theorem sign_involutive_eq {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (hinv : π * π = 1) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ ((Fintype.card α - (Finset.univ.filter fun x => π x =
      x).card) / 2) := by
  have haux : ∀ (m : ℕ) (σ : Equiv.Perm α), σ * σ = 1 →
      (Finset.univ.filter fun x => σ x ≠ x).card = m →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (m / 2) ∧ 2 ∣ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro σ hσ hm
      by_cases h0 : m = 0
      · subst h0
        have h1 : σ = 1 := by
          ext x
          have hx : x ∉ Finset.univ.filter (fun y => σ y ≠ y) := by
            rw [Finset.card_eq_zero.mp hm]; exact Finset.notMem_empty _
          simpa using hx
        subst h1; simp
      · have hne : (Finset.univ.filter fun x => σ x ≠ x).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let b := σ a
        have hab : b ≠ a := ha
        have hba : σ b = a := by
          have := congrFun (congrArg DFunLike.coe hσ) a
          simpa [b] using this
        let τ := Equiv.swap a b * σ
        have hτ_inv : τ * τ = 1 := by
          ext x
          simp only [τ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          by_cases hxa : x = a
          · subst hxa; simp [b, Equiv.swap_apply_right]
          · by_cases hxb : x = b
            · subst hxb; simp [hba, b, Equiv.swap_apply_left]
            · have hσxa : σ x ≠ a := fun h => hxb (σ.injective (h.trans hba.symm))
              have hσxb : σ x ≠ b := fun h => hxa (σ.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne hσxa hσxb]
              have hσ2 : σ (σ x) = x := congrFun (congrArg DFunLike.coe hσ) x
              rw [hσ2, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        have hfilter : (Finset.univ.filter fun x => τ x ≠ x) =
            ((Finset.univ.filter fun x => σ x ≠ x).erase a).erase b := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          dsimp only [τ]
          rw [Equiv.Perm.mul_apply]
          by_cases hxa : x = a
          · subst hxa; simp [b]
          · by_cases hxb : x = b
            · subst hxb; simp [hba]
            · have hσxa : σ x ≠ a := fun h => hxb (σ.injective (h.trans hba.symm))
              have hσxb : σ x ≠ b := fun h => hxa (σ.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne hσxa hσxb]
              simp [hxa, hxb]
        have hbm : b ∈ (Finset.univ.filter fun x => σ x ≠ x).erase a := by
          simp [hab, hba, hab.symm]
        have ham : a ∈ Finset.univ.filter fun x => σ x ≠ x := by simp [ha]
        have hcard : (Finset.univ.filter fun x => τ x ≠ x).card = m - 2 := by
          rw [hfilter, Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem ham, hm]
          omega
        have hm2 : 2 ≤ m := by
          have : 2 ≤ (Finset.univ.filter fun x => σ x ≠ x).card := by
            have hsub : ({a, b} : Finset α) ⊆ Finset.univ.filter fun x => σ x ≠ x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ham
              · simp [hba, hab.symm]
            have h2 := Finset.card_le_card hsub
            rwa [Finset.card_pair hab.symm] at h2
          omega
        obtain ⟨hsignτ, hdvdτ⟩ := ih (m - 2) (by omega) τ hτ_inv hcard
        have hσ_eq : σ = Equiv.swap a b * τ := by
          simp [τ, ← mul_assoc]
        rw [hσ_eq, map_mul, Equiv.Perm.sign_swap hab.symm, hsignτ]
        refine ⟨?_, ?_⟩
        · have hm_div : m / 2 = (m - 2) / 2 + 1 := by omega
          rw [hm_div, pow_succ']
        · obtain ⟨k, hk⟩ := hdvdτ
          exact ⟨k + 1, by omega⟩
  have hcompl : (Finset.univ.filter fun x => π x ≠ x).card =
      Fintype.card α - (Finset.univ.filter fun x => π x = x).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x => π x = x)
    simp only [Finset.card_univ] at hsum
    have : (Finset.univ.filter fun x => ¬π x = x) = (Finset.univ.filter fun x => π x ≠ x) := rfl
    rw [this] at hsum
    omega
  exact (haux _ π hinv hcompl).1

/-- For `n > 1`, 2's-complement negation on `n` bits is an odd permutation. -/
theorem sign_twosCompNegPerm {n : ℕ} (hn : 1 < n) :
    Equiv.Perm.sign (twosCompNegPerm n) = -1 := by
  have hinv : twosCompNegPerm n * twosCompNegPerm n = 1 := by
    ext x i
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, twosCompNegPerm,
      Function.Involutive.coe_toPerm]
    have h1 : List.ofFn (fun j : Fin n => (twosCompNeg (List.ofFn x)).getD j.val false) =
        twosCompNeg (List.ofFn x) := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp [List.getD_eq_getElem?_getD]
    rw [h1, twosCompNeg_involutive]
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [sign_involutive_eq _ hinv]
  let z0 : Fin n → Bool := fun _ => false
  let z1 : Fin n → Bool := fun i => decide (i.val = n - 1)
  have hfix : (Finset.univ.filter fun x : Fin n → Bool => twosCompNegPerm n x = x) = {z0, z1} := by
    have hlist_fix : ∀ (l : List Bool),
        twosCompNeg l = l ↔ (∀ i < l.length - 1, l.getD i false = false) := by
      have haux_t : ∀ (l : List Bool), twosCompNegAux true l = l ↔ l = [] := by
        intro l; cases l with
        | nil => simp [twosCompNegAux]
        | cons b rest => simp [twosCompNegAux]
      intro l
      induction l with
      | nil => simp [twosCompNeg, twosCompNegAux]
      | cons b rest ih =>
        cases b
        · simp only [twosCompNeg, twosCompNegAux, List.cons.injEq, true_and]
          rw [show twosCompNegAux false rest = twosCompNeg rest from rfl, ih]
          constructor
          · intro h i hi
            cases i with
            | zero => rfl
            | succ k =>
              simp only [List.length_cons] at hi
              simpa [List.getD_eq_getElem?_getD] using h k (by omega)
          · intro h k hk
            have := h (k + 1) (by simp; omega)
            simpa [List.getD_eq_getElem?_getD] using this
        · simp only [twosCompNeg, twosCompNegAux, List.cons.injEq, true_and, haux_t]
          constructor
          · rintro rfl i hi; simp at hi
          · intro h
            cases rest with
            | nil => rfl
            | cons c cs =>
              have := h 0 (by simp)
              simp [List.getD_eq_getElem?_getD] at this
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hpeq : twosCompNegPerm n x = x ↔ twosCompNeg (List.ofFn x) = List.ofFn x := by
      constructor
      · intro h
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
        simp only [List.length_ofFn] at hj₂
        have hj := congrFun h ⟨j, hj₂⟩
        simp only [twosCompNegPerm, Function.Involutive.coe_toPerm] at hj
        rw [List.getElem_ofFn, ← hj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj₁, Option.getD_some]
      · intro h
        funext i
        simp only [twosCompNegPerm, Function.Involutive.coe_toPerm, h]
        simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hpeq, hlist_fix]
    constructor
    · intro h
      by_cases hlast : x ⟨n - 1, by omega⟩ = false
      · left; funext i
        by_cases hi : i.val < n - 1
        · have := h i.val (by simp; omega)
          simpa [List.getD_eq_getElem?_getD, i.isLt, z0] using this
        · have heq : i = ⟨n - 1, by omega⟩ :=
            Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
          simpa [heq, z0] using hlast
      · right; funext i
        by_cases hi : i.val < n - 1
        · have := h i.val (by simp; omega)
          have hne : i.val ≠ n - 1 := by omega
          simpa [List.getD_eq_getElem?_getD, i.isLt, z1, hne] using this
        · have heq : i = ⟨n - 1, by omega⟩ :=
            Fin.ext (show i.val = n - 1 by have := i.isLt; omega)
          have htrue : x ⟨n - 1, by omega⟩ = true := by
            cases h' : x ⟨n - 1, by omega⟩ <;> simp_all
          simp [heq, z1, htrue]
    · rintro (rfl | rfl) i hi
      · simp only [List.length_ofFn] at hi
        simp [z0, List.getD_eq_getElem?_getD, show i < n by omega]
      · simp only [List.length_ofFn] at hi
        have hne : i ≠ n - 1 := by omega
        simp [z1, List.getD_eq_getElem?_getD, show i < n by omega, hne]
  have hz01 : z0 ≠ z1 := by
    intro h
    have := congrFun h ⟨n - 1, by omega⟩
    simp [z0, z1] at this
  rw [hfix, Finset.card_pair hz01, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hodd : Odd ((2 ^ n - 2) / 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    rw [hpow]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hdiv : (4 * 2 ^ m - 2) / 2 = 2 * (2 ^ m - 1) + 1 := by omega
    rw [hdiv]
    exact ⟨2 ^ m - 1, rfl⟩
  exact hodd.neg_one_pow

/-- **Observation 1 (`obs:non-universal`)**: For every `n > 1`, no `n`-input `n`-output reversible
logic circuit with gates of arity `< n` can compute 2's-complement negation on `n` bits.
Consequently, 2's-complement negation is a polynomial-time invertible bijection that is not a
polynomial-time reversible function. -/
theorem obs_non_universal :
    (∀ n : ℕ, 1 < n → ∀ c : RevCircuit n, (∀ g ∈ c, g.arity < n) →
      c.evalPerm ≠ twosCompNegPerm n) ∧
    IsPolyTimeInvertibleBijection twosCompNeg ∧
    ¬ IsPolyTimeReversible twosCompNeg := by
  refine ⟨fun n hn c hc =>
      odd_perm_not_computable_by_smaller_arity (twosCompNegPerm n) (sign_twosCompNegPerm hn) c hc,
    twosCompNeg_isPolyTimeInvertibleBijection, ?_⟩
  rintro ⟨_, C, _, hwf, heval⟩
  have h4 : (1 : ℕ) < 4 := by decide
  let rc : RevCircuit 4 := toRevCircuit (C 4) (hwf 4)
  have harity : ∀ g ∈ rc, g.arity < 4 := fun g hg =>
    Nat.lt_of_le_of_lt (toRevCircuit_arity_le (C 4) (hwf 4) g hg) (by decide)
  have heq : rc.evalPerm = twosCompNegPerm 4 := by
    ext x i
    have hlist : List.ofFn (rc.evalPerm x) = evalRevCircuit (C 4) (List.ofFn x) :=
      evalPerm_toRevCircuit (C 4) (hwf 4) x
    have hfx : evalRevCircuit (C 4) (List.ofFn x) = twosCompNeg (List.ofFn x) := by
      simpa using heval (List.ofFn x)
    rw [hfx] at hlist
    have hget := congrArg (fun l => l.getD i.val false) hlist
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn] at hget
    simpa [twosCompNegPerm, Function.Involutive.coe_toPerm] using hget
  exact odd_perm_not_computable_by_smaller_arity (twosCompNegPerm 4)
    (sign_twosCompNegPerm h4) rc harity heq

end Papers.arxiv_2112_11607
