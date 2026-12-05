module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Mukherjee, "A Grover search-based
   algorithm for the list coloring problem", arXiv:2108.09061, https://arxiv.org/abs/2108.09061,
   DOI: https://doi.org/10.1109/TQE.2022.3151137. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Controlled NOT Gates, Register Partitioning, and Phase Kickback

This module provides the quantum gate and register infrastructure for the formalization of
Sayan Mukherjee's *"A Grover search-based algorithm for the list coloring problem"*
(`arXiv:2108.09061`), built directly on `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate`,
`Cslib.Quantum.Qubits`, and `Cslib.Quantum.measureProb` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2108_09061.CtrlPattern`: a multi-control pattern on `ℓ` control qubits
  (`none` = wildcard, `some true` = positive control `1`, `some false` = anticontrol `0`),
  together with `arity`, `matchesBits`, and `CtrlPattern.gate : Cslib.Quantum.Gate (ℓ + 1)`.
* `Papers.arxiv_2108_09061.ctrlNotCircuit`: a circuit of multi-controlled NOT gates targeting a
  common qubit.
* `Papers.arxiv_2108_09061.searchEmb`, `ancillaEmb`, `phaseEmb`, `searchPhaseEmb`,
  `ancillaPhaseEmb`, `regBits`: partitioning an `(n + a + 1)`-qubit register into `n` search
  qubits, `a` ancilla qubits, and `1` phase-kickback ancilla qubit.
* `Papers.arxiv_2108_09061.ketMinusState`: the state `|x⟩_n ⊗ |y⟩_a ⊗ |−⟩`.
* `Papers.arxiv_2108_09061.searchOutcomeSet`: the set of `(n + a + 1)`-qubit measurement outcomes
  whose search register lies in a target subset `T`.

## Main results

* `CtrlPattern.eval_placedGate_ket`: exact computational-basis action of a placed multi-controlled
  NOT gate.
* `eval_ctrlNotCircuit_ket` and `eval_ctrlNotCircuit_involutive`: parity action and self-inverse
  property of circuits made of multi-controlled NOT gates with a shared target.
* `eval_phaseInitCircuit_ket`: `H` followed by `Z` on the phase qubit prepares
  `|x⟩_n ⊗ |y⟩_a ⊗ |−⟩`.
* `eval_placedGate_ctrlPattern_ketMinusState` and `eval_ctrlNotCircuit_ketMinusState`: phase
  kickback on the `|−⟩` ancilla slice.
* `eval_place_search_ketMinusState`: action of a search-register unitary on `ketMinusState`.
* `measureProb_searchOutcomeSet_sum_ketMinusState`: measuring the search register of a superposition
  `∑ x, c x • ketMinusState x y` yields `T` with probability `∑ x ∈ T, ‖c x‖ ^ 2`.
-/

public section

namespace Papers.arxiv_2108_09061

open Cslib.Quantum Finset Matrix

/-! ### Multi-control patterns and gates -/

/-- A multi-control pattern on `ℓ` control wires: `mask i = none` leaves wire `i` unconstrained,
`some true` places a positive control (`1`), and `some false` places an anticontrol (`0`). -/
@[ext]
public structure CtrlPattern (ℓ : ℕ) where
  /-- Control specification per wire. -/
  mask : Fin ℓ → Option Bool
  deriving DecidableEq

/-- Canonical equivalence between `CtrlPattern ℓ` and `Fin ℓ → Option Bool`. -/
def ctrlPatternEquiv (ℓ : ℕ) : CtrlPattern ℓ ≃ (Fin ℓ → Option Bool) where
  toFun p := p.mask
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCtrlPattern (ℓ : ℕ) : Fintype (CtrlPattern ℓ) :=
  Fintype.ofEquiv (Fin ℓ → Option Bool) (ctrlPatternEquiv ℓ).symm

namespace CtrlPattern

variable {ℓ : ℕ}

/-- The number of active controls (`|J|`) in a control pattern. -/
def arity (p : CtrlPattern ℓ) : ℕ :=
  (Finset.univ.filter fun i : Fin ℓ => (p.mask i).isSome).card

/-- Semantic characterization of `CtrlPattern.arity`. -/
theorem arity_eq_card_filter (p : CtrlPattern ℓ) :
    p.arity = (Finset.univ.filter fun i : Fin ℓ => (p.mask i).isSome).card := by
  rfl

/-- Whether a bit string `x : Fin ℓ → Bool` satisfies all active controls of `p`. -/
def matchesBits (p : CtrlPattern ℓ) (x : Fin ℓ → Bool) : Bool :=
  decide (∀ i : Fin ℓ, ∀ b : Bool, p.mask i = some b → x i = b)

/-- Semantic characterization of `CtrlPattern.matchesBits`. -/
theorem matchesBits_eq_true_iff (p : CtrlPattern ℓ) (x : Fin ℓ → Bool) :
    p.matchesBits x = true ↔ ∀ i : Fin ℓ, ∀ b : Bool, p.mask i = some b → x i = b := by
  simp [matchesBits]

/-- The all-anticontrol pattern matching only the all-zero bit string. -/
def allZero (n : ℕ) : CtrlPattern n := ⟨fun _ => some false⟩

/-- The all-positive-control pattern matching only the all-one bit string. -/
def allOne (n : ℕ) : CtrlPattern n := ⟨fun _ => some true⟩

/-- The full pattern matching a single bit string `x`. -/
def full (x : Fin ℓ → Bool) : CtrlPattern ℓ := ⟨fun i => some (x i)⟩

@[simp]
theorem arity_allZero (n : ℕ) : (allZero n).arity = n := by
  simp [arity, allZero]

@[simp]
theorem arity_allOne (n : ℕ) : (allOne n).arity = n := by
  simp [arity, allOne]

@[simp]
theorem arity_full (x : Fin ℓ → Bool) : (full x).arity = ℓ := by
  simp [arity, full]

theorem arity_le (p : CtrlPattern ℓ) : p.arity ≤ ℓ := by
  simpa [arity] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ))
    (fun i => (p.mask i).isSome)

theorem matchesBits_allZero_iff (x : Fin ℓ → Bool) :
    (allZero ℓ).matchesBits x = true ↔ x = fun _ => false := by
  rw [matchesBits_eq_true_iff]
  constructor
  · intro h
    funext i
    exact h i false rfl
  · rintro rfl i b hb
    exact Option.some.inj hb

theorem matchesBits_allOne_iff (x : Fin ℓ → Bool) :
    (allOne ℓ).matchesBits x = true ↔ x = fun _ => true := by
  rw [matchesBits_eq_true_iff]
  constructor
  · intro h
    funext i
    exact h i true rfl
  · rintro rfl i b hb
    exact Option.some.inj hb

theorem matchesBits_full_iff (t x : Fin ℓ → Bool) :
    (full t).matchesBits x = true ↔ x = t := by
  rw [matchesBits_eq_true_iff]
  constructor
  · intro h
    funext i
    exact h i (t i) rfl
  · rintro rfl i b hb
    exact Option.some.inj hb

/-- Classical reversible bit-flip action of `p` on `ℓ` controls and `1` target at `Fin.last ℓ`. -/
def flipTarget (p : CtrlPattern ℓ) (z : Fin (ℓ + 1) → Bool) : Fin (ℓ + 1) → Bool :=
  Function.update z (Fin.last ℓ) (Bool.xor (z (Fin.last ℓ)) (p.matchesBits (z ∘ Fin.castSucc)))

theorem flipTarget_castSucc (p : CtrlPattern ℓ) (z : Fin (ℓ + 1) → Bool) (i : Fin ℓ) :
    p.flipTarget z i.castSucc = z i.castSucc := by
  simp [flipTarget, Fin.castSucc_ne_last]

theorem flipTarget_last (p : CtrlPattern ℓ) (z : Fin (ℓ + 1) → Bool) :
    p.flipTarget z (Fin.last ℓ) = Bool.xor (z (Fin.last ℓ)) (p.matchesBits (z ∘ Fin.castSucc)) := by
  simp [flipTarget]

theorem flipTarget_involutive (p : CtrlPattern ℓ) : Function.Involutive p.flipTarget := by
  intro z
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hcomp : p.flipTarget z ∘ Fin.castSucc = z ∘ Fin.castSucc := by
      funext j
      exact p.flipTarget_castSucc z j
    rw [flipTarget_last, flipTarget_last, hcomp]
    cases z (Fin.last ℓ) <;> cases p.matchesBits (z ∘ Fin.castSucc) <;> rfl
  · intro j
    rw [flipTarget_castSucc, flipTarget_castSucc]

/-- The `(ℓ + 1)`-qubit multi-controlled NOT unitary gate defined by control pattern `p`,
with controls on `0, …, ℓ - 1` and target on qubit `ℓ`. -/
noncomputable def gate (p : CtrlPattern ℓ) : Gate (ℓ + 1) :=
  Gate.ofInvolutive p.flipTarget p.flipTarget_involutive

/-- A placed multi-controlled NOT gate on an `N`-qubit register along wire embedding `A`. -/
noncomputable def placedGate {N : ℕ} (p : CtrlPattern ℓ) (A : Fin (ℓ + 1) ↪ Fin N) :
    PlacedGate N :=
  PlacedGate.mk (ℓ + 1) p.gate A

/-- **Computational-basis action of a placed multi-controlled NOT gate**: it flips the target
wire `A (Fin.last ℓ)` iff the control wires `A ∘ Fin.castSucc` match `p`. -/
theorem eval_placedGate_ket {N : ℕ} (p : CtrlPattern ℓ) (A : Fin (ℓ + 1) ↪ Fin N)
    (z : Fin N → Bool) :
    (p.placedGate A).eval (ket z) =
      ket (Function.update z (A (Fin.last ℓ))
        (Bool.xor (z (A (Fin.last ℓ))) (p.matchesBits (fun i => z (A i.castSucc))))) := by
  rw [placedGate, gate, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : ∃ k : Fin (ℓ + 1), A k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    refine Fin.lastCases ?_ ?_ k
    · simp only [Function.Involutive.coe_toPerm, Function.update_self]
      exact p.flipTarget_last (z ∘ A)
    · intro i
      have hne : A i.castSucc ≠ A (Fin.last ℓ) := fun h =>
        Fin.castSucc_ne_last i (A.injective h)
      simp only [Function.Involutive.coe_toPerm, Function.update_of_ne hne]
      exact p.flipTarget_castSucc (z ∘ A) i
  · rw [splitEquiv_symm_apply_of_not A _ _ j hj]
    have hne : j ≠ A (Fin.last ℓ) := fun h => hj ⟨Fin.last ℓ, h.symm⟩
    simp only [splitEquiv_apply_snd, Function.update_of_ne hne]

/-- Updating the target wire `A (Fin.last ℓ)` leaves all control wires `A i.castSucc` unchanged. -/
private theorem update_last_comp_castSucc {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N)
    (z : Fin N → Bool) (b : Bool) :
    (fun i : Fin ℓ => Function.update z (A (Fin.last ℓ)) b (A i.castSucc)) =
      fun i : Fin ℓ => z (A i.castSucc) := by
  funext i
  exact Function.update_of_ne (fun h => Fin.castSucc_ne_last i (A.injective h)) _ _

/-- Every placed multi-controlled NOT gate is its own inverse. -/
theorem eval_placedGate_involutive {N : ℕ} (p : CtrlPattern ℓ) (A : Fin (ℓ + 1) ↪ Fin N)
    (ψ : Qubits N) : (p.placedGate A).eval ((p.placedGate A).eval ψ) = ψ := by
  rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [eval_placedGate_ket, eval_placedGate_ket]
  congr 1
  rw [update_last_comp_castSucc, Function.update_self, Function.update_idem]
  have hxor : Bool.xor (Bool.xor (z (A (Fin.last ℓ))) (p.matchesBits (fun i => z (A i.castSucc))))
      (p.matchesBits (fun i => z (A i.castSucc))) = z (A (Fin.last ℓ)) := by
    cases z (A (Fin.last ℓ)) <;> cases p.matchesBits (fun i => z (A i.castSucc)) <;> rfl
  rw [hxor, Function.update_eq_self]

end CtrlPattern

/-- The XOR parity of how many patterns in `ps` match the bit string `x`. -/
def patternParity {ℓ : ℕ} (ps : List (CtrlPattern ℓ)) (x : Fin ℓ → Bool) : Bool :=
  ps.foldl (fun acc p => Bool.xor acc (p.matchesBits x)) false

@[simp]
theorem patternParity_nil {ℓ : ℕ} (x : Fin ℓ → Bool) :
    patternParity ([] : List (CtrlPattern ℓ)) x = false := by
  rfl

theorem patternParity_cons {ℓ : ℕ} (p : CtrlPattern ℓ) (ps : List (CtrlPattern ℓ))
    (x : Fin ℓ → Bool) :
    patternParity (p :: ps) x = Bool.xor (p.matchesBits x) (patternParity ps x) := by
  have hfold : ∀ (init : Bool) (l : List (CtrlPattern ℓ)),
      l.foldl (fun acc q => Bool.xor acc (q.matchesBits x)) init =
        Bool.xor init (l.foldl (fun acc q => Bool.xor acc (q.matchesBits x)) false) := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons q l ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (Bool.xor init (q.matchesBits x)), ih (q.matchesBits x), Bool.xor_assoc]
  simpa [patternParity] using hfold (p.matchesBits x) ps

theorem patternParity_append {ℓ : ℕ} (ps qs : List (CtrlPattern ℓ)) (x : Fin ℓ → Bool) :
    patternParity (ps ++ qs) x = Bool.xor (patternParity ps x) (patternParity qs x) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.cons_append, patternParity_cons, patternParity_cons, ih, Bool.xor_assoc]

/-- The parity `patternParity ps x` matches the mod-2 count of matching patterns in `ps`. -/
theorem patternParity_eq_decide_zmod {ℓ : ℕ} (ps : List (CtrlPattern ℓ)) (x : Fin ℓ → Bool) :
    patternParity ps x = decide (((ps.countP fun p => p.matchesBits x) : ZMod 2) = 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [patternParity_cons, ih, List.countP_cons]
    cases hp : p.matchesBits x
    · simp
    · simp only [Nat.cast_add, Bool.true_xor]
      generalize ((ps.countP fun q => q.matchesBits x) : ZMod 2) = c
      fin_cases c <;> decide

/-- A quantum circuit consisting of a sequence of multi-controlled NOT gates sharing the same
wire embedding `A` (same control block and same target wire). -/
noncomputable def ctrlNotCircuit {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N)
    (ps : List (CtrlPattern ℓ)) : Circuit N :=
  ps.map fun p => p.placedGate A

@[simp]
theorem ctrlNotCircuit_nil {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N) :
    ctrlNotCircuit A ([] : List (CtrlPattern ℓ)) = [] := by
  rfl

@[simp]
theorem ctrlNotCircuit_cons {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N)
    (p : CtrlPattern ℓ) (ps : List (CtrlPattern ℓ)) :
    ctrlNotCircuit A (p :: ps) = p.placedGate A :: ctrlNotCircuit A ps := by
  rfl

theorem ctrlNotCircuit_append {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N)
    (ps qs : List (CtrlPattern ℓ)) :
    ctrlNotCircuit A (ps ++ qs) = ctrlNotCircuit A ps ++ ctrlNotCircuit A qs := by
  simp [ctrlNotCircuit]

/-- **Computational-basis action of a multi-controlled NOT circuit**: it flips the target qubit
iff an odd number of patterns in `ps` match the control qubits. -/
theorem eval_ctrlNotCircuit_ket {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N)
    (ps : List (CtrlPattern ℓ)) (z : Fin N → Bool) :
    Circuit.eval (ctrlNotCircuit A ps) (ket z) =
      ket (Function.update z (A (Fin.last ℓ))
        (Bool.xor (z (A (Fin.last ℓ))) (patternParity ps (fun i => z (A i.castSucc))))) := by
  induction ps generalizing z with
  | nil =>
    simp [Function.update_eq_self]
  | cons p ps ih =>
    rw [ctrlNotCircuit_cons, Circuit.eval_cons, p.eval_placedGate_ket, ih]
    congr 1
    rw [CtrlPattern.update_last_comp_castSucc, Function.update_self, Function.update_idem,
      patternParity_cons, Bool.xor_assoc]

/-- Running any multi-controlled NOT circuit twice on the same wires is the identity. -/
theorem eval_ctrlNotCircuit_involutive {ℓ N : ℕ} (A : Fin (ℓ + 1) ↪ Fin N)
    (ps : List (CtrlPattern ℓ)) (ψ : Qubits N) :
    Circuit.eval (ctrlNotCircuit A ps) (Circuit.eval (ctrlNotCircuit A ps) ψ) = ψ := by
  rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [eval_ctrlNotCircuit_ket, eval_ctrlNotCircuit_ket]
  congr 1
  rw [CtrlPattern.update_last_comp_castSucc, Function.update_self, Function.update_idem]
  have hxor : Bool.xor (Bool.xor (z (A (Fin.last ℓ)))
      (patternParity ps (fun i => z (A i.castSucc))))
      (patternParity ps (fun i => z (A i.castSucc))) = z (A (Fin.last ℓ)) := by
    cases z (A (Fin.last ℓ)) <;> cases patternParity ps (fun i => z (A i.castSucc)) <;> rfl
  rw [hxor, Function.update_eq_self]

/-! ### Partitioning an `(n + a + 1)`-qubit register -/

/-- Embedding of the `n` search qubits into an `(n + a + 1)`-qubit register. -/
def searchEmb (n a : ℕ) : Fin n ↪ Fin (n + a + 1) where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Embedding of the `a` ancilla qubits into an `(n + a + 1)`-qubit register. -/
def ancillaEmb (n a : ℕ) : Fin a ↪ Fin (n + a + 1) where
  toFun j := ⟨n + j.val, by omega⟩
  inj' i j h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega)

/-- Index of the phase-kickback ancilla qubit `q*` in an `(n + a + 1)`-qubit register. -/
def phaseWire (n a : ℕ) : Fin (n + a + 1) :=
  Fin.last (n + a)

/-- Single-wire embedding of the phase-kickback ancilla qubit `q*`. -/
def phaseEmb (n a : ℕ) : Fin 1 ↪ Fin (n + a + 1) where
  toFun _ := phaseWire n a
  inj' i j _ := Subsingleton.elim i j

@[simp]
theorem searchEmb_val (n a : ℕ) (i : Fin n) : (searchEmb n a i).val = i.val := by
  rfl

@[simp]
theorem ancillaEmb_val (n a : ℕ) (j : Fin a) : (ancillaEmb n a j).val = n + j.val := by
  rfl

@[simp]
theorem phaseWire_val (n a : ℕ) : (phaseWire n a).val = n + a := by
  rfl

@[simp]
theorem phaseEmb_apply (n a : ℕ) (i : Fin 1) : phaseEmb n a i = phaseWire n a := by
  rfl

/-- Embedding of the `n` search qubits followed by the phase-kickback qubit `q*`. -/
def searchPhaseEmb (n a : ℕ) : Fin (n + 1) ↪ Fin (n + a + 1) where
  toFun := Fin.lastCases (phaseWire n a) (searchEmb n a)
  inj' := by
    intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hv := congrArg Fin.val h
        simp only [phaseWire_val, searchEmb_val] at hv
        omega
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hv := congrArg Fin.val h
        simp only [phaseWire_val, searchEmb_val] at hv
        omega
      | cast j' =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc ((searchEmb n a).injective h)

/-- Embedding of the `a` ancilla qubits followed by the phase-kickback qubit `q*`. -/
def ancillaPhaseEmb (n a : ℕ) : Fin (a + 1) ↪ Fin (n + a + 1) where
  toFun := Fin.lastCases (phaseWire n a) (ancillaEmb n a)
  inj' := by
    intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hv := congrArg Fin.val h
        simp only [phaseWire_val, ancillaEmb_val] at hv
        omega
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hv := congrArg Fin.val h
        simp only [phaseWire_val, ancillaEmb_val] at hv
        omega
      | cast j' =>
        simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc ((ancillaEmb n a).injective h)

@[simp]
theorem searchPhaseEmb_castSucc (n a : ℕ) (i : Fin n) :
    searchPhaseEmb n a i.castSucc = searchEmb n a i := by
  change Fin.lastCases (phaseWire n a) (searchEmb n a) i.castSucc = searchEmb n a i
  exact Fin.lastCases_castSucc i

@[simp]
theorem searchPhaseEmb_last (n a : ℕ) :
    searchPhaseEmb n a (Fin.last n) = phaseWire n a := by
  change Fin.lastCases (phaseWire n a) (searchEmb n a) (Fin.last n) = phaseWire n a
  exact Fin.lastCases_last

@[simp]
theorem ancillaPhaseEmb_castSucc (n a : ℕ) (j : Fin a) :
    ancillaPhaseEmb n a j.castSucc = ancillaEmb n a j := by
  change Fin.lastCases (phaseWire n a) (ancillaEmb n a) j.castSucc = ancillaEmb n a j
  exact Fin.lastCases_castSucc j

@[simp]
theorem ancillaPhaseEmb_last (n a : ℕ) :
    ancillaPhaseEmb n a (Fin.last a) = phaseWire n a := by
  change Fin.lastCases (phaseWire n a) (ancillaEmb n a) (Fin.last a) = phaseWire n a
  exact Fin.lastCases_last

/-- Combine search bits `x`, ancilla bits `y`, and phase bit `b` into an `(n + a + 1)`-bit
string. -/
def regBits {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool) :
    Fin (n + a + 1) → Bool :=
  fun k =>
    if hk : k.val < n then x ⟨k.val, hk⟩
    else if hk' : k.val < n + a then y ⟨k.val - n, by omega⟩
    else b

@[simp]
theorem regBits_searchEmb {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool) (i : Fin n) :
    regBits x y b (searchEmb n a i) = x i := by
  simp [regBits, searchEmb_val, i.isLt]

@[simp]
theorem regBits_ancillaEmb {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool)
    (j : Fin a) : regBits x y b (ancillaEmb n a j) = y j := by
  have h1 : ¬ (n + j.val < n) := by omega
  have h2 : n + j.val < n + a := by omega
  simp [regBits, ancillaEmb_val, h1, h2]

@[simp]
theorem regBits_phaseWire {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool) :
    regBits x y b (phaseWire n a) = b := by
  have h1 : ¬ (n + a < n) := by omega
  simp [regBits, phaseWire_val, h1]

theorem regBits_comp_searchEmb {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool) :
    regBits x y b ∘ searchEmb n a = x := by
  funext i; exact regBits_searchEmb x y b i

theorem regBits_comp_ancillaEmb {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) (b : Bool) :
    regBits x y b ∘ ancillaEmb n a = y := by
  funext j; exact regBits_ancillaEmb x y b j

theorem regBits_eq_iff {n a : ℕ} {x₁ x₂ : Fin n → Bool} {y₁ y₂ : Fin a → Bool} {b₁ b₂ : Bool} :
    regBits x₁ y₁ b₁ = regBits x₂ y₂ b₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext i
      simpa using congrFun h (searchEmb n a i)
    · funext j
      simpa using congrFun h (ancillaEmb n a j)
    · simpa using congrFun h (phaseWire n a)
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Splitting equivalence `(Fin (n + a + 1) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) × Bool`. -/
def regBitsEquiv (n a : ℕ) :
    (Fin (n + a + 1) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) × Bool where
  toFun z := (z ∘ searchEmb n a, z ∘ ancillaEmb n a, z (phaseWire n a))
  invFun t := regBits t.1 t.2.1 t.2.2
  left_inv z := by
    funext k
    simp only [regBits, Function.comp_apply]
    split_ifs with h1 h2
    · congr 1
    · congr 1
      exact Fin.ext (by simp; omega)
    · congr 1
      exact Fin.ext (by
        have hk := k.isLt
        simp only [phaseWire_val]
        omega)
  right_inv t := by
    rcases t with ⟨x, y, b⟩
    simp [regBits_comp_searchEmb, regBits_comp_ancillaEmb, regBits_phaseWire]

theorem regBits_of_split {n a : ℕ} (z : Fin (n + a + 1) → Bool) :
    regBits (z ∘ searchEmb n a) (z ∘ ancillaEmb n a) (z (phaseWire n a)) = z :=
  (regBitsEquiv n a).left_inv z

theorem update_regBits_phaseWire {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool)
    (b b' : Bool) :
    Function.update (regBits x y b) (phaseWire n a) b' = regBits x y b' := by
  funext k
  by_cases hk : k = phaseWire n a
  · subst hk
    simp
  · rw [Function.update_of_ne hk]
    have hlt : k.val < n + a := by
      have h1 := k.isLt
      have h2 : k.val ≠ n + a := fun hv => hk (Fin.ext hv)
      omega
    simp only [regBits, hlt, ↓reduceDIte]

/-- The `(n + a + 1)`-qubit state `|x⟩_n ⊗ |y⟩_a ⊗ |−⟩` with phase ancilla in `|−⟩`. -/
noncomputable def ketMinusState {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) :
    Qubits (n + a + 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (regBits x y false) - ket (regBits x y true))

theorem ketMinusState_apply {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool)
    (z : Fin (n + a + 1) → Bool) :
    (ketMinusState x y).ofLp z =
      if z ∘ searchEmb n a = x ∧ z ∘ ancillaEmb n a = y then
        (if z (phaseWire n a) then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  have hinv : regBits (z ∘ searchEmb n a) (z ∘ ancillaEmb n a) (z (phaseWire n a)) = z :=
    regBits_of_split z
  simp only [ketMinusState, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
    ket_apply, smul_eq_mul]
  rw [← hinv]
  simp only [regBits_comp_searchEmb, regBits_comp_ancillaEmb, regBits_phaseWire, regBits_eq_iff]
  by_cases hx : z ∘ searchEmb n a = x <;> by_cases hy : z ∘ ancillaEmb n a = y
  · cases z (phaseWire n a) <;> simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- Every `ketMinusState x y` is a unit vector. -/
theorem norm_ketMinusState {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) :
    ‖ketMinusState x y‖ = 1 := by
  have hsq : ‖ketMinusState x y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← (regBitsEquiv n a).symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hterm : ∀ x' : Fin n → Bool, ∀ y' : Fin a → Bool,
        ‖(ketMinusState x y).ofLp ((regBitsEquiv n a).symm (x', y', true))‖ ^ 2 +
          ‖(ketMinusState x y).ofLp ((regBitsEquiv n a).symm (x', y', false))‖ ^ 2 =
          if x' = x ∧ y' = y then 1 else 0 := by
      intro x' y'
      change ‖(ketMinusState x y).ofLp (regBits x' y' true)‖ ^ 2 +
          ‖(ketMinusState x y).ofLp (regBits x' y' false)‖ ^ 2 = _
      simp only [ketMinusState_apply, regBits_comp_searchEmb, regBits_comp_ancillaEmb,
        regBits_phaseWire]
      by_cases h : x' = x ∧ y' = y
      · simp only [h, and_self, ↓reduceIte, Bool.false_eq_true, neg_mul, one_mul, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
          inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_eq_single x]
    · simp [Finset.sum_ite_eq']
    · intro x' _ hne
      exact Finset.sum_eq_zero fun y' _ => by simp [hne]
    · simp
  nlinarith [norm_nonneg (ketMinusState x y)]

/-- Circuit preparing `|−⟩` on the phase-kickback qubit: `H` followed by `Z`. -/
noncomputable def phaseInitCircuit (n a : ℕ) : Circuit (n + a + 1) :=
  [PlacedGate.mk 1 Gate.hadamard (phaseEmb n a), PlacedGate.mk 1 Gate.pauliZ (phaseEmb n a)]

/-- Applying `H` then `Z` on the phase wire transforms `|x, y, 0⟩` into `|x, y, −⟩`. -/
theorem eval_phaseInitCircuit_ket {n a : ℕ} (x : Fin n → Bool) (y : Fin a → Bool) :
    Circuit.eval (phaseInitCircuit n a) (ket (regBits x y false)) = ketMinusState x y := by
  rw [phaseInitCircuit, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  have hH : (PlacedGate.mk 1 Gate.hadamard (phaseEmb n a)).eval (ket (regBits x y false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (regBits x y false) + ket (regBits x y true)) := by
    ext w
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hinv := regBits_of_split w
    have hiff : (∀ j, (¬∃ i : Fin 1, phaseEmb n a i = j) → w j = regBits x y false j) ↔
        w ∘ searchEmb n a = x ∧ w ∘ ancillaEmb n a = y := by
      constructor
      · intro h
        refine ⟨funext fun i => ?_, funext fun j => ?_⟩
        · have hne : ¬∃ k : Fin 1, phaseEmb n a k = searchEmb n a i := by
            rintro ⟨k, hk⟩
            have hv := congrArg Fin.val hk
            simp only [phaseEmb_apply, phaseWire_val, searchEmb_val] at hv
            omega
          simpa using h (searchEmb n a i) hne
        · have hne : ¬∃ k : Fin 1, phaseEmb n a k = ancillaEmb n a j := by
            rintro ⟨k, hk⟩
            have hv := congrArg Fin.val hk
            simp only [phaseEmb_apply, phaseWire_val, ancillaEmb_val] at hv
            omega
          simpa using h (ancillaEmb n a j) hne
      · rintro ⟨hx, hy⟩ j hj
        have hne : j ≠ phaseWire n a := fun h => hj ⟨0, h.symm⟩
        rw [← hinv, hx, hy]
        have hlt : j.val < n + a := by
          have h1 := j.isLt
          have h2 : j.val ≠ n + a := fun hv => hne (Fin.ext hv)
          omega
        simp only [regBits, hlt, ↓reduceDIte]
    rw [if_congr hiff rfl rfl]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
      smul_eq_mul, Gate.hadamard_apply, Function.comp_apply, phaseEmb_apply, regBits_phaseWire,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← hinv]
    simp only [regBits_comp_searchEmb, regBits_comp_ancillaEmb, regBits_eq_iff]
    by_cases h : w ∘ searchEmb n a = x ∧ w ∘ ancillaEmb n a = y
    · cases w (phaseWire n a) <;> simp [h]
    · have hf : ¬ (w ∘ searchEmb n a = x ∧ w ∘ ancillaEmb n a = y ∧
          w (phaseWire n a) = false) := fun ⟨hx, hy, _⟩ => h ⟨hx, hy⟩
      have ht : ¬ (w ∘ searchEmb n a = x ∧ w ∘ ancillaEmb n a = y ∧
          w (phaseWire n a) = true) := fun ⟨hx, hy, _⟩ => h ⟨hx, hy⟩
      simp only [h, hf, ht, ↓reduceIte, add_zero, mul_zero]
  rw [hH, map_smul, map_add]
  have hZ (b : Bool) :
      (PlacedGate.mk 1 Gate.pauliZ (phaseEmb n a)).eval (ket (regBits x y b)) =
        (if b then (-1 : ℂ) else 1) • ket (regBits x y b) := by
    ext w
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, Gate.pauliZ_apply,
      Function.comp_apply, phaseEmb_apply, regBits_phaseWire]
    by_cases hw : w = regBits x y b
    · subst hw
      simp [regBits_phaseWire]
    · simp only [hw, ↓reduceIte, mul_zero]
      split_ifs with h1 h2
      · exfalso
        apply hw
        funext j
        by_cases hj : j = phaseWire n a
        · subst hj
          simpa [regBits_phaseWire] using h2
        · exact h1 j (by rintro ⟨k, hk⟩; exact hj hk.symm)
      · exfalso
        apply hw
        funext j
        by_cases hj : j = phaseWire n a
        · subst hj
          simpa [regBits_phaseWire] using h2
        · exact h1 j (by rintro ⟨k, hk⟩; exact hj hk.symm)
      · rfl
      · rfl
  rw [hZ false, hZ true]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, ← sub_eq_add_neg]
  rfl

/-- **Phase kickback of a single placed multi-controlled NOT gate** targeting `phaseWire n a`. -/
theorem eval_placedGate_ctrlPattern_ketMinusState {ℓ n a : ℕ} (p : CtrlPattern ℓ)
    (A : Fin (ℓ + 1) ↪ Fin (n + a + 1)) (hA : A (Fin.last ℓ) = phaseWire n a)
    (x : Fin n → Bool) (y : Fin a → Bool) :
    (p.placedGate A).eval (ketMinusState x y) =
      (if p.matchesBits (fun i => regBits x y false (A i.castSucc)) then (-1 : ℂ) else 1) •
        ketMinusState x y := by
  have hctrl (b : Bool) :
      (fun i : Fin ℓ => regBits x y b (A i.castSucc)) =
        fun i : Fin ℓ => regBits x y false (A i.castSucc) := by
    funext i
    have hne : A i.castSucc ≠ phaseWire n a := by
      rw [← hA]
      exact fun h => Fin.castSucc_ne_last i (A.injective h)
    have hlt : (A i.castSucc).val < n + a := by
      have h1 := (A i.castSucc).isLt
      have h2 : (A i.castSucc).val ≠ n + a := fun hv => hne (Fin.ext hv)
      omega
    simp only [regBits, hlt, ↓reduceDIte]
  simp only [ketMinusState, map_smul, map_sub, p.eval_placedGate_ket, hA, regBits_phaseWire,
    hctrl, update_regBits_phaseWire]
  cases p.matchesBits (fun i => regBits x y false (A i.castSucc))
  · simp
  · simp only [↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_true]
    rw [neg_one_smul, ← smul_neg, neg_sub]

/-- **Phase kickback of a multi-controlled NOT circuit** targeting `phaseWire n a`. -/
theorem eval_ctrlNotCircuit_ketMinusState {ℓ n a : ℕ}
    (A : Fin (ℓ + 1) ↪ Fin (n + a + 1)) (hA : A (Fin.last ℓ) = phaseWire n a)
    (ps : List (CtrlPattern ℓ)) (x : Fin n → Bool) (y : Fin a → Bool) :
    Circuit.eval (ctrlNotCircuit A ps) (ketMinusState x y) =
      (if patternParity ps (fun i => regBits x y false (A i.castSucc)) then (-1 : ℂ) else 1) •
        ketMinusState x y := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [ctrlNotCircuit_cons, Circuit.eval_cons,
      eval_placedGate_ctrlPattern_ketMinusState p A hA, map_smul, ih, smul_smul,
      patternParity_cons]
    cases p.matchesBits (fun i => regBits x y false (A i.castSucc)) <;>
      cases patternParity ps (fun i => regBits x y false (A i.castSucc)) <;> simp

/-- **Action of a search-register unitary `U` on `ketMinusState x y`**: it transforms the
search register by `U` while leaving the ancilla register `y` and phase qubit `|−⟩` untouched. -/
theorem eval_place_search_ketMinusState {n a : ℕ} (U : Gate n)
    (x : Fin n → Bool) (y : Fin a → Bool) :
    (PlacedGate.mk n U (searchEmb n a)).eval (ketMinusState x y) =
      ∑ x' : Fin n → Bool, (U : Matrix _ _ ℂ) x' x • ketMinusState x' y := by
  have hket (b : Bool) :
      (PlacedGate.mk n U (searchEmb n a)).eval (ket (regBits x y b)) =
        ∑ x' : Fin n → Bool, (U : Matrix _ _ ℂ) x' x • ket (regBits x' y b) := by
    ext w
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hinv := regBits_of_split w
    have hiff : (∀ j, (¬∃ i : Fin n, searchEmb n a i = j) → w j = regBits x y b j) ↔
        w ∘ ancillaEmb n a = y ∧ w (phaseWire n a) = b := by
      constructor
      · intro h
        refine ⟨funext fun j => ?_, ?_⟩
        · have hne : ¬∃ i : Fin n, searchEmb n a i = ancillaEmb n a j := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            simp only [searchEmb_val, ancillaEmb_val] at hv
            omega
          simpa using h (ancillaEmb n a j) hne
        · have hne : ¬∃ i : Fin n, searchEmb n a i = phaseWire n a := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            simp only [searchEmb_val, phaseWire_val] at hv
            omega
          simpa using h (phaseWire n a) hne
      · rintro ⟨hy, hb⟩ j hj
        have hge : ¬ (j.val < n) := fun hlt =>
          hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
        rw [← hinv, hy, hb]
        simp only [regBits, hge, ↓reduceDIte]
    set M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1
    rw [if_congr hiff rfl rfl, regBits_comp_searchEmb]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul]
    rw [← hinv]
    simp only [regBits_comp_searchEmb, regBits_comp_ancillaEmb, regBits_phaseWire, regBits_eq_iff]
    by_cases h : w ∘ ancillaEmb n a = y ∧ w (phaseWire n a) = b
    · simp only [h, and_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (w ∘ searchEmb n a)]
      · simp
      · intro x' _ hne
        simp [Ne.symm hne]
      · simp
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x' _ => ?_
      exact mul_eq_zero_of_right _ (ite_eq_right fun h' => h'.2)
  simp only [ketMinusState, map_smul, map_sub, hket false, hket true, ← Finset.sum_sub_distrib,
    Finset.smul_sum, ← smul_sub]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [smul_comm]

/-- The set of `(n + a + 1)`-qubit computational-basis outcomes whose `n`-qubit search register
lies in `T`. -/
def searchOutcomeSet {n a : ℕ} (T : Finset (Fin n → Bool)) : Finset (Fin (n + a + 1) → Bool) :=
  Finset.univ.filter fun z => z ∘ searchEmb n a ∈ T

/-- **Search-register measurement probability**: measuring the search register of
`∑ x, c x • ketMinusState x y` gives an outcome in `T` with probability `∑ x ∈ T, ‖c x‖ ^ 2`. -/
theorem measureProb_searchOutcomeSet_sum_ketMinusState {n a : ℕ}
    (c : (Fin n → Bool) → ℂ) (y : Fin a → Bool) (T : Finset (Fin n → Bool)) :
    measureProb (∑ x : Fin n → Bool, c x • ketMinusState x y) (searchOutcomeSet T) =
      ∑ x ∈ T, ‖c x‖ ^ 2 := by
  set ψ : Qubits (n + a + 1) := ∑ x : Fin n → Bool, c x • ketMinusState x y
  have hval (x : Fin n → Bool) (y' : Fin a → Bool) (b : Bool) :
      ψ.ofLp (regBits x y' b) =
      if y' = y then c x * ((if b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
    simp only [ψ, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ketMinusState_apply, regBits_comp_searchEmb, regBits_comp_ancillaEmb,
      regBits_phaseWire]
    by_cases hy : y' = y
    · subst hy
      simp only [and_true, ↓reduceIte, mul_ite, mul_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne
        simp [Ne.symm hne]
      · simp
    · simp [hy]
  rw [measureProb, searchOutcomeSet, Finset.sum_filter, ← (regBitsEquiv n a).symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hinner (x : Fin n → Bool) :
      ∑ y' : Fin a → Bool,
        ((if ((regBitsEquiv n a).symm (x, y', true)) ∘ searchEmb n a ∈ T then
            ‖ψ.ofLp ((regBitsEquiv n a).symm (x, y', true))‖ ^ 2 else 0) +
          (if ((regBitsEquiv n a).symm (x, y', false)) ∘ searchEmb n a ∈ T then
            ‖ψ.ofLp ((regBitsEquiv n a).symm (x, y', false))‖ ^ 2 else 0)) =
        if x ∈ T then ‖c x‖ ^ 2 else 0 := by
    have hstep (y' : Fin a → Bool) :
        (if ((regBitsEquiv n a).symm (x, y', true)) ∘ searchEmb n a ∈ T then
            ‖ψ.ofLp ((regBitsEquiv n a).symm (x, y', true))‖ ^ 2 else 0) +
          (if ((regBitsEquiv n a).symm (x, y', false)) ∘ searchEmb n a ∈ T then
            ‖ψ.ofLp ((regBitsEquiv n a).symm (x, y', false))‖ ^ 2 else 0) =
          if x ∈ T then (if y' = y then ‖c x‖ ^ 2 else 0) else 0 := by
      change (if (regBits x y' true) ∘ searchEmb n a ∈ T then
          ‖ψ.ofLp (regBits x y' true)‖ ^ 2 else 0) +
        (if (regBits x y' false) ∘ searchEmb n a ∈ T then
          ‖ψ.ofLp (regBits x y' false)‖ ^ 2 else 0) = _
      rw [regBits_comp_searchEmb, regBits_comp_searchEmb]
      by_cases hx : x ∈ T
      · simp only [hx, ↓reduceIte, hval]
        by_cases hy : y' = y
        · subst hy
          simp only [↓reduceIte, Bool.false_eq_true, neg_mul, one_mul, norm_mul, norm_neg,
            Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
            mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        · simp [hy]
      · simp [hx]
    simp_rw [hstep]
    by_cases hx : x ∈ T
    · simp [hx, Finset.sum_ite_eq']
    · simp [hx]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

end Papers.arxiv_2108_09061
