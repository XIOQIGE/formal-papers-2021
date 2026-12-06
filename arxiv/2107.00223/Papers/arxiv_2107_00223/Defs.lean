module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Activity
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.TranscriptTree
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Core Definitions for Threshold Circuits, Energy, and Communication Functions

This module defines the threshold circuit conventions, weight bounds, energy complexity,
communication matrices over `ZMod 2`, and the explicit Boolean functions (`DISJ_{n,k}`, `DISJ_n`,
`CD_n`, `¬DISJ_n`, `EQ_n`) studied in `arXiv:2107.00223` (Section 2, `disj.tex`).

All definitions reuse the canonical upstream carriers from `Cslib` and `CslibFrontier`:
`Cslib.Circuits.Circuit`, `Cslib.Circuits.Boolean.WeightedThreshold`,
`Cslib.Communication.communicationMatrix`, `Cslib.Communication.disjointness`, and
`Cslib.Communication.equality`.

## Main definitions

* `Papers.arxiv_2107_00223.splitInputs`: canonical split `Fin (2 * n) ≃ Fin n ⊕ Fin n`.
* `Papers.arxiv_2107_00223.evalPair`: evaluates a single-output weighted threshold circuit on
  a pair of `n`-bit strings `(a, b)`.
* `Papers.arxiv_2107_00223.Computes`: predicate that a threshold circuit computes a two-party
  Boolean function `f`.
* `Papers.arxiv_2107_00223.HasGateOutput`: predicate that the designated output wire is a gate
  (`g^{clf}`).
* `Papers.arxiv_2107_00223.HasIntWeightsLe`, `HasSimpleIntWeightsLe`: integer weight bounds on
  weighted threshold programs (aggregated weights and simple-DAG slot weights).
* `Papers.arxiv_2107_00223.energy`: energy complexity of a threshold circuit (maximum number of
  gates outputting `true`).
* `Papers.arxiv_2107_00223.commMatrix`, `circuitCommMatrix`: communication matrices over `ZMod 2`.
* `Papers.arxiv_2107_00223.disjK`, `disj`, `cd`, `coincidence`, `eqFun`: the `k`-disjointness,
  disjointness, coincidence-detection (both literal `⋀ (x_i ∨ y_i)` and complement `⋁ (x_i ∧ y_i)`),
  and equality Boolean functions.
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Finset

/-- Canonical partition of `2 * n` input wires into two `n`-bit halves `(x, y)`. -/
def splitInputs (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

/-- Alias for a single-output weighted threshold circuit on `2 * n` Boolean inputs. -/
abbrev ThresholdCircuit (n : ℕ) :=
  Circuit WeightedThreshold.signature (2 * n) 1

/-- Evaluate a threshold circuit `c` on a pair of `n`-bit input strings `(a, b)`. -/
noncomputable def evalPair {n : ℕ} (c : ThresholdCircuit n)
    (a b : Fin n → Bool) : Bool :=
  c.eval WeightedThreshold.interpretation
    (WeightedThreshold.inputOfSplit (splitInputs n) a b) 0

/-- A threshold circuit `c` computes a two-party Boolean function `f` if its output agrees with `f`
on every pair `(a, b)`. -/
def Computes {n : ℕ} (c : ThresholdCircuit n)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ a b, evalPair c a b = f a b

/-- Unpacking `Computes`. -/
theorem computes_iff {n : ℕ} {c : ThresholdCircuit n}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} :
    Computes c f ↔ ∀ a b, evalPair c a b = f a b := by
  rfl

/-- The designated output wire of `c` is an internal threshold gate (`g^{clf}`), as in
`disj.tex` Section 2.1.1. -/
def HasGateOutput {n : ℕ} (c : ThresholdCircuit n) : Prop :=
  ∃ g : Fin c.size, c.outputs 0 = .gate g

/-- Unpacking `HasGateOutput`. -/
theorem hasGateOutput_iff {n : ℕ} {c : ThresholdCircuit n} :
    HasGateOutput c ↔ ∃ g : Fin c.size, c.outputs 0 = .gate g := by
  rfl

/-- A weighted threshold program has aggregated integer weights bounded in absolute value by `w`
when every aggregated input weight and gate weight is an integer in `[-w, w]`. -/
def HasIntWeightsLe {m g : ℕ} (p : Program WeightedThreshold.signature m g) (w : ℕ) : Prop :=
  (∀ (gate : Fin g) (i : Fin m),
    ∃ k : ℤ, WeightedThreshold.inputWeight p gate i = (k : ℝ) ∧ |k| ≤ (w : ℤ)) ∧
  (∀ (gate prior : Fin g),
    ∃ k : ℤ, WeightedThreshold.gateWeight p gate prior = (k : ℝ) ∧ |k| ≤ (w : ℤ))

/-- Extract the integer input-weight bound from `HasIntWeightsLe`. -/
theorem HasIntWeightsLe.inputWeight_int {m g w : ℕ} {p : Program WeightedThreshold.signature m g}
    (h : HasIntWeightsLe p w) (gate : Fin g) (i : Fin m) :
    ∃ k : ℤ, WeightedThreshold.inputWeight p gate i = (k : ℝ) ∧ |k| ≤ (w : ℤ) := by
  exact h.1 gate i

/-- Extract the integer gate-weight bound from `HasIntWeightsLe`. -/
theorem HasIntWeightsLe.gateWeight_int {m g w : ℕ} {p : Program WeightedThreshold.signature m g}
    (h : HasIntWeightsLe p w) (gate prior : Fin g) :
    ∃ k : ℤ, WeightedThreshold.gateWeight p gate prior = (k : ℝ) ∧ |k| ≤ (w : ℤ) := by
  exact h.2 gate prior

/-- Stronger simple-DAG integer weight bound: every gate reads distinct wires (no repeated parallel
edges) and every slot weight is an integer in `[-w, w]`. -/
def HasSimpleIntWeightsLe {m g : ℕ} (p : Program WeightedThreshold.signature m g) (w : ℕ) : Prop :=
  ∀ gate : Fin g,
    Function.Injective (p.lines gate).wires ∧
    ∀ a, ∃ k : ℤ, (p.lines gate).op.weight a = (k : ℝ) ∧ |k| ≤ (w : ℤ)

/-- Characterization of `HasSimpleIntWeightsLe`. -/
theorem hasSimpleIntWeightsLe_iff {m g w : ℕ} {p : Program WeightedThreshold.signature m g} :
    HasSimpleIntWeightsLe p w ↔
      ∀ gate : Fin g,
        Function.Injective (p.lines gate).wires ∧
        ∀ a, ∃ k : ℤ, (p.lines gate).op.weight a = (k : ℝ) ∧ |k| ≤ (w : ℤ) := by
  rfl

/-- Every simple-DAG integer weight bound implies the aggregated integer weight bound. -/
theorem HasSimpleIntWeightsLe.toHasIntWeightsLe {m g w : ℕ}
    {p : Program WeightedThreshold.signature m g}
    (h : HasSimpleIntWeightsLe p w) : HasIntWeightsLe p w := by
  have hline : ∀ (gate : Fin g) (wire : Wire m g),
      ∃ k : ℤ, WeightedThreshold.lineWeight (p.lines gate) wire = (k : ℝ) ∧ |k| ≤ (w : ℤ) := by
    intro gate wire
    obtain ⟨hinj, hw⟩ := h gate
    unfold WeightedThreshold.lineWeight
    by_cases hex : ∃ a, (p.lines gate).wires a = wire
    · obtain ⟨a₀, ha₀⟩ := hex
      obtain ⟨k, hk, hkle⟩ := hw a₀
      refine ⟨k, ?_, hkle⟩
      rw [Finset.sum_eq_single a₀]
      · exact hk
      · intro a ha hne
        exact absurd (hinj ((Finset.mem_filter.mp ha).2.trans ha₀.symm)) hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩) hnot
    · refine ⟨0, ?_, by simp⟩
      rw [Int.cast_zero]
      apply Finset.sum_eq_zero
      intro a ha
      exact absurd ⟨a, (Finset.mem_filter.mp ha).2⟩ hex
  exact ⟨fun gate i => hline gate (.input i), fun gate prior => hline gate (.gate prior)⟩

/-- Monotonicity of `HasIntWeightsLe` in the weight bound `w`. -/
theorem HasIntWeightsLe.mono {m g w w' : ℕ} {p : Program WeightedThreshold.signature m g}
    (h : HasIntWeightsLe p w) (hww' : w ≤ w') : HasIntWeightsLe p w' := by
  refine ⟨fun gate i => ?_, fun gate prior => ?_⟩
  · obtain ⟨k, hk, hle⟩ := h.1 gate i
    exact ⟨k, hk, hle.trans (Int.ofNat_le.mpr hww')⟩
  · obtain ⟨k, hk, hle⟩ := h.2 gate prior
    exact ⟨k, hk, hle.trans (Int.ofNat_le.mpr hww')⟩

/-- Monotonicity of `HasSimpleIntWeightsLe` in the weight bound `w`. -/
theorem HasSimpleIntWeightsLe.mono {m g w w' : ℕ} {p : Program WeightedThreshold.signature m g}
    (h : HasSimpleIntWeightsLe p w) (hww' : w ≤ w') : HasSimpleIntWeightsLe p w' := by
  intro gate
  obtain ⟨hinj, hw⟩ := h gate
  refine ⟨hinj, fun a => ?_⟩
  obtain ⟨k, hk, hle⟩ := hw a
  exact ⟨k, hk, hle.trans (Int.ofNat_le.mpr hww')⟩

/-- `Wire.Renaming.castSucc.apply` is injective on wires. -/
theorem wireRenaming_castSucc_injective {m g : ℕ} :
    Function.Injective (Wire.Renaming.castSucc (inputCount := m) (gateCount := g)).apply := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂
  · exact congrArg Wire.input (Wire.input.inj h)
  · exact nomatch h
  · exact nomatch h
  · exact congrArg Wire.gate (Fin.castSucc_injective g (Wire.gate.inj h))

/-- Pushing `HasSimpleIntWeightsLe` across `Program.gate`. -/
theorem hasSimpleIntWeightsLe_gate {m g w : ℕ} {p : Program WeightedThreshold.signature m g}
    (hp : HasSimpleIntWeightsLe p w) (l : Line WeightedThreshold.signature m g)
    (hinj : Function.Injective l.wires)
    (hw : ∀ a, ∃ k : ℤ, l.op.weight a = (k : ℝ) ∧ |k| ≤ (w : ℤ)) :
    HasSimpleIntWeightsLe (p.gate l) w := by
  intro gate
  refine Fin.lastCases ?_ (fun j => ?_) gate
  · rw [Program.lines_gate_last]
    exact ⟨wireRenaming_castSucc_injective.comp hinj, hw⟩
  · rw [Program.lines_gate_castSucc]
    exact ⟨wireRenaming_castSucc_injective.comp (hp j).1, (hp j).2⟩

/-- Energy complexity of a threshold circuit: maximum number of gates outputting `true` over all
Boolean input assignments (`disj.tex` Section 2.1.1). -/
noncomputable def energy {n : ℕ} (c : ThresholdCircuit n) : ℕ :=
  WeightedThreshold.gateActivity c.program

/-- Characterization of an upper bound on circuit energy. -/
theorem energy_le_iff {n e : ℕ} {c : ThresholdCircuit n} :
    energy c ≤ e ↔
      ∀ x : Fin (2 * n) → Bool, BitString.weight (c.program.eval WeightedThreshold.interpretation x)
        ≤ e :=
  WeightedThreshold.gateActivity_le_iff c.program

/-- Communication matrix of a Boolean function `f` over `ZMod 2` (`disj.tex` Section 2.2). -/
abbrev commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y (ZMod 2) :=
  communicationMatrix (ZMod 2) f

/-- Communication matrix of a threshold circuit `c` over `ZMod 2` (`disj.tex` Section 1). -/
noncomputable abbrev circuitCommMatrix {n : ℕ} (c : ThresholdCircuit n) :
    Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2) :=
  commMatrix (evalPair c)

/-- If a threshold circuit computes `f`, its communication matrix equals that of `f`. -/
theorem circuitCommMatrix_eq_of_computes {n : ℕ} {c : ThresholdCircuit n}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} (h : Computes c f) :
    circuitCommMatrix c = commMatrix f := by
  ext a b
  simp [circuitCommMatrix, commMatrix, communicationMatrix_apply, h a b]

/-- Subset `Z_k` of `n`-bit strings of Hamming weight at most `k` (`disj.tex` Section 2.2). -/
abbrev WeightLeStrings (n k : ℕ) :=
  { a : Fin n → Bool // BitString.weight a ≤ k }

/-- The `k`-disjointness function `DISJ_{n, k}` on `Z_k × Z_k` (`disj.tex:370`). -/
def disjK (n k : ℕ) (a b : WeightLeStrings n k) : Bool :=
  disjointness a.1 b.1

/-- Full disjointness `DISJ_n = DISJ_{n, n}` on `{0, 1}^n × {0, 1}^n` (`disj.tex:370`). -/
def disj (n : ℕ) (a b : Fin n → Bool) : Bool :=
  disjointness a b

/-- The function `CD_n(x, y) = ⋀_{i=1}^n (x_i ∨ y_i)` as displayed at `disj.tex:126`. -/
def cd (n : ℕ) (a b : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, a i = true ∨ b i = true)

/-- Coincidence detection as the Boolean complement `¬DISJ_n(x, y) = ⋁_{i=1}^n (x_i ∧ y_i)`
used at `disj.tex:128,377,820`. -/
def coincidence (n : ℕ) (a b : Fin n → Bool) : Bool :=
  !disj n a b

/-- Equality `EQ_n(x, y) = ⋀_{i=1}^n ¬(x_i ⊕ y_i)` on `{0, 1}^n × {0, 1}^n` (`disj.tex:552`). -/
def eqFun (n : ℕ) (a b : Fin n → Bool) : Bool :=
  equality a b

/-- Evaluating `disjK n k a b` agrees with `disj n a.1 b.1`. -/
theorem disjK_eq_disj {n k : ℕ} (a b : WeightLeStrings n k) :
    disjK n k a b = disj n a.1 b.1 := by
  rfl

/-- `disj n a b` equals `Cslib.Communication.disjointness a b`. -/
theorem disj_eq_disjointness {n : ℕ} (a b : Fin n → Bool) :
    disj n a b = disjointness a b := by
  rfl

/-- `coincidence n a b` is the Boolean negation of `disj n a b`. -/
theorem coincidence_eq_not_disj {n : ℕ} (a b : Fin n → Bool) :
    coincidence n a b = !disj n a b := by
  rfl

/-- `eqFun n a b` equals `decide (a = b)`. -/
theorem eqFun_eq_decide {n : ℕ} (a b : Fin n → Bool) :
    eqFun n a b = decide (a = b) := by
  rfl

/-- Evaluating a circuit on `(a, b)` when its designated output is gate `g`. -/
theorem evalPair_of_output_eq_gate {n : ℕ} {c : ThresholdCircuit n} {g : Fin c.size}
    (hg : c.outputs 0 = .gate g) (a b : Fin n → Bool) :
    evalPair c a b =
      c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) g := by
  simp only [evalPair, Circuit.eval_of_output_eq_gate hg]

/-- `splitInputs` maps `0 : Fin (2 * 1)` to `.inl 0`. -/
theorem splitInputs_one_zero : splitInputs 1 0 = .inl 0 := by
  decide

/-- `splitInputs` maps `1 : Fin (2 * 1)` to `.inr 0`. -/
theorem splitInputs_one_one : splitInputs 1 1 = .inr 0 := by
  decide

/-- Evaluating `disj n a b` tests whether no coordinate is `true` in both `a` and `b`. -/
theorem disj_eq_true_iff {n : ℕ} (a b : Fin n → Bool) :
    disj n a b = true ↔ ∀ i : Fin n, a i = false ∨ b i = false := by
  simp only [disj, disjointness, decide_eq_true_eq, Bool.and_eq_false_iff]

/-- Evaluating `cd n a b` tests whether every coordinate is `true` in `a` or `b`. -/
theorem cd_eq_true_iff {n : ℕ} (a b : Fin n → Bool) :
    cd n a b = true ↔ ∀ i : Fin n, a i = true ∨ b i = true := by
  simp only [cd, decide_eq_true_eq]

/-- `cd n` is `disj n` composed with bitwise negation on both inputs. -/
theorem cd_eq_disj_not {n : ℕ} (a b : Fin n → Bool) :
    cd n a b = disj n (fun i => !a i) (fun i => !b i) := by
  rw [Bool.eq_iff_iff, cd_eq_true_iff, disj_eq_true_iff]
  simp only [Bool.not_eq_false']

/-- Evaluating `coincidence n a b` tests whether some coordinate is `true` in both `a` and `b`. -/
theorem coincidence_eq_true_iff {n : ℕ} (a b : Fin n → Bool) :
    coincidence n a b = true ↔ ∃ i : Fin n, a i = true ∧ b i = true := by
  simp only [coincidence, Bool.not_eq_true', disj, disjointness, decide_eq_false_iff_not,
    not_forall, Bool.and_eq_false_iff, not_or, Bool.not_eq_false]

/-- Evaluating `eqFun n a b` tests whether `a` and `b` agree on every coordinate. -/
theorem eqFun_eq_true_iff {n : ℕ} (a b : Fin n → Bool) :
    eqFun n a b = true ↔ ∀ i : Fin n, a i = b i := by
  simp only [eqFun, equality, decide_eq_true_eq, funext_iff]

/-- Left half of `splitInputs` recovers `a`. -/
@[simp]
theorem inputOfSplit_splitInputs_left {n : ℕ} (a b : Fin n → Bool) (i : Fin n) :
    WeightedThreshold.inputOfSplit (splitInputs n) a b ((splitInputs n).symm (.inl i)) = a i := by
  simp [WeightedThreshold.inputOfSplit]

/-- Right half of `splitInputs` recovers `b`. -/
@[simp]
theorem inputOfSplit_splitInputs_right {n : ℕ} (a b : Fin n → Bool) (i : Fin n) :
    WeightedThreshold.inputOfSplit (splitInputs n) a b ((splitInputs n).symm (.inr i)) = b i := by
  simp [WeightedThreshold.inputOfSplit]

end Papers.arxiv_2107_00223
