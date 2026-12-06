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

public import Papers.arxiv_2107_00223.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized Circuits and Binary-Search Threshold Trees

This module formalizes Section 2.1.3, Section 5, and Appendix 7.6 of `arXiv:2107.00223`
(`disj.tex:167-176`, `261-275`, `656-670`, `934-1065`), including:

* `HasSilentRange`: an activation function `act : ℝ → ℝ` with silent range on an interval
  `I : Set ℝ` (`Set.OrdConnected I`, covering open, closed, half-open, and half-infinite
  intervals uniformly), together with the paper's ReLU and linear-discretized sigmoid examples
  (`hasSilentRange_relu`, `hasSilentRange_discretizedSigmoid`).
* `DiscretizedOp`, `discretizedSignature`, `discretizedInterpretation`, `DiscretizedCircuit`,
  `IsDiscretizedCircuit`, `discretizedEvalPair`, `discretizedEnergy`, `discretizedCommMatrix`,
  and `HasDiscretizedWeightBound` built directly on `Cslib.Circuits.Circuit`.
* Binary-search threshold tree (`BSTree`, `bsEval`) and **Claims 5 and 6** (`clm:t_max<p` and
  `clm:p<t_max`, `disj.tex:990-1054`).
* Full simulation theorem (`exists_thresholdCircuit_simulating_discretized`) replacing every
  `(δ ∘ φ)`-gate by binary-search threshold gates while controlling size, depth, energy, and
  weight.
* **Theorem 9 (`thm:LB_discretizer`, `disj.tex:661-666`)** and **Theorem 3 (`thm:Intro_Dscr`,
  `disj.tex:171-176`)** with explicit universal constant `C = 792`.
* Joint non-vacuity witness (`exists_nondegenerate_witness_discretizedSigmoid`).
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Section 2.1.3: Silent Range and Standard Discretized Activations -/

/-- An activation function `act : ℝ → ℝ` has *silent range* on an interval `I : Set ℝ` if `I` is
order-connected and `act x = 0 ↔ x ∈ I` (`disj.tex:263`). -/
@[expose] def HasSilentRange (act : ℝ → ℝ) (I : Set ℝ) : Prop :=
  Set.OrdConnected I ∧ ∀ x : ℝ, act x = 0 ↔ x ∈ I

/-- ReLU activation `max 0 x`. -/
@[expose] def relu (x : ℝ) : ℝ := max 0 x

/-- Linear-partition `b`-bit discretizer `⌊2^b * y⌋ / 2^b` on `[0, 1]` (`disj.tex:263`). -/
@[expose] noncomputable def linearDiscretizer (b : ℕ) (y : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ b * y⌋ : ℝ) / (2 : ℝ) ^ b

/-- Explicit floor-quotient formula for `linearDiscretizer`. -/
theorem linearDiscretizer_eq_floor_div (b : ℕ) (y : ℝ) :
    linearDiscretizer b y = (⌊(2 : ℝ) ^ b * y⌋ : ℝ) / (2 : ℝ) ^ b :=
  rfl

/-- `relu` has silent range `(-∞, 0]` (`disj.tex:263`). -/
theorem hasSilentRange_relu : HasSilentRange relu (Set.Iic 0) := by
  refine ⟨Set.ordConnected_Iic, fun x => ?_⟩
  simp only [relu, Set.mem_Iic, max_eq_left_iff]

/-- Composing `Real.sigmoid` with the `b`-bit linear discretizer (`1 ≤ b`) yields a discretized
activation with silent range `(-∞, ln(1 / (2^b - 1)))` (`disj.tex:263`). -/
theorem hasSilentRange_discretizedSigmoid {b : ℕ} (hb : 1 ≤ b) :
    HasSilentRange (fun x => linearDiscretizer b (Real.sigmoid x))
      (Set.Iio (Real.log (1 / ((2 : ℝ) ^ b - 1)))) := by
  refine ⟨Set.ordConnected_Iio, fun x => ?_⟩
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2b_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
    have : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    exact_mod_cast this
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := by linarith
  have hsig_pos : 0 < Real.sigmoid x := Real.sigmoid_pos x
  have hprod_nonneg : 0 ≤ (2 : ℝ) ^ b * Real.sigmoid x := by positivity
  dsimp only [linearDiscretizer]
  rw [div_eq_zero_iff, or_iff_left h2b_pos.ne', Int.cast_eq_zero,
    Int.floor_eq_zero_iff, Set.mem_Ico, and_iff_right hprod_nonneg, Set.mem_Iio]
  rw [Real.sigmoid_def]
  have hden_pos : 0 < 1 + Real.exp (-x) := by positivity
  rw [mul_inv_lt_iff₀ hden_pos, one_mul]
  constructor
  · intro hlt
    have hexp : (2 : ℝ) ^ b - 1 < Real.exp (-x) := by linarith
    have hlog := (Real.log_lt_iff_lt_exp hsub_pos).mpr hexp
    rw [one_div, Real.log_inv]
    linarith
  · intro hlt
    rw [one_div, Real.log_inv] at hlt
    have hlog : Real.log ((2 : ℝ) ^ b - 1) < -x := by linarith
    have hexp := (Real.log_lt_iff_lt_exp hsub_pos).mp hlog
    linarith

/-! ### Discretized Circuit Model on `Cslib.Circuits.Circuit` -/

/-- A gate operation in a `(δ ∘ φ)`-circuit: weights, threshold, and a flag indicating whether
the gate is a binary linear classifier (`g^{clf}`) or an `act`-gate (`disj.tex:266-270`). -/
@[ext]
structure DiscretizedOp where
  /-- Gate fan-in. -/
  arity : ℕ
  /-- Real weight for each incoming wire. -/
  weight : Fin arity → ℝ
  /-- Real threshold. -/
  threshold : ℝ
  /-- `true` for the top linear-classifier gate; `false` for internal `(δ ∘ φ)`-gates. -/
  isClassifier : Bool

/-- Circuit signature for discretized neural circuits. -/
@[expose] def discretizedSignature : Signature where
  Op := DiscretizedOp
  Arity op := op.arity

/-- Real-valued interpretation of `discretizedSignature` for an activation function `act : ℝ → ℝ`
(`disj.tex:268-270`). -/
@[expose] noncomputable def discretizedInterpretation (act : ℝ → ℝ) :
    Interpretation discretizedSignature ℝ :=
  fun op args =>
    let p := (∑ i : Fin op.arity, op.weight i * args i) - op.threshold
    if op.isClassifier then (if 0 ≤ p then 1 else 0) else act p

/-- A discretized neural circuit on `2 * n` inputs with `1` output (`disj.tex:270`). -/
abbrev DiscretizedCircuit (n : ℕ) : Type :=
  Circuit discretizedSignature (2 * n) 1

/-- Boolean inputs `(a, b) ∈ {0, 1}^n × {0, 1}^n` embedded into `{0, 1}^{2n} ⊆ ℝ^{2n}`. -/
@[expose] def realInputOfSplit (n : ℕ) (a b : Fin n → Bool) : Fin (2 * n) → ℝ :=
  fun i => ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)

/-- Boolean vector `x : Fin (2 * n) → Bool` embedded into `ℝ^{2n}`. -/
@[expose] def realInput (n : ℕ) (x : Fin (2 * n) → Bool) : Fin (2 * n) → ℝ :=
  fun i => ((x i).toNat : ℝ)

/-- Well-formedness of a `(δ ∘ φ)`-circuit: its unique output wire is a gate `g^{clf}` that is a
linear classifier, while all other gates use `act` (`disj.tex:270`). -/
@[expose] def IsDiscretizedCircuit {n : ℕ} (c : DiscretizedCircuit n) : Prop :=
  ∃ gclf : Fin c.size,
    c.outputs 0 = .gate gclf ∧
    (c.program.lines gclf).op.isClassifier = true ∧
    ∀ g : Fin c.size, g ≠ gclf → (c.program.lines g).op.isClassifier = false

/-- Aggregated weight from circuit input `i` into gate `g`. -/
@[expose] def discInputWeight {n s : ℕ} (p : Program discretizedSignature (2 * n) s)
    (g : Fin s) (i : Fin (2 * n)) : ℝ :=
  ∑ a : Fin (p.lines g).op.arity,
    if (p.lines g).wires a = .input i then (p.lines g).op.weight a else 0

/-- Aggregated weight from gate `h` into gate `g`. -/
@[expose] def discGateWeight {n s : ℕ} (p : Program discretizedSignature (2 * n) s)
    (g h : Fin s) : ℝ :=
  ∑ a : Fin (p.lines g).op.arity,
    if (p.lines g).wires a = .gate h then (p.lines g).op.weight a else 0

/-- Boolean function computed by a discretized circuit on input pairs `(a, b)` (testing whether
the classifier output is nonzero, i.e., `1`). -/
@[expose] noncomputable def discretizedEvalPair (act : ℝ → ℝ) {n : ℕ} (c : DiscretizedCircuit n)
    (a b : Fin n → Bool) : Bool :=
  decide (c.eval (discretizedInterpretation act) (realInputOfSplit n a b) 0 ≠ 0)

/-- Energy of a discretized circuit: maximum number of gates outputting nonzero values over all
Boolean inputs (`disj.tex:272`). -/
@[expose] noncomputable def discretizedEnergy (act : ℝ → ℝ) {n : ℕ}
    (c : DiscretizedCircuit n) : ℕ :=
  Finset.univ.sup fun x : Fin (2 * n) → Bool =>
    (Finset.univ.filter fun g : Fin c.size =>
      c.program.eval (discretizedInterpretation act) (realInput n x) g ≠ 0).card

/-- Communication matrix over `ZMod 2` of the Boolean function computed by `c`. -/
@[expose] noncomputable def discretizedCommMatrix (act : ℝ → ℝ) {n : ℕ} (c : DiscretizedCircuit n) :
    Matrix (Fin n → Bool) (Fin n → Bool) (ZMod 2) :=
  commMatrix (discretizedEvalPair act c)

/-- Coordinate value of `realInput`. -/
theorem realInput_eq_toNat (n : ℕ) (x : Fin (2 * n) → Bool) (i : Fin (2 * n)) :
    realInput n x i = ((x i).toNat : ℝ) :=
  rfl

/-- `realInputOfSplit` equals `realInput` applied to `WeightedThreshold.inputOfSplit`. -/
theorem realInputOfSplit_eq_realInput (n : ℕ) (a b : Fin n → Bool) :
    realInputOfSplit n a b = realInput n (WeightedThreshold.inputOfSplit (splitInputs n) a b) :=
  rfl

/-- Coordinate value of `realInputOfSplit`. -/
theorem realInputOfSplit_eq_toNat (n : ℕ) (a b : Fin n → Bool) (i : Fin (2 * n)) :
    realInputOfSplit n a b i = ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ) :=
  rfl

/-- Sum formula for `discInputWeight`. -/
theorem discInputWeight_eq_sum {n s : ℕ} (p : Program discretizedSignature (2 * n) s)
    (g : Fin s) (i : Fin (2 * n)) :
    discInputWeight p g i =
      ∑ a : Fin (p.lines g).op.arity,
        if (p.lines g).wires a = .input i then (p.lines g).op.weight a else 0 :=
  rfl

/-- Sum formula for `discGateWeight`. -/
theorem discGateWeight_eq_sum {n s : ℕ} (p : Program discretizedSignature (2 * n) s)
    (g h : Fin s) :
    discGateWeight p g h =
      ∑ a : Fin (p.lines g).op.arity,
        if (p.lines g).wires a = .gate h then (p.lines g).op.weight a else 0 :=
  rfl

/-- Evaluation of a classifier gate in a discretized circuit program. -/
theorem discretizedEval_classifier {n s : ℕ} (act : ℝ → ℝ)
    (p : Program discretizedSignature (2 * n) s) (x : Fin (2 * n) → ℝ) (g : Fin s)
    (hclf : (p.lines g).op.isClassifier = true) :
    p.eval (discretizedInterpretation act) x g =
      if 0 ≤ (∑ idx : Fin (p.lines g).op.arity,
          (p.lines g).op.weight idx *
            Wire.elim x (p.eval (discretizedInterpretation act) x) ((p.lines g).wires idx)) -
          (p.lines g).op.threshold
      then 1 else 0 := by
  rw [← Program.lines_eval]
  simp only [Line.eval, discretizedInterpretation, hclf, ↓reduceIte]
  rfl

/-- Evaluation of an activation (`act`) gate in a discretized circuit program. -/
theorem discretizedEval_act {n s : ℕ} (act : ℝ → ℝ)
    (p : Program discretizedSignature (2 * n) s) (x : Fin (2 * n) → ℝ) (g : Fin s)
    (hclf : (p.lines g).op.isClassifier = false) :
    p.eval (discretizedInterpretation act) x g =
      act ((∑ idx : Fin (p.lines g).op.arity,
          (p.lines g).op.weight idx *
            Wire.elim x (p.eval (discretizedInterpretation act) x) ((p.lines g).wires idx)) -
        (p.lines g).op.threshold) := by
  rw [← Program.lines_eval]
  simp only [Line.eval, discretizedInterpretation, hclf, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `discretizedEvalPair` tests whether the discretized circuit output is nonzero. -/
theorem discretizedEvalPair_eq_decide (act : ℝ → ℝ) {n : ℕ} (c : DiscretizedCircuit n)
    (a b : Fin n → Bool) :
    discretizedEvalPair act c a b =
      decide (c.eval (discretizedInterpretation act) (realInputOfSplit n a b) 0 ≠ 0) :=
  rfl

/-- Entry `(a, b)` of `discretizedCommMatrix act c` over `ZMod 2`. -/
theorem discretizedCommMatrix_entry (act : ℝ → ℝ) {n : ℕ} (c : DiscretizedCircuit n)
    (a b : Fin n → Bool) :
    discretizedCommMatrix act c a b = if discretizedEvalPair act c a b then 1 else 0 := by
  change Cslib.Communication.communicationMatrix (ZMod 2) (discretizedEvalPair act c) a b = _
  simp [Cslib.Communication.communicationMatrix_apply]

/-- Weight discretization bound `w` (`disj.tex:266,274,942`): there exists a positive scaling
factor `α > 0` such that every scaled input weight `α * w_{i, g}` and every scaled gate-output
contribution `α * w_{h, g} * h(a, b)` is an integer in `[-w, w]`. -/
@[expose] def HasDiscretizedWeightBound (act : ℝ → ℝ) {n : ℕ}
    (c : DiscretizedCircuit n) (w : ℕ) : Prop :=
  ∃ α : ℝ, 0 < α ∧
    (∀ (g : Fin c.size) (i : Fin (2 * n)),
      ∃ k : ℤ, α * discInputWeight c.program g i = (k : ℝ) ∧ |k| ≤ (w : ℤ)) ∧
    (∀ (g h : Fin c.size) (a b : Fin n → Bool),
      ∃ k : ℤ,
        α * (discGateWeight c.program g h *
          c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b) h) =
          (k : ℝ) ∧ |k| ≤ (w : ℤ))

/-- Bitwidth sufficiency lemma (`disj.tex:274`): if every aggregated input/gate weight is an
integer bounded in magnitude by `2 ^ b` and `act` takes values of the form `m / 2 ^ b` with
`|m| ≤ 2 ^ b` (such as `linearDiscretizer b ∘ Real.sigmoid`), then `c` satisfies
`HasDiscretizedWeightBound act c (2 ^ (2 * b))` (with scaling factor `α = 2 ^ b`). -/
theorem hasDiscretizedWeightBound_of_bitwidth (act : ℝ → ℝ) {n b : ℕ}
    (c : DiscretizedCircuit n)
    (hact : ∀ x : ℝ, ∃ m : ℤ, act x = (m : ℝ) / (2 : ℝ) ^ b ∧ |m| ≤ (2 ^ b : ℕ))
    (hwin : ∀ g i, ∃ k : ℤ, discInputWeight c.program g i = (k : ℝ) ∧ |k| ≤ (2 ^ b : ℕ))
    (hwg : ∀ g h, ∃ k : ℤ, discGateWeight c.program g h = (k : ℝ) ∧ |k| ≤ (2 ^ b : ℕ)) :
    HasDiscretizedWeightBound act c (2 ^ (2 * b)) := by
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  refine ⟨(2 : ℝ) ^ b, h2b_pos, ?_, ?_⟩
  · intro g i
    obtain ⟨k, hk, hkle⟩ := hwin g i
    refine ⟨k * (2 ^ b : ℕ), ?_, ?_⟩
    · rw [hk]; push_cast; ring
    · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have hsq : ((2 ^ b : ℕ) : ℤ) * ((2 ^ b : ℕ) : ℤ) = ((2 ^ (2 * b) : ℕ) : ℤ) := by
        norm_cast; rw [← pow_add, two_mul]
      rw [← hsq]
      exact mul_le_mul_of_nonneg_right hkle (Int.natCast_nonneg _)
  · intro g h a b'
    obtain ⟨k, hk, hkle⟩ := hwg g h
    have hval : ∃ m : ℤ,
        c.program.eval (discretizedInterpretation act) (realInputOfSplit n a b') h =
          (m : ℝ) / (2 : ℝ) ^ b ∧ |m| ≤ (2 ^ b : ℕ) := by
      rw [← Program.lines_eval]
      simp only [Line.eval, discretizedInterpretation]
      by_cases hclf : (c.program.lines h).op.isClassifier = true
      · simp only [hclf, ↓reduceIte]
        split_ifs
        · refine ⟨(2 ^ b : ℕ), ?_, by simp⟩
          field_simp [h2b_pos.ne']
          norm_cast
        · exact ⟨0, by simp, by simp⟩
      · simp only [hclf]
        exact hact _
    obtain ⟨m, hm, hmle⟩ := hval
    refine ⟨k * m, ?_, ?_⟩
    · rw [hk, hm]
      field_simp [h2b_pos.ne']
      push_cast
      ring
    · rw [abs_mul]
      have hsq : ((2 ^ b : ℕ) : ℤ) * ((2 ^ b : ℕ) : ℤ) = ((2 ^ (2 * b) : ℕ) : ℤ) := by
        norm_cast; rw [← pow_add, two_mul]
      rw [← hsq]
      exact mul_le_mul hkle hmle (abs_nonneg m) (Int.natCast_nonneg _)

/-- Every gate weight `discGateWeight p g h` vanishes whenever `g ≤ h`. -/
theorem discGateWeight_eq_zero_of_le {n s : ℕ}
    (p : Program discretizedSignature (2 * n) s) {g h : Fin s} (hle : g ≤ h) :
    discGateWeight p g h = 0 := by
  unfold discGateWeight
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with hw
  · exact absurd (p.lt_of_lines_wires_eq_gate g a h hw) (not_lt_of_ge hle)
  · rfl

/-- If `discGateWeight p g h ≠ 0`, then `p.depths h < p.depths g`. -/
theorem depths_lt_of_discGateWeight_ne_zero {n s : ℕ}
    (p : Program discretizedSignature (2 * n) s) {g h : Fin s}
    (hne : discGateWeight p g h ≠ 0) : p.depths h < p.depths g := by
  have hex : ∃ a, (p.lines g).wires a = .gate h := by
    by_contra hall
    push Not at hall
    apply hne
    unfold discGateWeight
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hall a]
  obtain ⟨a, ha⟩ := hex
  have hlt := p.wireDepths_lines_lt g a
  simpa [Program.wireDepths, ha] using hlt

/-- Aggregated potential decomposition for a gate `g` in a discretized circuit. -/
theorem disc_potential_eq {n s : ℕ} (act : ℝ → ℝ)
    (p : Program discretizedSignature (2 * n) s) (x : Fin (2 * n) → ℝ) (g : Fin s) :
    (∑ a : Fin (p.lines g).op.arity,
      (p.lines g).op.weight a * Wire.elim x (p.eval (discretizedInterpretation act) x)
        ((p.lines g).wires a)) =
    (∑ i : Fin (2 * n), discInputWeight p g i * x i) +
    (∑ h : Fin s, discGateWeight p g h * p.eval (discretizedInterpretation act) x h) := by
  have h1 : (∑ i : Fin (2 * n), discInputWeight p g i * x i) =
      ∑ a : Fin (p.lines g).op.arity,
        ∑ i : Fin (2 * n),
          if (p.lines g).wires a = .input i then (p.lines g).op.weight a * x i else 0 := by
    simp only [discInputWeight, Finset.sum_mul, ite_mul, zero_mul]
    exact Finset.sum_comm
  have h2 : (∑ h : Fin s, discGateWeight p g h * p.eval (discretizedInterpretation act) x h) =
      ∑ a : Fin (p.lines g).op.arity,
        ∑ h : Fin s,
          if (p.lines g).wires a = .gate h then
            (p.lines g).op.weight a * p.eval (discretizedInterpretation act) x h else 0 := by
    simp only [discGateWeight, Finset.sum_mul, ite_mul, zero_mul]
    exact Finset.sum_comm
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hw : (p.lines g).wires a with
  | input i =>
    simp only [Wire.elim_input, Wire.input.injEq, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  | gate h =>
    simp only [Wire.elim_gate, Wire.gate.injEq, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single h]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h'; exact absurd (Finset.mem_univ h) h'

/-! ### Binary Search Tree and Claims 5 & 6 (`clm:t_max<p`, `clm:p<t_max`) -/

/-- Binary search tree over a nonempty finite set of integers (`disj.tex:944-988`). -/
inductive BSTree where
  /-- Leaf storing a single integer potential value. -/
  | leaf (val : ℤ)
  /-- Internal node splitting at `pivot` into values `< pivot` (`left`) and `≥ pivot` (`right`). -/
  | node (pivot : ℤ) (left right : BSTree)

/-- Set of integer values stored in the leaves of `T`. -/
@[expose] def BSTree.values : BSTree → Finset ℤ
  | .leaf v => {v}
  | .node _ l r => l.values ∪ r.values

/-- All valid binary paths `S_g ∪ L_g` in `T`. -/
@[expose] def BSTree.validPaths : BSTree → Finset (List Bool)
  | .leaf _ => {[]}
  | .node _ l r =>
      insert [] (l.validPaths.image (false :: ·) ∪ r.validPaths.image (true :: ·))

/-- All internal paths `S_g` in `T`. -/
@[expose] def BSTree.internalPaths : BSTree → Finset (List Bool)
  | .leaf _ => ∅
  | .node _ l r =>
      insert [] (l.internalPaths.image (false :: ·) ∪ r.internalPaths.image (true :: ·))

/-- All leaf paths `L_g` in `T`. -/
@[expose] def BSTree.leafPaths : BSTree → Finset (List Bool)
  | .leaf _ => {[]}
  | .node _ l r => l.leafPaths.image (false :: ·) ∪ r.leafPaths.image (true :: ·)

/-- Threshold `mid(P_s)` at path `s` in `T`. -/
@[expose] def BSTree.pivotAt : BSTree → List Bool → ℤ
  | .leaf v, _ => v
  | .node m _ _, [] => m
  | .node _ l _, false :: s => l.pivotAt s
  | .node _ _ r, true :: s => r.pivotAt s

/-- Leaf path `s*(p)` searched for an integer `p` in `T`. -/
@[expose] def BSTree.leafPathOf : BSTree → ℤ → List Bool
  | .leaf _, _ => []
  | .node m l r, p => if m ≤ p then true :: r.leafPathOf p else false :: l.leafPathOf p

/-- Search-tree ordering invariant: left subtree holds values `< pivot`, right subtree holds
values `≥ pivot` (including `pivot` itself). -/
@[expose] def BSTree.Ordered : BSTree → Prop
  | .leaf _ => True
  | .node m l r =>
      l.Ordered ∧ r.Ordered ∧ (∀ x ∈ l.values, x < m) ∧ (∀ x ∈ r.values, m ≤ x) ∧ m ∈ r.values

/-- Height (maximum path length) of `T`. -/
@[expose] def BSTree.height : BSTree → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.height r.height + 1

/-- Upper median of a nonempty `Finset ℤ` (`disj.tex:948`). -/
private def upperMedian (Q : Finset ℤ) (hQ : Q.Nonempty) : ℤ :=
  (Q.sort (· ≤ ·))[Q.card / 2]'(by
    rw [Finset.length_sort]; exact Nat.div_lt_self hQ.card_pos (by omega))

private theorem upperMedian_mem (Q : Finset ℤ) (hQ : Q.Nonempty) : upperMedian Q hQ ∈ Q := by
  have hlen : Q.card / 2 < (Q.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact Nat.div_lt_self hQ.card_pos (by omega)
  have hmem : (Q.sort (· ≤ ·))[Q.card / 2]'hlen ∈ Q.sort (· ≤ ·) := List.getElem_mem hlen
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

/-- Strictly lower and upper halves of `Q` split at `upperMedian Q hQ`, when `2 ≤ Q.card`. -/
private theorem upperMedian_split_props (Q : Finset ℤ) (hQ : 2 ≤ Q.card) :
    let hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let m := upperMedian Q hne
    let Qlo := Q.filter (· < m)
    let Qhi := Q.filter (m ≤ ·)
    Qlo.Nonempty ∧ Qhi.Nonempty ∧ Qlo.card = Q.card / 2 ∧ Qhi.card = Q.card - Q.card / 2 := by
  intro hne m Qlo Qhi
  set L := Q.sort (· ≤ ·)
  have hlen : L.length = Q.card := Finset.length_sort _
  have hsorted : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort Q (· ≤ ·)
    have hnd : L.Pairwise (· ≠ ·) := Finset.sort_nodup Q (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hmid_lt : Q.card / 2 < L.length := by rw [hlen]; omega
  have hm_eq : m = L[Q.card / 2]'hmid_lt := rfl
  have hlo_eq : Qlo = (Finset.range (Q.card / 2)).image (fun i =>
      if h : i < L.length then L[i]'h else 0) := by
    ext x
    simp only [Qlo, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hxQ, hxm⟩
      have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxQ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxL
      refine ⟨i, ?_, by simp [hi]⟩
      by_contra hge
      have hle : Q.card / 2 ≤ i := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (lt_irrefl _) hxm
      · have := List.pairwise_iff_getElem.mp hsorted (Q.card / 2) i hmid_lt hi hlt
        omega
    · rintro ⟨i, hi, rfl⟩
      have hiL : i < L.length := lt_trans hi hmid_lt
      simp only [hiL, ↓reduceDIte]
      refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiL), ?_⟩
      exact List.pairwise_iff_getElem.mp hsorted i (Q.card / 2) hiL hmid_lt hi
  have hlo_card : Qlo.card = Q.card / 2 := by
    rw [hlo_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    have hiL : i < L.length := lt_trans (Finset.mem_range.mp hi) hmid_lt
    have hjL : j < L.length := lt_trans (Finset.mem_range.mp hj) hmid_lt
    simp only [hiL, hjL, ↓reduceDIte] at heq
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact ne_of_lt (List.pairwise_iff_getElem.mp hsorted i j hiL hjL hlt) heq
    · exact ne_of_gt (List.pairwise_iff_getElem.mp hsorted j i hjL hiL hgt) heq
  have hpart : Qlo.card + Qhi.card = Q.card := by
    have := Finset.card_filter_add_card_filter_not (s := Q) (· < m)
    simpa only [Qlo, Qhi, not_lt] using this
  have hhi_card : Qhi.card = Q.card - Q.card / 2 := by omega
  exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), hlo_card, hhi_card⟩

/-- Build a balanced binary search tree from any nonempty `Finset ℤ`. -/
def BSTree.ofFinset (Q : Finset ℤ) (hQ : Q.Nonempty) : BSTree :=
  if h2 : 2 ≤ Q.card then
    let m := upperMedian Q hQ
    let hsp := upperMedian_split_props Q h2
    .node m
      (BSTree.ofFinset (Q.filter (· < m)) hsp.1)
      (BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1)
  else
    .leaf (Q.min' hQ)
termination_by Q.card
decreasing_by
  · have := upperMedian_split_props Q h2
    omega
  · have := upperMedian_split_props Q h2
    omega

/-- Properties of `BSTree.ofFinset Q hQ`: exact values, ordering, node count `2 * |Q| - 1`, and
height `≤ Nat.clog 2 |Q|`. -/
theorem BSTree.ofFinset_props (Q : Finset ℤ) (hQ : Q.Nonempty) :
    (BSTree.ofFinset Q hQ).values = Q ∧
    (BSTree.ofFinset Q hQ).Ordered ∧
    (BSTree.ofFinset Q hQ).validPaths.card = 2 * Q.card - 1 ∧
    (BSTree.ofFinset Q hQ).height ≤ Nat.clog 2 Q.card := by
  induction hn : Q.card using Nat.strong_induction_on generalizing Q with
  | _ k ih =>
    unfold BSTree.ofFinset
    split_ifs with h2
    · set m := upperMedian Q hQ
      have hsp := upperMedian_split_props Q h2
      have hlo_lt : (Q.filter (· < m)).card < k := by rw [hsp.2.2.1, ← hn]; omega
      have hhi_lt : (Q.filter (m ≤ ·)).card < k := by rw [hsp.2.2.2, ← hn]; omega
      obtain ⟨hvl, hol, hcl, hhl⟩ := ih _ hlo_lt (Q.filter (· < m)) hsp.1 rfl
      obtain ⟨hvr, hor, hcr, hhr⟩ := ih _ hhi_lt (Q.filter (m ≤ ·)) hsp.2.1 rfl
      have hval : (BSTree.ofFinset (Q.filter (· < m)) hsp.1).values ∪
          (BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1).values = Q := by
        rw [hvl, hvr]
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases lt_or_ge x m with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
      have hord : (BSTree.node m (BSTree.ofFinset (Q.filter (· < m)) hsp.1)
          (BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1)).Ordered := by
        refine ⟨hol, hor, ?_, ?_, ?_⟩
        · intro x hx; rw [hvl] at hx; exact (Finset.mem_filter.mp hx).2
        · intro x hx; rw [hvr] at hx; exact (Finset.mem_filter.mp hx).2
        · rw [hvr]; exact Finset.mem_filter.mpr ⟨upperMedian_mem Q hQ, le_rfl⟩
      have hcard : (BSTree.node m (BSTree.ofFinset (Q.filter (· < m)) hsp.1)
          (BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1)).validPaths.card = 2 * Q.card - 1 := by
        simp only [BSTree.validPaths]
        have hnot : [] ∉ (BSTree.ofFinset (Q.filter (· < m)) hsp.1).validPaths.image (false :: ·) ∪
            (BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1).validPaths.image (true :: ·) := by
          simp
        have hdisj : Disjoint
            ((BSTree.ofFinset (Q.filter (· < m)) hsp.1).validPaths.image (false :: ·))
            ((BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1).validPaths.image (true :: ·)) := by
          refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          cases heq
        rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
          Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
          hcl, hcr, hsp.2.2.1, hsp.2.2.2]
        omega
      have hheight : (BSTree.node m (BSTree.ofFinset (Q.filter (· < m)) hsp.1)
          (BSTree.ofFinset (Q.filter (m ≤ ·)) hsp.2.1)).height ≤ Nat.clog 2 Q.card := by
        simp only [BSTree.height]
        have hclog_pos : 1 ≤ Nat.clog 2 Q.card :=
          Nat.clog_pos (by omega) (by omega)
        have hpow : Q.card ≤ 2 ^ Nat.clog 2 Q.card := Nat.le_pow_clog (by omega) Q.card
        have hhalf : Q.card - Q.card / 2 ≤ 2 ^ (Nat.clog 2 Q.card - 1) := by
          have h2pow : 2 ^ Nat.clog 2 Q.card = 2 * 2 ^ (Nat.clog 2 Q.card - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ, mul_comm]
          omega
        have hlo_le : Nat.clog 2 (Q.filter (· < m)).card ≤ Nat.clog 2 Q.card - 1 := by
          rw [hsp.2.2.1]
          exact Nat.clog_le_of_le_pow (by omega)
        have hhi_le : Nat.clog 2 (Q.filter (m ≤ ·)).card ≤ Nat.clog 2 Q.card - 1 := by
          rw [hsp.2.2.2]
          exact Nat.clog_le_of_le_pow hhalf
        omega
      rw [← hn]
      exact ⟨hval, hord, hcard, hheight⟩
    · have hcard1 : Q.card = 1 := by have := hQ.card_pos; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      rw [← hn]
      simp [BSTree.values, BSTree.Ordered, BSTree.validPaths, BSTree.height]

/-- Every `s ∈ T.validPaths` has `s.length ≤ T.height`. -/
theorem BSTree.length_le_height {T : BSTree} {s : List Bool} (hs : s ∈ T.validPaths) :
    s.length ≤ T.height := by
  induction T generalizing s with
  | leaf _ =>
    simp only [BSTree.validPaths, Finset.mem_singleton] at hs
    subst hs; simp [BSTree.height]
  | node _ l r ihl ihr =>
    simp only [BSTree.validPaths, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with rfl | ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
    · simp [BSTree.height]
    · simp only [List.length_cons, BSTree.height]
      exact Nat.add_le_add_right (le_trans (ihl hs') (le_max_left _ _)) 1
    · simp only [List.length_cons, BSTree.height]
      exact Nat.add_le_add_right (le_trans (ihr hs') (le_max_right _ _)) 1

/-- Every `s ∈ T.validPaths` has `T.pivotAt s ∈ T.values` when `T.Ordered`. -/
theorem BSTree.pivotAt_mem_values {T : BSTree} (hord : T.Ordered) {s : List Bool}
    (hs : s ∈ T.validPaths) : T.pivotAt s ∈ T.values := by
  induction T generalizing s with
  | leaf v => simp [BSTree.pivotAt, BSTree.values]
  | node m l r ihl ihr =>
    obtain ⟨hol, hor, _, _, hmr⟩ := hord
    simp only [BSTree.validPaths, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with rfl | ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
    · exact Finset.mem_union_right _ hmr
    · exact Finset.mem_union_left _ (ihl hol hs')
    · exact Finset.mem_union_right _ (ihr hor hs')

/-- `T.leafPaths` and `T.internalPaths` partition `T.validPaths`. -/
theorem BSTree.validPaths_eq_union (T : BSTree) :
    T.validPaths = T.internalPaths ∪ T.leafPaths ∧ Disjoint T.internalPaths T.leafPaths := by
  induction T with
  | leaf _ => simp [BSTree.validPaths, BSTree.internalPaths, BSTree.leafPaths]
  | node _ l r ihl ihr =>
    refine ⟨?_, ?_⟩
    · ext s
      simp only [BSTree.validPaths, BSTree.internalPaths, BSTree.leafPaths,
        Finset.mem_insert, Finset.mem_union, Finset.mem_image, ihl.1, ihr.1,
        or_and_right, exists_or]
      constructor
      · rintro (h | (h | h) | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
      · rintro ((h | h | h) | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
    · refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
      simp only [BSTree.internalPaths, BSTree.leafPaths, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image] at h1 h2
      rcases h1 with rfl | ⟨s₁, hs₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩
      · rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · rcases h2 with ⟨s₂, hs₂, h⟩ | ⟨s₂, _, h⟩
        · cases h; exact Finset.disjoint_left.mp ihl.2 hs₁ hs₂
        · cases h
      · rcases h2 with ⟨s₂, _, h⟩ | ⟨s₂, hs₂, h⟩
        · cases h
        · cases h; exact Finset.disjoint_left.mp ihr.2 hs₁ hs₂

/-- Every proper prefix of a valid path is an internal path. -/
theorem BSTree.take_mem_internalPaths {T : BSTree} {s : List Bool} (hs : s ∈ T.validPaths)
    {k : ℕ} (hk : k < s.length) : s.take k ∈ T.internalPaths := by
  induction T generalizing s k with
  | leaf _ =>
    simp only [BSTree.validPaths, Finset.mem_singleton] at hs
    subst hs; simp at hk
  | node _ l r ihl ihr =>
    simp only [BSTree.validPaths, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hs
    rcases hs with rfl | ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
    · simp at hk
    · cases k with
      | zero => simp [BSTree.internalPaths]
      | succ k' =>
        simp only [List.take_succ_cons, BSTree.internalPaths, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨s'.take k', ihl hs' (Nat.lt_of_succ_lt_succ hk), rfl⟩)
    · cases k with
      | zero => simp [BSTree.internalPaths]
      | succ k' =>
        simp only [List.take_succ_cons, BSTree.internalPaths, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨s'.take k', ihr hs' (Nat.lt_of_succ_lt_succ hk), rfl⟩)

/-- For `p ∈ T.values` in an ordered tree, `T.leafPathOf p` is a leaf path with pivot `p`, and
at every prefix `s` of `T.leafPathOf p`: if `s ∈ T.internalPaths`, then
`T.pivotAt s ≤ p ↔ (s ++ [true]) <+: T.leafPathOf p`. -/
theorem BSTree.leafPathOf_props {T : BSTree} (hord : T.Ordered) {p : ℤ} (hp : p ∈ T.values) :
    T.leafPathOf p ∈ T.leafPaths ∧
    T.pivotAt (T.leafPathOf p) = p ∧
    ∀ s ∈ T.internalPaths, s <+: T.leafPathOf p →
      (T.pivotAt s ≤ p ↔ (s ++ [true]) <+: T.leafPathOf p) := by
  induction T with
  | leaf v =>
    simp only [BSTree.values, Finset.mem_singleton] at hp
    subst hp
    simp [BSTree.leafPathOf, BSTree.leafPaths, BSTree.pivotAt, BSTree.internalPaths]
  | node m l r ihl ihr =>
    obtain ⟨hol, hor, hlt, hge, _⟩ := hord
    simp only [BSTree.values, Finset.mem_union] at hp
    rcases hp with hpl | hpr
    · have hpm : p < m := hlt p hpl
      have hnot : ¬ m ≤ p := not_le_of_gt hpm
      obtain ⟨hl1, hl2, hl3⟩ := ihl hol hpl
      refine ⟨?_, ?_, ?_⟩
      · simp only [BSTree.leafPathOf, hnot, ↓reduceIte, BSTree.leafPaths, Finset.mem_union,
          Finset.mem_image]
        exact Or.inl ⟨l.leafPathOf p, hl1, rfl⟩
      · simp only [BSTree.leafPathOf, hnot, ↓reduceIte, BSTree.pivotAt, hl2]
      · intro s hs hpref
        simp only [BSTree.leafPathOf, hnot, ↓reduceIte] at hpref ⊢
        cases s with
        | nil => simp [BSTree.pivotAt, hnot]
        | cons b s' =>
          cases b
          · simp only [BSTree.internalPaths, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image] at hs
            rcases hs with h | ⟨s'', hs'', heq⟩ | ⟨s'', _, heq⟩
            · cases h
            · cases heq
              simp only [BSTree.pivotAt, List.cons_append, List.cons_prefix_cons,
                true_and] at hpref ⊢
              exact hl3 s' hs'' hpref
            · exact Bool.noConfusion (List.cons.inj heq).1
          · simp at hpref
    · have hmp : m ≤ p := hge p hpr
      obtain ⟨hr1, hr2, hr3⟩ := ihr hor hpr
      refine ⟨?_, ?_, ?_⟩
      · simp only [BSTree.leafPathOf, hmp, ↓reduceIte, BSTree.leafPaths, Finset.mem_union,
          Finset.mem_image]
        exact Or.inr ⟨r.leafPathOf p, hr1, rfl⟩
      · simp only [BSTree.leafPathOf, hmp, ↓reduceIte, BSTree.pivotAt, hr2]
      · intro s hs hpref
        simp only [BSTree.leafPathOf, hmp, ↓reduceIte] at hpref ⊢
        cases s with
        | nil => simp [BSTree.pivotAt, hmp]
        | cons b s' =>
          cases b
          · simp at hpref
          · simp only [BSTree.internalPaths, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image] at hs
            rcases hs with h | ⟨s'', _, heq⟩ | ⟨s'', hs'', heq⟩
            · cases h
            · exact Bool.noConfusion (List.cons.inj heq).1
            · cases heq
              simp only [BSTree.pivotAt, List.cons_append, List.cons_prefix_cons,
                true_and] at hpref ⊢
              exact hr3 s' hs'' hpref

/-- No leaf path is a proper prefix of any valid path. -/
private theorem BSTree.not_strict_prefix_of_leaf {T : BSTree} {s₁ s₂ : List Bool}
    (h1 : s₁ ∈ T.leafPaths) (h2 : s₂ ∈ T.validPaths) (hpref : s₁ <+: s₂) : s₁ = s₂ := by
  induction T generalizing s₁ s₂ with
  | leaf _ =>
    simp only [BSTree.leafPaths, Finset.mem_singleton] at h1
    simp only [BSTree.validPaths, Finset.mem_singleton] at h2
    rw [h1, h2]
  | node _ l r ihl ihr =>
    simp only [BSTree.leafPaths, Finset.mem_union, Finset.mem_image] at h1
    simp only [BSTree.validPaths, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h2
    rcases h1 with ⟨t₁, ht₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩
    · rcases h2 with rfl | ⟨t₂, ht₂, rfl⟩ | ⟨t₂, _, rfl⟩
      · simp at hpref
      · exact congrArg (false :: ·) (ihl ht₁ ht₂ (by simpa using hpref))
      · simp at hpref
    · rcases h2 with rfl | ⟨t₂, _, rfl⟩ | ⟨t₂, ht₂, rfl⟩
      · simp at hpref
      · simp at hpref
      · exact congrArg (true :: ·) (ihr ht₁ ht₂ (by simpa using hpref))

/-- Threshold gate output `g_s(p)` in the binary-search gadget (`disj.tex:969-982`, with the
repaired threshold `t_g[s] = mid(P_s) + W * N_1(s)`). -/
@[expose] def bsEval (T : BSTree) (W p : ℤ) (s : List Bool) : Bool :=
  decide (T.pivotAt s + W * (s.count true : ℤ) ≤
    p + ∑ k : Fin s.length,
      (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ))
termination_by s.length
decreasing_by
  all_goals simp_wf

/-- Characterization of when `bsEval T W p s` outputs `true`. -/
theorem bsEval_eq_true_iff (T : BSTree) (W p : ℤ) (s : List Bool) :
    bsEval T W p s = true ↔
      T.pivotAt s + W * (s.count true : ℤ) ≤
        p + ∑ k : Fin s.length,
          (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ) := by
  rw [bsEval, decide_eq_true_eq]

/-- Helper: `s.count true` equals the sum of `(s[k]).toNat` over `k : Fin s.length`. -/
private theorem count_true_eq_sum_fin (s : List Bool) :
    (s.count true : ℤ) = ∑ k : Fin s.length, ((s[k]).toNat : ℤ) := by
  induction s with
  | nil => simp
  | cons b s' ih =>
    change ((b :: s').count true : ℤ) = ∑ k : Fin (s'.length + 1), (((b :: s')[k]).toNat : ℤ)
    rw [Fin.sum_univ_succ]
    cases b <;> simp [ih]; ring

/-- Helper: if `s₁` and `s₂` are lists with `¬ s₁ <+: s₂` and `¬ s₂ <+: s₁`, there exists a
smallest index `k < min s₁.length s₂.length` where `s₁.take k = s₂.take k` and `s₁[k] ≠ s₂[k]`. -/
private theorem exists_first_diff {α : Type*} {s₁ s₂ : List α}
    (h12 : ¬ s₁ <+: s₂) (h21 : ¬ s₂ <+: s₁) :
    ∃ (k : ℕ) (hk₁ : k < s₁.length) (hk₂ : k < s₂.length),
      s₁.take k = s₂.take k ∧ s₁[k]'hk₁ ≠ s₂[k]'hk₂ := by
  classical
  induction s₁ generalizing s₂ with
  | nil => exact absurd (List.nil_prefix) h12
  | cons a₁ t₁ ih =>
    cases s₂ with
    | nil => exact absurd List.nil_prefix h21
    | cons a₂ t₂ =>
      by_cases ha : a₁ = a₂
      · subst ha
        have ht12 : ¬ t₁ <+: t₂ := fun h => h12 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have ht21 : ¬ t₂ <+: t₁ := fun h => h21 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        obtain ⟨k, hk1, hk2, htake, hne⟩ := ih ht12 ht21
        exact ⟨k + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, by simp [htake], hne⟩
      · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, ha⟩

/-- **Claim 5 (`clm:t_max<p`, `disj.tex:990-1047`)**: for any ordered tree `T`, margin `W > 0`,
and `p ∈ T.values` such that `∀ q ∈ T.values, p - q < W`:
(i) for `s ∈ T.internalPaths`, `bsEval T W p s = true ↔ (s ++ [true]) <+: T.leafPathOf p`;
(ii) for `s ∈ T.leafPaths`, `bsEval T W p s = true ↔ s = T.leafPathOf p`. -/
theorem claim_t_max_le_p {T : BSTree} (hord : T.Ordered) {W p : ℤ}
    (hW0 : 0 ≤ W) (hW : ∀ q ∈ T.values, p - q < W) (hp : p ∈ T.values) :
    (∀ s ∈ T.internalPaths,
      bsEval T W p s = true ↔ (s ++ [true]) <+: T.leafPathOf p) ∧
    (∀ s ∈ T.leafPaths,
      bsEval T W p s = true ↔ s = T.leafPathOf p) := by
  obtain ⟨hleaf_mem, hleaf_piv, hpref_iff⟩ := T.leafPathOf_props hord hp
  set sstar := T.leafPathOf p
  have hmain : ∀ n (s : List Bool), s.length = n → s ∈ T.validPaths →
      (s ∈ T.internalPaths → (bsEval T W p s = true ↔ (s ++ [true]) <+: sstar)) ∧
      (s ∈ T.leafPaths → (bsEval T W p s = true ↔ s = sstar)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hslen hsval
      have hih_take : ∀ k : Fin s.length,
          bsEval T W p (s.take k.1) = true ↔ (s.take k.1 ++ [true]) <+: sstar := by
        intro k
        have hklt : (s.take k.1).length < n := by
          rw [List.length_take, Nat.min_eq_left (le_of_lt k.isLt)]
          exact hslen ▸ k.isLt
        have hki : s.take k.1 ∈ T.internalPaths := T.take_mem_internalPaths hsval k.isLt
        have hkv : s.take k.1 ∈ T.validPaths := by
          rw [T.validPaths_eq_union.1]; exact Finset.mem_union_left _ hki
        exact (ih _ hklt _ rfl hkv).1 hki
      by_cases hpref : s <+: sstar
      · -- `s` is a prefix of `sstar`: every prefix gate matches `s[k]`.
        have hsum_eq :
            (∑ k : Fin s.length,
              (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ)) =
            W * (s.count true : ℤ) := by
          rw [count_true_eq_sum_fin, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpref_k : (s.take k.1 ++ [s[k]]) <+: sstar := by
            have h1 : s.take (k.1 + 1) <+: s := List.take_prefix (k.1 + 1) s
            have h2 : s.take (k.1 + 1) = s.take k.1 ++ [s[k]] :=
              List.take_succ_eq_append_getElem k.isLt
            rw [← h2]
            exact h1.trans hpref
          cases hb : s[k]
          · have hfalse : bsEval T W p (s.take k.1) = false := by
              refine Bool.eq_false_iff.mpr fun ht => ?_
              have h1 := (hih_take k).mp ht
              rw [hb] at hpref_k
              rcases h1 with ⟨r₁, hr₁⟩
              rcases hpref_k with ⟨r₂, hr₂⟩
              have hlen_eq : (s.take k.1).length < sstar.length := by
                have hlen1 := congrArg List.length hr₁
                rw [List.length_append, List.length_append, List.length_singleton] at hlen1
                omega
              have heq1 : sstar[(s.take k.1).length]'hlen_eq = true := by
                simp [← hr₁]
              have heq2 : sstar[(s.take k.1).length]'hlen_eq = false := by
                simp [← hr₂]
              rw [heq1] at heq2
              exact Bool.noConfusion heq2
            simp [hfalse]
          · have htrue : bsEval T W p (s.take k.1) = true := by
              rw [hb] at hpref_k
              exact (hih_take k).mpr hpref_k
            simp [htrue]
        have heval : bsEval T W p s = true ↔ T.pivotAt s ≤ p := by
          rw [bsEval, decide_eq_true_eq, hsum_eq]
          omega
        refine ⟨fun hsi => heval.trans (hpref_iff s hsi hpref), fun hsl => ?_⟩
        have heq_s : s = sstar := T.not_strict_prefix_of_leaf hsl
          (by rw [T.validPaths_eq_union.1]; exact Finset.mem_union_right _ hleaf_mem) hpref
        rw [heval, heq_s, hleaf_piv]
        simp
      · -- `s` is NOT a prefix of `sstar`: find first diverging index `k₀`.
        have hnot_rev : ¬ sstar <+: s := fun hrev =>
          hpref ((T.not_strict_prefix_of_leaf hleaf_mem hsval hrev) ▸ List.prefix_refl sstar)
        obtain ⟨k₀, hk₀_s, hk₀_st, htake_eq, hdiff⟩ := exists_first_diff hpref hnot_rev
        have hsum_le :
            (∑ k : Fin s.length,
              (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ)) ≤
            W * (s.count true : ℤ) - W := by
          have hterm_le : ∀ k : Fin s.length,
              (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ) ≤
              W * ((s[k]).toNat : ℤ) := by
            intro k
            cases s[k] <;> cases bsEval T W p (s.take k.1) <;> simp <;> linarith
          have hk₀_gap :
              (if s[k₀]'hk₀_s then W else -W) *
                  ((bsEval T W p (s.take k₀)).toNat : ℤ) + W ≤
              W * ((s[k₀]'hk₀_s).toNat : ℤ) := by
            have hst_take : sstar.take (k₀ + 1) = s.take k₀ ++ [sstar[k₀]'hk₀_st] := by
              rw [List.take_succ_eq_append_getElem hk₀_st, htake_eq]
            have hst_pref : (s.take k₀ ++ [sstar[k₀]'hk₀_st]) <+: sstar := by
              rw [← hst_take]; exact List.take_prefix _ _
            cases hsk : s[k₀]'hk₀_s <;> cases hstk : sstar[k₀]'hk₀_st
            · exact absurd (hsk.trans hstk.symm) hdiff
            · rw [hstk] at hst_pref
              have htrue : bsEval T W p (s.take k₀) = true := (hih_take ⟨k₀, hk₀_s⟩).mpr hst_pref
              simp [htrue]
            · rw [hstk] at hst_pref
              have hfalse : bsEval T W p (s.take k₀) = false := by
                refine Bool.eq_false_iff.mpr fun ht => ?_
                have h1 := (hih_take ⟨k₀, hk₀_s⟩).mp ht
                dsimp only at h1
                rcases h1 with ⟨r₁, hr₁⟩
                rcases hst_pref with ⟨r₂, hr₂⟩
                have hlen_eq : (s.take k₀).length < sstar.length := by
                  have hlen1 := congrArg List.length hr₁
                  rw [List.length_append, List.length_append, List.length_singleton] at hlen1
                  omega
                have e1 : sstar[(s.take k₀).length]'hlen_eq = true := by simp [← hr₁]
                have e2 : sstar[(s.take k₀).length]'hlen_eq = false := by simp [← hr₂]
                rw [e1] at e2; exact Bool.noConfusion e2
              simp [hfalse]
            · exact absurd (hsk.trans hstk.symm) hdiff
          let k₀Fin : Fin s.length := ⟨k₀, hk₀_s⟩
          have hk₀_gap' :
              (if s[k₀Fin] = true then W else -W) *
                  ((bsEval T W p (s.take k₀Fin.1)).toNat : ℤ) + W ≤
              W * ((s[k₀Fin]).toNat : ℤ) := hk₀_gap
          have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin s.length)))
            (f := fun k => (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ))
            (a := k₀Fin) (Finset.mem_univ _)
          have hsplit2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin s.length)))
            (f := fun k => W * ((s[k]).toNat : ℤ))
            (a := k₀Fin) (Finset.mem_univ _)
          have hrest :
              ∑ k ∈ (Finset.univ : Finset (Fin s.length)).erase k₀Fin,
                (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ) ≤
              ∑ k ∈ (Finset.univ : Finset (Fin s.length)).erase k₀Fin, W * ((s[k]).toNat : ℤ) :=
            Finset.sum_le_sum fun k _ => hterm_le k
          rw [count_true_eq_sum_fin, Finset.mul_sum]
          linarith
        have hpiv_lt : p - T.pivotAt s < W := hW (T.pivotAt s) (T.pivotAt_mem_values hord hsval)
        have heval_false : bsEval T W p s = false := by
          rw [bsEval, decide_eq_false_iff_not]
          linarith
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · simp only [heval_false, Bool.false_eq_true, false_iff]
          intro h1
          exact hpref ((List.prefix_append s [true]).trans h1)
        · simp only [heval_false, Bool.false_eq_true, false_iff]
          intro heq
          exact hpref (heq ▸ List.prefix_refl sstar)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hv : s ∈ T.validPaths := by rw [T.validPaths_eq_union.1]; exact Finset.mem_union_left _ hs
    exact (hmain s.length s rfl hv).1 hs
  · have hv : s ∈ T.validPaths := by rw [T.validPaths_eq_union.1]; exact Finset.mem_union_right _ hs
    exact (hmain s.length s rfl hv).2 hs

/-- **Claim 6 (`clm:p<t_max`, `disj.tex:1049-1054`)**: if `p` is strictly below every value in an
ordered tree `T` (equivalently `p < t_max = min T.values`) and `0 ≤ W`, then every gate `g_s`
in `T` outputs `false`. -/
theorem claim_p_lt_t_max {T : BSTree} (hord : T.Ordered) {W p : ℤ}
    (hW0 : 0 ≤ W) (hlt : ∀ q ∈ T.values, p < q) :
    ∀ s ∈ T.validPaths, bsEval T W p s = false := by
  have hmain : ∀ n (s : List Bool), s.length = n → s ∈ T.validPaths → bsEval T W p s = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hslen hsval
      have hzero : ∀ k : Fin s.length, bsEval T W p (s.take k.1) = false := by
        intro k
        have hklt : (s.take k.1).length < n := by
          rw [List.length_take, Nat.min_eq_left (le_of_lt k.isLt)]
          exact hslen ▸ k.isLt
        have hki : s.take k.1 ∈ T.internalPaths := T.take_mem_internalPaths hsval k.isLt
        have hkv : s.take k.1 ∈ T.validPaths := by
          rw [T.validPaths_eq_union.1]; exact Finset.mem_union_left _ hki
        exact ih _ hklt _ rfl hkv
      rw [bsEval, decide_eq_false_iff_not]
      have hsum0 : (∑ k : Fin s.length,
          (if s[k] then W else -W) * ((bsEval T W p (s.take k.1)).toNat : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hzero k]
      rw [hsum0, add_zero]
      have hp_lt : p < T.pivotAt s := hlt (T.pivotAt s) (T.pivotAt_mem_values hord hsval)
      have hW_nonneg : 0 ≤ W * (s.count true : ℤ) := mul_nonneg hW0 (Int.natCast_nonneg _)
      linarith
  intro s hs
  exact hmain s.length s rfl hs

/-- Activity bound for `bsEval` when `p ∈ T.values`: at most `T.height + 1` nodes in
`T.validPaths` evaluate to `true`. -/
theorem card_active_bsEval_le {T : BSTree} (hord : T.Ordered) {W p : ℤ}
    (hW0 : 0 ≤ W) (hW : ∀ q ∈ T.values, p - q < W) (hp : p ∈ T.values) :
    (T.validPaths.filter fun s => bsEval T W p s = true).card ≤ T.height + 1 := by
  obtain ⟨hi, hl⟩ := claim_t_max_le_p hord hW0 hW hp
  set sstar := T.leafPathOf p
  have hleaf_mem : sstar ∈ T.leafPaths := (T.leafPathOf_props hord hp).1
  have hleaf_val : sstar ∈ T.validPaths := by
    rw [T.validPaths_eq_union.1]; exact Finset.mem_union_right _ hleaf_mem
  have hsub : T.validPaths.filter (fun s => bsEval T W p s = true) ⊆
      (Finset.range (sstar.length + 1)).image (fun k => sstar.take k) := by
    intro s hs
    obtain ⟨hsval, hst⟩ := Finset.mem_filter.mp hs
    rw [T.validPaths_eq_union.1, Finset.mem_union] at hsval
    rcases hsval with hsi | hsl
    · have hpref := (hi s hsi).mp hst
      have hsp : s <+: sstar := (List.prefix_append s [true]).trans hpref
      refine Finset.mem_image.mpr ⟨s.length, Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_succ_of_le hsp.length_le
      · exact (List.prefix_iff_eq_take.mp hsp).symm
    · have heq := (hl s hsl).mp hst
      subst heq
      exact Finset.mem_image.mpr ⟨sstar.length, Finset.mem_range.mpr (Nat.lt_succ_self _),
        List.take_length⟩
  calc
    (T.validPaths.filter fun s => bsEval T W p s = true).card
        ≤ ((Finset.range (sstar.length + 1)).image (fun k => sstar.take k)).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.range (sstar.length + 1)).card := Finset.card_image_le
    _ = sstar.length + 1 := Finset.card_range _
    _ ≤ T.height + 1 := Nat.add_le_add_right (T.length_le_height hleaf_val) 1

/-! ### Silent-Range Splitting of Attained Potentials -/

/-- Splitting any finite set `A ⊆ ℤ` of scaled potentials around an order-connected silent range
`I` into two disjoint subsets `P⁺` (above `I`) and `P⁻` (below `I`) such that:
* `p ∈ P⁺ ∨ p ∈ P⁻ ↔ (p : ℝ) / α - t ∉ I`,
* every `p ∈ A \ P⁺` lies strictly below every `q ∈ P⁺`,
* every `p ∈ A \ P⁻` lies strictly above every `q ∈ P⁻` (so `-p < -q` for all `q ∈ P⁻`). -/
theorem split_active_potentials {I : Set ℝ} (hI : Set.OrdConnected I)
    {α t : ℝ} (hα : 0 < α) (A : Finset ℤ) :
    ∃ (Ppos Pneg : Finset ℤ),
      Ppos ⊆ A ∧ Pneg ⊆ A ∧ Disjoint Ppos Pneg ∧
      (∀ p ∈ A, (p ∈ Ppos ∨ p ∈ Pneg) ↔ (p : ℝ) / α - t ∉ I) ∧
      (∀ p ∈ A, p ∉ Ppos → ∀ q ∈ Ppos, p < q) ∧
      (∀ p ∈ A, p ∉ Pneg → ∀ q ∈ Pneg, q < p) := by
  classical
  by_cases hIne : I.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hIne
    let Ppos : Finset ℤ := A.filter fun p : ℤ => (p : ℝ) / α - t ∉ I ∧ x₀ < (p : ℝ) / α - t
    let Pneg : Finset ℤ := A.filter fun p : ℤ => (p : ℝ) / α - t ∉ I ∧ (p : ℝ) / α - t < x₀
    refine ⟨Ppos, Pneg, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
    · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hgt := (Finset.mem_filter.mp h1).2.2
      have hlt := (Finset.mem_filter.mp h2).2.2
      linarith
    · intro p hp
      simp only [Ppos, Pneg, Finset.mem_filter, hp, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hnot
        rcases lt_trichotomy ((p : ℝ) / α - t) x₀ with hlt | heq | hgt
        · exact Or.inr ⟨hnot, hlt⟩
        · exact absurd (heq ▸ hx₀) hnot
        · exact Or.inl ⟨hnot, hgt⟩
    · intro p hp hnot q hq
      obtain ⟨_, hqnot, hqgt⟩ := Finset.mem_filter.mp hq
      by_contra hge
      have hqp : (q : ℝ) ≤ (p : ℝ) := Int.cast_le.mpr (not_lt.mp hge)
      have hqp' : (q : ℝ) / α - t ≤ (p : ℝ) / α - t := by
        linarith [div_le_div_of_nonneg_right hqp hα.le]
      have hpgt : x₀ < (p : ℝ) / α - t := lt_of_lt_of_le hqgt hqp'
      have hpI : (p : ℝ) / α - t ∈ I := by
        by_contra hpnot
        exact hnot (Finset.mem_filter.mpr ⟨hp, hpnot, hpgt⟩)
      exact hqnot (hI.out hx₀ hpI ⟨le_of_lt hqgt, hqp'⟩)
    · intro p hp hnot q hq
      obtain ⟨_, hqnot, hqlt⟩ := Finset.mem_filter.mp hq
      by_contra hle
      have hpq : (p : ℝ) ≤ (q : ℝ) := Int.cast_le.mpr (not_lt.mp hle)
      have hpq' : (p : ℝ) / α - t ≤ (q : ℝ) / α - t := by
        linarith [div_le_div_of_nonneg_right hpq hα.le]
      have hplt : (p : ℝ) / α - t < x₀ := lt_of_le_of_lt hpq' hqlt
      have hpI : (p : ℝ) / α - t ∈ I := by
        by_contra hpnot
        exact hnot (Finset.mem_filter.mpr ⟨hp, hpnot, hplt⟩)
      exact hqnot (hI.out hpI hx₀ ⟨hpq', le_of_lt hqlt⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hIne
    refine ⟨A, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _,
      ?_, ?_, ?_⟩
    · intro p hp; simp [hp, hIne]
    · intro p hp hnot; exact absurd hp hnot
    · intro _ _ _ q hq; exact absurd hq (Finset.notMem_empty q)


end Papers.arxiv_2107_00223
