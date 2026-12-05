module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Quantum Computers Can
   Find Quadratic Nonresidues in Deterministic Polynomial Time", arXiv:2106.03991,
   https://arxiv.org/abs/2106.03991. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03991.AmplitudeAnalysis
public import Papers.arxiv_2106_03991.EqpGates
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Quantum Polynomial-Time (`EQP_ℂ`) Algorithm for Quadratic Nonresidues

Formalizes Section 5 (`main.tex`, lines 344–419) of
Thomas G. Draper, *Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial
Time* (`arXiv:2106.03991`), including Algorithm 1 (``, `main.tex:379-404`) and
the claim that finding a quadratic nonresidue modulo a prime lies in `EQP_ℂ` (and in fact in
`EQP_{ℚ̄}`, as noted at `main.tex:354, 359`).

## Main definitions

* `Papers.arxiv_2106_03991.qnrIndicatorBits`, `qnrBoolCircuits`: polynomial-time classical
  indicator `[J(x | p) = -1 ∧ x < p]` compiled via
  `Cslib.Complexity.CircuitValue.exists_uniformCircuits`.
* `Papers.arxiv_2106_03991.qnrAlgorithmCircuit`: complete `Cslib.Quantum.Circuit` realization
  of Algorithm 1 (``, `main.tex:379-404`) over
  `EqpGateSet {z | IsAlgebraic ℚ z}`.

## Main results

* `computableInPolyTime_qnrIndicatorBits`: the Jacobi-symbol and comparator indicator
  `[J(x | p) = -1 ∧ x < p]` is `ComputableInPolyTime`.
* `qnrAlgorithmCircuit_isOver_eqpAlgebraic`, `qnrAlgorithmCircuit_isOver_eqpC`: every gate of
  Algorithm 1 belongs to `EqpGateSet {z : ℂ | IsAlgebraic ℚ z} ⊆ EqpGateSet Set.univ`.
* `qnrAlgorithmCircuit_polySize`, `qnrAlgorithmCircuit_skeleton_polyTime`: qubit count and gate
  count are polynomially bounded in `Nat.size p`, and the classical circuit skeleton is generated
  in polynomial time from `p` in binary.
* `run_qnrAlgorithmCircuit`: starting from `|0…0⟩`, Algorithm 1 prepares the exact state
  `padZeros _ (qnrFinalState p)` with all ancillas uncomputed to `|0⟩`.
* `measure_qnrAlgorithmCircuit_uniform_qnr`, `measureProb_qnrAlgorithmCircuit_isQnr_eq_one`:
  measuring the first `n = qnrBitWidth p` qubits yields each quadratic nonresidue in
  `{1, …, p - 1}` with exact probability `2 / (p - 1)`, every other outcome with probability `0`,
  and a quadratic nonresidue modulo `p` with probability `1`.
* `complete_deterministic_qnr_for_all_odd_primes`: combines Section 2 (`p % 8 ≠ 1` → `-1` or `2`)
  with Algorithm 1 (`p % 8 = 1`) for every odd prime `p`.
-/

public section

namespace Papers.arxiv_2106_03991

open Cslib.Quantum Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### Polynomial-time indicator function and uniform Boolean circuits -/

/-- Classical bitstring indicator corresponding to Algorithm 1 Steps 2–3 (`main.tex:371-375`):
splits a raw bitstring `w` of length `2 * n` into its first half `x` and second half `p`
(LSB-first binary) and outputs `isQnrLt p x = [J(x | p) = -1 ∧ x < p]`. -/
def qnrIndicatorBits (w : List Bool) : Bool :=
  let half := w.length / 2
  let x := ofBits (w.take half)
  let p := ofBits (w.drop half)
  isQnrLt p x

/-- The indicator `qnrIndicatorBits` is computable in deterministic polynomial time on a
multi-tape Turing machine (reusing `ComputableInPolyTime.binary_jacobiSym` and `binary_lt`). -/
theorem computableInPolyTime_qnrIndicatorBits :
    ComputableInPolyTime qnrIndicatorBits encBits encBool := by
  have hlen : ComputableInPolyTime List.length encBits encUnary :=
    ComputableInPolyTime.length encBool
  have hhalf : ComputableInPolyTime (fun w : List Bool ↦ w.length / 2) encBits encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp hlen
  have htake : ComputableInPolyTime (fun w : List Bool ↦ w.take (w.length / 2)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' hhalf
  have hdrop : ComputableInPolyTime (fun w : List Bool ↦ w.drop (w.length / 2)) encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' hhalf
  have hx : ComputableInPolyTime (fun w : List Bool ↦ ofBits (w.take (w.length / 2)))
      encBits encNat := ComputableInPolyTime.bitsToNat.comp htake
  have hp : ComputableInPolyTime (fun w : List Bool ↦ ofBits (w.drop (w.length / 2)))
      encBits encNat := ComputableInPolyTime.bitsToNat.comp hdrop
  have hjac : ComputableInPolyTime
      (fun w : List Bool ↦ decide (jacobiSym ((ofBits (w.take (w.length / 2)) : ℕ) : ℤ)
        (ofBits (w.drop (w.length / 2))) < 0)) encBits encBool :=
    ComputableInPolyTime.intBin_isNeg.comp (ComputableInPolyTime.binary_jacobiSym' hx hp)
  have hlt : ComputableInPolyTime
      (fun w : List Bool ↦ decide (ofBits (w.take (w.length / 2)) <
        ofBits (w.drop (w.length / 2)))) encBits encBool :=
    ComputableInPolyTime.binary_lt' hx hp
  have hand : ComputableInPolyTime
      (fun w : List Bool ↦ decide (jacobiSym ((ofBits (w.take (w.length / 2)) : ℕ) : ℤ)
        (ofBits (w.drop (w.length / 2))) < 0) &&
        decide (ofBits (w.take (w.length / 2)) < ofBits (w.drop (w.length / 2)))) encBits encBool :=
    by fun_prop
  refine hand.of_enc_eq fun w ↦ congrArg encBool ?_
  simp only [qnrIndicatorBits]
  exact isQnrLt_eq_decide_lt_zero _ _

/-- Polynomial-time uniform family of De Morgan Boolean circuits computing `qnrIndicatorBits`,
obtained via `Cslib.Complexity.CircuitValue.exists_uniformCircuits`. -/
noncomputable def qnrBoolCircuits : (m : ℕ) → Cslib.Circuits.Circuit signature m 1 :=
  (CircuitValue.exists_uniformCircuits computableInPolyTime_qnrIndicatorBits).choose

/-- The De Morgan circuit codes of `qnrBoolCircuits` are computable in polynomial time from the
input width in unary. -/
theorem computableInPolyTime_qnrBoolCircuits_code :
    ComputableInPolyTime (fun m ↦ (qnrBoolCircuits m).code) encUnary encCode :=
  (CircuitValue.exists_uniformCircuits computableInPolyTime_qnrIndicatorBits).choose_spec.1

/-- Correctness of `qnrBoolCircuits` on every bitstring `w`. -/
theorem eval_qnrBoolCircuits (w : List Bool) :
    (qnrBoolCircuits w.length).eval interpretation (fun i ↦ w[i]) 0 = qnrIndicatorBits w :=
  (CircuitValue.exists_uniformCircuits computableInPolyTime_qnrIndicatorBits).choose_spec.2 w

/-- Step 3 (`main.tex:391`) comparator size note: `Cslib.Circuits.Boolean.leCircuit` compares
two `n`-bit numbers in `5 * n + 1 = O(n)` De Morgan gates. -/
theorem comparator_circuit_size (n : ℕ) : (leCircuit n).size = 5 * n + 1 :=
  size_leCircuit n

/-! ### Full Algorithm 1 (``) Quantum Circuit -/

/-- Number of De Morgan gates in the indicator circuit for width `2 * n`. -/
noncomputable def qnrBoolGateCount (n : ℕ) : ℕ :=
  (qnrBoolCircuits (2 * n)).code.1.length

/-- Zero qubit index for reversible compilation of the indicator circuit on `2 * n` inputs. -/
noncomputable def qnrZeroWire (n : ℕ) : ℕ :=
  2 * n + qnrBoolGateCount n

/-- Clean flag qubit holding `f(x) = [J(x | p) = -1 ∧ x < p]`. -/
noncomputable def qnrFlagWire (n : ℕ) : ℕ :=
  qnrZeroWire n + 1

/-- Starting wire of the `n + 1` Grover zero-test scratch qubits. -/
noncomputable def qnrGroverScratch (n : ℕ) : ℕ :=
  qnrFlagWire n + 1

/-- Total qubit register width of Algorithm 1 for input `p`: `3 * n + G + 3`. -/
noncomputable def qnrCircuitWidth (p : ℕ) : ℕ :=
  qnrGroverScratch (qnrBitWidth p) + qnrBitWidth p + 1

/-- Classical NOT gates loading the `n`-bit binary representation of `p` onto wires
`n, …, 2 * n - 1`. -/
def loadPrimeCodes (p : ℕ) : List GateCode :=
  ((List.range (qnrBitWidth p)).filter fun i ↦ p.testBit i).map
    fun i ↦ (false, qnrBitWidth p + i, [])

/-- Reversible classical gate codes computing `f(x) = [J(x | p) = -1 ∧ x < p]` into `qnrFlagWire n`
(Steps 2–3 of Algorithm 1, `main.tex:389-392`). -/
noncomputable def qnrIndicatorCodes (n : ℕ) : List GateCode :=
  let code := (qnrBoolCircuits (2 * n)).code
  let z := qnrZeroWire n
  Reversible.codes (2 * n) z code.1 ++
    [(false, qnrFlagWire n, [Reversible.outQubit z (code.2.getD 0 0)])]

/-- Stage 1–3 gate codes (load `p`, apply `H^{⊗ n}`, compute indicator `f(x)` into `flag`). -/
noncomputable def qnrPrefixCodes (p : ℕ) : List GateCode :=
  loadPrimeCodes p ++ hadamardCodes 0 (qnrBitWidth p) ++ qnrIndicatorCodes (qnrBitWidth p)

/-- Stage 6–7 gate codes (uncompute indicator `f(x)`, uncompute `p`, Grover diffusion `H R_0 H`). -/
noncomputable def qnrSuffixCodes (p : ℕ) : List GateCode :=
  (qnrIndicatorCodes (qnrBitWidth p)).reverse ++ (loadPrimeCodes p).reverse ++
    groverDiffusionCodes (qnrBitWidth p) (qnrGroverScratch (qnrBitWidth p))

private theorem qnrCircuitWidth_pos (p : ℕ) : 0 < qnrCircuitWidth p := by
  simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]
  omega

private theorem qnrFlagWire_lt_width (p : ℕ) : qnrFlagWire (qnrBitWidth p) < qnrCircuitWidth p := by
  simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]
  omega

private theorem qnrFlagWire_ne_zero (p : ℕ) : qnrFlagWire (qnrBitWidth p) ≠ 0 := by
  simp only [qnrFlagWire, qnrZeroWire]
  omega

/-- Complete `Cslib.Quantum.Circuit` realizing Algorithm 1 (``,
`main.tex:379-404`) over `EqpGateSet {z : ℂ | IsAlgebraic ℚ z} ⊆ EqpGateSet Set.univ`:
- Steps 1–3: prepare `|p⟩`, apply `H^{⊗ n}` on wires `0, …, n - 1`, compute `f(x)` into `flag`;
- Step 4: controlled phase rotation by `-2 * θ` on `(flag, 0)` (odd QNRs `< p`);
- Step 5: single-qubit phase rotation by `θ` on `flag` (all QNRs `< p`);
- Step 6: uncompute `f(x)` and `|p⟩`;
- Step 7: Grover inversion about the mean on wires `0, …, n - 1` (with global phase `-I`). -/
noncomputable def qnrAlgorithmCircuit (p : ℕ) : Circuit (qnrCircuitWidth p) :=
  compileCodesToEqp (qnrCircuitWidth p) (qnrPrefixCodes p) ++
    [ placedCtrlPhaseGate (-2 * rotationAngle p) (qnrFlagWire_lt_width p)
        (qnrCircuitWidth_pos p) (qnrFlagWire_ne_zero p),
      placedPhaseGate (rotationAngle p) (qnrFlagWire_lt_width p) ] ++
    compileCodesToEqp (qnrCircuitWidth p) (qnrSuffixCodes p) ++
    [ negIdPlacedGate (qnrCircuitWidth_pos p) ]

/-! ### `EQP_{ℚ̄}` and `EQP_ℂ` gate-set membership -/

private theorem exp_neg_two_I_rotationAngle_isAlgebraic {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 1) :
    IsAlgebraic ℚ (Complex.exp (Complex.I * ((-2 * rotationAngle p : ℝ) : ℂ))) := by
  have h1 : Complex.exp (Complex.I * ((-2 * rotationAngle p : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (rotationAngle p : ℂ)) ^ 2)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [h1]
  exact ((exp_I_rotationAngle_isAlgebraic hp4).pow 2).inv

/-- Section 5.1 (`main.tex:354, 359`): every gate of `qnrAlgorithmCircuit p` belongs to
`EqpGateSet {z : ℂ | IsAlgebraic ℚ z}` (`EQP_{ℚ̄}`). -/
theorem qnrAlgorithmCircuit_isOver_eqpAlgebraic {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Circuit.IsOver (EqpGateSet {z : ℂ | IsAlgebraic ℚ z}) (qnrAlgorithmCircuit p) := by
  intro g hg
  simp only [qnrAlgorithmCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((hg | (rfl | rfl)) | hg) | rfl
  · exact isOver_compileCodesToEqp _ _ g hg
  · exact mem_eqpGateSet_algebraic_placedCtrlPhaseGate _ _ _
      (exp_neg_two_I_rotationAngle_isAlgebraic hp4)
  · exact mem_eqpGateSet_algebraic_placedPhaseGate _ (exp_I_rotationAngle_isAlgebraic hp4)
  · exact isOver_compileCodesToEqp _ _ g hg
  · exact mem_eqpGateSet_algebraic_negIdPlacedGate _

/-- Section 5.1 (`main.tex:359`): every gate of `qnrAlgorithmCircuit p` belongs to
`EqpGateSet Set.univ` (`EQP_ℂ`). -/
theorem qnrAlgorithmCircuit_isOver_eqpC {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Circuit.IsOver (EqpGateSet Set.univ) (qnrAlgorithmCircuit p) :=
  fun g hg ↦ eqpGateSet_mono (Set.subset_univ _)
    (qnrAlgorithmCircuit_isOver_eqpAlgebraic hp4 g hg)

/-! ### Polynomial-time uniformity and polynomial circuit size -/

/-- The classical gate-code skeleton `(qnrPrefixCodes p, qnrSuffixCodes p)` and qubit register
width `qnrCircuitWidth p` are computable in deterministic polynomial time from `p` (encoded in
binary `encNat`). -/
theorem qnrAlgorithmCircuit_skeleton_polyTime :
    ComputableInPolyTime qnrCircuitWidth encNat encUnary ∧
      ComputableInPolyTime qnrPrefixCodes encNat (encList encGateCode) ∧
      ComputableInPolyTime qnrSuffixCodes encNat (encList encGateCode) := by
  have hn : ComputableInPolyTime qnrBitWidth encNat encUnary :=
    ComputableInPolyTime.binary_size.of_enc_eq fun p ↦
      congrArg encUnary (qnrBitWidth_eq_size p)
  have h2n : ComputableInPolyTime (fun p ↦ 2 * qnrBitWidth p) encNat encUnary := by
    fun_prop
  have hcode : ComputableInPolyTime (fun p ↦ (qnrBoolCircuits (2 * qnrBitWidth p)).code)
      encNat encCode :=
    computableInPolyTime_qnrBoolCircuits_code.comp h2n
  have hG : ComputableInPolyTime (fun p ↦ qnrBoolGateCount (qnrBitWidth p)) encNat encUnary := by
    unfold qnrBoolGateCount
    fun_prop
  have hz : ComputableInPolyTime (fun p ↦ qnrZeroWire (qnrBitWidth p)) encNat encUnary := by
    unfold qnrZeroWire
    fun_prop
  have hflag : ComputableInPolyTime (fun p ↦ qnrFlagWire (qnrBitWidth p)) encNat encUnary := by
    unfold qnrFlagWire
    fun_prop
  have hscr : ComputableInPolyTime (fun p ↦ qnrGroverScratch (qnrBitWidth p)) encNat encUnary := by
    unfold qnrGroverScratch
    fun_prop
  have hwidth : ComputableInPolyTime qnrCircuitWidth encNat encUnary := by
    unfold qnrCircuitWidth
    fun_prop
  have hload : ComputableInPolyTime loadPrimeCodes encNat (encList encGateCode) := by
    unfold loadPrimeCodes
    fun_prop
  have hhad : ComputableInPolyTime (fun p ↦ hadamardCodes 0 (qnrBitWidth p))
      encNat (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (ComputableInPolyTime.const 0) hn
  have hout : ComputableInPolyTime
      (fun p ↦ Reversible.outQubit (qnrZeroWire (qnrBitWidth p))
        ((qnrBoolCircuits (2 * qnrBitWidth p)).code.2.getD 0 0)) encNat encUnary := by
    unfold Reversible.outQubit
    fun_prop
  have hrev : ComputableInPolyTime
      (fun p ↦ Reversible.codes (2 * qnrBitWidth p) (qnrZeroWire (qnrBitWidth p))
        (qnrBoolCircuits (2 * qnrBitWidth p)).code.1) encNat (encList encGateCode) :=
    Reversible.computableInPolyTime_codes h2n hz (by fun_prop)
  have hcopy : ComputableInPolyTime
      (fun p ↦ [((false, qnrFlagWire (qnrBitWidth p),
        [Reversible.outQubit (qnrZeroWire (qnrBitWidth p))
          ((qnrBoolCircuits (2 * qnrBitWidth p)).code.2.getD 0 0)]) : GateCode)])
      encNat (encList encGateCode) := by
    have hctrl : ComputableInPolyTime
        (fun p ↦ [Reversible.outQubit (qnrZeroWire (qnrBitWidth p))
          ((qnrBoolCircuits (2 * qnrBitWidth p)).code.2.getD 0 0)])
        encNat (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        (hout.pair (ComputableInPolyTime.const (encOut := encList encUnary) []))
    have hgate : ComputableInPolyTime
        (fun p ↦ ((false, qnrFlagWire (qnrBitWidth p),
          [Reversible.outQubit (qnrZeroWire (qnrBitWidth p))
            ((qnrBoolCircuits (2 * qnrBitWidth p)).code.2.getD 0 0)]) : GateCode))
        encNat encGateCode :=
      (ComputableInPolyTime.const (encOut := encBool) false).prod (hflag.prod hctrl)
    exact (ComputableInPolyTime.cons encGateCode).comp
      (hgate.pair (ComputableInPolyTime.const (encOut := encList encGateCode) []))
  have hind : ComputableInPolyTime (fun p ↦ qnrIndicatorCodes (qnrBitWidth p))
      encNat (encList encGateCode) :=
    ((ComputableInPolyTime.listAppend encGateCode).comp (hrev.pair hcopy)).of_enc_eq fun _ ↦ rfl
  have hrange : ComputableInPolyTime (fun p ↦ List.range (qnrBitWidth p))
      encNat (encList encUnary) :=
    ComputableInPolyTime.unary_range' hn
  have hand_codes : ComputableInPolyTime
      (fun p ↦ GateCode.andCodes (List.range (qnrBitWidth p)) (qnrGroverScratch (qnrBitWidth p)))
      encNat (encList encGateCode) := by
    have hfold_eq (n w : ℕ) :
        GateCode.andCodes (List.range n) w =
          [(false, w + n, [])] ++
            (List.range n).reverse.map (fun j ↦ (false, w + j, [j, w + j + 1])) := by
      have hgen (k o w : ℕ) :
          GateCode.andCodes ((List.range k).map (· + o)) w =
            [(false, w + k, [])] ++
              (List.range k).reverse.map (fun j ↦ (false, w + j, [j + o, w + j + 1])) := by
        induction k generalizing o w with
        | zero => simp [GateCode.andCodes]
        | succ k ih =>
          have hrange_eq : (List.range (k + 1)).map (· + o) =
              o :: (List.range k).map (· + (o + 1)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            · omega
            · refine List.map_congr_left fun i _ ↦ ?_
              dsimp only [Function.comp_apply]
              omega
          rw [hrange_eq, GateCode.andCodes, ih (o + 1) (w + 1), List.range_succ_eq_map,
            List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]
          congr 1
          · simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
          · congr 1
            · rw [List.map_reverse, List.map_reverse, List.map_map]
              congr 1
              refine List.map_congr_left fun j _ ↦ ?_
              simp only [Function.comp_apply, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
              omega
            · simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]; omega
      have h0 := hgen n 0 w
      simpa using h0
    have hrange_rev : ComputableInPolyTime (fun p ↦ (List.range (qnrBitWidth p)).reverse)
        encNat (encList encUnary) :=
      (ComputableInPolyTime.listReverse encUnary).comp hrange
    have hsum_w : ComputableInPolyTime (fun p ↦ qnrGroverScratch (qnrBitWidth p) + qnrBitWidth p)
        encNat encUnary := by fun_prop
    have hhead_gate : ComputableInPolyTime
        (fun p ↦ ((false, qnrGroverScratch (qnrBitWidth p) + qnrBitWidth p, []) : GateCode))
        encNat encGateCode :=
      (ComputableInPolyTime.const (encOut := encBool) false).prod
        (hsum_w.prod (ComputableInPolyTime.const (encOut := encList encUnary) []))
    have hhead : ComputableInPolyTime
        (fun p ↦ [((false, qnrGroverScratch (qnrBitWidth p) + qnrBitWidth p, []) : GateCode)])
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.cons encGateCode).comp
        (hhead_gate.prod (ComputableInPolyTime.const (encOut := encList encGateCode) []))
    have hbody : ComputableInPolyTime
        (fun q : ℕ × ℕ ↦ ((false, q.1 + q.2, [q.2, q.1 + q.2 + 1]) : GateCode))
        (encPair encUnary encUnary) encGateCode := by
      have hs1 : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1 + q.2)
          (encPair encUnary encUnary) encUnary := by fun_prop
      have hs2 : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.2)
          (encPair encUnary encUnary) encUnary := ComputableInPolyTime.snd encUnary encUnary
      have hs3 : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1 + q.2 + 1)
          (encPair encUnary encUnary) encUnary := by fun_prop
      have hc2 : ComputableInPolyTime (fun q : ℕ × ℕ ↦ [q.1 + q.2 + 1])
          (encPair encUnary encUnary) (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp
          (hs3.prod (ComputableInPolyTime.const (encOut := encList encUnary) []))
      have hc12 : ComputableInPolyTime (fun q : ℕ × ℕ ↦ [q.2, q.1 + q.2 + 1])
          (encPair encUnary encUnary) (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp (hs2.prod hc2)
      exact (ComputableInPolyTime.const (encOut := encBool) false).prod (hs1.prod hc12)
    have htail : ComputableInPolyTime
        (fun p ↦ (List.range (qnrBitWidth p)).reverse.map
          (fun j ↦ ((false, qnrGroverScratch (qnrBitWidth p) + j,
            [j, qnrGroverScratch (qnrBitWidth p) + j + 1]) : GateCode)))
        encNat (encList encGateCode) :=
      ComputableInPolyTime.mapWith hbody hscr hrange_rev
    have hstep : ComputableInPolyTime
        (fun p ↦ [((false, qnrGroverScratch (qnrBitWidth p) + qnrBitWidth p, []) : GateCode)] ++
          (List.range (qnrBitWidth p)).reverse.map
            (fun j ↦ ((false, qnrGroverScratch (qnrBitWidth p) + j,
              [j, qnrGroverScratch (qnrBitWidth p) + j + 1]) : GateCode)))
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp (hhead.prod htail)
    exact hstep.of_enc_eq fun p ↦ congrArg (encList encGateCode) (hfold_eq _ _)
  have hgrover : ComputableInPolyTime
      (fun p ↦ groverDiffusionCodes (qnrBitWidth p) (qnrGroverScratch (qnrBitWidth p)))
      encNat (encList encGateCode) := by
    have hnot_fn : ComputableInPolyTime (fun c : ℕ ↦ ((false, c, []) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const (encOut := encBool) false).prod
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encList encUnary) []))
    have hflips : ComputableInPolyTime
        (fun p ↦ (List.range (qnrBitWidth p)).map fun c ↦ ((false, c, []) : GateCode))
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.map hnot_fn).comp hrange
    have hzt : ComputableInPolyTime
        (fun p ↦ GateCode.zeroTestCodes (List.range (qnrBitWidth p))
          (qnrGroverScratch (qnrBitWidth p)))
        encNat (encList encGateCode) :=
      ((ComputableInPolyTime.listAppend encGateCode).comp (hflips.prod hand_codes)).of_enc_eq
        fun _ ↦ rfl
    have hz_fn : ComputableInPolyTime GateCode.zCodes encUnary (encList encGateCode) := by
      have hg1 : ComputableInPolyTime (fun w : ℕ ↦ ((true, w, []) : GateCode))
          encUnary encGateCode :=
        (ComputableInPolyTime.const (encOut := encBool) true).prod
          (ComputableInPolyTime.id'.prod
            (ComputableInPolyTime.const (encOut := encList encUnary) []))
      have hc3 : ComputableInPolyTime (fun w : ℕ ↦ [((true, w, []) : GateCode)])
          encUnary (encList encGateCode) :=
        (ComputableInPolyTime.cons encGateCode).comp
          (hg1.prod (ComputableInPolyTime.const (encOut := encList encGateCode) []))
      have hc23 : ComputableInPolyTime
          (fun w : ℕ ↦ [((false, w, []) : GateCode), (true, w, [])])
          encUnary (encList encGateCode) :=
        (ComputableInPolyTime.cons encGateCode).comp (hnot_fn.prod hc3)
      exact ((ComputableInPolyTime.cons encGateCode).comp (hg1.prod hc23)).of_enc_eq fun _ ↦ rfl
    have hz_codes : ComputableInPolyTime
        (fun p ↦ GateCode.zCodes (qnrGroverScratch (qnrBitWidth p)))
        encNat (encList encGateCode) :=
      hz_fn.comp hscr
    have hzt_rev : ComputableInPolyTime
        (fun p ↦ (GateCode.zeroTestCodes (List.range (qnrBitWidth p))
          (qnrGroverScratch (qnrBitWidth p))).reverse)
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listReverse encGateCode).comp hzt
    have hrefl1 : ComputableInPolyTime
        (fun p ↦ GateCode.zeroTestCodes (List.range (qnrBitWidth p))
          (qnrGroverScratch (qnrBitWidth p)) ++
          GateCode.zCodes (qnrGroverScratch (qnrBitWidth p)))
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp (hzt.pair hz_codes)
    have hrefl : ComputableInPolyTime
        (fun p ↦ GateCode.reflectZeroCodes (List.range (qnrBitWidth p))
          (qnrGroverScratch (qnrBitWidth p)))
        encNat (encList encGateCode) :=
      ((ComputableInPolyTime.listAppend encGateCode).comp (hrefl1.pair hzt_rev)).of_enc_eq
        fun _ ↦ rfl
    have hgr1 : ComputableInPolyTime
        (fun p ↦ hadamardCodes 0 (qnrBitWidth p) ++
          GateCode.reflectZeroCodes (List.range (qnrBitWidth p))
            (qnrGroverScratch (qnrBitWidth p)))
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp (hhad.pair hrefl)
    exact ((ComputableInPolyTime.listAppend encGateCode).comp (hgr1.pair hhad)).of_enc_eq fun p ↦
      congrArg (encList encGateCode) (groverDiffusionCodes_eq _ _)
  have hpref : ComputableInPolyTime qnrPrefixCodes encNat (encList encGateCode) := by
    have h1 : ComputableInPolyTime (fun p ↦ loadPrimeCodes p ++ hadamardCodes 0 (qnrBitWidth p))
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp (hload.pair hhad)
    exact ((ComputableInPolyTime.listAppend encGateCode).comp (h1.pair hind)).of_enc_eq fun _ ↦ rfl
  have hsuff : ComputableInPolyTime qnrSuffixCodes encNat (encList encGateCode) := by
    have hind_rev : ComputableInPolyTime (fun p ↦ (qnrIndicatorCodes (qnrBitWidth p)).reverse)
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listReverse encGateCode).comp hind
    have hload_rev : ComputableInPolyTime (fun p ↦ (loadPrimeCodes p).reverse)
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listReverse encGateCode).comp hload
    have h1 : ComputableInPolyTime
        (fun p ↦ (qnrIndicatorCodes (qnrBitWidth p)).reverse ++ (loadPrimeCodes p).reverse)
        encNat (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp (hind_rev.pair hload_rev)
    exact ((ComputableInPolyTime.listAppend encGateCode).comp (h1.pair hgrover)).of_enc_eq
      fun _ ↦ rfl
  exact ⟨hwidth, hpref, hsuff⟩

/-- Both the qubit width `qnrCircuitWidth p` and total gate count `(qnrAlgorithmCircuit p).length`
are polynomially bounded in the bit-length `Nat.size p`. -/
theorem qnrAlgorithmCircuit_polySize :
    ∃ C d : ℕ, ∀ p : ℕ,
      qnrCircuitWidth p ≤ C * (Nat.size p + 1) ^ d ∧
        (qnrAlgorithmCircuit p).length ≤ C * (Nat.size p + 1) ^ d := by
  obtain ⟨hwidth, hpref, hsuff⟩ := qnrAlgorithmCircuit_skeleton_polyTime
  obtain ⟨Cw, dw, hw⟩ := hwidth.polyBounded_length.exists_le
  obtain ⟨Cp, dp, hp⟩ := hpref.polyBounded_length.exists_le
  obtain ⟨Cs, ds, hs⟩ := hsuff.polyBounded_length.exists_le
  let d := max dw (max dp ds)
  let C := Cw + 5 * Cp + 5 * Cs + 3
  refine ⟨C, d, fun p ↦ ?_⟩
  have hlen_p : (encNat p).length = Nat.size p := by
    simp [encNat_apply, Nat.size_eq_bits_len]
  have hbase : 1 ≤ Nat.size p + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hw' : qnrCircuitWidth p ≤ Cw * (Nat.size p + 1) ^ d := by
    have h1 := hw p
    simp only [encUnary_apply, List.length_replicate, hlen_p] at h1
    exact h1.trans (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_right hbase (le_max_left _ _)))
  have hp' : (qnrPrefixCodes p).length ≤ Cp * (Nat.size p + 1) ^ d := by
    have h1 := (length_le_length_encList encGateCode (qnrPrefixCodes p)).trans (hp p)
    rw [hlen_p] at h1
    exact h1.trans (Nat.mul_le_mul_left Cp
      (Nat.pow_le_pow_right hbase (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hs' : (qnrSuffixCodes p).length ≤ Cs * (Nat.size p + 1) ^ d := by
    have h1 := (length_le_length_encList encGateCode (qnrSuffixCodes p)).trans (hs p)
    rw [hlen_p] at h1
    exact h1.trans (Nat.mul_le_mul_left Cs
      (Nat.pow_le_pow_right hbase (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hlen_alg : (qnrAlgorithmCircuit p).length ≤
      5 * (qnrPrefixCodes p).length + 5 * (qnrSuffixCodes p).length + 3 := by
    simp only [qnrAlgorithmCircuit, List.length_append, List.length_cons, List.length_nil]
    have h1 := length_compileCodesToEqp_le (qnrCircuitWidth p) (qnrPrefixCodes p)
    have h2 := length_compileCodesToEqp_le (qnrCircuitWidth p) (qnrSuffixCodes p)
    omega
  have hpow1 : 1 ≤ (Nat.size p + 1) ^ d := Nat.one_le_pow d _ hbase
  constructor
  · have hC : Cw ≤ C := by omega
    exact hw'.trans (Nat.mul_le_mul_right _ hC)
  · calc (qnrAlgorithmCircuit p).length
        ≤ 5 * (qnrPrefixCodes p).length + 5 * (qnrSuffixCodes p).length + 3 := hlen_alg
      _ ≤ 5 * (Cp * (Nat.size p + 1) ^ d) + 5 * (Cs * (Nat.size p + 1) ^ d) +
            3 * (Nat.size p + 1) ^ d := by
          have := Nat.mul_le_mul_left 5 hp'
          have := Nat.mul_le_mul_left 5 hs'
          have := Nat.mul_le_mul_left 3 hpow1
          omega
      _ = (5 * Cp + 5 * Cs + 3) * (Nat.size p + 1) ^ d := by ring
      _ ≤ C * (Nat.size p + 1) ^ d := Nat.mul_le_mul_right _ (by omega)

/-! ### Exact State Evolution and Measurement Semantics of Algorithm 1 -/

private theorem isClassical_loadPrimeCodes (p : ℕ) :
    GateCode.IsClassical (qnrCircuitWidth p) (loadPrimeCodes p) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hlt : i < qnrBitWidth p := List.mem_range.mp (List.mem_filter.mp hi).1
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]
    omega

private theorem isClassical_qnrIndicatorCodes (p : ℕ) :
    GateCode.IsClassical (qnrCircuitWidth p) (qnrIndicatorCodes (qnrBitWidth p)) := by
  refine GateCode.IsClassical.append.mpr ?_
  constructor
  · refine Reversible.isClassical_codes ?_ ?_
    · simp only [qnrZeroWire, qnrBoolGateCount]; omega
    · simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    have hout_le : Reversible.outQubit (qnrZeroWire (qnrBitWidth p))
        ((qnrBoolCircuits (2 * qnrBitWidth p)).code.2.getD 0 0) ≤ qnrZeroWire (qnrBitWidth p) :=
      Nat.min_le_left _ _
    have hfl : qnrFlagWire (qnrBitWidth p) = qnrZeroWire (qnrBitWidth p) + 1 := rfl
    have hltW : qnrFlagWire (qnrBitWidth p) < qnrCircuitWidth p := qnrFlagWire_lt_width p
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true]
      omega
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> omega

private theorem readBit_classicalRun_notList {W : ℕ} (l : List ℕ) (hnd : l.Nodup)
    (hlt : ∀ j ∈ l, j < W) (X : Fin W → Bool) (c : ℕ) :
    readBit (GateCode.classicalRun (l.map fun j ↦ (false, j, [])) X) c =
      (readBit X c ^^ decide (c ∈ l)) := by
  induction l generalizing X with
  | nil => simp [GateCode.classicalRun_nil]
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, GateCode.classicalRun_cons]
    rw [ih hnd.2 (fun j hj ↦ hlt j (List.mem_cons_of_mem a hj)), GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true,
      hlt a List.mem_cons_self, and_true, List.mem_cons]
    by_cases hca : c = a
    · subst hca
      simp [hnd.1]
    · simp [hca]

private theorem readBit_classicalRun_loadPrimeCodes (p : ℕ) (X : Fin (qnrCircuitWidth p) → Bool)
    (c : ℕ) :
    readBit (GateCode.classicalRun (loadPrimeCodes p) X) c =
      (readBit X c ^^
        decide (qnrBitWidth p ≤ c ∧ c < 2 * qnrBitWidth p ∧ p.testBit (c - qnrBitWidth p))) := by
  let S := ((List.range (qnrBitWidth p)).filter fun i ↦ p.testBit i).map
    fun i ↦ qnrBitWidth p + i
  have hcodes : loadPrimeCodes p = S.map (fun j ↦ (false, j, [])) := by
    simp [loadPrimeCodes, S, List.map_map, Function.comp_def]
  have hSnd : S.Nodup :=
    ((List.nodup_range.filter _).map fun a b hab ↦ by omega)
  have hSlt : ∀ j ∈ S, j < qnrCircuitWidth p := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have hlt := List.mem_range.mp (List.mem_filter.mp hi).1
    simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]
    omega
  rw [hcodes, readBit_classicalRun_notList S hSnd hSlt]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [S, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hlt, htb⟩, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    simpa [Nat.add_sub_cancel_left] using htb
  · rintro ⟨h1, h2, htb⟩
    exact ⟨c - qnrBitWidth p, ⟨by omega, htb⟩, by omega⟩

private theorem ofBits_eq_lsbValue (w : List Bool) : ofBits w = lsbValue w := by
  rw [lsbValue_eq_binaryValue_reverse, ← ofBits_reverse, List.reverse_reverse]

/-- Exact state evolution of Algorithm 1 (``, `main.tex:379-404`):
running `qnrAlgorithmCircuit p` on `|0…0⟩` produces `padZeros _ (qnrFinalState p)`, with all
ancilla qubits cleanly uncomputed to `|0⟩`. -/
theorem run_qnrAlgorithmCircuit {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Circuit.run (qnrAlgorithmCircuit p) (fun _ ↦ false) =
      padZeros (by
        simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega)
        (qnrFinalState p) := by
  let W := qnrCircuitWidth p
  let n := qnrBitWidth p
  have hn_le_W : n ≤ W := by
    simp only [W, n, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega
  have hpos : 0 < n := by have := three_le_qnrBitWidth hp4; omega
  have hcl_load := isClassical_loadPrimeCodes p
  have hcl_ind := isClassical_qnrIndicatorCodes p
  -- Basis state holding `|x⟩` on `0..n-1`, `|p⟩` on `n..2n-1`, and `0` elsewhere.
  let xpState (x : Fin n → Bool) : Fin W → Bool :=
    glue (blockEmb (N := W) 0 (by omega : 0 + n ≤ W)) x
      (GateCode.classicalRun (loadPrimeCodes p) (fun _ ↦ false))
  have hread_xp (x : Fin n → Bool) (c : ℕ) :
      readBit (xpState x) c =
        (List.ofFn x ++ Cslib.BitString.lowBits n p).getD c false := by
    by_cases hc1 : c < n
    · have hcW : c < W := lt_of_lt_of_le hc1 hn_le_W
      rw [readBit_of_lt _ hcW]
      simp only [xpState, glue_blockEmb_apply, Nat.zero_le, zero_add, hc1, and_self, ↓reduceDIte,
        Nat.sub_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hc1]),
        List.getElem?_ofFn, dite_eq_left hc1]
      rfl
    · by_cases hc2 : c < 2 * n
      · have hcW : c < W := by
          simp only [W, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega
        rw [readBit_of_lt _ hcW]
        simp only [xpState, glue_blockEmb_apply, show ¬ (0 ≤ c ∧ c < 0 + n) by omega, ↓reduceDIte]
        rw [← readBit_of_lt (GateCode.classicalRun (loadPrimeCodes p) (fun _ ↦ false)) hcW,
          readBit_classicalRun_loadPrimeCodes]
        have h0 : readBit (fun _ : Fin W ↦ false) c = false := by
          rw [readBit_of_lt _ hcW]
        rw [h0, Bool.false_xor]
        have hcond : (n ≤ c ∧ c < 2 * n ∧ p.testBit (c - n)) ↔ p.testBit (c - n) = true := by
          have : n ≤ c ∧ c < 2 * n := ⟨by omega, hc2⟩
          simp [this]
        rw [show decide (n ≤ c ∧ c < 2 * n ∧ p.testBit (c - n)) = p.testBit (c - n) by
          rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hcond]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_ofFn, Cslib.BitString.lowBits, List.getElem?_map,
          List.getElem?_range (by omega : c - n < n), Option.map_some, Option.getD_some]
      · have hzero_xp : readBit (xpState x) c = false := by
          by_cases hcW : c < W
          · rw [readBit_of_lt _ hcW]
            simp only [xpState, glue_blockEmb_apply, show ¬ (0 ≤ c ∧ c < 0 + n) by omega,
              ↓reduceDIte]
            rw [← readBit_of_lt (GateCode.classicalRun (loadPrimeCodes p) (fun _ ↦ false)) hcW,
              readBit_classicalRun_loadPrimeCodes]
            have h0 : readBit (fun _ : Fin W ↦ false) c = false := by rw [readBit_of_lt _ hcW]
            rw [h0, Bool.false_xor, decide_eq_false (by omega)]
          · exact readBit_of_le _ (not_lt.mp hcW)
        rw [hzero_xp, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [Cslib.BitString.lowBits]; omega)]
        rfl
  -- Evaluating `qnrIndicatorCodes` on `xpState x` sets `flag` to `isQnrLt p (equivFin n x)` and
  -- leaves wires `0..2n-1` unchanged.
  have hind_flag (x : Fin n → Bool) :
      readBit (GateCode.classicalRun (qnrIndicatorCodes n) (xpState x)) (qnrFlagWire n) =
        isQnrLt p (equivFin n x : ℕ) := by
    have hxs_len : (List.ofFn x ++ Cslib.BitString.lowBits n p).length = 2 * n := by
      simp [Cslib.BitString.lowBits]; omega
    have hrev := Reversible.readBit_classicalRun_codes (W := W) (n := 2 * n) (z := qnrZeroWire n)
      (gates := (qnrBoolCircuits (2 * n)).code.1)
      (by simp only [qnrZeroWire, qnrBoolGateCount]; omega)
      (by simp only [W, n, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega)
      hxs_len (hread_xp x)
    have hflag_zero :
        readBit (GateCode.classicalRun
          (Reversible.codes (2 * n) (qnrZeroWire n) (qnrBoolCircuits (2 * n)).code.1)
          (xpState x)) (qnrFlagWire n) = false := by
      rw [hrev, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp [hxs_len, qnrFlagWire, qnrZeroWire, qnrBoolGateCount])]
      rfl
    have hout :
        readBit (GateCode.classicalRun
          (Reversible.codes (2 * n) (qnrZeroWire n) (qnrBoolCircuits (2 * n)).code.1)
          (xpState x))
          (Reversible.outQubit (qnrZeroWire n) ((qnrBoolCircuits (2 * n)).code.2.getD 0 0)) =
        evalOutput (List.ofFn x ++ Cslib.BitString.lowBits n p)
          (qnrBoolCircuits (2 * n)).code.1 ((qnrBoolCircuits (2 * n)).code.2.getD 0 0) := by
      rw [hrev, evalOutput]
      unfold Reversible.outQubit
      have hlen_eval :
          (evalCode interpretation false (List.ofFn x ++ Cslib.BitString.lowBits n p)
            (qnrBoolCircuits (2 * n)).code.1).length = qnrZeroWire n := by
        simp [hxs_len, qnrZeroWire, qnrBoolGateCount]
      rcases le_or_gt (qnrZeroWire n) ((qnrBoolCircuits (2 * n)).code.2.getD 0 0) with hzo | hzo
      · rw [min_eq_left hzo, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [min_eq_right hzo.le]
    have heval_ind :
        evalOutput (List.ofFn x ++ Cslib.BitString.lowBits n p)
          (qnrBoolCircuits (2 * n)).code.1 ((qnrBoolCircuits (2 * n)).code.2.getD 0 0) =
        isQnrLt p (equivFin n x : ℕ) := by
      let w := List.ofFn x ++ Cslib.BitString.lowBits n p
      have hwlen : w.length = 2 * n := hxs_len
      have h1 := eval_qnrBoolCircuits w
      have h2 : evalOutput w (qnrBoolCircuits (2 * n)).code.1
            ((qnrBoolCircuits (2 * n)).code.2.getD 0 0) =
          (qnrBoolCircuits w.length).eval interpretation (fun i ↦ w[i]) 0 := by
        have h3 := (qnrBoolCircuits w.length).eval_ofList_eq_evalOutput w 0
        have htake_w : (w ++ List.replicate w.length false).take w.length = w := by
          rw [List.take_left' rfl]
        have hof : Cslib.BitString.ofList w.length w = fun i : Fin w.length ↦ w[i] := by
          funext i
          simp [Cslib.BitString.ofList, List.getD]
        rw [htake_w, hof] at h3
        conv_lhs => rw [← hwlen]
        simpa [List.getD_eq_getElem?_getD] using h3.symm
      rw [h2, h1]
      simp only [qnrIndicatorBits, hwlen, show 2 * n / 2 = n by omega, w]
      have htake : (List.ofFn x ++ Cslib.BitString.lowBits n p).take n = List.ofFn x := by
        rw [List.take_left' (by simp)]
      have hdrop : (List.ofFn x ++ Cslib.BitString.lowBits n p).drop n =
          Cslib.BitString.lowBits n p := by
        rw [List.drop_left' (by simp)]
      rw [htake, hdrop, ofBits_eq_lsbValue, ofBits_eq_lsbValue, lsbValue_ofFn,
        lsbValue_lowBits (qnrBitWidth_spec p).1]
    rw [qnrIndicatorCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
      Bool.and_true]
    rw [hflag_zero, Bool.false_xor, decide_eq_true ⟨trivial, qnrFlagWire_lt_width p⟩,
      Bool.true_and]
    exact hout.trans heval_ind
  have hind_bit0 (x : Fin n → Bool) :
      readBit (GateCode.classicalRun (qnrIndicatorCodes n) (xpState x)) 0 = x ⟨0, hpos⟩ := by
    have hxs_len : (List.ofFn x ++ Cslib.BitString.lowBits n p).length = 2 * n := by
      simp [Cslib.BitString.lowBits]; omega
    have hrev := Reversible.readBit_classicalRun_codes (W := W) (n := 2 * n) (z := qnrZeroWire n)
      (gates := (qnrBoolCircuits (2 * n)).code.1)
      (by simp only [qnrZeroWire, qnrBoolGateCount]; omega)
      (by simp only [W, n, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega)
      hxs_len (hread_xp x) 0
    rw [qnrIndicatorCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    have hne0 : (0 : ℕ) ≠ qnrFlagWire n := (qnrFlagWire_ne_zero p).symm
    simp only [GateCode.target_mk, hne0, false_and, decide_false, Bool.false_and, Bool.xor_false]
    rw [hrev,
      getD_evalCode_of_lt _ _ _ _
        (by omega : 0 < (List.ofFn x ++ Cslib.BitString.lowBits n p).length),
      List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hpos]), List.getElem?_ofFn,
      dite_eq_left hpos]
    rfl
  -- Step 1–6 combined: show the state just before Grover diffusion equals
  -- `padZeros hn_le_W (qnrRotatedState p)`.
  have hrot :
      Circuit.eval
        (compileCodesToEqp W (qnrPrefixCodes p) ++
          [ placedCtrlPhaseGate (-2 * rotationAngle p) (qnrFlagWire_lt_width p)
              (qnrCircuitWidth_pos p) (qnrFlagWire_ne_zero p),
            placedPhaseGate (rotationAngle p) (qnrFlagWire_lt_width p) ] ++
          compileCodesToEqp W ((qnrIndicatorCodes n).reverse ++ (loadPrimeCodes p).reverse))
        (ket (fun _ ↦ false)) =
        padZeros hn_le_W (qnrRotatedState p) := by
    rw [Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append,
      eval_compileCodesToEqp, eval_compileCodesToEqp]
    -- Step 1: load `p` then apply `H^{⊗ n}` on `0..n-1`.
    rw [qnrPrefixCodes, Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append,
      Cslib.Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hcl_load]
    have hX0 : ∀ i : Fin n,
        GateCode.classicalRun (loadPrimeCodes p) (fun _ ↦ false)
          (blockEmb (N := W) 0 (by omega) i) = false := by
      intro i
      rw [← readBit_fin (GateCode.classicalRun (loadPrimeCodes p) (fun _ ↦ false))
          (blockEmb (N := W) 0 (by omega) i),
        readBit_classicalRun_loadPrimeCodes, blockEmb_apply_val]
      have h0 : readBit (fun _ : Fin W ↦ false) (i.val + 0) = false := by
        rw [readBit_of_lt _ (by omega)]
      rw [h0, Bool.false_xor, decide_eq_false (by omega)]
    rw [eval_hadamardCodes_ket (by omega) _ hX0]
    -- Push Steps 2–6 inside the superposition `∑ x : Fin n → Bool`.
    simp only [map_sum, map_smul]
    -- Rewrite the target `padZeros hn_le_W (qnrRotatedState p)` as a sum over `x : Fin n → Bool`.
    have htarget : padZeros hn_le_W (qnrRotatedState p) =
        ∑ x : Fin n → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * qnrPhase p x) •
            ket (glue (blockEmb (N := W) 0 (by omega)) x (fun _ ↦ false)) := by
      ext y
      rw [padZeros_apply, WithLp.ofLp_sum, Finset.sum_apply]
      have hpow_eq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n =
          (((Real.sqrt (qnrSpaceSize p))⁻¹ : ℝ) : ℂ) := by
        rw [qnrSpaceSize_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
        change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)
        rw [← uniformQubits_apply n (fun _ ↦ false), uniformQubits_apply_eq_pow]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, qnrRotatedState_apply,
        hpow_eq]
      by_cases hy : ∀ j : Fin W, n ≤ (j : ℕ) → y j = false
      · rw [ite_eq_left hy]
        let x₀ : Fin n → Bool := fun i ↦ y ⟨i, lt_of_lt_of_le i.2 hn_le_W⟩
        rw [Finset.sum_eq_single x₀]
        · have hgl : glue (blockEmb (N := W) 0 (by omega)) x₀ (fun _ ↦ false) = y := by
            funext j
            rw [glue_blockEmb_apply]
            by_cases hj : (j : ℕ) < n
            · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩]; simp [x₀]
            · rw [dite_eq_right (by omega)]; exact (hy j (by omega)).symm
          rw [ite_eq_left hgl.symm, mul_one]
        · intro x _ hne
          rw [ite_eq_right, mul_zero]
          intro hEq
          apply hne; funext i
          have hi := congrFun hEq ⟨i, lt_of_lt_of_le i.2 hn_le_W⟩
          rw [glue_blockEmb_apply, dite_eq_left ⟨Nat.zero_le _, by simp⟩] at hi
          simpa [x₀] using hi.symm
        · intro h; exact absurd (Finset.mem_univ x₀) h
      · rw [ite_eq_right hy]
        refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        rw [ite_eq_right, mul_zero]
        intro hEq
        apply hy; intro j hj
        rw [hEq, glue_blockEmb_apply, dite_eq_right (by omega)]
    rw [htarget]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    -- Trace a single basis term `|xpState x⟩` through Steps 2–6.
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
      Circuit.eval (Circuit.ofCodes W (loadPrimeCodes p).reverse)
        (Circuit.eval (Circuit.ofCodes W (qnrIndicatorCodes n).reverse)
          (Circuit.eval
            [ placedCtrlPhaseGate (-2 * rotationAngle p) (qnrFlagWire_lt_width p)
                (qnrCircuitWidth_pos p) (qnrFlagWire_ne_zero p),
              placedPhaseGate (rotationAngle p) (qnrFlagWire_lt_width p) ]
            (Circuit.eval (Circuit.ofCodes W (qnrIndicatorCodes n)) (ket (xpState x))))) = _
    rw [Circuit.eval_ofCodes_ket hcl_ind]
    -- Apply Steps 4 & 5 (both diagonal on the computational basis!).
    have hphase_ket :
        Circuit.eval
          [ placedCtrlPhaseGate (-2 * rotationAngle p) (qnrFlagWire_lt_width p)
              (qnrCircuitWidth_pos p) (qnrFlagWire_ne_zero p),
            placedPhaseGate (rotationAngle p) (qnrFlagWire_lt_width p) ]
          (ket (GateCode.classicalRun (qnrIndicatorCodes n) (xpState x))) =
          qnrPhase p x • ket (GateCode.classicalRun (qnrIndicatorCodes n) (xpState x)) := by
      ext y
      simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placedPhaseGate_apply,
        eval_placedCtrlPhaseGate_apply, ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y = GateCode.classicalRun (qnrIndicatorCodes n) (xpState x)
      · subst hy
        rw [ite_eq_left rfl, mul_one, mul_one, hind_flag x, hind_bit0 x]
        exact qnrPhase_eq_step5_mul_step4 p hpos x
      · simp [hy]
    rw [hphase_ket, map_smul, map_smul, smul_smul,
      Circuit.eval_ofCodes_ket hcl_ind.reverse, ← GateCode.classicalUnrun_eq_classicalRun_reverse,
      GateCode.classicalUnrun_classicalRun hcl_ind, Circuit.eval_ofCodes_ket hcl_load.reverse,
      ← GateCode.classicalUnrun_eq_classicalRun_reverse]
    -- Show uncomputing `loadPrimeCodes p` on `xpState x` yields `glue (blockEmb 0 _) x 0`.
    have hunload : GateCode.classicalUnrun (loadPrimeCodes p) (xpState x) =
        glue (blockEmb (N := W) 0 (by omega)) x (fun _ ↦ false) := by
      refine funext_readBit fun c ↦ ?_
      -- Since `loadPrimeCodes p` only touches wires `n .. 2n-1`, running it backwards equals
      -- running it forwards on `xpState x`, cancelling `loadPrimeCodes p` on wires `n .. 2n-1`.
      have hself : GateCode.classicalUnrun (loadPrimeCodes p) (xpState x) =
          GateCode.classicalRun (loadPrimeCodes p) (xpState x) := by
        -- All NOT gates in `loadPrimeCodes p` have distinct targets and no controls, so
        -- `classicalRun` is involutive!
        have hinv : GateCode.classicalRun (loadPrimeCodes p)
            (GateCode.classicalRun (loadPrimeCodes p) (xpState x)) = xpState x := by
          refine funext_readBit fun j ↦ ?_
          rw [readBit_classicalRun_loadPrimeCodes, readBit_classicalRun_loadPrimeCodes,
            Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        have := congrArg (GateCode.classicalUnrun (loadPrimeCodes p)) hinv
        rw [GateCode.classicalUnrun_classicalRun hcl_load] at this
        exact this.symm
      rw [hself, readBit_classicalRun_loadPrimeCodes]
      by_cases hcW : c < W
      · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW]
        simp only [xpState, glue_blockEmb_apply]
        by_cases hc1 : c < n
        · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_left ⟨Nat.zero_le _, by omega⟩,
            decide_eq_false (by omega), Bool.xor_false]
        · rw [dite_eq_right (by omega), dite_eq_right (by omega),
            ← readBit_of_lt (GateCode.classicalRun (loadPrimeCodes p) (fun _ ↦ false)) hcW,
            readBit_classicalRun_loadPrimeCodes]
          have h0 : readBit (fun _ : Fin W ↦ false) c = false := by rw [readBit_of_lt _ hcW]
          rw [h0, Bool.false_xor, Bool.xor_self]
      · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW),
          decide_eq_false (by
            simp only [W, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire] at hcW
            omega),
          Bool.false_xor]
    rw [hunload]
  -- Now append Step 7 (Grover inversion about the mean) to `hrot`.
  have hsplit : qnrAlgorithmCircuit p =
      (compileCodesToEqp W (qnrPrefixCodes p) ++
        [ placedCtrlPhaseGate (-2 * rotationAngle p) (qnrFlagWire_lt_width p)
            (qnrCircuitWidth_pos p) (qnrFlagWire_ne_zero p),
          placedPhaseGate (rotationAngle p) (qnrFlagWire_lt_width p) ] ++
        compileCodesToEqp W ((qnrIndicatorCodes n).reverse ++ (loadPrimeCodes p).reverse)) ++
      (compileCodesToEqp W (groverDiffusionCodes n (qnrGroverScratch n)) ++
        [ negIdPlacedGate (qnrCircuitWidth_pos p) ]) := by
    simp only [W, n, qnrAlgorithmCircuit, qnrSuffixCodes, compileCodesToEqp_append,
      List.append_assoc]
  rw [Circuit.run, hsplit, Cslib.Quantum.Circuit.eval_append, hrot,
    Cslib.Quantum.Circuit.eval_append, eval_compileCodesToEqp]
  have hinv_eq :
      Circuit.eval [negIdPlacedGate (qnrCircuitWidth_pos p)]
        (Circuit.eval (Circuit.ofCodes W (groverDiffusionCodes n (qnrGroverScratch n)))
          (padZeros hn_le_W (qnrRotatedState p))) =
        Circuit.eval (groverInversionCircuit (qnrCircuitWidth_pos p) n (qnrGroverScratch n))
          (padZeros hn_le_W (qnrRotatedState p)) :=
    (eval_groverInversionCircuit_eq _ _ _ _).symm
  rw [hinv_eq, eval_groverInversionCircuit_padZeros (qnrCircuitWidth_pos p)
    (by simp only [qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega)
    (by simp only [n, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega),
    qnrFinalState_eq_invertAboutMean]

/-- Decode the first `n = qnrBitWidth p` measured qubits of Algorithm 1 as a natural number in
`{0, …, 2 ^ n - 1}`. -/
def qnrMeasureOutput (p : ℕ) (y : Fin (qnrCircuitWidth p) → Bool) : ℕ :=
  (equivFin (qnrBitWidth p) (fun i : Fin (qnrBitWidth p) ↦
    y ⟨i.val, lt_of_lt_of_le i.2 (by
      simp only [qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega)⟩) : ℕ)

/-- Algorithm 1 Step 8 (`main.tex:401-418`): measuring the output register of
`qnrAlgorithmCircuit p` samples **uniformly** over all quadratic nonresidues in `{1, …, p - 1}`:
every `k ∈ qnrFinset p` occurs with exact probability `2 / (p - 1)`, and every other `k` occurs
with probability `0`. -/
theorem measure_qnrAlgorithmCircuit_uniform_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (k : ℕ) :
    ((Circuit.measure (qnrAlgorithmCircuit p) (fun _ ↦ false)).map (qnrMeasureOutput p)) k =
      if k ∈ qnrFinset p then ENNReal.ofReal (2 / ((p : ℝ) - 1)) else 0 := by
  let W := qnrCircuitWidth p
  let n := qnrBitWidth p
  have hn_le_W : n ≤ W := by
    simp only [W, n, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega
  rw [PMF.map_apply, tsum_fintype]
  simp only [Circuit.measure_apply, run_qnrAlgorithmCircuit hp4, padZeros_apply]
  by_cases hk : k ∈ qnrFinset p
  · rw [ite_eq_left hk]
    have hklt : k < 2 ^ n := by
      rw [← qnrSpaceSize_eq_two_pow]
      exact lt_trans (mem_qnrFinset_iff.mp hk).2.1 (prime_lt_spaceSize p)
    let x₀ : Fin n → Bool := (equivFin n).symm ⟨k, hklt⟩
    let y₀ : Fin W → Bool := glue (blockEmb (N := W) 0 (by omega)) x₀ (fun _ ↦ false)
    rw [Finset.sum_eq_single y₀]
    · have hy₀_anc : ∀ j : Fin W, n ≤ (j : ℕ) → y₀ j = false := by
        intro j hj
        simp only [y₀, glue_blockEmb_apply, show ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + n) by omega,
          ↓reduceDIte]
      have hy₀_prefix : (fun i : Fin n ↦ y₀ ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) = x₀ := by
        funext i
        simp only [y₀, glue_blockEmb_apply, Nat.zero_le, zero_add, i.2, and_self, ↓reduceDIte,
          Nat.sub_zero]
      have hout : qnrMeasureOutput p y₀ = k := by
        rw [qnrMeasureOutput]
        change (equivFin n (fun i : Fin n ↦ y₀ ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) : ℕ) = k
        rw [hy₀_prefix]
        simp [x₀]
      rw [ite_eq_left hout.symm, ite_eq_left hy₀_anc, hy₀_prefix,
        norm_sq_qnrFinalState_of_qnr hp4 x₀ (by simpa [x₀, n] using hk)]
    · intro y _ hne
      by_cases hanc : ∀ j : Fin W, n ≤ (j : ℕ) → y j = false
      · by_cases hout : k = qnrMeasureOutput p y
        · exfalso
          apply hne
          funext j
          by_cases hj : (j : ℕ) < n
          · have hx_eq : (fun i : Fin n ↦ y ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) = x₀ := by
              apply (equivFin n).injective
              ext
              simpa [x₀, qnrMeasureOutput] using hout.symm
            have hi := congrFun hx_eq ⟨j.val, hj⟩
            simp only [y₀, glue_blockEmb_apply, Nat.zero_le, zero_add, hj, and_self, ↓reduceDIte,
              Nat.sub_zero]
            exact hi
          · simp only [y₀, glue_blockEmb_apply, show ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + n) by omega,
              ↓reduceDIte]
            exact hanc j (by omega)
        · rw [ite_eq_right hout]
      · rw [ite_eq_right hanc]; simp
    · intro h; exact absurd (Finset.mem_univ y₀) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hout : k = qnrMeasureOutput p y
    · rw [ite_eq_left hout]
      by_cases hanc : ∀ j : Fin W, n ≤ (j : ℕ) → y j = false
      · rw [ite_eq_left hanc]
        have hnot : (equivFin n (fun i : Fin n ↦ y ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) : ℕ) ∉
            qnrFinset p := by
          change qnrMeasureOutput p y ∉ qnrFinset p
          rwa [← hout]
        rw [qnrFinalState_apply_not_qnr hp4 _ hnot]
        simp
      · rw [ite_eq_right hanc]; simp
    · rw [ite_eq_right hout]

/-- Algorithm 1 (``, `main.tex:379-418`): the probability that observing
`qnrAlgorithmCircuit p` yields a quadratic nonresidue modulo `p` in `{1, …, p - 1}` is `1`. -/
theorem measureProb_qnrAlgorithmCircuit_isQnr_eq_one {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    measureProb (Circuit.run (qnrAlgorithmCircuit p) (fun _ ↦ false))
      (Finset.univ.filter fun y ↦ qnrMeasureOutput p y ∈ qnrFinset p) = 1 := by
  let W := qnrCircuitWidth p
  let n := qnrBitWidth p
  have hn_le_W : n ≤ W := by
    simp only [W, n, qnrCircuitWidth, qnrGroverScratch, qnrFlagWire, qnrZeroWire]; omega
  rw [run_qnrAlgorithmCircuit hp4, measureProb]
  rw [← measureProb_qnrFinalState_qnrSet hp4, measureProb]
  let S₀ : Finset (Fin W → Bool) :=
    (Finset.univ.filter fun y : Fin W → Bool ↦
      qnrMeasureOutput p y ∈ qnrFinset p ∧ ∀ j : Fin W, n ≤ (j : ℕ) → y j = false)
  have hsub : S₀ ⊆ Finset.univ.filter fun y ↦ qnrMeasureOutput p y ∈ qnrFinset p := by
    intro y hy
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.1
  have hpre_glue (x : Fin n → Bool) :
      (fun i : Fin n ↦ glue (blockEmb (N := W) 0 (by omega)) x (fun _ ↦ false)
        ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) = x := by
    funext i
    rw [glue_blockEmb_apply, dite_eq_left ⟨Nat.zero_le _, by simp⟩]
    simp
  have hanc_glue (x : Fin n → Bool) (j : Fin W) (hj : n ≤ (j : ℕ)) :
      glue (blockEmb (N := W) 0 (by omega)) x (fun _ ↦ false) j = false := by
    rw [glue_blockEmb_apply, dite_eq_right (by omega)]
  rw [← Finset.sum_subset hsub]
  · symm
    refine Finset.sum_bij (fun x _ ↦ glue (blockEmb (N := W) 0 (by omega)) x (fun _ ↦ false))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hanc_glue x⟩
      rw [qnrMeasureOutput]
      change (equivFin n (fun i : Fin n ↦ glue (blockEmb (N := W) 0 (by omega)) x (fun _ ↦ false)
        ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) : ℕ) ∈ qnrFinset p
      rw [hpre_glue x]
      exact mem_qnrBasisSet_iff.mp hx
    · intro x₁ _ x₂ _ hEq
      have h1 : (fun i : Fin n ↦ glue (blockEmb (N := W) 0 (by omega)) x₁ (fun _ ↦ false)
          ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) =
        (fun i : Fin n ↦ glue (blockEmb (N := W) 0 (by omega)) x₂ (fun _ ↦ false)
          ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩) := by
        funext i; exact congrFun hEq ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩
      rwa [hpre_glue x₁, hpre_glue x₂] at h1
    · intro y hy
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let x : Fin n → Bool := fun i ↦ y ⟨i.val, lt_of_lt_of_le i.2 hn_le_W⟩
      refine ⟨x, ?_, ?_⟩
      · exact mem_qnrBasisSet_iff.mpr hy.1
      · funext j
        simp only [glue_blockEmb_apply]
        by_cases hj : (j : ℕ) < n
        · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩]; simp [x]
        · rw [dite_eq_right (by omega)]; exact (hy.2 j (by omega)).symm
    · intro x _
      rw [padZeros_apply, ite_eq_left (hanc_glue x), hpre_glue x]
  · intro y hy hy0
    have hnot : ¬ ∀ j : Fin W, n ≤ (j : ℕ) → y j = false := by
      intro hall
      apply hy0
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.mp hy).2, hall⟩
    rw [padZeros_apply, ite_eq_right hnot]
    simp

/-- Disproof of the literal typographical slip in Algorithm 1 Step 8 (`main.tex:402`,
`arXiv:2106.03991`, *"This observation samples uniformly among all quadratic residues modulo
$p$"*): under all standing hypotheses (`p` prime, `p ≡ 1 [MOD 4]`), the output distribution of
`qnrAlgorithmCircuit p` assigns probability `0` to every quadratic residue `k` (and in particular
does not assign probability `2 / (p - 1)` to `k = 1`). -/
theorem not_uniform_qr_qnrAlgorithmCircuit {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    ¬ (∀ k : ℕ, 1 ≤ k → k < p → IsQuadraticResidue k p →
        ((Circuit.measure (qnrAlgorithmCircuit p) (fun _ ↦ false)).map (qnrMeasureOutput p)) k =
          ENNReal.ofReal (2 / ((p : ℝ) - 1))) := by
  intro h
  have hqr1 : IsQuadraticResidue 1 p :=
    (legendreSym_eq_one_iff_isQuadraticResidue (p := p) 1).mp (legendreSym.at_one p)
  have h1 := h 1 le_rfl hp.out.one_lt hqr1
  have hnot : (1 : ℕ) ∉ qnrFinset p := by
    intro hmem
    have hleg := (mem_qnrFinset_iff.mp hmem).2.2
    simp at hleg
  rw [measure_qnrAlgorithmCircuit_uniform_qnr hp4 1, ite_eq_right hnot] at h1
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by have := hp.out.two_le; omega)
  have hpos : (0 : ℝ) < 2 / ((p : ℝ) - 1) := by
    apply div_pos (by norm_num)
    linarith
  exact absurd h1.symm (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Complete unconditional coverage of ALL odd primes `p` (Sections 2 & 5):
if `p % 8 ≠ 1`, then `-1` or `2` is deterministically a quadratic nonresidue modulo `p`;
if `p % 8 = 1`, then `qnrAlgorithmCircuit p` is a polynomial-size `EQP_{ℚ̄} ⊆ EQP_ℂ` quantum
circuit outputting a uniform quadratic nonresidue modulo `p` with probability `1`. -/
theorem complete_deterministic_qnr_for_all_odd_primes {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (p % 8 ≠ 1 → IsQuadraticNonresidue (-1) p ∨ IsQuadraticNonresidue 2 p) ∧
      (p % 8 = 1 →
        Circuit.IsOver (EqpGateSet Set.univ) (qnrAlgorithmCircuit p) ∧
        ∀ k, ((Circuit.measure (qnrAlgorithmCircuit p) (fun _ ↦ false)).map
          (qnrMeasureOutput p)) k =
          if k ∈ qnrFinset p then ENNReal.ofReal (2 / ((p : ℝ) - 1)) else 0) :=
  ⟨fun h8 ↦ neg_one_or_two_isQuadraticNonresidue hodd h8,
   fun h8 ↦ ⟨qnrAlgorithmCircuit_isOver_eqpC (by omega),
     measure_qnrAlgorithmCircuit_uniform_qnr (by omega)⟩⟩

/-- Concrete non-vacuity witness on `p = 41 ≡ 1 [MOD 8]` (Section 4.1):
`qnrAlgorithmCircuit 41` lies in `EQP_{ℚ̄}` and outputs a quadratic nonresidue modulo `41` with
probability `1`. -/
theorem witness_qnrAlgorithmCircuit_p41 :
    Circuit.IsOver (EqpGateSet {z : ℂ | IsAlgebraic ℚ z}) (qnrAlgorithmCircuit 41) ∧
      measureProb (Circuit.run (qnrAlgorithmCircuit 41) (fun _ ↦ false))
        (Finset.univ.filter fun y ↦ qnrMeasureOutput 41 y ∈ @qnrFinset 41 ⟨by decide⟩) = 1 :=
  ⟨@qnrAlgorithmCircuit_isOver_eqpAlgebraic 41 ⟨by decide⟩ (by decide),
   @measureProb_qnrAlgorithmCircuit_isQnr_eq_one 41 ⟨by decide⟩ (by decide)⟩

/-- Fermat-prime boundary witness on `p = 17 ≡ 1 [MOD 8]`, where `N = 32 = 2 * (p - 1)`,
`rotationCos 17 = -1`, `rotationAngle 17 = π`, and Algorithm 1 still lies in `EQP_{ℚ̄}` and
succeeds with probability `1`. -/
theorem witness_qnrAlgorithmCircuit_fermat_p17 :
    qnrSpaceSize 17 = 32 ∧ rotationCos 17 = -1 ∧ rotationAngle 17 = Real.pi ∧
      Circuit.IsOver (EqpGateSet {z : ℂ | IsAlgebraic ℚ z}) (qnrAlgorithmCircuit 17) ∧
      measureProb (Circuit.run (qnrAlgorithmCircuit 17) (fun _ ↦ false))
        (Finset.univ.filter fun y ↦ qnrMeasureOutput 17 y ∈ @qnrFinset 17 ⟨by decide⟩) = 1 := by
  have hp17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hw : qnrBitWidth 17 = 5 := by rw [qnrBitWidth_eq_size]; decide
  have hN : qnrSpaceSize 17 = 32 := by rw [qnrSpaceSize_eq_two_pow, hw]; norm_num
  have hcos : rotationCos 17 = -1 := by
    have h1 := @cos_rotationAngle 17 hp17 (by decide)
    have h2 : Real.cos (rotationAngle 17) = rotationCos 17 := by
      have hIcc := @rotationCos_mem_Icc 17 hp17 (by decide)
      rw [rotationAngle_eq_arccos]
      exact Real.cos_arccos hIcc.1 hIcc.2
    rw [← h2, h1, hN]
    norm_num
  have hang : rotationAngle 17 = Real.pi := by
    rw [rotationAngle_eq_arccos, hcos, Real.arccos_neg_one]
  exact ⟨hN, hcos, hang,
    @qnrAlgorithmCircuit_isOver_eqpAlgebraic 17 hp17 (by decide),
    @measureProb_qnrAlgorithmCircuit_isQnr_eq_one 17 hp17 (by decide)⟩

end Papers.arxiv_2106_03991
