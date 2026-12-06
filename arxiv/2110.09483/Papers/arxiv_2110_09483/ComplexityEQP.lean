module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Evaluating NISQ Devices
   with Quadratic Nonresidues", arXiv:2110.09483, https://arxiv.org/abs/2110.09483. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Mathlib.RingTheory.Algebraic.Basic
public import Papers.arxiv_2110_09483.GroverAmplification
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithmic Complexity (`EQP_C`), Classical Bounds, and `P/poly` Advice (Sections 5, 6, 9)

This module formalizes:
1. **Section 5 (`QNR ∈ EQP_C`, Algorithm 1 ``, `main.tex:573-634`)**: a
   polynomial-time uniform quantum circuit family (compiled via `Cslib.Quantum.Reversible` and
   `Turing.MultiTapeTM.ComputableInPolyTime`) using Hadamard, classical reversible (`NOT`, `CNOT`,
   `Toffoli`), controlled single-qubit complex phase rotations (whose entries are algebraic over
   `ℚ`, hence in `\overline{ℚ} ⊆ ℂ`), and Grover diffusion, which for every prime `p ≡ 1 (mod 4)`
   (in particular every `p ≡ 1 (mod 8)`) returns all scratch/ancilla qubits cleanly to `|0⟩` and
   samples uniformly from the `(p - 1) / 2` quadratic nonresidues modulo `p`.
2. **Section 6.2 (Algorithm 2 ``, `main.tex:682-725`)**: the classical randomized
   single-Jacobi-query QNR algorithm succeeding with exact probability `3 / 4`, together with the
   `k`-query generalization succeeding with probability `1 - 2^{-(k + 1)}`.
3. **Section 9 (Algorithm 4 ``, `main.tex:1060-1086`)**: the classical advice
   algorithm `r ↦ a * r ^ 2 mod p` sampling uniformly over all QNRs modulo `p`, and Adleman's
   inclusion `RP ⊆ P/poly` recalled directly from `Cslib.Circuits.Boolean.RP_subset_PPolyOn`.

## Main definitions

* `qnrBitWidth`: the minimal bit-width `n = p.size` with `2^(n-1) < p < 2^n` for odd primes `p`.
* `cPhaseGate`, `ccPhaseGate`: singly- and doubly-controlled single-qubit phase rotation gates.
* `UniformEQPCircuit`: uniform `EQP_C` description for Algorithm 1 with polynomial-time
  classical circuit generation (`ComputableInPolyTime`) and controlled phase gates.
* `singleJacobiQNR`, `kJacobiQNR`: Algorithm 2 (`main.tex:698-725`) and its `k`-query version.
* `adviceQNR`: Algorithm 4 (`main.tex:1063-1080`).

## Main results

* `euler_powMod_eq_sub_one_iff_qnr`: Euler's criterion connecting `Turing.MultiTapeTM.powMod` to
  `legendreSym p x = -1`.
* `isAlgebraic_exp_qnrRotationAngle`: `exp(i θ) ∈ \overline{ℚ} ⊆ ℂ` for `qnrRotationAngle p n`.
* `qnr_in_EQP_C`: Algorithm 1 (``) yields a polynomial-time uniform `EQP_C`
  circuit family sampling uniformly over all QNRs modulo `p` for every prime `p ≡ 1 (mod 4)`.
* `singleJacobiQNR_success_prob`: Algorithm 2 succeeds with exact probability `3 / 4`.
* `kJacobiQNR_success_prob`: the `k`-Jacobi-query classical algorithm succeeds with probability
  `1 - (1 / 2) ^ (k + 1)`.
* `adviceQNR_eq_uniform_qnr`: Algorithm 4 samples uniformly from the quadratic nonresidues mod `p`.
* `rp_subset_ppoly`: `RP enc ⊆ PPolyOn enc` (Adleman 1978, `main.tex:1061`).
-/

public section

namespace Papers.arxiv_2110_09483

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible Cslib.BitString
open Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Finset
open scoped ENNReal

/-! ### Section 5: Minimal Bit-Width, Euler's Criterion in `PolyTime`, and `QNR ∈ EQP_C` -/

/-- Minimal bit-width `n = p.size` satisfying `2^(n - 1) < p < 2^n` for every odd prime `p`
(`main.tex:481, 597`). -/
def qnrBitWidth (p : ℕ) : ℕ := p.size

/-- For any odd prime `p`, `qnrBitWidth p ≥ 2` and `2^(n - 1) < p < 2^n` (`main.tex:481, 597`). -/
theorem qnrBitWidth_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ≤ qnrBitWidth p ∧ 2 ^ (qnrBitWidth p - 1) < p ∧ p < 2 ^ qnrBitWidth p := by
  unfold qnrBitWidth
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlt : p < 2 ^ p.size := Nat.lt_size_self p
  have hsize2 : 2 ≤ p.size := by
    by_contra h
    have hle1 : p.size ≤ 1 := by omega
    have : 2 ^ p.size ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
    omega
  have hle : 2 ^ (p.size - 1) ≤ p := by
    by_contra hlt'
    have hsz : p.size ≤ p.size - 1 := Nat.size_le.2 (not_le.1 hlt')
    omega
  have hne : 2 ^ (p.size - 1) ≠ p := by
    intro heq
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have h1 : 1 ≤ p.size - 1 := by omega
    have hev : 2 ∣ 2 ^ (p.size - 1) := dvd_pow_self 2 (by omega)
    rw [heq] at hev
    omega
  exact ⟨hsize2, lt_of_le_of_ne hle hne, hlt⟩

/-- For any odd prime `p`, `p - 1 ≤ 2^(qnrBitWidth p) ≤ 2 * (p - 1)`. -/
theorem qnrBitWidth_bounds {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p - 1 ≤ 2 ^ qnrBitWidth p ∧ 2 ^ qnrBitWidth p ≤ 2 * (p - 1) := by
  obtain ⟨h2, hlo, hhi⟩ := qnrBitWidth_spec hp hp2
  have hpow : 2 ^ qnrBitWidth p = 2 * 2 ^ (qnrBitWidth p - 1) := by
    conv_lhs => rw [show qnrBitWidth p = (qnrBitWidth p - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Euler's criterion in terms of `Turing.MultiTapeTM.powMod`: for an odd prime `p`,
`powMod p x ((p - 1) / 2) = p - 1` iff `legendreSym p x = -1`. -/
theorem euler_powMod_eq_sub_one_iff_qnr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℕ) :
    powMod p x ((p - 1) / 2) = p - 1 ↔ legendreSym p x = -1 := by
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  rw [powMod_of_ne_zero hp0]
  by_cases hx0 : (x : ZMod p) = 0
  · have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).1 hx0
    have hpow0 : x ^ ((p - 1) / 2) % p = 0 := by
      rw [Nat.mod_eq_zero_of_dvd]
      exact dvd_pow hdvd (by omega)
    have hleg0 : legendreSym p x = 0 := (legendreSym.eq_zero_iff p x).2 (by simpa using hx0)
    rw [hpow0, hleg0]
    constructor <;> intro h <;> omega
  · have hmod_lt : x ^ ((p - 1) / 2) % p < p := Nat.mod_lt _ hp.pos
    have hsub_lt : p - 1 < p := by omega
    have hz_iff : x ^ ((p - 1) / 2) % p = p - 1 ↔
        ((x ^ ((p - 1) / 2) % p : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      constructor
      · intro h; rw [h]
      · intro h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hmod_lt, ZMod.val_natCast_of_lt hsub_lt] at hv
    rw [hz_iff]
    have hcast_lhs : ((x ^ ((p - 1) / 2) % p : ℕ) : ZMod p) = (legendreSym p x : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ← hdiv, legendreSym.eq_pow]
      simp
    have hcast_rhs : ((p - 1 : ℕ) : ZMod p) = (-1 : ZMod p) := by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hcast_lhs, hcast_rhs]
    have hne : ((x : ℤ) : ZMod p) ≠ 0 := by simpa using hx0
    rcases legendreSym.eq_one_or_neg_one p hne with h1 | hm1
    · rw [h1]
      constructor
      · intro heq
        exfalso
        have h2 : (2 : ZMod p) = 0 := by
          have : (1 : ZMod p) = -1 := by simpa using heq
          linear_combination this
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
      · intro h; omega
    · rw [hm1]
      simp

/-- Classical polynomial-time function computing the 2-bit indicator `[isQnr p x, x < p]` from
`(p, u)` where `u` is the LSB-first bit-vector of `x`. -/
def qnrLtBitsFn (a : ℕ × List Bool) : List Bool :=
  let p := a.1
  let x := Cslib.BitString.binaryValue a.2.reverse
  let e := (p - 1) / 2
  let r := powMod p x e
  let isQnr := !(decide (r < p - 1) || decide (p - 1 < r))
  let isLt := decide (x < p)
  [isQnr, isLt]

/-- `qnrLtBitsFn` agrees with `[qnrIndicator p n x, x < p]` on every odd prime `p` and bitstring
`x : Fin n → Bool`. -/
theorem qnrLtBitsFn_ofFn {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : Fin n → Bool) :
    qnrLtBitsFn (p, List.ofFn x) =
      [decide (legendreSym p (equivFin n x).val = -1), decide ((equivFin n x).val < p)] := by
  unfold qnrLtBitsFn
  simp only [binaryValue_reverse_ofFn]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  rw [← euler_powMod_eq_sub_one_iff_qnr hp2]
  omega

/-- `qnrLtBitsFn` is computable in deterministic polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_qnrLtBitsFn :
    ComputableInPolyTime qnrLtBitsFn (encPair encNat encBits) encBits := by
  have hp : ComputableInPolyTime (fun a : ℕ × List Bool ↦ a.1) (encPair encNat encBits) encNat :=
    by fun_prop
  have hu : ComputableInPolyTime (fun a : ℕ × List Bool ↦ a.2)
      (encPair encNat encBits) encBits := by fun_prop
  have hrev : ComputableInPolyTime (fun a : ℕ × List Bool ↦ a.2.reverse)
      (encPair encNat encBits) encBits := by
    have h1 := (bits_encList_polyTime encBool).1.comp hu
    have h2 := (listReverse encBool).comp h1
    exact (bits_encList_polyTime encBool).2.comp h2
  have hx : ComputableInPolyTime (fun a : ℕ × List Bool ↦ binaryValue a.2.reverse)
      (encPair encNat encBits) encNat := bitsBinaryValue.comp hrev
  have hp1 : ComputableInPolyTime (fun a : ℕ × List Bool ↦ a.1 - 1)
      (encPair encNat encBits) encNat :=
    binary_sub' hp (const 1)
  have he : ComputableInPolyTime (fun a : ℕ × List Bool ↦ (a.1 - 1) / 2)
      (encPair encNat encBits) encNat :=
    binary_div' hp1 (const 2)
  have hr : ComputableInPolyTime
      (fun a : ℕ × List Bool ↦ powMod a.1 (binaryValue a.2.reverse) ((a.1 - 1) / 2))
      (encPair encNat encBits) encNat :=
    computableInPolyTime_powMod hp hx he
  have hlt1 : ComputableInPolyTime
      (fun a : ℕ × List Bool ↦
        decide (powMod a.1 (binaryValue a.2.reverse) ((a.1 - 1) / 2) < a.1 - 1))
      (encPair encNat encBits) encBool := binary_lt' hr hp1
  have hlt2 : ComputableInPolyTime
      (fun a : ℕ × List Bool ↦
        decide (a.1 - 1 < powMod a.1 (binaryValue a.2.reverse) ((a.1 - 1) / 2)))
      (encPair encNat encBits) encBool := binary_lt' hp1 hr
  have hqnr : ComputableInPolyTime
      (fun a : ℕ × List Bool ↦
        !(decide (powMod a.1 (binaryValue a.2.reverse) ((a.1 - 1) / 2) < a.1 - 1) ||
          decide (a.1 - 1 < powMod a.1 (binaryValue a.2.reverse) ((a.1 - 1) / 2))))
      (encPair encNat encBits) encBool := by fun_prop
  have hlt : ComputableInPolyTime (fun a : ℕ × List Bool ↦ decide (binaryValue a.2.reverse < a.1))
      (encPair encNat encBits) encBool := binary_lt' hx hp
  have hlist : ComputableInPolyTime qnrLtBitsFn (encPair encNat encBits) (encList encBool) := by
    have hcons2 : ComputableInPolyTime
        (fun a : ℕ × List Bool ↦ [decide (binaryValue a.2.reverse < a.1)])
        (encPair encNat encBits) (encList encBool) :=
      (ComputableInPolyTime.cons encBool).comp (hlt.prod (const []))
    exact (ComputableInPolyTime.cons encBool).comp (hqnr.prod hcons2)
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- Section 5.1 (`main.tex:583`): the phase factor `exp(i θ)` for `θ = qnrRotationAngle p n` is
algebraic over `ℚ` (in fact quadratic over `ℚ`), so the controlled phase gates lie in
`EQP_{\overline{ℚ}} ⊆ EQP_ℂ`. -/
theorem isAlgebraic_exp_qnrRotationAngle {p n : ℕ} (hp : 1 < p) (hle : 2 ^ n ≤ 2 * (p - 1)) :
    IsAlgebraic ℚ (Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ))) := by
  let c : ℚ := 1 - (2 ^ n : ℚ) / ((p : ℚ) - 1)
  have hc_real : (c : ℝ) = Real.cos (qnrRotationAngle p n) := by
    rw [cos_qnrRotationAngle hp hle]
    push_cast [c]
    rfl
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + 1
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have hlead : f.coeff 2 = 0 := by rw [hf0]; simp
    simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hlead
  · simp only [f, Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X, map_one,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_mul, Rat.cast_ofNat]
    have hcos_eq : 2 * (c : ℂ) =
        Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) +
        Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) := by
      have hcC : (c : ℂ) = (Real.cos (qnrRotationAngle p n) : ℂ) := by
        rw [← hc_real]; exact_mod_cast rfl
      rw [hcC, Complex.ofReal_cos, Complex.cos]
      have h1 : (qnrRotationAngle p n : ℂ) * Complex.I =
          Complex.I * (qnrRotationAngle p n : ℂ) := mul_comm _ _
      have h2 : -(qnrRotationAngle p n : ℂ) * Complex.I =
          -Complex.I * (qnrRotationAngle p n : ℂ) := by ring
      rw [h1, h2]
      ring
    have hprod :
        Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) *
          Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -Complex.I * (qnrRotationAngle p n : ℂ) + Complex.I * (qnrRotationAngle p n : ℂ) = 0 :=
        by ring
      rw [this, Complex.exp_zero]
    rw [hcos_eq]
    linear_combination -hprod

/-- Singly-controlled complex phase gate `diag(1, 1, 1, exp(i α))` on 2 qubits (`main.tex:624`). -/
noncomputable def cPhaseGate (α : ℝ) : Gate 2 :=
  diagPhaseGate
    (fun b : Fin 2 → Bool ↦ if b 0 && b 1 then Complex.exp (Complex.I * (α : ℂ)) else 1)
    (fun b ↦ by
      split_ifs
      · exact norm_exp_I_mul_real α
      · simp)

/-- Doubly-controlled complex phase gate `diag(1,...,1, exp(i α))` on 3 qubits (`main.tex:622`). -/
noncomputable def ccPhaseGate (α : ℝ) : Gate 3 :=
  diagPhaseGate
    (fun b : Fin 3 → Bool ↦
      if b 0 && b 1 && b 2 then Complex.exp (Complex.I * (α : ℂ)) else 1)
    (fun b ↦ by
      split_ifs
      · exact norm_exp_I_mul_real α
      · simp)

/-- Helper: reversing a classical gate list unruns its action identically. -/
theorem classicalRun_reverse_eq_classicalUnrun {m : ℕ} (gs : List GateCode) (y : Fin m → Bool) :
    classicalRun gs.reverse y = classicalUnrun gs y := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, classicalUnrun_cons, ih]
    simp [classicalRun]

/-- Reversing a classical gate list preserves `IsClassical`. -/
theorem isClassical_reverse {m : ℕ} {gs : List GateCode} (h : IsClassical m gs) :
    IsClassical m gs.reverse := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

/-- Embedding for 2 distinct wires `(a, b)` in `Fin W`. -/
def pairEmb {W : ℕ} (a b : ℕ) (ha : a < W) (hb : b < W) (hab : a ≠ b) : Fin 2 ↪ Fin W :=
  ⟨fun i ↦ if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩, by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (congrArg Fin.val hij) hab
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd (congrArg Fin.val hij).symm hab
    · fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Embedding for 3 distinct wires `(a, b, c)` in `Fin W`. -/
def tripleEmb {W : ℕ} (a b c : ℕ) (ha : a < W) (hb : b < W) (hc : c < W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin W :=
  ⟨fun i ↦ if i = 0 then ⟨a, ha⟩ else if i = 1 then ⟨b, hb⟩ else ⟨c, hc⟩, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]⟩

/-- Uniform `EQP_C` circuit family description for Algorithm 1 (`main.tex:579-633`):
for each integer `p`, specifies the total qubit width `width p`, the polynomial-time computable
classical reversible gate codes `fwdCodes p` computing the Jacobi and `< p` indicators onto wires
`ancQnr p` and `ancLt p`, and the exact rotation angle `angle p`, together with
`ComputableInPolyTime` certificates for all classical circuit data. -/
structure UniformEQPQNRAlgorithm where
  /-- Total register width (data + reversible scratch + indicator ancillas). -/
  width : ℕ → ℕ
  /-- Forward classical reversible gate list (`NOT`, `CNOT`, `Toffoli`) for Steps 2–3. -/
  fwdCodes : ℕ → List GateCode
  /-- Ancilla wire holding the Jacobi symbol indicator `[(x / p) = -1]`. -/
  ancQnr : ℕ → ℕ
  /-- Ancilla wire holding the comparator indicator `[x < p]`. -/
  ancLt : ℕ → ℕ
  /-- Complex phase rotation angle `θ(p)`. -/
  angle : ℕ → ℝ
  /-- `width` is computable in polynomial time (unary output, hence polynomially bounded). -/
  poly_width : ComputableInPolyTime width encNat encUnary
  /-- `fwdCodes` is computable in polynomial time. -/
  poly_fwdCodes : ComputableInPolyTime fwdCodes encNat (encList encGateCode)
  /-- `ancQnr` wire index is computable in polynomial time. -/
  poly_ancQnr : ComputableInPolyTime ancQnr encNat encUnary
  /-- `ancLt` wire index is computable in polynomial time. -/
  poly_ancLt : ComputableInPolyTime ancLt encNat encUnary
  /-- Ancilla wires lie strictly above the `qnrBitWidth p` data register and are distinct. -/
  anc_distinct : ∀ p, qnrBitWidth p ≤ ancQnr p ∧ ancQnr p < ancLt p ∧ ancLt p < width p
  /-- `fwdCodes p` consists solely of well-formed classical reversible gates. -/
  isClassical_fwd : ∀ p, IsClassical (width p) (fwdCodes p)

/-- Data register width fits inside total register width. -/
theorem UniformEQPQNRAlgorithm.dataWidth_le_width (A : UniformEQPQNRAlgorithm) (p : ℕ) :
    qnrBitWidth p ≤ A.width p := by
  have h := A.anc_distinct p
  omega

/-- Full quantum circuit for Algorithm 1 (``, `main.tex:608-633`) on input `p`
with `qnrBitWidth p > 0`: `H^{⊗ n}` → `fwdCodes` → `CCPhase(-2θ)` → `CPhase(θ)` → `fwdCodes.reverse`
→ Grover diffusion on `0..n-1`. -/
noncomputable def UniformEQPQNRAlgorithm.circuit (A : UniformEQPQNRAlgorithm) (p : ℕ)
    (hn : 0 < qnrBitWidth p) : Circuit (A.width p) :=
  let W := A.width p
  let n := qnrBitWidth p
  let a₁ := A.ancQnr p
  let a₂ := A.ancLt p
  have hanc := A.anc_distinct p
  let dataEmb : Fin n ↪ Fin W := blockEmb 0 (by omega)
  let ccEmb : Fin 3 ↪ Fin W :=
    tripleEmb 0 a₁ a₂ (by omega) (by omega) hanc.2.2 (by omega) (by omega) (by omega)
  let cEmb : Fin 2 ↪ Fin W := pairEmb a₁ a₂ (by omega) hanc.2.2 (by omega)
  Circuit.ofCodes W (hadamardCodes 0 n) ++
    Circuit.ofCodes W (A.fwdCodes p) ++
    [⟨3, ccPhaseGate (-2 * A.angle p), ccEmb⟩,
     ⟨2, cPhaseGate (A.angle p), cEmb⟩] ++
    Circuit.ofCodes W (A.fwdCodes p).reverse ++
    Circuit.mapWires dataEmb (groverDiffusion n)

/-- Helper: every gate in `Reversible.codes n z gates` writes only wires `≥ n`. -/
private theorem target_ge_of_mem_codes {n z : ℕ} {gates : List (Op × List ℕ)} {g : GateCode}
    (hg : g ∈ Reversible.codes n z gates) : n ≤ g.target := by
  unfold Reversible.codes at hg
  rw [List.mem_flatMap] at hg
  rcases hg with ⟨⟨⟨op, args⟩, idx⟩, _, hg⟩
  unfold Reversible.gateCodes at hg
  cases op with
  | const b =>
    cases b <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.not_mem_nil, List.mem_singleton] at hg
    subst hg
    simp only [GateCode.target_mk]
    omega
  | not =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp only [GateCode.target_mk] <;> omega
  | and =>
    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl <;> simp only [GateCode.target_mk] <;> omega
  | or =>
    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;> simp only [GateCode.target_mk] <;> omega

/-- Helper: every gate in `outputCopyCodes z base outputs` writes only wires `≥ base`. -/
private theorem target_ge_of_mem_outputCopyCodes {z base : ℕ} {outputs : List ℕ} {g : GateCode}
    (hg : g ∈ outputCopyCodes z base outputs) : base ≤ g.target := by
  unfold outputCopyCodes at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨⟨_, idx⟩, _, rfl⟩
  simp only [GateCode.target_mk]
  omega

/-- Section 5 & Algorithm 1 (``, `main.tex:588, 608-633`):
**QNR sampling is in `EQP_C`** (with algebraic phase entries in `\overline{ℚ}`).
There exists a polynomial-time uniform `EQP_C` circuit family `A` such that for every prime
`p ≡ 1 (mod 4)` (in particular every `p ≡ 1 (mod 8)`):
1. `exp(i · A.angle p)` is algebraic over `ℚ`,
2. running `A.circuit p _` on `|0⟩^{⊗ W}` returns all scratch/ancilla qubits cleanly to `|0⟩`, and
3. measuring the `qnrBitWidth p`-qubit data register yields the **exact uniform distribution** over
   all `(p - 1) / 2` quadratic nonresidues modulo `p`. -/
theorem qnr_in_EQP_C :
    ∃ A : UniformEQPQNRAlgorithm,
      ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
        IsAlgebraic ℚ (Complex.exp (Complex.I * (A.angle p : ℂ))) ∧
        ∀ (hn : 0 < qnrBitWidth p),
          measureOut ((A.circuit p hn).run (fun _ ↦ false)) (Circuit.norm_run _ _)
            (fun z i ↦ z (blockEmb 0 (by simpa using A.dataWidth_le_width p) i)) =
          Cslib.Probability.PMF.uniformOfFinset
            (Finset.univ.filter fun x : Fin (qnrBitWidth p) → Bool ↦
              qnrIndicator p (qnrBitWidth p) x = true)
            (Finset.card_pos.mp (by
              have hp : p.Prime := Fact.out
              have hp2 : p ≠ 2 := by omega
              rw [card_qnr_bits hp4 hn (qnrBitWidth_bounds hp hp2).1]
              have := hp.two_le
              omega)) := by
  have hn_poly : ComputableInPolyTime qnrBitWidth encNat encUnary := binary_size
  have hm_poly : ComputableInPolyTime (fun _ : ℕ ↦ 2) encNat encUnary := const 2
  obtain ⟨circuits, hcode_poly, hsem⟩ :=
    CircuitValue.exists_uniformCircuitFamily hn_poly hm_poly computableInPolyTime_qnrLtBitsFn
  let code : ℕ → CircuitCode := fun p ↦ (circuits p).code
  have hcode_out_len : ∀ p, (code p).2.length = 2 := fun p ↦ by
    simp [code, Cslib.Circuits.Circuit.code]
  have hzero_poly : ComputableInPolyTime (fun p ↦ samplerZero (qnrBitWidth p) (code p))
      encNat encUnary := by
    fun_prop [samplerZero]
  have hstart_poly : ComputableInPolyTime (fun p ↦ samplerOutputStart (qnrBitWidth p) (code p))
      encNat encUnary :=
    computableInPolyTime_samplerOutputStart hn_poly hcode_poly
  have hwidth_poly : ComputableInPolyTime (fun p ↦ samplerWidth (qnrBitWidth p) (code p))
      encNat encUnary :=
    computableInPolyTime_samplerWidth hn_poly hcode_poly
  have hfwd_poly : ComputableInPolyTime (fun p ↦ samplerClassicalCodes (qnrBitWidth p) (code p))
      encNat (encList encGateCode) := by
    have hcompile := computableInPolyTime_codes hn_poly hzero_poly
      (gates := fun p ↦ (code p).1) (by fun_prop)
    have hcopy := computableInPolyTime_outputCopyCodes hzero_poly hstart_poly
      (outputs := fun p ↦ (code p).2) (by fun_prop)
    fun_prop [samplerClassicalCodes]
  have hancLt_poly : ComputableInPolyTime
      (fun p ↦ samplerOutputStart (qnrBitWidth p) (code p) + 1) encNat encUnary := by
    fun_prop
  let A : UniformEQPQNRAlgorithm := {
    width := fun p ↦ samplerWidth (qnrBitWidth p) (code p)
    fwdCodes := fun p ↦ samplerClassicalCodes (qnrBitWidth p) (code p)
    ancQnr := fun p ↦ samplerOutputStart (qnrBitWidth p) (code p)
    ancLt := fun p ↦ samplerOutputStart (qnrBitWidth p) (code p) + 1
    angle := fun p ↦ qnrRotationAngle p (qnrBitWidth p)
    poly_width := hwidth_poly
    poly_fwdCodes := hfwd_poly
    poly_ancQnr := hstart_poly
    poly_ancLt := hancLt_poly
    anc_distinct := fun p ↦ by
      have hl := hcode_out_len p
      unfold samplerWidth samplerOutputStart samplerZero
      omega
    isClassical_fwd := fun p ↦ isClassical_samplerClassicalCodes (qnrBitWidth p) (code p)
  }
  refine ⟨A, fun p _ hp4 ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hbounds := qnrBitWidth_bounds hp hp2
  refine ⟨isAlgebraic_exp_qnrRotationAngle hp.one_lt hbounds.2, fun hn ↦ ?_⟩
  set n := qnrBitWidth p
  set W := A.width p
  set a₁ := A.ancQnr p
  set a₂ := A.ancLt p
  set gs := A.fwdCodes p
  have hle : 0 + n ≤ W := by simpa using A.dataWidth_le_width p
  have hanc := A.anc_distinct p
  let dataEmb : Fin n ↪ Fin W := blockEmb 0 hle
  let ccEmb : Fin 3 ↪ Fin W :=
    tripleEmb 0 a₁ a₂ (by omega) (by omega) hanc.2.2 (by omega) (by omega) (by omega)
  let cEmb : Fin 2 ↪ Fin W := pairEmb a₁ a₂ (by omega) hanc.2.2 (by omega)
  let embed (x : Fin n → Bool) : Fin W → Bool := glue dataEmb x (fun _ ↦ false)
  have hzero_in : (fun _ : Fin W ↦ false) = inputState W [] := by
    funext i; simp [inputState]
  have hembed_input : ∀ x : Fin n → Bool, embed x = inputState W (List.ofFn x) := by
    intro x
    simp only [embed, dataEmb, hzero_in]
    simpa using glue_blockEmb_inputState hle [] rfl x
  have hembed_read : ∀ (x : Fin n → Bool) (k : ℕ),
      readBit (embed x) k = (List.ofFn x).getD k false := by
    intro x k
    rw [hembed_input x]
    exact readBit_inputState (by rw [List.length_ofFn]; omega) k
  -- Evaluate steps 1–6: Hadamard, forward indicator circuit, controlled phases, uncomputation.
  have hpre :
      Circuit.eval
        (Circuit.ofCodes W (hadamardCodes 0 n) ++
          Circuit.ofCodes W gs ++
          [⟨3, ccPhaseGate (-2 * A.angle p), ccEmb⟩, ⟨2, cPhaseGate (A.angle p), cEmb⟩] ++
          Circuit.ofCodes W gs.reverse)
        (ket (fun _ ↦ false)) =
      ∑ x : Fin n → Bool,
        ((qnrPhaseFactor p n x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) • ket (embed x)) := by
    rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append]
    rw [eval_hadamardCodes_ket hle (fun _ ↦ false) (fun _ ↦ rfl)]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Circuit.eval_ofCodes_ket (A.isClassical_fwd p)]
    set Y := classicalRun gs (embed x)
    have hY0 : Y ⟨0, by omega⟩ = lowBit x := by
      have hne : ∀ g ∈ gs, g.target ≠ 0 := by
        intro g hg
        simp only [gs, A, samplerClassicalCodes, List.mem_append] at hg
        rcases hg with h1 | h2
        · have := target_ge_of_mem_codes h1; omega
        · have := target_ge_of_mem_outputCopyCodes h2
          unfold samplerOutputStart samplerZero at this; omega
      have hrb := readBit_classicalRun_of_forall_ne hne (embed x)
      rw [readBit_of_lt _ (by omega : 0 < W), hembed_read x 0] at hrb
      change classicalRun gs (embed x) ⟨0, by omega⟩ = lowBit x
      rw [hrb, lowBit_of_pos hn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hn]
    have hreadout : samplerReadout (circuits p) Y = (circuits p).eval interpretation x := by
      simpa [Y, gs, A, code, hembed_input x] using samplerReadout_classicalRun (circuits p) x
    have hYa1 : Y ⟨a₁, by omega⟩ = decide (legendreSym p (equivFin n x).val = -1) := by
      have h0 := congrFun hreadout ⟨0, by decide⟩
      simp only [samplerReadout, Nat.add_zero] at h0
      have hrb : readBit Y a₁ = Y ⟨a₁, by omega⟩ := readBit_of_lt _ (by omega : a₁ < W)
      change readBit Y a₁ = _ at h0
      rw [hrb] at h0
      rw [h0, hsem p x ⟨0, by decide⟩, qnrLtBitsFn_ofFn hp2 x]
      rfl
    have hYa2 : Y ⟨a₂, hanc.2.2⟩ = decide ((equivFin n x).val < p) := by
      have h1 := congrFun hreadout ⟨1, by decide⟩
      simp only [samplerReadout] at h1
      have hrb : readBit Y a₂ = Y ⟨a₂, hanc.2.2⟩ := readBit_of_lt _ hanc.2.2
      change readBit Y a₂ = _ at h1
      rw [hrb] at h1
      rw [h1, hsem p x ⟨1, by decide⟩, qnrLtBitsFn_ofFn hp2 x]
      rfl
    have hqnr_eq : (Y ⟨a₁, by omega⟩ && Y ⟨a₂, hanc.2.2⟩) = qnrIndicator p n x := by
      rw [hYa1, hYa2]
      cases hq : qnrIndicator p n x
      · rw [Bool.eq_false_iff]
        intro hand
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hand
        have ht : qnrIndicator p n x = true := (qnrIndicator_eq_true_iff x).2 ⟨hand.2, hand.1⟩
        rw [hq] at ht
        exact Bool.noConfusion ht
      · obtain ⟨hlt, hleg⟩ := (qnrIndicator_eq_true_iff x).1 hq
        simp [hlt, hleg]
    simp only [Circuit.eval_cons, Circuit.eval_nil]
    have hcc :
        (PlacedGate.mk 3 (ccPhaseGate (-2 * A.angle p)) ccEmb).eval (ket Y) =
          (if qnrIndicator p n x && lowBit x then
            Complex.exp (-2 * Complex.I * (qnrRotationAngle p n : ℂ)) else 1) • ket Y := by
      rw [ccPhaseGate, eval_placed_diagPhaseGate_ket]
      congr 1
      have h0 : Y (ccEmb 0) = lowBit x := by
        change Y ⟨0, by omega⟩ = lowBit x
        exact hY0
      have h1 : Y (ccEmb 1) = Y ⟨a₁, by omega⟩ := rfl
      have h2 : Y (ccEmb 2) = Y ⟨a₂, hanc.2.2⟩ := rfl
      simp only [Function.comp_apply, h0, h1, h2]
      have hcond : (lowBit x && Y ⟨a₁, by omega⟩ && Y ⟨a₂, hanc.2.2⟩) =
          (qnrIndicator p n x && lowBit x) := by
        rw [← hqnr_eq]
        cases lowBit x <;> cases Y ⟨a₁, by omega⟩ <;> cases Y ⟨a₂, hanc.2.2⟩ <;> rfl
      rw [hcond]
      have hang : Complex.I * ((-2 * A.angle p : ℝ) : ℂ) =
          -2 * Complex.I * (qnrRotationAngle p n : ℂ) := by
        simp only [A]; push_cast; ring
      rw [hang]
    rw [hcc, map_smul, map_smul]
    have hc :
        (PlacedGate.mk 2 (cPhaseGate (A.angle p)) cEmb).eval (ket Y) =
          (if qnrIndicator p n x then
            Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) else 1) • ket Y := by
      rw [cPhaseGate, eval_placed_diagPhaseGate_ket]
      congr 1
      have h0 : Y (cEmb 0) = Y ⟨a₁, by omega⟩ := rfl
      have h1 : Y (cEmb 1) = Y ⟨a₂, hanc.2.2⟩ := rfl
      simp only [Function.comp_apply, h0, h1, hqnr_eq]
      rfl
    rw [hc, map_smul, Circuit.eval_ofCodes_ket (isClassical_reverse (A.isClassical_fwd p)),
      classicalRun_reverse_eq_classicalUnrun, classicalUnrun_classicalRun (A.isClassical_fwd p),
      smul_smul, smul_smul]
    congr 1
    rw [qnrPhaseFactor_eq_two_step p n x]
    ring
  -- Step 7: Grover diffusion on `dataEmb` produces `qnrAmplifyCircuit` on `dataEmb` and `0` off it.
  have hrun_val : ∀ z : Fin W → Bool,
      ((A.circuit p hn).run (fun _ ↦ false)).ofLp z =
        if AgreeOff dataEmb z (fun _ ↦ false) then
          ((qnrAmplifyCircuit p n).run (fun _ ↦ false)).ofLp (z ∘ dataEmb)
        else 0 := by
    intro z
    have hrun_eq :
        (A.circuit p hn).run (fun _ ↦ false) =
          (Circuit.mapWires dataEmb (groverDiffusion n)).eval
            (∑ x : Fin n → Bool,
              ((qnrPhaseFactor p n x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) • ket (embed x))) := by
      rw [Circuit.run, UniformEQPQNRAlgorithm.circuit, Circuit.eval_append, hpre]
    rw [hrun_eq, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    have hagree_iff : ∀ x : Fin n → Bool,
        AgreeOff dataEmb z (embed x) ↔ AgreeOff dataEmb z (fun _ ↦ false) := by
      intro x
      refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
      rw [show embed x j = false from glue_of_not dataEmb x (fun _ ↦ false) hj]
    by_cases hag : AgreeOff dataEmb z (fun _ ↦ false)
    · simp only [hag, ↓reduceIte]
      have hcomp_emb : ∀ x : Fin n → Bool, embed x ∘ dataEmb = x := fun x ↦ glue_comp dataEmb x _
      have hterm : ∀ x : Fin n → Bool,
          qnrPhaseFactor p n x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            (if AgreeOff dataEmb z (embed x) then
              ((groverDiffusion n).matrix : Matrix _ _ ℂ) (z ∘ dataEmb) (embed x ∘ dataEmb)
             else 0) =
          ((qnrRotatedState p n).ofLp x) *
            ((groverDiffusion n).eval (ket x)).ofLp (z ∘ dataEmb) := by
        intro x
        simp only [(hagree_iff x).2 hag, ↓reduceIte, hcomp_emb, Circuit.eval_ket_apply,
          qnrRotatedState_apply]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
      rw [qnrAmplifyCircuit_run_eq]
      conv_rhs => rw [← sum_smul_ket (qnrRotatedState p n)]
      rw [map_sum]
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
    · simp only [hag, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnag : ¬ AgreeOff dataEmb z (embed x) := fun h ↦ hag ((hagree_iff x).1 h)
      simp [hnag]
  -- Step 8: Measure data wires `0..n-1` via `measureOut`.
  refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const _
    (c := ENNReal.ofReal (2 / ((p : ℝ) - 1))) fun x ↦ ?_
  rw [measureOut_eq_ofReal_measureProb]
  have hprob :
      measureProb ((A.circuit p hn).run (fun _ ↦ false))
        (Finset.univ.filter fun z : Fin W → Bool ↦ (fun i : Fin n ↦ z (dataEmb i)) = x) =
      ‖((qnrAmplifyCircuit p n).run (fun _ ↦ false)).ofLp x‖ ^ 2 := by
    unfold measureProb
    rw [Finset.sum_eq_single (embed x)]
    · rw [hrun_val (embed x)]
      simp only [embed, agreeOff_glue, ↓reduceIte, glue_comp]
    · intro z hz hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hrun_val z]
      have hnag : ¬ AgreeOff dataEmb z (fun _ ↦ false) := by
        intro hag
        apply hne
        have hcomp : z ∘ dataEmb = x := hz
        rw [← glue_comp_of_agreeOff hag, hcomp]
      simp [hnag]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact glue_comp dataEmb x (fun _ ↦ false)
  rw [hprob, qnrAmplify_prob_apply hp4 hn hbounds.1 hbounds.2]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-! ### Section 6.2: Restricted Classical Single-Jacobi Test (Algorithm 2 ``) -/

/-- Uniform distribution on `{1, ..., p - 1}` for `1 < p`. -/
noncomputable def uniformPosLt (p : ℕ) (hp : 1 < p) : PMF ℕ :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.Ico 1 p)
    (Finset.nonempty_Ico.2 hp)

/-- Algorithm 2 (``, `main.tex:698-725`): pick `x` uniformly from `{1, ..., p - 1}`;
compute its Jacobi symbol `(x / p)`; if `-1` return `x`, else pick a fresh uniform `y` from
`{1, ..., p - 1}` and return `y`. -/
noncomputable def singleJacobiQNR (p : ℕ) (hp : 1 < p) : PMF ℕ :=
  (uniformPosLt p hp).bind fun x ↦
    if jacobiSym x p = -1 then PMF.pure x else uniformPosLt p hp

/-- Exact per-element distribution of Algorithm 2 (``) for an odd prime `p`:
every QNR in `{1, ..., p - 1}` has weight `3 / (2 * (p - 1))`, every QR has weight
`1 / (2 * (p - 1))`, and all other integers have weight `0`. -/
theorem singleJacobiQNR_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z : ℕ) :
    singleJacobiQNR p (Fact.out : p.Prime).one_lt z =
      if z ∈ Finset.Ico 1 p then
        if legendreSym p z = -1 then (3 : ℝ≥0∞) / (2 * (p - 1 : ℕ))
        else (1 : ℝ≥0∞) / (2 * (p - 1 : ℕ))
      else 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have hp_pos : (p - 1 : ℕ) ≠ 0 := by omega
  have hcast_ne : ((p - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hp_pos
  have hcast_top : ((p - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcard_Ico : (Finset.Ico 1 p).card = p - 1 := by simp
  have hQr_card :
      ((Finset.Ico 1 p).filter fun x : ℕ ↦ jacobiSym x p ≠ -1).card = (p - 1) / 2 := by
    have hfilt :
        ((Finset.Ico 1 p).filter fun x : ℕ ↦ jacobiSym x p ≠ -1) =
        ((Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, jacobiSym_eq_legendreSym]
      refine and_congr_right fun hx ↦ ?_
      have hx0 : ((x : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).1 (by simpa using h0)
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases legendreSym.eq_one_or_neg_one p hx0 with h | h <;> simp [h]
    rw [hfilt, card_quadResidues_Ico hp2]
  have hhalf : (((p - 1) / 2 : ℕ) : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hmul : (2 : ℝ≥0∞) * (((p - 1) / 2 : ℕ) : ℝ≥0∞) = ((p - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hnat
    calc
      (((p - 1) / 2 : ℕ) : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹
        = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (((p - 1) / 2 : ℕ) : ℝ≥0∞)) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ * (((p - 1 : ℕ) : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
            rw [hmul, mul_assoc]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel hcast_ne hcast_top, mul_one]
  unfold singleJacobiQNR
  rw [PMF.bind_apply, tsum_eq_sum (s := Finset.Ico 1 p)]
  · have hterm : ∀ x ∈ Finset.Ico 1 p,
        uniformPosLt p hp1 x *
          (if jacobiSym x p = -1 then PMF.pure x else uniformPosLt p hp1) z =
        ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (if jacobiSym x p = -1 then (if z = x then 1 else 0)
           else if z ∈ Finset.Ico 1 p then ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
      intro x hx
      rw [uniformPosLt, Cslib.Probability.PMF.uniformOfFinset_apply, hcard_Ico]
      simp only [hx, ↓reduceIte]
      congr 1
      by_cases h1 : jacobiSym x p = -1
      · simp [h1, PMF.pure_apply]
      · simp [h1, Cslib.Probability.PMF.uniformOfFinset_apply, hcard_Ico]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    by_cases hz : z ∈ Finset.Ico 1 p
    · simp only [hz, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hQr_card]
      have hfirst :
          (∑ x ∈ (Finset.Ico 1 p).filter (fun x : ℕ ↦ jacobiSym x p = -1),
            if z = x then (1 : ℝ≥0∞) else 0) =
          if legendreSym p z = -1 then 1 else 0 := by
        rw [Finset.sum_ite_eq]
        simp [hz, jacobiSym_eq_legendreSym]
      rw [hfirst, mul_add, hhalf]
      split_ifs with hleg
      · rw [mul_one, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        have h1 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        calc
          ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ + ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹
            = (2 * (2 : ℝ≥0∞)⁻¹) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ +
                1 * ((2 : ℝ≥0∞)⁻¹ * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by rw [h1]; ring
          _ = (2 + 1) * ((2 : ℝ≥0∞)⁻¹ * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by ring
          _ = 3 * ((2 : ℝ≥0∞)⁻¹ * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by norm_num
      · rw [mul_zero, zero_add, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul, mul_comm]
    · simp only [hz, ↓reduceIte]
      have hzero : ∀ x ∈ Finset.Ico 1 p,
          (if jacobiSym x p = -1 then (if z = x then (1 : ℝ≥0∞) else 0) else 0) = 0 := by
        intro x hx
        split_ifs with _ hzx
        · subst hzx; exact absurd hx hz
        · rfl
        · rfl
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
  · intro x hx
    rw [uniformPosLt, Cslib.Probability.PMF.uniformOfFinset_apply]
    simp [hx]

/-- Section 6.2 (`main.tex:283, 695, 749`): Algorithm 2 (`singleJacobiQNR`) outputs a quadratic
nonresidue modulo `p` with exact probability `3 / 4`. -/
theorem singleJacobiQNR_success_prob {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (singleJacobiQNR p (Fact.out : p.Prime).one_lt).toOuterMeasure
      {z : ℕ | z ∈ Finset.Ico 1 p ∧ legendreSym p z = -1} = 3 / 4 := by
  have hp : p.Prime := Fact.out
  have hp_two : 2 ≤ p := hp.two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hne : ((p - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have htop : ((p - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [PMF.toOuterMeasure_apply]
  let S := (Finset.Ico 1 p).filter fun z : ℕ ↦ legendreSym p z = -1
  rw [tsum_eq_sum (s := S)]
  · have hterm : ∀ z ∈ S,
        Set.indicator {z : ℕ | z ∈ Finset.Ico 1 p ∧ legendreSym p z = -1}
          (singleJacobiQNR p hp.one_lt) z =
        (3 : ℝ≥0∞) / (2 * (p - 1 : ℕ)) := by
      intro z hz
      simp only [S, Finset.mem_filter] at hz
      rw [Set.indicator_of_mem hz, singleJacobiQNR_apply hp2 z]
      simp [hz.1, hz.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_quadNonresidues_Ico hp2]
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hmul : (2 : ℝ≥0∞) * (((p - 1) / 2 : ℕ) : ℝ≥0∞) = ((p - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hnat
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      div_eq_mul_inv]
    calc
      (((p - 1) / 2 : ℕ) : ℝ≥0∞) * (3 * ((2 : ℝ≥0∞)⁻¹ * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹))
        = 3 * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ *
            ((2 : ℝ≥0∞) * (((p - 1) / 2 : ℕ) : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
            have hinv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
            calc
              (((p - 1) / 2 : ℕ) : ℝ≥0∞) * (3 * ((2 : ℝ≥0∞)⁻¹ * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹))
                = 3 * (2 : ℝ≥0∞)⁻¹ * 1 *
                    ((((p - 1) / 2 : ℕ) : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by ring
              _ = 3 * (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2) *
                    ((((p - 1) / 2 : ℕ) : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) := by rw [hinv]
              _ = _ := by ring
      _ = 3 * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by
            rw [hmul, ENNReal.mul_inv_cancel hne htop, mul_one]; ring
      _ = 3 * (4 : ℝ≥0∞)⁻¹ := by
            congr 1
            rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
  · intro z hz
    simp only [S, Finset.mem_filter] at hz
    exact Set.indicator_of_notMem hz _

/-- Generalized `k`-Jacobi-query classical randomized algorithm (`main.tex:682-685, 750`):
for `k = 0` return a uniform random sample (50% success); for `k + 1` draw uniform `x`, return
`x` if `(x / p) = -1`, else recurse with `k` queries. -/
noncomputable def kJacobiQNR (p : ℕ) (hp : 1 < p) : ℕ → PMF ℕ
  | 0 => uniformPosLt p hp
  | k + 1 =>
    (uniformPosLt p hp).bind fun x ↦
      if jacobiSym x p = -1 then PMF.pure x else kJacobiQNR p hp k

/-- `kJacobiQNR p hp 1` is literally Algorithm 2 (`singleJacobiQNR p hp`). -/
theorem kJacobiQNR_one (p : ℕ) (hp : 1 < p) :
    kJacobiQNR p hp 1 = singleJacobiQNR p hp := by
  unfold kJacobiQNR singleJacobiQNR
  rfl

/-- Generalized classical bound (`main.tex:682-685, 750`): `k` Jacobi-symbol queries achieve exact
QNR success probability `1 - (1 / 2) ^ (k + 1)` (i.e. `1/2` for `k = 0`, `3/4` for `k = 1`,
`7/8` for `k = 2`). -/
theorem kJacobiQNR_success_prob {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    ((kJacobiQNR p (Fact.out : p.Prime).one_lt k).toOuterMeasure
      {z : ℕ | z ∈ Finset.Ico 1 p ∧ legendreSym p z = -1}).toReal =
      1 - (1 / 2 : ℝ) ^ (k + 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let E : Set ℕ := {z : ℕ | z ∈ Finset.Ico 1 p ∧ legendreSym p z = -1}
  have hhalf_real : (((p - 1) / 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 / 2 := by
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hhalf_pos : (((p - 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← hcast]
    field_simp [hhalf_pos]
  have hbase : ((uniformPosLt p hp1).toOuterMeasure E).toReal = 1 / 2 := by
    rw [uniformPosLt, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    have hfilt : (Finset.Ico 1 p).filter (· ∈ E) =
        (Finset.Ico 1 p).filter fun z : ℕ ↦ legendreSym p z = -1 := by
      ext z; simp [E]
    rw [hfilt, card_quadNonresidues_Ico hp2]
    simpa using hhalf_real
  induction k with
  | zero =>
    rw [kJacobiQNR, hbase]
    norm_num
  | succ k ih =>
    have hbind :
        (kJacobiQNR p hp1 (k + 1)).toOuterMeasure E =
          ∑' x, uniformPosLt p hp1 x *
            (if jacobiSym x p = -1 then PMF.pure x else kJacobiQNR p hp1 k).toOuterMeasure E := by
      rw [kJacobiQNR, PMF.toOuterMeasure_bind_apply]
    rw [hbind, tsum_eq_sum (s := Finset.Ico 1 p)]
    · have hterm : ∀ x ∈ Finset.Ico 1 p,
          uniformPosLt p hp1 x *
            (if jacobiSym x p = -1 then PMF.pure x else kJacobiQNR p hp1 k).toOuterMeasure E =
          ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ *
            (if legendreSym p x = -1 then 1 else (kJacobiQNR p hp1 k).toOuterMeasure E) := by
        intro x hx
        rw [uniformPosLt, Cslib.Probability.PMF.uniformOfFinset_apply]
        simp only [hx, ↓reduceIte, Nat.card_Ico, jacobiSym_eq_legendreSym]
        congr 1
        split_ifs with hleg
        · rw [PMF.toOuterMeasure_pure_apply]
          simp [E, Finset.mem_Ico.1 hx, hleg]
        · rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, card_quadNonresidues_Ico hp2]
      have hQr :
          ((Finset.Ico 1 p).filter fun x : ℕ ↦ ¬ legendreSym p x = -1).card = (p - 1) / 2 := by
        have hfilt :
            ((Finset.Ico 1 p).filter fun x : ℕ ↦ ¬ legendreSym p x = -1) =
            ((Finset.Ico 1 p).filter fun x : ℕ ↦ legendreSym p x = 1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine and_congr_right fun hx ↦ ?_
          have hx0 : ((x : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).1 (by simpa using h0)
            have := Nat.le_of_dvd (by omega) hdvd
            omega
          rcases legendreSym.eq_one_or_neg_one p hx0 with h | h <;> simp [h]
        rw [hfilt, card_quadResidues_Ico hp2]
      rw [hQr]
      have hne_top_k : (kJacobiQNR p hp1 k).toOuterMeasure E ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hne_top_k),
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast, ih]
      rw [mul_add, ← div_eq_inv_mul, hhalf_real, ← mul_assoc, ← div_eq_inv_mul, hhalf_real]
      ring
    · intro x hx
      rw [uniformPosLt, Cslib.Probability.PMF.uniformOfFinset_apply]
      simp [hx]

/-! ### Section 9: The `P/poly` Problem — Algorithm 4 (``) and `RP ⊆ P/poly` -/

/-- Algorithm 4 (``, `main.tex:1063-1080`): given advice `a : ZMod p`, sample
`r` uniformly from `{1, ..., p - 1}` and return `a * r ^ 2 mod p`. -/
noncomputable def adviceQNR (p : ℕ) [NeZero p] (hp : 1 < p) (a : ZMod p) : PMF (ZMod p) :=
  (Cslib.Probability.PMF.uniformOfFinset (Finset.univ.erase (0 : ZMod p))
    (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega))).map (fun r ↦ a * r ^ 2)

/-- Section 9 (`main.tex:1083`): when the advice `a` is a quadratic nonresidue modulo an odd prime
`p`, Algorithm 4 (`adviceQNR`) outputs the exact uniform distribution over all `(p - 1) / 2`
quadratic nonresidues modulo `p`. -/
theorem adviceQNR_eq_uniform_qnr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (ha : legendreSym p a.val = -1) :
    adviceQNR p (Fact.out : p.Prime).one_lt a =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun z : ZMod p ↦ legendreSym p z.val = -1)
        (Finset.card_pos.mp (by
          rw [card_quadNonresidues_zmod hp2]
          have hp : p.Prime := Fact.out
          have := hp.two_le
          omega)) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; simp [legendreSym.at_zero] at ha
  have hcard_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const _
    (c := (2 : ℝ≥0∞) * ((p - 1 : ℕ) : ℝ≥0∞)⁻¹) fun z ↦ ?_
  unfold adviceQNR
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [Cslib.Probability.PMF.uniformOfFinset_apply, hcard_erase]
  have hsum :
      (∑ r : ZMod p,
        if z = a * r ^ 2 then
          if r ∈ Finset.univ.erase (0 : ZMod p) then ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
        else 0) =
      ((Finset.univ.erase (0 : ZMod p)).filter fun r : ZMod p ↦ z = a * r ^ 2).card *
        ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have h1 :
        ∑ r ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun r : ZMod p ↦ z = a * r ^ 2),
          ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ =
        ∑ r : ZMod p,
          if z = a * r ^ 2 then
            if r ∈ Finset.univ.erase (0 : ZMod p) then ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
          else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        simp [hr.1, hr.2]
      · intro r _ hr
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_and] at hr
        by_cases hr0 : r = 0
        · subst hr0; simp
        · simp [hr hr0]
    rw [← h1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hz : legendreSym p z.val = -1
  · simp only [hz, ↓reduceIte]
    have hz0 : z ≠ 0 := by
      intro h0; subst h0; simp [legendreSym.at_zero] at hz
    have hquot_leg : legendreSym p (z * a⁻¹).val = 1 := by
      have hmul : ((z * a⁻¹).val : ℤ) ≡ (z.val : ℤ) * ((a⁻¹).val : ℤ) [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simp
      have hleg_eq : legendreSym p (z * a⁻¹).val =
          legendreSym p z.val * legendreSym p (a⁻¹).val := by
        rw [legendreSym.mod, Int.ModEq.eq hmul, ← legendreSym.mod, legendreSym.mul]
      have hinv_leg : legendreSym p (a⁻¹).val = -1 := by
        have h1 : legendreSym p a.val * legendreSym p (a⁻¹).val = 1 := by
          rw [← legendreSym.mul, legendreSym.mod]
          have hmod1 : ((a.val : ℤ) * ((a⁻¹).val : ℤ)) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
            rw [← Int.ModEq, ← ZMod.intCast_eq_intCast_iff]
            push_cast
            simp [mul_inv_cancel₀ ha0]
          rw [hmod1, ← legendreSym.mod, legendreSym.at_one]
        rw [ha] at h1
        omega
      rw [hleg_eq, hz, hinv_leg]
      norm_num
    have hquot0 : z * a⁻¹ ≠ 0 := mul_ne_zero hz0 (inv_ne_zero ha0)
    obtain ⟨r₀, hr₀⟩ := (legendreSym.eq_one_iff p (by simpa using hquot0)).1 hquot_leg
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hr₀
    have hr₀0 : r₀ ≠ 0 := by
      intro h0; subst h0; simp only [mul_zero] at hr₀; exact hquot0 hr₀
    have hsq0 : z = a * r₀ ^ 2 := by
      calc z = a * (z * a⁻¹) := by rw [mul_comm z, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
        _ = a * (r₀ * r₀) := by rw [hr₀]
        _ = a * r₀ ^ 2 := by rw [sq]
    have hpair :
        ((Finset.univ.erase (0 : ZMod p)).filter fun r : ZMod p ↦ z = a * r ^ 2) = {r₀, -r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hr⟩
        have hdiff : a * ((r - r₀) * (r + r₀)) = 0 := by linear_combination hsq0 - hr
        rcases mul_eq_zero.1 hdiff with h0 | hprod
        · exact absurd h0 ha0
        · rcases mul_eq_zero.1 hprod with h1 | h2
          · exact Or.inl (sub_eq_zero.1 h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      · rintro (rfl | rfl)
        · exact ⟨hr₀0, hsq0⟩
        · exact ⟨neg_ne_zero.2 hr₀0, by simpa [neg_sq] using hsq0⟩
    have hrne : r₀ ≠ -r₀ := by
      intro heq
      have h2r : (2 : ZMod p) * r₀ = 0 := by linear_combination heq
      rcases mul_eq_zero.1 h2r with h2 | h0
      · have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
        have := Nat.le_of_dvd (by norm_num) hdvd
        have := hp.two_le
        omega
      · exact hr₀0 h0
    rw [hpair, Finset.card_pair hrne]
    simp
  · simp only [hz, ↓reduceIte]
    have hempty :
        ((Finset.univ.erase (0 : ZMod p)).filter fun r : ZMod p ↦ z = a * r ^ 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
      have hmod : (z.val : ℤ) ≡ (a.val : ℤ) * (r.val : ℤ) ^ 2 [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hr.2
      have hleg : legendreSym p z.val = legendreSym p a.val * legendreSym p ((r.val : ℤ) ^ 2) := by
        rw [legendreSym.mod, Int.ModEq.eq hmod, ← legendreSym.mod, legendreSym.mul]
      have hr0' : ((r.val : ℤ) : ZMod p) ≠ 0 := by simpa using hr.1
      rw [hleg, ha, legendreSym.sq_one' p hr0', mul_one] at hz
      exact hz rfl
    rw [hempty]
    simp

/-- Section 9 (`main.tex:1061`, Adleman 1978): `RP ⊆ P/poly`, recalled directly from
`Cslib.Circuits.Boolean.RP_subset_PPolyOn`. -/
theorem rp_subset_ppoly {α : Type} {enc : α ↪ List Bool} :
    Cslib.Complexity.RP enc ⊆ Cslib.Circuits.Boolean.PPolyOn enc :=
  Cslib.Circuits.Boolean.RP_subset_PPolyOn

end Papers.arxiv_2110_09483
