module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Primitives and Resource Estimation for QIBE

This module formalizes the quantum gate constructions, reversible arithmetic circuits,
quantum absolute value circuit, `QEncrypt` and `QDecrypt` circuits, and quantum resource
estimation from Section 2.1 (`main.tex:136–211`) and Section 4 (`main.tex:450–545`) of
Gao–Yang–Zhang–Liu (`arXiv:2109.15049`), using `Cslib.Quantum.Circuit` and
`Cslib.Quantum.Qubits` from `CslibFrontier.Computability.Circuit.Quantum`.

## Main definitions

* `Papers.arxiv_2109_15049.bitsToNat`, `Papers.arxiv_2109_15049.natToBits`:
  LSB-first `L`-bit binary register encodings.
* `Papers.arxiv_2109_15049.multiControlledNotCircuit`: `l`-controlled NOT decomposed into
  `2 * l - 3` Toffoli gates (`main.tex:151`).
* `Papers.arxiv_2109_15049.controlledCopyConstCircuit`,
  `Papers.arxiv_2109_15049.xorRegisterCircuit`: controlled constant copy and bitwise XOR
  CNOT circuits (`main.tex:151`).
* `Papers.arxiv_2109_15049.qAbsGate`: reversible `(L + 1)`-qubit quantum absolute value gate
  preserving the sign MSB (`main.tex:469–487`).
* `Papers.arxiv_2109_15049.qEncrypt1Circuit`, `Papers.arxiv_2109_15049.qDecrypt1Circuit`:
  1-qubit `QEncrypt` (Steps 1–3) and `QDecrypt` (Steps 1–10) circuits (`main.tex:456–501`).
* `Papers.arxiv_2109_15049.ResourceCount`, `Papers.arxiv_2109_15049.qEncryptResources`,
  `Papers.arxiv_2109_15049.qDecryptResources`: Clifford+T and qubit resource accounting
  (`main.tex:512–545`, Table 1).

## Main results

* `Papers.arxiv_2109_15049.qAbsPerm_nonneg`, `Papers.arxiv_2109_15049.qAbsPerm_neg`,
  `Papers.arxiv_2109_15049.qAbsPerm_msb`: exact signed-magnitude behavior and sign-bit
  preservation (`|g_{L+1}⟩ = |g'_{L+1}⟩`, `main.tex:479–483`).
* `Papers.arxiv_2109_15049.qEncrypt1Circuit_eval_ket`,
  `Papers.arxiv_2109_15049.qDecrypt1Circuit_eval_ket`: exact unentangled unitary behavior of
  the `QEncrypt` and `QDecrypt` circuits on basis states and superpositions.
* `Papers.arxiv_2109_15049.qEncryptResources_eq`,
  `Papers.arxiv_2109_15049.qDecryptResources_eq`: closed-form Table 1 resource formulas and
  linearity in the plaintext qubit count `n`.
* `Papers.arxiv_2109_15049.sub_overflow_msb_counterexample`,
  `Papers.arxiv_2109_15049.qDecrypt_cnot_coeff_ne_table`: formalization-note witnesses for
  the `2^l - (b - a)` overflow typo (`main.tex:190`) and Table 1 `QDecrypt` CNOT coefficient
  (`266 L + 63` vs `269 L + 63`, `main.tex:539`).
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Quantum
open scoped BigOperators

/-! ### Binary Register Encodings -/

/-- Interpret an `L`-bit little-endian Boolean register as a natural number in `[0, 2^L)`. -/
def bitsToNat {L : ℕ} (v : Fin L → Bool) : ℕ :=
  ∑ j : Fin L, if v j then 2 ^ j.val else 0

/-- Encode a natural number `x` into its lower `L` bits (little-endian). -/
def natToBits (L : ℕ) (x : ℕ) : Fin L → Bool :=
  fun j => x.testBit j.val

/-- Bit value of `natToBits L x`. -/
theorem natToBits_apply (L x : ℕ) (j : Fin L) : natToBits L x j = x.testBit j.val := by
  rfl

/-- `natToBits L 0` is the all-false bitstring. -/
@[simp]
theorem natToBits_zero (L : ℕ) (j : Fin L) : natToBits L 0 j = false := by
  simp [natToBits]

/-- Every `L`-bit register decodes to a natural number strictly less than `2 ^ L`. -/
theorem bitsToNat_lt {L : ℕ} (v : Fin L → Bool) : bitsToNat v < 2 ^ L := by
  induction L with
  | zero =>
    simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : (∑ j : Fin k, if v j.castSucc then 2 ^ j.castSucc.val else 0) < 2 ^ k := by
      simpa [bitsToNat] using ih (fun j => v j.castSucc)
    have hlast : (if v (Fin.last k) then 2 ^ (Fin.last k).val else 0) ≤ 2 ^ k := by
      split_ifs <;> simp
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- Decoding `natToBits L x` recovers `x % 2 ^ L`. -/
theorem bitsToNat_natToBits_mod (L x : ℕ) : bitsToNat (natToBits L x) = x % 2 ^ L := by
  induction L generalizing x with
  | zero =>
    simp [bitsToNat, Nat.mod_one]
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : (∑ j : Fin k, if natToBits (k + 1) x j.castSucc then
          2 ^ j.castSucc.val else 0) = x % 2 ^ k := by
      have hcongr : (∑ j : Fin k, if natToBits (k + 1) x j.castSucc then
            2 ^ j.castSucc.val else 0) = bitsToNat (natToBits k x) := by
        rw [bitsToNat]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [natToBits, Fin.val_castSucc]
        rfl
      rw [hcongr, ih x]
    rw [hprev]
    simp only [natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : x % 2 ^ (k + 1) = x % 2 ^ k + (x / 2 ^ k % 2) * 2 ^ k := by
      have hdiv := Nat.div_add_mod (x / 2 ^ k) 2
      have hdiv2 := Nat.div_add_mod x (2 ^ k)
      have h1 : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h2 : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hmul : x = 2 ^ (k + 1) * (x / 2 ^ k / 2) + (x % 2 ^ k + (x / 2 ^ k % 2) * 2 ^ k) := by
        calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := hdiv2.symm
          _ = 2 ^ k * (2 * (x / 2 ^ k / 2) + x / 2 ^ k % 2) + x % 2 ^ k := by rw [hdiv]
          _ = 2 ^ (k + 1) * (x / 2 ^ k / 2) + (x % 2 ^ k + (x / 2 ^ k % 2) * 2 ^ k) := by
              rw [hpow]; ring
      have hlt : x % 2 ^ k + (x / 2 ^ k % 2) * 2 ^ k < 2 ^ (k + 1) := by
        rw [hpow]
        have hcases : x / 2 ^ k % 2 = 0 ∨ x / 2 ^ k % 2 = 1 := by omega
        rcases hcases with h0 | h1 <;> [rw [h0]; rw [h1]] <;> omega
      conv_lhs => rw [hmul]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hcases : x / 2 ^ k % 2 = 0 ∨ x / 2 ^ k % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Roundtrip `bitsToNat (natToBits L x) = x` for `x < 2 ^ L`. -/
theorem bitsToNat_natToBits {L x : ℕ} (hx : x < 2 ^ L) : bitsToNat (natToBits L x) = x := by
  rw [bitsToNat_natToBits_mod, Nat.mod_eq_of_lt hx]

/-- Roundtrip `natToBits L (bitsToNat v) = v`. -/
theorem natToBits_bitsToNat {L : ℕ} (v : Fin L → Bool) : natToBits L (bitsToNat v) = v := by
  induction L with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ k ih =>
    funext j
    rw [bitsToNat, Fin.sum_univ_castSucc]
    set low := ∑ i : Fin k, if v i.castSucc then 2 ^ i.castSucc.val else 0
    have hlow_eq : low = bitsToNat (fun i : Fin k => v i.castSucc) := rfl
    have hlow_lt : low < 2 ^ k := by rw [hlow_eq]; exact bitsToNat_lt _
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
      cases hv : v (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not]
        rw [Nat.div_eq_of_lt hlow_lt]
        norm_num
      · simp only [↓reduceIte, decide_eq_true_eq]
        rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlow_lt]
    · simp only [natToBits, Fin.val_castSucc, Fin.val_last]
      have hbit : (low + if v (Fin.last k) then 2 ^ k else 0).testBit i.val =
          low.testBit i.val := by
        cases v (Fin.last k)
        · simp
        · simp only [↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ i.val * 2 ^ (k - i.val) := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
          have heven : 2 ∣ 2 ^ (k - i.val) := dvd_pow_self 2 (by omega)
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
          rcases heven with ⟨t, ht⟩
          rw [ht, Nat.add_mul_mod_self_left]
      rw [hbit]
      exact congrFun (ih (fun r => v r.castSucc)) i

/-- `natToBits L` and `bitsToNat` form a bijection between `Fin (2 ^ L)` and `Fin L → Bool`. -/
def bitsEquiv (L : ℕ) : (Fin L → Bool) ≃ Fin (2 ^ L) where
  toFun v := ⟨bitsToNat v, bitsToNat_lt v⟩
  invFun x := natToBits L x.val
  left_inv v := natToBits_bitsToNat v
  right_inv x := Fin.ext (bitsToNat_natToBits x.isLt)

/-- Bitwise XOR of two `L`-bit vectors. -/
def xorBits {L : ℕ} (a b : Fin L → Bool) : Fin L → Bool :=
  fun i => xor (a i) (b i)

/-- Bitwise XOR is self-inverse in the second argument. -/
@[simp]
theorem xorBits_involutive {L : ℕ} (a b : Fin L → Bool) : xorBits a (xorBits a b) = b := by
  funext i
  simp only [xorBits]
  cases a i <;> cases b i <;> rfl

/-- `xorBits a b = (fun _ => false)` iff `a = b`. -/
theorem xorBits_eq_false_iff {L : ℕ} (a b : Fin L → Bool) :
    xorBits a b = (fun _ => false) ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp [xorBits, ha, hb] at hi ⊢
  · rintro rfl
    funext i
    simp only [xorBits]
    cases a i <;> rfl

/-! ### Elementary Classical-Reversible Placed Gates -/

/-- Helper to build an embedding `Fin 1 ↪ Fin N` pointing to wire `a`. -/
def wire1 {N : ℕ} (a : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

/-- Helper to build an embedding `Fin 2 ↪ Fin N` pointing to distinct wires `(a, b)`. -/
def wire2 {N : ℕ} (a b : Fin N) (hab : a ≠ b) : Fin 2 ↪ Fin N :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Helper to build an embedding `Fin 3 ↪ Fin N` pointing to pairwise distinct wires `(a, b, c)`. -/
def wire3 {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin N :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Place a single-qubit NOT gate on wire `a`. -/
noncomputable def placedNot {N : ℕ} (a : Fin N) : PlacedGate N :=
  ⟨1, Gate.not, wire1 a⟩

/-- Place a CNOT gate with control `c` and target `t`. -/
noncomputable def placedCnot {N : ℕ} (c t : Fin N) (hct : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.cnot, wire2 c t hct⟩

/-- Place a Toffoli gate with controls `c₁, c₂` and target `t`. -/
noncomputable def placedToffoli {N : ℕ} (c₁ c₂ t : Fin N)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : PlacedGate N :=
  ⟨3, Gate.toffoli, wire3 c₁ c₂ t h12 h1t h2t⟩

/-- Evaluating `placedNot a` flips bit `a` of a computational basis state `|x⟩`. -/
theorem placedNot_eval_ket {N : ℕ} (a : Fin N) (x : Fin N → Bool) :
    (placedNot a).eval (ket x) = ket (Function.update x a (!x a)) := by
  simp only [placedNot, Gate.not, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hja : j = a
  · subst hja
    refine (splitEquiv_symm_apply_wire (wire1 j) _ _ 0).trans ?_
    rw [Function.update_self]
    rfl
  · have hnot : ¬ ∃ i : Fin 1, wire1 a i = j := by
      rintro ⟨_, rfl⟩
      exact hja rfl
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hja]
    rfl

/-- Evaluating `placedCnot c t` XORs bit `c` into bit `t` of `|x⟩`. -/
theorem placedCnot_eval_ket {N : ℕ} (c t : Fin N) (hct : c ≠ t) (x : Fin N → Bool) :
    (placedCnot c t hct).eval (ket x) = ket (Function.update x t (xor (x c) (x t))) := by
  simp only [placedCnot, Gate.cnot, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst hjt
    refine (splitEquiv_symm_apply_wire (wire2 c j hct) _ _ 1).trans ?_
    rw [Function.update_self]
    exact Bool.xor_comm _ _
  · by_cases hjc : j = c
    · subst hjc
      refine (splitEquiv_symm_apply_wire (wire2 j t hct) _ _ 0).trans ?_
      rw [Function.update_of_ne hjt]
      rfl
    · have hnot : ¬ ∃ i : Fin 2, wire2 c t hct i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hjt]
      rfl

/-- Evaluating `placedToffoli c₁ c₂ t` XORs `x c₁ && x c₂` into bit `t` of `|x⟩`. -/
theorem placedToffoli_eval_ket {N : ℕ} (c₁ c₂ t : Fin N)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin N → Bool) :
    (placedToffoli c₁ c₂ t h12 h1t h2t).eval (ket x) =
      ket (Function.update x t (xor (x c₁ && x c₂) (x t))) := by
  simp only [placedToffoli, Gate.toffoli, Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst hjt
    refine (splitEquiv_symm_apply_wire (wire3 c₁ c₂ j h12 h1t h2t) _ _ 2).trans ?_
    rw [Function.update_self]
    exact Bool.xor_comm _ _
  · by_cases hj1 : j = c₁
    · subst hj1
      refine (splitEquiv_symm_apply_wire (wire3 j c₂ t h12 h1t h2t) _ _ 0).trans ?_
      rw [Function.update_of_ne hjt]
      rfl
    · by_cases hj2 : j = c₂
      · subst hj2
        refine (splitEquiv_symm_apply_wire (wire3 c₁ j t h12 h1t h2t) _ _ 1).trans ?_
        rw [Function.update_of_ne hjt]
        rfl
      · have hnot : ¬ ∃ i : Fin 3, wire3 c₁ c₂ t h12 h1t h2t i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj1 hi.symm
          · exact hj2 hi.symm
          · exact hjt hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, Function.update_of_ne hjt]
        rfl

/-- 0-controlled CNOT gate (`main.tex:136`, Fig. 2c): NOT on control, CNOT, NOT on control. -/
noncomputable def zeroControlledCnotCircuit {N : ℕ} (c t : Fin N) (hct : c ≠ t) : Circuit N :=
  [placedNot c, placedCnot c t hct, placedNot c]

/-- `zeroControlledCnotCircuit` flips target `t` iff control `c` is `false`. -/
theorem zeroControlledCnotCircuit_eval_ket {N : ℕ} (c t : Fin N) (hct : c ≠ t) (x : Fin N → Bool) :
    Circuit.eval (zeroControlledCnotCircuit c t hct) (ket x) =
      ket (Function.update x t (xor (!x c) (x t))) := by
  simp only [zeroControlledCnotCircuit, Circuit.eval_cons, Circuit.eval_nil,
    placedNot_eval_ket, placedCnot_eval_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst hjt
    simp [Function.update, hct.symm]
  · by_cases hjc : j = c
    · subst hjc
      simp [Function.update, hjt]
    · simp [Function.update, hjt, hjc]

/-! ### `l`-Controlled NOT and Controlled Constant Copying (`main.tex:151–165`) -/

/-- Forward Toffoli ladder for `l`-controlled NOT on `l` controls (`0..l-1`), `l - 2` ancillas
(`l..2l-3`), and 1 target (`2l-2`), for `l ≥ 2`. -/
noncomputable def mcxForwardLadder (l : ℕ) (hl : 2 ≤ l) : Circuit (2 * l - 1) :=
  (List.finRange (l - 2)).map fun k =>
    let c1 : Fin (2 * l - 1) :=
      if k.val = 0 then ⟨0, by omega⟩ else ⟨l + k.val - 1, by omega⟩
    let c2 : Fin (2 * l - 1) := ⟨k.val + 1, by omega⟩
    let dst : Fin (2 * l - 1) := ⟨l + k.val, by omega⟩
    placedToffoli c1 c2 dst
      (by
        intro h
        dsimp only [c1, c2] at h
        split_ifs at h
        · simp at h
        · simp at h; omega)
      (by
        intro h
        dsimp only [c1, dst] at h
        split_ifs at h <;> (simp at h; omega))
      (by intro h; simp only [c2, dst] at h; simp at h; omega)

/-- The `l`-controlled NOT circuit decomposed into exactly `2 * l - 3` Toffoli gates
(`main.tex:151`, `main.tex:513`), using `l - 2` clean ancillas. -/
noncomputable def multiControlledNotCircuit (l : ℕ) (hl : 2 ≤ l) : Circuit (2 * l - 1) :=
  let fwd := mcxForwardLadder l hl
  let mid : PlacedGate (2 * l - 1) :=
    if h2 : l = 2 then
      placedToffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; simp at h) (by intro h; simp at h) (by intro h; simp at h)
    else
      placedToffoli ⟨2 * l - 3, by omega⟩ ⟨l - 1, by omega⟩ ⟨2 * l - 2, by omega⟩
        (by intro h; simp at h; omega)
        (by intro h; simp at h; omega)
        (by intro h; simp at h; omega)
  fwd ++ [mid] ++ fwd.reverse

/-- The `l`-controlled NOT circuit uses exactly `2 * l - 3` Toffoli gates (`main.tex:151`). -/
theorem multiControlledNotCircuit_length (l : ℕ) (hl : 2 ≤ l) :
    (multiControlledNotCircuit l hl).length = 2 * l - 3 := by
  simp only [multiControlledNotCircuit, mcxForwardLadder, List.length_append, List.length_reverse,
    List.length_map, List.length_finRange, List.length_singleton]
  omega

/-- Helper state after running `k` steps of `mcxForwardLadder l hl` on clean ancillas. -/
private def mcxLadderState (l : ℕ) (x : Fin (2 * l - 1) → Bool) (k : ℕ) :
    Fin (2 * l - 1) → Bool :=
  fun w =>
    if l ≤ w.val ∧ w.val < l + k then
      decide (∀ i : Fin (2 * l - 1), i.val ≤ w.val - l + 1 → x i = true)
    else x w

private theorem mcxLadderState_zero (l : ℕ) (x : Fin (2 * l - 1) → Bool) :
    mcxLadderState l x 0 = x := by
  funext w
  simp [mcxLadderState]

private theorem decide_forall_le_succ {N : ℕ} (x : Fin N → Bool) (k : ℕ) (hk : k + 1 < N) :
    (decide (∀ i : Fin N, i.val ≤ k → x i = true) && x ⟨k + 1, hk⟩) =
      decide (∀ i : Fin N, i.val ≤ k + 1 → x i = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_eq_of_le hi with hlt | heq
    · exact h1 i (Nat.lt_succ_iff.mp hlt)
    · have : i = ⟨k + 1, hk⟩ := Fin.ext heq
      subst this; exact h2
  · intro h
    refine ⟨fun i hi => h i (Nat.le_succ_of_le hi), h ⟨k + 1, hk⟩ le_rfl⟩

private theorem mcxForwardLadder_take_eval_ket (l : ℕ) (hl : 2 ≤ l) (x : Fin (2 * l - 1) → Bool)
    (hanc : ∀ k : Fin (l - 2), x ⟨l + k.val, by omega⟩ = false) :
    ∀ (k : ℕ) (_hk : k ≤ l - 2),
      Circuit.eval (((List.finRange (l - 2)).take k).map fun j =>
          let c1 : Fin (2 * l - 1) :=
            if j.val = 0 then ⟨0, by omega⟩ else ⟨l + j.val - 1, by omega⟩
          let c2 : Fin (2 * l - 1) := ⟨j.val + 1, by omega⟩
          let dst : Fin (2 * l - 1) := ⟨l + j.val, by omega⟩
          placedToffoli c1 c2 dst
            (by dsimp only [c1, c2]; intro h; split_ifs at h <;> simp at h; omega)
            (by dsimp only [c1, dst]; intro h; split_ifs at h <;> (simp at h; omega))
            (by dsimp only [c2, dst]; intro h; simp at h; omega))
        (ket x) = ket (mcxLadderState l x k)
  | 0, _ => by simp [mcxLadderState_zero]
  | k + 1, hk => by
    have hk_lt : k < l - 2 := Nat.lt_of_succ_le hk
    have htake : (List.finRange (l - 2)).take (k + 1) =
        (List.finRange (l - 2)).take k ++ [⟨k, hk_lt⟩] := by
      have hlen : k < (List.finRange (l - 2)).length := by simp [hk_lt]
      rw [List.take_succ_eq_append_getElem hlen]
      simp [List.getElem_finRange]
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append]
    rw [mcxForwardLadder_take_eval_ket l hl x hanc k (Nat.le_of_lt hk_lt)]
    simp only [Circuit.eval_cons, Circuit.eval_nil, placedToffoli_eval_ket]
    congr 1
    let c1 : Fin (2 * l - 1) := if k = 0 then ⟨0, by omega⟩ else ⟨l + k - 1, by omega⟩
    let c2 : Fin (2 * l - 1) := ⟨k + 1, by omega⟩
    let dst : Fin (2 * l - 1) := ⟨l + k, by omega⟩
    have hc1 : mcxLadderState l x k c1 =
        decide (∀ i : Fin (2 * l - 1), i.val ≤ k → x i = true) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hnot : ¬ (l ≤ 0 ∧ 0 < l + 0) := by omega
        simp only [c1, ↓reduceIte, mcxLadderState, hnot]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro h i hi
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hi)
          rw [hi0]; exact h
        · intro h; exact h ⟨0, by omega⟩ le_rfl
      · have hin : l ≤ l + k - 1 ∧ l + k - 1 < l + k := by omega
        have hsub : (l + k - 1) - l + 1 = k := by omega
        simp only [c1, hk0, ↓reduceIte, mcxLadderState, hin, and_self, ↓reduceIte, hsub]
    have hc2 : mcxLadderState l x k c2 = x ⟨k + 1, by omega⟩ := by
      have hnot : ¬ (l ≤ k + 1 ∧ k + 1 < l + k) := by omega
      simp [c2, mcxLadderState, hnot]
    have hdst : mcxLadderState l x k dst = false := by
      have hnot : ¬ (l ≤ l + k ∧ l + k < l + k) := by omega
      simpa [dst, mcxLadderState, hnot] using hanc ⟨k, hk_lt⟩
    funext w
    by_cases hw : w = dst
    · subst hw
      have hin : l ≤ l + k ∧ l + k < l + (k + 1) := by omega
      change Function.update (mcxLadderState l x k) dst
          (xor (mcxLadderState l x k c1 && mcxLadderState l x k c2)
            (mcxLadderState l x k dst)) dst =
        mcxLadderState l x (k + 1) dst
      rw [Function.update_self, hc1, hc2, hdst, Bool.xor_false,
        decide_forall_le_succ x k (by omega)]
      simp [mcxLadderState, dst, hin]
    · have hne_val : w.val ≠ l + k := fun h => hw (Fin.ext h)
      rw [Function.update_of_ne hw]
      by_cases hwin : l ≤ w.val ∧ w.val < l + k
      · have hwin' : l ≤ w.val ∧ w.val < l + (k + 1) := ⟨hwin.1, Nat.lt_succ_of_lt hwin.2⟩
        simp [mcxLadderState, hwin, hwin']
      · have hwin' : ¬ (l ≤ w.val ∧ w.val < l + (k + 1)) := by omega
        simp [mcxLadderState, hwin, hwin']

private theorem circuit_eval_reverse_cancel_of_toffoli {N : ℕ} :
    ∀ (C : Circuit N)
      (_hC : ∀ g ∈ C, ∃ c1 c2 t h12 h1t h2t, g = placedToffoli c1 c2 t h12 h1t h2t)
      (x : Fin N → Bool),
      Circuit.eval C.reverse (Circuit.eval C (ket x)) = ket x
  | [], _, x => by simp
  | g :: C', hC, x => by
    obtain ⟨c1, c2, t, h12, h1t, h2t, rfl⟩ := hC g (List.mem_cons_self)
    have hC' : ∀ g' ∈ C', ∃ c1 c2 t h12 h1t h2t, g' = placedToffoli c1 c2 t h12 h1t h2t :=
      fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    rw [List.reverse_cons, Circuit.eval_cons, Circuit.eval_append, placedToffoli_eval_ket]
    rw [circuit_eval_reverse_cancel_of_toffoli C' hC']
    simp only [Circuit.eval_cons, Circuit.eval_nil, placedToffoli_eval_ket]
    congr 1
    funext j
    by_cases hjt : j = t
    · subst hjt
      simp only [Function.update_self, Function.update_of_ne h1t, Function.update_of_ne h2t]
      cases x c1 && x c2 <;> cases x j <;> rfl
    · simp [Function.update_of_ne hjt]

/-- **Correctness of `multiControlledNotCircuit` (`main.tex:151`)**: given `l ≥ 2` controls on
wires `0..l-1`, `l - 2` clean ancillas (`false`) on wires `l..2l-3`, and target on wire `2l-2`,
the `2 * l - 3`-Toffoli circuit flips the target bit iff all `l` control bits are `true`,
leaving all controls and ancillas restored. -/
theorem multiControlledNotCircuit_eval_ket (l : ℕ) (hl : 2 ≤ l) (x : Fin (2 * l - 1) → Bool)
    (hanc : ∀ k : Fin (l - 2), x ⟨l + k.val, by omega⟩ = false) :
    Circuit.eval (multiControlledNotCircuit l hl) (ket x) =
      ket (Function.update x ⟨2 * l - 2, by omega⟩
        (xor (decide (∀ i : Fin l, x ⟨i.val, by omega⟩ = true))
          (x ⟨2 * l - 2, by omega⟩))) := by
  let tgt : Fin (2 * l - 1) := ⟨2 * l - 2, by omega⟩
  let ctrlAll : Bool := decide (∀ i : Fin l, x ⟨i.val, by omega⟩ = true)
  let x' : Fin (2 * l - 1) → Bool := Function.update x tgt (xor ctrlAll (x tgt))
  have hanc' : ∀ k : Fin (l - 2), x' ⟨l + k.val, by omega⟩ = false := by
    intro k
    have hne : (⟨l + k.val, by omega⟩ : Fin (2 * l - 1)) ≠ tgt := by
      intro h; have := congrArg Fin.val h; dsimp [tgt] at this; omega
    simpa [x', Function.update_of_ne hne] using hanc k
  have hfwd_gates : ∀ g ∈ mcxForwardLadder l hl,
      ∃ c1 c2 t h12 h1t h2t, g = placedToffoli c1 c2 t h12 h1t h2t := by
    intro g hg
    simp only [mcxForwardLadder, List.mem_map] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact ⟨_, _, _, _, _, _, rfl⟩
  have hfwd_eq : ∀ y : Fin (2 * l - 1) → Bool,
      (∀ k : Fin (l - 2), y ⟨l + k.val, by omega⟩ = false) →
      Circuit.eval (mcxForwardLadder l hl) (ket y) = ket (mcxLadderState l y (l - 2)) := by
    intro y hy
    have htake := mcxForwardLadder_take_eval_ket l hl y hy (l - 2) le_rfl
    have hlen : (List.finRange (l - 2)).length ≤ l - 2 := by simp
    rwa [List.take_of_length_le hlen] at htake
  have hladder_upd : mcxLadderState l x' (l - 2) =
      Function.update (mcxLadderState l x (l - 2)) tgt
        (xor ctrlAll (mcxLadderState l x (l - 2) tgt)) := by
    have htgt_not : ¬ (l ≤ tgt.val ∧ tgt.val < l + (l - 2)) := by
      dsimp [tgt]; omega
    funext w
    by_cases hw : w = tgt
    · subst hw
      simp [mcxLadderState, htgt_not, x']
    · have hne_lt : ∀ i : Fin (2 * l - 1), i.val ≤ w.val - l + 1 →
          (l ≤ w.val ∧ w.val < l + (l - 2)) → i ≠ tgt := by
        intro i hi hwin hEq
        subst hEq
        dsimp [tgt] at hi
        omega
      rw [Function.update_of_ne hw]
      by_cases hwin : l ≤ w.val ∧ w.val < l + (l - 2)
      · simp only [mcxLadderState, hwin, and_self, ↓reduceIte]
        congr 1; apply propext; constructor <;> intro h i hi
        · have hne := hne_lt i hi hwin
          have hi' := h i hi
          simpa [x', Function.update_of_ne hne] using hi'
        · have hne := hne_lt i hi hwin
          simpa [x', Function.update_of_ne hne] using h i hi
      · simp [mcxLadderState, hwin, x', Function.update_of_ne hw]
  have hmid_eval :
      let mid : PlacedGate (2 * l - 1) :=
        if h2 : l = 2 then
          placedToffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by intro h; simp at h) (by intro h; simp at h) (by intro h; simp at h)
        else
          placedToffoli ⟨2 * l - 3, by omega⟩ ⟨l - 1, by omega⟩ ⟨2 * l - 2, by omega⟩
            (by intro h; simp at h; omega)
            (by intro h; simp at h; omega)
            (by intro h; simp at h; omega)
      mid.eval (ket (mcxLadderState l x (l - 2))) = ket (mcxLadderState l x' (l - 2)) := by
    intro mid
    rw [hladder_upd]
    by_cases h2 : l = 2
    · subst h2
      dsimp [mid]
      rw [placedToffoli_eval_ket]
      congr 1
      have h0 : mcxLadderState 2 x 0 0 = x 0 := by simp [mcxLadderState_zero]
      have h1 : mcxLadderState 2 x 0 1 = x 1 := by simp [mcxLadderState_zero]
      have h2eq : (2 : Fin (2 * 2 - 1)) = tgt := rfl
      rw [h0, h1, h2eq]
      congr 1
      dsimp [ctrlAll]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨ha, hb⟩ i
        fin_cases i
        · exact ha
        · exact hb
      · intro h
        exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩
    · dsimp [mid]
      simp only [h2, ↓reduceDIte, placedToffoli_eval_ket]
      congr 1
      have hin1 : l ≤ 2 * l - 3 ∧ 2 * l - 3 < l + (l - 2) := by omega
      have hsub1 : 2 * l - 3 - l + 1 = l - 2 := by omega
      have hc1 : mcxLadderState l x (l - 2) ⟨2 * l - 3, by omega⟩ =
          decide (∀ i : Fin (2 * l - 1), i.val ≤ l - 2 → x i = true) := by
        simp [mcxLadderState, hin1, hsub1]
      have hin2 : ¬ (l ≤ l - 1 ∧ l - 1 < l + (l - 2)) := by omega
      have hc2 : mcxLadderState l x (l - 2) ⟨l - 1, by omega⟩ = x ⟨l - 1, by omega⟩ := by
        simp [mcxLadderState, hin2]
      have hteq : (⟨2 * l - 2, by omega⟩ : Fin (2 * l - 1)) = tgt := rfl
      rw [hc1, hc2, hteq]
      congr 1
      dsimp [ctrlAll]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨ha, hb⟩ i
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt i.isLt) with hlt | heq
        · exact ha ⟨i.val, by omega⟩ (by dsimp; omega)
        · have hidx : (⟨i.val, by omega⟩ : Fin (2 * l - 1)) = ⟨l - 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          simpa [hidx] using hb
      · intro h
        refine ⟨fun i hi => ?_, h ⟨l - 1, by omega⟩⟩
        have hilt : i.val < l := by omega
        exact h ⟨i.val, hilt⟩
  simp only [multiControlledNotCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [hfwd_eq x hanc]
  rw [hmid_eval]
  rw [← hfwd_eq x' hanc']
  exact circuit_eval_reverse_cancel_of_toffoli (mcxForwardLadder l hl) hfwd_gates x'

/-- Controlled copying of a classical `L`-bit constant `d` (`main.tex:151`, Fig. 5):
on `1 + L` qubits (wire `0` = control, wires `1..L` = target), applies `CNOT(0, 1 + j)` for each
bit `j` with `d.testBit j = true`. -/
noncomputable def controlledCopyConstCircuit (L d : ℕ) : Circuit (1 + L) :=
  ((List.finRange L).filter (fun j => d.testBit j.val)).map fun j =>
    placedCnot ⟨0, by omega⟩ ⟨1 + j.val, by omega⟩ (by intro h; simp at h)

/-- Helper: applying a list of distinct-target CNOTs controlled on wire `0` XORs wire `0` into
exactly the listed target wires. -/
private theorem eval_cnot_list_ket {L : ℕ} (js : List (Fin L)) (hnd : js.Nodup)
    (x : Fin (1 + L) → Bool) :
    Circuit.eval (js.map fun j =>
        placedCnot ⟨0, by omega⟩ ⟨1 + j.val, by omega⟩ (by intro h; simp at h)) (ket x) =
      ket (fun w =>
        if h0 : w.val = 0 then x w
        else if ⟨w.val - 1, by omega⟩ ∈ js then xor (x ⟨0, by omega⟩) (x w) else x w) := by
  induction js generalizing x with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, List.not_mem_nil, ↓reduceIte]
    congr 1
    funext w
    split_ifs <;> rfl
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Circuit.eval_cons, placedCnot_eval_ket]
    rw [ih hnd.2]
    congr 1
    funext w
    by_cases hw0 : w.val = 0
    · have hne : w ≠ ⟨1 + a.val, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      simp [hw0, Function.update, hne]
    · simp only [hw0, ↓reduceDIte, List.mem_cons]
      have h0_ne : (⟨0, by omega⟩ : Fin (1 + L)) ≠ ⟨1 + a.val, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      by_cases hwa : (⟨w.val - 1, by omega⟩ : Fin L) = a
      · have hwa_val : w.val - 1 = a.val := congrArg Fin.val hwa
        have hweq : w = ⟨1 + a.val, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hwa, true_or, ↓reduceIte, hnd.1]
        rw [hweq, Function.update_self]
      · have hwne : w ≠ ⟨1 + a.val, by omega⟩ := by
          intro h
          apply hwa
          have hv := congrArg Fin.val h
          dsimp at hv
          exact Fin.ext (by dsimp; omega)
        simp [hwa, Function.update_of_ne hwne]

/-- Exact action of `controlledCopyConstCircuit L d` on `|k⟩ |y⟩`: XORs `d * k` into `y`. -/
theorem controlledCopyConstCircuit_eval_ket (L d : ℕ) (x : Fin (1 + L) → Bool) :
    Circuit.eval (controlledCopyConstCircuit L d) (ket x) =
      ket (fun w =>
        if h0 : w.val = 0 then x w
        else if d.testBit (w.val - 1) then xor (x ⟨0, by omega⟩) (x w) else x w) := by
  rw [controlledCopyConstCircuit]
  have hnd : ((List.finRange L).filter (fun j => d.testBit j.val)).Nodup :=
    (List.nodup_finRange L).filter _
  rw [eval_cnot_list_ket _ hnd x]
  congr 1
  funext w
  by_cases hw0 : w.val = 0
  · simp [hw0]
  · simp [hw0, List.mem_filter, List.mem_finRange]

/-- On `|k⟩ |0^L⟩`, `controlledCopyConstCircuit L d` outputs `|k⟩ |(if k then d else 0) mod 2^L⟩`
(`main.tex:151`). -/
theorem controlledCopyConstCircuit_eval_zero (L d : ℕ) (k : Bool) :
    Circuit.eval (controlledCopyConstCircuit L d)
      (ket (fun w : Fin (1 + L) => if w.val = 0 then k else false)) =
      ket (fun w : Fin (1 + L) =>
        if h0 : w.val = 0 then k
        else natToBits L (if k then d else 0) ⟨w.val - 1, by omega⟩) := by
  rw [controlledCopyConstCircuit_eval_ket]
  congr 1
  funext w
  by_cases hw0 : w.val = 0
  · simp [hw0]
  · simp only [hw0, ↓reduceDIte, ↓reduceIte, natToBits]
    cases k <;> by_cases hb : d.testBit (w.val - 1) <;> simp [hb]

/-- The number of CNOT gates in `controlledCopyConstCircuit L d` is at most `L`. -/
theorem controlledCopyConstCircuit_length_le (L d : ℕ) :
    (controlledCopyConstCircuit L d).length ≤ L := by
  simp only [controlledCopyConstCircuit, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Bitwise XOR circuit of two `L`-bit registers (`main.tex:151`, Fig. 4b): `L` parallel CNOTs. -/
noncomputable def xorRegisterCircuit (L : ℕ) : Circuit (2 * L) :=
  (List.finRange L).map fun j =>
    placedCnot ⟨j.val, by omega⟩ ⟨L + j.val, by omega⟩
      (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := j.isLt; omega)

/-- `xorRegisterCircuit L` uses exactly `L` CNOT gates (`main.tex:151`). -/
theorem xorRegisterCircuit_length (L : ℕ) : (xorRegisterCircuit L).length = L := by
  simp [xorRegisterCircuit]

/-- Evaluating `xorRegisterCircuit L` XORs its first `L` wires into its second `L` wires. -/
theorem xorRegisterCircuit_eval_ket (L : ℕ) (v : Fin (2 * L) → Bool) :
    Circuit.eval (xorRegisterCircuit L) (ket v) =
      ket (fun w =>
        if h : w.val < L then v w else xor (v ⟨w.val - L, by omega⟩) (v w)) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ L) (u : Fin (2 * L) → Bool),
      Circuit.eval (((List.finRange L).take k).map fun j =>
          placedCnot ⟨j.val, by omega⟩ ⟨L + j.val, by omega⟩
            (by intro h; have hv := congrArg Fin.val h; dsimp at hv; have := j.isLt; omega))
          (ket u) =
        ket (fun w =>
          if h : L ≤ w.val ∧ w.val < L + k then xor (u ⟨w.val - L, by omega⟩) (u w) else u w) := by
    intro k hk
    induction k with
    | zero =>
      intro u
      simp only [List.take_zero, List.map_nil, Circuit.eval_nil]
      congr 1; funext w
      simp
    | succ k ih =>
      intro u
      have htake : (List.finRange L).take (k + 1) =
          (List.finRange L).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [htake, List.map_append, Circuit.eval_append, ih (by omega), List.map_singleton,
        Circuit.eval_cons, Circuit.eval_nil, placedCnot_eval_ket]
      congr 1
      funext w
      by_cases hwk : w = ⟨L + k, by omega⟩
      · subst hwk
        have hnot1 : ¬ (L ≤ k ∧ k < L + k) := by omega
        have hlt : L ≤ L + k ∧ L + k < L + (k + 1) := by omega
        rw [Function.update_self]
        simp only [hnot1, hlt, lt_self_iff_false, and_false, ↓reduceDIte]
        congr 2
        apply Fin.ext; dsimp; omega
      · rw [Function.update_of_ne hwk]
        have hne_val : w.val ≠ L + k := fun h => hwk (Fin.ext h)
        by_cases h1 : L ≤ w.val ∧ w.val < L + k
        · have h2 : L ≤ w.val ∧ w.val < L + (k + 1) := by omega
          simp [h1, h2]
        · have h2 : ¬ (L ≤ w.val ∧ w.val < L + (k + 1)) := by omega
          simp [h1, h2]
  have hfull := hgen L le_rfl v
  rw [List.take_of_length_le (by simp)] at hfull
  rw [xorRegisterCircuit, hfull]
  congr 1
  funext w
  by_cases hw : w.val < L
  · have hnot : ¬ (L ≤ w.val ∧ w.val < L + L) := by omega
    simp [hw, hnot]
  · have hyes : L ≤ w.val ∧ w.val < L + L := by omega
    simp [hw, hyes]

/-! ### Reversible Arithmetic and Quantum Absolute Value Gates (`main.tex:166–211`, `469–487`) -/

/-- Two-register `(L + L)`-qubit permutation for modular addition `|a, b⟩ ↦ |a, (a + b) mod q⟩`
when `a, b < q` and `q ≤ 2 ^ L` (`main.tex:196`), acting as the identity otherwise. -/
def addModQPerm (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) : Equiv.Perm (Fin (L + L) → Bool) :=
  let fstVal (v : Fin (L + L) → Bool) : ℕ :=
    bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩)
  let sndVal (v : Fin (L + L) → Bool) : ℕ :=
    bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩)
  let fromPair (a b : ℕ) : Fin (L + L) → Bool :=
    fun w => if h : w.val < L then natToBits L a ⟨w.val, h⟩
      else natToBits L b ⟨w.val - L, by omega⟩
  have hfst : ∀ a b, a < 2 ^ L → fstVal (fromPair a b) = a := fun a b ha => by
    have hfun : (fun i : Fin L => fromPair a b ⟨i.val, by omega⟩) = natToBits L a := by
      funext i
      simp [fromPair, i.isLt]
    rw [show fstVal (fromPair a b) = bitsToNat (fun i : Fin L => fromPair a b ⟨i.val, by omega⟩)
      from rfl, hfun, bitsToNat_natToBits ha]
  have hsnd : ∀ a b, b < 2 ^ L → sndVal (fromPair a b) = b := fun a b hb => by
    have hfun : (fun i : Fin L => fromPair a b ⟨L + i.val, by omega⟩) = natToBits L b := by
      funext i
      have hnot : ¬ (L + i.val < L) := by omega
      simp [fromPair, hnot]
    rw [show sndVal (fromPair a b) = bitsToNat (fun i : Fin L => fromPair a b ⟨L + i.val, by omega⟩)
      from rfl, hfun, bitsToNat_natToBits hb]
  have hreconst : ∀ v, fromPair (fstVal v) (sndVal v) = v := fun v => by
    funext w
    by_cases hw : w.val < L
    · simp only [fromPair, hw, ↓reduceDIte]
      have := congrFun (natToBits_bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩)) ⟨w.val, hw⟩
      simpa [fstVal] using this
    · simp only [fromPair, hw, ↓reduceDIte]
      have := congrFun (natToBits_bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩))
        ⟨w.val - L, by omega⟩
      have hidx : (⟨L + (w.val - L), by omega⟩ : Fin (L + L)) = w := by
        apply Fin.ext; dsimp; omega
      simpa [sndVal, hidx] using this
  { toFun := fun v =>
      if fstVal v < q ∧ sndVal v < q then fromPair (fstVal v) ((fstVal v + sndVal v) % q) else v
    invFun := fun v =>
      if fstVal v < q ∧ sndVal v < q then fromPair (fstVal v) ((sndVal v + q - fstVal v) % q)
      else v
    left_inv := by
      intro v
      dsimp only
      by_cases hlt : fstVal v < q ∧ sndVal v < q
      · simp only [hlt, and_self, ↓reduceIte]
        have ha : fstVal v < 2 ^ L := lt_of_lt_of_le hlt.1 hqL
        have hmod : (fstVal v + sndVal v) % q < q := Nat.mod_lt _ hq
        have hmodL : (fstVal v + sndVal v) % q < 2 ^ L := lt_of_lt_of_le hmod hqL
        rw [hfst _ _ ha, hsnd _ _ hmodL]
        simp only [hlt.1, hmod, and_self, ↓reduceIte]
        have hback : ((fstVal v + sndVal v) % q + q - fstVal v) % q = sndVal v := by
          by_cases hsum : fstVal v + sndVal v < q
          · rw [Nat.mod_eq_of_lt hsum]
            have h1 : fstVal v + sndVal v + q - fstVal v = sndVal v + q := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt.2]
          · have hlt2 : fstVal v + sndVal v - q < q := by omega
            have hmod' : (fstVal v + sndVal v) % q = fstVal v + sndVal v - q := by
              have heq : fstVal v + sndVal v = (fstVal v + sndVal v - q) + q := by omega
              conv_lhs => rw [heq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod']
            have h1 : fstVal v + sndVal v - q + q - fstVal v = sndVal v := by omega
            rw [h1, Nat.mod_eq_of_lt hlt.2]
        rw [hback, hreconst]
      · simp [hlt]
    right_inv := by
      intro v
      dsimp only
      by_cases hlt : fstVal v < q ∧ sndVal v < q
      · simp only [hlt, and_self, ↓reduceIte]
        have ha : fstVal v < 2 ^ L := lt_of_lt_of_le hlt.1 hqL
        have hmod : (sndVal v + q - fstVal v) % q < q := Nat.mod_lt _ hq
        have hmodL : (sndVal v + q - fstVal v) % q < 2 ^ L := lt_of_lt_of_le hmod hqL
        rw [hfst _ _ ha, hsnd _ _ hmodL]
        simp only [hlt.1, hmod, and_self, ↓reduceIte]
        have hfwd : (fstVal v + (sndVal v + q - fstVal v) % q) % q = sndVal v := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hadd : fstVal v + (sndVal v + q - fstVal v) = sndVal v + q := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt.2]
        rw [hfwd, hreconst]
      · simp [hlt] }

/-- Quantum modular addition gate `|a, b⟩ ↦ |a, (a + b) mod q⟩` (`main.tex:196`). -/
noncomputable def addModQGate (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) : Gate (L + L) :=
  Gate.ofPerm (addModQPerm L q hq hqL)

/-- Unfolding lemma for `addModQGate`. -/
theorem addModQGate_eq (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) :
    addModQGate L q hq hqL = Gate.ofPerm (addModQPerm L q hq hqL) := by
  rfl

/-- Quantum modular subtraction gate `|a, b⟩ ↦ |a, (b - a) mod q⟩` (`main.tex:197`), exact inverse
of `addModQGate`. -/
noncomputable def subModQGate (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) : Gate (L + L) :=
  Gate.ofPerm (addModQPerm L q hq hqL).symm

/-- Unfolding lemma for `subModQGate`. -/
theorem subModQGate_eq (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) :
    subModQGate L q hq hqL = Gate.ofPerm (addModQPerm L q hq hqL).symm := by
  rfl

/-- Forward action of `addModQPerm` when both input registers decode below `q`. -/
theorem addModQPerm_apply {L q : ℕ} (hq : 0 < q) (hqL : q ≤ 2 ^ L)
    (v : Fin (L + L) → Bool) {a b : ℕ} (ha : a < q) (hb : b < q)
    (hfst : bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩) = a)
    (hsnd : bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩) = b) :
    addModQPerm L q hq hqL v =
      fun w => if h : w.val < L then natToBits L a ⟨w.val, h⟩
        else natToBits L ((a + b) % q) ⟨w.val - L, by omega⟩ := by
  simp only [addModQPerm, Equiv.coe_fn_mk, hfst, hsnd, ha, hb, and_self, ↓reduceIte]

/-- Inverse action of `addModQPerm` when both input registers decode below `q`. -/
theorem addModQPerm_symm_apply {L q : ℕ} (hq : 0 < q) (hqL : q ≤ 2 ^ L)
    (v : Fin (L + L) → Bool) {a b : ℕ} (ha : a < q) (hb : b < q)
    (hfst : bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩) = a)
    (hsnd : bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩) = b) :
    (addModQPerm L q hq hqL).symm v =
      fun w => if h : w.val < L then natToBits L a ⟨w.val, h⟩
        else natToBits L ((b + q - a) % q) ⟨w.val - L, by omega⟩ := by
  simp only [addModQPerm, Equiv.coe_fn_symm_mk, hfst, hsnd, ha, hb, and_self, ↓reduceIte]

/-- Reversible `(L + 1)`-bit signed-magnitude absolute value permutation (`main.tex:469–487`):
controlled on the MSB (`wire L`), bitwise-negates the lower `L` bits and adds `1 mod 2 ^ L`.
This is an involution (`|g_{L+1}⟩ = |g'_{L+1}⟩`) implementing both Step 3 and Step 5 of
`QDecrypt`. -/
def qAbsFun (L : ℕ) (v : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  if v (Fin.last L) then
    let low := bitsToNat (fun i : Fin L => v i.castSucc)
    let negLow := (2 ^ L - low) % 2 ^ L
    Fin.snoc (natToBits L negLow) true
  else
    v

/-- `qAbsFun` is an involution (so Step 5 is literally the inverse of Step 3, `main.tex:334`). -/
theorem qAbsFun_involutive (L : ℕ) : Function.Involutive (qAbsFun L) := by
  intro v
  unfold qAbsFun
  by_cases hmsb : v (Fin.last L) = true
  · simp only [hmsb, ↓reduceIte, Fin.snoc_last]
    set low := bitsToNat (fun i : Fin L => v i.castSucc) with hlow_def
    have hlow_lt : low < 2 ^ L := bitsToNat_lt _
    have hlow_sub : bitsToNat (fun i : Fin L =>
        Fin.snoc (α := fun _ => Bool) (natToBits L ((2 ^ L - low) % 2 ^ L)) true i.castSucc) =
        (2 ^ L - low) % 2 ^ L := by
      have hfun : (fun i : Fin L =>
          Fin.snoc (α := fun _ => Bool) (natToBits L ((2 ^ L - low) % 2 ^ L)) true i.castSucc) =
          natToBits L ((2 ^ L - low) % 2 ^ L) := by
        funext i
        exact Fin.snoc_castSucc _ _ i
      rw [hfun, bitsToNat_natToBits (Nat.mod_lt _ (Nat.two_pow_pos L))]
    rw [hlow_sub]
    have hback : (2 ^ L - (2 ^ L - low) % 2 ^ L) % 2 ^ L = low := by
      by_cases h0 : low = 0
      · rw [h0]
        simp
      · have hpos : 0 < low := Nat.pos_of_ne_zero h0
        have hlt1 : 2 ^ L - low < 2 ^ L := by omega
        rw [Nat.mod_eq_of_lt hlt1]
        have hsub : 2 ^ L - (2 ^ L - low) = low := by omega
        rw [hsub, Nat.mod_eq_of_lt hlow_lt]
    rw [hback]
    funext w
    refine Fin.lastCases ?_ (fun i => ?_) w
    · simp [hmsb]
    · simp only [Fin.snoc_castSucc]
      exact congrFun (natToBits_bitsToNat (fun j : Fin L => v j.castSucc)) i
  · simp [hmsb]

/-- The reversible quantum absolute value gate on `L + 1` qubits (`main.tex:469–487`). -/
noncomputable def qAbsGate (L : ℕ) : Gate (L + 1) :=
  Gate.ofInvolutive (qAbsFun L) (qAbsFun_involutive L)

/-- The quantum absolute value circuit preserves the most significant bit:
`|g_{L+1}⟩ = |g'_{L+1}⟩` (`main.tex:483`). -/
theorem qAbsFun_msb (L : ℕ) (v : Fin (L + 1) → Bool) :
    qAbsFun L v (Fin.last L) = v (Fin.last L) := by
  unfold qAbsFun
  split_ifs with h
  · simp [h]
  · rfl

/-- When the `(L + 1)`-bit signed difference `z - h` is nonnegative (`h ≤ z < 2 ^ L`),
`qAbsFun` leaves `|z - h⟩` unchanged (`main.tex:473`). -/
theorem qAbsFun_nonneg {L z h : ℕ} (hz : z < 2 ^ L) (hge : h ≤ z) :
    qAbsFun L (natToBits (L + 1) (z - h)) = natToBits (L + 1) (z - h) := by
  unfold qAbsFun
  have hlt : z - h < 2 ^ L := by omega
  have hmsb : natToBits (L + 1) (z - h) (Fin.last L) = false := by
    simp only [natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    rw [Nat.div_eq_of_lt hlt]
    norm_num
  simp [hmsb]

/-- When `z < h < 2 ^ L`, the `(L + 1)`-bit two's-complement representation of `z - h` is
`2 ^ (L + 1) - (h - z)`, whose MSB is `1`, and `qAbsFun` maps it to `2 ^ L + (h - z)`
(`main.tex:479`), with lower `L` bits equal to `h - z = |z - h|` and MSB preserved as `1`
(`main.tex:483`). -/
theorem qAbsFun_neg {L z h : ℕ} (hz : z < h) (hh : h < 2 ^ L) :
    qAbsFun L (natToBits (L + 1) (2 ^ (L + 1) - (h - z))) =
      natToBits (L + 1) (2 ^ L + (h - z)) := by
  have hd_pos : 0 < h - z := by omega
  have hd_lt : h - z < 2 ^ L := by omega
  have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
  have hsplit : 2 ^ (L + 1) - (h - z) = 2 ^ L + (2 ^ L - (h - z)) := by omega
  have hmsb : natToBits (L + 1) (2 ^ (L + 1) - (h - z)) (Fin.last L) = true := by
    rw [hsplit]
    simp only [natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rw [Nat.add_div_left _ (Nat.two_pow_pos L),
      Nat.div_eq_of_lt (by omega : 2 ^ L - (h - z) < 2 ^ L)]
  have hlow : bitsToNat (fun i : Fin L =>
      natToBits (L + 1) (2 ^ (L + 1) - (h - z)) i.castSucc) = 2 ^ L - (h - z) := by
    have hfun : (fun i : Fin L => natToBits (L + 1) (2 ^ (L + 1) - (h - z)) i.castSucc) =
        natToBits L (2 ^ L - (h - z)) := by
      funext i
      rw [hsplit]
      simp only [natToBits, Fin.val_castSucc, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 2 ^ L = 2 ^ i.val * 2 ^ (L - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
      have heven : 2 ∣ 2 ^ (L - i.val) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨t, ht⟩
      have hstep : (2 ^ L + (2 ^ L - (h - z))) / 2 ^ i.val =
          (2 ^ L - (h - z)) / 2 ^ i.val + 2 * t := by
        rw [add_comm]
        conv_lhs => arg 1; arg 2; rw [hdiv, ht]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
      rw [hstep, Nat.add_mul_mod_self_left]
    rw [hfun, bitsToNat_natToBits (by omega)]
  unfold qAbsFun
  simp only [hmsb, ↓reduceIte, hlow]
  have hsub : (2 ^ L - (2 ^ L - (h - z))) % 2 ^ L = h - z := by
    have : 2 ^ L - (2 ^ L - (h - z)) = h - z := by omega
    rw [this, Nat.mod_eq_of_lt hd_lt]
  rw [hsub]
  funext w
  refine Fin.lastCases ?_ (fun i => ?_) w
  · simp only [Fin.snoc_last, natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq,
      true_eq_decide_iff]
    rw [Nat.add_div_left _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hd_lt]
  · simp only [Fin.snoc_castSucc, natToBits, Fin.val_castSucc, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : 2 ^ L = 2 ^ i.val * 2 ^ (L - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
    have heven : 2 ∣ 2 ^ (L - i.val) := dvd_pow_self 2 (by omega)
    conv_rhs => rw [add_comm, hdiv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
    rcases heven with ⟨t, ht⟩
    rw [ht, Nat.add_mul_mod_self_left]

/-- Formalization-note counterexample to `main.tex:190`: for `0 ≤ a < b < 2 ^ l`, the value
`2 ^ l - (b - a)` has its `(l + 1)`-th bit (index `l`) equal to `false` (`0`), NOT `true` (`1`);
the true `(l + 1)`-bit modular subtraction overflow value is `2 ^ (l + 1) - (b - a)`, whose
`(l + 1)`-th bit IS `true` (`1`). -/
theorem sub_overflow_msb_counterexample {l a b : ℕ} (hab : a < b) (hb : b < 2 ^ l) :
    natToBits (l + 1) (2 ^ l - (b - a)) (Fin.last l) = false ∧
      natToBits (l + 1) (2 ^ (l + 1) - (b - a)) (Fin.last l) = true := by
  have hpow : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by ring
  constructor
  · simp only [natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    rw [Nat.div_eq_of_lt (by omega : 2 ^ l - (b - a) < 2 ^ l)]
    norm_num
  · have hsplit : 2 ^ (l + 1) - (b - a) = 2 ^ l + (2 ^ l - (b - a)) := by omega
    rw [hsplit]
    simp only [natToBits, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rw [Nat.add_div_left _ (Nat.two_pow_pos l),
      Nat.div_eq_of_lt (by omega : 2 ^ l - (b - a) < 2 ^ l)]

/-! ### Exact 1-Qubit `QEncrypt` and `QDecrypt` Unitary Circuits (`main.tex:456–501`) -/

/-- Reversible `(L + (L + 1))`-qubit modular addition modulo `2 ^ (L + 1)` (`main.tex:171`):
`|a, b⟩ ↦ |a, (a + b) mod 2 ^ (L + 1)⟩`, whose inverse is modular subtraction
`|a, b⟩ ↦ |a, (b - a) mod 2 ^ (L + 1)⟩`. -/
def addModPow2Perm (L : ℕ) : Equiv.Perm (Fin (L + (L + 1)) → Bool) :=
  let fstVal (v : Fin (L + (L + 1)) → Bool) : ℕ :=
    bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩)
  let sndVal (v : Fin (L + (L + 1)) → Bool) : ℕ :=
    bitsToNat (fun i : Fin (L + 1) => v ⟨L + i.val, by omega⟩)
  let fromPair (a b : ℕ) : Fin (L + (L + 1)) → Bool :=
    fun w => if h : w.val < L then natToBits L a ⟨w.val, h⟩
      else natToBits (L + 1) b ⟨w.val - L, by omega⟩
  let M := 2 ^ (L + 1)
  have hM : 0 < M := by positivity
  have hfst : ∀ a b, a < 2 ^ L → fstVal (fromPair a b) = a := fun a b ha => by
    have hfun : (fun i : Fin L => fromPair a b ⟨i.val, by omega⟩) = natToBits L a := by
      funext i; simp [fromPair, i.isLt]
    rw [show fstVal (fromPair a b) = bitsToNat (fun i : Fin L => fromPair a b ⟨i.val, by omega⟩)
      from rfl, hfun, bitsToNat_natToBits ha]
  have hsnd : ∀ a b, b < M → sndVal (fromPair a b) = b := fun a b hb => by
    have hfun : (fun i : Fin (L + 1) => fromPair a b ⟨L + i.val, by omega⟩) =
        natToBits (L + 1) b := by
      funext i
      have hnot : ¬ (L + i.val < L) := by omega
      simp [fromPair, hnot]
    rw [show sndVal (fromPair a b) = bitsToNat (fun i : Fin (L + 1) =>
        fromPair a b ⟨L + i.val, by omega⟩) from rfl, hfun, bitsToNat_natToBits hb]
  have hreconst : ∀ v, fromPair (fstVal v) (sndVal v) = v := fun v => by
    funext w
    by_cases hw : w.val < L
    · simp only [fromPair, hw, ↓reduceDIte]
      have := congrFun (natToBits_bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩)) ⟨w.val, hw⟩
      simpa [fstVal] using this
    · simp only [fromPair, hw, ↓reduceDIte]
      have := congrFun (natToBits_bitsToNat (fun i : Fin (L + 1) => v ⟨L + i.val, by omega⟩))
        ⟨w.val - L, by omega⟩
      have hidx : (⟨L + (w.val - L), by omega⟩ : Fin (L + (L + 1))) = w := by
        apply Fin.ext; dsimp; omega
      simpa [sndVal, hidx] using this
  { toFun := fun v => fromPair (fstVal v) ((fstVal v + sndVal v) % M)
    invFun := fun v => fromPair (fstVal v) ((sndVal v + M - fstVal v) % M)
    left_inv := fun v => by
      dsimp only
      have ha : fstVal v < 2 ^ L := bitsToNat_lt _
      have hb : sndVal v < M := bitsToNat_lt _
      have hpow : 2 ^ L < M := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L)
      rw [hfst _ _ ha, hsnd _ _ (Nat.mod_lt _ hM)]
      have hback : ((fstVal v + sndVal v) % M + M - fstVal v) % M = sndVal v := by
        have hlt1 : fstVal v < M := lt_trans ha hpow
        by_cases hsum : fstVal v + sndVal v < M
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : fstVal v + sndVal v + M - fstVal v = sndVal v + M := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · have hlt2 : fstVal v + sndVal v - M < M := by omega
          have hmod' : (fstVal v + sndVal v) % M = fstVal v + sndVal v - M := by
            have heq : fstVal v + sndVal v = (fstVal v + sndVal v - M) + M := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod']
          have h1 : fstVal v + sndVal v - M + M - fstVal v = sndVal v := by omega
          rw [h1, Nat.mod_eq_of_lt hb]
      rw [hback, hreconst]
    right_inv := fun v => by
      dsimp only
      have ha : fstVal v < 2 ^ L := bitsToNat_lt _
      have hb : sndVal v < M := bitsToNat_lt _
      have hpow : 2 ^ L < M := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L)
      rw [hfst _ _ ha, hsnd _ _ (Nat.mod_lt _ hM)]
      have hfwd : (fstVal v + (sndVal v + M - fstVal v) % M) % M = sndVal v := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hadd : fstVal v + (sndVal v + M - fstVal v) = sndVal v + M := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      rw [hfwd, hreconst] }

/-- Quantum `(L, L + 1)`-qubit addition gate (`main.tex:171`). -/
noncomputable def addModPow2Gate (L : ℕ) : Gate (L + (L + 1)) :=
  Gate.ofPerm (addModPow2Perm L)

/-- Unfolding lemma for `addModPow2Gate`. -/
theorem addModPow2Gate_eq (L : ℕ) : addModPow2Gate L = Gate.ofPerm (addModPow2Perm L) := by
  rfl

/-- Quantum `(L, L + 1)`-qubit subtraction gate (`main.tex:186–192`, exact inverse of
`addModPow2Gate`). -/
noncomputable def subModPow2Gate (L : ℕ) : Gate (L + (L + 1)) :=
  Gate.ofPerm (addModPow2Perm L).symm

/-- Unfolding lemma for `subModPow2Gate`. -/
theorem subModPow2Gate_eq (L : ℕ) :
    subModPow2Gate L = Gate.ofPerm (addModPow2Perm L).symm := by
  rfl

/-- Forward action of `addModPow2Perm L`. -/
theorem addModPow2Perm_apply {L : ℕ} (v : Fin (L + (L + 1)) → Bool) {a b : ℕ}
    (hfst : bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩) = a)
    (hsnd : bitsToNat (fun i : Fin (L + 1) => v ⟨L + i.val, by omega⟩) = b) :
    addModPow2Perm L v =
      fun w => if h : w.val < L then natToBits L a ⟨w.val, h⟩
        else natToBits (L + 1) ((a + b) % 2 ^ (L + 1)) ⟨w.val - L, by omega⟩ := by
  simp only [addModPow2Perm, Equiv.coe_fn_mk, hfst, hsnd]

/-- Inverse action of `addModPow2Perm L`. -/
theorem addModPow2Perm_symm_apply {L : ℕ} (v : Fin (L + (L + 1)) → Bool) {a b : ℕ}
    (hfst : bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩) = a)
    (hsnd : bitsToNat (fun i : Fin (L + 1) => v ⟨L + i.val, by omega⟩) = b) :
    (addModPow2Perm L).symm v =
      fun w => if h : w.val < L then natToBits L a ⟨w.val, h⟩
        else natToBits (L + 1) ((b + 2 ^ (L + 1) - a) % 2 ^ (L + 1)) ⟨w.val - L, by omega⟩ := by
  simp only [addModPow2Perm, Equiv.coe_fn_symm_mk, hfst, hsnd]

/-- Unfolding lemma for `qAbsGate`. -/
theorem qAbsGate_eq (L : ℕ) :
    qAbsGate L = Gate.ofPerm ((qAbsFun_involutive L).toPerm (qAbsFun L)) := by
  rfl

/-- Reversible `(L + L + 1)`-qubit quantum comparison permutation (`main.tex:204–210`):
`|a, b, t⟩ ↦ |a, b, t ⊕ [a < b]⟩`. -/
def comparePerm (L : ℕ) : Equiv.Perm (Fin (L + L + 1) → Bool) :=
  Function.Involutive.toPerm
    (fun v w =>
      if w.val = L + L then
        let a := bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩)
        let b := bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩)
        xor (decide (a < b)) (v w)
      else v w)
    (by
      intro v
      funext w
      by_cases hw : w.val = L + L
      · have ha : (fun i : Fin L =>
            if (⟨i.val, by omega⟩ : Fin (L + L + 1)).val = L + L then
              xor (decide (bitsToNat (fun j : Fin L => v ⟨j.val, by omega⟩) <
                bitsToNat (fun j : Fin L => v ⟨L + j.val, by omega⟩))) (v ⟨i.val, by omega⟩)
            else v ⟨i.val, by omega⟩) = (fun i : Fin L => v ⟨i.val, by omega⟩) := by
          funext i
          have hne : i.val ≠ L + L := by omega
          dsimp only
          simp only [hne, ↓reduceIte]
        have hb : (fun i : Fin L =>
            if (⟨L + i.val, by omega⟩ : Fin (L + L + 1)).val = L + L then
              xor (decide (bitsToNat (fun j : Fin L => v ⟨j.val, by omega⟩) <
                bitsToNat (fun j : Fin L => v ⟨L + j.val, by omega⟩))) (v ⟨L + i.val, by omega⟩)
            else v ⟨L + i.val, by omega⟩) = (fun i : Fin L => v ⟨L + i.val, by omega⟩) := by
          funext i
          have hne : L + i.val ≠ L + L := by omega
          dsimp only
          simp only [hne, ↓reduceIte]
        simp only [hw, ↓reduceIte, ha, hb]
        cases decide (bitsToNat (fun j : Fin L => v ⟨j.val, by omega⟩) <
          bitsToNat (fun j : Fin L => v ⟨L + j.val, by omega⟩)) <;> cases v w <;> rfl
      · simp [hw])

/-- Quantum comparison gate `|a, b⟩ |t⟩ ↦ |a, b⟩ |t ⊕ [a < b]⟩` (`main.tex:204–210`). -/
noncomputable def compareGate (L : ℕ) : Gate (L + L + 1) :=
  Gate.ofPerm (comparePerm L)

/-- Unfolding lemma for `compareGate`. -/
theorem compareGate_eq (L : ℕ) : compareGate L = Gate.ofPerm (comparePerm L) := by
  rfl

/-- Action of `comparePerm L` on a register whose two `L`-bit halves decode to `a, b`. -/
theorem comparePerm_apply {L : ℕ} (v : Fin (L + L + 1) → Bool) {a b : ℕ}
    (hfst : bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩) = a)
    (hsnd : bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩) = b) :
    comparePerm L v = fun w =>
      if w.val = L + L then xor (decide (a < b)) (v w) else v w := by
  funext w
  change (if w.val = L + L then
    xor (decide (bitsToNat (fun i : Fin L => v ⟨i.val, by omega⟩) <
      bitsToNat (fun i : Fin L => v ⟨L + i.val, by omega⟩))) (v w)
    else v w) = _
  rw [hfst, hsnd]


/-! ### Quantum Resource Estimation (`main.tex:512–545`, Table 1) -/

/-- Gate and qubit resource counts for a fault-tolerant Clifford + T quantum circuit
(`main.tex:512–545`, Table 1). We use `ℚ` for CNOT counts to represent the paper's `L / 2`
average CNOT cost of controlled classical-constant copying (`main.tex:151, 531`). -/
@[ext]
structure ResourceCount where
  /-- Number of Hadamard (`H`) gates. -/
  hadamard : ℚ
  /-- Number of Phase (`S`) gates. -/
  phase : ℚ
  /-- Number of `T` gates. -/
  tGate : ℚ
  /-- Number of `CNOT` gates (exact `ℚ` for average `L / 2` constant-copy cost). -/
  cnot : ℚ
  /-- Total number of qubits used (with ancilla reuse per `main.tex:513`). -/
  qubits : ℕ

/-- Combine sequential gate counts (summing gates and taking the peak qubit count). -/
def ResourceCount.seq (r₁ r₂ : ResourceCount) : ResourceCount where
  hadamard := r₁.hadamard + r₂.hadamard
  phase := r₁.phase + r₂.phase
  tGate := r₁.tGate + r₂.tGate
  cnot := r₁.cnot + r₂.cnot
  qubits := max r₁.qubits r₂.qubits

/-- Scale all gate and qubit resources by `n` for an `n`-qubit parallel expansion
(`main.tex:456, 466, 513`). -/
def ResourceCount.scale (n : ℕ) (r : ResourceCount) : ResourceCount where
  hadamard := n * r.hadamard
  phase := n * r.phase
  tGate := n * r.tGate
  cnot := n * r.cnot
  qubits := n * r.qubits

/-- Clifford + T decomposition of a subcircuit given its `(toffoli, cnot, qubits)` counts using
the paper's Amy et al. (2013) rule `1 Toffoli = 2 H + 1 S + 7 T + 6 CNOT` (`main.tex:513`). -/
def ofToffoliCnot (toffoli cnot : ℚ) (qubits : ℕ) : ResourceCount where
  hadamard := 2 * toffoli
  phase := toffoli
  tGate := 7 * toffoli
  cnot := 6 * toffoli + cnot
  qubits := qubits

/-- Primitive gate counts stated in Section 2.1 and Section 4.1 (`main.tex:151, 193, 197, 210, 487`)
for register bit-width `L = ⌊log₂ q + 1⌋`. -/
def controlledCopyRes (L : ℕ) : ResourceCount := ofToffoliCnot 0 ((L : ℚ) / 2) (L + 1)

/-- `L`-CNOT register XOR resource count (`main.tex:151`, Fig. 4b). -/
def xorRegRes (L : ℕ) : ResourceCount := ofToffoliCnot 0 L (2 * L)

/-- `L`-controlled NOT resource count (`2L - 3` Toffoli gates, `main.tex:151, 513`). -/
def multiCtrlNotRes (L : ℕ) : ResourceCount := ofToffoliCnot (2 * (L : ℚ) - 3) 0 (2 * L - 1)

/-- `L`-bit addition / subtraction resource count (`2L` Toffoli, `4L + 1` CNOT, `main.tex:193`). -/
def addSubRes (L : ℕ) : ResourceCount := ofToffoliCnot (2 * L) (4 * (L : ℚ) + 1) (2 * L + 2)

/-- `L`-bit modular addition / subtraction resource count (`8L` Toffoli, `13L + 6` CNOT,
`3L + 3` qubits, `main.tex:197`). -/
def modAddSubRes (L : ℕ) : ResourceCount := ofToffoliCnot (8 * L) (13 * (L : ℚ) + 6) (3 * L + 3)

/-- `L`-bit comparison resource count (`2L` Toffoli, `4L + 1` CNOT, `2L + 2` qubits,
`main.tex:210`). -/
def compareRes (L : ℕ) : ResourceCount := ofToffoliCnot (2 * L) (4 * (L : ℚ) + 1) (2 * L + 2)

/-- `(L + 1)`-qubit absolute value circuit resource count (`2L + 2` Toffoli, `5L + 9` CNOT,
`2L + 2` qubits, `main.tex:487`). -/
def absValRes (L : ℕ) : ResourceCount :=
  ofToffoliCnot (2 * (L : ℚ) + 2) (5 * (L : ℚ) + 9) (2 * L + 2)

/-- Total `QEncrypt` resource count for an `n`-qubit plaintext at bit-width `L = ⌊log₂ q + 1⌋`
(`main.tex:520–532`, Table 1), summing Steps 1, 2, 3.1, 3.2, 3.3 with `4L + 4` qubits per bit. -/
def qEncryptResources (n L : ℕ) : ResourceCount :=
  let perBitGates :=
    ((controlledCopyRes L).seq (modAddSubRes L)).seq
      (((xorRegRes L).seq (multiCtrlNotRes L)).seq (xorRegRes L))
  ResourceCount.scale n { perBitGates with qubits := 4 * L + 4 }

/-- Total `QDecrypt` resource count for an `n`-qubit ciphertext at bit-width `L = ⌊log₂ q + 1⌋`
(`main.tex:534–540`, Table 1), summing Steps 1–10 with `6L + 4` qubits per bit. -/
def qDecryptResources (n L : ℕ) : ResourceCount :=
  let s1to5 :=
    ((((modAddSubRes L).seq (addSubRes L)).seq (absValRes L)).seq
      (compareRes L)).seq (absValRes L)
  let s6to10 :=
    ((((addSubRes L).seq (modAddSubRes L)).seq (controlledCopyRes L)).seq
      (modAddSubRes L)).seq (controlledCopyRes L)
  ResourceCount.scale n { s1to5.seq s6to10 with qubits := 6 * L + 4 }

/-- **Table 1 (`QEncrypt`, `main.tex:526–532`)**: exact closed-form resource formulas for
`QEncrypt` matching every entry of Table 1 (`2n(10L - 3)` Hadamard, `n(10L - 3)` phase,
`7n(10L - 3)` T, `n(75.5 L - 12)` CNOT, `n(4L + 4)` qubits). -/
theorem qEncryptResources_eq (n L : ℕ) :
    (qEncryptResources n L).hadamard = 2 * (n : ℚ) * (10 * (L : ℚ) - 3) ∧
      (qEncryptResources n L).phase = (n : ℚ) * (10 * (L : ℚ) - 3) ∧
      (qEncryptResources n L).tGate = 7 * (n : ℚ) * (10 * (L : ℚ) - 3) ∧
      (qEncryptResources n L).cnot = (n : ℚ) * ((151 / 2 : ℚ) * (L : ℚ) - 12) ∧
      (qEncryptResources n L).qubits = n * (4 * L + 4) := by
  simp only [qEncryptResources, ResourceCount.scale, ResourceCount.seq, controlledCopyRes,
    modAddSubRes, xorRegRes, multiCtrlNotRes, ofToffoliCnot]
  exact ⟨by ring, by ring, by ring, by ring, trivial⟩

/-- **Table 1 (`QDecrypt`, `main.tex:534–540`)**: exact closed-form resource formulas derived
from the paper's 10 steps and stated primitive costs (`2n(34L + 4)` Hadamard, `n(34L + 4)` phase,
`7n(34L + 4)` T, `n(266L + 63)` CNOT, `n(6L + 4)` qubits). -/
theorem qDecryptResources_eq (n L : ℕ) :
    (qDecryptResources n L).hadamard = 2 * (n : ℚ) * (34 * (L : ℚ) + 4) ∧
      (qDecryptResources n L).phase = (n : ℚ) * (34 * (L : ℚ) + 4) ∧
      (qDecryptResources n L).tGate = 7 * (n : ℚ) * (34 * (L : ℚ) + 4) ∧
      (qDecryptResources n L).cnot = (n : ℚ) * (266 * (L : ℚ) + 63) ∧
      (qDecryptResources n L).qubits = n * (6 * L + 4) := by
  simp only [qDecryptResources, ResourceCount.scale, ResourceCount.seq, modAddSubRes, addSubRes,
    absValRes, compareRes, controlledCopyRes, ofToffoliCnot]
  exact ⟨by ring, by ring, by ring, by ring, trivial⟩

/-- Formalization-note witness for Table 1 (`main.tex:539`): summing the paper's stated CNOT costs
for Steps 1–10 of `QDecrypt` yields `n * (266 L + 63)` rather than the printed `n * (269 L + 63)`,
which strictly differs whenever `n ≥ 1` and `L ≥ 1`. -/
theorem qDecrypt_cnot_coeff_ne_table {n L : ℕ} (hn : 0 < n) (hL : 0 < L) :
    (qDecryptResources n L).cnot ≠ (n : ℚ) * (269 * (L : ℚ) + 63) := by
  rw [(qDecryptResources_eq n L).2.2.2.1]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  intro h
  have hcancel := mul_left_cancel₀ hn'.ne' h
  linarith

/-- Linearity of `QEncrypt` and `QDecrypt` quantum resources in the plaintext bit-length `n`
(`main.tex:47, 121, 513`). -/
theorem quantumResources_linear_in_n (n₁ n₂ L : ℕ) :
    (qEncryptResources (n₁ + n₂) L).tGate =
        (qEncryptResources n₁ L).tGate + (qEncryptResources n₂ L).tGate ∧
      (qEncryptResources (n₁ + n₂) L).qubits =
        (qEncryptResources n₁ L).qubits + (qEncryptResources n₂ L).qubits ∧
      (qDecryptResources (n₁ + n₂) L).tGate =
        (qDecryptResources n₁ L).tGate + (qDecryptResources n₂ L).tGate ∧
      (qDecryptResources (n₁ + n₂) L).qubits =
        (qDecryptResources n₁ L).qubits + (qDecryptResources n₂ L).qubits := by
  have he1 := qEncryptResources_eq n₁ L
  have he2 := qEncryptResources_eq n₂ L
  have he12 := qEncryptResources_eq (n₁ + n₂) L
  have hd1 := qDecryptResources_eq n₁ L
  have hd2 := qDecryptResources_eq n₂ L
  have hd12 := qDecryptResources_eq (n₁ + n₂) L
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he12.2.2.1, he1.2.2.1, he2.2.2.1]; push_cast; ring
  · rw [he12.2.2.2.2, he1.2.2.2.2, he2.2.2.2.2]; ring
  · rw [hd12.2.2.1, hd1.2.2.1, hd2.2.2.1]; push_cast; ring
  · rw [hd12.2.2.2.2, hd1.2.2.2.2, hd2.2.2.2.2]; ring

end Papers.arxiv_2109_15049
