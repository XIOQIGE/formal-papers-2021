module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Papers.arxiv_2104_11396.QuantumWalkBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szegedy Quantum Walk on Cyclic Graphs: Shift Circuits and Loke–Wang Diagonalization

Formalizes cyclic-walk transition matrices, Figure 5 shift circuits, and Loke–Wang
diagonalization from Section 7.3 (`qwalk.tex`, L238–372) of `arXiv:2104.11396v1` inside
`namespace Papers.arxiv_2104_11396` under standard Lean axioms. (Figures 6–7 circuits live in
`Papers.arxiv_2104_11396.QuantumWalkCyclicCircuits`.)

## Main declarations
- `ctrlIncShiftCircuit`, `ctrlDecShiftCircuit`, `ctrlIncShift_eq_leftShiftMat`,
  `ctrlDecShift_eq_rightShiftMat`: Fig. 5 one-element cyclic shift circuits.
- `cyclicAvoidTransitionMat`, `cyclicAvoidSqrtPrintedMat_not_colStochastic`,
  `cyclicAvoidComplementKet`, `szegedyDiffuser_cyclicAvoidTransitionMat`: eqs. (7.20)–(7.23).
- `circulantWalkBlock`, `lokeWangUt`, `lokeWangUt_conj_szegedyDiffuser`: eq. (7.24) Loke–Wang
  block diagonalization of `szegedyDiffuser` for general circulant transition matrices.

## Source correspondence
- `qwalk.tex`: `\label{fig:shift}`, eqs. (7.20)–(7.24).

## Formalization Notes
- Eq. (7.20) prints $1/\sqrt{N - a}$ instead of $1/(N - a)$
  (`cyclicAvoidSqrtPrintedMat_not_colStochastic`).
- Fig. 5 swaps labels $R$ and $L$ relative to eq. (7.2)'s `leftShiftMat` ($+1$) and
  `rightShiftMat` ($-1$) (`ctrlIncShift_eq_leftShiftMat`, `ctrlDecShift_eq_rightShiftMat`).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Multi-controlled unitaries and Figure 5 one-element shift circuits -/

theorem conjTranspose_pauliX_mul_self : pauliXComplexMatᴴ * pauliXComplexMat = 1 := by
  ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]

theorem conjTranspose_pauliZ_mul_self : pauliZComplexMatᴴ * pauliZComplexMat = 1 := by
  ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]

/-- Bundled `LinearIsometryEquiv` for `multiControlledGate ctrls t U` with public apply API. -/
noncomputable def multiCtrlGateUnitary {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (multiControlledGate ctrls t U) (multiControlledGate ctrls t Uᴴ)
      (LinearMap.ext fun ψ ↦ by
        change multiControlledGate ctrls t U (multiControlledGate ctrls t Uᴴ ψ) = ψ
        rw [multiControlledGate_comp_same ctrls t ht, mul_eq_one_comm.mpr hU]; simp)
      (LinearMap.ext fun ψ ↦ by
        change multiControlledGate ctrls t Uᴴ (multiControlledGate ctrls t U ψ) = ψ
        rw [multiControlledGate_comp_same ctrls t ht, hU]; simp))
    (inner_multiControlledGate_of_unitary ctrls t ht hU)
@[simp] theorem multiCtrlGateUnitary_apply {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1)
    (ψ : QubitSpace n) :
    multiCtrlGateUnitary ctrls t ht U hU ψ = multiControlledGate ctrls t U ψ := by
  rw [multiCtrlGateUnitary]; rfl
@[simp] theorem multiCtrlGateUnitary_symm_apply {n : ℕ} (ctrls : List (Fin n × Bool))
    (t : Fin n) (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1)
    (ψ : QubitSpace n) :
    (multiCtrlGateUnitary ctrls t ht U hU).symm ψ = multiControlledGate ctrls t Uᴴ ψ := by
  rw [multiCtrlGateUnitary]; rfl

private lemma ctrls_all_update {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (z : Fin n → Bool) (b : Bool) :
    ctrls.all (fun cb ↦ Function.update z t b cb.1 == cb.2) =
      ctrls.all (fun cb ↦ z cb.1 == cb.2) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro h cb hcb <;> simpa [Function.update_of_ne (ht cb hcb)] using h cb hcb

theorem multiControlled_pauliX_ket {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (y : Fin n → Bool) :
    multiControlledGate ctrls t pauliXComplexMat (ket y) =
      ket (if ctrls.all (fun cb ↦ y cb.1 == cb.2) then Function.update y t (!y t) else y) := by
  have hup (z : Fin n → Bool) : Function.update z t (!z t) = y ↔ z = Function.update y t (!y t) :=
    ⟨fun h ↦ by subst h; ext j; by_cases hj : j = t <;> simp [hj],
     fun h ↦ by subst h; ext j; by_cases hj : j = t <;> simp [hj]⟩
  ext z; rw [multiControlledGate_apply, ket_apply]
  by_cases hz : ctrls.all (fun cb ↦ z cb.1 == cb.2) = true
  · simp only [hz, ↓reduceIte, Fintype.sum_bool, pauliXComplexMat_apply, ket_apply]
    rw [show (if z t = !true then (1 : ℂ) else 0) *
          (if Function.update z t true = y then 1 else 0) +
        (if z t = !false then (1 : ℂ) else 0) *
          (if Function.update z t false = y then 1 else 0) =
        if Function.update z t (!z t) = y then 1 else 0 from by cases z t <;> simp]
    by_cases hzy : z = Function.update y t (!y t)
    · simp [hzy, show ctrls.all (fun cb ↦ y cb.1 == cb.2) = true by
        rwa [hzy, ctrls_all_update ctrls t ht] at hz]
    · have hzy' : Function.update z t (!z t) ≠ y := mt (hup z).mp hzy
      by_cases hyc : ctrls.all (fun cb ↦ y cb.1 == cb.2) = true
      · simp [hzy', hzy, hyc]
      · simp [hzy', hyc, show z ≠ y from fun e ↦ hyc (e ▸ hz)]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, ket_apply]
    by_cases hyc : ctrls.all (fun cb ↦ y cb.1 == cb.2) = true
    · simp [hyc, show z ≠ Function.update y t (!y t) from fun e ↦ hz (by
        rwa [e, ctrls_all_update _ t ht]), show z ≠ y from fun e ↦ hz (e ▸ hyc)]
    · simp [hyc]

theorem ctrlShift_ht {n : ℕ} (t : Fin n) (b : Bool) :
    ∀ cb ∈ (((List.finRange n).filter (fun j ↦ decide (t.1 < j.1))).map fun j ↦ (j, b)),
      cb.1 ≠ t := fun cb hcb heq ↦ by
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hcb
  obtain ⟨j, hj, rfl⟩ := hcb; exact Nat.lt_irrefl _ (heq ▸ hj)

/-- Single controlled-NOT gate in the Fig. 5 shift cascade at target wire `t`. -/
noncomputable def ctrlShiftGateAt (n : ℕ) (ctrlBit : Bool) (t : Fin n) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  multiCtrlGateUnitary
    (((List.finRange n).filter (fun j ↦ decide (t.1 < j.1))).map fun j ↦ (j, ctrlBit))
    t (ctrlShift_ht t ctrlBit) pauliXComplexMat conjTranspose_pauliX_mul_self
theorem ctrlShiftGateAt_def (n : ℕ) (ctrlBit : Bool) (t : Fin n) :
    ctrlShiftGateAt n ctrlBit t = multiCtrlGateUnitary
      (((List.finRange n).filter (fun j ↦ decide (t.1 < j.1))).map fun j ↦ (j, ctrlBit))
      t (ctrlShift_ht t ctrlBit) pauliXComplexMat conjTranspose_pauliX_mul_self := by
  rw [ctrlShiftGateAt]

/-- Generic Fig. 5 shift gate list parameterized by `ctrlBit`. -/
noncomputable def ctrlShiftGates (n : ℕ) (ctrlBit : Bool) :
    List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) := (List.finRange n).map (ctrlShiftGateAt n ctrlBit)
theorem ctrlShiftGates_def (n : ℕ) (ctrlBit : Bool) :
    ctrlShiftGates n ctrlBit = (List.finRange n).map (ctrlShiftGateAt n ctrlBit) := by
  rw [ctrlShiftGates]

/-- Left circuit of Fig. 5 (`fig:shift`): `C^{(1..n-1)}_1 X_0, ..., X_{n-1}` implementing $+1
\bmod 2^n$ (`leftShiftMat (2 ^ n)` in eq. 7.2, labeled $R$ in Fig. 5). -/
noncomputable def ctrlIncShiftGates (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  ctrlShiftGates n true
theorem ctrlIncShiftGates_def (n : ℕ) :
    ctrlIncShiftGates n = ctrlShiftGates n true := by rw [ctrlIncShiftGates]

/-- Right circuit of Fig. 5 (`fig:shift`): `C^{(1..n-1)}_0 X_0, ..., X_{n-1}` implementing $-1
\bmod 2^n$ (`rightShiftMat (2 ^ n)` in eq. 7.2, labeled $L$ in Fig. 5). -/
noncomputable def ctrlDecShiftGates (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  ctrlShiftGates n false
theorem ctrlDecShiftGates_def (n : ℕ) :
    ctrlDecShiftGates n = ctrlShiftGates n false := by rw [ctrlDecShiftGates]

/-- Bundled unitary operator of `ctrlIncShiftGates n`. -/
noncomputable def ctrlIncShiftUnitary (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  circuitUnitaryPrefix (ctrlIncShiftGates n) (ctrlIncShiftGates n).length
theorem ctrlIncShiftUnitary_def (n : ℕ) : ctrlIncShiftUnitary n =
    circuitUnitaryPrefix (ctrlIncShiftGates n) (ctrlIncShiftGates n).length := by
  rw [ctrlIncShiftUnitary]

/-- Bundled unitary operator of `ctrlDecShiftGates n`. -/
noncomputable def ctrlDecShiftUnitary (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  circuitUnitaryPrefix (ctrlDecShiftGates n) (ctrlDecShiftGates n).length
theorem ctrlDecShiftUnitary_def (n : ℕ) : ctrlDecShiftUnitary n =
    circuitUnitaryPrefix (ctrlDecShiftGates n) (ctrlDecShiftGates n).length := by
  rw [ctrlDecShiftUnitary]

@[simp] theorem ctrlIncShiftGates_length (n : ℕ) : (ctrlIncShiftGates n).length = n := by
  simp [ctrlIncShiftGates_def, ctrlShiftGates_def]
@[simp] theorem ctrlDecShiftGates_length (n : ℕ) : (ctrlDecShiftGates n).length = n := by
  simp [ctrlDecShiftGates_def, ctrlShiftGates_def]

/-- Bitwise $+1$ (`ctrlBit = true`) or $-1$ (`ctrlBit = false`) map on `Fin n → Bool`. -/
def shiftBitFlip {n : ℕ} (ctrlBit : Bool) (x : Fin n → Bool) (i : Fin n) : Bool :=
  if ∀ j : Fin n, i < j → x j = ctrlBit then !x i else x i
theorem shiftBitFlip_def {n : ℕ} (ctrlBit : Bool) (x : Fin n → Bool) : shiftBitFlip ctrlBit x =
    fun i ↦ if ∀ j : Fin n, i < j → x j = ctrlBit then !x i else x i := by
  ext i; delta shiftBitFlip; rfl
@[simp, grind =] theorem shiftBitFlip_apply {n : ℕ} (ctrlBit : Bool) (x : Fin n → Bool)
    (i : Fin n) : shiftBitFlip ctrlBit x i =
      if ∀ j : Fin n, i < j → x j = ctrlBit then !x i else x i := by rw [shiftBitFlip_def]

private def shiftBitFlipPre {n : ℕ} (ctrlBit : Bool) (k : ℕ) (x : Fin n → Bool) (i : Fin n) :
    Bool := if i.1 < k ∧ (∀ j : Fin n, i < j → x j = ctrlBit) then !x i else x i

private lemma shiftBitFlip_castSucc_eq {n : ℕ} (ctrlBit : Bool) (x : Fin (n + 1) → Bool)
    (hlast : x (Fin.last n) = !ctrlBit) :
    (shiftBitFlip ctrlBit x) ∘ Fin.castSucc = x ∘ Fin.castSucc := funext fun i ↦ by
  rw [Function.comp_apply, Function.comp_apply, shiftBitFlip_apply]
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  have := h (Fin.last n) (Fin.castSucc_lt_last i); cases ctrlBit <;> simp_all

private lemma shiftBitFlip_castSucc_rec {n : ℕ} (ctrlBit : Bool) (x : Fin (n + 1) → Bool)
    (hlast : x (Fin.last n) = ctrlBit) :
    (shiftBitFlip ctrlBit x) ∘ Fin.castSucc = shiftBitFlip ctrlBit (x ∘ Fin.castSucc) :=
  funext fun i ↦ by
    have hiff : (∀ j : Fin (n + 1), Fin.castSucc i < j → x j = ctrlBit) ↔
        (∀ j : Fin n, i < j → (x ∘ Fin.castSucc) j = ctrlBit) :=
      ⟨fun h j hj ↦ h (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hj),
       fun h j hj ↦ j.lastCases (fun _ ↦ hlast)
         (fun j' h' ↦ h j' (Fin.castSucc_lt_castSucc_iff.mp h')) hj⟩
    simp [shiftBitFlip_apply, hiff]

theorem bitVecToNat_shiftBitFlip_true : ∀ {n : ℕ} (x : Fin n → Bool),
    bitVecToNat (shiftBitFlip true x) = (bitVecToNat x + 1) % 2 ^ n
  | 0, x => by simp [bitVecToNat_def]
  | n + 1, x => by
    have hlast_f : shiftBitFlip true x (Fin.last n) = !x (Fin.last n) :=
      ite_eq_left_iff.mpr fun h ↦ absurd (fun j hj ↦ absurd hj (Fin.not_lt.mpr (Fin.le_last j))) h
    rw [bitVecToNat_castSucc_last (shiftBitFlip true x), bitVecToNat_castSucc_last x, hlast_f]
    cases hlast : x (Fin.last n)
    · rw [shiftBitFlip_castSucc_eq true x (by simp [hlast])]
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero]
      have := bitVecToNat_lt (x ∘ Fin.castSucc)
      exact (Nat.mod_eq_of_lt (by rw [pow_succ']; omega)).symm
    · rw [shiftBitFlip_castSucc_rec true x hlast,
        bitVecToNat_shiftBitFlip_true (x ∘ Fin.castSucc)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ']
      rw [show 2 * bitVecToNat (x ∘ Fin.castSucc) + 1 + 1 =
        2 * (bitVecToNat (x ∘ Fin.castSucc) + 1) by omega, Nat.mul_mod_mul_left]

theorem bitVecToNat_shiftBitFlip_false : ∀ {n : ℕ} (x : Fin n → Bool),
    (bitVecToNat (shiftBitFlip false x) + 1) % 2 ^ n = bitVecToNat x
  | 0, x => by simp [bitVecToNat_def]
  | n + 1, x => by
    have hlast_f : shiftBitFlip false x (Fin.last n) = !x (Fin.last n) :=
      ite_eq_left_iff.mpr fun h ↦ absurd (fun j hj ↦ absurd hj (Fin.not_lt.mpr (Fin.le_last j))) h
    rw [bitVecToNat_castSucc_last (shiftBitFlip false x), bitVecToNat_castSucc_last x, hlast_f]
    cases hlast : x (Fin.last n)
    · rw [shiftBitFlip_castSucc_rec false x hlast]
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [show 2 * bitVecToNat (shiftBitFlip false (x ∘ Fin.castSucc)) + 1 + 1 =
          2 * (bitVecToNat (shiftBitFlip false (x ∘ Fin.castSucc)) + 1) by omega, pow_succ',
        Nat.mul_mod_mul_left, bitVecToNat_shiftBitFlip_false (x ∘ Fin.castSucc)]
    · rw [shiftBitFlip_castSucc_eq false x (by simp [hlast])]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
      have := bitVecToNat_lt (x ∘ Fin.castSucc); exact Nat.mod_eq_of_lt (by omega)

private lemma ctrlShiftGates_prefix_ket {n : ℕ} (ctrlBit : Bool) (x : Fin n → Bool) :
    ∀ {k : ℕ}, k ≤ n →
      circuitUnitaryPrefix (ctrlShiftGates n ctrlBit) k (ket x) =
        ket (shiftBitFlipPre ctrlBit k x)
  | 0, _ => by
    rw [circuitUnitaryPrefix_zero, show shiftBitFlipPre ctrlBit 0 x = x from
      funext fun i ↦ by simp [shiftBitFlipPre]]; rfl
  | k + 1, hk => by
    have hlt : k < (ctrlShiftGates n ctrlBit).length := by simpa [ctrlShiftGates_def] using hk
    rw [circuitUnitaryPrefix_succ _ hlt,
      ctrlShiftGates_prefix_ket ctrlBit x (Nat.le_of_succ_le hk),
      show (ctrlShiftGates n ctrlBit)[k] = ctrlShiftGateAt n ctrlBit ⟨k, hk⟩ by
        simp [ctrlShiftGates_def], ctrlShiftGateAt_def, multiCtrlGateUnitary_apply,
      multiControlled_pauliX_ket _ _ (ctrlShift_ht ⟨k, hk⟩ ctrlBit)]
    have hctrl : (((List.finRange n).filter (fun j ↦ decide (k < j.1))).map
        fun j ↦ (j, ctrlBit)).all (fun cb ↦ shiftBitFlipPre ctrlBit k x cb.1 == cb.2) =
        decide (∀ j : Fin n, (⟨k, hk⟩ : Fin n) < j → x j = ctrlBit) := by
      rw [Bool.eq_iff_iff]; simp only [List.all_map, List.all_eq_true, List.mem_filter,
        List.mem_finRange, true_and, Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · simpa [shiftBitFlipPre, Nat.not_lt_of_gt (Fin.lt_def.mp hj)] using h j hj
      · simpa [shiftBitFlipPre, Nat.not_lt_of_gt hj] using h j (Fin.lt_def.mpr hj)
    rw [hctrl]; congr 1; ext i
    by_cases hit : i = ⟨k, hk⟩
    · subst hit; by_cases hc : ∀ j : Fin n, (⟨k, hk⟩ : Fin n) < j → x j = ctrlBit
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (decide_eq_true hc)).elim]
        simp only [shiftBitFlipPre, lt_self_iff_false, false_and, ↓reduceIte,
          Nat.lt_succ_self, true_and, Function.update_self]
        exact (ite_eq_left_iff.mpr fun h ↦ (h hc).elim).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ (hc (of_decide_eq_true h)).elim]
        simp only [shiftBitFlipPre, lt_self_iff_false, false_and, ↓reduceIte,
          Nat.lt_succ_self, true_and]
        exact (ite_eq_right_iff.mpr fun h ↦ (hc h).elim).symm
    · have hlt_iff : i.1 < k + 1 ↔ i.1 < k := by
        have := Fin.val_ne_of_ne hit; dsimp at this; omega
      by_cases hc : ∀ j : Fin n, (⟨k, hk⟩ : Fin n) < j → x j = ctrlBit
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (decide_eq_true hc)).elim, Function.update_of_ne hit]
        by_cases hi : i.1 < k <;> simp [shiftBitFlipPre, hi, hlt_iff]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hc (of_decide_eq_true h)).elim]
        by_cases hi : i.1 < k <;> simp [shiftBitFlipPre, hi, hlt_iff]

/-- Action of `ctrlIncShiftGates n` on computational basis kets:
$|x\rangle \mapsto |(x + 1) \bmod 2^n\rangle$. -/
theorem ctrlIncShift_ket (n : ℕ) (x : Fin n → Bool) :
    ctrlIncShiftUnitary n (ket x) = ket ((bitVecEquivFin n).symm
      ⟨(bitVecToNat x + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) := by
  rw [ctrlIncShiftUnitary_def, ctrlIncShiftGates_length, ctrlIncShiftGates_def,
    ctrlShiftGates_prefix_ket true x le_rfl, show shiftBitFlipPre true n x = shiftBitFlip true x
      from funext fun i ↦ by simp [shiftBitFlipPre, shiftBitFlip_apply, i.2]]
  congr 1; apply (bitVecEquivFin n).injective; ext; simp [bitVecToNat_shiftBitFlip_true]

/-- Action of `ctrlDecShiftGates n` on computational basis kets:
$|x\rangle \mapsto |(x - 1) \bmod 2^n\rangle$. -/
theorem ctrlDecShift_ket (n : ℕ) (x : Fin n → Bool) :
    ctrlDecShiftUnitary n (ket x) = ket ((bitVecEquivFin n).symm
      ⟨(bitVecToNat x + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) := by
  rw [ctrlDecShiftUnitary_def, ctrlDecShiftGates_length, ctrlDecShiftGates_def,
    ctrlShiftGates_prefix_ket false x le_rfl, show shiftBitFlipPre false n x =
      shiftBitFlip false x from funext fun i ↦ by
        simp [shiftBitFlipPre, shiftBitFlip_apply, i.2]]
  congr 1; apply (bitVecEquivFin n).injective; ext
  simp only [bitVecEquivFin_val, bitVecToNat_bitVecEquivFin_symm]
  have h1 := bitVecToNat_shiftBitFlip_false x; have hlt1 := bitVecToNat_lt (shiftBitFlip false x)
  have hmod : (bitVecToNat (shiftBitFlip false x) + 1 + (2 ^ n - 1)) % 2 ^ n =
      (bitVecToNat x + (2 ^ n - 1)) % 2 ^ n := by rw [← Nat.mod_add_mod, h1]
  rwa [show bitVecToNat (shiftBitFlip false x) + 1 + (2 ^ n - 1) =
    bitVecToNat (shiftBitFlip false x) + 2 ^ n by
      have := Nat.one_le_pow n 2 (by decide); omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hlt1] at hmod

private lemma regEquivVertex_eq_of_ket {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h : ∀ x : Fin n → Bool,
      regEquivVertex n (U (ket x)) = euclidMatrixOp M (regEquivVertex n (ket x)))
    (ψ : QubitSpace n) : regEquivVertex n (U ψ) = euclidMatrixOp M (regEquivVertex n ψ) := by
  rw [show ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x by ext y; simp [ket_apply]]
  simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun x _ ↦ congr_arg (_ • ·) (h x)

/-- Figure 5 left circuit `ctrlIncShiftGates n` implements `leftShiftMat (2 ^ n)` under
`regEquivVertex n`. -/
theorem ctrlIncShift_eq_leftShiftMat (n : ℕ) (ψ : QubitSpace n) :
    regEquivVertex n (ctrlIncShiftUnitary n ψ) =
      euclidMatrixOp (leftShiftMat (2 ^ n)) (regEquivVertex n ψ) := by
  refine regEquivVertex_eq_of_ket (ctrlIncShiftUnitary n).toLinearMap _ (fun x ↦ ?_) ψ
  change regEquivVertex n (ctrlIncShiftUnitary n (ket x)) = _
  rw [ctrlIncShift_ket, regEquivVertex_ket, regEquivVertex_ket, Equiv.apply_symm_apply]
  ext i; simp only [euclidMatrixOp_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, leftShiftMat_apply,
    bitVecEquivFin_val]
  by_cases h : i = ⟨(bitVecToNat x + 1) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  · subst h; simp
  · simp [h, show i.1 ≠ (bitVecToNat x + 1) % 2 ^ n from fun e ↦ h (Fin.ext e)]

/-- Figure 5 right circuit `ctrlDecShiftGates n` implements `rightShiftMat (2 ^ n)` under
`regEquivVertex n`. -/
theorem ctrlDecShift_eq_rightShiftMat (n : ℕ) (ψ : QubitSpace n) :
    regEquivVertex n (ctrlDecShiftUnitary n ψ) =
      euclidMatrixOp (rightShiftMat (2 ^ n)) (regEquivVertex n ψ) := by
  refine regEquivVertex_eq_of_ket (ctrlDecShiftUnitary n).toLinearMap _ (fun x ↦ ?_) ψ
  change regEquivVertex n (ctrlDecShiftUnitary n (ket x)) = _
  rw [ctrlDecShift_ket, regEquivVertex_ket, regEquivVertex_ket, Equiv.apply_symm_apply]
  ext i; simp only [euclidMatrixOp_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rightShiftMat_apply,
    bitVecEquivFin_val]
  have hiff : bitVecToNat x = (i.1 + 1) % 2 ^ n ↔
      i = ⟨(bitVecToNat x + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
    have hlt := bitVecToNat_lt x; have hp := pow_pos (by decide : 0 < 2) n
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ?_⟩
    · have h1 := congr_arg (fun t ↦ (t + (2 ^ n - 1)) % 2 ^ n) h
      rwa [Nat.mod_add_mod, show i.1 + 1 + (2 ^ n - 1) = i.1 + 2 ^ n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2, eq_comm] at h1
    · rw [h]; dsimp; rw [Nat.mod_add_mod,
        show bitVecToNat x + (2 ^ n - 1) + 1 = bitVecToNat x + 2 ^ n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  by_cases h : i = ⟨(bitVecToNat x + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr h)).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mp hc)).elim]

/-! ### 2. Cyclic transition matrix, `SimpleGraph.circulantGraph`, erratum, and eqs. 7.20–7.23 -/

/-- Corrected cyclic-walk transition matrix $P_{yx} = 1 / (N - a)$ if $(y - x) \bmod N \ge a$ and
$0$ otherwise (`qwalk.tex` eq. 7.20, correcting printed $1/\sqrt{N-a}$). -/
noncomputable def cyclicAvoidTransitionMat (N a : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.circulant fun k ↦ if a ≤ k.1 then ((N - a : ℕ) : ℝ)⁻¹ else 0
theorem cyclicAvoidTransitionMat_def (N a : ℕ) : cyclicAvoidTransitionMat N a =
    Matrix.circulant fun k ↦ if a ≤ k.1 then ((N - a : ℕ) : ℝ)⁻¹ else 0 := by
  rw [cyclicAvoidTransitionMat]
@[simp, grind =] theorem cyclicAvoidTransitionMat_apply (N a : ℕ) (y x : Fin N) :
    cyclicAvoidTransitionMat N a y x = if a ≤ (y - x).1 then ((N - a : ℕ) : ℝ)⁻¹ else 0 := by
  rw [cyclicAvoidTransitionMat_def, Matrix.circulant_apply]

/-- When $a < N$, `cyclicAvoidTransitionMat N a` is column-stochastic. -/
theorem isColumnStochastic_cyclicAvoidTransitionMat {N a : ℕ} (ha : a < N) :
    Matrix.IsColStochastic (cyclicAvoidTransitionMat N a) := by
  have _ : NeZero N := ⟨by omega⟩; rw [Matrix.isColStochastic_iff]
  refine ⟨fun y x ↦ by rw [cyclicAvoidTransitionMat_apply]; split_ifs <;> positivity, fun x ↦ ?_⟩
  simp_rw [cyclicAvoidTransitionMat_apply]
  rw [Fintype.sum_equiv (Equiv.subRight x)
    (fun y : Fin N ↦ if a ≤ (y - x).1 then ((N - a : ℕ) : ℝ)⁻¹ else 0)
    (fun k : Fin N ↦ if a ≤ k.1 then ((N - a : ℕ) : ℝ)⁻¹ else 0) fun _ ↦ rfl,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun k : Fin N ↦ a ≤ k.1) = (Finset.Ici ⟨a, ha⟩ : Finset (Fin N)) by
      ext k; simp [Fin.le_def],
    Fin.card_Ici, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Loop-free complete graph on `Fin N` realized via `SimpleGraph.circulantGraph`. -/
def completeLoopFreeCirculant (N : ℕ) [NeZero N] : SimpleGraph (Fin N) :=
  SimpleGraph.circulantGraph {k : Fin N | 1 ≤ k.1}
theorem completeLoopFreeCirculant_def (N : ℕ) [NeZero N] :
    completeLoopFreeCirculant N = SimpleGraph.circulantGraph {k : Fin N | 1 ≤ k.1} := by
  rw [completeLoopFreeCirculant]
theorem completeLoopFreeCirculant_adj {N : ℕ} [NeZero N] (u v : Fin N) :
    (completeLoopFreeCirculant N).Adj u v ↔ u ≠ v := by
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  rw [completeLoopFreeCirculant_def, SimpleGraph.circulantGraph_adj]
  exact ⟨huv, Or.inl (show 1 ≤ (u - v).1 by
    have : (u - v).1 ≠ 0 := fun e ↦ sub_ne_zero_of_ne huv (Fin.ext e); omega)⟩

/-- For $N > 1$, `graphTransitionMatrix` of `completeLoopFreeCirculant N` equals
`cyclicAvoidTransitionMat N 1`. -/
theorem graphTransitionMatrix_completeLoopFreeCirculant {N : ℕ} (hN : 1 < N) :
    let _ : NeZero N := ⟨by omega⟩
    let _ : DecidableRel (completeLoopFreeCirculant N).Adj := Classical.decRel _
    graphTransitionMatrix (completeLoopFreeCirculant N) = cyclicAvoidTransitionMat N 1 := by
  have _ : NeZero N := ⟨by omega⟩
  let _ : DecidableRel (completeLoopFreeCirculant N).Adj := Classical.decRel _
  ext y x
  have hdeg : (completeLoopFreeCirculant N).degree x = N - 1 := by
    rw [← (completeLoopFreeCirculant N).card_neighborFinset_eq_degree, show
        (completeLoopFreeCirculant N).neighborFinset x = Finset.univ.erase x from by
        ext z; simp [SimpleGraph.mem_neighborFinset, completeLoopFreeCirculant_adj, ne_comm],
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
  have hiff : (completeLoopFreeCirculant N).Adj y x ↔ 1 ≤ (y - x).1 := by
    rw [completeLoopFreeCirculant_adj]
    exact ⟨fun h ↦ by have : (y - x).1 ≠ 0 := fun e ↦ h (sub_eq_zero.mp (Fin.ext e)); omega,
      fun h heq ↦ by subst heq; simp at h⟩
  rw [graphTransitionMatrix_apply, hdeg, SimpleGraph.adjMatrix_apply,
    cyclicAvoidTransitionMat_apply]
  by_cases h : 1 ≤ (y - x).1
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, one_div]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, zero_div]

/-- For any symmetric non-zero offset set `S` on `Fin N`, the random-walk transition matrix of
`SimpleGraph.circulantGraph S` is a column-stochastic circulant matrix. -/
theorem graphTransitionMatrix_circulantGraph {N : ℕ} [NeZero N] (S : Set (Fin N))
    [DecidablePred (· ∈ S)] (h0 : (0 : Fin N) ∉ S) (hsym : ∀ k : Fin N, -k ∈ S ↔ k ∈ S)
    (hne : ∃ k : Fin N, k ∈ S) :
    ∃ d : ℕ, 0 < d ∧
      graphTransitionMatrix (SimpleGraph.circulantGraph S) =
        Matrix.circulant (fun k : Fin N ↦ if k ∈ S then (d : ℝ)⁻¹ else 0) ∧
      Matrix.IsColStochastic (graphTransitionMatrix (SimpleGraph.circulantGraph S)) := by
  let d : ℕ := (Finset.univ.filter fun k : Fin N ↦ k ∈ S).card
  have hd_pos : 0 < d := Finset.card_pos.mpr (by obtain ⟨k, hk⟩ := hne; exact ⟨k, by simp [hk]⟩)
  have hdeg (x : Fin N) : (SimpleGraph.circulantGraph S).degree x = d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y - x) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun k hk ↦ ⟨k + x, ?_, add_sub_cancel_right k x⟩)
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.circulantGraph_adj] at hy
      exact hy.2.elim (fun h1 ↦ by simp [(hsym (y - x)).mp (by simpa [neg_sub] using h1)])
        fun h2 ↦ by simp [h2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.circulantGraph_adj]
      exact ⟨fun heq ↦ h0 (by rwa [← add_sub_cancel_right k x, ← heq, sub_self] at hk),
        Or.inr (by simpa [add_sub_cancel_right] using hk)⟩
  refine ⟨d, hd_pos, ?_, isColumnStochastic_graphTransitionMatrix _ fun x ↦ hdeg x ▸ hd_pos⟩
  have hiff (y x : Fin N) : (SimpleGraph.circulantGraph S).Adj y x ↔ y - x ∈ S := by
    rw [SimpleGraph.circulantGraph_adj]
    exact ⟨fun h ↦ h.2.elim id fun hxy ↦ (hsym (y - x)).mp (by simpa [neg_sub] using hxy),
      fun h ↦ ⟨fun heq ↦ h0 (by simpa [heq] using h), Or.inl h⟩⟩
  ext y x; rw [graphTransitionMatrix_apply, hdeg x, SimpleGraph.adjMatrix_apply,
    Matrix.circulant_apply]
  by_cases h : y - x ∈ S
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc ((hiff y x).mpr h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, one_div]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h ((hiff y x).mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, zero_div]

/-- Printed eq. (7.20) matrix of `qwalk.tex` with entry $1/\sqrt{N - a}$ instead of
$1/(N - a)$. -/
noncomputable def cyclicAvoidSqrtPrintedMat (N a : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.circulant fun k ↦ if a ≤ k.1 then (Real.sqrt ((N - a : ℕ) : ℝ))⁻¹ else 0
theorem cyclicAvoidSqrtPrintedMat_def (N a : ℕ) : cyclicAvoidSqrtPrintedMat N a =
    Matrix.circulant fun k ↦ if a ≤ k.1 then (Real.sqrt ((N - a : ℕ) : ℝ))⁻¹ else 0 := by
  rw [cyclicAvoidSqrtPrintedMat]
@[simp, grind =] theorem cyclicAvoidSqrtPrintedMat_apply (N a : ℕ) (y x : Fin N) :
    cyclicAvoidSqrtPrintedMat N a y x =
      if a ≤ (y - x).1 then (Real.sqrt ((N - a : ℕ) : ℝ))⁻¹ else 0 := by
  rw [cyclicAvoidSqrtPrintedMat_def, Matrix.circulant_apply]

/-- Erratum witness for `qwalk.tex` eq. (7.20): for $N = 4, a = 1$, column $0$ sums to
$\sqrt{3} \ne 1$, so `cyclicAvoidSqrtPrintedMat 4 1` is not column-stochastic. -/
theorem cyclicAvoidSqrtPrintedMat_not_colStochastic :
    ¬ Matrix.IsColStochastic (cyclicAvoidSqrtPrintedMat 4 1) := by
  intro h
  have hcol : ∑ y : Fin 4, cyclicAvoidSqrtPrintedMat 4 1 y 0 = Real.sqrt 3 := by
    rw [Fin.sum_univ_four]; simp only [cyclicAvoidSqrtPrintedMat_apply, sub_zero]
    simp only [show ¬ 1 ≤ (0 : Fin 4).1 by decide, show 1 ≤ (1 : Fin 4).1 by decide,
      show 1 ≤ (2 : Fin 4).1 by decide, show 1 ≤ (3 : Fin 4).1 by decide, ↓reduceIte, zero_add]
    norm_num; field_simp [(Real.sqrt_ne_zero'.mpr (by norm_num) : Real.sqrt 3 ≠ 0)]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsq : Real.sqrt 3 ^ 2 = 1 ^ 2 := congr_arg (· ^ 2) (hcol ▸ h.sum_col 0)
  rw [Real.sq_sqrt (by norm_num), one_pow] at hsq; norm_num at hsq

/-- Uniform vertex superposition $|h\rangle = N^{-1/2} \sum_{y \in \mathrm{Fin}\,N} |y\rangle$. -/
noncomputable def uniformVertexKet (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
theorem uniformVertexKet_def (N : ℕ) :
    uniformVertexKet N = WithLp.toLp 2 fun _ ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
  rw [uniformVertexKet]
@[simp, grind =] theorem uniformVertexKet_apply (N : ℕ) (y : Fin N) :
    (uniformVertexKet N).ofLp y = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) := by
  rw [uniformVertexKet_def, WithLp.ofLp_toLp]

/-- Non-neighbor superposition $|v^{(x)}\rangle = a^{-1/2} \sum_{i=0}^{a-1}
|(x + i) \bmod N\rangle$ (`qwalk.tex` eq. 7.21). -/
noncomputable def cyclicComplVec (N a : ℕ) (x : Fin N) : EuclideanSpace ℂ (Fin N) :=
  (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • ∑ i : Fin a,
    EuclideanSpace.single (⟨(x.1 + i.1) % N, Nat.mod_lt _ (Fin.pos x)⟩ : Fin N) 1
theorem cyclicComplVec_def (N a : ℕ) (x : Fin N) :
    cyclicComplVec N a x = (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • ∑ i : Fin a,
      EuclideanSpace.single (⟨(x.1 + i.1) % N, Nat.mod_lt _ (Fin.pos x)⟩ : Fin N) 1 := by
  rw [cyclicComplVec]
theorem cyclicComplVec_apply {N a : ℕ} (ha : a ≤ N) (x y : Fin N) :
    (cyclicComplVec N a x).ofLp y =
      if (y - x).1 < a then (((Real.sqrt a)⁻¹ : ℝ) : ℂ) else 0 := by
  have hmod_iff (i : Fin a) :
      (⟨(x.1 + i.1) % N, Nat.mod_lt _ (Fin.pos x)⟩ : Fin N) = y ↔ i.1 = (y - x).1 := by
    rw [Fin.ext_iff, Fin.sub_def]; have := i.2; have := y.2; have := x.2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congr_arg (fun t ↦ (t + (N - x.1)) % N) h
      dsimp at h1; rw [Nat.mod_add_mod, show x.1 + i.1 + (N - x.1) = i.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; rw [h1, add_comm y.1 (N - x.1)]
    · rw [h]; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show x.1 + (N - x.1 + y.1) = y.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
  simp only [cyclicComplVec_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.ofLp_single, Pi.single_apply, eq_comm (a := y)]
  by_cases hlt : (y - x).1 < a
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim,
      Finset.sum_eq_single_of_mem ⟨(y - x).1, hlt⟩ (Finset.mem_univ _)]
    · simp [(hmod_iff ⟨(y - x).1, hlt⟩).mpr rfl]
    · intro i _ hne; exact ite_eq_right_iff.mpr fun e ↦ (hne (Fin.ext ((hmod_iff i).mp e))).elim
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hlt hc).elim, Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun e ↦ (hlt ((hmod_iff i).mp e ▸ i.2)).elim, mul_zero]

/-- Neighbor state decomposition (`qwalk.tex` eq. 7.22) on `szegedyPhi`. -/
theorem szegedyPhi_cyclicAvoidTransitionMat {N a : ℕ} (ha : a < N) (x : Fin N) :
    szegedyPhi (cyclicAvoidTransitionMat N a) x =
      ((Real.sqrt ((N : ℝ) / ((N - a : ℕ) : ℝ)) : ℝ) : ℂ) • uniformVertexKet N -
        ((Real.sqrt ((a : ℝ) / ((N - a : ℕ) : ℝ)) : ℝ) : ℂ) • cyclicComplVec N a x := by
  have hmul (r : ℝ) (hr : 0 < r) : Real.sqrt (r / ((N - a : ℕ) : ℝ)) * (Real.sqrt r)⁻¹ =
      Real.sqrt (((N - a : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_div hr.le, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hr), one_mul, Real.sqrt_inv]
  ext y; rw [szegedyPhi_apply, cyclicAvoidTransitionMat_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.smul_apply, uniformVertexKet_apply, cyclicComplVec_apply ha.le, smul_eq_mul, smul_eq_mul]
  by_cases hyx : a ≤ (y - x).1
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hyx).elim), ite_eq_right_iff.mpr (fun _ ↦ by omega),
      mul_zero, sub_zero, ← Complex.ofReal_mul, hmul N (Nat.cast_pos.mpr (by omega))]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hyx hc).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc (by omega)).elim), ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hmul N (Nat.cast_pos.mpr (by omega)),
      hmul a (Nat.cast_pos.mpr (by omega)), sub_self, Real.sqrt_zero, Complex.ofReal_zero]

/-- Edge state decomposition (`qwalk.tex` eq. 7.22):
$|\psi^{(x)}\rangle = |x\rangle \otimes (\sqrt{\frac{N}{N-a}}|h\rangle -
\sqrt{\frac{a}{N-a}}|v^{(x)}\rangle)$. -/
theorem szegedyEdgeState_cyclicAvoidTransitionMat {N a : ℕ} (ha : a < N) (x : Fin N) :
    szegedyEdgeState (cyclicAvoidTransitionMat N a) x =
      prodKet (EuclideanSpace.single x 1)
        (((Real.sqrt ((N : ℝ) / ((N - a : ℕ) : ℝ)) : ℝ) : ℂ) • uniformVertexKet N -
          ((Real.sqrt ((a : ℝ) / ((N - a : ℕ) : ℝ)) : ℝ) : ℂ) • cyclicComplVec N a x) := by
  rw [szegedyEdgeState_def, szegedyPhi_cyclicAvoidTransitionMat ha]

theorem edgeProdOp_id_id {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] :
    edgeProdOp (LinearMap.id : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
      (LinearMap.id : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) = LinearMap.id := by
  rw [← euclidMatrixOp_one (ι := V), ← euclidMatrixOp_one (ι := W), ← euclidMatrixOp_kronecker,
    Matrix.one_kronecker_one, euclidMatrixOp_one]

private lemma edgeProdOp_add_right {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B₁ B₂ : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    edgeProdOp A (B₁ + B₂) = edgeProdOp A B₁ + edgeProdOp A B₂ := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨_, _⟩
  simp [edgeProdOp_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Circulant Szegedy diffusion expansion (`qwalk.tex` eq. 7.23, `eq:diffuser_circulant`). -/
theorem szegedyDiffuser_cyclicAvoidTransitionMat {N a : ℕ} (ha0 : 0 < a) (ha : a < N) :
    szegedyDiffuser (cyclicAvoidTransitionMat N a) =
      (((2 * (N : ℝ) / ((N - a : ℕ) : ℝ) : ℝ) : ℂ) •
          edgeProdOp LinearMap.id (ketBra (uniformVertexKet N) (uniformVertexKet N)) -
          LinearMap.id) +
        ∑ x : Fin N, (((2 * (a : ℝ) / ((N - a : ℕ) : ℝ) : ℝ) : ℂ) •
          edgeProdOp (ketBra (EuclideanSpace.single x 1) (EuclideanSpace.single x 1))
            (-((Real.sqrt ((N : ℝ) / (a : ℝ)) : ℝ) : ℂ) •
                (ketBra (cyclicComplVec N a x) (uniformVertexKet N) +
                  ketBra (uniformVertexKet N) (cyclicComplVec N a x)) +
              ketBra (cyclicComplVec N a x) (cyclicComplVec N a x))) := by
  have h1 : 2 * Real.sqrt ((N : ℝ) / ((N - a : ℕ) : ℝ)) ^ 2 =
      2 * (N : ℝ) / ((N - a : ℕ) : ℝ) := by rw [Real.sq_sqrt (by positivity)]; ring
  have h2 : 2 * Real.sqrt ((a : ℝ) / ((N - a : ℕ) : ℝ)) ^ 2 =
      2 * (a : ℝ) / ((N - a : ℕ) : ℝ) := by rw [Real.sq_sqrt (by positivity)]; ring
  have h12 : 2 * Real.sqrt ((N : ℝ) / ((N - a : ℕ) : ℝ)) *
      Real.sqrt ((a : ℝ) / ((N - a : ℕ) : ℝ)) =
      2 * (a : ℝ) / ((N - a : ℕ) : ℝ) * Real.sqrt ((N : ℝ) / (a : ℝ)) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), show (N : ℝ) / ((N - a : ℕ) : ℝ) *
        ((a : ℝ) / ((N - a : ℕ) : ℝ)) = ((a : ℝ) / ((N - a : ℕ) : ℝ)) ^ 2 *
          ((N : ℝ) / (a : ℝ)) by field_simp [(Nat.cast_pos.mpr ha0).ne',
            (Nat.cast_pos.mpr (by omega : 0 < N - a)).ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hkb (α β : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
      (2 : ℂ) • ketBra ((α : ℂ) • u - (β : ℂ) • v) ((α : ℂ) • u - (β : ℂ) • v) =
        ((2 * α ^ 2 : ℝ) : ℂ) • ketBra u u +
          (-((2 * α * β : ℝ) : ℂ) • (ketBra v u + ketBra u v) +
            ((2 * β ^ 2 : ℝ) : ℂ) • ketBra v v) := by
    ext φ z; simp only [LinearMap.smul_apply, LinearMap.add_apply, ketBra_apply, inner_sub_left,
      inner_smul_left, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.conj_ofReal]; push_cast; ring
  rw [szegedyDiffuser_eq_sum_prodOp]
  simp_rw [szegedyPhi_cyclicAvoidTransitionMat ha, hkb, h1, h2, h12, edgeProdOp_sub_right]
  simp only [Complex.ofReal_mul, ← smul_smul, neg_smul, ← smul_neg, ← smul_add,
    edgeProdOp_add_right, edgeProdOp_smul_right, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← edgeProdOp_sum_left, sum_ketBra_single]
  rw [edgeProdOp_id_id, add_sub_right_comm]

/-! ### 3. Loke–Wang diagonalization (`qwalk.tex` eq. 7.24) -/

theorem edgeProdOp_prodKet {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) (u : EuclideanSpace ℂ V)
    (v : EuclideanSpace ℂ W) : edgeProdOp A B (prodKet u v) = prodKet (A u) (B v) := by
  ext ⟨x', y'⟩
  have hAu : (A u).ofLp x' = ∑ x : V, u.ofLp x * (A (EuclideanSpace.single x 1)).ofLp x' := by
    conv_lhs => rw [show u = ∑ x : V, u.ofLp x • EuclideanSpace.single x 1 by
      ext x; simp [WithLp.ofLp_sum, Pi.single_apply], map_sum]
    simp [WithLp.ofLp_sum, map_smul]
  have hBv : (B v).ofLp y' = ∑ y : W, v.ofLp y * (B (EuclideanSpace.single y 1)).ofLp y' := by
    conv_lhs => rw [show v = ∑ y : W, v.ofLp y • EuclideanSpace.single y 1 by
      ext y; simp [WithLp.ofLp_sum, Pi.single_apply], map_sum]
    simp [WithLp.ofLp_sum, map_smul]
  rw [edgeProdOp_apply, prodKet_apply, hAu, hBv, Finset.sum_mul]
  simp_rw [Finset.mul_sum, prodKet_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem edgeProdOp_comp {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A₁ A₂ : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B₁ B₂ : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    (edgeProdOp A₁ B₁).comp (edgeProdOp A₂ B₂) = edgeProdOp (A₁.comp A₂) (B₁.comp B₂) := by
  refine LinearMap.ext fun ψ ↦ ?_
  have hψ : ψ = ∑ p : V × W, ψ.ofLp p • prodKet (EuclideanSpace.single p.1 1)
      (EuclideanSpace.single p.2 1) := by
    ext ⟨a, b⟩; simp [WithLp.ofLp_sum, prodKet_single_one, Pi.single_apply]
  (conv_lhs => rw [hψ, map_sum]); conv_rhs => rw [hψ, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [map_smul, LinearMap.comp_apply, edgeProdOp_prodKet]

/-- Tensor product of unitary `LinearIsometryEquiv` operators on `EuclideanSpace ℂ (V × W)`. -/
noncomputable def edgeProdUnitary {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) :
    EuclideanSpace ℂ (V × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V × W) :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (edgeProdOp A.toLinearMap B.toLinearMap)
      (edgeProdOp A.symm.toLinearMap B.symm.toLinearMap)
      (by rw [edgeProdOp_comp, show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id from
            LinearMap.ext A.apply_symm_apply, show B.toLinearMap.comp B.symm.toLinearMap =
            LinearMap.id from LinearMap.ext B.apply_symm_apply, edgeProdOp_id_id])
      (by rw [edgeProdOp_comp, show A.symm.toLinearMap.comp A.toLinearMap = LinearMap.id from
            LinearMap.ext A.symm_apply_apply, show B.symm.toLinearMap.comp B.toLinearMap =
            LinearMap.id from LinearMap.ext B.symm_apply_apply, edgeProdOp_id_id]))
    fun ψ φ ↦ by
      have hexp (χ : EuclideanSpace ℂ (V × W)) : χ = ∑ p : V × W,
          χ.ofLp p • prodKet (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) := by
        ext ⟨a, b⟩; simp [WithLp.ofLp_sum, prodKet_single_one, Pi.single_apply]
      change ⟪edgeProdOp A.toLinearMap B.toLinearMap ψ,
        edgeProdOp A.toLinearMap B.toLinearMap φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
      conv_lhs => rw [hexp ψ, hexp φ, map_sum, map_sum, sum_inner]
      conv_rhs => rw [hexp ψ, hexp φ, sum_inner]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, edgeProdOp_prodKet,
        inner_prodKet, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
        A.inner_map_map, B.inner_map_map]
@[simp] theorem edgeProdUnitary_apply {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (ψ : EuclideanSpace ℂ (V × W)) :
    edgeProdUnitary A B ψ = edgeProdOp A.toLinearMap B.toLinearMap ψ := by
  rw [edgeProdUnitary]; rfl
@[simp] theorem edgeProdUnitary_symm_apply {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (ψ : EuclideanSpace ℂ (V × W)) :
    (edgeProdUnitary A B).symm ψ = edgeProdOp A.symm.toLinearMap B.symm.toLinearMap ψ := by
  rw [edgeProdUnitary]; rfl

/-- Controlled-shift bijection `(x, y) ↦ (x, y - x)` on `Fin N × Fin N`. -/
def shiftFinEquiv : (N : ℕ) → (Fin N × Fin N) ≃ (Fin N × Fin N)
  | 0 => Equiv.refl _
  | _ + 1 =>
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun p ↦ (p.1, p.2 + p.1)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }

/-- Unitary controlled-shift operator $\sum_{x \in \mathrm{Fin}\,N} |x\rangle\langle x| \otimes
(R_{\mathrm{eq7.2}})^{x.1}$. -/
noncomputable def ctrlRightShiftUnitary (N : ℕ) : EdgeSpace (Fin N) ≃ₗᵢ[ℂ] EdgeSpace (Fin N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (shiftFinEquiv N)
theorem ctrlRightShiftUnitary_def (N : ℕ) :
    ctrlRightShiftUnitary N = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (shiftFinEquiv N) := by
  rw [ctrlRightShiftUnitary]

theorem euclidMatrixOp_rightShiftMat_pow_apply (N : ℕ) :
    ∀ (k : ℕ) (ψ : EuclideanSpace ℂ (Fin N)) (y : Fin N),
      (euclidMatrixOp (rightShiftMat N ^ k) ψ).ofLp y =
        ψ.ofLp ⟨(y.1 + k) % N, Nat.mod_lt _ (Fin.pos y)⟩
  | 0, ψ, y => by simp [Nat.mod_eq_of_lt y.2]
  | k + 1, ψ, y => by
    rw [pow_succ, euclidMatrixOp_mul, LinearMap.comp_apply,
      euclidMatrixOp_rightShiftMat_pow_apply N k]
    have hsingle (z : Fin N) : (euclidMatrixOp (rightShiftMat N) ψ).ofLp z =
        ψ.ofLp ⟨(z.1 + 1) % N, Nat.mod_lt _ (Fin.pos z)⟩ := by
      rw [euclidMatrixOp_apply,
        Finset.sum_eq_single_of_mem ⟨(z.1 + 1) % N, Nat.mod_lt _ (Fin.pos z)⟩ (Finset.mem_univ _)]
      · simp
      · intro j _ hne; rw [rightShiftMat_apply]
        simp [show j.1 ≠ (z.1 + 1) % N from fun e ↦ hne (Fin.ext e)]
    rw [hsingle]; exact congr_arg ψ.ofLp (Fin.ext (by simp [Nat.mod_add_mod, add_assoc]))

private lemma sum_edgeProdOp_ketBra_apply {N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))
    (ψ : EdgeSpace (Fin N)) (a b : Fin N) :
    ((∑ x : Fin N, edgeProdOp (ketBra (EuclideanSpace.single x 1) (EuclideanSpace.single x 1))
      (F x)) ψ).ofLp (a, b) = ∑ q : Fin N, (F a (EuclideanSpace.single q 1)).ofLp b *
        ψ.ofLp (a, q) := by
  rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [edgeProdOp_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [ketBra_apply]
    · intro p _ hp; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [ketBra_apply, EuclideanSpace.inner_single_left, hp.symm]
  · intro x _ hx; rw [edgeProdOp_apply]; exact Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [ketBra_apply, hx.symm]

@[simp] theorem ctrlRightShiftUnitary_apply (N : ℕ) (ψ : EdgeSpace (Fin N)) :
    ctrlRightShiftUnitary N ψ =
      (∑ x : Fin N, edgeProdOp (ketBra (EuclideanSpace.single x 1) (EuclideanSpace.single x 1))
        (euclidMatrixOp (rightShiftMat N ^ x.1))) ψ := by
  cases N with
  | zero => ext ⟨a, _⟩; exact a.elim0
  | succ m =>
    ext ⟨a, b⟩; change ψ.ofLp (a, b + a) = _
    have hy : (⟨(b.1 + a.1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = b + a :=
      Fin.ext (by simp [Fin.val_add])
    rw [sum_edgeProdOp_ketBra_apply, Finset.sum_eq_single_of_mem (b + a) (Finset.mem_univ _)]
    · rw [euclidMatrixOp_rightShiftMat_pow_apply, PiLp.ofLp_single, Pi.single_apply]; simp [hy]
    · intro q _ hq
      rw [euclidMatrixOp_rightShiftMat_pow_apply, PiLp.ofLp_single, Pi.single_apply]
      simp [show (⟨(b.1 + a.1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) ≠ q from
        fun e ↦ hq (hy.symm.trans e).symm]

@[simp] theorem ctrlRightShiftUnitary_symm_apply (N : ℕ) (ψ : EdgeSpace (Fin N)) :
    (ctrlRightShiftUnitary N).symm ψ =
      (∑ x : Fin N, edgeProdOp (ketBra (EuclideanSpace.single x 1) (EuclideanSpace.single x 1))
        (euclidMatrixOp (leftShiftMat N ^ x.1))) ψ := by
  cases N with
  | zero => ext ⟨a, _⟩; exact a.elim0
  | succ m =>
    have hleft (a b : Fin (m + 1)) (φ : EuclideanSpace ℂ (Fin (m + 1))) :
        (euclidMatrixOp (leftShiftMat (m + 1) ^ a.1) φ).ofLp b = φ.ofLp (b - a) := by
      have h1 : (euclidMatrixOp (rightShiftMat (m + 1) ^ a.1)
          (euclidMatrixOp (leftShiftMat (m + 1) ^ a.1) φ)).ofLp (b - a) = φ.ofLp (b - a) := by
        rw [← LinearMap.comp_apply, ← euclidMatrixOp_mul, ← Commute.mul_pow
            (show Commute (rightShiftMat (m + 1)) (leftShiftMat (m + 1)) from
              (rightShiftMat_mul_leftShiftMat _).trans (leftShiftMat_mul_rightShiftMat _).symm),
          rightShiftMat_mul_leftShiftMat, one_pow, euclidMatrixOp_one, LinearMap.id_apply]
      rw [euclidMatrixOp_rightShiftMat_pow_apply] at h1
      rwa [show (⟨((b - a).1 + a.1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = b from
        Fin.ext (by simp only [Fin.sub_def]; have := a.2; have := b.2; rw [Nat.mod_add_mod,
          show m + 1 - a.1 + b.1 + a.1 = b.1 + (m + 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt b.2])] at h1
    ext ⟨a, b⟩; rw [ctrlRightShiftUnitary_def, LinearIsometryEquiv.piLpCongrLeft_symm]
    change ψ.ofLp (a, b - a) = _
    rw [sum_edgeProdOp_ketBra_apply, Finset.sum_eq_single_of_mem (b - a) (Finset.mem_univ _)]
    · simp [hleft]
    · intro q _ hq; simp [hleft, hq.symm]

/-- Loke–Wang diagonalizer $U^{(t)} = (I \otimes K^\dagger) \circ \sum_{x \in \mathrm{Fin}\,N}
|x\rangle\langle x| \otimes (R_{\mathrm{eq7.2}})^{x.1}$ (`qwalk.tex` eq. 7.24). -/
noncomputable def lokeWangUt (N : ℕ)
    (K : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    EdgeSpace (Fin N) ≃ₗᵢ[ℂ] EdgeSpace (Fin N) :=
  (ctrlRightShiftUnitary N).trans (edgeProdUnitary (.refl ℂ _) K.symm)
theorem lokeWangUt_def (N : ℕ) (K : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) :
    lokeWangUt N K = (ctrlRightShiftUnitary N).trans (edgeProdUnitary (.refl ℂ _) K.symm) := by
  rw [lokeWangUt]
@[simp] theorem lokeWangUt_apply (N : ℕ)
    (K : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) (ψ : EdgeSpace (Fin N)) :
    lokeWangUt N K ψ = edgeProdUnitary (.refl ℂ _) K.symm (ctrlRightShiftUnitary N ψ) := by
  rw [lokeWangUt_def, LinearIsometryEquiv.trans_apply]
@[simp] theorem lokeWangUt_symm_apply (N : ℕ)
    (K : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)) (ψ : EdgeSpace (Fin N)) :
    (lokeWangUt N K).symm ψ =
      (ctrlRightShiftUnitary N).symm (edgeProdUnitary (.refl ℂ _) K ψ) := by
  apply (lokeWangUt N K).injective
  rw [LinearIsometryEquiv.apply_symm_apply, lokeWangUt_apply,
    LinearIsometryEquiv.apply_symm_apply, edgeProdUnitary_apply, edgeProdUnitary_apply,
    ← LinearMap.comp_apply, edgeProdOp_comp]; simp [edgeProdOp_id_id]

private lemma rightShift_szegedyPhi_circulant {N : ℕ} [NeZero N] (v : Fin N → ℝ) (x : Fin N) :
    euclidMatrixOp (rightShiftMat N ^ x.1) (szegedyPhi (Matrix.circulant v) x) =
      szegedyPhi (Matrix.circulant v) 0 := by
  ext y; rw [euclidMatrixOp_rightShiftMat_pow_apply, szegedyPhi_apply, szegedyPhi_apply,
    Matrix.circulant_apply, Matrix.circulant_apply, sub_zero,
    show (⟨(y.1 + x.1) % N, Nat.mod_lt _ (Fin.pos y)⟩ : Fin N) - x = y from Fin.ext (by
      rw [Fin.sub_def]; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show N - x.1 + (y.1 + x.1) = y.1 + N by have := x.2; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt y.2])]

/-- Eq. (7.24) (`eq:Ud_circulant_rewrite`): for any circulant matrix `P = Matrix.circulant v` and
any unitary `K` mapping $|b\rangle \mapsto |\phi^{(0)}\rangle$,
$U^{(t)} U^{(d)} U^{(t)\dagger} = I \otimes (2|b\rangle\langle b| - I)$. -/
theorem lokeWangUt_conj_szegedyDiffuser {N : ℕ} [NeZero N] (v : Fin N → ℝ) (b : Fin N)
    (K : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (hK : K (EuclideanSpace.single b 1) = szegedyPhi (Matrix.circulant v) 0) :
    (lokeWangUt N K).toLinearMap.comp
        ((szegedyDiffuser (Matrix.circulant v)).comp (lokeWangUt N K).symm.toLinearMap) =
      edgeProdOp LinearMap.id ((2 : ℂ) • ketBra (EuclideanSpace.single b 1)
        (EuclideanSpace.single b 1) - LinearMap.id) := by
  have hU_edge (x : Fin N) :
      lokeWangUt N K (szegedyEdgeState (Matrix.circulant v) x) = edgeKet x b := by
    rw [lokeWangUt_apply, ctrlRightShiftUnitary_apply, szegedyEdgeState_def, LinearMap.sum_apply]
    simp only [edgeProdOp_prodKet, ketBra_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      (fun z _ hzx ↦ by ext ⟨_, _⟩; simp [hzx])]
    simp only [↓reduceIte, one_smul, rightShift_szegedyPhi_circulant, edgeProdUnitary_apply,
      edgeProdOp_prodKet]; simp [← hK, edgeKet_eq_prodKet]
  have hconj_kb (u : EdgeSpace (Fin N)) : (lokeWangUt N K).toLinearMap.comp
      ((ketBra u u).comp (lokeWangUt N K).symm.toLinearMap) =
      ketBra (lokeWangUt N K u) (lokeWangUt N K u) := by
    ext ψ ⟨a, c⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, ketBra_apply,
      ← (lokeWangUt N K).inner_map_map u _, (lokeWangUt N K).apply_symm_apply, map_smul]
  have hsum_comp (F : Fin N → EdgeSpace (Fin N) →ₗ[ℂ] EdgeSpace (Fin N))
      (G : EdgeSpace (Fin N) →ₗ[ℂ] EdgeSpace (Fin N)) :
      (∑ x, F x).comp G = ∑ x, (F x).comp G := by ext ψ ⟨_, _⟩; simp [LinearMap.sum_apply]
  have hcomp_sum (G : EdgeSpace (Fin N) →ₗ[ℂ] EdgeSpace (Fin N))
      (F : Fin N → EdgeSpace (Fin N) →ₗ[ℂ] EdgeSpace (Fin N)) :
      G.comp (∑ x, F x) = ∑ x, G.comp (F x) := by
    ext ψ ⟨_, _⟩; simp [LinearMap.sum_apply, map_sum]
  rw [szegedyDiffuser_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
    show (lokeWangUt N K).toLinearMap.comp (lokeWangUt N K).symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun ψ ↦ (lokeWangUt N K).apply_symm_apply ψ, LinearMap.smul_comp,
    LinearMap.comp_smul, hsum_comp, hcomp_sum]
  simp_rw [hconj_kb, hU_edge, edgeKet_eq_prodKet, ← edgeProdOp_ketBra, edgeProdOp_sub_right,
    edgeProdOp_smul_right]
  rw [← edgeProdOp_sum_left, sum_ketBra_single, edgeProdOp_id_id]

/-- Equivalent factorization
$U^{(d)} = U^{(t)\dagger} (I \otimes (2|b\rangle\langle b| - I)) U^{(t)}$
(`qwalk.tex` eq. 7.24). -/
theorem szegedyDiffuser_eq_lokeWangUt_conj {N : ℕ} [NeZero N] (v : Fin N → ℝ) (b : Fin N)
    (K : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (hK : K (EuclideanSpace.single b 1) = szegedyPhi (Matrix.circulant v) 0) :
    szegedyDiffuser (Matrix.circulant v) =
      (lokeWangUt N K).symm.toLinearMap.comp
        ((edgeProdOp LinearMap.id ((2 : ℂ) • ketBra (EuclideanSpace.single b 1)
          (EuclideanSpace.single b 1) - LinearMap.id)).comp (lokeWangUt N K).toLinearMap) := by
  rw [← lokeWangUt_conj_szegedyDiffuser v b K hK]; ext ψ ⟨a, c⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]

end Papers.arxiv_2104_11396
