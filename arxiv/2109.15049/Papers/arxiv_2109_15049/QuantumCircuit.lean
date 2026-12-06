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
import Papers.arxiv_2109_15049.QuantumCircuitPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Circuits for `QEncrypt` and `QDecrypt`

This module formalizes the complete `QEncrypt` (Steps 1–3) and `QDecrypt` (Steps 1–10) quantum
circuits and proves their exact unentangled unitary correctness on computational basis states and
arbitrary quantum superpositions (`main.tex:317–358`, `main.tex:450–501`).

## Main definitions

* `Papers.arxiv_2109_15049.zeroMultiControlledNotPerm`: Step 3.2 0-controlled multi-NOT
  permutation on `(1 + L)` qubits.
* `Papers.arxiv_2109_15049.qEncrypt1Circuit`, `Papers.arxiv_2109_15049.qEncrypt1State`:
  the 1-qubit `QEncrypt` quantum circuit and register layout.
* `Papers.arxiv_2109_15049.qDecrypt1Circuit`, `Papers.arxiv_2109_15049.qDecrypt1State`:
  the 10-step 1-qubit `QDecrypt` quantum circuit and register layout.

## Main results

* `Papers.arxiv_2109_15049.qEncrypt1Circuit_eval_ket`,
  `Papers.arxiv_2109_15049.qEncrypt1Circuit_eval_superposition`: exact unentangled encryption.
* `Papers.arxiv_2109_15049.qDecrypt1Circuit_eval_ket`,
  `Papers.arxiv_2109_15049.qDecrypt1Circuit_eval_superposition`: exact unentangled decryption.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Quantum
open scoped BigOperators

/-! ### Wire Embeddings for `QEncrypt` and `QDecrypt` -/

private def encStep1Emb (L : ℕ) : Fin (1 + L) ↪ Fin (1 + 3 * L) where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem encStep1Emb_val (L : ℕ) (i : Fin (1 + L)) : (encStep1Emb L i).val = i.val := rfl

private def encStep2Emb (L : ℕ) : Fin (L + L) ↪ Fin (1 + 3 * L) where
  toFun i := if h : i.val < L then ⟨1 + L + i.val, by omega⟩ else ⟨1 + (i.val - L), by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem encStep2Emb_val (L : ℕ) (i : Fin (L + L)) :
    (encStep2Emb L i).val = if i.val < L then 1 + L + i.val else 1 + (i.val - L) := by
  change (if h : i.val < L then (⟨1 + L + i.val, _⟩ : Fin (1 + 3 * L))
    else ⟨1 + (i.val - L), _⟩).val = _
  split_ifs <;> rfl

private def encXorEmb (L : ℕ) : Fin (2 * L) ↪ Fin (1 + 3 * L) where
  toFun i := if h : i.val < L then ⟨1 + 2 * L + i.val, by omega⟩ else ⟨1 + (i.val - L), by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem encXorEmb_val (L : ℕ) (i : Fin (2 * L)) :
    (encXorEmb L i).val = if i.val < L then 1 + 2 * L + i.val else 1 + (i.val - L) := by
  change (if h : i.val < L then (⟨1 + 2 * L + i.val, _⟩ : Fin (1 + 3 * L))
    else ⟨1 + (i.val - L), _⟩).val = _
  split_ifs <;> rfl

private def decEmbYC (L : ℕ) : Fin (L + L) ↪ Fin (5 * L + 2) where
  toFun i := if h : i.val < L then ⟨2 * L + 2 + i.val, by omega⟩ else ⟨i.val - L, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem decEmbYC_val (L : ℕ) (i : Fin (L + L)) :
    (decEmbYC L i).val = if i.val < L then 2 * L + 2 + i.val else i.val - L := by
  change (if h : i.val < L then (⟨2 * L + 2 + i.val, _⟩ : Fin (5 * L + 2))
    else ⟨i.val - L, _⟩).val = _
  split_ifs <;> rfl

private def decEmbH2C (L : ℕ) : Fin (L + (L + 1)) ↪ Fin (5 * L + 2) where
  toFun i := if h : i.val < L then ⟨3 * L + 2 + i.val, by omega⟩ else ⟨i.val - L, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem decEmbH2C_val (L : ℕ) (i : Fin (L + (L + 1))) :
    (decEmbH2C L i).val = if i.val < L then 3 * L + 2 + i.val else i.val - L := by
  change (if h : i.val < L then (⟨3 * L + 2 + i.val, _⟩ : Fin (5 * L + 2))
    else ⟨i.val - L, _⟩).val = _
  split_ifs <;> rfl

private def decEmbC (L : ℕ) : Fin (L + 1) ↪ Fin (5 * L + 2) where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

private theorem decEmbC_val (L : ℕ) (i : Fin (L + 1)) : (decEmbC L i).val = i.val := rfl

private def decEmbCmp (L : ℕ) : Fin (L + L + 1) ↪ Fin (5 * L + 2) where
  toFun i :=
    if h1 : i.val < L then ⟨i.val, by omega⟩
    else if h2 : i.val < L + L then ⟨4 * L + 2 + (i.val - L), by omega⟩
    else ⟨L + 1, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem decEmbCmp_val (L : ℕ) (i : Fin (L + L + 1)) :
    (decEmbCmp L i).val =
      if i.val < L then i.val
      else if i.val < L + L then 4 * L + 2 + (i.val - L)
      else L + 1 := by
  change (if h1 : i.val < L then (⟨i.val, _⟩ : Fin (5 * L + 2))
    else if h2 : i.val < L + L then ⟨4 * L + 2 + (i.val - L), _⟩
    else ⟨L + 1, _⟩).val = _
  split_ifs <;> rfl

private def decEmbMAnc (L : ℕ) : Fin (1 + L) ↪ Fin (5 * L + 2) where
  toFun i := if h0 : i.val = 0 then ⟨L + 1, by omega⟩ else ⟨L + 2 + (i.val - 1), by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem decEmbMAnc_val (L : ℕ) (i : Fin (1 + L)) :
    (decEmbMAnc L i).val = if i.val = 0 then L + 1 else L + 2 + (i.val - 1) := by
  change (if h0 : i.val = 0 then (⟨L + 1, _⟩ : Fin (5 * L + 2))
    else ⟨L + 2 + (i.val - 1), _⟩).val = _
  split_ifs <;> rfl

private def decEmbAncC (L : ℕ) : Fin (L + L) ↪ Fin (5 * L + 2) where
  toFun i := if h : i.val < L then ⟨L + 2 + i.val, by omega⟩ else ⟨i.val - L, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    dsimp at hv
    split_ifs at hv <;> dsimp at hv <;> omega

private theorem decEmbAncC_val (L : ℕ) (i : Fin (L + L)) :
    (decEmbAncC L i).val = if i.val < L then L + 2 + i.val else i.val - L := by
  change (if h : i.val < L then (⟨L + 2 + i.val, _⟩ : Fin (5 * L + 2))
    else ⟨i.val - L, _⟩).val = _
  split_ifs <;> rfl

/-! ### Step 3.2 Unentanglement Gate and 1-Qubit `QEncrypt` Circuit (`main.tex:318–323, 456–465`) -/

/-- Step 3.2 unentanglement permutation on `(1 + L)` qubits (`|m⟩ |r⟩`): flips `|m⟩` iff all `L`
bits of `|r⟩` are `false` (`0^L`), implementing the 0-controlled `L`-controlled NOT gate of
`main.tex:458`. -/
def zeroMultiControlledNotPerm (L : ℕ) : Equiv.Perm (Fin (1 + L) → Bool) :=
  Function.Involutive.toPerm
    (fun v w =>
      if w.val = 0 then
        if ∀ i : Fin L, v ⟨1 + i.val, by omega⟩ = false then !v w else v w
      else v w)
    (by
      intro v
      funext w
      by_cases hw0 : w.val = 0
      · have hregs : ∀ i : Fin L,
            (if (⟨1 + i.val, by omega⟩ : Fin (1 + L)).val = 0 then
              if ∀ j : Fin L, v ⟨1 + j.val, by omega⟩ = false then !v ⟨1 + i.val, by omega⟩
              else v ⟨1 + i.val, by omega⟩
            else v ⟨1 + i.val, by omega⟩) = v ⟨1 + i.val, by omega⟩ := fun i => by simp
        simp only [hw0, ↓reduceIte, hregs]
        split_ifs <;> simp
      · simp [hw0])

/-- 1-qubit `QEncrypt` quantum circuit (`main.tex:318–323`, `main.tex:456–465`) on
`1 + 3 * L` qubits:
* wire `0`: plaintext qubit `|m_i⟩`,
* wires `1..L`: ciphertext output register (initialized to `|0^L⟩`),
* wires `(1 + L)..(1 + 2*L - 1)`: classical `|x_i⟩` register,
* wires `(1 + 2*L)..(1 + 3*L - 1)`: classical `|(x_i + ⌊q/2⌋) mod q⟩` register.

Implements Step 1 (controlled copy of `⌊q/2⌋`), Step 2 (mod-`q` addition of `x_i`), and
Steps 3.1–3.3 (bitwise XOR with `(x_i + ⌊q/2⌋) mod q`, 0-controlled `L`-NOT onto `|m_i⟩`,
and inverse bitwise XOR). -/
noncomputable def qEncrypt1Circuit (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) :
    Circuit (1 + 3 * L) :=
  let step1 : Circuit (1 + 3 * L) :=
    (controlledCopyConstCircuit L (q / 2)).mapWires (encStep1Emb L)
  let step2 : Circuit (1 + 3 * L) := [⟨L + L, addModQGate L q hq hqL, encStep2Emb L⟩]
  let step31 : Circuit (1 + 3 * L) := (xorRegisterCircuit L).mapWires (encXorEmb L)
  let step32 : Circuit (1 + 3 * L) :=
    [⟨1 + L, Gate.ofPerm (zeroMultiControlledNotPerm L), encStep1Emb L⟩]
  step1 ++ step2 ++ step31 ++ step32 ++ step31

/-- Helper state vector for the `1 + 3 * L` register of `qEncrypt1Circuit`. -/
def qEncrypt1State (L : ℕ) (m : Bool) (c x t : ℕ) : Fin (1 + 3 * L) → Bool :=
  fun w =>
    if h0 : w.val = 0 then m
    else if h1 : w.val < 1 + L then natToBits L c ⟨w.val - 1, by omega⟩
    else if h2 : w.val < 1 + 2 * L then natToBits L x ⟨w.val - (1 + L), by omega⟩
    else natToBits L t ⟨w.val - (1 + 2 * L), by have := w.isLt; omega⟩

/-- Helper: mapping a circuit along an embedding `e : Fin m ↪ Fin N` acts on `ket x` by applying
`C` to `x ∘ e` and preserving wires outside `e`, when `C` maps `ket (x ∘ e)` to `ket y'`. -/
private theorem circuit_mapWires_eval_ket_of_perm {m N : ℕ} (e : Fin m ↪ Fin N)
    (C : Circuit m) (x : Fin N → Bool) (y' : Fin m → Bool)
    (hC : Circuit.eval C (ket (x ∘ e)) = ket y') :
    Circuit.eval (Circuit.mapWires e C) (ket x) = ket (glue e y' x) := by
  ext z
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ket_apply]
  have hCmat : ∀ u : Fin m → Bool, (Circuit.matrix C : Matrix _ _ ℂ) u (x ∘ e) =
      if u = y' then 1 else 0 := fun u => by
    have := congrArg (fun ψ : Qubits m => ψ.ofLp u) hC
    rw [Circuit.eval_ket_apply, ket_apply] at this
    exact this
  rw [hCmat]
  by_cases hag : AgreeOff e z x
  · simp only [hag, ↓reduceIte]
    have hiff : (z ∘ e = y') ↔ (z = glue e y' x) := by
      constructor
      · intro h
        rw [← h, glue_comp_of_agreeOff hag]
      · rintro rfl
        exact glue_comp e y' x
    simp [hiff]
  · simp only [hag, ↓reduceIte]
    have hne : z ≠ glue e y' x := by
      rintro rfl
      exact hag (agreeOff_glue e y' x)
    simp [hne]

/-- **Exact 1-qubit `QEncrypt` circuit correctness (`main.tex:318–323`, `456–459`)**:
for any `q ≥ 2`, `q ≤ 2 ^ L`, `x < q`, and `m ∈ {false, true}`, `qEncrypt1Circuit` maps
`|m⟩ |0^L⟩ |x⟩ |(x + ⌊q/2⌋) mod q⟩` to the unentangled state
`|0⟩ |(x + ⌊q/2⌋ · m) mod q⟩ |x⟩ |(x + ⌊q/2⌋) mod q⟩`. -/
theorem qEncrypt1Circuit_eval_ket {L q : ℕ} (hq : 2 ≤ q) (hqL : q ≤ 2 ^ L)
    {x : ℕ} (hx : x < q) (m : Bool) :
    let hq0 : 0 < q := by omega
    let t := (x + q / 2) % q
    Circuit.eval (qEncrypt1Circuit L q hq0 hqL) (ket (qEncrypt1State L m 0 x t)) =
      ket (qEncrypt1State L false ((x + (if m then q / 2 else 0)) % q) x t) := by
  intro hq0 t
  have hhalf_lt : q / 2 < q := Nat.div_lt_self hq0 (by norm_num)
  have hhalf_pos : 0 < q / 2 := Nat.div_pos hq (by norm_num)
  have hxL : x < 2 ^ L := lt_of_lt_of_le hx hqL
  have ht_lt : t < q := Nat.mod_lt _ hq0
  have htL : t < 2 ^ L := lt_of_lt_of_le ht_lt hqL
  have hmc_lt : (if m then q / 2 else 0) < q := by cases m <;> simp [hq0, hhalf_lt]
  have hmcL : (if m then q / 2 else 0) < 2 ^ L := lt_of_lt_of_le hmc_lt hqL
  have hc_lt : (x + (if m then q / 2 else 0)) % q < q := Nat.mod_lt _ hq0
  have hcL : (x + (if m then q / 2 else 0)) % q < 2 ^ L := lt_of_lt_of_le hc_lt hqL
  dsimp only [qEncrypt1Circuit]
  simp only [Circuit.eval_append]
  -- Step 1: controlled copy of `⌊q/2⌋`.
  have hstep1 : Circuit.eval ((controlledCopyConstCircuit L (q / 2)).mapWires (encStep1Emb L))
      (ket (qEncrypt1State L m 0 x t)) =
      ket (qEncrypt1State L m (if m then q / 2 else 0) x t) := by
    have hsub : qEncrypt1State L m 0 x t ∘ encStep1Emb L =
        fun w : Fin (1 + L) => if w.val = 0 then m else false := by
      funext w
      have hwL : w.val < 1 + L := w.isLt
      simp only [Function.comp_apply, qEncrypt1State, encStep1Emb_val]
      by_cases hw0 : w.val = 0
      · simp only [hw0, ↓reduceDIte, ↓reduceIte]
      · simp only [hw0, ↓reduceDIte, ↓reduceIte, hwL, natToBits_zero]
    have hinner := controlledCopyConstCircuit_eval_zero L (q / 2) m
    rw [← hsub] at hinner
    rw [circuit_mapWires_eval_ket_of_perm (encStep1Emb L) _ _ _ hinner]
    congr 1
    funext w
    by_cases hw : w.val < 1 + L
    · have hidx : encStep1Emb L ⟨w.val, hw⟩ = w := Fin.ext rfl
      rw [← hidx, glue_apply_emb, hidx]
      by_cases hw0 : w.val = 0
      · simp only [qEncrypt1State, hw0, ↓reduceDIte]
      · simp only [qEncrypt1State, hw0, ↓reduceDIte, hw]
    · have hnot : ∀ i : Fin (1 + L), encStep1Emb L i ≠ w := fun i h => by
        have hv := congrArg Fin.val h
        have hi := i.isLt
        rw [encStep1Emb_val] at hv
        omega
      rw [glue_of_not _ _ _ hnot]
      have hw0 : w.val ≠ 0 := by omega
      simp only [qEncrypt1State, hw0, ↓reduceDIte, hw]
  rw [hstep1]
  -- Step 2: modular addition of `x` into wires `1..L`.
  have hstep2 : Circuit.eval [⟨L + L, addModQGate L q hq0 hqL, encStep2Emb L⟩]
      (ket (qEncrypt1State L m (if m then q / 2 else 0) x t)) =
      ket (qEncrypt1State L m ((x + (if m then q / 2 else 0)) % q) x t) := by
    rw [Circuit.eval_cons, Circuit.eval_nil, addModQGate_eq, PlacedGate.eval_ofPerm_ket]
    congr 1
    set v0 := qEncrypt1State L m (if m then q / 2 else 0) x t
    have hfst : bitsToNat (fun i : Fin L => (v0 ∘ encStep2Emb L) ⟨i.val, by omega⟩) = x := by
      have hfun : (fun i : Fin L => (v0 ∘ encStep2Emb L) ⟨i.val, by omega⟩) = natToBits L x := by
        funext i
        have hi := i.isLt
        have h0 : 1 + L + i.val ≠ 0 := by omega
        have h1 : ¬ (1 + L + i.val < 1 + L) := by omega
        have h2 : 1 + L + i.val < 1 + 2 * L := by omega
        simp only [Function.comp_apply, v0, qEncrypt1State, encStep2Emb_val, hi, ↓reduceIte,
          h0, h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits hxL]
    have hsnd : bitsToNat (fun i : Fin L => (v0 ∘ encStep2Emb L) ⟨L + i.val, by omega⟩) =
        if m then q / 2 else 0 := by
      have hfun : (fun i : Fin L => (v0 ∘ encStep2Emb L) ⟨L + i.val, by omega⟩) =
          natToBits L (if m then q / 2 else 0) := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (L + i.val < L) := by omega
        have h1 : 1 + (L + i.val - L) < 1 + L := by omega
        have h2 : 1 + (L + i.val - L) ≠ 0 := by omega
        simp only [Function.comp_apply, v0, qEncrypt1State, encStep2Emb_val, h0, ↓reduceIte,
          h2, h1, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits hmcL]
    rw [addModQPerm_apply hq0 hqL _ hx hmc_lt hfst hsnd]
    funext w
    by_cases hw0 : w.val = 0
    · have hnot : ¬ ∃ i : Fin (L + L), encStep2Emb L i = w := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        rw [encStep2Emb_val] at hv
        split_ifs at hv <;> omega
      rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
      simp only [splitEquiv_apply_snd, v0, qEncrypt1State, hw0, ↓reduceDIte]
    · by_cases hw1 : w.val < 1 + L
      · have hidx : encStep2Emb L ⟨L + (w.val - 1), by omega⟩ = w := by
          apply Fin.ext; rw [encStep2Emb_val]
          have : ¬ (L + (w.val - 1) < L) := by omega
          simp only [this, ↓reduceIte]; omega
        rw [← hidx, splitEquiv_symm_apply_wire, hidx]
        have hnot : ¬ (L + (w.val - 1) < L) := by omega
        simp only [hnot, ↓reduceDIte, qEncrypt1State, hw0, hw1]
        congr 1; apply Fin.ext; dsimp; omega
      · by_cases hw2 : w.val < 1 + 2 * L
        · have hidx : encStep2Emb L ⟨w.val - (1 + L), by omega⟩ = w := by
            apply Fin.ext; rw [encStep2Emb_val]
            have : w.val - (1 + L) < L := by omega
            simp only [this, ↓reduceIte]; omega
          rw [← hidx, splitEquiv_symm_apply_wire, hidx]
          have hyes : w.val - (1 + L) < L := by omega
          simp only [hyes, ↓reduceDIte, qEncrypt1State, hw0, hw1, hw2]
        · have hnot : ¬ ∃ i : Fin (L + L), encStep2Emb L i = w := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            have hi' := i.isLt
            rw [encStep2Emb_val] at hv
            split_ifs at hv <;> omega
          rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
          simp only [splitEquiv_apply_snd, v0, qEncrypt1State, hw0, hw1, hw2, ↓reduceDIte]
  rw [hstep2]
  -- Steps 3.1, 3.2, 3.3: XOR with `t`, 0-controlled NOT onto wire `0`, XOR with `t` again.
  set cVal := (x + (if m then q / 2 else 0)) % q
  let xorState (b : Bool) : Fin (1 + 3 * L) → Bool := fun w =>
    if h0 : w.val = 0 then b
    else if h1 : w.val < 1 + L then
      xor (natToBits L t ⟨w.val - 1, by omega⟩) (natToBits L cVal ⟨w.val - 1, by omega⟩)
    else if h2 : w.val < 1 + 2 * L then natToBits L x ⟨w.val - (1 + L), by omega⟩
    else natToBits L t ⟨w.val - (1 + 2 * L), by have := w.isLt; omega⟩
  have hstep31 : Circuit.eval ((xorRegisterCircuit L).mapWires (encXorEmb L))
      (ket (qEncrypt1State L m cVal x t)) = ket (xorState m) := by
    rw [circuit_mapWires_eval_ket_of_perm (encXorEmb L) _ _ _ (xorRegisterCircuit_eval_ket L _)]
    congr 1
    funext w
    by_cases hw0 : w.val = 0
    · have hnot : ∀ i : Fin (2 * L), encXorEmb L i ≠ w := fun i h => by
        have hv := congrArg Fin.val h; rw [encXorEmb_val] at hv; split_ifs at hv <;> omega
      rw [glue_of_not _ _ _ hnot]
      simp only [qEncrypt1State, xorState, hw0, ↓reduceDIte]
    · by_cases hw1 : w.val < 1 + L
      · have hidx : encXorEmb L ⟨L + (w.val - 1), by omega⟩ = w := by
          apply Fin.ext; rw [encXorEmb_val]
          have : ¬ (L + (w.val - 1) < L) := by omega
          simp only [this, ↓reduceIte]; omega
        rw [← hidx, glue_apply_emb]
        have hnotL : ¬ (L + (w.val - 1) < L) := by omega
        have hsub1 : (⟨L + (w.val - 1) - L, by omega⟩ : Fin (2 * L)) = ⟨w.val - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        have hleft : qEncrypt1State L m cVal x t (encXorEmb L ⟨w.val - 1, by omega⟩) =
            natToBits L t ⟨w.val - 1, by omega⟩ := by
          have hl : w.val - 1 < L := by omega
          have h0 : 1 + 2 * L + (w.val - 1) ≠ 0 := by omega
          have h1 : ¬ (1 + 2 * L + (w.val - 1) < 1 + L) := by omega
          have h2 : ¬ (1 + 2 * L + (w.val - 1) < 1 + 2 * L) := by omega
          simp only [qEncrypt1State, encXorEmb_val, hl, ↓reduceIte, h0, h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        have hright : qEncrypt1State L m cVal x t (encXorEmb L ⟨L + (w.val - 1), by omega⟩) =
            natToBits L cVal ⟨w.val - 1, by omega⟩ := by
          rw [hidx]
          simp only [qEncrypt1State, hw0, hw1, ↓reduceDIte]
        simp only [hnotL, ↓reduceDIte, Function.comp_apply, hsub1, hleft, hright]
        rw [hidx]
        simp only [xorState, hw0, hw1, ↓reduceDIte]
      · by_cases hw2 : w.val < 1 + 2 * L
        · have hnot : ∀ i : Fin (2 * L), encXorEmb L i ≠ w := fun i h => by
            have hv := congrArg Fin.val h; have hi := i.isLt
            rw [encXorEmb_val] at hv; split_ifs at hv <;> omega
          rw [glue_of_not _ _ _ hnot]
          simp only [qEncrypt1State, xorState, hw0, hw1, hw2, ↓reduceDIte]
        · have hidx : encXorEmb L ⟨w.val - (1 + 2 * L), by have := w.isLt; omega⟩ = w := by
            apply Fin.ext; rw [encXorEmb_val]
            have : w.val - (1 + 2 * L) < L := by have := w.isLt; omega
            simp only [this, ↓reduceIte]; omega
          rw [← hidx, glue_apply_emb, hidx]
          have hltL : w.val - (1 + 2 * L) < L := by have := w.isLt; omega
          simp only [hltL, ↓reduceDIte, Function.comp_apply, hidx, qEncrypt1State, xorState,
            hw0, hw1, hw2]
  rw [hstep31]
  -- Step 3.2: 0-controlled multi-NOT uncomputes `m` to `false`.
  have hall_iff : (∀ i : Fin L, xor (natToBits L t i) (natToBits L cVal i) = false) ↔ m = true := by
    have hxor : (∀ i : Fin L, xor (natToBits L t i) (natToBits L cVal i) = false) ↔
        natToBits L t = natToBits L cVal := by
      have hbool : ∀ a b : Bool, (xor a b = false) ↔ a = b := by
        intro a b; cases a <;> cases b <;> decide
      simp only [hbool, funext_iff]
    rw [hxor]
    constructor
    · intro h
      have heq : t = cVal := by
        have := congrArg bitsToNat h
        rwa [bitsToNat_natToBits htL, bitsToNat_natToBits hcL] at this
      cases m
      · exfalso
        simp only [cVal, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_eq_of_lt hx] at heq
        have hmod : (x + q / 2) % q = x := heq
        have hdvd : q ∣ q / 2 := by
          rw [Nat.dvd_iff_mod_eq_zero]
          by_cases hsum : x + q / 2 < q
          · rw [Nat.mod_eq_of_lt hsum] at hmod
            omega
          · have hsum2 : x + q / 2 - q < q := by omega
            have hmod' : (x + q / 2) % q = x + q / 2 - q := by
              have := Nat.mod_eq_sub_mod (by omega : q ≤ x + q / 2)
              rw [this, Nat.mod_eq_of_lt hsum2]
            rw [hmod'] at hmod
            omega
        have := Nat.eq_zero_of_dvd_of_lt hdvd hhalf_lt
        omega
      · rfl
    · intro hm
      subst hm
      rfl
  have hstep32 : Circuit.eval [⟨1 + L, Gate.ofPerm (zeroMultiControlledNotPerm L), encStep1Emb L⟩]
      (ket (xorState m)) = ket (xorState false) := by
    rw [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ofPerm_ket]
    congr 1
    funext w
    by_cases hw : w.val < 1 + L
    · have hidx : encStep1Emb L ⟨w.val, hw⟩ = w := Fin.ext rfl
      rw [← hidx, splitEquiv_symm_apply_wire]
      by_cases hw0 : w.val = 0
      · change (if (⟨w.val, hw⟩ : Fin (1 + L)).val = 0 then
            if ∀ i : Fin L, (xorState m ∘ encStep1Emb L) ⟨1 + i.val, by omega⟩ = false then
              !(xorState m ∘ encStep1Emb L) ⟨w.val, hw⟩
            else (xorState m ∘ encStep1Emb L) ⟨w.val, hw⟩
          else (xorState m ∘ encStep1Emb L) ⟨w.val, hw⟩) =
            xorState false (encStep1Emb L ⟨w.val, hw⟩)
        simp only [hw0, ↓reduceIte, Function.comp_apply]
        have hcond : (∀ i : Fin L, xorState m (encStep1Emb L ⟨1 + i.val, by omega⟩) = false) ↔
            m = true := by
          have heq : ∀ i : Fin L, xorState m (encStep1Emb L ⟨1 + i.val, by omega⟩) =
              xor (natToBits L t i) (natToBits L cVal i) := fun i => by
            have h0 : 1 + i.val ≠ 0 := by omega
            have h1 : 1 + i.val < 1 + L := by omega
            simp only [xorState, encStep1Emb_val, h0, h1, ↓reduceDIte]
            congr 2 <;> (apply Fin.ext; dsimp; omega)
          simpa only [heq] using hall_iff
        have hx0 : ∀ b : Bool, xorState b (encStep1Emb L ⟨w.val, hw⟩) = b := fun b => by
          simp only [xorState, encStep1Emb_val, hw0, ↓reduceDIte]
        cases m
        · have hf :
              ¬ (∀ i : Fin L, xorState false (encStep1Emb L ⟨1 + i.val, by omega⟩) = false) := by
            rw [hcond]; decide
          simp only [hf, ↓reduceIte]
        · have ht' : ∀ i : Fin L, xorState true (encStep1Emb L ⟨1 + i.val, by omega⟩) = false :=
            hcond.mpr rfl
          have h0' : (⟨0, by omega⟩ : Fin (1 + L)) = ⟨w.val, hw⟩ := Fin.ext hw0.symm
          simp only [ht', implies_true, ↓reduceIte, h0', hx0, Bool.not_true]
      · change (if (⟨w.val, hw⟩ : Fin (1 + L)).val = 0 then _ else
            (xorState m ∘ encStep1Emb L) ⟨w.val, hw⟩) = xorState false (encStep1Emb L ⟨w.val, hw⟩)
        simp only [hw0, ↓reduceIte, Function.comp_apply, xorState, encStep1Emb_val, hw, ↓reduceDIte]
    · have hnot : ¬ ∃ i : Fin (1 + L), encStep1Emb L i = w := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi; have hi' := i.isLt
        rw [encStep1Emb_val] at hv; omega
      rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
      have hw0 : w.val ≠ 0 := by omega
      simp only [splitEquiv_apply_snd, xorState, hw0, hw, ↓reduceDIte]
  rw [hstep32]
  -- Step 3.3: inverse XOR restores `cVal`.
  rw [circuit_mapWires_eval_ket_of_perm (encXorEmb L) _ _ _ (xorRegisterCircuit_eval_ket L _)]
  congr 1
  funext w
  by_cases hw0 : w.val = 0
  · have hnot : ∀ i : Fin (2 * L), encXorEmb L i ≠ w := fun i h => by
      have hv := congrArg Fin.val h; rw [encXorEmb_val] at hv; split_ifs at hv <;> omega
    rw [glue_of_not _ _ _ hnot]
    simp only [qEncrypt1State, xorState, hw0, ↓reduceDIte]
  · by_cases hw1 : w.val < 1 + L
    · have hidx : encXorEmb L ⟨L + (w.val - 1), by omega⟩ = w := by
        apply Fin.ext; rw [encXorEmb_val]
        have : ¬ (L + (w.val - 1) < L) := by omega
        simp only [this, ↓reduceIte]; omega
      rw [← hidx, glue_apply_emb]
      have hnotL : ¬ (L + (w.val - 1) < L) := by omega
      have hsub1 : (⟨L + (w.val - 1) - L, by omega⟩ : Fin (2 * L)) = ⟨w.val - 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hleft : xorState false (encXorEmb L ⟨w.val - 1, by omega⟩) =
          natToBits L t ⟨w.val - 1, by omega⟩ := by
        have hl : w.val - 1 < L := by omega
        have h0 : 1 + 2 * L + (w.val - 1) ≠ 0 := by omega
        have h1 : ¬ (1 + 2 * L + (w.val - 1) < 1 + L) := by omega
        have h2 : ¬ (1 + 2 * L + (w.val - 1) < 1 + 2 * L) := by omega
        simp only [xorState, encXorEmb_val, hl, ↓reduceIte, h0, h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      have hright : xorState false (encXorEmb L ⟨L + (w.val - 1), by omega⟩) =
          xor (natToBits L t ⟨w.val - 1, by omega⟩) (natToBits L cVal ⟨w.val - 1, by omega⟩) := by
        rw [hidx]
        simp only [xorState, hw0, hw1, ↓reduceDIte]
      simp only [hnotL, ↓reduceDIte, Function.comp_apply, hsub1, hleft, hright]
      have hcancel : xor (natToBits L t ⟨w.val - 1, by omega⟩)
          (xor (natToBits L t ⟨w.val - 1, by omega⟩) (natToBits L cVal ⟨w.val - 1, by omega⟩)) =
          natToBits L cVal ⟨w.val - 1, by omega⟩ := by
        cases natToBits L t ⟨w.val - 1, by omega⟩ <;>
          cases natToBits L cVal ⟨w.val - 1, by omega⟩ <;> rfl
      rw [hcancel, hidx]
      simp only [qEncrypt1State, hw0, hw1, ↓reduceDIte]
    · by_cases hw2 : w.val < 1 + 2 * L
      · have hnot : ∀ i : Fin (2 * L), encXorEmb L i ≠ w := fun i h => by
          have hv := congrArg Fin.val h; have hi := i.isLt
          rw [encXorEmb_val] at hv; split_ifs at hv <;> omega
        rw [glue_of_not _ _ _ hnot]
        simp only [qEncrypt1State, xorState, hw0, hw1, hw2, ↓reduceDIte]
      · have hidx : encXorEmb L ⟨w.val - (1 + 2 * L), by have := w.isLt; omega⟩ = w := by
          apply Fin.ext; rw [encXorEmb_val]
          have : w.val - (1 + 2 * L) < L := by have := w.isLt; omega
          simp only [this, ↓reduceIte]; omega
        rw [← hidx, glue_apply_emb, hidx]
        have hltL : w.val - (1 + 2 * L) < L := by have := w.isLt; omega
        simp only [hltL, ↓reduceDIte, Function.comp_apply, hidx, qEncrypt1State, xorState,
          hw0, hw1, hw2]

/-- **Superposition correctness of `qEncrypt1Circuit`**: for any 1-qubit amplitudes `α₀, α₁ : ℂ`,
`qEncrypt1Circuit` maps `(α₀ |0⟩ + α₁ |1⟩) ⊗ |0^L⟩` cleanly to the unentangled ciphertext
superposition `|0⟩ ⊗ (α₀ |x⟩ + α₁ |(x + ⌊q/2⌋) mod q⟩)` (`main.tex:318–323`). -/
theorem qEncrypt1Circuit_eval_superposition {L q : ℕ} (hq : 2 ≤ q) (hqL : q ≤ 2 ^ L)
    {x : ℕ} (hx : x < q) (α₀ α₁ : ℂ) :
    let hq0 : 0 < q := by omega
    let t := (x + q / 2) % q
    Circuit.eval (qEncrypt1Circuit L q hq0 hqL)
        (α₀ • ket (qEncrypt1State L false 0 x t) + α₁ • ket (qEncrypt1State L true 0 x t)) =
      α₀ • ket (qEncrypt1State L false x x t) + α₁ • ket (qEncrypt1State L false t x t) := by
  intro hq0 t
  rw [map_add, map_smul, map_smul,
    qEncrypt1Circuit_eval_ket hq hqL hx false,
    qEncrypt1Circuit_eval_ket hq hqL hx true]
  simp [t, Nat.mod_eq_of_lt hx]

/-! ### 10-Step 1-Qubit `QDecrypt` Circuit (`main.tex:326–346, 466–501`) -/

/-- State helper for the `5 * L + 2`-qubit register of `qDecrypt1Circuit`:
* wires `0..L`: ciphertext/working `(L + 1)`-bit register `c`,
* wire `L + 1`: decrypted message qubit `m`,
* wires `L + 2..2*L + 1`: ancilla register `anc` (`L` bits),
* wires `2*L + 2..3*L + 1`: classical `y` register (`L` bits),
* wires `3*L + 2..4*L + 1`: classical `⌊q/2⌋` register (`L` bits),
* wires `4*L + 2..5*L + 1`: classical `⌊q/4⌋` register (`L` bits). -/
def qDecrypt1State (L : ℕ) (c : ℕ) (m : Bool) (anc y h2 h4 : ℕ) : Fin (5 * L + 2) → Bool :=
  fun w =>
    if h0 : w.val < L + 1 then natToBits (L + 1) c ⟨w.val, h0⟩
    else if hM : w.val = L + 1 then m
    else if h1 : w.val < 2 * L + 2 then natToBits L anc ⟨w.val - (L + 2), by omega⟩
    else if h2' : w.val < 3 * L + 2 then natToBits L y ⟨w.val - (2 * L + 2), by omega⟩
    else if h3 : w.val < 4 * L + 2 then natToBits L h2 ⟨w.val - (3 * L + 2), by omega⟩
    else natToBits L h4 ⟨w.val - (4 * L + 2), by have := w.isLt; omega⟩

/-- 1-qubit `QDecrypt` quantum circuit implementing all 10 steps of `main.tex:326–346` and
`main.tex:466–501` on `5 * L + 2` qubits. -/
noncomputable def qDecrypt1Circuit (L q : ℕ) (hq : 0 < q) (hqL : q ≤ 2 ^ L) :
    Circuit (5 * L + 2) :=
  let step1 : Circuit (5 * L + 2) := [⟨L + L, subModQGate L q hq hqL, decEmbYC L⟩]
  let step2 : Circuit (5 * L + 2) := [⟨L + (L + 1), subModPow2Gate L, decEmbH2C L⟩]
  let step3 : Circuit (5 * L + 2) := [⟨L + 1, qAbsGate L, decEmbC L⟩]
  let step4 : Circuit (5 * L + 2) := [⟨L + L + 1, compareGate L, decEmbCmp L⟩]
  let step5 : Circuit (5 * L + 2) := [⟨L + 1, qAbsGate L, decEmbC L⟩]
  let step6 : Circuit (5 * L + 2) := [⟨L + (L + 1), addModPow2Gate L, decEmbH2C L⟩]
  let step7 : Circuit (5 * L + 2) := [⟨L + L, addModQGate L q hq hqL, decEmbYC L⟩]
  let step8 : Circuit (5 * L + 2) := (controlledCopyConstCircuit L (q / 2)).mapWires (decEmbMAnc L)
  let step9 : Circuit (5 * L + 2) := [⟨L + L, subModQGate L q hq hqL, decEmbAncC L⟩]
  let step10 : Circuit (5 * L + 2) := (controlledCopyConstCircuit L (q / 2)).mapWires (decEmbMAnc L)
  step1 ++ step2 ++ step3 ++ step4 ++ step5 ++ step6 ++ step7 ++ step8 ++ step9 ++ step10

/-- Helper: applying a placed `Gate.ofPerm σ` followed by `Gate.ofPerm σ.symm` on the same wires
is the identity. -/
private theorem eval_ofPerm_symm_cancel {k N : ℕ} (σ : Equiv.Perm (Fin k → Bool))
    (e : Fin k ↪ Fin N) (ψ : Qubits N) :
    (PlacedGate.mk k (Gate.ofPerm σ.symm) e).eval
      ((PlacedGate.mk k (Gate.ofPerm σ) e).eval ψ) = ψ := by
  have hmul : Gate.ofPerm σ.symm * Gate.ofPerm σ = 1 := by
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Gate.ofPerm_apply, OneMemClass.coe_one,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ x)]
    · simp
    · intro z _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  change unitaryEquiv (place e (Gate.ofPerm σ.symm))
      (unitaryEquiv (place e (Gate.ofPerm σ)) ψ) = ψ
  rw [← unitaryEquiv_mul, ← map_mul, hmul, map_one, unitaryEquiv_one]

/-- Helper: applying an involutive permutation gate twice is the identity. -/
private theorem eval_toPerm_cancel {k N : ℕ} (f : (Fin k → Bool) → (Fin k → Bool))
    (hf : Function.Involutive f) (e : Fin k ↪ Fin N) (ψ : Qubits N) :
    (PlacedGate.mk k (Gate.ofPerm (hf.toPerm f)) e).eval
      ((PlacedGate.mk k (Gate.ofPerm (hf.toPerm f)) e).eval ψ) = ψ := by
  have hsymm : (hf.toPerm f).symm = hf.toPerm f := by
    ext v; rfl
  have h := eval_ofPerm_symm_cancel (hf.toPerm f) e ψ
  simpa only [hsymm] using h

/-- **Exact 1-qubit `QDecrypt` circuit correctness (`main.tex:326–346`, `466–501`)**:
for any `q ≥ 2`, `q ≤ 2 ^ L`, `x < q`, `y < q`, and `m ∈ {false, true}`, if the decryption
threshold test `|((x + ⌊q/2⌋ m) mod q - y) mod q - ⌊q/2⌋| < ⌊q/4⌋` agrees with `m`, then the
10-step `qDecrypt1Circuit` maps `|(x + ⌊q/2⌋ m) mod q⟩ |0⟩ |0^L⟩` cleanly to the unentangled
output `|x⟩ |m⟩ |0^L⟩`. -/
theorem qDecrypt1Circuit_eval_ket {L q : ℕ} (hq : 2 ≤ q) (hqL : q ≤ 2 ^ L)
    {x y : ℕ} (hx : x < q) (hy : y < q) (m : Bool)
    (hdec : decide (Int.natAbs ((((x + (if m then q / 2 else 0)) % q + q - y) % q : ℕ) -
        ((q / 2 : ℕ) : ℤ)) < q / 4) = m) :
    let hq0 : 0 < q := by omega
    let c := (x + (if m then q / 2 else 0)) % q
    Circuit.eval (qDecrypt1Circuit L q hq0 hqL)
        (ket (qDecrypt1State L c false 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L x m 0 y (q / 2) (q / 4)) := by
  intro hq0 c
  have hxL : x < 2 ^ L := lt_of_lt_of_le hx hqL
  have hyL : y < 2 ^ L := lt_of_lt_of_le hy hqL
  have hc_lt : c < q := Nat.mod_lt _ hq0
  have hcL : c < 2 ^ L := lt_of_lt_of_le hc_lt hqL
  have hh2_lt : q / 2 < q := Nat.div_lt_self hq0 (by norm_num)
  have hh2L : q / 2 < 2 ^ L := lt_of_lt_of_le hh2_lt hqL
  have hh4_lt : q / 4 < q := Nat.div_lt_self hq0 (by norm_num)
  have hh4L : q / 4 < 2 ^ L := lt_of_lt_of_le hh4_lt hqL
  have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
  set z := (c + q - y) % q with hz_def
  have hz_lt : z < q := Nat.mod_lt _ hq0
  have hzL : z < 2 ^ L := lt_of_lt_of_le hz_lt hqL
  set phi := (z + 2 ^ (L + 1) - q / 2) % 2 ^ (L + 1) with hphi_def
  have hphi_lt : phi < 2 ^ (L + 1) := Nat.mod_lt _ (by positivity)
  set absMag := Int.natAbs ((z : ℤ) - ((q / 2 : ℕ) : ℤ)) with habsMag_def
  set absFull := if z < q / 2 then 2 ^ L + absMag else absMag with habsFull_def
  dsimp only [qDecrypt1Circuit]
  simp only [Circuit.eval_append]
  -- Helper: Step 1 action on `qDecrypt1State L c b 0 y (q/2) (q/4)`.
  have hstep1 : ∀ b : Bool,
      Circuit.eval [⟨L + L, subModQGate L q hq0 hqL, decEmbYC L⟩]
        (ket (qDecrypt1State L c b 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L z b 0 y (q / 2) (q / 4)) := fun b => by
    rw [Circuit.eval_cons, Circuit.eval_nil, subModQGate_eq, PlacedGate.eval_ofPerm_ket]
    congr 1
    set v0 := qDecrypt1State L c b 0 y (q / 2) (q / 4)
    have hfst : bitsToNat (fun i : Fin L => (v0 ∘ decEmbYC L) ⟨i.val, by omega⟩) = y := by
      have hfun : (fun i : Fin L => (v0 ∘ decEmbYC L) ⟨i.val, by omega⟩) = natToBits L y := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (2 * L + 2 + i.val < L + 1) := by omega
        have h1 : 2 * L + 2 + i.val ≠ L + 1 := by omega
        have h2 : ¬ (2 * L + 2 + i.val < 2 * L + 2) := by omega
        have h3 : 2 * L + 2 + i.val < 3 * L + 2 := by omega
        simp only [Function.comp_apply, v0, qDecrypt1State, decEmbYC_val, hi, ↓reduceIte,
          h0, h1, h2, h3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits hyL]
    have hsnd : bitsToNat (fun i : Fin L => (v0 ∘ decEmbYC L) ⟨L + i.val, by omega⟩) = c := by
      have hfun : (fun i : Fin L => (v0 ∘ decEmbYC L) ⟨L + i.val, by omega⟩) = natToBits L c := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (L + i.val < L) := by omega
        have h1 : L + i.val - L < L + 1 := by omega
        simp only [Function.comp_apply, v0, qDecrypt1State, decEmbYC_val, h0, ↓reduceIte,
          h1, ↓reduceDIte, natToBits_apply]
        simp
      rw [hfun, bitsToNat_natToBits hcL]
    rw [addModQPerm_symm_apply hq0 hqL _ hy hc_lt hfst hsnd]
    funext w
    by_cases hwL : w.val < L
    · have hidx : decEmbYC L ⟨L + w.val, by omega⟩ = w := by
        apply Fin.ext; rw [decEmbYC_val]
        have : ¬ (L + w.val < L) := by omega
        simp only [this, ↓reduceIte]; omega
      rw [← hidx, splitEquiv_symm_apply_wire, hidx]
      have hnot : ¬ (L + w.val < L) := by omega
      have hwL1 : w.val < L + 1 := by omega
      simp only [hnot, ↓reduceDIte, qDecrypt1State, hwL1, natToBits_apply, hz_def]
      simp
    · by_cases hwEq : w.val = L
      · have hnot : ¬ ∃ i : Fin (L + L), decEmbYC L i = w := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi; have hi' := i.isLt
          rw [decEmbYC_val] at hv; split_ifs at hv <;> omega
        rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
        simp only [splitEquiv_apply_snd, v0, qDecrypt1State, natToBits_apply,
          Nat.testBit_eq_decide_div_mod_eq, hwEq]
        rw [Nat.div_eq_of_lt hcL, Nat.div_eq_of_lt hzL]
      · by_cases hwY : 2 * L + 2 ≤ w.val ∧ w.val < 3 * L + 2
        · have hidx : decEmbYC L ⟨w.val - (2 * L + 2), by omega⟩ = w := by
            apply Fin.ext; rw [decEmbYC_val]
            have : w.val - (2 * L + 2) < L := by omega
            simp only [this, ↓reduceIte]; omega
          rw [← hidx, splitEquiv_symm_apply_wire, hidx]
          have hltL : w.val - (2 * L + 2) < L := by omega
          have h0 : ¬ (w.val < L + 1) := by omega
          have h1 : w.val ≠ L + 1 := by omega
          have h2 : ¬ (w.val < 2 * L + 2) := by omega
          simp only [hltL, ↓reduceDIte, qDecrypt1State, h0, h1, h2, hwY.2]
        · have hnot : ¬ ∃ i : Fin (L + L), decEmbYC L i = w := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi; have hi' := i.isLt
            rw [decEmbYC_val] at hv; split_ifs at hv <;> omega
          rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
          have h0 : ¬ (w.val < L + 1) := by omega
          simp only [splitEquiv_apply_snd, v0, qDecrypt1State, h0, ↓reduceDIte]
  -- Helper: Step 2 action on `qDecrypt1State L z b 0 y (q/2) (q/4)`.
  have hstep2 : ∀ b : Bool,
      Circuit.eval [⟨L + (L + 1), subModPow2Gate L, decEmbH2C L⟩]
        (ket (qDecrypt1State L z b 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L phi b 0 y (q / 2) (q / 4)) := fun b => by
    rw [Circuit.eval_cons, Circuit.eval_nil, subModPow2Gate_eq, PlacedGate.eval_ofPerm_ket]
    congr 1
    set v1 := qDecrypt1State L z b 0 y (q / 2) (q / 4)
    have hfst : bitsToNat (fun i : Fin L => (v1 ∘ decEmbH2C L) ⟨i.val, by omega⟩) = q / 2 := by
      have hfun :
          (fun i : Fin L => (v1 ∘ decEmbH2C L) ⟨i.val, by omega⟩) = natToBits L (q / 2) := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (3 * L + 2 + i.val < L + 1) := by omega
        have h1 : 3 * L + 2 + i.val ≠ L + 1 := by omega
        have h2 : ¬ (3 * L + 2 + i.val < 2 * L + 2) := by omega
        have h3 : ¬ (3 * L + 2 + i.val < 3 * L + 2) := by omega
        have h4 : 3 * L + 2 + i.val < 4 * L + 2 := by omega
        simp only [Function.comp_apply, v1, qDecrypt1State, decEmbH2C_val, hi, ↓reduceIte,
          h0, h1, h2, h3, h4, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits hh2L]
    have hsnd :
        bitsToNat (fun i : Fin (L + 1) => (v1 ∘ decEmbH2C L) ⟨L + i.val, by omega⟩) = z := by
      have hfun : (fun i : Fin (L + 1) => (v1 ∘ decEmbH2C L) ⟨L + i.val, by omega⟩) =
          natToBits (L + 1) z := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (L + i.val < L) := by omega
        have h1 : L + i.val - L < L + 1 := by omega
        simp only [Function.comp_apply, v1, qDecrypt1State, decEmbH2C_val, h0, ↓reduceIte,
          h1, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits (by omega)]
    rw [addModPow2Perm_symm_apply _ hfst hsnd]
    funext w
    by_cases hwL1 : w.val < L + 1
    · have hidx : decEmbH2C L ⟨L + w.val, by omega⟩ = w := by
        apply Fin.ext; rw [decEmbH2C_val]
        have : ¬ (L + w.val < L) := by omega
        simp only [this, ↓reduceIte]; omega
      rw [← hidx, splitEquiv_symm_apply_wire, hidx]
      have hnot : ¬ (L + w.val < L) := by omega
      simp only [hnot, ↓reduceDIte, qDecrypt1State, hwL1, hphi_def]
      congr 1; apply Fin.ext; dsimp; omega
    · by_cases hwH2 : 3 * L + 2 ≤ w.val ∧ w.val < 4 * L + 2
      · have hidx : decEmbH2C L ⟨w.val - (3 * L + 2), by omega⟩ = w := by
          apply Fin.ext; rw [decEmbH2C_val]
          have : w.val - (3 * L + 2) < L := by omega
          simp only [this, ↓reduceIte]; omega
        rw [← hidx, splitEquiv_symm_apply_wire, hidx]
        have hltL : w.val - (3 * L + 2) < L := by omega
        have h1 : w.val ≠ L + 1 := by omega
        have h2 : ¬ (w.val < 2 * L + 2) := by omega
        have h3 : ¬ (w.val < 3 * L + 2) := by omega
        simp only [hltL, ↓reduceDIte, qDecrypt1State, hwL1, h1, h2, h3, hwH2.2]
      · have hnot : ¬ ∃ i : Fin (L + (L + 1)), decEmbH2C L i = w := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi; have hi' := i.isLt
          rw [decEmbH2C_val] at hv; split_ifs at hv <;> omega
        rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
        simp only [splitEquiv_apply_snd, v1, qDecrypt1State, hwL1, ↓reduceDIte]
  -- Helper: Step 3 action on `qDecrypt1State L phi b 0 y (q/2) (q/4)`.
  have hstep3 : ∀ b : Bool,
      Circuit.eval [⟨L + 1, qAbsGate L, decEmbC L⟩]
        (ket (qDecrypt1State L phi b 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L absFull b 0 y (q / 2) (q / 4)) := fun b => by
    rw [Circuit.eval_cons, Circuit.eval_nil, qAbsGate_eq, PlacedGate.eval_ofPerm_ket]
    congr 1
    have hcomp :
        qDecrypt1State L phi b 0 y (q / 2) (q / 4) ∘ decEmbC L = natToBits (L + 1) phi := by
      funext i
      simp only [Function.comp_apply, qDecrypt1State, decEmbC_val, i.isLt, ↓reduceDIte]
    have hqabs : qAbsFun L (natToBits (L + 1) phi) = natToBits (L + 1) absFull := by
      by_cases hzh : z < q / 2
      · have hphi_eq : phi = 2 ^ (L + 1) - (q / 2 - z) := by
          rw [hphi_def]
          have h1 : z + 2 ^ (L + 1) - q / 2 = 2 ^ (L + 1) - (q / 2 - z) := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        have habs_eq : absMag = q / 2 - z := by rw [habsMag_def]; omega
        rw [hphi_eq, qAbsFun_neg hzh hh2L]
        simp [habsFull_def, hzh, habs_eq]
      · have hge : q / 2 ≤ z := by omega
        have hphi_eq : phi = z - q / 2 := by
          rw [hphi_def]
          have h1 : z + 2 ^ (L + 1) - q / 2 = (z - q / 2) + 2 ^ (L + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have habs_eq : absMag = z - q / 2 := by rw [habsMag_def]; omega
        rw [hphi_eq, qAbsFun_nonneg hzL hge]
        simp [habsFull_def, hzh, habs_eq]
    have htoPerm : ((qAbsFun_involutive L).toPerm (qAbsFun L)) (natToBits (L + 1) phi) =
        natToBits (L + 1) absFull := hqabs
    rw [hcomp, htoPerm]
    funext w
    by_cases hwL1 : w.val < L + 1
    · have hidx : decEmbC L ⟨w.val, hwL1⟩ = w := Fin.ext rfl
      rw [← hidx, splitEquiv_symm_apply_wire, hidx]
      simp only [qDecrypt1State, hwL1, ↓reduceDIte]
    · have hnot : ¬ ∃ i : Fin (L + 1), decEmbC L i = w := by
        rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; have hi' := i.isLt
        rw [decEmbC_val] at hv; omega
      rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
      simp only [splitEquiv_apply_snd, qDecrypt1State, hwL1, ↓reduceDIte]
  -- Step 4: compare lower `L` bits (`absMag`) with `q / 4` into wire `L + 1`.
  have hstep4 :
      Circuit.eval [⟨L + L + 1, compareGate L, decEmbCmp L⟩]
        (ket (qDecrypt1State L absFull false 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L absFull m 0 y (q / 2) (q / 4)) := by
    rw [Circuit.eval_cons, Circuit.eval_nil, compareGate_eq, PlacedGate.eval_ofPerm_ket]
    congr 1
    set v3 := qDecrypt1State L absFull false 0 y (q / 2) (q / 4)
    have habs_lt : absMag < 2 ^ L := by
      rw [habsMag_def]; omega
    have ha : bitsToNat (fun i : Fin L => (v3 ∘ decEmbCmp L) ⟨i.val, by omega⟩) = absMag := by
      have hfun : (fun i : Fin L => (v3 ∘ decEmbCmp L) ⟨i.val, by omega⟩) = natToBits L absMag := by
        funext i
        have hi := i.isLt
        have hi1 : i.val < L + 1 := by omega
        simp only [Function.comp_apply, v3, qDecrypt1State, decEmbCmp_val, hi, ↓reduceIte,
          hi1, ↓reduceDIte, habsFull_def]
        by_cases hzh : z < q / 2
        · simp only [hzh, ↓reduceIte, natToBits_apply, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : 2 ^ L = 2 ^ i.val * 2 ^ (L - i.val) := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
          have heven : 2 ∣ 2 ^ (L - i.val) := dvd_pow_self 2 (by omega)
          rcases heven with ⟨k, hk⟩
          rw [add_comm, hdiv, hk, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val),
            Nat.add_mul_mod_self_left]
        · simp only [hzh, ↓reduceIte, natToBits_apply]
      rw [hfun, bitsToNat_natToBits habs_lt]
    have hb : bitsToNat (fun i : Fin L => (v3 ∘ decEmbCmp L) ⟨L + i.val, by omega⟩) = q / 4 := by
      have hfun : (fun i : Fin L => (v3 ∘ decEmbCmp L) ⟨L + i.val, by omega⟩) =
          natToBits L (q / 4) := by
        funext i
        have hi := i.isLt
        have hnot1 : ¬ (L + i.val < L) := by omega
        have hlt2 : L + i.val < L + L := by omega
        have h0 : ¬ (4 * L + 2 + (L + i.val - L) < L + 1) := by omega
        have h1 : 4 * L + 2 + (L + i.val - L) ≠ L + 1 := by omega
        have h2 : ¬ (4 * L + 2 + (L + i.val - L) < 2 * L + 2) := by omega
        have h3 : ¬ (4 * L + 2 + (L + i.val - L) < 3 * L + 2) := by omega
        have h4 : ¬ (4 * L + 2 + (L + i.val - L) < 4 * L + 2) := by omega
        simp only [Function.comp_apply, v3, qDecrypt1State, decEmbCmp_val, hnot1, hlt2,
          ↓reduceIte, h0, h1, h2, h3, h4, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits hh4L]
    rw [comparePerm_apply _ ha hb]
    funext w
    by_cases hwM : w.val = L + 1
    · have hidx : decEmbCmp L ⟨L + L, by omega⟩ = w := by
        apply Fin.ext; rw [decEmbCmp_val]
        have h1 : ¬ (L + L < L) := by omega
        have h2 : ¬ (L + L < L + L) := by omega
        simp only [h1, h2, ↓reduceIte, hwM]
      rw [← hidx, splitEquiv_symm_apply_wire, hidx]
      simp only [↓reduceIte, Function.comp_apply, hidx, v3, qDecrypt1State, hwM, lt_irrefl,
        ↓reduceDIte, Bool.xor_false]
      exact hdec
    · by_cases hwL : w.val < L
      · have hidx : decEmbCmp L ⟨w.val, by omega⟩ = w := by
          apply Fin.ext; rw [decEmbCmp_val]; simp only [hwL, ↓reduceIte]
        rw [← hidx, splitEquiv_symm_apply_wire, hidx]
        have hne : w.val ≠ L + L := by omega
        simp only [hne, ↓reduceIte, Function.comp_apply, hidx, v3, qDecrypt1State,
          show w.val < L + 1 by omega, ↓reduceDIte]
      · by_cases hw4 : 4 * L + 2 ≤ w.val ∧ w.val < 5 * L + 2
        · have hidx : decEmbCmp L ⟨L + (w.val - (4 * L + 2)), by omega⟩ = w := by
            apply Fin.ext; rw [decEmbCmp_val]
            have h1 : ¬ (L + (w.val - (4 * L + 2)) < L) := by omega
            have h2 : L + (w.val - (4 * L + 2)) < L + L := by omega
            simp only [h1, h2, ↓reduceIte]; omega
          rw [← hidx, splitEquiv_symm_apply_wire, hidx]
          have hne : L + (w.val - (4 * L + 2)) ≠ L + L := by omega
          have h0 : ¬ (w.val < L + 1) := by omega
          simp only [hne, ↓reduceIte, Function.comp_apply, hidx, v3, qDecrypt1State, h0, hwM,
            ↓reduceDIte]
        · have hnot : ¬ ∃ i : Fin (L + L + 1), decEmbCmp L i = w := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi; have hi' := i.isLt
            rw [decEmbCmp_val] at hv; split_ifs at hv <;> omega
          rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
          by_cases h0 : w.val < L + 1
          · simp only [splitEquiv_apply_snd, v3, qDecrypt1State, h0, ↓reduceDIte]
          · simp only [splitEquiv_apply_snd, v3, qDecrypt1State, h0, hwM, ↓reduceDIte]
  -- Run Steps 1–4, then cancel Steps 5–7 against Steps 3–1 on `m`.
  rw [hstep1 false, hstep2 false, hstep3 false, hstep4]
  have hstep5 : Circuit.eval [⟨L + 1, qAbsGate L, decEmbC L⟩]
      (ket (qDecrypt1State L absFull m 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L phi m 0 y (q / 2) (q / 4)) := by
    rw [← hstep3 m, Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons, Circuit.eval_nil,
      qAbsGate_eq, eval_toPerm_cancel]
  have hstep6 : Circuit.eval [⟨L + (L + 1), addModPow2Gate L, decEmbH2C L⟩]
      (ket (qDecrypt1State L phi m 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L z m 0 y (q / 2) (q / 4)) := by
    rw [← hstep2 m, Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons, Circuit.eval_nil,
      addModPow2Gate_eq, subModPow2Gate_eq]
    have := eval_ofPerm_symm_cancel (addModPow2Perm L).symm (decEmbH2C L)
      (ket (qDecrypt1State L z m 0 y (q / 2) (q / 4)))
    simpa using this
  have hstep7 : Circuit.eval [⟨L + L, addModQGate L q hq0 hqL, decEmbYC L⟩]
      (ket (qDecrypt1State L z m 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L c m 0 y (q / 2) (q / 4)) := by
    rw [← hstep1 m, Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons, Circuit.eval_nil,
      addModQGate_eq, subModQGate_eq]
    have := eval_ofPerm_symm_cancel (addModQPerm L q hq0 hqL).symm (decEmbYC L)
      (ket (qDecrypt1State L c m 0 y (q / 2) (q / 4)))
    simpa using this
  rw [hstep5, hstep6, hstep7]
  -- Step 8: controlled copy of `⌊q/2⌋` into `anc`.
  set hmVal := if m then q / 2 else 0 with hhmVal_def
  have hhm_lt : hmVal < q := by cases m <;> simp [hhmVal_def, hq0, hh2_lt]
  have hhmL : hmVal < 2 ^ L := lt_of_lt_of_le hhm_lt hqL
  have hstep8_gen : ∀ aVal : ℕ,
      Circuit.eval ((controlledCopyConstCircuit L (q / 2)).mapWires (decEmbMAnc L))
        (ket (qDecrypt1State L aVal m 0 y (q / 2) (q / 4))) =
      ket (qDecrypt1State L aVal m hmVal y (q / 2) (q / 4)) := fun aVal => by
    have hsub : qDecrypt1State L aVal m 0 y (q / 2) (q / 4) ∘ decEmbMAnc L =
        fun w : Fin (1 + L) => if w.val = 0 then m else false := by
      funext w
      have hw := w.isLt
      by_cases hw0 : w.val = 0
      · have hlt : ¬ (L + 1 < L + 1) := by omega
        simp only [Function.comp_apply, qDecrypt1State, decEmbMAnc_val, hw0, ↓reduceIte,
          hlt, ↓reduceDIte]
      · have h0 : ¬ (L + 2 + (w.val - 1) < L + 1) := by omega
        have h1 : L + 2 + (w.val - 1) ≠ L + 1 := by omega
        have h2 : L + 2 + (w.val - 1) < 2 * L + 2 := by omega
        simp only [Function.comp_apply, qDecrypt1State, decEmbMAnc_val, hw0, ↓reduceIte,
          h0, h1, h2, ↓reduceDIte, natToBits_zero]
    have hinner := controlledCopyConstCircuit_eval_zero L (q / 2) m
    rw [← hsub] at hinner
    rw [circuit_mapWires_eval_ket_of_perm (decEmbMAnc L) _ _ _ hinner]
    congr 1
    funext w
    by_cases hwM : w.val = L + 1
    · have hidx : decEmbMAnc L ⟨0, by omega⟩ = w := by
        apply Fin.ext; rw [decEmbMAnc_val]; simp only [↓reduceIte, hwM]
      rw [← hidx, glue_apply_emb, hidx]
      simp only [qDecrypt1State, hwM, lt_irrefl, ↓reduceDIte]
    · by_cases hwAnc : L + 2 ≤ w.val ∧ w.val < 2 * L + 2
      · have hidx : decEmbMAnc L ⟨w.val - (L + 1), by omega⟩ = w := by
          apply Fin.ext; rw [decEmbMAnc_val]
          have hne0 : w.val - (L + 1) ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]; omega
        rw [← hidx, glue_apply_emb, hidx]
        have hne0 : w.val - (L + 1) ≠ 0 := by omega
        have h0 : ¬ (w.val < L + 1) := by omega
        simp only [hne0, qDecrypt1State, h0, hwM, hwAnc.2, ↓reduceDIte, hhmVal_def]
        cases m
        · simp [natToBits_zero]
        · simp only [↓reduceIte, natToBits_apply]
          have hsub : w.val - (L + 1) - 1 = w.val - (L + 2) := by omega
          rw [hsub]
      · have hnot : ∀ i : Fin (1 + L), decEmbMAnc L i ≠ w := fun i h => by
          have hv := congrArg Fin.val h; have hi := i.isLt
          rw [decEmbMAnc_val] at hv; split_ifs at hv <;> omega
        rw [glue_of_not _ _ _ hnot]
        by_cases h0 : w.val < L + 1
        · simp only [qDecrypt1State, h0, ↓reduceDIte]
        · have h2 : ¬ (w.val < 2 * L + 2) := by omega
          simp only [qDecrypt1State, h0, hwM, h2, ↓reduceDIte]
  rw [hstep8_gen c]
  -- Step 9: subtract `anc = ⌊q/2⌋ * m` from `c` modulo `q` to recover `x` unentangled!
  have hstep9 :
      Circuit.eval [⟨L + L, subModQGate L q hq0 hqL, decEmbAncC L⟩]
        (ket (qDecrypt1State L c m hmVal y (q / 2) (q / 4))) =
      ket (qDecrypt1State L x m hmVal y (q / 2) (q / 4)) := by
    rw [Circuit.eval_cons, Circuit.eval_nil, subModQGate_eq, PlacedGate.eval_ofPerm_ket]
    congr 1
    set v8 := qDecrypt1State L c m hmVal y (q / 2) (q / 4)
    have hfst : bitsToNat (fun i : Fin L => (v8 ∘ decEmbAncC L) ⟨i.val, by omega⟩) = hmVal := by
      have hfun : (fun i : Fin L => (v8 ∘ decEmbAncC L) ⟨i.val, by omega⟩) = natToBits L hmVal := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (L + 2 + i.val < L + 1) := by omega
        have h1 : L + 2 + i.val ≠ L + 1 := by omega
        have h2 : L + 2 + i.val < 2 * L + 2 := by omega
        simp only [Function.comp_apply, v8, qDecrypt1State, decEmbAncC_val, hi, ↓reduceIte,
          h0, h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hfun, bitsToNat_natToBits hhmL]
    have hsnd : bitsToNat (fun i : Fin L => (v8 ∘ decEmbAncC L) ⟨L + i.val, by omega⟩) = c := by
      have hfun : (fun i : Fin L => (v8 ∘ decEmbAncC L) ⟨L + i.val, by omega⟩) = natToBits L c := by
        funext i
        have hi := i.isLt
        have h0 : ¬ (L + i.val < L) := by omega
        have h1 : L + i.val - L < L + 1 := by omega
        simp only [Function.comp_apply, v8, qDecrypt1State, decEmbAncC_val, h0, ↓reduceIte,
          h1, ↓reduceDIte, natToBits_apply]
        simp
      rw [hfun, bitsToNat_natToBits hcL]
    have hback : (c + q - hmVal) % q = x := by
      change ((x + hmVal) % q + q - hmVal) % q = x
      by_cases hsum : x + hmVal < q
      · rw [Nat.mod_eq_of_lt hsum]
        have h1 : x + hmVal + q - hmVal = x + q := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · have hlt2 : x + hmVal - q < q := by omega
        have hmod' : (x + hmVal) % q = x + hmVal - q := by
          have heq : x + hmVal = (x + hmVal - q) + q := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod']
        have h1 : x + hmVal - q + q - hmVal = x := by omega
        rw [h1, Nat.mod_eq_of_lt hx]
    rw [addModQPerm_symm_apply hq0 hqL _ hhm_lt hc_lt hfst hsnd, hback]
    funext w
    by_cases hwL : w.val < L
    · have hidx : decEmbAncC L ⟨L + w.val, by omega⟩ = w := by
        apply Fin.ext; rw [decEmbAncC_val]
        have : ¬ (L + w.val < L) := by omega
        simp only [this, ↓reduceIte]; omega
      rw [← hidx, splitEquiv_symm_apply_wire, hidx]
      have hnot : ¬ (L + w.val < L) := by omega
      simp only [hnot, ↓reduceDIte, qDecrypt1State, show w.val < L + 1 by omega, natToBits_apply]
      simp
    · by_cases hwEq : w.val = L
      · have hnot : ¬ ∃ i : Fin (L + L), decEmbAncC L i = w := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi; have hi' := i.isLt
          rw [decEmbAncC_val] at hv; split_ifs at hv <;> omega
        rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
        simp only [splitEquiv_apply_snd, v8, qDecrypt1State, natToBits_apply,
          Nat.testBit_eq_decide_div_mod_eq, hwEq]
        rw [Nat.div_eq_of_lt hcL, Nat.div_eq_of_lt hxL]
      · by_cases hwAnc : L + 2 ≤ w.val ∧ w.val < 2 * L + 2
        · have hidx : decEmbAncC L ⟨w.val - (L + 2), by omega⟩ = w := by
            apply Fin.ext; rw [decEmbAncC_val]
            have : w.val - (L + 2) < L := by omega
            simp only [this, ↓reduceIte]; omega
          rw [← hidx, splitEquiv_symm_apply_wire, hidx]
          have hltL : w.val - (L + 2) < L := by omega
          have h0 : ¬ (w.val < L + 1) := by omega
          have h1 : w.val ≠ L + 1 := by omega
          simp only [hltL, ↓reduceDIte, qDecrypt1State, h0, h1, hwAnc.2]
        · have hnot : ¬ ∃ i : Fin (L + L), decEmbAncC L i = w := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi; have hi' := i.isLt
            rw [decEmbAncC_val] at hv; split_ifs at hv <;> omega
          rw [splitEquiv_symm_apply_of_not _ _ _ w hnot]
          simp only [splitEquiv_apply_snd, v8, qDecrypt1State, show ¬ (w.val < L + 1) by omega,
            ↓reduceDIte]
  rw [hstep9]
  -- Step 10: uncompute `anc = ⌊q/2⌋ * m` back to `0` (self-inverse of Step 8!).
  have hstep10 :
      Circuit.eval ((controlledCopyConstCircuit L (q / 2)).mapWires (decEmbMAnc L))
        (ket (qDecrypt1State L x m hmVal y (q / 2) (q / 4))) =
      ket (qDecrypt1State L x m 0 y (q / 2) (q / 4)) := by
    have hsub : qDecrypt1State L x m hmVal y (q / 2) (q / 4) ∘ decEmbMAnc L =
        fun w : Fin (1 + L) =>
          if h0 : w.val = 0 then m else natToBits L hmVal ⟨w.val - 1, by omega⟩ := by
      funext w
      have hw := w.isLt
      by_cases hw0 : w.val = 0
      · have hlt : ¬ (L + 1 < L + 1) := by omega
        simp only [Function.comp_apply, qDecrypt1State, decEmbMAnc_val, hw0, ↓reduceIte,
          hlt, ↓reduceDIte]
      · have h0 : ¬ (L + 2 + (w.val - 1) < L + 1) := by omega
        have h1 : L + 2 + (w.val - 1) ≠ L + 1 := by omega
        have h2 : L + 2 + (w.val - 1) < 2 * L + 2 := by omega
        simp only [Function.comp_apply, qDecrypt1State, decEmbMAnc_val, hw0, ↓reduceIte,
          h0, h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    have hinner : Circuit.eval (controlledCopyConstCircuit L (q / 2))
        (ket (qDecrypt1State L x m hmVal y (q / 2) (q / 4) ∘ decEmbMAnc L)) =
        ket (fun w : Fin (1 + L) => if w.val = 0 then m else false) := by
      rw [hsub, controlledCopyConstCircuit_eval_ket]
      congr 1
      funext w
      by_cases hw0 : w.val = 0
      · simp [hw0]
      · simp only [hw0, ↓reduceDIte, ↓reduceIte, natToBits_apply, hhmVal_def]
        cases m <;> by_cases hb : (q / 2).testBit (w.val - 1) <;> simp [hb]
    rw [circuit_mapWires_eval_ket_of_perm (decEmbMAnc L) _ _ _ hinner]
    congr 1
    funext w
    by_cases hwM : w.val = L + 1
    · have hidx : decEmbMAnc L ⟨0, by omega⟩ = w := by
        apply Fin.ext; rw [decEmbMAnc_val]; simp only [↓reduceIte, hwM]
      rw [← hidx, glue_apply_emb, hidx]
      simp only [↓reduceIte, qDecrypt1State, hwM, lt_irrefl, ↓reduceDIte]
    · by_cases hwAnc : L + 2 ≤ w.val ∧ w.val < 2 * L + 2
      · have hidx : decEmbMAnc L ⟨w.val - (L + 1), by omega⟩ = w := by
          apply Fin.ext; rw [decEmbMAnc_val]
          have hne0 : w.val - (L + 1) ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]; omega
        rw [← hidx, glue_apply_emb, hidx]
        have hne0 : w.val - (L + 1) ≠ 0 := by omega
        have h0 : ¬ (w.val < L + 1) := by omega
        simp only [hne0, ↓reduceIte, qDecrypt1State, h0, hwM, hwAnc.2, ↓reduceDIte, natToBits_zero]
      · have hnot : ∀ i : Fin (1 + L), decEmbMAnc L i ≠ w := fun i h => by
          have hv := congrArg Fin.val h; have hi := i.isLt
          rw [decEmbMAnc_val] at hv; split_ifs at hv <;> omega
        rw [glue_of_not _ _ _ hnot]
        by_cases h0 : w.val < L + 1
        · simp only [qDecrypt1State, h0, ↓reduceDIte]
        · simp only [qDecrypt1State, h0, hwM, show ¬ (w.val < 2 * L + 2) by omega, ↓reduceDIte]
  exact hstep10

/-- **Superposition correctness of `qDecrypt1Circuit` (`main.tex:346, 357`)**:
when the decryption noise satisfies the threshold condition for both basis bits `false` and `true`,
`qDecrypt1Circuit` recovers any 1-qubit quantum superposition `α₀ |0⟩ + α₁ |1⟩` completely
unentangled from `|x⟩` and all ancillas. -/
theorem qDecrypt1Circuit_eval_superposition {L q : ℕ} (hq : 2 ≤ q) (hqL : q ≤ 2 ^ L)
    {x y : ℕ} (hx : x < q) (hy : y < q) (α₀ α₁ : ℂ)
    (hdec0 : decide (Int.natAbs ((((x + 0) % q + q - y) % q : ℕ) - ((q / 2 : ℕ) : ℤ)) < q / 4) =
      false)
    (hdec1 : decide (Int.natAbs ((((x + q / 2) % q + q - y) % q : ℕ) - ((q / 2 : ℕ) : ℤ)) <
      q / 4) = true) :
    let hq0 : 0 < q := by omega
    let t := (x + q / 2) % q
    Circuit.eval (qDecrypt1Circuit L q hq0 hqL)
        (α₀ • ket (qDecrypt1State L x false 0 y (q / 2) (q / 4)) +
          α₁ • ket (qDecrypt1State L t false 0 y (q / 2) (q / 4))) =
      α₀ • ket (qDecrypt1State L x false 0 y (q / 2) (q / 4)) +
        α₁ • ket (qDecrypt1State L x true 0 y (q / 2) (q / 4)) := by
  intro hq0 t
  rw [map_add, map_smul, map_smul]
  have h0 := qDecrypt1Circuit_eval_ket hq hqL hx hy false (by simpa using hdec0)
  have h1 := qDecrypt1Circuit_eval_ket hq hqL hx hy true (by simpa using hdec1)
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_eq_of_lt hx] at h0
  simp only [↓reduceIte] at h1
  rw [h0, h1]

end Papers.arxiv_2109_15049
