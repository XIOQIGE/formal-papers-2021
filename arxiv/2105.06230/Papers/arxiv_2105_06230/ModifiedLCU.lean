module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Guolong Cui,
   Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu, "Fast
   Black-Box Quantum State Preparation Based on Linear Combination of Unitaries",
   arXiv:2105.06230, https://arxiv.org/abs/2105.06230, DOI:
   https://doi.org/10.1007/s11128-021-03203-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06230.Defs
public import Papers.arxiv_2105_06230.LCU

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified LCU-Based Black-Box Quantum State Preparation (Section 3)

This module formalizes the Modified-LCU black-box quantum state preparation algorithm of
Wang et al., *"Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries"*
(`arXiv:2105.06230`, Section 3, Fig. 2, Eqs. (5)–(6)):

- **One-hot Control state preparation (Eq. (5))**: a cascade of `X_0` followed by `n` pairs of
  `(CH_{k → k+1}, CNOT_{k+1 → k})` on `n + 1` qubits prepares
  `∑_{i=0}^{n-1} 2^{-(i+1)/2} |2^{n-i}⟩ + 2^{-n/2} |1⟩` (`run_modPrepareCircuit`), with
  step-by-step prefix formula matching the intermediate 2-qubit and 3-qubit states in Section 3
  (`run_modPreparePrefix`) and an exact 1-CNOT-per-`CH` decomposition
  (`matrix_modPrepareCircuitDecomp`).
- **General controlled-`R_y` cascade (Section 3 remark)**: replacing `CH` by controlled `R_y`
  prepares any normalized nonnegative real one-hot superposition `∑_{i=0}^n c_i |e_i⟩`
  (`exists_genOneHotPrepareCircuit`).
- **Modified-LCU transduction circuit (Fig. 2 & Eq. (6))**: built on `n + (n + 1) + 1` qubits
  (`n` Data, `n + 1` Control, `1` Flag) using only `n` Toffoli gates in the select layer,
  proving exact state evolution Eq. (6) (`modLCU_state_evolution`), success probability
  `(‖x‖₂ / √d)²` (`modLCU_success_prob`), Data-register uncomputation to `|target⟩ ⊗ |0^n⟩`
  (`modLCU_postMeasure_uncompute`), and `O(√d / ‖x‖₂)` amplitude amplification (`modLCU_ampAmp`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_06230

open Cslib.Quantum Matrix Finset Real
open scoped Kronecker

/-! ### One-hot basis encoding and cascade state preparation (Eq. 5) -/

/-- The one-hot bitstring on `n + 1` qubits with a single `true` at position `k : Fin (n + 1)`,
representing the big-endian integer `2 ^ (n - k)`. -/
def oneHotBits (n : ℕ) (k : Fin (n + 1)) : Fin (n + 1) → Bool :=
  fun i => decide (i = k)

/-- `oneHotBits n k` evaluates to `true` at `k` and `false` elsewhere. -/
@[simp]
theorem oneHotBits_apply (n : ℕ) (k i : Fin (n + 1)) :
    oneHotBits n k i = decide (i = k) := by
  rfl

/-- `oneHotBits n` is injective in `k`. -/
theorem oneHotBits_injective (n : ℕ) : Function.Injective (oneHotBits n) := by
  intro a b h
  have ha := congrFun h a
  simpa [oneHotBits] using ha

/-- The big-endian integer value of `oneHotBits n k` is `2 ^ (n - k)` (so `i < n` gives
`|2^{n-i}⟩` and `i = n` gives `|1⟩`, matching Eq. (5)). -/
theorem val_bigEndianEquiv_oneHotBits (n : ℕ) (k : Fin (n + 1)) :
    (bigEndianEquiv (n + 1) (oneHotBits n k) : ℕ) = 2 ^ (n - k.val) := by
  rw [val_bigEndianEquiv, Finset.sum_eq_single k]
  · simp [oneHotBits]
  · intro i _ hik
    simp [oneHotBits, hik]
  · simp

/-- One cascade step `(CH_{k → k+1}, CNOT_{k+1 → k})` on `n + 1` qubits (Fig. 2). -/
noncomputable def modPrepareStep (n : ℕ) (k : Fin n) : Circuit (n + 1) :=
  [chPlaced ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
    (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega),
   cnotPlaced ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩
    (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)]

/-- The same cascade step with `CH` replaced by its exact 1-CNOT decomposition `chDecompCircuit`. -/
noncomputable def modPrepareStepDecomp (n : ℕ) (k : Fin n) : Circuit (n + 1) :=
  chDecompCircuit ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
    (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega) ++
  [cnotPlaced ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩
    (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)]

/-- Exact matrix equality between `modPrepareStepDecomp` and `modPrepareStep`. -/
theorem matrix_modPrepareStepDecomp (n : ℕ) (k : Fin n) :
    Circuit.matrix (modPrepareStepDecomp n k) = Circuit.matrix (modPrepareStep n k) := by
  unfold modPrepareStepDecomp modPrepareStep
  rw [Circuit.matrix_append, matrix_chDecompCircuit]
  simp

/-- The first `r ≤ n` steps of the Modified-LCU Control preparation circuit on `n + 1` qubits. -/
noncomputable def modPreparePrefix (n r : ℕ) : Circuit (n + 1) :=
  notPlaced ⟨0, Nat.succ_pos n⟩ :: ((List.finRange n).take r).flatMap (modPrepareStep n)

/-- The full Modified-LCU Control preparation circuit `A_mod` on `n + 1` qubits (Fig. 2). -/
noncomputable def modPrepareCircuit (n : ℕ) : Circuit (n + 1) :=
  modPreparePrefix n n

/-- The elementary-gate version of `modPrepareCircuit n` using `chDecompCircuit` (`2n` CNOTs). -/
noncomputable def modPrepareCircuitDecomp (n : ℕ) : Circuit (n + 1) :=
  notPlaced ⟨0, Nat.succ_pos n⟩ :: (List.finRange n).flatMap (modPrepareStepDecomp n)

/-- Exact matrix equality between `modPrepareCircuitDecomp n` and `modPrepareCircuit n`. -/
theorem matrix_modPrepareCircuitDecomp (n : ℕ) :
    Circuit.matrix (modPrepareCircuitDecomp n) = Circuit.matrix (modPrepareCircuit n) := by
  unfold modPrepareCircuitDecomp modPrepareCircuit modPreparePrefix
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [htake, Circuit.matrix_cons, Circuit.matrix_cons]
  congr 1
  have hflat : ∀ l : List (Fin n),
      Circuit.matrix (l.flatMap (modPrepareStepDecomp n)) =
        Circuit.matrix (l.flatMap (modPrepareStep n)) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, Circuit.matrix_append, matrix_modPrepareStepDecomp, ih]
  exact hflat (List.finRange n)

/-- **Step-by-step prefix evolution of the Modified-LCU Control circuit (Section 3, Eq. 5)**:
after `r ≤ n` cascade steps `(CH, CNOT)`, the `(n + 1)`-qubit Control register is in the state
`∑_{i=0}^{r-1} 2^{-(i+1)/2} |e_i⟩ + 2^{-r/2} |e_r⟩`. -/
theorem run_modPreparePrefix (n r : ℕ) (hr : r ≤ n) :
    Circuit.run (modPreparePrefix n r) (fun _ => false) =
      (∑ i : Fin r, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
        ket (oneHotBits n ⟨i.val, by omega⟩)) +
      ((Real.sqrt ((2 : ℝ)⁻¹ ^ r) : ℝ) : ℂ) • ket (oneHotBits n ⟨r, by omega⟩) := by
  induction r with
  | zero =>
    unfold Circuit.run modPreparePrefix
    simp only [List.take_zero, List.flatMap_nil, Circuit.eval_cons, Circuit.eval_nil,
      eval_notPlaced_ket, Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_zero,
      Real.sqrt_one, Complex.ofReal_one, one_smul]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  | succ k ih =>
    have hk : k < n := hr
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk])]
      simp
    unfold Circuit.run modPreparePrefix
    rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_cons, Circuit.eval_append]
    have hprev : Circuit.eval (((List.finRange n).take k).flatMap (modPrepareStep n))
        ((notPlaced ⟨0, Nat.succ_pos n⟩).eval (ket fun _ => false)) =
        Circuit.run (modPreparePrefix n k) (fun _ => false) := by
      unfold Circuit.run modPreparePrefix
      rw [Circuit.eval_cons]
    rw [hprev, ih (le_of_lt hk), map_add, map_sum, map_smul]
    have hfix : ∀ i : Fin k,
        Circuit.eval (modPrepareStep n ⟨k, hk⟩)
          (((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) • ket (oneHotBits n ⟨i.val, by omega⟩)) =
        ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) • ket (oneHotBits n ⟨i.val, by omega⟩) := by
      intro i
      rw [map_smul]
      congr 1
      unfold modPrepareStep
      simp only [Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_chPlaced_ket]
      have h0 : oneHotBits n ⟨i.val, by omega⟩ ⟨k, by omega⟩ = false := by
        simp only [oneHotBits_apply, decide_eq_false_iff_not]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h1 : oneHotBits n ⟨i.val, by omega⟩ ⟨k + 1, by omega⟩ = false := by
        simp only [oneHotBits_apply, decide_eq_false_iff_not]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_cnotPlaced_ket, h1, Bool.xor_false, Function.update_eq_self]
    have hlast : Circuit.eval (modPrepareStep n ⟨k, hk⟩) (ket (oneHotBits n ⟨k, by omega⟩)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (oneHotBits n ⟨k, by omega⟩) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (oneHotBits n ⟨k + 1, by omega⟩) := by
      unfold modPrepareStep
      simp only [Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_chPlaced_ket]
      have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h0 : oneHotBits n ⟨k, by omega⟩ ⟨k, by omega⟩ = true := by simp
      have h1 : oneHotBits n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = false := by simp [hne.symm]
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Gate.hadamard_apply, Bool.and_false,
        one_mul, map_add, map_smul, eval_cnotPlaced_ket]
      have huf : Function.update (oneHotBits n ⟨k, by omega⟩) ⟨k + 1, by omega⟩ false =
          oneHotBits n ⟨k, by omega⟩ :=
        Function.update_eq_self_iff.mpr h1.symm
      rw [huf]
      simp only [Function.update_of_ne hne, Function.update_self, h0, h1, Bool.xor_false,
        Bool.xor_true, Bool.not_true]
      have hu0 : Function.update (oneHotBits n ⟨k, by omega⟩) ⟨k, by omega⟩ true =
          oneHotBits n ⟨k, by omega⟩ :=
        Function.update_eq_self_iff.mpr h0.symm
      have hu1 : Function.update
          (Function.update (oneHotBits n ⟨k, by omega⟩) ⟨k + 1, by omega⟩ true)
          ⟨k, by omega⟩ false = oneHotBits n ⟨k + 1, by omega⟩ := by
        funext j
        by_cases hj0 : j = ⟨k, by omega⟩
        · subst hj0; simp [hne]
        · rw [Function.update_of_ne hj0]
          by_cases hj1 : j = ⟨k + 1, by omega⟩
          · subst hj1; simp
          · simp [hj0, hj1, oneHotBits]
      rw [hu0, hu1]
    simp_rw [hfix]
    rw [hlast, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul]
    have hmul : Real.sqrt ((2 : ℝ)⁻¹ ^ k) * (Real.sqrt 2)⁻¹ =
        Real.sqrt ((2 : ℝ)⁻¹ ^ (k + 1)) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), pow_succ]
    rw [hmul, Fin.sum_univ_castSucc, add_assoc]
    congr 1
    simp only [Fin.val_last, bitWeight_eq]

/-- The target Modified-LCU Control state from Eq. (5) of `arXiv:2105.06230`:
`∑_{i=0}^{n-1} 2^{-(i+1)/2} |2^{n-i}⟩ + 2^{-n/2} |1⟩`. -/
noncomputable def modPrepareState (n : ℕ) : Qubits (n + 1) :=
  (∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
    ket (oneHotBits n ⟨i.val, by omega⟩)) +
  ((Real.sqrt ((2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) • ket (oneHotBits n (Fin.last n))

/-- **Eq. (5) of `arXiv:2105.06230`**: the Modified-LCU Control circuit `modPrepareCircuit n`
prepares `modPrepareState n` from `|0^{n+1}⟩`. -/
theorem run_modPrepareCircuit (n : ℕ) :
    Circuit.run (modPrepareCircuit n) (fun _ => false) = modPrepareState n := by
  exact run_modPreparePrefix n n (le_refl n)

/-- Normalization of `modPrepareState n` (`‖|ψ_mod⟩‖ = 1`). -/
theorem norm_modPrepareState (n : ℕ) : ‖modPrepareState n‖ = 1 := by
  rw [← run_modPrepareCircuit]
  exact Circuit.norm_run _ _

/-! ### General Controlled-`R_y` One-Hot State Preparation (Section 3 Remark) -/

/-- One step of the generalized controlled-`R_y` cascade `(CR_y(2 α_k), CNOT)` on `n + 1` qubits
(Section 3 remark). -/
noncomputable def genOneHotStep (n : ℕ) (α : Fin n → ℝ) (k : Fin n) : Circuit (n + 1) :=
  [cryPlaced (2 * α k) ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩
    (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega),
   cnotPlaced ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩
    (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)]

/-- The generalized one-hot state preparation circuit replacing `CH` by controlled `R_y(2 α_k)`. -/
noncomputable def genOneHotPrepareCircuit (n : ℕ) (α : Fin n → ℝ) : Circuit (n + 1) :=
  notPlaced ⟨0, Nat.succ_pos n⟩ :: (List.finRange n).flatMap (genOneHotStep n α)

private theorem run_genOneHotPrefix (n : ℕ) (α : Fin n → ℝ) (r : ℕ) (hr : r ≤ n) :
    Circuit.run
      (notPlaced ⟨0, Nat.succ_pos n⟩ :: ((List.finRange n).take r).flatMap (genOneHotStep n α))
      (fun _ => false) =
      (∑ i : Fin r,
        ((Real.cos (α ⟨i.val, by omega⟩) *
          ∏ j : Fin i.val, Real.sin (α ⟨j.val, by omega⟩) : ℝ) : ℂ) •
          ket (oneHotBits n ⟨i.val, by omega⟩)) +
      ((∏ j : Fin r, Real.sin (α ⟨j.val, by omega⟩) : ℝ) : ℂ) •
        ket (oneHotBits n ⟨r, by omega⟩) := by
  induction r with
  | zero =>
    unfold Circuit.run
    simp only [List.take_zero, List.flatMap_nil, Circuit.eval_cons, Circuit.eval_nil,
      eval_notPlaced_ket, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, zero_add,
      Complex.ofReal_one, one_smul]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  | succ k ih =>
    have hk : k < n := hr
    have htake : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk])]
      simp
    unfold Circuit.run
    rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_cons, Circuit.eval_append]
    have hprev : Circuit.eval (((List.finRange n).take k).flatMap (genOneHotStep n α))
        ((notPlaced ⟨0, Nat.succ_pos n⟩).eval (ket fun _ => false)) =
        Circuit.run (notPlaced ⟨0, Nat.succ_pos n⟩ ::
          ((List.finRange n).take k).flatMap (genOneHotStep n α)) (fun _ => false) := by
      unfold Circuit.run
      rw [Circuit.eval_cons]
    rw [hprev, ih (le_of_lt hk), map_add, map_sum, map_smul]
    have hfix : ∀ i : Fin k,
        Circuit.eval (genOneHotStep n α ⟨k, hk⟩) (ket (oneHotBits n ⟨i.val, by omega⟩)) =
        ket (oneHotBits n ⟨i.val, by omega⟩) := by
      intro i
      unfold genOneHotStep
      simp only [Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_cryPlaced_ket]
      have h0 : oneHotBits n ⟨i.val, by omega⟩ ⟨k, by omega⟩ = false := by
        simp only [oneHotBits_apply, decide_eq_false_iff_not]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h1 : oneHotBits n ⟨i.val, by omega⟩ ⟨k + 1, by omega⟩ = false := by
        simp only [oneHotBits_apply, decide_eq_false_iff_not]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_cnotPlaced_ket, h1, Bool.xor_false, Function.update_eq_self]
    have hlast : Circuit.eval (genOneHotStep n α ⟨k, hk⟩) (ket (oneHotBits n ⟨k, by omega⟩)) =
        (Real.cos (α ⟨k, hk⟩) : ℂ) • ket (oneHotBits n ⟨k, by omega⟩) +
        (Real.sin (α ⟨k, hk⟩) : ℂ) • ket (oneHotBits n ⟨k + 1, by omega⟩) := by
      unfold genOneHotStep
      simp only [Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_cryPlaced_ket]
      have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h0 : oneHotBits n ⟨k, by omega⟩ ⟨k, by omega⟩ = true := by simp
      have h1 : oneHotBits n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = false := by simp [hne.symm]
      have h2 : 2 * α ⟨k, hk⟩ / 2 = α ⟨k, hk⟩ := by ring
      simp only [h0, h1, ↓reduceIte, ryGate_apply, h2, map_add, map_smul, eval_cnotPlaced_ket]
      have huf : Function.update (oneHotBits n ⟨k, by omega⟩) ⟨k + 1, by omega⟩ false =
          oneHotBits n ⟨k, by omega⟩ :=
        Function.update_eq_self_iff.mpr h1.symm
      rw [huf]
      simp only [Function.update_of_ne hne, Function.update_self, h0, h1, Bool.xor_false,
        Bool.xor_true, Bool.not_true]
      have hu0 : Function.update (oneHotBits n ⟨k, by omega⟩) ⟨k, by omega⟩ true =
          oneHotBits n ⟨k, by omega⟩ :=
        Function.update_eq_self_iff.mpr h0.symm
      have hu1 : Function.update
          (Function.update (oneHotBits n ⟨k, by omega⟩) ⟨k + 1, by omega⟩ true)
          ⟨k, by omega⟩ false = oneHotBits n ⟨k + 1, by omega⟩ := by
        funext j
        by_cases hj0 : j = ⟨k, by omega⟩
        · subst hj0; simp [hne]
        · rw [Function.update_of_ne hj0]
          by_cases hj1 : j = ⟨k + 1, by omega⟩
          · subst hj1; simp
          · simp [hj0, hj1, oneHotBits]
      rw [hu0, hu1]
    have hmap : ∀ i : Fin k,
        Circuit.eval (genOneHotStep n α ⟨k, hk⟩)
          (((Real.cos (α ⟨i.val, by omega⟩) *
            ∏ j : Fin i.val, Real.sin (α ⟨j.val, by omega⟩) : ℝ) : ℂ) •
            ket (oneHotBits n ⟨i.val, by omega⟩)) =
        ((Real.cos (α ⟨i.val, by omega⟩) *
          ∏ j : Fin i.val, Real.sin (α ⟨j.val, by omega⟩) : ℝ) : ℂ) •
          ket (oneHotBits n ⟨i.val, by omega⟩) := by
      intro i; rw [map_smul, hfix i]
    simp_rw [hmap]
    rw [hlast, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [Fin.sum_univ_castSucc, add_assoc]
    congr 1
    · congr 1
      · simp only [Fin.val_last, mul_comm]
      · congr 2
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]

/-- **Section 3 Remark (general LCU `A` preparation via controlled `R_y` cascade)**:
for any normalized nonnegative amplitude vector `c : Fin (n + 1) → ℝ` (`c_i ≥ 0`, `∑ c_i² = 1`),
there exist rotation angles `α : Fin n → ℝ` such that `genOneHotPrepareCircuit n α` prepares
`∑_{i=0}^n c_i |e_i⟩` from `|0^{n+1}⟩`. -/
theorem exists_genOneHotPrepareCircuit (n : ℕ) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hnorm : ∑ i : Fin (n + 1), c i ^ 2 = 1) :
    ∃ α : Fin n → ℝ,
      Circuit.run (genOneHotPrepareCircuit n α) (fun _ => false) =
        ∑ i : Fin (n + 1), (c i : ℂ) • ket (oneHotBits n i) := by
  let tailSq : ℕ → ℝ := fun k =>
    ∑ i : Fin (n + 1), if k ≤ i.val then c i ^ 2 else 0
  have htail_nn : ∀ k, 0 ≤ tailSq k := fun k =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have htail_zero : tailSq 0 = 1 := by
    simp [tailSq, hnorm]
  have htail_step : ∀ k : Fin n, tailSq k.val = c k.castSucc ^ 2 + tailSq (k.val + 1) := by
    intro k
    simp only [tailSq]
    have hsplit : ∀ i : Fin (n + 1),
        (if k.val ≤ i.val then c i ^ 2 else 0) =
          (if i = k.castSucc then c i ^ 2 else 0) +
          (if k.val + 1 ≤ i.val then c i ^ 2 else 0) := by
      intro i
      by_cases hlt : i.val < k.val
      · have hne : i ≠ k.castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
        have h1 : ¬ k.val ≤ i.val := by omega
        have h2 : ¬ k.val + 1 ≤ i.val := by omega
        simp [hne, h1, h2]
      · by_cases heq : i.val = k.val
        · have hi : i = k.castSucc := Fin.ext (by simp [heq])
          simp [hi]
        · have hne : i ≠ k.castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
          have h1 : k.val ≤ i.val := by omega
          have h2 : k.val + 1 ≤ i.val := by omega
          simp [hne, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k.castSucc]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  let α : Fin n → ℝ := fun k =>
    if tailSq k.val = 0 then 0 else Real.arccos (c k.castSucc / Real.sqrt (tailSq k.val))
  refine ⟨α, ?_⟩
  have hrun := run_genOneHotPrefix n α n (le_refl n)
  have htake : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le (by simp)]
  rw [htake] at hrun
  change Circuit.run (genOneHotPrepareCircuit n α) (fun _ => false) = _ at hrun
  rw [hrun]
  have hprod : ∀ (r : ℕ) (hr : r ≤ n),
      (∏ j : Fin r, Real.sin (α ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)) = Real.sqrt (tailSq r) := by
    intro r hr
    induction r with
    | zero => simp [htail_zero]
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (le_of_lt hr)]
      by_cases ht0 : tailSq k = 0
      · have hnext0 : tailSq (k + 1) = 0 := by
          have hst := htail_step ⟨k, hr⟩
          have hnn := htail_nn (k + 1)
          have hsq := sq_nonneg (c (⟨k, hr⟩ : Fin n).castSucc)
          linarith
        simp [ht0, hnext0]
      · have ht_pos : 0 < tailSq k := lt_of_le_of_ne (htail_nn k) (Ne.symm ht0)
        have hst := htail_step ⟨k, hr⟩
        have hsin_val : Real.sin (α ⟨k, hr⟩) =
            Real.sqrt (tailSq (k + 1)) / Real.sqrt (tailSq k) := by
          simp only [α, ht0, ↓reduceIte, Real.sin_arccos, div_pow, Real.sq_sqrt (le_of_lt ht_pos)]
          have hsub : 1 - c (⟨k, hr⟩ : Fin n).castSucc ^ 2 / tailSq k =
              tailSq (k + 1) / tailSq k := by
            field_simp [ht0]; linarith
          rw [hsub, Real.sqrt_div (htail_nn (k + 1))]
        rw [hsin_val, mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr ht_pos))]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hprod i.val (le_of_lt i.isLt)]
    congr 1
    congr 1
    by_cases ht0 : tailSq i.val = 0
    · have hc0 : c i.castSucc = 0 := by
        have hst := htail_step i
        have hnn := htail_nn (i.val + 1)
        have hsq0 : c i.castSucc ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hsq0
      simp [ht0, hc0]
    · have ht_pos : 0 < tailSq i.val := lt_of_le_of_ne (htail_nn i.val) (Ne.symm ht0)
      have hc_le : c i.castSucc / Real.sqrt (tailSq i.val) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr ht_pos)]
        have hsq_le : c i.castSucc ^ 2 ≤ tailSq i.val := by
          linarith [htail_step i, htail_nn (i.val + 1)]
        calc c i.castSucc = Real.sqrt (c i.castSucc ^ 2) := (Real.sqrt_sq (hc _)).symm
          _ ≤ Real.sqrt (tailSq i.val) := Real.sqrt_le_sqrt hsq_le
      have hc_nn : 0 ≤ c i.castSucc / Real.sqrt (tailSq i.val) :=
        div_nonneg (hc _) (Real.sqrt_nonneg _)
      have hcos_val : Real.cos (α i) = c i.castSucc / Real.sqrt (tailSq i.val) := by
        simp only [α, ht0, ↓reduceIte]
        exact Real.cos_arccos (by linarith) hc_le
      rw [hcos_val, div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr ht_pos))]
  · rw [hprod n (le_refl n)]
    have htail_last : tailSq n = c (Fin.last n) ^ 2 := by
      simp only [tailSq]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp
      · intro i _ hi
        have hlt : ¬ n ≤ i.val := by
          have : i.val ≠ n := fun h => hi (Fin.ext h)
          omega
        simp [hlt]
      · simp
    rw [htail_last, Real.sqrt_sq (hc (Fin.last n))]
    rfl

/-! ### Modified-LCU Transduction Circuit (Fig. 2 & Eq. 6) -/

/-- Embedding of the `n`-qubit Data register into the `(n + (n + 1) + 1)`-qubit Modified-LCU
register `[Data (n) | Control (n + 1) | Flag (1)]`. -/
def modDataEmb (n : ℕ) : Fin n ↪ Fin (n + (n + 1) + 1) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem val_modDataEmb (n : ℕ) (i : Fin n) : (modDataEmb n i).val = i.val := by rfl

/-- Embedding of the `(n + 1)`-qubit Control register into `[Data (n) | Control (n + 1) | Flag]`. -/
def modCtrlEmb (n : ℕ) : Fin (n + 1) ↪ Fin (n + (n + 1) + 1) :=
  ⟨fun r => ⟨n + r.val, by omega⟩, fun i j h => Fin.ext (by
    have h' : n + i.val = n + j.val := by simpa using congrArg Fin.val h
    omega)⟩

@[simp] theorem val_modCtrlEmb (n : ℕ) (r : Fin (n + 1)) :
    (modCtrlEmb n r).val = n + r.val := by rfl

/-- The Flag qubit index `2n + 1` in `[Data (n) | Control (n + 1) | Flag (1)]`. -/
def modFlagWire (n : ℕ) : Fin (n + (n + 1) + 1) :=
  ⟨n + (n + 1), by omega⟩

@[simp] theorem val_modFlagWire (n : ℕ) : (modFlagWire n).val = n + (n + 1) := by rfl

/-- Equivalence decomposing a bitstring on `n + (n + 1) + 1` qubits into `(Data, Control, Flag)`. -/
def modRegEquiv (n : ℕ) :
    (Fin (n + (n + 1) + 1) → Bool) ≃ (Fin n → Bool) × (Fin (n + 1) → Bool) × Bool where
  toFun z := (fun i => z (modDataEmb n i), fun r => z (modCtrlEmb n r), z (modFlagWire n))
  invFun t q :=
    if h1 : q.val < n then t.1 ⟨q.val, h1⟩
    else if h2 : q.val < n + (n + 1) then t.2.1 ⟨q.val - n, by omega⟩
    else t.2.2
  left_inv z := by
    funext q
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1; apply Fin.ext; simp; omega
    · congr 1; apply Fin.ext; simp; omega
  right_inv t := by
    rcases t with ⟨d, c, f⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [val_modDataEmb, i.isLt, ↓reduceDIte, Fin.eta]
    · funext r
      have h1 : ¬ (n + r.val < n) := by omega
      have h2 : n + r.val < n + (n + 1) := by omega
      simp only [val_modCtrlEmb, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    · have h1 : ¬ (n + (n + 1) < n) := by omega
      have h2 : ¬ (n + (n + 1) < n + (n + 1)) := by omega
      simp only [val_modFlagWire, h1, h2, ↓reduceDIte]

/-- The `n`-Toffoli select circuit of Modified-LCU (Fig. 2): for each `i : Fin n`, a single
Toffoli gate controlled on `(Data_i, Control_i)` targeting `Flag`. -/
noncomputable def modSelectCircuit (n : ℕ) : Circuit (n + (n + 1) + 1) :=
  (List.finRange n).map fun i =>
    toffoliPlaced (modDataEmb n i) (modCtrlEmb n ⟨i.val, by omega⟩) (modFlagWire n)
      (by intro h; have h' := congrArg Fin.val h; simp only [val_modDataEmb, val_modCtrlEmb] at h'
          omega)
      (by intro h; have h' := congrArg Fin.val h; simp only [val_modDataEmb, val_modFlagWire] at h'
          omega)
      (by intro h; have h' := congrArg Fin.val h; simp only [val_modCtrlEmb, val_modFlagWire] at h'
          omega)

private theorem eval_modSelect_list (n : ℕ) (l : List (Fin n)) (z : Fin (n + (n + 1) + 1) → Bool) :
    Circuit.eval (l.map fun i =>
      toffoliPlaced (modDataEmb n i) (modCtrlEmb n ⟨i.val, by omega⟩) (modFlagWire n)
        (by intro h; have h' := congrArg Fin.val h; simp only [val_modDataEmb, val_modCtrlEmb] at h'
            omega)
        (by intro h; have h' := congrArg Fin.val h
            simp only [val_modDataEmb, val_modFlagWire] at h'; omega)
        (by intro h; have h' := congrArg Fin.val h
            simp only [val_modCtrlEmb, val_modFlagWire] at h'; omega))
      (ket z) =
      ket (Function.update z (modFlagWire n)
        (l.foldl (fun acc i =>
          xor acc (z (modDataEmb n i) && z (modCtrlEmb n ⟨i.val, by omega⟩)))
          (z (modFlagWire n)))) := by
  induction l generalizing z with
  | nil => simp [Function.update_eq_self]
  | cons a t ih =>
    simp only [List.map_cons, Circuit.eval_cons, eval_toffoliPlaced_ket, ih,
      Function.update_idem, Function.update_self, List.foldl_cons]
    congr 1
    congr 1
    have hdata : ∀ (v : Bool) (i : Fin n),
        Function.update z (modFlagWire n) v (modDataEmb n i) = z (modDataEmb n i) := by
      intro v i
      have hne : modDataEmb n i ≠ modFlagWire n := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact Function.update_of_ne hne v z
    have hctrl : ∀ (v : Bool) (i : Fin n),
        Function.update z (modFlagWire n) v (modCtrlEmb n ⟨i.val, by omega⟩) =
          z (modCtrlEmb n ⟨i.val, by omega⟩) := by
      intro v i
      have hne : modCtrlEmb n ⟨i.val, by omega⟩ ≠ modFlagWire n := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact Function.update_of_ne hne v z
    simp_rw [hdata, hctrl]

private theorem foldl_xor_single {α : Type*} (l : List α) (hl : l.Nodup) (f : α → Bool)
    (b : Bool) (a : α) (ha : a ∈ l) (hzero : ∀ x ∈ l, x ≠ a → f x = false) :
    l.foldl (fun acc x => xor acc (f x)) b = xor b (f a) := by
  induction l generalizing b with
  | nil => simp at ha
  | cons h t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    by_cases hha : h = a
    · subst hha
      have ht0 : ∀ x ∈ t, f x = false := fun x hx =>
        hzero x (List.mem_cons_of_mem h hx) (fun hxh => hl.1 (hxh ▸ hx))
      have hfold0 : ∀ (s : List α) (init : Bool), (∀ x ∈ s, f x = false) →
          s.foldl (fun acc x => xor acc (f x)) init = init := by
        intro s init hs
        induction s generalizing init with
        | nil => rfl
        | cons u v ihs =>
          simp only [List.foldl_cons, hs u List.mem_cons_self, Bool.xor_false]
          exact ihs init fun x hx => hs x (List.mem_cons_of_mem u hx)
      exact hfold0 t (xor b (f h)) ht0
    · have hf0 : f h = false := hzero h List.mem_cons_self hha
      have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hha)
      rw [hf0, Bool.xor_false]
      exact ih hl.2 b hat fun x hx => hzero x (List.mem_cons_of_mem h hx)

private theorem foldl_xor_all_false {α : Type*} (l : List α) (f : α → Bool) (b : Bool)
    (hzero : ∀ x ∈ l, f x = false) :
    l.foldl (fun acc x => xor acc (f x)) b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons h t ih =>
    simp only [List.foldl_cons, hzero h List.mem_cons_self, Bool.xor_false]
    exact ih b fun x hx => hzero x (List.mem_cons_of_mem h hx)

/-- Action of `modSelectCircuit n` on one-hot control states `|d, e_k, false⟩`:
for `k < n`, flips Flag to `d k`; for `k = n` (the unused `|1⟩` term), leaves Flag `false`. -/
theorem eval_modSelectCircuit_oneHot (n : ℕ) (d : Fin n → Bool) (k : Fin (n + 1)) :
    Circuit.eval (modSelectCircuit n)
      (ket ((modRegEquiv n).symm (d, oneHotBits n k, false))) =
      ket ((modRegEquiv n).symm
        (d, oneHotBits n k, if h : k.val < n then d ⟨k.val, h⟩ else false)) := by
  unfold modSelectCircuit
  rw [eval_modSelect_list]
  have hreg := (modRegEquiv n).apply_symm_apply (d, oneHotBits n k, false)
  have hrd : ∀ i : Fin n, (modRegEquiv n).symm (d, oneHotBits n k, false) (modDataEmb n i) = d i :=
    fun i => congrFun (congrArg Prod.fst hreg) i
  have hrc : ∀ r : Fin (n + 1),
      (modRegEquiv n).symm (d, oneHotBits n k, false) (modCtrlEmb n r) = oneHotBits n k r :=
    fun r => congrFun (congrArg (fun t => t.2.1) hreg) r
  have hrf : (modRegEquiv n).symm (d, oneHotBits n k, false) (modFlagWire n) = false :=
    congrArg (fun t => t.2.2) hreg
  simp_rw [hrd, hrc, hrf]
  congr 1
  apply (modRegEquiv n).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    have hne : modDataEmb n i ≠ modFlagWire n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    change Function.update ((modRegEquiv n).symm (d, oneHotBits n k, false)) (modFlagWire n) _
        (modDataEmb n i) = d i
    rw [Function.update_of_ne hne, hrd i]
  · funext r
    have hne : modCtrlEmb n r ≠ modFlagWire n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    change Function.update ((modRegEquiv n).symm (d, oneHotBits n k, false)) (modFlagWire n) _
        (modCtrlEmb n r) = oneHotBits n k r
    rw [Function.update_of_ne hne, hrc r]
  · simp only [modRegEquiv, Equiv.coe_fn_mk, Function.update_self]
    by_cases hk : k.val < n
    · simp only [hk, ↓reduceDIte]
      have hfold := foldl_xor_single (List.finRange n) (List.nodup_finRange n)
        (fun i : Fin n => d i && oneHotBits n k ⟨i.val, by omega⟩) false ⟨k.val, hk⟩
        (List.mem_finRange _) (by
          intro i _ hi
          have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ k := fun h =>
            hi (Fin.ext (by simpa using congrArg Fin.val h))
          simp [oneHotBits, hne])
      rw [hfold]
      simp [oneHotBits]
    · simp only [hk, ↓reduceDIte]
      exact foldl_xor_all_false (List.finRange n)
        (fun i : Fin n => d i && oneHotBits n k ⟨i.val, by omega⟩) false (by
          intro i _
          have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [oneHotBits, hne])

/-- The Modified-LCU transduction circuit `A_mod† · Select_mod · A_mod` on `n + (n + 1) + 1`
qubits (Fig. 2). -/
noncomputable def modTransduceCircuit (n : ℕ) : Circuit (n + (n + 1) + 1) :=
  Circuit.mapWires (modCtrlEmb n) (modPrepareCircuit n) ++
    modSelectCircuit n ++
    circuitAdj (Circuit.mapWires (modCtrlEmb n) (modPrepareCircuit n))

/-- The elementary-gate Modified-LCU transduction circuit using `modPrepareCircuitDecomp`
(`n` Toffoli gates, `4n` CNOT gates, `n + 2` additional qubits). -/
noncomputable def modTransduceCircuitDecomp (n : ℕ) : Circuit (n + (n + 1) + 1) :=
  Circuit.mapWires (modCtrlEmb n) (modPrepareCircuitDecomp n) ++
    modSelectCircuit n ++
    circuitAdj (Circuit.mapWires (modCtrlEmb n) (modPrepareCircuitDecomp n))

/-- `modTransduceCircuitDecomp n` implements the exact same unitary matrix as
`modTransduceCircuit n`. -/
theorem matrix_modTransduceCircuitDecomp (n : ℕ) :
    Circuit.matrix (modTransduceCircuitDecomp n) = Circuit.matrix (modTransduceCircuit n) := by
  unfold modTransduceCircuitDecomp modTransduceCircuit
  simp only [Circuit.matrix_append, matrix_circuitAdj]
  have hA : Circuit.matrix (Circuit.mapWires (modCtrlEmb n) (modPrepareCircuitDecomp n)) =
      Circuit.matrix (Circuit.mapWires (modCtrlEmb n) (modPrepareCircuit n)) := by
    apply Subtype.ext
    ext y x
    rw [Circuit.matrix_mapWires, Circuit.matrix_mapWires, matrix_modPrepareCircuitDecomp]
  rw [hA]

/-- `modPrepareCircuitDecomp n` uses `0` Toffoli gates and `2n` CNOT gates (`1` CNOT per `CH`
plus `1` CNOT per step). -/
theorem gateCounts_modPrepareCircuitDecomp (n : ℕ) :
    toffoliCount (modPrepareCircuitDecomp n) = 0 ∧
    cnotCount (modPrepareCircuitDecomp n) = 2 * n := by
  unfold modPrepareCircuitDecomp
  have hcons : ∀ (g : PlacedGate (n + 1)) (C : Circuit (n + 1)), g :: C = [g] ++ C :=
    fun _ _ => rfl
  have hstepT : ∀ k : Fin n, toffoliCount (modPrepareStepDecomp n k) = 0 := fun k => by
    unfold modPrepareStepDecomp; simp
  have hstepC : ∀ k : Fin n, cnotCount (modPrepareStepDecomp n k) = 2 := fun k => by
    unfold modPrepareStepDecomp; simp
  have hflatT : ∀ l : List (Fin n), toffoliCount (l.flatMap (modPrepareStepDecomp n)) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => rw [List.flatMap_cons, toffoliCount_append, hstepT a, ih]
  have hflatC : ∀ l : List (Fin n),
      cnotCount (l.flatMap (modPrepareStepDecomp n)) = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, cnotCount_append, hstepC a, ih, List.length_cons]
      omega
  rw [hcons]
  exact ⟨by rw [toffoliCount_append, toffoliCount_notPlaced, zero_add, hflatT],
    by rw [cnotCount_append, cnotCount_notPlaced, zero_add, hflatC, List.length_finRange]⟩

/-- `modSelectCircuit n` uses `n` Toffoli gates and `0` CNOT gates. -/
theorem gateCounts_modSelectCircuit (n : ℕ) :
    toffoliCount (modSelectCircuit n) = n ∧
    cnotCount (modSelectCircuit n) = 0 := by
  unfold modSelectCircuit
  have h : ∀ l : List (Fin n),
      toffoliCount (l.map fun i =>
        toffoliPlaced (modDataEmb n i) (modCtrlEmb n ⟨i.val, by omega⟩) (modFlagWire n)
          (by intro h; have h' := congrArg Fin.val h
              simp only [val_modDataEmb, val_modCtrlEmb] at h'; omega)
          (by intro h; have h' := congrArg Fin.val h
              simp only [val_modDataEmb, val_modFlagWire] at h'; omega)
          (by intro h; have h' := congrArg Fin.val h
              simp only [val_modCtrlEmb, val_modFlagWire] at h'; omega)) = l.length ∧
      cnotCount (l.map fun i =>
        toffoliPlaced (modDataEmb n i) (modCtrlEmb n ⟨i.val, by omega⟩) (modFlagWire n)
          (by intro h; have h' := congrArg Fin.val h
              simp only [val_modDataEmb, val_modCtrlEmb] at h'; omega)
          (by intro h; have h' := congrArg Fin.val h
              simp only [val_modDataEmb, val_modFlagWire] at h'; omega)
          (by intro h; have h' := congrArg Fin.val h
              simp only [val_modCtrlEmb, val_modFlagWire] at h'; omega)) = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.length_cons]
      have hcons : ∀ (g : PlacedGate (n + (n + 1) + 1)) (C : Circuit (n + (n + 1) + 1)),
          g :: C = [g] ++ C := fun _ _ => rfl
      rw [hcons]
      constructor
      · rw [toffoliCount_append, toffoliCount_toffoliPlaced, ih.1]; omega
      · rw [cnotCount_append, cnotCount_toffoliPlaced, ih.2]
  simpa using h (List.finRange n)

/-- `modTransduceCircuitDecomp n` uses exactly `n` Toffoli gates and `4n` CNOT gates. -/
theorem gateCounts_modTransduceCircuitDecomp (n : ℕ) :
    toffoliCount (modTransduceCircuitDecomp n) = n ∧
    cnotCount (modTransduceCircuitDecomp n) = 4 * n := by
  unfold modTransduceCircuitDecomp
  simp only [toffoliCount_append, cnotCount_append, toffoliCount_circuitAdj, cnotCount_circuitAdj,
    toffoliCount_mapWires, cnotCount_mapWires, (gateCounts_modPrepareCircuitDecomp n).1,
    (gateCounts_modPrepareCircuitDecomp n).2, (gateCounts_modSelectCircuit n).1,
    (gateCounts_modSelectCircuit n).2]
  omega

/-- Exact `(Control = 0^{n+1}, Flag = 1)` amplitude of `modTransduceCircuit n` on
`|d, 0^{n+1}, 0⟩`: equals `binaryValue d` when `d' = d` and `0` otherwise (no `1 / a` factor). -/
theorem eval_modTransduceCircuit_flag_apply (n : ℕ) (d d' : Fin n → Bool) :
    (Circuit.eval (modTransduceCircuit n)
      (ket ((modRegEquiv n).symm (d, fun _ => false, false)))).ofLp
      ((modRegEquiv n).symm (d', fun _ => false, true)) =
      if d' = d then (binaryValue d : ℂ) else 0 := by
  let A := Circuit.mapWires (modCtrlEmb n) (modPrepareCircuit n)
  let x₀ := (modRegEquiv n).symm (d, fun _ => false, false)
  let y₁ := (modRegEquiv n).symm (d', fun _ => false, true)
  have hA_run : ∀ (data : Fin n → Bool) (flag : Bool),
      Circuit.eval A (ket ((modRegEquiv n).symm (data, fun _ => false, flag))) =
        (∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
          ket ((modRegEquiv n).symm (data, oneHotBits n ⟨i.val, by omega⟩, flag))) +
        ((Real.sqrt ((2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) •
          ket ((modRegEquiv n).symm (data, oneHotBits n (Fin.last n), flag)) := by
    intro data flag
    ext z
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    have hcomp_in : (modRegEquiv n).symm (data, fun _ => false, flag) ∘ modCtrlEmb n =
        fun _ => false := by
      funext r
      exact congrArg (fun t => t.2.1 r)
        ((modRegEquiv n).apply_symm_apply (data, fun _ => false, flag))
    have hagree : AgreeOff (modCtrlEmb n) z
        ((modRegEquiv n).symm (data, fun _ => false, flag)) ↔
        (modRegEquiv n z).1 = data ∧ (modRegEquiv n z).2.2 = flag := by
      constructor
      · intro hag
        constructor
        · funext i
          have hni : ∀ r : Fin (n + 1), modCtrlEmb n r ≠ modDataEmb n i := by
            intro r hr; have := congrArg Fin.val hr; simp at this; omega
          exact (hag (modDataEmb n i) hni).trans
            (congrArg (fun t => t.1 i)
              ((modRegEquiv n).apply_symm_apply (data, fun _ => false, flag)))
        · have hnf : ∀ r : Fin (n + 1), modCtrlEmb n r ≠ modFlagWire n := by
            intro r hr; have := congrArg Fin.val hr; simp at this; omega
          exact (hag (modFlagWire n) hnf).trans
            (congrArg (fun t => t.2.2)
              ((modRegEquiv n).apply_symm_apply (data, fun _ => false, flag)))
      · rintro ⟨hd, hf⟩ q hq
        have hq' := congrFun ((modRegEquiv n).symm_apply_apply z).symm q
        rw [hq']
        have hreg : modRegEquiv n z = (data, (modRegEquiv n z).2.1, flag) :=
          Prod.ext hd (Prod.ext rfl hf)
        rw [hreg]
        simp only [modRegEquiv, Equiv.coe_fn_symm_mk]
        split_ifs with h1 h2
        · rfl
        · exfalso
          exact hq ⟨q.val - n, by omega⟩ (by apply Fin.ext; simp; omega)
        · rfl
    rw [if_congr hagree rfl rfl]
    by_cases hcond : (modRegEquiv n z).1 = data ∧ (modRegEquiv n z).2.2 = flag
    · simp only [hcond, and_self, ↓reduceIte, hcomp_in]
      have hmat : (Circuit.matrix (modPrepareCircuit n) :
            Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)
          (z ∘ modCtrlEmb n) (fun _ => false) =
          (modPrepareState n).ofLp (z ∘ modCtrlEmb n) := by
        rw [← Circuit.eval_ket_apply]
        exact congrArg (fun v : Qubits (n + 1) => v.ofLp (z ∘ modCtrlEmb n))
          (run_modPrepareCircuit n)
      rw [hmat]
      unfold modPrepareState
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        ket_apply]
      have hsum_eq : (∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) *
            if z ∘ modCtrlEmb n = oneHotBits n ⟨i.val, by omega⟩ then (1 : ℂ) else 0) =
          ∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) *
            if z = (modRegEquiv n).symm (data, oneHotBits n ⟨i.val, by omega⟩, flag)
            then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : (z ∘ modCtrlEmb n = oneHotBits n ⟨i.val, by omega⟩) ↔
            (z = (modRegEquiv n).symm (data, oneHotBits n ⟨i.val, by omega⟩, flag)) := by
          rw [Equiv.eq_symm_apply]
          constructor
          · intro h; exact Prod.ext hcond.1 (Prod.ext h hcond.2)
          · intro h; exact congrArg (fun t => t.2.1) h
        rw [if_congr hiff rfl rfl]
      have hlast_iff : (z ∘ modCtrlEmb n = oneHotBits n (Fin.last n)) ↔
          (z = (modRegEquiv n).symm (data, oneHotBits n (Fin.last n), flag)) := by
        rw [Equiv.eq_symm_apply]
        constructor
        · intro h; exact Prod.ext hcond.1 (Prod.ext h hcond.2)
        · intro h; exact congrArg (fun t => t.2.1) h
      rw [hsum_eq, if_congr hlast_iff rfl rfl]
    · simp only [hcond, ↓reduceIte, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, ket_apply]
      have hne_all : ∀ c : Fin (n + 1) → Bool, z ≠ (modRegEquiv n).symm (data, c, flag) := by
        intro c heq
        apply hcond
        have h2 := (modRegEquiv n).apply_symm_apply (data, c, flag)
        rw [← heq] at h2
        exact ⟨congrArg Prod.fst h2, congrArg (fun t => t.2.2) h2⟩
      simp [hne_all]
  have hinner : (Circuit.eval (modTransduceCircuit n) (ket x₀)).ofLp y₁ =
      inner ℂ (Circuit.eval A (ket y₁))
        (Circuit.eval (modSelectCircuit n) (Circuit.eval A (ket x₀))) := by
    unfold modTransduceCircuit
    rw [Circuit.eval_append, Circuit.eval_append]
    set v := Circuit.eval (modSelectCircuit n) (Circuit.eval A (ket x₀))
    have h1 : (Circuit.eval (circuitAdj A) v).ofLp y₁ =
        inner ℂ (ket y₁) (Circuit.eval (circuitAdj A) v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single y₁]
      · simp [ket_apply]
      · intro z _ hz; simp [ket_apply, hz]
      · simp
    rw [h1]
    have h2 : Circuit.eval (circuitAdj A) v = (Circuit.eval A).symm v := by
      apply (Circuit.eval A).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      change unitaryEquiv (Circuit.matrix A) (unitaryEquiv (Circuit.matrix (circuitAdj A)) v) = v
      rw [← unitaryEquiv_mul, matrix_circuitAdj]
      have hmul1 : Circuit.matrix A * star (Circuit.matrix A) = 1 :=
        Subtype.ext (Matrix.mem_unitaryGroup_iff.mp (Circuit.matrix A).2)
      rw [hmul1]
      exact unitaryEquiv_one v
    rw [h2, ← (Circuit.eval A).inner_map_map (ket y₁) ((Circuit.eval A).symm v),
      LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, hA_run d false, hA_run d' true, map_add, map_sum, map_smul]
  have hsel_sum : (∑ i : Fin n,
      Circuit.eval (modSelectCircuit n)
        (((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
          ket ((modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, false)))) =
      ∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
        ket ((modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, eval_modSelectCircuit_oneHot]
    simp [i.isLt]
  have hsel_last : Circuit.eval (modSelectCircuit n)
      (ket ((modRegEquiv n).symm (d, oneHotBits n (Fin.last n), false))) =
      ket ((modRegEquiv n).symm (d, oneHotBits n (Fin.last n), false)) := by
    rw [eval_modSelectCircuit_oneHot]
    simp
  rw [hsel_sum, hsel_last]
  have hket_in : ∀ p q : Fin (n + (n + 1) + 1) → Bool,
      inner ℂ (ket p) (ket q) = if p = q then (1 : ℂ) else 0 := by
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single p]
    · simp [ket_apply]
    · intro z _ hz; simp [ket_apply, hz]
    · simp
  have horth_false : ∀ (ψ_t : Qubits (n + (n + 1) + 1)),
      (∀ z, ψ_t.ofLp z ≠ 0 → (modRegEquiv n z).2.2 = true) →
      inner ℂ ψ_t (ket ((modRegEquiv n).symm (d, oneHotBits n (Fin.last n), false))) = 0 := by
    intro ψ_t hψ
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z = (modRegEquiv n).symm (d, oneHotBits n (Fin.last n), false)
    · subst hz
      have h0 : ψ_t.ofLp ((modRegEquiv n).symm (d, oneHotBits n (Fin.last n), false)) = 0 := by
        by_contra hne
        have ht := hψ _ hne
        simp at ht
      simp [h0]
    · simp [ket_apply, hz]
  rw [inner_add_right, inner_smul_right]
  have hlast0 : inner ℂ ((∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
      ket ((modRegEquiv n).symm (d', oneHotBits n ⟨i.val, by omega⟩, true))) +
      ((Real.sqrt ((2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) •
      ket ((modRegEquiv n).symm (d', oneHotBits n (Fin.last n), true)))
      (ket ((modRegEquiv n).symm (d, oneHotBits n (Fin.last n), false))) = 0 := by
    apply horth_false
    intro z hne
    by_contra hf
    apply hne
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ket_apply]
    have h1 : ∀ c : Fin (n + 1) → Bool, z ≠ (modRegEquiv n).symm (d', c, true) := by
      intro c hz; apply hf; rw [hz]; simp
    simp [h1]
  rw [hlast0, mul_zero, add_zero, inner_add_left]
  have hcross0 : inner ℂ (((Real.sqrt ((2 : ℝ)⁻¹ ^ n) : ℝ) : ℂ) •
      ket ((modRegEquiv n).symm (d', oneHotBits n (Fin.last n), true)))
      (∑ i : Fin n, ((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
        ket ((modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i))) = 0 := by
    rw [inner_smul_left, inner_sum]
    have h0 : ∀ i : Fin n,
        inner ℂ (ket ((modRegEquiv n).symm (d', oneHotBits n (Fin.last n), true)))
          (((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
            ket ((modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i))) = 0 := by
      intro i
      rw [inner_smul_right, hket_in]
      have hne : (modRegEquiv n).symm (d', oneHotBits n (Fin.last n), true) ≠
          (modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i) := by
        intro h
        have h' := (modRegEquiv n).symm.injective h
        have hoh := oneHotBits_injective n (congrArg (fun t => t.2.1) h')
        have hv := congrArg Fin.val hoh
        simp at hv; omega
      simp [hne]
    simp_rw [h0]
    simp
  rw [hcross0, add_zero, inner_sum]
  simp_rw [sum_inner]
  have hterm : ∀ i : Fin n,
      (∑ j : Fin n,
        inner ℂ (((Real.sqrt (bitWeight j.val) : ℝ) : ℂ) •
            ket ((modRegEquiv n).symm (d', oneHotBits n ⟨j.val, by omega⟩, true)))
          (((Real.sqrt (bitWeight i.val) : ℝ) : ℂ) •
            ket ((modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i)))) =
      if d' = d ∧ d i = true then (bitWeight i.val : ℂ) else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hket_in]
      have hiff : ((modRegEquiv n).symm (d', oneHotBits n ⟨i.val, by omega⟩, true) =
          (modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i)) ↔
          (d' = d ∧ d i = true) := by
        rw [(modRegEquiv n).symm.injective.eq_iff]
        constructor
        · intro h
          exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2.symm⟩
        · rintro ⟨h1, h2⟩
          exact Prod.ext h1 (Prod.ext rfl h2.symm)
      rw [if_congr hiff rfl rfl]
      split_ifs
      · rw [mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (bitWeight_pos _))]
      · simp
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, hket_in]
      have hne : (modRegEquiv n).symm (d', oneHotBits n ⟨j.val, by omega⟩, true) ≠
          (modRegEquiv n).symm (d, oneHotBits n ⟨i.val, by omega⟩, d i) := by
        intro h
        have h' := (modRegEquiv n).symm.injective h
        have hoh := oneHotBits_injective n (congrArg (fun t => t.2.1) h')
        exact hji (Fin.ext (by simpa using congrArg Fin.val hoh))
      simp [hne]
    · simp
  simp_rw [hterm]
  by_cases hdd : d' = d
  · simp only [hdd, true_and, ↓reduceIte, binaryValue_eq_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases d i <;> simp
  · simp [hdd]

/-! ### Full Modified-LCU State Evolution (Section 3, Eq. 6) -/

/-- The Modified-LCU full unitary on `Fin d × (Fin (n + (n + 1) + 1) → Bool)`. -/
noncomputable def modFullUnitary (d n : ℕ) :
    unitaryGroup (Fin d × (Fin (n + (n + 1) + 1) → Bool)) ℂ :=
  ⟨(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Circuit.matrix (modTransduceCircuit n) : Matrix _ _ ℂ),
    kronecker_mem_unitary (one_mem _) (Circuit.matrix (modTransduceCircuit n)).2⟩

/-- Input state to the Modified-LCU circuit in Eq. (6):
`(1 / √d) ∑_{j=0}^{d-1} |j⟩ |x_j⟩ |0^{n+1}⟩ |0⟩`. -/
noncomputable def modInputState {d n : ℕ} (x : Fin d → Fin n → Bool) :
    EuclideanSpace ℂ (Fin d × (Fin (n + (n + 1) + 1) → Bool)) :=
  (((Real.sqrt d)⁻¹ : ℝ) : ℂ) •
    ∑ j : Fin d, ket (j, (modRegEquiv n).symm (x j, fun _ => false, false))

/-- The ideal good-branch component of Eq. (6):
`(‖x‖₂ / √d) ∑_{j=0}^{d-1} (x_j / ‖x‖₂) |j⟩ |x_j⟩ |0^{n+1}⟩ |1⟩`. -/
noncomputable def modGoodComponent {d n : ℕ} (x : Fin d → Fin n → Bool) :
    EuclideanSpace ℂ (Fin d × (Fin (n + (n + 1) + 1) → Bool)) :=
  (((ampNorm x / Real.sqrt d : ℝ) : ℂ)) •
    ∑ j : Fin d,
      ((binaryValue (x j) / ampNorm x : ℝ) : ℂ) •
        ket (j, (modRegEquiv n).symm (x j, fun _ => false, true))

/-- The success-outcome basis set `{ (j, z) | Control(z) = 0^{n+1} ∧ Flag(z) = 1 }` for Eq. (6). -/
def modGoodSet (d n : ℕ) : Finset (Fin d × (Fin (n + (n + 1) + 1) → Bool)) :=
  Finset.univ.filter fun p =>
    (modRegEquiv n p.2).2.1 = (fun _ => false) ∧ (modRegEquiv n p.2).2.2 = true

/-- Normalization of `modInputState x` when `0 < d`. -/
theorem norm_modInputState {d n : ℕ} (hd : 0 < d) (x : Fin d → Fin n → Bool) :
    ‖modInputState x‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖modInputState x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [modInputState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      ket_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin d, ∑ z : Fin (n + (n + 1) + 1) → Bool,
        ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          ∑ j' : Fin d,
            if (j, z) = (j', (modRegEquiv n).symm (x j', fun _ => false, false))
            then (1 : ℂ) else 0‖ ^ 2 = (d : ℝ)⁻¹ := by
      intro j
      rw [Finset.sum_eq_single ((modRegEquiv n).symm (x j, fun _ => false, false))]
      · have h1 : (∑ j' : Fin d,
            if (j, (modRegEquiv n).symm (x j, fun _ => false, false)) =
                (j', (modRegEquiv n).symm (x j', fun _ => false, false))
            then (1 : ℂ) else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · simp
        rw [h1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (le_of_lt hd_pos)]
      · intro z _ hz
        have h0 : (∑ j' : Fin d,
            if (j, z) = (j', (modRegEquiv n).symm (x j', fun _ => false, false))
            then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          by_cases hjj : j = j'
          · subst hjj; simp [hz]
          · simp [hjj]
        rw [h0, mul_zero, norm_zero, zero_pow (by norm_num)]
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hd_pos)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Coordinate projection of the Modified-LCU output onto `Control = 0^{n+1}, Flag = 1`. -/
theorem modFullUnitary_apply_good {d n : ℕ} (x : Fin d → Fin n → Bool)
    (j : Fin d) (d' : Fin n → Bool) :
    (unitaryEquiv (modFullUnitary d n) (modInputState x)).ofLp
      (j, (modRegEquiv n).symm (d', fun _ => false, true)) =
      if d' = x j then ((binaryValue (x j) / Real.sqrt d : ℝ) : ℂ) else 0 := by
  unfold modInputState
  rw [map_smul, map_sum]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  have hact : ∀ j' : Fin d,
      (unitaryEquiv (modFullUnitary d n)
        (ket (j', (modRegEquiv n).symm (x j', fun _ => false, false)))).ofLp
        (j, (modRegEquiv n).symm (d', fun _ => false, true)) =
      if j = j' then
        (Circuit.eval (modTransduceCircuit n)
          (ket ((modRegEquiv n).symm (x j', fun _ => false, false)))).ofLp
          ((modRegEquiv n).symm (d', fun _ => false, true))
      else 0 := by
    intro j'
    rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single ((modRegEquiv n).symm (x j', fun _ => false, false))]
      · simp only [modFullUnitary, kroneckerMap_apply, Matrix.one_apply, ket_apply, ↓reduceIte,
          mul_one, Circuit.eval_ket_apply]
        split_ifs <;> simp
      · intro z _ hz; simp [ket_apply, hz]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [ket_apply, hk]
    · simp
  simp_rw [hact]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, eval_modTransduceCircuit_flag_apply]
    split_ifs
    · rw [← Complex.ofReal_mul]
      congr 1
      ring
    · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · simp

/-- **Eq. (6) of `arXiv:2105.06230`** (Modified-LCU state evolution):
for any nonzero amplitude vector `x`, the Modified-LCU circuit transforms `modInputState x`
into `modGoodComponent x + ω_perp`, where `ω_perp` vanishes on `Control = 0^{n+1}, Flag = 1`
(hence is orthogonal to every state in `modGoodSet d n`). -/
theorem modLCU_state_evolution {d n : ℕ} (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    ∃ ω_perp : EuclideanSpace ℂ (Fin d × (Fin (n + (n + 1) + 1) → Bool)),
      goodProj (modGoodSet d n) ω_perp = 0 ∧
      (∀ ψ : EuclideanSpace ℂ (Fin d × (Fin (n + (n + 1) + 1) → Bool)),
        inner ℂ (goodProj (modGoodSet d n) ψ) ω_perp = 0) ∧
      unitaryEquiv (modFullUnitary d n) (modInputState x) =
        modGoodComponent x + ω_perp := by
  let out := unitaryEquiv (modFullUnitary d n) (modInputState x)
  have hproj : goodProj (modGoodSet d n) out = modGoodComponent x := by
    ext ⟨j, z⟩
    by_cases hmem : (j, z) ∈ modGoodSet d n
    · rw [goodProj_ofLp_mem hmem]
      have hmem' : (modRegEquiv n z).2.1 = (fun _ => false) ∧ (modRegEquiv n z).2.2 = true := by
        simpa [modGoodSet] using hmem
      have hz : z = (modRegEquiv n).symm ((modRegEquiv n z).1, fun _ => false, true) := by
        rw [Equiv.eq_symm_apply]
        exact Prod.ext rfl (Prod.ext hmem'.1 hmem'.2)
      rw [hz]
      change (unitaryEquiv (modFullUnitary d n) (modInputState x)).ofLp
        (j, (modRegEquiv n).symm ((modRegEquiv n z).1, fun _ => false, true)) = _
      rw [modFullUnitary_apply_good]
      unfold modGoodComponent
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Prod.mk.injEq, true_and, (modRegEquiv n).symm.injective.eq_iff, and_true]
        split_ifs
        · simp only [mul_one, ← Complex.ofReal_mul]
          congr 1
          field_simp [hx]
        · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · simp
    · rw [goodProj_ofLp_not_mem hmem]
      symm
      unfold modGoodComponent
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
      have h0 : (∑ j' : Fin d,
          ((binaryValue (x j') / ampNorm x : ℝ) : ℂ) *
            if (j, z) = (j', (modRegEquiv n).symm (x j', fun _ => false, true))
            then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne : (j, z) ≠ (j', (modRegEquiv n).symm (x j', fun _ => false, true)) := by
          intro h; apply hmem; rw [h]; simp [modGoodSet]
        simp [hne]
      rw [h0, mul_zero]
  refine ⟨out - modGoodComponent x, ?_, ?_, (add_sub_cancel _ _).symm⟩
  · have hgg : goodProj (modGoodSet d n) (modGoodComponent x) = modGoodComponent x := by
      rw [← hproj, goodProj_idem]
    rw [map_sub, hproj, hgg, sub_self]
  · intro ψ
    have heq : out - modGoodComponent x = badProj (modGoodSet d n) out := by
      rw [← hproj]
      exact (eq_sub_iff_add_eq'.mpr (goodProj_add_badProj (modGoodSet d n) out)).symm
    rw [heq]
    exact inner_goodProj_badProj (modGoodSet d n) ψ out

/-- **Success probability of Modified-LCU (Section 3, Eq. 6)**:
measuring `(Control, Flag) = (0^{n+1}, 1)` succeeds with probability `(‖x‖₂ / √d)²`. -/
theorem modLCU_success_prob {d n : ℕ} (x : Fin d → Fin n → Bool) :
    measureProb (unitaryEquiv (modFullUnitary d n) (modInputState x)) (modGoodSet d n) =
      (ampNorm x / Real.sqrt d) ^ 2 := by
  unfold measureProb
  have hsum : (∑ p ∈ modGoodSet d n,
      ‖(unitaryEquiv (modFullUnitary d n) (modInputState x)).ofLp p‖ ^ 2) =
      ∑ j : Fin d, ∑ d' : Fin n → Bool,
        ‖(unitaryEquiv (modFullUnitary d n) (modInputState x)).ofLp
          (j, (modRegEquiv n).symm (d', fun _ => false, true))‖ ^ 2 := by
    let e : (Fin d × (Fin n → Bool)) ↪ Fin d × (Fin (n + (n + 1) + 1) → Bool) :=
      ⟨fun p => (p.1, (modRegEquiv n).symm (p.2, fun _ => false, true)), by
        intro a b hab
        dsimp only at hab
        have h1 : a.1 = b.1 := (Prod.mk.inj hab).1
        have h2 := (modRegEquiv n).symm.injective (Prod.mk.inj hab).2
        exact Prod.ext h1 (congrArg Prod.fst h2)⟩
    have hmap : Finset.univ.map e = modGoodSet d n := by
      ext ⟨j, z⟩
      simp only [Finset.mem_map, Finset.mem_univ, true_and, modGoodSet, Finset.mem_filter, e]
      constructor
      · rintro ⟨⟨j', d'⟩, h⟩
        have hz : z = (modRegEquiv n).symm (d', fun _ => false, true) :=
          (congrArg Prod.snd h).symm
        rw [hz]; simp
      · rintro ⟨hc, hf⟩
        refine ⟨(j, (modRegEquiv n z).1), Prod.ext rfl ?_⟩
        change (modRegEquiv n).symm ((modRegEquiv n z).1, fun _ => false, true) = z
        rw [Equiv.symm_apply_eq]
        exact Prod.ext rfl (Prod.ext hc.symm hf.symm)
    rw [← hmap, Finset.sum_map, Fintype.sum_prod_type]
    rfl
  rw [hsum]
  simp_rw [modFullUnitary_apply_good]
  have hinner : ∀ j : Fin d,
      (∑ d' : Fin n → Bool,
        ‖if d' = x j then ((binaryValue (x j) / Real.sqrt d : ℝ) : ℂ) else 0‖ ^ 2) =
      (binaryValue (x j) / Real.sqrt d) ^ 2 := by
    intro j
    rw [Finset.sum_eq_single (x j)]
    · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro d' _ hd'; simp [hd']
    · simp
  simp_rw [hinner, div_pow, ← Finset.sum_div, ← ampNorm_sq]

/-- **Post-measurement Data reset for Modified-LCU (Section 3)**: projecting onto
`(Control = 0^{n+1}, Flag = 1)`, normalizing, and re-applying `dataOracle x` produces the exact
product state `|target⟩ ⊗ |0^n⟩`. -/
theorem modLCU_postMeasure_uncompute {d n : ℕ} (hd : 0 < d) (x : Fin d → Fin n → Bool)
    (hx : ampNorm x ≠ 0) :
    let out := unitaryEquiv (modFullUnitary d n) (modInputState x)
    let cond : EuclideanSpace ℂ (Fin d × (Fin n → Bool)) :=
      WithLp.toLp 2 fun p =>
        out.ofLp (p.1, (modRegEquiv n).symm (p.2, fun _ => false, true))
    unitaryEquiv (dataOracle x) (((‖cond‖⁻¹ : ℝ) : ℂ) • cond) =
      prodState (targetState x) (ket (fun _ : Fin n => false)) := by
  intro out cond
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hx_pos : 0 < ampNorm x := lt_of_le_of_ne (ampNorm_nonneg x) (Ne.symm hx)
  have hcond_eq : cond =
      ∑ j : Fin d, ((binaryValue (x j) / Real.sqrt d : ℝ) : ℂ) • ket (j, x j) := by
    ext ⟨j, y⟩
    simp only [cond, out, modFullUnitary_apply_good, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Prod.mk.injEq, true_and]
      split_ifs <;> simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · simp
  have hnorm : ‖cond‖ = ampNorm x / Real.sqrt d := by
    have hsq : ‖cond‖ ^ 2 = (ampNorm x / Real.sqrt d) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [show ∀ j y, cond.ofLp (j, y) =
          if y = x j then ((binaryValue (x j) / Real.sqrt d : ℝ) : ℂ) else 0
          from fun j y => modFullUnitary_apply_good x j y]
      have hinner : ∀ j : Fin d, (∑ y : Fin n → Bool,
          ‖if y = x j then ((binaryValue (x j) / Real.sqrt d : ℝ) : ℂ) else 0‖ ^ 2) =
          (binaryValue (x j) / Real.sqrt d) ^ 2 := by
        intro j
        rw [Finset.sum_eq_single (x j)]
        · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · intro y _ hy; simp [hy]
        · simp
      simp_rw [hinner, div_pow, ← Finset.sum_div, ← ampNorm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [map_smul, hnorm, hcond_eq, dataOracle_uncompute_sum, ← prodState_smul_left]
  congr 1
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, targetState_apply, ← Complex.ofReal_mul]
  congr 1
  have hden : Real.sqrt d ≠ 0 := by positivity
  field_simp [hx, hden]

/-- **Amplitude amplification for Modified-LCU (Section 3)**:
with `r = ⌊π / (4 * arcsin(‖x‖₂ / √d))⌋₊` rounds, `r ≤ π √d / (4 ‖x‖₂)` (`O(√d / ‖x‖₂)` rounds)
and the amplified success probability is at least `1 - (‖x‖₂ / √d)²`. -/
theorem modLCU_ampAmp {d n : ℕ} (hd : 0 < d) (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    let 𝒜 := unitaryEquiv (modFullUnitary d n)
    let ψ₀ := modInputState x
    let S := modGoodSet d n
    let p := (ampNorm x / Real.sqrt d) ^ 2
    let r := ⌊π / (4 * ampAmpAngle p)⌋₊
    (r : ℝ) ≤ π * Real.sqrt d / (4 * ampNorm x) ∧
    1 - p ≤ measureProb (((ampAmpIter 𝒜 ψ₀ (norm_modInputState hd x) S) ^ r) (𝒜 ψ₀)) S := by
  intro 𝒜 ψ₀ S p r
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hx_pos : 0 < ampNorm x := lt_of_le_of_ne (ampNorm_nonneg x) (Ne.symm hx)
  have hp_eq : measureProb (𝒜 ψ₀) S = p := modLCU_success_prob x
  have hp_pos : 0 < measureProb (𝒜 ψ₀) S := by
    rw [hp_eq]
    positivity
  have hopt := ampAmp_optimal_rounds 𝒜 ψ₀ (norm_modInputState hd x) S hp_pos
  rw [hp_eq] at hopt
  refine ⟨?_, hopt.2⟩
  have hsqrt : Real.sqrt p = ampNorm x / Real.sqrt d := Real.sqrt_sq (by positivity)
  have hr := hopt.1
  rw [hsqrt] at hr
  calc (r : ℝ) ≤ π / (4 * (ampNorm x / Real.sqrt d)) := hr
    _ = π * Real.sqrt d / (4 * ampNorm x) := by
      have hden : Real.sqrt d ≠ 0 := by positivity
      field_simp [hx, hden]

end Papers.arxiv_2105_06230
