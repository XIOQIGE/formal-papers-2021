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

public import Papers.arxiv_2104_11396.QuantumWalkCyclic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Szegedy Walk Circuits (Figures 6–7)

Formalizes Figures 6–7 in Section 7.3 (`qwalk.tex`, L264–372) of `arXiv:2104.11396v1` in
`namespace Papers.arxiv_2104_11396` under standard Lean axioms.

## Main declarations
- `kbAngle`, `kbStageGates`, `kbCircuitGates`, `kbCircuitUnitary`, `kbCircuit_unitary`,
  `kbCircuit_ket_zero`: Fig. 6 (`fig:Kb`) $K^{(b)}$ state-preparation circuit for $K_N$.
- `fig7ShiftDecGates`, `fig7ShiftIncGates`, `fig7KbInvGates`, `fig7KbGates`, `fig7UtGates`,
  `fig7DBlockGates`, `fig7UtAdjGates`, `fig7SwapGates`, `fig7WalkGates`,
  `fig7ShiftDec_eq_ctrlRightShift`, `fig7Walk_eq_neg_szegedyWalk`: Fig. 7 cyclic walk circuit.

## Source correspondence
- `qwalk.tex`: `\label{fig:Kb}`, L264–372.

## Formalization Notes
- Fig. 7 implements `-szegedyWalk` (via $D = I - 2|0^n\rangle\langle 0^n|$ on register 2) and
  follows Fig. 5's shift-circuit convention (`ctrlDecShiftCircuit` as $L$, `ctrlIncShiftCircuit`
  as $R$).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Figure 6 (`fig:Kb`): $K^{(b)}$ circuit for the loop-free complete graph -/

/-- Rotation angle $\theta_i = \arccos \sqrt{\frac{2^{n-i} - 1}{2^{n-i+1} - 1}}$ from Fig. 6
(`fig:Kb`). -/
noncomputable def kbAngle (n i : ℕ) : ℝ :=
  Real.arccos (Real.sqrt (((2 ^ (n - i) : ℝ) - 1) / ((2 ^ (n - i + 1) : ℝ) - 1)))
theorem kbAngle_def (n i : ℕ) : kbAngle n i = Real.arccos
    (Real.sqrt (((2 ^ (n - i) : ℝ) - 1) / ((2 ^ (n - i + 1) : ℝ) - 1))) := by rw [kbAngle]

private lemma kbAngle_cos_sin {n i : ℕ} (_hi : 1 ≤ i) (hin : i < n) :
    Real.cos (kbAngle n i) =
      Real.sqrt (((2 ^ (n - i) : ℝ) - 1) / ((2 ^ (n - i + 1) : ℝ) - 1)) ∧
    Real.sin (kbAngle n i) =
      Real.sqrt ((2 ^ (n - i) : ℝ) / ((2 ^ (n - i + 1) : ℝ) - 1)) := by
  have h2m : (2 : ℝ) ≤ 2 ^ (n - i) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n - i by omega)
  have hdp : (0 : ℝ) < (2 ^ (n - i + 1) : ℝ) - 1 := by rw [pow_succ']; linarith
  refine ⟨Real.cos_arccos (by linarith [Real.sqrt_nonneg (((2 ^ (n - i) : ℝ) - 1) /
      ((2 ^ (n - i + 1) : ℝ) - 1))]) (Real.sqrt_le_one.mpr ((div_le_one hdp).mpr (by
        rw [pow_succ']; linarith))), ?_⟩
  rw [kbAngle_def, Real.sin_arccos, Real.sq_sqrt (div_nonneg (by linarith) hdp.le)]
  congr 1; rw [one_sub_div hdp.ne', pow_succ']; ring

private def ctrloPrefix (n s : ℕ) (hs : s ≤ n) : List (Fin n × Bool) :=
  (List.finRange s).map fun j ↦ (⟨j.1, by omega⟩, false)

private lemma ctrloPrefix_ne {n s : ℕ} (hs : s ≤ n) {t : Fin n} (ht : s ≤ t.1) :
    ∀ cb ∈ ctrloPrefix n s hs, cb.1 ≠ t := fun cb hcb ↦ by
  simp only [ctrloPrefix, List.mem_map, List.mem_finRange, true_and] at hcb
  obtain ⟨j, rfl⟩ := hcb; exact Fin.ne_of_val_ne (by dsimp; omega)

private noncomputable def kbHGateAt (n s : ℕ) (hs : s < n - 1) (d : Fin (n - (s + 1))) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  multiCtrlGateUnitary (ctrloPrefix n s (by omega) ++ [(⟨s, by omega⟩, true)])
    ⟨s + 1 + d.1, by have := d.2; omega⟩ (fun cb hcb ↦ by
      rcases List.mem_append.mp hcb with h | h
      · exact ctrloPrefix_ne (by omega) (by dsimp; omega) cb h
      · simp only [List.mem_singleton] at h; subst h; exact Fin.ne_of_val_ne (by dsimp; omega))
    hadamardMat conjTranspose_hadamardMat_mul_self

/-- Stage `s < n - 1` of the `K^{(b)}` circuit (Fig. 6). -/
noncomputable def kbStageGates (n s : ℕ) (hs : s < n - 1) :
    List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  multiCtrlGateUnitary (ctrloPrefix n s (by omega)) ⟨s, by omega⟩ (ctrloPrefix_ne _ le_rfl)
    (rotYMat (kbAngle n (s + 1))) (conjTranspose_rotYMat_mul_self _) ::
    (List.finRange (n - (s + 1))).map (kbHGateAt n s hs)

/-- Complete elementary gate list for Fig. 6 (`fig:Kb`) preparing $|\phi^{(0)}\rangle$ for
$a = 1$. -/
noncomputable def kbCircuitGates (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  if hn : 1 ≤ n then ((List.finRange (n - 1)).flatMap fun s ↦ kbStageGates n s.1 s.2) ++
    [multiCtrlGateUnitary (ctrloPrefix n (n - 1) (by omega)) ⟨n - 1, by omega⟩
      (ctrloPrefix_ne _ le_rfl) pauliXComplexMat conjTranspose_pauliX_mul_self]
  else []

/-- Bundled unitary operator of `kbCircuitGates n`. -/
noncomputable def kbCircuitUnitary (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  circuitUnitaryPrefix (kbCircuitGates n) (kbCircuitGates n).length
theorem kbCircuitUnitary_def (n : ℕ) : kbCircuitUnitary n =
    circuitUnitaryPrefix (kbCircuitGates n) (kbCircuitGates n).length := by rw [kbCircuitUnitary]

/-- Unitarity of `kbCircuitGates n`: preserves inner products and matches `circuitEvolution`. -/
theorem kbCircuit_unitary (n : ℕ) (ψ φ : QubitSpace n) :
    ⟪kbCircuitUnitary n ψ, kbCircuitUnitary n φ⟫_ℂ = ⟪ψ, φ⟫_ℂ ∧
      circuitEvolution (kbCircuitGates n).length (fun k ↦ ⇑(kbCircuitGates n)[k]) ψ
        (kbCircuitGates n).length le_rfl = kbCircuitUnitary n ψ :=
  ⟨(kbCircuitUnitary n).inner_map_map ψ φ, circuitEvolution_eq_unitaryPrefix _ ψ _ le_rfl⟩

private lemma ctrloPrefix_all_iff {n s : ℕ} (hs : s ≤ n) (y : Fin n → Bool) :
    (ctrloPrefix n s hs).all (fun cb ↦ y cb.1 == cb.2) = true ↔
      ∀ j : Fin n, j.1 < s → y j = false := by
  simp only [ctrloPrefix, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, beq_iff_eq]
  exact ⟨fun h j hj ↦ h ⟨j.1, hj⟩, fun h j ↦ h ⟨j.1, by omega⟩ j.2⟩

private lemma all_lt_update {n : ℕ} {y : Fin n → Bool} {t : Fin n} (b : Bool) {m : ℕ}
    (hm : m ≤ t.1) : (∀ j : Fin n, j.1 < m → Function.update y t b j = false) ↔
      ∀ j : Fin n, j.1 < m → y j = false := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩ <;>
    simpa [Function.update_of_ne (Fin.ne_of_val_ne (by omega : j.1 ≠ t.1))] using h j hj

private lemma all_ge_update {n : ℕ} {y : Fin n → Bool} {t : Fin n} (b : Bool) :
    (∀ j : Fin n, t.1 ≤ j.1 → Function.update y t b j = false) ↔
      b = false ∧ ∀ j : Fin n, t.1 + 1 ≤ j.1 → y j = false :=
  ⟨(fun h ↦ ⟨by simpa using h t le_rfl, fun j hj ↦ by
      simpa [Fin.ne_of_val_ne (by omega : j.1 ≠ t.1)] using h j (by omega)⟩),
   (fun ⟨hb, h⟩ j hj ↦ if hjt : j = t then by subst hjt; simpa using hb
      else by rw [Function.update_of_ne hjt]; exact h j (by have := Fin.val_ne_of_ne hjt; omega))⟩

private lemma update_eq_false_iff {n : ℕ} {y : Fin n → Bool} {t : Fin n} (b : Bool)
    (hp : ∀ j : Fin n, j.1 < t.1 → y j = false) :
    (Function.update y t b = fun _ ↦ false) ↔
      b = false ∧ ∀ j : Fin n, t.1 + 1 ≤ j.1 → y j = false := by
  rw [← all_ge_update (y := y) (t := t) b]
  exact ⟨fun h j _ ↦ congr_fun h j, fun h ↦ funext fun j ↦ if hj : j.1 < t.1 then by
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]; exact hp j hj else h j (by omega)⟩

private lemma all_false_of_lt_of_ge {n : ℕ} {y : Fin n → Bool} (t : Fin n)
    (hp : ∀ j : Fin n, j.1 < t.1 → y j = false)
    (ht : ∀ j : Fin n, t.1 + 1 ≤ j.1 → y j = false) : (y = fun _ ↦ false) ↔ y t = false :=
  ⟨fun h ↦ congr_fun h t, fun h ↦ funext fun j ↦ by
    rcases lt_trichotomy j.1 t.1 with hj | heq | hj
    exacts [hp j hj, Fin.ext heq ▸ h, ht j hj]⟩

private noncomputable def kbStageState (n s : ℕ) : QubitSpace n :=
  WithLp.toLp 2 fun y ↦
    if ∀ j : Fin n, j.1 < s → y j = false then
      if y = fun _ ↦ false then
        ((Real.sqrt (((2 ^ (n - s) : ℝ) - 1) / ((2 ^ n : ℝ) - 1)) : ℝ) : ℂ) else 0
    else (((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ)

private noncomputable def kbHadamardMidState (n s k : ℕ) (hs : s < n) : QubitSpace n :=
  WithLp.toLp 2 fun y ↦
    if ∀ j : Fin n, j.1 < s → y j = false then
      if y ⟨s, hs⟩ = false then
        if y = fun _ ↦ false then
          ((Real.sqrt (((2 ^ (n - s - 1) : ℝ) - 1) / ((2 ^ n : ℝ) - 1)) : ℝ) : ℂ) else 0
      else if ∀ j : Fin n, s + 1 + k ≤ j.1 → y j = false then
          ((Real.sqrt ((2 ^ (n - s - 1 - k) : ℝ) / ((2 ^ n : ℝ) - 1)) : ℝ) : ℂ) else 0
    else (((Real.sqrt ((2 ^ n : ℝ) - 1))⁻¹ : ℝ) : ℂ)

private lemma kbStage_ry_step {n s : ℕ} (hn : 1 ≤ n) (hs : s < n - 1) :
    multiControlledGate (ctrloPrefix n s (by omega)) ⟨s, by omega⟩
        (rotYMat (kbAngle n (s + 1))) (kbStageState n s) =
      kbHadamardMidState n s 0 (by omega) := by
  have h2m : (2 : ℝ) ≤ 2 ^ (n - s) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n - s by omega)
  have hmid : (0 : ℝ) < (2 ^ (n - s) : ℝ) - 1 := by linarith
  obtain ⟨hcos, hsin⟩ := kbAngle_cos_sin (by omega : 1 ≤ s + 1) (by omega : s + 1 < n)
  rw [show n - (s + 1) = n - s - 1 by omega, show n - s - 1 + 1 = n - s by omega] at hcos hsin
  have hc_mul : Real.cos (kbAngle n (s + 1)) *
      Real.sqrt (((2 ^ (n - s) : ℝ) - 1) / ((2 ^ n : ℝ) - 1)) =
      Real.sqrt (((2 ^ (n - s - 1) : ℝ) - 1) / ((2 ^ n : ℝ) - 1)) := by
    have : (1 : ℝ) ≤ 2 ^ (n - s - 1) := one_le_pow₀ (by norm_num)
    rw [hcos, ← Real.sqrt_mul (div_nonneg (by linarith) hmid.le), div_mul_div_cancel₀ hmid.ne']
  have hs_mul : Real.sin (kbAngle n (s + 1)) *
      Real.sqrt (((2 ^ (n - s) : ℝ) - 1) / ((2 ^ n : ℝ) - 1)) =
      Real.sqrt ((2 ^ (n - s - 1) : ℝ) / ((2 ^ n : ℝ) - 1)) := by
    rw [hsin, ← Real.sqrt_mul (div_nonneg (by positivity) hmid.le), div_mul_div_cancel₀ hmid.ne']
  ext y; rw [multiControlledGate_apply, kbHadamardMidState, WithLp.ofLp_toLp]
  by_cases hp : ∀ j : Fin n, j.1 < s → y j = false
  · have hup0 (b : Bool) := update_eq_false_iff (t := ⟨s, by omega⟩) b hp
    have hlt_t (b : Bool) := all_lt_update (y := y) (t := ⟨s, by omega⟩) b (m := s) le_rfl
    simp only [(ctrloPrefix_all_iff (by omega) y).mpr hp, ↓reduceIte, Fintype.sum_bool,
      kbStageState, WithLp.ofLp_toLp, hlt_t, eq_true hp, hup0, Nat.add_zero]
    by_cases htail : ∀ j : Fin n, s + 1 ≤ j.1 → y j = false
    · cases hys : y ⟨s, by omega⟩
      · simp [(all_false_of_lt_of_ge ⟨s, by omega⟩ hp htail).mpr hys, -Complex.ofReal_cos,
          -Complex.ofReal_sin, ← Complex.ofReal_mul, hc_mul]
      · simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ← Complex.ofReal_mul, hs_mul]
    · cases hys : y ⟨s, by omega⟩ <;> simp [eq_false (show ¬ ∀ j : Fin n, s < j.1 → y j = false
        from fun h ↦ htail fun j hj ↦ h j hj), show y ≠ fun _ ↦ false from fun h ↦ htail
        fun j _ ↦ congr_fun h j, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · rw [ite_eq_right_iff.mpr fun h ↦ (mt (ctrloPrefix_all_iff (by omega) y).mp hp h).elim]
    simp [kbStageState, eq_false hp]

private lemma kbStage_hadamard_step {n s : ℕ} (hn : 1 ≤ n) (hs : s < n - 1) :
    ∀ {k : ℕ}, k ≤ n - (s + 1) →
      circuitUnitaryPrefix (kbStageGates n s hs) (k + 1) (kbStageState n s) =
        kbHadamardMidState n s k (by omega)
  | 0, _ => by
    rw [circuitUnitaryPrefix_succ _ (by simp [kbStageGates]), circuitUnitaryPrefix_zero]
    simp [kbStageGates, kbStage_ry_step hn hs]
  | k + 1, hk => by
    have hlt : k + 1 < (kbStageGates n s hs).length := by simp [kbStageGates]; omega
    rw [circuitUnitaryPrefix_succ _ hlt, kbStage_hadamard_step hn hs (Nat.le_of_succ_le hk),
      show (kbStageGates n s hs)[k + 1] = kbHGateAt n s hs ⟨k, hk⟩ by simp [kbStageGates],
      kbHGateAt, multiCtrlGateUnitary_apply]
    ext y; rw [multiControlledGate_apply, kbHadamardMidState, WithLp.ofLp_toLp]
    have hctrl : (ctrloPrefix n s (by omega) ++
        ([(⟨s, by omega⟩, true)] : List (Fin n × Bool))).all (fun cb ↦ y cb.1 == cb.2) = true ↔
        (∀ j : Fin n, j.1 < s → y j = false) ∧ y ⟨s, by omega⟩ = true := by
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        ctrloPrefix_all_iff, beq_iff_eq]
    by_cases hp : (∀ j : Fin n, j.1 < s → y j = false) ∧ y ⟨s, by omega⟩ = true
    · have hws (b : Bool) : Function.update y ⟨s + 1 + k, by omega⟩ b ⟨s, by omega⟩ = true := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]; exact hp.2
      have hlt_t (b : Bool) :=
        all_lt_update (y := y) (t := ⟨s + 1 + k, by omega⟩) b (m := s) (by dsimp; omega)
      have htail_iff (b : Bool) := all_ge_update (y := y) (t := ⟨s + 1 + k, by omega⟩) b
      have hmul : (Real.sqrt 2)⁻¹ * Real.sqrt ((2 ^ (n - s - 1 - k) : ℝ) / ((2 ^ n : ℝ) - 1)) =
          Real.sqrt ((2 ^ (n - s - 1 - (k + 1)) : ℝ) / ((2 ^ n : ℝ) - 1)) := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), show (2 ^ (n - s - 1 - k) : ℝ) =
          2 * (2 ^ (n - s - 1 - (k + 1)) : ℝ) by rw [← pow_succ']; congr 1; omega]; congr 1; ring
      simp only [hctrl.mpr hp, ↓reduceIte, Fintype.sum_bool, kbHadamardMidState, WithLp.ofLp_toLp,
        Fin.val_mk, hlt_t, eq_true hp.1, hws, hp.2, Bool.true_eq_false, htail_iff]
      by_cases htail : ∀ j : Fin n, s + 1 + k + 1 ≤ j.1 → y j = false
      · simp only [← Nat.add_assoc, eq_true htail, false_and, true_and, ↓reduceIte,
          hadamardMat_apply, Bool.and_false, Bool.false_eq_true, mul_one, mul_zero, zero_add,
          ← Complex.ofReal_mul, hmul]
      · simp only [← Nat.add_assoc, eq_false htail, and_false, ↓reduceIte, mul_zero, add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ (mt hctrl.mp hp h).elim]
      simp only [kbHadamardMidState, WithLp.ofLp_toLp]
      exact if hp1 : ∀ j : Fin n, j.1 < s → y j = false then
        by simp [eq_true hp1, Bool.eq_false_iff.mpr fun h ↦ hp ⟨hp1, h⟩]
      else by simp [eq_false hp1]

private lemma flatMap_take_succ {α β : Type*} (L : List α) (f : α → List β) {s : ℕ}
    (hs : s < L.length) : (L.take (s + 1)).flatMap f = (L.take s).flatMap f ++ f L[s] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, List.flatMap_append]
  simp

private lemma kbPreFinal_ket_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ {s : ℕ}, s ≤ n - 1 →
      circuitUnitaryPrefix (((List.finRange (n - 1)).take s).flatMap
        (fun i ↦ kbStageGates n i.1 i.2)) (((List.finRange (n - 1)).take s).flatMap
          (fun i ↦ kbStageGates n i.1 i.2)).length (ket fun _ ↦ false) = kbStageState n s
  | 0, _ => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, circuitUnitaryPrefix_zero]
    ext y; change (ket (fun _ ↦ false)).ofLp y = (kbStageState n 0).ofLp y
    simp only [ket_apply, kbStageState, WithLp.ofLp_toLp, Nat.sub_zero]
    have : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    by_cases hy : y = fun _ ↦ false <;> simp [hy, div_self (by linarith : (2 ^ n : ℝ) - 1 ≠ 0)]
  | s + 1, hs => by
    rw [flatMap_take_succ _ _ (by simp; omega), List.length_append,
      circuitUnitaryPrefix_append_add, kbPreFinal_ket_zero hn (Nat.le_of_succ_le hs),
      show (List.finRange (n - 1))[s]'(by simp; omega) = ⟨s, hs⟩ by
        rw [List.getElem_finRange, Fin.cast_mk]]
    dsimp only; rw [show (kbStageGates n s hs).length = n - (s + 1) + 1 by simp [kbStageGates],
      kbStage_hadamard_step hn hs (le_refl (n - (s + 1)))]
    ext y; simp only [kbHadamardMidState, kbStageState, WithLp.ofLp_toLp]
    by_cases hp : ∀ j : Fin n, j.1 < s → y j = false
    · have hp_s : (∀ j : Fin n, j.1 < s + 1 → y j = false) ↔ y ⟨s, by omega⟩ = false :=
        ⟨fun h ↦ h ⟨s, by omega⟩ (Nat.lt_succ_self s), fun h j hj ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hp j)
            fun e ↦ (Fin.ext e : j = ⟨s, by omega⟩) ▸ h⟩
      by_cases hys : y ⟨s, by omega⟩ = false
      · simp only [eq_true hp, eq_true (hp_s.mpr hys), hys, ↓reduceIte,
          show n - s - 1 = n - (s + 1) by omega]
      · simp only [eq_true hp, eq_false (mt hp_s.mp hys), Bool.eq_true_of_not_eq_false hys,
          eq_true (show ∀ j : Fin n, s + 1 + (n - (s + 1)) ≤ j.1 → y j = false from
            fun j hj ↦ absurd j.2 (by omega)), ↓reduceIte, Bool.true_eq_false,
          show n - s - 1 - (n - (s + 1)) = 0 by omega, pow_zero, one_div, Real.sqrt_inv]
    · simp only [eq_false hp, eq_false (show ¬ ∀ j : Fin n, j.1 < s + 1 → y j = false from
        fun h ↦ hp fun j hj ↦ h j (by omega)), ↓reduceIte]

/-- For $n \ge 1$, `kbCircuitGates n` maps $|0^n\rangle$ to
$(2^n - 1)^{-1/2} \sum_{y \ne 0^n} |y\rangle$, i.e.
$(\mathrm{regEquivVertex}\,n)^{-1}(|\phi^{(0)}\rangle)$ for `cyclicAvoidTransitionMat (2 ^ n) 1`.
-/
theorem kbCircuit_ket_zero {n : ℕ} (hn : 1 ≤ n) :
    kbCircuitUnitary n (ket fun _ ↦ false) =
      (((Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ y ∈ Finset.univ.erase (fun _ : Fin n ↦ false), ket y ∧
    kbCircuitUnitary n (ket fun _ ↦ false) =
      (regEquivVertex n).symm (szegedyPhi (cyclicAvoidTransitionMat (2 ^ n) 1) 0) := by
  have hst := kbPreFinal_ket_zero hn (le_refl (n - 1))
  rw [List.take_of_length_le (by simp)] at hst
  have hkb : kbCircuitUnitary n (ket fun _ ↦ false) =
      WithLp.toLp 2 (fun y : Fin n → Bool ↦
        if y = fun _ ↦ false then 0 else (((Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) := by
    rw [kbCircuitUnitary_def, kbCircuitGates, dite_eq_left_of_eq_true (eq_true hn),
      List.length_append, circuitUnitaryPrefix_append_add, hst, List.length_singleton,
      circuitUnitaryPrefix_succ _ (by simp), circuitUnitaryPrefix_zero]
    change (multiCtrlGateUnitary (ctrloPrefix n (n - 1) (by omega)) ⟨n - 1, by omega⟩ _
      pauliXComplexMat conjTranspose_pauliX_mul_self) (kbStageState n (n - 1)) = _
    rw [multiCtrlGateUnitary_apply]; ext y
    simp only [multiControlledGate_apply, ctrloPrefix_all_iff]
    have h2n_eq : ((2 ^ n - 1 : ℕ) : ℝ) = (2 ^ n : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by decide))]; push_cast; rfl
    by_cases hp : ∀ j : Fin n, j.1 < n - 1 → y j = false
    · have htail : ∀ j : Fin n, (⟨n - 1, by omega⟩ : Fin n).1 + 1 ≤ j.1 → y j = false :=
        fun j hj ↦ absurd j.2 (by dsimp at hj; omega)
      have hup0 (b : Bool) : (Function.update y ⟨n - 1, by omega⟩ b = fun _ ↦ false) ↔
          b = false := by rw [update_eq_false_iff b hp]; exact and_iff_left htail
      have hlt_t (b : Bool) :=
        all_lt_update (y := y) (t := ⟨n - 1, by omega⟩) b (m := n - 1) le_rfl
      simp only [eq_true hp, ↓reduceIte, Fintype.sum_bool, kbStageState, WithLp.ofLp_toLp, hlt_t,
        hup0, show n - (n - 1) = 1 by omega, pow_one, pauliXComplexMat_apply]
      cases hyl : y ⟨n - 1, by omega⟩ <;> simp [hyl,
        all_false_of_lt_of_ge ⟨n - 1, by omega⟩ hp htail, h2n_eq,
        show ((2 : ℝ) - 1) / ((2 ^ n : ℝ) - 1) = ((2 ^ n : ℝ) - 1)⁻¹ by ring, Real.sqrt_inv]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
      simp [kbStageState, eq_false hp, show y ≠ fun _ ↦ false from fun h ↦ hp fun j _ ↦
        congr_fun h j, h2n_eq]
  refine ⟨?_, ?_⟩
  · rw [hkb]; ext y; simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      ket_apply]; by_cases hy : y = fun _ ↦ false <;> simp [hy]
  · apply (regEquivVertex n).injective; rw [LinearIsometryEquiv.apply_symm_apply, hkb]; ext y
    simp only [regEquivVertex_apply, szegedyPhi_apply, cyclicAvoidTransitionMat_apply, sub_zero]
    have hiff : ((bitVecEquivFin n).symm y = fun _ ↦ false) ↔ y.1 = 0 := by
      rw [Equiv.symm_apply_eq (bitVecEquivFin n)]
      exact ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext (by simp [h])⟩
    by_cases hy0 : 1 ≤ y.1 <;> simp [hy0, hiff, show y.1 = 0 ↔ ¬ 1 ≤ y.1 by omega, Real.sqrt_inv]

/-! ### 2. Figure 7 (`fig:qwalk_circulant`): cyclic quantum walk circuit -/

private noncomputable def liftReg2Unitary {n : ℕ} (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
    QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) :=
  ((twoRegEquivEdge n).trans (edgeProdUnitary (.refl ℂ _)
    (((regEquivVertex n).symm.trans U).trans (regEquivVertex n)))).trans (twoRegEquivEdge n).symm

private lemma circuitUnitaryPrefix_map_liftReg2 {n : ℕ}
    (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) : ∀ {k : ℕ}, k ≤ L.length →
      ∀ ψ, circuitUnitaryPrefix (L.map liftReg2Unitary) k ψ =
        liftReg2Unitary (circuitUnitaryPrefix L k) ψ
  | 0, _, ψ => by
    simp only [circuitUnitaryPrefix_zero]; apply (twoRegEquivEdge n).injective
    simp [liftReg2Unitary, edgeProdUnitary_apply, edgeProdOp_id_id]
  | k + 1, hk, ψ => by
    rw [circuitUnitaryPrefix_succ _ (by simp; omega),
      circuitUnitaryPrefix_map_liftReg2 L (Nat.le_of_succ_le hk), List.getElem_map]
    have htrans (A B : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :
        liftReg2Unitary B (liftReg2Unitary A ψ) = liftReg2Unitary (A.trans B) ψ := by
      apply (twoRegEquivEdge n).injective
      simp only [liftReg2Unitary, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply, edgeProdUnitary_apply, ← LinearMap.comp_apply,
        edgeProdOp_comp]; congr 2; ext w; simp
    rw [htrans]; congr 2
    exact LinearIsometryEquiv.ext fun φ ↦ (circuitUnitaryPrefix_succ L hk φ).symm

private lemma ctrlShift_reg2_ht {n k : ℕ} (hk : k < n) (t : Fin (n - k)) (ctrlBit : Bool) :
    ∀ cb ∈ ((Fin.castAdd n ⟨n - 1 - k, by omega⟩, true) ::
        (((List.finRange (n - k)).filter (fun j ↦ decide (t.1 < j.1))).map fun j ↦
          (Fin.natAdd n ⟨j.1, by have := j.2; omega⟩, ctrlBit))),
      cb.1 ≠ Fin.natAdd n ⟨t.1, by have := t.2; omega⟩ := fun cb hcb heq ↦ by
  simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hcb
  rcases hcb with rfl | ⟨j, hj, rfl⟩ <;> exact absurd (congr_arg Fin.val heq) (by simp; omega)

private noncomputable def fig7ShiftGateAt (n k : ℕ) (hk : k < n) (ctrlBit : Bool)
    (t : Fin (n - k)) : QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n) :=
  multiCtrlGateUnitary ((Fin.castAdd n ⟨n - 1 - k, by omega⟩, true) ::
      (((List.finRange (n - k)).filter (fun j ↦ decide (t.1 < j.1))).map fun j ↦
        (Fin.natAdd n ⟨j.1, by have := j.2; omega⟩, ctrlBit)))
    (Fin.natAdd n ⟨t.1, by have := t.2; omega⟩)
    (ctrlShift_reg2_ht hk t ctrlBit) pauliXComplexMat conjTranspose_pauliX_mul_self

private noncomputable def fig7ShiftCol (n k : ℕ) (hk : k < n) (ctrlBit : Bool) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  (List.finRange (n - k)).map (fig7ShiftGateAt n k hk ctrlBit)

/-- Controlled-decrement block of Fig. 7 (`fig:qwalk_circulant` cols 2–5). -/
noncomputable def fig7ShiftDecGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  (List.finRange n).flatMap fun k ↦ fig7ShiftCol n k.1 k.2 false

/-- Controlled-increment block of Fig. 7 (`fig:qwalk_circulant` cols 11–14). -/
noncomputable def fig7ShiftIncGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  (List.finRange n).reverse.flatMap fun k ↦ fig7ShiftCol n k.1 k.2 true

/-- Register-2 $K^{(b)+}$ block of Fig. 7 (`fig:qwalk_circulant` col 6). -/
noncomputable def fig7KbInvGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  ((kbCircuitGates n).reverse.map LinearIsometryEquiv.symm).map liftReg2Unitary

/-- Register-2 $K^{(b)}$ block of Fig. 7 (`fig:qwalk_circulant` col 10). -/
noncomputable def fig7KbGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) := (kbCircuitGates n).map liftReg2Unitary

/-- Complete $U^{(t)}$ gate list of Fig. 7 (`fig:qwalk_circulant` cols 2–6). -/
noncomputable def fig7UtGates (n : ℕ) : List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  fig7ShiftDecGates n ++ fig7KbInvGates n
theorem fig7UtGates_def (n : ℕ) :
    fig7UtGates n = fig7ShiftDecGates n ++ fig7KbInvGates n := by rw [fig7UtGates]

/-- Diagonal reflector $D = I \otimes (X Z X)_{0\text{-ctrl}}$ block of Fig. 7 (cols 7–9),
implementing $-(I \otimes (2|0^n\rangle\langle 0^n| - I))$ for $n \ge 1$. -/
noncomputable def fig7DBlockGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  if hn : 1 ≤ n then
    let t : Fin (n + n) := Fin.natAdd n ⟨n - 1, by omega⟩
    let ctrls : List (Fin (n + n) × Bool) :=
      (List.finRange (n - 1)).map fun j ↦ (Fin.natAdd n ⟨j.1, by omega⟩, false)
    [ multiCtrlGateUnitary [] t (by simp) pauliXComplexMat conjTranspose_pauliX_mul_self,
      multiCtrlGateUnitary ctrls t (fun cb hcb ↦ by
        simp only [ctrls, List.mem_map, List.mem_finRange, true_and] at hcb
        obtain ⟨j, rfl⟩ := hcb; exact Fin.ne_of_val_ne (by dsimp [t]; omega))
        pauliZComplexMat conjTranspose_pauliZ_mul_self,
      multiCtrlGateUnitary [] t (by simp) pauliXComplexMat conjTranspose_pauliX_mul_self ]
  else []

/-- Complete $U^{(t)+}$ gate list of Fig. 7 (`fig:qwalk_circulant` cols 10–14). -/
noncomputable def fig7UtAdjGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  fig7KbGates n ++ fig7ShiftIncGates n
theorem fig7UtAdjGates_def (n : ℕ) :
    fig7UtAdjGates n = fig7KbGates n ++ fig7ShiftIncGates n := by rw [fig7UtAdjGates]

/-- Register-SWAP block of Fig. 7 (`fig:qwalk_circulant` cols 15–19). -/
noncomputable def fig7SwapGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  (List.finRange n).reverse.map fun j ↦ swapQubits (Fin.castAdd n j) (Fin.natAdd n j)
theorem fig7SwapGates_def (n : ℕ) : fig7SwapGates n = (List.finRange n).reverse.map
    fun j ↦ swapQubits (Fin.castAdd n j) (Fin.natAdd n j) := by rw [fig7SwapGates]

/-- Complete elementary gate list of Fig. 7 (`fig:qwalk_circulant`) implementing $-U^{(w)}$. -/
noncomputable def fig7WalkGates (n : ℕ) :
    List (QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n)) :=
  fig7UtGates n ++ fig7DBlockGates n ++ fig7UtAdjGates n ++ fig7SwapGates n
theorem fig7WalkGates_def (n : ℕ) : fig7WalkGates n =
    fig7UtGates n ++ fig7DBlockGates n ++ fig7UtAdjGates n ++ fig7SwapGates n := by
  rw [fig7WalkGates]

private def fig7ShiftPre {n : ℕ} (k m : ℕ) (hk : k < n) (ctrlBit : Bool) (x y : Fin n → Bool)
    (i : Fin n) : Bool :=
  if i.1 < m then
    if x ⟨n - 1 - k, by omega⟩ = true ∧
        (∀ j : Fin (n - k), i.1 < j.1 → y ⟨j.1, by have := j.2; omega⟩ = ctrlBit)
    then !y i else y i
  else y i

private lemma append_update_natAdd {n : ℕ} (x y : Fin n → Bool) (t : Fin n) (b : Bool) :
    Function.update (Fin.append x y) (Fin.natAdd n t) b =
      Fin.append x (Function.update y t b) := by
  ext z; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ if hjt : j = t then by
    subst hjt; rw [Function.update_self, Fin.append_right, Function.update_self] else by
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_right,
      Fin.append_right, Function.update_of_ne hjt]) z
  rw [Fin.append_left, Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left]

private lemma fig7ShiftCol_prefix_ket {n k : ℕ} (hk : k < n) (ctrlBit : Bool)
    (x y : Fin n → Bool) :
    ∀ {m : ℕ}, m ≤ n - k →
      circuitUnitaryPrefix (fig7ShiftCol n k hk ctrlBit) m (ket (Fin.append x y)) =
        ket (Fin.append x (fig7ShiftPre k m hk ctrlBit x y))
  | 0, _ => by rw [circuitUnitaryPrefix_zero]; rfl
  | m + 1, hm => by
    have hlt : m < (fig7ShiftCol n k hk ctrlBit).length := by simpa [fig7ShiftCol] using hm
    rw [circuitUnitaryPrefix_succ _ hlt,
      fig7ShiftCol_prefix_ket hk ctrlBit x y (Nat.le_of_succ_le hm),
      show (fig7ShiftCol n k hk ctrlBit)[m] = fig7ShiftGateAt n k hk ctrlBit ⟨m, hm⟩ by
        simp [fig7ShiftCol], fig7ShiftGateAt, multiCtrlGateUnitary_apply,
      multiControlled_pauliX_ket _ _ (ctrlShift_reg2_ht hk ⟨m, hm⟩ ctrlBit)]
    have hcond : (((Fin.castAdd n ⟨n - 1 - k, by omega⟩, true) ::
        (((List.finRange (n - k)).filter (fun j ↦ decide (m < j.1))).map fun j ↦
          (Fin.natAdd n ⟨j.1, by have := j.2; omega⟩, ctrlBit))).all fun cb ↦
        (Fin.append x (fig7ShiftPre k m hk ctrlBit x y)) cb.1 == cb.2) =
        decide (x ⟨n - 1 - k, by omega⟩ = true ∧ ∀ j : Fin (n - k), m < j.1 →
          y ⟨j.1, by have := j.2; omega⟩ = ctrlBit) := by
      rw [Bool.eq_iff_iff]; simp only [List.all_cons, List.all_map, Bool.and_eq_true,
        List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply,
        beq_iff_eq, decide_eq_true_eq, Fin.append_left, Fin.append_right]
      exact ⟨(fun ⟨hx, h⟩ ↦ ⟨hx, fun j hj ↦ by
          simpa [fig7ShiftPre, Nat.not_lt_of_gt hj] using h j hj⟩),
        (fun ⟨hx, h⟩ ↦ ⟨hx, fun j hj ↦ by
          simpa [fig7ShiftPre, Nat.not_lt_of_gt hj] using h j hj⟩)⟩
    rw [hcond]; congr 1
    have hself : Fin.append x (fig7ShiftPre k m hk ctrlBit x y) (Fin.natAdd n ⟨m, by omega⟩) =
        y ⟨m, by omega⟩ := by rw [Fin.append_right]; simp [fig7ShiftPre]
    have hlt_s {i : Fin n} (him : i ≠ ⟨m, by omega⟩) : i.1 < m + 1 ↔ i.1 < m := by
      have := Fin.val_ne_of_ne him; dsimp at this; omega
    by_cases hc : x ⟨n - 1 - k, by omega⟩ = true ∧ ∀ j : Fin (n - k), m < j.1 →
        y ⟨j.1, by have := j.2; omega⟩ = ctrlBit
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (decide_eq_true hc)).elim, hself, append_update_natAdd]
      congr 1; ext i; by_cases him : i = ⟨m, by omega⟩
      · subst him; simp [fig7ShiftPre, hc.1, eq_true hc.2]
      · by_cases hi : i.1 < m <;> simp [Function.update_of_ne him, fig7ShiftPre, hi, hlt_s him]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hc (of_decide_eq_true h)).elim]
      congr 1; ext i; by_cases him : i = ⟨m, by omega⟩
      · subst him; simp [fig7ShiftPre, hc]
      · by_cases hi : i.1 < m <;> simp [fig7ShiftPre, hi, hlt_s him]

private lemma bitVecToNat_split {n k : ℕ} (hk : k ≤ n) (y : Fin n → Bool) :
    bitVecToNat y =
      2 ^ k * bitVecToNat (fun i : Fin (n - k) ↦ y ⟨i.1, by have := i.2; omega⟩) +
        bitVecToNat (fun j : Fin k ↦ y ⟨n - k + j.1, by have := j.2; omega⟩) := by
  rw [bitVecToNat_def, ← (finCongr (by omega) : Fin ((n - k) + k) ≃ Fin n).sum_comp,
    Fin.sum_univ_add, bitVecToNat_def, bitVecToNat_def, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · change (if y ⟨i.1, _⟩ then 1 else 0) * 2 ^ (n - 1 - i.1) = _
    rw [show n - 1 - i.1 = k + (n - k - 1 - i.1) by have := i.2; omega, pow_add]; ring
  · change (if y ⟨n - k + i.1, _⟩ then 1 else 0) * 2 ^ (n - 1 - (n - k + i.1)) = _
    rw [show n - 1 - (n - k + i.1) = k - 1 - i.1 by have := i.2; omega]

private lemma fig7ShiftCol_mod {n k : ℕ} (hk : k < n) (ctrlBit : Bool) (x y : Fin n → Bool) :
    let y' := fig7ShiftPre k (n - k) hk ctrlBit x y
    circuitUnitaryPrefix (fig7ShiftCol n k hk ctrlBit) (fig7ShiftCol n k hk ctrlBit).length
        (ket (Fin.append x y)) = ket (Fin.append x y') ∧
      (if ctrlBit then bitVecToNat y' =
          (bitVecToNat y + if x ⟨n - 1 - k, by omega⟩ = true then 2 ^ k else 0) % 2 ^ n
        else (bitVecToNat y' + if x ⟨n - 1 - k, by omega⟩ = true then 2 ^ k else 0) % 2 ^ n =
          bitVecToNat y) := by
  dsimp only; rw [show (fig7ShiftCol n k hk ctrlBit).length = n - k by simp [fig7ShiftCol],
    fig7ShiftCol_prefix_ket hk ctrlBit x y le_rfl]; refine ⟨rfl, ?_⟩
  let yHi : Fin (n - k) → Bool := fun i ↦ y ⟨i.1, by have := i.2; omega⟩
  let yLo : Fin k → Bool := fun j ↦ y ⟨n - k + j.1, by have := j.2; omega⟩
  by_cases hx : x ⟨n - 1 - k, by omega⟩ = true
  · have hhi : (fun i : Fin (n - k) ↦ fig7ShiftPre k (n - k) hk ctrlBit x y
        ⟨i.1, by have := i.2; omega⟩) = shiftBitFlip ctrlBit yHi := funext fun i ↦ by
      simp only [fig7ShiftPre, hx, true_and, i.2, ↓reduceIte, shiftBitFlip_apply, Fin.lt_def, yHi]
    have hlo : (fun j : Fin k ↦ fig7ShiftPre k (n - k) hk ctrlBit x y
        ⟨n - k + j.1, by have := j.2; omega⟩) = yLo := by ext j; simp [fig7ShiftPre, yLo]
    have h2n : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, show k + (n - k) = n by omega]
    cases ctrlBit
    · have hlt := bitVecToNat_lt y; rw [bitVecToNat_split hk.le y] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte, hx]
      rw [bitVecToNat_split hk.le _, bitVecToNat_split hk.le y, hhi, hlo,
        show 2 ^ k * bitVecToNat (shiftBitFlip false yHi) + bitVecToNat yLo + 2 ^ k =
          2 ^ k * (bitVecToNat (shiftBitFlip false yHi) + 1) + bitVecToNat yLo by ring,
        Nat.add_mod, h2n, Nat.mul_mod_mul_left, bitVecToNat_shiftBitFlip_false,
        Nat.mod_eq_of_lt (lt_of_lt_of_le (bitVecToNat_lt yLo)
          (Nat.le_mul_of_pos_right _ (by positivity))), ← h2n, Nat.mod_eq_of_lt hlt]
    · have hlt := bitVecToNat_lt (fig7ShiftPre k (n - k) hk true x y)
      rw [bitVecToNat_split hk.le, hhi, hlo, bitVecToNat_shiftBitFlip_true] at hlt ⊢
      simp only [↓reduceIte, hx]
      rw [bitVecToNat_split hk.le y, ← Nat.mod_eq_of_lt hlt, h2n,
        Nat.add_mod (2 ^ k * ((bitVecToNat yHi + 1) % 2 ^ (n - k))), Nat.mul_mod_mul_left,
        Nat.mod_mod, ← Nat.mul_mod_mul_left, ← Nat.add_mod,
        show 2 ^ k * (bitVecToNat yHi + 1) + bitVecToNat yLo =
          (2 ^ k * bitVecToNat yHi + bitVecToNat yLo) + 2 ^ k by ring]
  · rw [show fig7ShiftPre k (n - k) hk ctrlBit x y = y from
      funext fun i ↦ by simp [fig7ShiftPre, hx]]
    cases ctrlBit <;> simp [hx, Nat.mod_eq_of_lt (bitVecToNat_lt y)]

private lemma fig7ShiftDec_prefix_mod (n : ℕ) (x y : Fin n → Bool) : ∀ {s : ℕ}, s ≤ n →
    ∃ y' : Fin n → Bool, circuitUnitaryPrefix (((List.finRange n).take s).flatMap
        (fun k ↦ fig7ShiftCol n k.1 k.2 false))
      (((List.finRange n).take s).flatMap (fun k ↦ fig7ShiftCol n k.1 k.2 false)).length
        (ket (Fin.append x y)) = ket (Fin.append x y') ∧
      (bitVecToNat y' + ∑ k ∈ Finset.range s, if hx : k < n then
        if x ⟨n - 1 - k, by omega⟩ = true then 2 ^ k else 0 else 0) % 2 ^ n = bitVecToNat y
  | 0, _ => ⟨y, by simp, Nat.mod_eq_of_lt (bitVecToNat_lt y)⟩
  | s + 1, hs => by
    obtain ⟨y1, hy1, hmod1⟩ := fig7ShiftDec_prefix_mod n x y (Nat.le_of_succ_le hs)
    obtain ⟨hy2, hmod2⟩ := fig7ShiftCol_mod hs false x y1
    rw [flatMap_take_succ _ _ (by simp; omega), List.length_append,
      circuitUnitaryPrefix_append_add, hy1, List.getElem_finRange, Fin.cast_mk]
    refine ⟨_, hy2, ?_⟩; dsimp at hmod2
    rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true (Nat.lt_of_succ_le hs)),
      ← add_assoc, add_right_comm (bitVecToNat _), Nat.add_mod, hmod2, Nat.add_mod_mod, hmod1]

private lemma fig7ShiftInc_prefix_mod (n : ℕ) (x y : Fin n → Bool) : ∀ {s : ℕ}, s ≤ n →
    ∃ y' : Fin n → Bool, circuitUnitaryPrefix (((List.finRange n).reverse.take s).flatMap
        (fun k ↦ fig7ShiftCol n k.1 k.2 true))
      (((List.finRange n).reverse.take s).flatMap (fun k ↦ fig7ShiftCol n k.1 k.2 true)).length
        (ket (Fin.append x y)) = ket (Fin.append x y') ∧
      bitVecToNat y' = (bitVecToNat y + ∑ j ∈ Finset.range s, if hj : j < n then
        if x ⟨j, hj⟩ = true then 2 ^ (n - 1 - j) else 0 else 0) % 2 ^ n
  | 0, _ => ⟨y, by simp, (Nat.mod_eq_of_lt (bitVecToNat_lt y)).symm⟩
  | s + 1, hs => by
    obtain ⟨y1, hy1, hmod1⟩ := fig7ShiftInc_prefix_mod n x y (Nat.le_of_succ_le hs)
    obtain ⟨hy2, hmod2⟩ := fig7ShiftCol_mod (show n - 1 - s < n by omega) true x y1
    rw [flatMap_take_succ _ _ (by simp; omega), List.length_append,
      circuitUnitaryPrefix_append_add, hy1, show ((List.finRange n).reverse)[s]'(by simp; omega) =
        ⟨n - 1 - s, by omega⟩ by simp [List.getElem_reverse]]
    refine ⟨_, hy2, ?_⟩; dsimp at hmod2
    rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true (Nat.lt_of_succ_le hs)),
      hmod2, hmod1]; simp only [show n - 1 - (n - 1 - s) = s by omega]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma twoReg_eq_of_ket_append {n : ℕ}
    (U : QubitSpace (n + n) ≃ₗᵢ[ℂ] QubitSpace (n + n))
    (T : EdgeSpace (Fin (2 ^ n)) →ₗ[ℂ] EdgeSpace (Fin (2 ^ n)))
    (h : ∀ x y : Fin n → Bool,
      twoRegEquivEdge n (U (ket (Fin.append x y))) = T (twoRegEquivEdge n (ket (Fin.append x y))))
    (ψ : QubitSpace (n + n)) : twoRegEquivEdge n (U ψ) = T (twoRegEquivEdge n ψ) := by
  rw [show ψ = ∑ z : Fin (n + n) → Bool, ψ.ofLp z • ket z by ext w; simp [ket_apply]]
  simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz : Fin.append (fun i ↦ z (Fin.castAdd n i)) (fun j ↦ z (Fin.natAdd n j)) = z :=
    Fin.append_castAdd_natAdd
  (conv_lhs => rw [← hz]); (conv_rhs => rw [← hz]); exact congr_arg (_ • ·) (h _ _)

private lemma fig7ShiftDec_sum_eq (n : ℕ) (x : Fin n → Bool) :
    (∑ k ∈ Finset.range n,
      if hk : k < n then if x ⟨n - 1 - k, by omega⟩ = true then 2 ^ k else 0 else 0) =
      bitVecToNat x := by
  rw [bitVecToNat_def, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
    have hrev : (⟨n - 1 - i.1, by omega⟩ : Fin n) = i.rev := Fin.ext (by simp [Fin.rev]; omega)
    simp only [Fin.revPerm, hrev, i.2, ↓reduceDIte]; cases hx : x i.rev <;> simp [hx]; omega

private lemma ctrlRightShift_edgeKet {n : ℕ} (u v : Fin (2 ^ n)) :
    have _ : NeZero (2 ^ n) := ⟨by positivity⟩
    ctrlRightShiftUnitary (2 ^ n) (edgeKet u v) = edgeKet u (v - u) := by
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [ctrlRightShiftUnitary_apply, edgeKet_eq_prodKet, LinearMap.sum_apply]
  simp only [edgeProdOp_prodKet, ketBra_apply, EuclideanSpace.inner_single_left, map_one,
    one_mul, PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) (fun w _ hw ↦ by ext ⟨_, _⟩; simp [hw])]
  simp only [↓reduceIte, one_smul, edgeKet_eq_prodKet]; congr 1; ext z
  rw [euclidMatrixOp_rightShiftMat_pow_apply, PiLp.ofLp_single, PiLp.ofLp_single,
    Pi.single_apply, Pi.single_apply, show (⟨(z.1 + u.1) % 2 ^ n,
      Nat.mod_lt _ (Fin.pos z)⟩ : Fin (2 ^ n)) = z + u from Fin.ext (by simp [Fin.val_add])]
  simp only [eq_sub_iff_add_eq.symm]

/-- Modular subtraction $(y - x) \bmod 2^n$ on $n$-bit strings via `bitVecEquivFin n`. -/
noncomputable def subBitVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  (bitVecEquivFin n).symm
    ⟨(bitVecToNat y + (2 ^ n - bitVecToNat x)) % 2 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
theorem subBitVec_def {n : ℕ} (x y : Fin n → Bool) : subBitVec x y =
    (bitVecEquivFin n).symm ⟨(bitVecToNat y + (2 ^ n - bitVecToNat x)) % 2 ^ n,
      Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by rw [subBitVec]

@[simp] theorem bitVecEquivFin_subBitVec {n : ℕ} (x y : Fin n → Bool) :
    let _ : NeZero (2 ^ n) := ⟨by positivity⟩
    bitVecEquivFin n (subBitVec x y) = bitVecEquivFin n y - bitVecEquivFin n x := by
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [subBitVec_def, Equiv.apply_symm_apply]; ext; simp [Fin.sub_def, add_comm]

private lemma fig7ShiftDec_ket (n : ℕ) (x y : Fin n → Bool) :
    circuitUnitaryPrefix (fig7ShiftDecGates n) (fig7ShiftDecGates n).length
        (ket (Fin.append x y)) = ket (Fin.append x (subBitVec x y)) := by
  obtain ⟨y', hy', hmod⟩ := fig7ShiftDec_prefix_mod n x y le_rfl
  rw [List.take_of_length_le (by simp)] at hy'; rw [fig7ShiftDec_sum_eq] at hmod
  rw [fig7ShiftDecGates, hy']; congr 2; apply (bitVecEquivFin n).injective; ext
  rw [bitVecEquivFin_val, subBitVec_def, Equiv.apply_symm_apply]
  have hlt := bitVecToNat_lt y'; have hlt_x := bitVecToNat_lt x
  have hadd : (bitVecToNat y + (2 ^ n - bitVecToNat x)) % 2 ^ n =
      (bitVecToNat y' + bitVecToNat x + (2 ^ n - bitVecToNat x)) % 2 ^ n := by
    rw [← hmod, Nat.mod_add_mod]
  rwa [show bitVecToNat y' + bitVecToNat x + (2 ^ n - bitVecToNat x) = bitVecToNat y' + 2 ^ n by
    omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, eq_comm] at hadd

/-- Figure 7's controlled-decrement block `fig7ShiftDecGates n` implements
`ctrlRightShiftUnitary (2 ^ n)` under `twoRegEquivEdge n`. -/
theorem fig7ShiftDec_eq_ctrlRightShift (n : ℕ) (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n
        (circuitUnitaryPrefix (fig7ShiftDecGates n) (fig7ShiftDecGates n).length ψ) =
      ctrlRightShiftUnitary (2 ^ n) (twoRegEquivEdge n ψ) := by
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  refine twoReg_eq_of_ket_append _ _ (fun x y ↦ ?_) ψ
  rw [fig7ShiftDec_ket, twoRegEquivEdge_ket, twoRegEquivEdge_ket]
  simp only [Fin.append_left, Fin.append_right, bitVecEquivFin_subBitVec]
  exact (ctrlRightShift_edgeKet (bitVecEquivFin n x) (bitVecEquivFin n y)).symm

private lemma fig7ShiftInc_eq_ctrlRightShift_symm (n : ℕ) (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n
        (circuitUnitaryPrefix (fig7ShiftIncGates n) (fig7ShiftIncGates n).length ψ) =
      (ctrlRightShiftUnitary (2 ^ n)).symm (twoRegEquivEdge n ψ) := by
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  refine twoReg_eq_of_ket_append _ _ (fun x y ↦ ?_) ψ
  obtain ⟨y', hy', hmod⟩ := fig7ShiftInc_prefix_mod n x y le_rfl
  rw [List.take_of_length_le (by simp)] at hy'
  rw [show (∑ j ∈ Finset.range n, if hj : j < n then if x ⟨j, hj⟩ = true then 2 ^ (n - 1 - j)
      else 0 else 0) = bitVecToNat x by
    rw [bitVecToNat_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]] at hmod
  rw [fig7ShiftIncGates, hy', twoRegEquivEdge_ket, twoRegEquivEdge_ket]
  simp only [Fin.append_left, Fin.append_right, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  apply (ctrlRightShiftUnitary (2 ^ n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ctrlRightShift_edgeKet]
  congr 1; rw [sub_eq_iff_eq_add]; exact Fin.ext (by simp [Fin.val_add, hmod])

private lemma multiControlled_pauliZ_ket {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (y : Fin n → Bool) :
    multiControlledGate ctrls t pauliZComplexMat (ket y) =
      (if ctrls.all (fun cb ↦ y cb.1 == cb.2) && y t then (-1 : ℂ) else 1) • ket y := by
  ext w; rw [multiControlledGate_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hw : w = y
  · subst hw; cases hyt : w t <;> by_cases hc : ctrls.all (fun cb ↦ w cb.1 == cb.2) = true <;>
      simp [hc, hyt]
  · by_cases hc : ctrls.all (fun cb ↦ w cb.1 == cb.2) = true
    · simp only [hc, ↓reduceIte, Fintype.sum_bool, pauliZComplexMat_apply, ket_apply]
      cases hwt : w t <;>
        simp [show Function.update w t _ = w from hwt ▸ Function.update_eq_self t w, hw]
    · simp [hc, hw]

private lemma fig7DBlock_eq_neg_reflectZero {n : ℕ} (hn : 1 ≤ n) (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n
        (circuitUnitaryPrefix (fig7DBlockGates n) (fig7DBlockGates n).length ψ) =
      -(edgeProdOp LinearMap.id ((2 : ℂ) • ketBra (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) - LinearMap.id)) (twoRegEquivEdge n ψ) := by
  rw [← LinearMap.neg_apply]; refine twoReg_eq_of_ket_append _ _ (fun x y ↦ ?_) ψ
  let t : Fin (n + n) := Fin.natAdd n ⟨n - 1, by omega⟩
  let ctrls : List (Fin (n + n) × Bool) :=
    (List.finRange (n - 1)).map fun j ↦ (Fin.natAdd n ⟨j.1, by omega⟩, false)
  let y' := Function.update y ⟨n - 1, by omega⟩ (!y ⟨n - 1, by omega⟩)
  have hX (z : Fin n → Bool) : multiControlledGate ([] : List (Fin (n + n) × Bool)) t
      pauliXComplexMat (ket (Fin.append x z)) =
      ket (Fin.append x (Function.update z ⟨n - 1, by omega⟩ (!z ⟨n - 1, by omega⟩))) := by
    rw [multiControlled_pauliX_ket _ _ (by simp)]
    simp only [List.all_nil, ↓reduceIte, t, Fin.append_right, append_update_natAdd]
  have hy_iff : (ctrls.all (fun cb ↦ Fin.append x y' cb.1 == cb.2) && Fin.append x y' t) = true ↔
      y = fun _ ↦ false := by
    simp only [ctrls, t, y', Bool.and_eq_true, List.all_map, List.all_eq_true, List.mem_finRange,
      true_implies, Function.comp_apply, beq_iff_eq, Fin.append_right, Function.update_self,
      Bool.not_eq_true']
    refine ⟨fun ⟨h, hl⟩ ↦ funext fun j ↦ if hj : j.1 < n - 1 then by
        have hj' := h ⟨j.1, hj⟩
        rwa [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))] at hj'
      else by rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega)]; exact hl,
      fun h ↦ ⟨fun j ↦ by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), h],
        by rw [h]⟩⟩
  have h2 : multiControlledGate ctrls t pauliZComplexMat (ket (Fin.append x y')) =
      (if y = fun _ ↦ false then (-1 : ℂ) else 1) • ket (Fin.append x y') := by
    rw [multiControlled_pauliZ_ket]; exact if hy : y = fun _ ↦ false then by
      simp [hy, hy_iff.mpr hy] else by simp [hy, Bool.eq_false_iff.mpr (mt hy_iff.mp hy)]
  rw [fig7DBlockGates, dite_eq_left_of_eq_true (eq_true hn), List.length_cons, List.length_cons,
    List.length_cons, List.length_nil, circuitUnitaryPrefix_succ _ (by simp),
    circuitUnitaryPrefix_succ _ (by simp), circuitUnitaryPrefix_succ _ (by simp),
    circuitUnitaryPrefix_zero]
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, LinearIsometryEquiv.coe_refl,
    id_eq, multiCtrlGateUnitary_apply]
  rw [hX y, show Function.update y ⟨n - 1, by omega⟩ (!y ⟨n - 1, by omega⟩) = y' from rfl, h2,
    map_smul, hX y', show Function.update y' ⟨n - 1, by omega⟩ (!y' ⟨n - 1, by omega⟩) = y by
      ext j; by_cases hj : j = ⟨n - 1, by omega⟩ <;> simp [y', hj]]
  simp only [map_smul, twoRegEquivEdge_ket, edgeKet_eq_prodKet, LinearMap.neg_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, edgeProdOp_prodKet,
    ketBra_apply, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.ofLp_single,
    Pi.single_apply, funext (Fin.append_left x y), funext (Fin.append_right x y)]
  have hy0 : (0 : Fin (2 ^ n)) = bitVecEquivFin n y ↔ y = fun _ ↦ false :=
    ⟨fun h ↦ (bitVecEquivFin n).injective (Fin.ext (by simpa using congr_arg Fin.val h.symm)),
     fun h ↦ Fin.ext (by simp [h])⟩
  ext ⟨a, b⟩; exact if hy : y = fun _ ↦ false then by simp [hy, hy0.mpr hy, two_smul] else by
    simp only [hy, ↓reduceIte, one_smul, mt hy0.mp hy, PiLp.neg_apply, PiLp.sub_apply,
      prodKet_apply, PiLp.ofLp_single, Pi.single_apply]
    by_cases ha : a = bitVecEquivFin n x <;>
      by_cases hb : b = bitVecEquivFin n y <;> simp [ha, hb]

private def partialRegSwap (n s : ℕ) (z : Fin (n + n) → Bool) (w : Fin (n + n)) : Bool :=
  Fin.addCases (fun i ↦ if n - s ≤ i.1 then z (Fin.natAdd n i) else z (Fin.castAdd n i))
    (fun j ↦ if n - s ≤ j.1 then z (Fin.castAdd n j) else z (Fin.natAdd n j)) w

private lemma fig7Swap_prefix_ket (n : ℕ) (x y : Fin n → Bool) :
    ∀ {s : ℕ}, s ≤ n →
      circuitUnitaryPrefix (fig7SwapGates n) s (ket (Fin.append x y)) =
        ket (partialRegSwap n s (Fin.append x y))
  | 0, _ => by
    rw [circuitUnitaryPrefix_zero]; change ket (Fin.append x y) = _; congr 1; ext w
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) w
    · rw [partialRegSwap, Fin.addCases_left, ite_eq_right_iff.mpr (by omega), Fin.append_left]
    · rw [partialRegSwap, Fin.addCases_right, ite_eq_right_iff.mpr (by omega), Fin.append_right]
  | s + 1, hs => by
    have hlt : s < (fig7SwapGates n).length := by simp [fig7SwapGates_def]; omega
    rw [circuitUnitaryPrefix_succ _ hlt, fig7Swap_prefix_ket n x y (Nat.le_of_succ_le hs),
      show (fig7SwapGates n)[s] =
        swapQubits (Fin.castAdd n ⟨n - 1 - s, by omega⟩) (Fin.natAdd n ⟨n - 1 - s, by omega⟩) by
          simp [fig7SwapGates_def, List.getElem_reverse]]
    have hsw (p q : Fin (n + n)) (u : Fin (n + n) → Bool) :
        swapQubits p q (ket u) = ket (u ∘ Equiv.swap p q) := by
      ext w; simp only [swapQubits_apply, ket_apply]
      simp [show w ∘ Equiv.swap p q = u ↔ w = u ∘ Equiv.swap p q from
        ⟨fun h ↦ by rw [← h]; ext i; simp, fun h ↦ by rw [h]; ext i; simp⟩]
    rw [hsw]; congr 1; ext w
    let j₀ : Fin n := ⟨n - 1 - s, by omega⟩
    have hiff {a : Fin n} (ha : a ≠ j₀) : n - (s + 1) ≤ a.1 ↔ n - s ≤ a.1 := by
      have := Fin.val_ne_of_ne ha; dsimp [j₀] at this; omega
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) w <;>
      simp only [Function.comp_apply, partialRegSwap]
    · rw [Fin.addCases_left]; exact if hij : i = j₀ then by
        subst hij; rw [Equiv.swap_apply_left, Fin.addCases_right,
          ite_eq_right_iff.mpr (by dsimp [j₀]; omega), ite_eq_left_iff.mpr (by dsimp [j₀]; omega)]
      else by have hij' := Fin.val_ne_of_ne hij; rw [Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
        Fin.addCases_left]; simp [hiff hij]
    · rw [Fin.addCases_right]; exact if hij : j = j₀ then by
        subst hij; rw [Equiv.swap_apply_right, Fin.addCases_left,
          ite_eq_right_iff.mpr (by dsimp [j₀]; omega), ite_eq_left_iff.mpr (by dsimp [j₀]; omega)]
      else by have hij' := Fin.val_ne_of_ne hij; rw [Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
        Fin.addCases_right]; simp [hiff hij]

private lemma fig7Swap_eq_szegedySwap (n : ℕ) (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n (circuitUnitaryPrefix (fig7SwapGates n) (fig7SwapGates n).length ψ) =
      szegedySwap (twoRegEquivEdge n ψ) := by
  refine twoReg_eq_of_ket_append _ _ (fun x y ↦ ?_) ψ
  have hsw : partialRegSwap n n (Fin.append x y) = Fin.append y x := by
    ext w; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) w
    · rw [partialRegSwap, Fin.addCases_left, ite_eq_left_iff.mpr (by omega), Fin.append_right,
        Fin.append_left]
    · rw [partialRegSwap, Fin.addCases_right, ite_eq_left_iff.mpr (by omega), Fin.append_left,
        Fin.append_right]
  rw [show (fig7SwapGates n).length = n by simp [fig7SwapGates_def],
    fig7Swap_prefix_ket n x y le_rfl, hsw, twoRegEquivEdge_ket, twoRegEquivEdge_ket]
  simp only [Fin.append_left, Fin.append_right, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, szegedySwap_edgeKet]

/-- Main Figure 7 (`fig:qwalk_circulant`) theorem: for $n \ge 1$, `fig7WalkGates n` implements
$-U^{(w)} = -\mathrm{szegedyWalk}\,(\mathrm{cyclicAvoidTransitionMat}\,(2^n)\,1)$. -/
theorem fig7Walk_eq_neg_szegedyWalk {n : ℕ} (hn : 1 ≤ n) (ψ : QubitSpace (n + n)) :
    twoRegEquivEdge n (circuitUnitaryPrefix (fig7WalkGates n) (fig7WalkGates n).length ψ) =
      -szegedyWalk (cyclicAvoidTransitionMat (2 ^ n) 1) (twoRegEquivEdge n ψ) := by
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  let K : EuclideanSpace ℂ (Fin (2 ^ n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
    ((regEquivVertex n).symm.trans (kbCircuitUnitary n)).trans (regEquivVertex n)
  have hK : K (EuclideanSpace.single 0 1) =
      szegedyPhi (cyclicAvoidTransitionMat (2 ^ n) 1) 0 := by
    have h0 : (regEquivVertex n).symm (EuclideanSpace.single (0 : Fin (2 ^ n)) 1) =
        ket (fun _ : Fin n ↦ false) := (regEquivVertex n).symm_apply_eq.mpr (by
      rw [regEquivVertex_ket]; congr 1; exact Fin.ext (by simp))
    dsimp [K]; rw [h0, (kbCircuit_ket_zero hn).2, LinearIsometryEquiv.apply_symm_apply]
  have hUt (φ : QubitSpace (n + n)) :
      twoRegEquivEdge n (circuitUnitaryPrefix (fig7UtGates n) (fig7UtGates n).length φ) =
        lokeWangUt (2 ^ n) K (twoRegEquivEdge n φ) := by
    have hrev : circuitUnitaryPrefix ((kbCircuitGates n).reverse.map LinearIsometryEquiv.symm)
        ((kbCircuitGates n).reverse.map LinearIsometryEquiv.symm).length =
        (kbCircuitUnitary n).symm := LinearIsometryEquiv.ext fun u ↦ by
      have := circuitUnitaryPrefix_reverse_symm (kbCircuitGates n)
        ((kbCircuitUnitary n).symm u) le_rfl
      simp only [List.length_map, List.length_reverse, kbCircuitUnitary_def] at this ⊢
      rwa [LinearIsometryEquiv.apply_symm_apply, Nat.sub_self,
        circuitUnitaryPrefix_zero] at this
    have hKbInv (ψ' : QubitSpace (n + n)) :
        twoRegEquivEdge n
            (circuitUnitaryPrefix (fig7KbInvGates n) (fig7KbInvGates n).length ψ') =
          edgeProdUnitary (.refl ℂ _) K.symm (twoRegEquivEdge n ψ') := by
      rw [fig7KbInvGates, List.length_map, circuitUnitaryPrefix_map_liftReg2 _ le_rfl, hrev]
      simp [liftReg2Unitary, K, edgeProdUnitary_apply]; rfl
    rw [fig7UtGates_def, List.length_append, circuitUnitaryPrefix_append_add, hKbInv,
      fig7ShiftDec_eq_ctrlRightShift, lokeWangUt_apply]
  have hUtAdj (φ : QubitSpace (n + n)) :
      twoRegEquivEdge n (circuitUnitaryPrefix (fig7UtAdjGates n) (fig7UtAdjGates n).length φ) =
        (lokeWangUt (2 ^ n) K).symm (twoRegEquivEdge n φ) := by
    have hKb (ψ' : QubitSpace (n + n)) :
        twoRegEquivEdge n (circuitUnitaryPrefix (fig7KbGates n) (fig7KbGates n).length ψ') =
          edgeProdUnitary (.refl ℂ _) K (twoRegEquivEdge n ψ') := by
      rw [fig7KbGates, List.length_map, circuitUnitaryPrefix_map_liftReg2 _ le_rfl]
      simp [liftReg2Unitary, K, kbCircuitUnitary_def]
    rw [fig7UtAdjGates_def, List.length_append, circuitUnitaryPrefix_append_add,
      fig7ShiftInc_eq_ctrlRightShift_symm, hKb, lokeWangUt_symm_apply]
  rw [fig7WalkGates_def, List.length_append, circuitUnitaryPrefix_append_add, List.length_append,
    circuitUnitaryPrefix_append_add, List.length_append, circuitUnitaryPrefix_append_add,
    fig7Swap_eq_szegedySwap, hUtAdj, fig7DBlock_eq_neg_reflectZero hn, hUt, map_neg, map_neg]
  have hdiff := szegedyDiffuser_eq_lokeWangUt_conj
    (fun k : Fin (2 ^ n) ↦ if 1 ≤ k.1 then (((2 ^ n - 1 : ℕ) : ℝ))⁻¹ else 0) 0 K
    (by simpa [cyclicAvoidTransitionMat_def] using hK)
  rw [← cyclicAvoidTransitionMat_def] at hdiff; rw [szegedyWalk_apply, hdiff]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]

end Papers.arxiv_2104_11396
