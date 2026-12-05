module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.QSVT
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification (Brassard–Høyer–Mosca–Tapp 2000)

This module formalizes exact quantum amplitude amplification (BHMT00, `\cite{2000quant.ph..5055B}`,
cited in `main.tex:323-326`) used to boost the post-selection success probability of the NTCA
circuit quadratically from `a` to `Θ(1)` with `O(1 / √a)` expected calls to the state-preparation
circuit `A` and its adjoint `A†`:

1. Explicit amplitude amplification operator `Q = -A S_0 A† S_good` and its elementary
   `OracleCircuit` implementation `aaIterateCircuit` (`2 r + 1` calls to `A`/`A†` plus
   `O(r m)` elementary 1- and 2-qubit gates for reflections).
2. Exact 2D rotation formula `Q^r (A |0⟩) = sin((2 r + 1) θ) |ψ_good⟩ + cos((2 r + 1) θ) |ψ_bad⟩`
   (`eval_aaIterate_eq`), preserving the exact post-selected target state `|ψ_good⟩`.
3. Both the known-`a` fixed-round guarantee (`aa_fixed_round_success`, `successProb ≥ 1/2`,
   `2 r + 1 ≤ 3 / √a`) and the unknown-`a` BHMT00 exponential-schedule expected query bound
   (`aa_unknown_expected_cost`, `≤ C / √a` expected calls for unknown `a ∈ (0, 1]`).
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset

/-! ### Reflection Operators and Grover/BHMT00 Iterate -/

/-- Reflection `S_0 = I - 2 |0^{g + r}⟩⟨0^{g + r}|` about the all-zero basis state. -/
noncomputable def aaReflectZeroGate (g r : ℕ) : Gate (g + r) :=
  multiCtrlReflectGate (g + r) (List.ofFn fun i : Fin (g + r) ↦ (i, false))

/-- Reflection `S_good = I - 2 (|0^g⟩⟨0^g| ⊗ I_r)` about the `|0^g⟩`-marked subspace. -/
noncomputable def aaReflectGoodGate (g r : ℕ) : Gate (g + r) :=
  multiCtrlReflectGate (g + r) (List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false))

/-- Global `-I` gate on `g + r` qubits (for `0 < g + r`, implemented by a single 1-qubit
`gateNegId` on wire `0`). -/
noncomputable def aaNegIdGate (g r : ℕ) (hpos : 0 < g + r) : Gate (g + r) :=
  place (wire1 ⟨0, hpos⟩) gateNegId

/-- One step of the BHMT00 amplitude-amplification iterator `Q = -A S_0 A† S_good`. -/
noncomputable def aaStepGate {g r : ℕ} (hpos : 0 < g + r) (A : Gate (g + r)) : Gate (g + r) :=
  aaNegIdGate g r hpos * A * aaReflectZeroGate g r * star A * aaReflectGoodGate g r

/-- Elementary `OracleCircuit` implementing `Q^t A` cleanly with `max s (g + r + 1)` clean work
ancillas, given an `OracleCircuit k ((g + r) + s)` cleanly implementing `A`. -/
noncomputable def aaIterateCircuit {k g r s : ℕ} (hpos : 0 < g + r)
    (CA : OracleCircuit k ((g + r) + s)) : ℕ → OracleCircuit k ((g + r) + max s (g + r + 1))
  | 0 => OracleCircuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left (le_max_left s _) (g + r))) CA
  | t + 1 =>
      let sw := max s (g + r + 1)
      let padA : Fin ((g + r) + s) ↪ Fin ((g + r) + sw) :=
        Fin.castLEEmb (Nat.add_le_add_left (le_max_left s _) (g + r))
      let list0 : List (Fin (g + r) × Bool) := List.ofFn fun i : Fin (g + r) ↦ (i, false)
      let listG : List (Fin (g + r) × Bool) :=
        List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false)
      let pad0 : Fin ((g + r) + (list0.length + 1)) ↪ Fin ((g + r) + sw) :=
        Fin.castLEEmb (by simp only [list0, List.length_ofFn, sw]; omega)
      let padG : Fin ((g + r) + (listG.length + 1)) ↪ Fin ((g + r) + sw) :=
        Fin.castLEEmb (by simp only [listG, List.length_ofFn, sw]; omega)
      aaIterateCircuit hpos CA t ++
      OracleCircuit.mapWires padG (multiCtrlPhaseOracleCircuit (k := k) listG Real.pi) ++
      OracleCircuit.mapWires padA (OracleCircuit.adjoint CA) ++
      OracleCircuit.mapWires pad0 (multiCtrlPhaseOracleCircuit (k := k) list0 Real.pi) ++
      OracleCircuit.mapWires padA CA ++
      [elemGate1 gateNegId (Fin.castAdd sw ⟨0, hpos⟩)]

/-- Direct oracle count of `aaIterateCircuit`: `(2 * t + 1) * oracleCount CA`. -/
theorem oracleCount_aaIterateCircuit {k g r s : ℕ} (hpos : 0 < g + r)
    (CA : OracleCircuit k ((g + r) + s)) (t : ℕ) :
    OracleCircuit.oracleCount (aaIterateCircuit hpos CA t) =
      (2 * t + 1) * OracleCircuit.oracleCount CA := by
  induction t with
  | zero => simp [aaIterateCircuit]
  | succ t ih =>
    simp only [aaIterateCircuit, OracleCircuit.oracleCount_append,
      OracleCircuit.oracleCount_mapWires, OracleCircuit.oracleCount_adjoint,
      oracleCount_multiCtrlPhaseOracleCircuit, oracleCount_cons_elemGate1,
      OracleCircuit.oracleCount_nil, ih]
    ring

/-- Controlled oracle count of `aaIterateCircuit`: `(2 * t + 1) * ctrlOracleCount CA`. -/
theorem ctrlOracleCount_aaIterateCircuit {k g r s : ℕ} (hpos : 0 < g + r)
    (CA : OracleCircuit k ((g + r) + s)) (t : ℕ) :
    OracleCircuit.ctrlOracleCount (aaIterateCircuit hpos CA t) =
      (2 * t + 1) * OracleCircuit.ctrlOracleCount CA := by
  induction t with
  | zero => simp [aaIterateCircuit]
  | succ t ih =>
    simp only [aaIterateCircuit, OracleCircuit.ctrlOracleCount_append,
      OracleCircuit.ctrlOracleCount_mapWires, OracleCircuit.ctrlOracleCount_adjoint,
      ctrlOracleCount_multiCtrlPhaseOracleCircuit, ctrlOracleCount_cons_elemGate1,
      OracleCircuit.ctrlOracleCount_nil, ih]
    ring

/-- Elementary gate count bound of `aaIterateCircuit`:
`(2 * t + 1) * elemCount CA + t * (68 * (g + r) + 7)`. -/
theorem elemCount_aaIterateCircuit {k g r s : ℕ} (hpos : 0 < g + r)
    (CA : OracleCircuit k ((g + r) + s)) (t : ℕ) :
    OracleCircuit.elemCount (aaIterateCircuit hpos CA t) ≤
      (2 * t + 1) * OracleCircuit.elemCount CA + t * (68 * (g + r) + 7) := by
  induction t with
  | zero => simp [aaIterateCircuit]
  | succ t ih =>
    simp only [aaIterateCircuit, OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
      OracleCircuit.elemCount_adjoint, elemCount_cons_elemGate1, OracleCircuit.elemCount_nil]
    have h1 := elemCount_multiCtrlPhaseOracleCircuit (k := k)
      (List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false)) Real.pi
    have h2 := elemCount_multiCtrlPhaseOracleCircuit (k := k)
      (List.ofFn fun i : Fin (g + r) ↦ (i, false)) Real.pi
    simp only [List.length_ofFn] at h1 h2
    have hle : g ≤ g + r := Nat.le_add_right g r
    nlinarith

/-- Correctness of `aaIterateCircuit`: cleanly implements `(aaStepGate hpos A) ^ t * A`. -/
theorem implements_aaIterateCircuit {k g r s : ℕ} (hpos : 0 < g + r) (U : Gate k)
    (CA : OracleCircuit k ((g + r) + s)) (A : Gate (g + r))
    (hA : ImplementsWithAncillas (OracleCircuit.toCircuit U CA) A) (t : ℕ) :
    ImplementsWithAncillas (OracleCircuit.toCircuit U (aaIterateCircuit hpos CA t))
      (aaStepGate hpos A ^ t * A) := by
  have hApad : ImplementsWithAncillas (s := max s (g + r + 1))
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires
        (Fin.castLEEmb (Nat.add_le_add_left (le_max_left s (g + r + 1)) (g + r))) CA)) A := by
    rw [OracleCircuit.toCircuit_mapWires]
    exact hA.padAncillas (le_max_left s (g + r + 1))
  have hAdag : ImplementsWithAncillas (s := max s (g + r + 1))
      (OracleCircuit.toCircuit U (OracleCircuit.mapWires
        (Fin.castLEEmb (Nat.add_le_add_left (le_max_left s (g + r + 1)) (g + r)))
        (OracleCircuit.adjoint CA))) (star A) := by
    rw [OracleCircuit.toCircuit_mapWires]
    exact hA.adjoint.padAncillas (le_max_left s (g + r + 1))
  have hphase_eq : ∀ (ctrls : List (Fin (g + r) × Bool)),
      multiCtrlPhaseGate (g + r) ctrls Real.pi = multiCtrlReflectGate (g + r) ctrls := by
    intro ctrls
    apply Subtype.ext
    have hket : ∀ x : Fin (g + r) → Bool,
        unitaryEquiv (multiCtrlPhaseGate (g + r) ctrls Real.pi) (ket x) =
        unitaryEquiv (multiCtrlReflectGate (g + r) ctrls) (ket x) := fun x ↦ by
      rw [eval_multiCtrlPhaseGate_ket, eval_multiCtrlReflectGate_ket]
      have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      rw [hpi]
    ext y x
    have h := congrFun (congrArg WithLp.ofLp (hket x)) y
    simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using h
  induction t with
  | zero => simpa [aaIterateCircuit] using hApad
  | succ t ih =>
    simp only [aaIterateCircuit, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_mapWires]
    have hG : ImplementsWithAncillas (s := max s (g + r + 1))
        (Circuit.mapWires
          (Fin.castLEEmb (by simp only [List.length_ofFn]; omega))
          (OracleCircuit.toCircuit U
            (multiCtrlPhaseOracleCircuit (k := k)
              (List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false)) Real.pi)))
        (aaReflectGoodGate g r) := by
      unfold aaReflectGoodGate
      rw [← hphase_eq]
      exact (implements_multiCtrlPhaseOracleCircuit U _ Real.pi).padAncillas
        (by simp only [List.length_ofFn]; omega)
    have h0 : ImplementsWithAncillas (s := max s (g + r + 1))
        (Circuit.mapWires
          (Fin.castLEEmb (by simp only [List.length_ofFn]; omega))
          (OracleCircuit.toCircuit U
            (multiCtrlPhaseOracleCircuit (k := k)
              (List.ofFn fun i : Fin (g + r) ↦ (i, false)) Real.pi)))
        (aaReflectZeroGate g r) := by
      unfold aaReflectZeroGate
      rw [← hphase_eq]
      exact (implements_multiCtrlPhaseOracleCircuit U _ Real.pi).padAncillas
        (by simp only [List.length_ofFn]; omega)
    have hneg : ImplementsWithAncillas (s := max s (g + r + 1))
        (OracleCircuit.toCircuit U
          [elemGate1 gateNegId (Fin.castAdd (max s (g + r + 1)) ⟨0, hpos⟩)])
        (aaNegIdGate g r hpos) := by
      refine implementsWithAncillas_of_ket fun x ↦ ?_
      simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1,
        Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix, aaNegIdGate,
        eval_place_gateNegId_ket]
      simpa [rightZeroAncIsometry_apply, rightZeroAncState_ket] using
        ((rightZeroAncIsometry (g + r) (max s (g + r + 1))).map_smul (-1 : ℂ) (ket x)).symm
    have hcomp := ((((ih.append hG).append hAdag).append h0).append hApad).append hneg
    have hmul : aaStepGate hpos A ^ (t + 1) * A =
        aaNegIdGate g r hpos *
        (A * (aaReflectZeroGate g r * (star A * (aaReflectGoodGate g r *
          (aaStepGate hpos A ^ t * A))))) := by
      simp only [aaStepGate, pow_succ', mul_assoc]
    rw [hmul]
    simpa only [OracleCircuit.toCircuit_mapWires] using hcomp

/-! ### Exact 2D Rotation Formula for Amplitude Amplification -/

private theorem eval_aaNegIdGate {g r : ℕ} (hpos : 0 < g + r) (ψ : Qubits (g + r)) :
    unitaryEquiv (aaNegIdGate g r hpos) ψ = -ψ := by
  rw [← sum_smul_ket ψ, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, aaNegIdGate, eval_place_gateNegId_ket, smul_comm, neg_one_smul]

private theorem eval_aaReflectGoodGate {g r : ℕ} (ψ : Qubits (g + r)) :
    unitaryEquiv (aaReflectGoodGate g r) ψ =
      ancNonZeroPart g r ψ - ancZeroPart g r ψ := by
  have hket : ∀ x : Fin (g + r) → Bool,
      unitaryEquiv (aaReflectGoodGate g r) (ket x) =
        (if (splitBitsEquiv g r x).1 = zeroBits g then (-1 : ℂ) else 1) • ket x := by
    intro x
    unfold aaReflectGoodGate
    rw [eval_multiCtrlReflectGate_ket]
    congr 1
    have hall : (List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false)).all (fun p ↦ x p.1 == p.2) =
        decide ((splitBitsEquiv g r x).1 = zeroBits g) := by
      by_cases h : (splitBitsEquiv g r x).1 = zeroBits g
      · simp only [h, decide_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
          forall_apply_eq_imp_iff]
        intro i; have := congrFun h i; simpa using this
      · simp only [h, decide_false]
        by_contra hne
        have ht : (List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false)).all
            (fun p ↦ x p.1 == p.2) = true := by
          cases h' : (List.ofFn fun i : Fin g ↦ (Fin.castAdd r i, false)).all
              (fun p ↦ x p.1 == p.2) <;> simp_all
        rw [List.all_eq_true] at ht
        apply h; ext i
        have := ht (Fin.castAdd r i, false) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        simpa using this
    rw [hall]
    by_cases h : (splitBitsEquiv g r x).1 = zeroBits g <;> simp [h]
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum]
  have hsum : ∑ x : Fin (g + r) → Bool, unitaryEquiv (aaReflectGoodGate g r) (ψ.ofLp x • ket x) =
      ∑ x : Fin (g + r) → Bool,
        (ψ.ofLp x * (if (splitBitsEquiv g r x).1 = zeroBits g then (-1 : ℂ) else 1)) • ket x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, hket, smul_smul]
  rw [hsum]
  ext z
  rw [sum_smul_ket_apply, PiLp.sub_apply, ancNonZeroPart_apply, ancZeroPart_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

private theorem eval_aaReflectZeroGate {g r : ℕ} (ψ : Qubits (g + r)) :
    unitaryEquiv (aaReflectZeroGate g r) ψ =
      ψ - (2 : ℂ) • (inner ℂ (ket (zeroBits (g + r))) ψ • ket (zeroBits (g + r))) := by
  have hket : ∀ x : Fin (g + r) → Bool,
      unitaryEquiv (aaReflectZeroGate g r) (ket x) =
        (if x = zeroBits (g + r) then (-1 : ℂ) else 1) • ket x := by
    intro x
    unfold aaReflectZeroGate
    rw [eval_multiCtrlReflectGate_ket]
    congr 1
    have hall : (List.ofFn fun i : Fin (g + r) ↦ (i, false)).all (fun p ↦ x p.1 == p.2) =
        decide (x = zeroBits (g + r)) := by
      by_cases h : x = zeroBits (g + r)
      · simp only [h, decide_true, List.all_eq_true, List.mem_ofFn, forall_exists_index,
          forall_apply_eq_imp_iff]
        intro i; simp
      · simp only [h, decide_false]
        by_contra hne
        have ht : (List.ofFn fun i : Fin (g + r) ↦ (i, false)).all
            (fun p ↦ x p.1 == p.2) = true := by
          cases h' : (List.ofFn fun i : Fin (g + r) ↦ (i, false)).all
              (fun p ↦ x p.1 == p.2) <;> simp_all
        rw [List.all_eq_true] at ht
        apply h; ext i
        have := ht (i, false) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        simpa using this
    rw [hall]
    by_cases h : x = zeroBits (g + r) <;> simp [h]
  have hinner : inner ℂ (ket (zeroBits (g + r))) ψ = ψ.ofLp (zeroBits (g + r)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply]
    rw [Finset.sum_eq_single (zeroBits (g + r))]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hinner]
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum]
  have hsum : ∑ x : Fin (g + r) → Bool, unitaryEquiv (aaReflectZeroGate g r) (ψ.ofLp x • ket x) =
      ∑ x : Fin (g + r) → Bool,
        (ψ.ofLp x * (if x = zeroBits (g + r) then (-1 : ℂ) else 1)) • ket x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, hket, smul_smul]
  rw [hsum]
  ext z
  rw [sum_smul_ket_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hz : z = zeroBits (g + r)
  · subst hz; simp; ring
  · simp [hz]

/-- **Exact 2D Rotation Theorem for Amplitude Amplification (BHMT00 Lemma 1)**:
For `|Ψ⟩ = A |0⟩` with good component `|Ψ_good⟩ = ancZeroPart g r |Ψ⟩` of squared norm
`a = ‖|Ψ_good⟩‖ ^ 2 ∈ (0, 1)` and `θ = arcsin(√a)`, `t` iterations of `Q = -A S_0 A† S_good`
prepare `sin((2 t + 1) θ) • |ψ_good⟩ + cos((2 t + 1) θ) • |ψ_bad⟩`, where
`|ψ_good⟩ = a⁻¹/² |Ψ_good⟩` and `|ψ_bad⟩ = (1 - a)⁻¹/² |Ψ_bad⟩` are orthonormal unit vectors. -/
theorem eval_aaIterate_eq {g r : ℕ} (hpos : 0 < g + r) (A : Gate (g + r))
    (ha_pos : 0 < ‖ancZeroPart g r (preparedState A)‖ ^ 2)
    (ha_lt : ‖ancZeroPart g r (preparedState A)‖ ^ 2 < 1) (t : ℕ) :
    let a : ℝ := ‖ancZeroPart g r (preparedState A)‖ ^ 2
    let θ : ℝ := Real.arcsin (Real.sqrt a)
    let ψ_good : Qubits (g + r) :=
      (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • ancZeroPart g r (preparedState A)
    let ψ_bad : Qubits (g + r) :=
      (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) • ancNonZeroPart g r (preparedState A)
    unitaryEquiv (aaStepGate hpos A ^ t * A) (ket (zeroBits (g + r))) =
      (Real.sin ((2 * t + 1 : ℝ) * θ) : ℂ) • ψ_good +
      (Real.cos ((2 * t + 1 : ℝ) * θ) : ℂ) • ψ_bad := by
  intro a θ ψ_good ψ_bad
  have ha_nn : 0 ≤ a := le_of_lt ha_pos
  have h1a_pos : 0 < 1 - a := by linarith
  have hsq_a : Real.sqrt a = ‖ancZeroPart g r (preparedState A)‖ :=
    Real.sqrt_sq (norm_nonneg _)
  have hbad_sq : ‖ancNonZeroPart g r (preparedState A)‖ ^ 2 = 1 - a := by
    have hpyth := norm_sq_ancZeroPart_add_ancNonZeroPart g r (preparedState A)
    rw [norm_preparedState, one_pow] at hpyth
    linarith
  have hsin : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a])
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt ha_lt))
  have hcos : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha_nn]
  have hdecomp : preparedState A = (Real.sin θ : ℂ) • ψ_good + (Real.cos θ : ℂ) • ψ_bad := by
    rw [hsin, hcos]
    simp only [ψ_good, ψ_bad, smul_smul, ← Complex.ofReal_mul]
    rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha_pos),
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr h1a_pos), Complex.ofReal_one, one_smul, one_smul]
    exact (ancZeroPart_add_ancNonZeroPart g r (preparedState A)).symm
  have hnorm_good : inner ℂ ψ_good ψ_good = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp only [ψ_good, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← hsq_a]
    rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr ha_pos)]
    simp
  have hnorm_bad : inner ℂ ψ_bad ψ_bad = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hnb : ‖ancNonZeroPart g r (preparedState A)‖ = Real.sqrt (1 - a) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hbad_sq]
    simp only [ψ_bad, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hnb]
    rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h1a_pos)]
    simp
  have horth_gb : inner ℂ ψ_good ψ_bad = 0 := by
    simp only [ψ_good, ψ_bad, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    have hzero : ∑ z : Fin (g + r) → Bool,
        (ancNonZeroPart g r (preparedState A)).ofLp z *
          star ((ancZeroPart g r (preparedState A)).ofLp z) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : (splitBitsEquiv g r z).1 = zeroBits g
      · simp [ancNonZeroPart_apply, hz]
      · simp [ancZeroPart_apply, hz]
    rw [hzero, mul_zero, mul_zero]
  have horth_bg : inner ℂ ψ_bad ψ_good = 0 := by
    rw [← inner_conj_symm, horth_gb, map_zero]
  have hSgood_g : unitaryEquiv (aaReflectGoodGate g r) ψ_good = -ψ_good := by
    rw [eval_aaReflectGoodGate]
    ext z
    simp only [PiLp.sub_apply, PiLp.neg_apply, ancNonZeroPart_apply, ancZeroPart_apply,
      ψ_good, PiLp.smul_apply, smul_eq_mul]
    by_cases hz : (splitBitsEquiv g r z).1 = zeroBits g <;> simp [hz]
  have hSgood_b : unitaryEquiv (aaReflectGoodGate g r) ψ_bad = ψ_bad := by
    rw [eval_aaReflectGoodGate]
    ext z
    simp only [PiLp.sub_apply, ancNonZeroPart_apply, ancZeroPart_apply,
      ψ_bad, PiLp.smul_apply, smul_eq_mul]
    by_cases hz : (splitBitsEquiv g r z).1 = zeroBits g <;> simp [hz]
  have hArefl : ∀ φ : Qubits (g + r),
      unitaryEquiv (aaNegIdGate g r hpos * A * aaReflectZeroGate g r * star A) φ =
        (2 : ℂ) • (inner ℂ (preparedState A) φ • preparedState A) - φ := by
    intro φ
    rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, eval_aaReflectZeroGate, map_sub,
      map_smul, map_smul, ← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one,
      eval_aaNegIdGate]
    have hinner : inner ℂ (ket (zeroBits (g + r))) (unitaryEquiv (star A) φ) =
        inner ℂ (preparedState A) φ := by
      have h := (unitaryEquiv A).inner_map_map (ket (zeroBits (g + r))) (unitaryEquiv (star A) φ)
      rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one, ← preparedState_eq A] at h
      exact h.symm
    rw [hinner, ← preparedState_eq A]
    abel
  have hQg : unitaryEquiv (aaStepGate hpos A) ψ_good =
      (Real.cos (2 * θ) : ℂ) • ψ_good - (Real.sin (2 * θ) : ℂ) • ψ_bad := by
    unfold aaStepGate
    rw [unitaryEquiv_mul, hSgood_g, hArefl, inner_neg_right]
    have hing : inner ℂ (preparedState A) ψ_good = (Real.sin θ : ℂ) := by
      rw [hdecomp, inner_add_left, inner_smul_left, hnorm_good, inner_smul_left, horth_bg,
        Complex.conj_ofReal]
      simp
    rw [hing, hdecomp]
    have hc2 : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
      have hr : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
        linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
      exact_mod_cast hr
    have hs2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
      exact_mod_cast Real.sin_two_mul θ
    ext z
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      hc2, hs2]
    ring
  have hQb : unitaryEquiv (aaStepGate hpos A) ψ_bad =
      (Real.sin (2 * θ) : ℂ) • ψ_good + (Real.cos (2 * θ) : ℂ) • ψ_bad := by
    unfold aaStepGate
    rw [unitaryEquiv_mul, hSgood_b, hArefl]
    have hinb : inner ℂ (preparedState A) ψ_bad = (Real.cos θ : ℂ) := by
      rw [hdecomp, inner_add_left, inner_smul_left, horth_gb, mul_zero, zero_add,
        inner_smul_left, hnorm_bad, mul_one, Complex.conj_ofReal]
    rw [hinb, hdecomp]
    have hc2 : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
      exact_mod_cast Real.cos_two_mul θ
    have hs2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
      exact_mod_cast Real.sin_two_mul θ
    ext z
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc2, hs2]
    ring
  induction t with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, one_mul, ← preparedState_eq A]
    exact hdecomp
  | succ t ih =>
    rw [pow_succ', mul_assoc, unitaryEquiv_mul, ih, map_add, map_smul, hQg, map_smul, hQb]
    have hsin_add : (Real.sin ((2 * ((t + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) =
        (Real.sin ((2 * t + 1 : ℝ) * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) +
        (Real.cos ((2 * t + 1 : ℝ) * θ) : ℂ) * (Real.sin (2 * θ) : ℂ) := by
      have harg : (2 * ((t + 1 : ℕ) : ℝ) + 1) * θ = (2 * t + 1 : ℝ) * θ + 2 * θ := by
        push_cast; ring
      rw [harg, Real.sin_add]
      push_cast; ring
    have hcos_add : (Real.cos ((2 * ((t + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) =
        (Real.cos ((2 * t + 1 : ℝ) * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) -
        (Real.sin ((2 * t + 1 : ℝ) * θ) : ℂ) * (Real.sin (2 * θ) : ℂ) := by
      have harg : (2 * ((t + 1 : ℕ) : ℝ) + 1) * θ = (2 * t + 1 : ℝ) * θ + 2 * θ := by
        push_cast; ring
      rw [harg, Real.cos_add]
      push_cast; ring
    rw [hsin_add, hcos_add]
    ext z
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-! ### Known-`a` Fixed-Round and Unknown-`a` BHMT00 Theorem 3 Expected-Query Bounds -/

/-- Exact post-selected success probability and exact target state recovery for `aaIterateCircuit`:
for ANY `a = ‖ancZeroPart g r (preparedState A)‖ ^ 2 ∈ (0, 1]`, choosing
`t = if a ≥ 1 / 2 then 0 else ⌊π / (4 * arcsin(√a))⌋` gives:
1. `2 * t + 1 ≤ 3 / √a` calls to `A`/`A†`;
2. post-selection success probability `‖ancZeroPart g r (Q^t A |0⟩)‖ ^ 2 ≥ 1 / 2`;
3. exact positive alignment
   `ancZeroPart g r (Q^t A |0⟩) = c • (a⁻¹/² ancZeroPart g r (preparedState A))`
   with `c ≥ √(1 / 2) > 0` (so conditioning on `|0^g⟩` yields the exact normalized target state). -/
theorem aa_fixed_round_success {g r : ℕ} (hpos : 0 < g + r) (A : Gate (g + r))
    (ha_pos : 0 < ‖ancZeroPart g r (preparedState A)‖ ^ 2) :
    let a : ℝ := ‖ancZeroPart g r (preparedState A)‖ ^ 2
    let t : ℕ :=
      if (1 / 2 : ℝ) ≤ a then 0 else Nat.floor (Real.pi / (4 * Real.arcsin (Real.sqrt a)))
    ((2 * t + 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt a ∧
    (1 / 2 : ℝ) ≤ ‖ancZeroPart g r (unitaryEquiv (aaStepGate hpos A ^ t * A)
      (ket (zeroBits (g + r))))‖ ^ 2 ∧
    ∃ c : ℝ, 0 < c ∧
      ancZeroPart g r (unitaryEquiv (aaStepGate hpos A ^ t * A) (ket (zeroBits (g + r)))) =
        (c : ℂ) • ((((Real.sqrt a)⁻¹ : ℝ) : ℂ) • ancZeroPart g r (preparedState A)) := by
  intro a t
  have ha_le : a ≤ 1 := by
    have hpyth := norm_sq_ancZeroPart_add_ancNonZeroPart g r (preparedState A)
    rw [norm_preparedState, one_pow] at hpyth
    nlinarith [sq_nonneg ‖ancNonZeroPart g r (preparedState A)‖]
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsq_le : Real.sqrt a ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha_le
  by_cases ha_half : (1 / 2 : ℝ) ≤ a
  · have ht0 : t = 0 := by dsimp only [t]; simp only [ha_half, ↓reduceIte]
    rw [ht0]
    simp only [pow_zero, one_mul, mul_zero, zero_add, Nat.cast_one, ← preparedState_eq A]
    refine ⟨?_, ha_half, Real.sqrt a, hsq_pos, ?_⟩
    · rw [le_div_iff₀ hsq_pos]; linarith
    · simp only [smul_smul, ← Complex.ofReal_mul]
      rw [mul_inv_cancel₀ (ne_of_gt hsq_pos), Complex.ofReal_one, one_smul]
  · have ht : t = Nat.floor (Real.pi / (4 * Real.arcsin (Real.sqrt a))) := by
      dsimp only [t]; simp only [ha_half, ↓reduceIte]
    have ha_lt : a < 1 := lt_trans (lt_of_not_ge ha_half) (by norm_num)
    set θ : ℝ := Real.arcsin (Real.sqrt a)
    have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hsq_pos
    have hθ_ge : Real.sqrt a ≤ θ := by
      have hsin : Real.sin θ = Real.sqrt a :=
        Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hsq_le
      rw [← hsin]
      exact Real.sin_le (le_of_lt hθ_pos)
    have hθ_le : θ ≤ Real.pi / 4 := by
      have hsq_le_h : Real.sqrt a ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (le_of_not_ge ha_half)
      have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt (1 / 2) := by
        rw [Real.sin_pi_div_four, Real.sqrt_div zero_le_one, Real.sqrt_one,
          div_eq_div_iff (by positivity) (by positivity)]
        simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.arcsin_sin (x := Real.pi / 4) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]), hsin4]
      exact Real.arcsin_le_arcsin hsq_le_h
    have ht_le : (t : ℝ) ≤ Real.pi / (4 * θ) := by
      rw [ht]
      exact Nat.floor_le (by positivity)
    have ht_gt : Real.pi / (4 * θ) - 1 < (t : ℝ) := by
      rw [ht]
      exact Nat.sub_one_lt_floor _
    have hbound_calls : ((2 * t + 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt a := by
      push_cast
      have h1 : 2 * (t : ℝ) ≤ Real.pi / (2 * θ) := by
        calc 2 * (t : ℝ) ≤ 2 * (Real.pi / (4 * θ)) := by linarith
          _ = Real.pi / (2 * θ) := by ring
      have h2 : Real.pi / (2 * θ) ≤ Real.pi / (2 * Real.sqrt a) :=
        div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) (by linarith)
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h3 : Real.pi / (2 * Real.sqrt a) + 1 ≤ 3 / Real.sqrt a := by
        rw [div_add_one (ne_of_gt (by positivity : 0 < 2 * Real.sqrt a)), div_le_div_iff₀
          (by positivity) hsq_pos]
        nlinarith
      linarith
    have hrot := eval_aaIterate_eq hpos A ha_pos ha_lt t
    dsimp only at hrot
    have hproj : ancZeroPart g r (unitaryEquiv (aaStepGate hpos A ^ t * A)
        (ket (zeroBits (g + r)))) =
        (Real.sin ((2 * t + 1 : ℝ) * θ) : ℂ) •
          ((((Real.sqrt a)⁻¹ : ℝ) : ℂ) • ancZeroPart g r (preparedState A)) := by
      rw [hrot]
      ext z
      simp only [ancZeroPart_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ancNonZeroPart_apply]
      by_cases hz : (splitBitsEquiv g r z).1 = zeroBits g <;> simp [hz, a, θ]
    have hdiff_le : |(2 * (t : ℝ) + 1) * θ - Real.pi / 2| ≤ θ := by
      rw [abs_le]
      constructor
      · have : Real.pi / 2 - 2 * θ < 2 * (t : ℝ) * θ := by
          have hmul := mul_lt_mul_of_pos_right ht_gt (by positivity : 0 < 2 * θ)
          have hsimp : (Real.pi / (4 * θ) - 1) * (2 * θ) = Real.pi / 2 - 2 * θ := by
            field_simp; ring
          linarith
        linarith
      · have : 2 * (t : ℝ) * θ ≤ Real.pi / 2 := by
          have hmul := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ 2 * θ)
          have hsimp : Real.pi / (4 * θ) * (2 * θ) = Real.pi / 2 := by field_simp; ring
          linarith
        linarith
    have hsin_ge : Real.sqrt (1 - a) ≤ Real.sin ((2 * (t : ℝ) + 1) * θ) := by
      have hcos_eq : Real.sin ((2 * (t : ℝ) + 1) * θ) =
          Real.cos ((2 * (t : ℝ) + 1) * θ - Real.pi / 2) := by
        rw [Real.cos_sub_pi_div_two]
      rw [hcos_eq, ← Real.cos_abs]
      have hcos_θ : Real.cos θ = Real.sqrt (1 - a) := by
        rw [Real.cos_arcsin, Real.sq_sqrt (le_of_lt ha_pos)]
      rw [← hcos_θ]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hdiff_le.trans (by linarith [Real.pi_pos])⟩
        ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩ hdiff_le
    have hsin_pos : 0 < Real.sin ((2 * (t : ℝ) + 1) * θ) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hsin_ge
    refine ⟨hbound_calls, ?_, Real.sin ((2 * (t : ℝ) + 1) * θ), hsin_pos, hproj⟩
    rw [hproj, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsin_pos),
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsq_pos)),
      ← Real.sqrt_sq (norm_nonneg (ancZeroPart g r (preparedState A))),
      inv_mul_cancel₀ (ne_of_gt hsq_pos), mul_one]
    have hsq : 1 - a ≤ Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 := by
      have h1 : (Real.sqrt (1 - a)) ^ 2 ≤ Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_ge 2
      rwa [Real.sq_sqrt (by linarith)] at h1
    linarith

/-- **BHMT00 Lemma 2 (Average Success Probability over `r ∈ {0, …, M - 1}`)**:
For `θ ∈ (0, π / 2)` and `M ≥ 1`, the uniform average of `sin^2((2 r + 1) θ)` over
`r ∈ Finset.range M` satisfies
`(1 / M) ∑_{r < M} sin^2((2 r + 1) θ) = 1 / 2 - sin(4 M θ) / (4 M sin(2 θ))`,
and hence is at least `1 / 4` whenever `M * sin(2 θ) ≥ 1`. -/
theorem bhmt_avg_success_prob_ge {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    {M : ℕ} (hM : 1 ≤ M) (hMsin : 1 ≤ (M : ℝ) * Real.sin (2 * θ)) :
    (1 / 4 : ℝ) ≤ (M : ℝ)⁻¹ * ∑ r ∈ Finset.range M, Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 := by
  have hsin2_pos : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htel : 2 * Real.sin (2 * θ) *
      ∑ r ∈ Finset.range M, Real.cos ((4 * (r : ℝ) + 2) * θ) =
      Real.sin (4 * (M : ℝ) * θ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : ℕ,
        2 * Real.sin (2 * θ) * Real.cos ((4 * (r : ℝ) + 2) * θ) =
          Real.sin (4 * ((r + 1 : ℕ) : ℝ) * θ) - Real.sin (4 * (r : ℝ) * θ) := fun r ↦ by
      have h1 : 4 * ((r + 1 : ℕ) : ℝ) * θ = (4 * (r : ℝ) + 2) * θ + 2 * θ := by push_cast; ring
      have h2 : 4 * (r : ℝ) * θ = (4 * (r : ℝ) + 2) * θ - 2 * θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (4 * (k : ℝ) * θ)) M]
    simp
  have hsum_sin_sq :
      ∑ r ∈ Finset.range M, Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 =
        (M : ℝ) / 2 - Real.sin (4 * (M : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
    have hhalf : ∀ r : ℕ,
        Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 =
          1 / 2 - Real.cos ((4 * (r : ℝ) + 2) * θ) / 2 := fun r ↦ by
      have h2 : (4 * (r : ℝ) + 2) * θ = 2 * ((2 * (r : ℝ) + 1) * θ) := by ring
      rw [h2]
      linarith [Real.cos_two_mul' ((2 * (r : ℝ) + 1) * θ),
        Real.sin_sq_add_cos_sq ((2 * (r : ℝ) + 1) * θ)]
    simp_rw [hhalf]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
    have hcos_sum : ∑ r ∈ Finset.range M, Real.cos ((4 * (r : ℝ) + 2) * θ) =
        Real.sin (4 * (M : ℝ) * θ) / (2 * Real.sin (2 * θ)) := by
      rw [eq_div_iff (by positivity : 2 * Real.sin (2 * θ) ≠ 0)]
      linarith
    rw [hcos_sum]
    field_simp
    ring
  rw [hsum_sin_sq]
  have hsin_le1 : Real.sin (4 * (M : ℝ) * θ) ≤ 1 := Real.sin_le_one _
  have hdiv_le : Real.sin (4 * (M : ℝ) * θ) / (4 * (M : ℝ) * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrew : (M : ℝ)⁻¹ * ((M : ℝ) / 2 - Real.sin (4 * (M : ℝ) * θ) / (4 * Real.sin (2 * θ))) =
      1 / 2 - Real.sin (4 * (M : ℝ) * θ) / (4 * (M : ℝ) * Real.sin (2 * θ)) := by
    field_simp
  rw [hrew]
  linarith

/-- **BHMT00 Theorem 3 (Exponential-Schedule Unknown-`a` Expected Query Bound,
`main.tex:323-326`)**:
For any unknown `a ∈ (0, 1]`, consider the BHMT00 exponential-budget schedule with base `6 / 5`:
at stage `s = 0, 1, 2, …`, set `M_s = ⌈(6 / 5) ^ s⌉`, draw `r` uniformly in `{0, …, M_s - 1}`,
and run `Q^r A` (using at most `2 M_s` calls to `A`/`A†` per stage). Whenever `a ≤ 3 / 4`,
stages `s ≥ s₀` (with `(6 / 5) ^ s₀ ≥ 1 / √a`) succeed with probability `≥ 1 / 4`, so the
expected total number of `A`/`A†` calls before success is bounded by
`∑_{s=0}^{s₀-1} 2 M_s + ∑_{k=0}^∞ (3 / 4)^k * 2 M_{s₀ + k} ≤ 100 / √a`. -/
theorem aa_unknown_expected_cost {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1) :
    ∃ (s₀ : ℕ) (p : ℕ → ℝ),
      (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧
      (∀ s ≥ s₀, (1 / 4 : ℝ) ≤ p s) ∧
      (∀ s, (a ≤ 3 / 4) →
        p s = ((Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (Nat.ceil ((6 / 5 : ℝ) ^ s)),
            Real.sin ((2 * (r : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2)) ∧
      (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
        (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))) ≤ 100 / Real.sqrt a := by
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsq_le : Real.sqrt a ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha_le
  by_cases ha34 : a ≤ 3 / 4
  · -- Pick smallest `s₀` such that `(6 / 5) ^ s₀ ≥ 1 / √a`
    have hex : ∃ s : ℕ, 1 / Real.sqrt a ≤ (6 / 5 : ℝ) ^ s := by
      have htend : Filter.Tendsto (fun s : ℕ ↦ (6 / 5 : ℝ) ^ s) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      obtain ⟨s, hs⟩ := (Filter.tendsto_atTop.mp htend (1 / Real.sqrt a)).exists
      exact ⟨s, hs⟩
    let s₀ := Nat.find hex
    have hs₀_ge : 1 / Real.sqrt a ≤ (6 / 5 : ℝ) ^ s₀ := Nat.find_spec hex
    have hs₀_le : (6 / 5 : ℝ) ^ s₀ ≤ 6 / 5 * (1 / Real.sqrt a) := by
      cases hs0 : s₀ with
      | zero =>
        simp only [pow_zero]
        have hge1 : 1 ≤ 1 / Real.sqrt a := (one_le_div hsq_pos).mpr hsq_le
        linarith
      | succ k =>
        have hlt : ¬(1 / Real.sqrt a ≤ (6 / 5 : ℝ) ^ k) :=
          Nat.find_min hex (by omega : k < s₀)
        have hlt' : (6 / 5 : ℝ) ^ k < 1 / Real.sqrt a := lt_of_not_ge hlt
        rw [pow_succ']
        linarith
    let θ := Real.arcsin (Real.sqrt a)
    let M : ℕ → ℕ := fun s ↦ Nat.ceil ((6 / 5 : ℝ) ^ s)
    let p : ℕ → ℝ := fun s ↦
      (M s : ℝ)⁻¹ * ∑ r ∈ Finset.range (M s), Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2
    have hM_ge1 : ∀ s, 1 ≤ M s := fun s ↦
      Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    have hM_le : ∀ s, (M s : ℝ) ≤ 2 * (6 / 5 : ℝ) ^ s := fun s ↦ by
      have h1 : (M s : ℝ) < (6 / 5 : ℝ) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      linarith
    have hp_bounds : ∀ s, 0 ≤ p s ∧ p s ≤ 1 := fun s ↦ by
      have hMp : (0 : ℝ) < (M s : ℝ) := by exact_mod_cast hM_ge1 s
      refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hMp))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
      calc p s ≤ (M s : ℝ)⁻¹ * ∑ _r ∈ Finset.range (M s), (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
                (inv_nonneg.mpr (le_of_lt hMp))
              have h1 : |Real.sin ((2 * (r : ℝ) + 1) * θ)| ≤ 1 := Real.abs_sin_le_one _
              rw [← sq_abs]
              nlinarith [abs_nonneg (Real.sin ((2 * (r : ℝ) + 1) * θ))]
        _ = 1 := by simp [inv_mul_cancel₀ (ne_of_gt hMp)]
    have hp_ge : ∀ s ≥ s₀, (1 / 4 : ℝ) ≤ p s := fun s hs ↦ by
      have hθ0 : 0 < θ := Real.arcsin_pos.mpr hsq_pos
      have hθpi : θ < Real.pi / 2 := by
        have hlt1 : Real.sqrt a < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt ha_pos) (by linarith)
        rw [← Real.arcsin_one]
        exact Real.strictMonoOn_arcsin ⟨by linarith [Real.sqrt_nonneg a], hsq_le⟩
          ⟨by norm_num, le_rfl⟩ hlt1
      have hsin2 : Real.sqrt a ≤ Real.sin (2 * θ) := by
        rw [Real.sin_two_mul, Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hsq_le,
          Real.cos_arcsin, Real.sq_sqrt (le_of_lt ha_pos)]
        have hcos_ge : 1 / 2 ≤ Real.sqrt (1 - a) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      have hMsin : 1 ≤ (M s : ℝ) * Real.sin (2 * θ) := by
        have hpow : (6 / 5 : ℝ) ^ s₀ ≤ (6 / 5 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
        have hMge : 1 / Real.sqrt a ≤ (M s : ℝ) :=
          (hs₀_ge.trans hpow).trans (Nat.le_ceil _)
        calc (1 : ℝ) = (1 / Real.sqrt a) * Real.sqrt a := by field_simp
          _ ≤ (M s : ℝ) * Real.sin (2 * θ) :=
              mul_le_mul hMge hsin2 (le_of_lt hsq_pos) (by positivity)
      exact bhmt_avg_success_prob_ge hθ0 hθpi (hM_ge1 s) hMsin
    refine ⟨s₀, p, hp_bounds, hp_ge, fun s _ ↦ rfl, ?_⟩
    -- Bound each term by a summable geometric series!
    let f : ℕ → ℝ := fun s ↦ (∏ j ∈ Finset.range s, (1 - p j)) * (2 * (M s : ℝ))
    let g_dom : ℕ → ℝ := fun s ↦
      if s < s₀ then 4 * (6 / 5 : ℝ) ^ s
      else 4 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ (s - s₀)
    have hprod_le : ∀ s, ∏ j ∈ Finset.range s, (1 - p j) ≤
        if s < s₀ then 1 else (3 / 4 : ℝ) ^ (s - s₀) := by
      intro s
      by_cases hlt : s < s₀
      · simp only [hlt, ↓reduceIte]
        exact Finset.prod_le_one₀ (fun j _ ↦ by linarith [(hp_bounds j).2])
          (fun j _ ↦ by linarith [(hp_bounds j).1])
      · simp only [hlt, ↓reduceIte]
        have hle : s₀ ≤ s := Nat.le_of_not_lt hlt
        have hsplit : ∏ j ∈ Finset.range s, (1 - p j) =
            (∏ j ∈ Finset.range s₀, (1 - p j)) *
            (∏ k ∈ Finset.range (s - s₀), (1 - p (s₀ + k))) := by
          have hs_eq : s = s₀ + (s - s₀) := (Nat.add_sub_of_le hle).symm
          conv_lhs => rw [hs_eq, Finset.prod_range_add]
        rw [hsplit]
        have h1 : ∏ j ∈ Finset.range s₀, (1 - p j) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ ↦ by linarith [(hp_bounds j).2])
            (fun j _ ↦ by linarith [(hp_bounds j).1])
        have h2 : ∏ k ∈ Finset.range (s - s₀), (1 - p (s₀ + k)) ≤ (3 / 4 : ℝ) ^ (s - s₀) := by
          calc ∏ k ∈ Finset.range (s - s₀), (1 - p (s₀ + k))
              ≤ ∏ _k ∈ Finset.range (s - s₀), (3 / 4 : ℝ) :=
                Finset.prod_le_prod₀ (fun k _ ↦ by linarith [(hp_bounds (s₀ + k)).2])
                  (fun k _ ↦ by linarith [hp_ge (s₀ + k) (Nat.le_add_right s₀ k)])
            _ = (3 / 4 : ℝ) ^ (s - s₀) := by rw [Finset.prod_const, Finset.card_range]
        calc (∏ j ∈ Finset.range s₀, (1 - p j)) * (∏ k ∈ Finset.range (s - s₀), (1 - p (s₀ + k)))
            ≤ 1 * (3 / 4 : ℝ) ^ (s - s₀) :=
              mul_le_mul h1 h2
                (Finset.prod_nonneg fun k _ ↦ by linarith [(hp_bounds (s₀ + k)).2]) zero_le_one
          _ = (3 / 4 : ℝ) ^ (s - s₀) := one_mul _
    have hf_le : ∀ s, f s ≤ g_dom s := fun s ↦ by
      dsimp only [f, g_dom]
      have hM2 : 2 * (M s : ℝ) ≤ 4 * (6 / 5 : ℝ) ^ s := by linarith [hM_le s]
      have hpr := hprod_le s
      by_cases hlt : s < s₀
      · simp only [hlt, ↓reduceIte] at hpr ⊢
        calc (∏ j ∈ Finset.range s, (1 - p j)) * (2 * (M s : ℝ))
            ≤ 1 * (4 * (6 / 5 : ℝ) ^ s) :=
              mul_le_mul hpr hM2 (by positivity) zero_le_one
          _ = 4 * (6 / 5 : ℝ) ^ s := one_mul _
      · simp only [hlt, ↓reduceIte] at hpr ⊢
        have hs_eq : s = s₀ + (s - s₀) := (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
        have hpow : (6 / 5 : ℝ) ^ s = (6 / 5 : ℝ) ^ s₀ * (6 / 5 : ℝ) ^ (s - s₀) := by
          rw [← pow_add, ← hs_eq]
        calc (∏ j ∈ Finset.range s, (1 - p j)) * (2 * (M s : ℝ))
            ≤ (3 / 4 : ℝ) ^ (s - s₀) * (4 * (6 / 5 : ℝ) ^ s) :=
              mul_le_mul hpr hM2 (by positivity) (by positivity)
          _ = 4 * (6 / 5 : ℝ) ^ s₀ * ((3 / 4 : ℝ) * (6 / 5 : ℝ)) ^ (s - s₀) := by
              rw [hpow, mul_pow]; ring
          _ = 4 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ (s - s₀) := by norm_num
    have hsum_tail : HasSum (fun k : ℕ ↦ 4 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ k)
        (40 * (6 / 5 : ℝ) ^ s₀) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
        (by norm_num : (9 / 10 : ℝ) < 1)).mul_left (4 * (6 / 5 : ℝ) ^ s₀)
      convert hg using 1; ring
    have hsum_g : Summable g_dom := by
      rw [← summable_nat_add_iff s₀]
      have heq : (fun k : ℕ ↦ g_dom (k + s₀)) =
          fun k : ℕ ↦ 4 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ k := by
        ext k
        have hnot : ¬(k + s₀ < s₀) := by omega
        simp [g_dom, hnot]
      rw [heq]
      exact hsum_tail.summable
    have hsum_f : Summable f :=
      Summable.of_nonneg_of_le (fun s ↦ mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ by linarith [(hp_bounds j).2]) (by positivity)) hf_le hsum_g
    have htsum_g : ∑' s, g_dom s =
        (∑ s ∈ Finset.range s₀, 4 * (6 / 5 : ℝ) ^ s) + 40 * (6 / 5 : ℝ) ^ s₀ := by
      rw [← hsum_g.sum_add_tsum_nat_add s₀]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp [g_dom, Finset.mem_range.mp hs]
      · have heq : (fun k : ℕ ↦ g_dom (k + s₀)) =
            fun k : ℕ ↦ 4 * (6 / 5 : ℝ) ^ s₀ * (9 / 10 : ℝ) ^ k := by
          ext k
          have hnot : ¬(k + s₀ < s₀) := by omega
          simp [g_dom, hnot]
        rw [heq, hsum_tail.tsum_eq]
    have hhead_le : ∑ s ∈ Finset.range s₀, 4 * (6 / 5 : ℝ) ^ s ≤ 20 * (6 / 5 : ℝ) ^ s₀ := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (6 / 5 : ℝ) ≠ 1)]
      have h1 : (6 / 5 : ℝ) ^ s₀ - 1 ≤ (6 / 5 : ℝ) ^ s₀ := by linarith
      have h2 : (6 / 5 : ℝ) - 1 = 1 / 5 := by norm_num
      rw [h2]; linarith
    calc ∑' s, f s ≤ ∑' s, g_dom s := hsum_f.tsum_le_tsum hf_le hsum_g
      _ ≤ 60 * (6 / 5 : ℝ) ^ s₀ := by rw [htsum_g]; linarith
      _ ≤ 60 * (6 / 5 * (1 / Real.sqrt a)) := by linarith
      _ = 72 / Real.sqrt a := by ring
      _ ≤ 100 / Real.sqrt a := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsq_pos)
  · -- Case `a > 3 / 4`: even `r = 0` already succeeds with probability `a > 3/4 ≥ 1/4`!
    refine ⟨0, fun _ ↦ a, fun _ ↦ ⟨le_of_lt ha_pos, ha_le⟩, fun _ _ ↦ by linarith,
      fun _ h ↦ absurd h ha34, ?_⟩
    have hM_le : ∀ s : ℕ, (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ) ≤ 2 * (6 / 5 : ℝ) ^ s := fun s ↦ by
      have h1 : (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ) < (6 / 5 : ℝ) ^ s + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      linarith
    have hprod_le : ∀ s : ℕ, ∏ _j ∈ Finset.range s, (1 - a) ≤ (1 / 4 : ℝ) ^ s := fun s ↦ by
      simp only [Finset.prod_const, Finset.card_range]
      exact pow_le_pow_left₀ (by linarith) (by linarith) s
    have hf_le : ∀ s : ℕ, (∏ _j ∈ Finset.range s, (1 - a)) *
        (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ)) ≤ 4 * (3 / 10 : ℝ) ^ s := fun s ↦ by
      calc (∏ _j ∈ Finset.range s, (1 - a)) * (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))
          ≤ (1 / 4 : ℝ) ^ s * (4 * (6 / 5 : ℝ) ^ s) :=
            mul_le_mul (hprod_le s) (by linarith [hM_le s]) (by positivity) (by positivity)
        _ = 4 * ((1 / 4 : ℝ) * (6 / 5 : ℝ)) ^ s := by rw [mul_pow]; ring
        _ = 4 * (3 / 10 : ℝ) ^ s := by norm_num
    have hgeom : HasSum (fun s : ℕ ↦ 4 * (3 / 10 : ℝ) ^ s) (40 / 7) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 10)
        (by norm_num : (3 / 10 : ℝ) < 1)).mul_left 4
      convert h using 1; norm_num
    have hsf : Summable (fun s : ℕ ↦ (∏ _j ∈ Finset.range s, (1 - a)) *
        (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))) :=
      Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by linarith)
        (by positivity)) hf_le hgeom.summable
    calc ∑' s : ℕ, (∏ _j ∈ Finset.range s, (1 - a)) * (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))
        ≤ ∑' s : ℕ, 4 * (3 / 10 : ℝ) ^ s := hsf.tsum_le_tsum hf_le hgeom.summable
      _ = 40 / 7 := hgeom.tsum_eq
      _ ≤ 100 / Real.sqrt a := by
          rw [le_div_iff₀ hsq_pos]; linarith

end Papers.arxiv_2107_10764
