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

public import Papers.arxiv_2107_10764.NTCACircuitBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex `5`-Ancilla NTCA Preparation Circuit (Fig. 3, `\label{statwithgarb}`)

This module builds the complete `5`-ancilla Fig. 3 preparation unitary and black-box oracle circuit
for complex NTCA on arbitrary `0 < N₁ ≤ 2^n` amplitudes (`main.tex:290-349`), proving exact
post-selection amplitudes and success probability without approximation leakage.

## Main results

* `Papers.«arxiv-2107.10764».exists_ntca_prep_circuit`: exact `5`-ancilla Fig. 3 preparation
  unitary & circuit for `Eq. \label{statwithgarb}` and `Eq. \label{eq:partial_NTCA}`.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-- **Complex `5`-Ancilla Fig. 3 State-Preparation Theorem (`\label{statwithgarb}` &
`\label{eq:partial_NTCA}`, `main.tex:290-349`)**:
Given an `n`-qubit oracle `U`, `0 < N₁ ≤ 2^n`, scaling `γ_eff > 0`, and degree-`≤ d` complex
polynomials `P', Q'` with `‖P'(x)‖ ≤ γ_eff` and `‖Q'(x)‖ ≤ γ_eff` on `[-1, 1]`, there exists a
unitary `U_prep` on `5 + (2 * n + 1)` qubits implemented cleanly with `n + 6` work ancillas by an
explicit oracle circuit `C_prep` using `0` direct `U` calls, `≤ 4 * (max d 1) + 2`
`ctrl-U`/`ctrl-U†` calls, and `≤ (max d 1) * (300 * n + 12500)` elementary 1- and 2-qubit gates,
such that the `|0^5⟩`-ancilla component of `U_prep |0⟩` equals Eq. (`\label{statwithgarb}`) /
(`\label{eq:partial_NTCA}`) **exactly**. -/
theorem exists_ntca_prep_circuit {n N₁ d : ℕ} (hN₁0 : 0 < N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (U : Gate n) {γ_eff : ℝ} (hγ : 0 < γ_eff)
    (P' Q' : ℂ[X]) (hdegP : P'.natDegree ≤ d) (hdegQ : Q'.natDegree ≤ d)
    (hbdP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ)‖ ≤ γ_eff)
    (hbdQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (x : ℂ)‖ ≤ γ_eff) :
    ∃ (U_prep : Gate (5 + (2 * n + 1)))
      (C_prep : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C_prep) U_prep ∧
      ancZeroPart 5 (2 * n + 1) (preparedState U_prep) =
        (((8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin N₁,
            (P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
              Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)) •
            ket (zeroAncEmbed 5 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) ∧
      ‖ancZeroPart 5 (2 * n + 1) (preparedState U_prep)‖ ^ 2 =
        (64 * γ_eff ^ 2 * (N₁ : ℝ))⁻¹ *
          ∑ j : Fin N₁,
            ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
              Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2 ∧
      OracleCircuit.oracleCount C_prep = 0 ∧
      OracleCircuit.ctrlOracleCount C_prep ≤ 4 * (max d 1) + 2 ∧
      OracleCircuit.elemCount C_prep ≤ (max d 1) * (300 * n + 12500) := by
  let m : ℕ := max d 1 - 1
  have hm1 : m + 1 = max d 1 := by omega
  let P_sc : ℂ[X] := C (((4 * γ_eff : ℝ)⁻¹ : ℂ)) * P'
  let Q_sc : ℂ[X] := C (((4 * γ_eff : ℝ)⁻¹ : ℂ)) * Q'
  have hPsc_deg : P_sc.natDegree ≤ m + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hdegP.trans (by omega))
  have hQsc_deg : Q_sc.natDegree ≤ m + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (hdegQ.trans (by omega))
  have hPsc_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P_sc.eval (x : ℂ)‖ ≤ 1 / 4 := fun x hx ↦ by
    simp only [P_sc, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * γ_eff)]
    have h1 := hbdP x hx
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hQsc_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q_sc.eval (x : ℂ)‖ ≤ 1 / 4 := fun x hx ↦ by
    simp only [Q_sc, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * γ_eff)]
    have h1 := hbdQ x hx
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨bigP, φP, ΨP, hschedP⟩ := exists_qsvt_complex_schedule P_sc hPsc_deg hPsc_bd
  obtain ⟨bigQ, φQ, ΨQ, hschedQ⟩ := exists_qsvt_complex_schedule Q_sc hQsc_deg hQsc_bd
  let w3 : (Fin 3 → Bool) → ℂ := fun p ↦ if p 0 then Complex.I else 1
  have hw3 : ∀ p, ‖w3 p‖ = 1 := fun p ↦ by simp only [w3]; split_ifs <;> simp
  let V_P : (Fin 3 → Bool) → Gate (1 + (2 * n + 1)) := fun p ↦
    qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U false)) (ΨP p) *
    (if p 1 = bigP then bcaGtildeGate n U false else 1) *
    projPhaseGate 1 (2 * n + 1) (φP p)
  let V_Q : (Fin 3 → Bool) → Gate (1 + (2 * n + 1)) := fun p ↦
    qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U true)) (ΨQ p) *
    (if p 1 = bigQ then bcaGtildeGate n U true else 1) *
    projPhaseGate 1 (2 * n + 1) (φQ p)
  let U_P : Gate (1 + 3 + (2 * n + 1)) :=
    lcuHadamardGate 1 3 (2 * n + 1) * selectGate 1 3 (2 * n + 1) V_P *
    lcuWeightGate 1 3 (2 * n + 1) w3 hw3 * lcuHadamardGate 1 3 (2 * n + 1)
  let U_Q : Gate (1 + 3 + (2 * n + 1)) :=
    lcuHadamardGate 1 3 (2 * n + 1) * selectGate 1 3 (2 * n + 1) V_Q *
    lcuWeightGate 1 3 (2 * n + 1) w3 hw3 * lcuHadamardGate 1 3 (2 * n + 1)
  have hHre_norm : ‖bcaHermOp n U false‖ ≤ 1 := by
    rw [← blockExtract_bcaGtildeGate n U false, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact l2OpNorm_blockExtract_gate_le_one 1 (2 * n + 1) _
  have hHim_norm : ‖bcaHermOp n U true‖ ≤ 1 := by
    rw [← blockExtract_bcaGtildeGate n U true, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact l2OpNorm_blockExtract_gate_le_one 1 (2 * n + 1) _
  have hUP_be : blockExtract (1 + 3) (2 * n + 1) (U_P : Matrix _ _ ℂ) =
      Polynomial.aeval (bcaHermOp n U false) P_sc := by
    have h := hschedP (bcaGtildeGate n U false) (bcaHermOp n U false)
      (bcaHermOp_isHermitian n U false) hHre_norm (isBlockEncoding_bcaGtildeGate n U false)
    simp only [zero_div, Real.sqrt_zero, mul_zero, inv_one, Complex.ofReal_one, one_smul] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm
  have hUQ_be : blockExtract (1 + 3) (2 * n + 1) (U_Q : Matrix _ _ ℂ) =
      Polynomial.aeval (bcaHermOp n U true) Q_sc := by
    have h := hschedQ (bcaGtildeGate n U true) (bcaHermOp n U true)
      (bcaHermOp_isHermitian n U true) hHim_norm (isBlockEncoding_bcaGtildeGate n U true)
    simp only [zero_div, Real.sqrt_zero, mul_zero, inv_one, Complex.ofReal_one, one_smul] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm
  let φ_PQ : (Fin 4 → Bool) → ℝ :=
    fun q ↦ if q 0 then φQ (fun i ↦ q i.succ) else φP (fun i ↦ q i.succ)
  let Ψ_PQ : (Fin 4 → Bool) → Fin (m + 1) → ℝ :=
    fun q i ↦ if q 0 then ΨQ (fun r ↦ q r.succ) i else ΨP (fun r ↦ q r.succ) i
  let V_PQ : (Fin 4 → Bool) → Gate (1 + (2 * n + 1)) :=
    fun q ↦ if q 0 then V_Q (fun i ↦ q i.succ) else V_P (fun i ↦ q i.succ)
  let M_PQ : Gate (5 + (2 * n + 1)) :=
    place (ntcaInner4Emb n) (lcuHadamardGate 1 3 (2 * n + 1)) *
    selectGate 1 4 (2 * n + 1) V_PQ *
    place (ntcaInner4Emb n) (lcuWeightGate 1 3 (2 * n + 1) w3 hw3) *
    place (ntcaInner4Emb n) (lcuHadamardGate 1 3 (2 * n + 1))
  let U_unif : Gate n := (OracleCircuit.toCircuit U (uniformSuperposCircuit N₁ n hN₁)).matrix
  let H_bPQ : Gate (5 + (2 * n + 1)) := place (wire1 ⟨1, by omega⟩) Gate.hadamard
  let W_ctrl : Gate (5 + (2 * n + 1)) := place (ntcaWEmb n) (ntcaSharedWGate n U)
  let U_prep : Gate (5 + (2 * n + 1)) :=
    H_bPQ * star W_ctrl * M_PQ * W_ctrl * H_bPQ * place (ntcaAdEmb n) U_unif
  let cUnif : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    OracleCircuit.mapWires ((ntcaAdEmb n).trans (Fin.castAddEmb (n + 6)))
      (uniformSuperposCircuit (k := n) N₁ n hN₁)
  let cHbPQ : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    [elemGate1 Gate.hadamard (Fin.castAdd (n + 6) ⟨1, by omega⟩)]
  let cW : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    OracleCircuit.mapWires ((ntcaWEmb n).trans (Fin.castAddEmb (n + 6))) (ntcaSharedWCircuit n)
  let cH3 : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    OracleCircuit.mapWires ((ntcaInner4Emb n).trans (Fin.castAddEmb (n + 6)))
      (lcuHadamardCircuit (k := n) 1 3 (2 * n + 1))
  let cS2 : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    [elemGate1 gateS (Fin.castAdd (n + 6) ⟨2, by omega⟩)]
  let cPh : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    OracleCircuit.mapWires (embedWithAnc (by omega : 4 + 1 + 1 ≤ n + 6)
      (Function.Embedding.refl (Fin (5 + (2 * n + 1)))))
      (selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) φ_PQ)
  let cBigP : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    OracleCircuit.mapWires (embedWithAnc (by omega : 2 + n + 3 ≤ n + 6) (ntcaG2Emb n))
      (multiCtrlBcaGtildeCircuit 2 n
        (fun i ↦ match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => bigP) false)
  let cBigQ : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    OracleCircuit.mapWires (embedWithAnc (by omega : 2 + n + 3 ≤ n + 6) (ntcaG2Emb n))
      (multiCtrlBcaGtildeCircuit 2 n
        (fun i ↦ match i with | ⟨0, _⟩ => true | ⟨1, _⟩ => bigQ) true)
  let cLoop : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) := ntcaQsvtLoopCircuit n m Ψ_PQ
  let C_prep : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)) :=
    cUnif ++ cHbPQ ++ cW ++ cH3 ++ cS2 ++ cPh ++ cBigP ++ cBigQ ++ cLoop ++ cH3 ++
    OracleCircuit.adjoint cW ++ cHbPQ
  -- Clean implementation of every subcircuit
  have hUnif_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cUnif)
      (place (ntcaAdEmb n) U_unif) :=
    implementsWithAncillas_embed_zero (ntcaAdEmb n) U rfl
  have hHbPQ_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cHbPQ) H_bPQ := by
    refine implementsWithAncillas_of_ket fun x ↦ ?_
    simp only [cHbPQ, H_bPQ, OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
      toPlacedGate_elemGate1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
      PlacedGate.matrix, eval_place_hadamard_ket]
    have hbit : rightZeroAncEmbed (5 + (2 * n + 1)) (n + 6) x
        (Fin.castAdd (n + 6) ⟨1, by omega⟩) = x ⟨1, by omega⟩ := by
      rw [rightZeroAncEmbed_castAdd]
    have hupd : ∀ b : Bool,
        Function.update (rightZeroAncEmbed (5 + (2 * n + 1)) (n + 6) x)
          (Fin.castAdd (n + 6) ⟨1, by omega⟩) b =
        rightZeroAncEmbed (5 + (2 * n + 1)) (n + 6)
          (Function.update x ⟨1, by omega⟩ b) := fun b ↦ by
      ext j
      refine Fin.addCases (fun r ↦ ?_) (fun t ↦ ?_) j
      · by_cases hr : r = ⟨1, by omega⟩
        · subst hr
          rw [Function.update_self, rightZeroAncEmbed_castAdd, Function.update_self]
        · have hne : Fin.castAdd (n + 6) r ≠ Fin.castAdd (n + 6) ⟨1, by omega⟩ :=
            fun h ↦ hr (Fin.castAdd_injective _ _ h)
          rw [Function.update_of_ne hne, rightZeroAncEmbed_castAdd,
            rightZeroAncEmbed_castAdd, Function.update_of_ne hr]
      · have hne : Fin.natAdd (5 + (2 * n + 1)) t ≠ Fin.castAdd (n + 6) ⟨1, by omega⟩ :=
          fun h ↦ by
            have hv := congrArg Fin.val h
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        rw [Function.update_of_ne hne, rightZeroAncEmbed_natAdd, rightZeroAncEmbed_natAdd]
    rw [hbit, hupd false, hupd true, ← rightZeroAncIsometry_apply, map_add, map_smul, map_smul,
      rightZeroAncIsometry_apply, rightZeroAncIsometry_apply, rightZeroAncState_ket,
      rightZeroAncState_ket]
  have hW_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cW) W_ctrl :=
    implementsWithAncillas_embed_zero (ntcaWEmb n) U (matrix_ntcaSharedWCircuit n U)
  have hWadj_impl : ImplementsWithAncillas
      (OracleCircuit.toCircuit U (OracleCircuit.adjoint cW)) (star W_ctrl) := hW_impl.adjoint
  have hH3_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cH3)
      (place (ntcaInner4Emb n) (lcuHadamardGate 1 3 (2 * n + 1))) :=
    implementsWithAncillas_embed_zero (ntcaInner4Emb n) U
      (matrix_lcuHadamardCircuit U 1 3 (2 * n + 1))
  have hS2_gate : place (wire1 (⟨2, by omega⟩ : Fin (5 + (2 * n + 1)))) gateS =
      place (ntcaInner4Emb n) (lcuWeightGate 1 3 (2 * n + 1) w3 hw3) := by
    apply Subtype.ext; ext y x
    have h1 : (place (wire1 (⟨2, by omega⟩ : Fin (5 + (2 * n + 1)))) gateS : Matrix _ _ ℂ) y x =
        if y = x then (if x ⟨2, by omega⟩ then Complex.I else 1) else 0 := by
      have h := congrFun (congrArg WithLp.ofLp (eval_place_gateS_ket (⟨2, by omega⟩ :
        Fin (5 + (2 * n + 1))) x)) y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      rw [h]; cases x ⟨2, by omega⟩ <;> simp [ket_apply]
    rw [h1, place_apply, lcuWeightGate_apply]
    dsimp only [w3]
    rw [lcuSplitEquiv_fst]
    have h2_eq : (x ∘ ntcaInner4Emb n) (lcuWire 1 3 (2 * n + 1) 0) = x ⟨2, by omega⟩ := by
      simp only [Function.comp_apply]
      congr 1; apply Fin.ext
      simp
    rw [h2_eq]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [hyx, ↓reduceIte]
      by_cases hoff : ∀ j, (¬∃ i, ntcaInner4Emb n i = j) → y j = x j
      · have hne : y ∘ ntcaInner4Emb n ≠ x ∘ ntcaInner4Emb n := fun heq ↦ hyx (funext fun j ↦ by
          by_cases hj : ∃ i, ntcaInner4Emb n i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun heq i
          · exact hoff j hj)
        simp only [eq_true hoff, hne, ↓reduceIte]
      · simp only [eq_false hoff, ↓reduceIte]
  have hS2_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cS2)
      (place (ntcaInner4Emb n) (lcuWeightGate 1 3 (2 * n + 1) w3 hw3)) := by
    rw [← hS2_gate]
    refine implementsWithAncillas_of_ket fun x ↦ ?_
    simp only [cS2, OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
      toPlacedGate_elemGate1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
      PlacedGate.matrix, eval_place_gateS_ket]
    have hbit : rightZeroAncEmbed (5 + (2 * n + 1)) (n + 6) x
        (Fin.castAdd (n + 6) ⟨2, by omega⟩) = x ⟨2, by omega⟩ := by
      rw [rightZeroAncEmbed_castAdd]
    rw [hbit]
    cases x ⟨2, by omega⟩
    · simp [rightZeroAncState_ket]
    · simp only [↓reduceIte, ← rightZeroAncIsometry_apply]
      rw [map_smul, rightZeroAncIsometry_apply, rightZeroAncState_ket]
  have hPh_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cPh)
      (selectGate 1 4 (2 * n + 1) (fun q ↦ projPhaseGate 1 (2 * n + 1) (φ_PQ q))) := by
    have h := implementsWithAncillas_embed_oracle (by omega : 4 + 1 + 1 ≤ n + 6)
      (Function.Embedding.refl (Fin (5 + (2 * n + 1)))) U
      (implements_selectProjPhaseCircuit U 1 4 (2 * n + 1) φ_PQ)
    rwa [place_refl_eq] at h
  have hBigP_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cBigP)
      (selectGate 1 4 (2 * n + 1) (fun q ↦
        if q 0 = false ∧ q 2 = bigP then bcaGtildeGate n U false else 1)) := by
    rw [← place_ntcaG2Emb_eq_selectGate n U false bigP false]
    exact implementsWithAncillas_embed_oracle (by omega : 2 + n + 3 ≤ n + 6) (ntcaG2Emb n) U
      (implements_multiCtrlBcaGtildeCircuit 2 n _ U false)
  have hBigQ_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U cBigQ)
      (selectGate 1 4 (2 * n + 1) (fun q ↦
        if q 0 = true ∧ q 2 = bigQ then bcaGtildeGate n U true else 1)) := by
    rw [← place_ntcaG2Emb_eq_selectGate n U true bigQ true]
    exact implementsWithAncillas_embed_oracle (by omega : 2 + n + 3 ≤ n + 6) (ntcaG2Emb n) U
      (implements_multiCtrlBcaGtildeCircuit 2 n _ U true)
  have hLoop_impl := implements_ntcaQsvtLoopCircuit n U m Ψ_PQ
  have hsel_eq :
      selectGate 1 4 (2 * n + 1) (fun q ↦
        qsvtDefParityGate 1 (2 * n + 1) (star (bcaGtildeGate n U (q 0))) (Ψ_PQ q)) *
      selectGate 1 4 (2 * n + 1) (fun q ↦
        if q 0 = true ∧ q 2 = bigQ then bcaGtildeGate n U true else 1) *
      selectGate 1 4 (2 * n + 1) (fun q ↦
        if q 0 = false ∧ q 2 = bigP then bcaGtildeGate n U false else 1) *
      selectGate 1 4 (2 * n + 1) (fun q ↦ projPhaseGate 1 (2 * n + 1) (φ_PQ q)) =
      selectGate 1 4 (2 * n + 1) V_PQ := by
    rw [selectGate_mul, selectGate_mul, selectGate_mul]
    congr 1; funext q
    cases hq0 : q 0 <;> simp [V_PQ, V_P, V_Q, Ψ_PQ, φ_PQ, hq0, mul_assoc]
  have hC_impl : ImplementsWithAncillas (OracleCircuit.toCircuit U C_prep) U_prep := by
    have hmid := (((hPh_impl.append hBigP_impl).append hBigQ_impl).append hLoop_impl)
    have hmid' : ImplementsWithAncillas
        (OracleCircuit.toCircuit U (cPh ++ cBigP ++ cBigQ ++ cLoop))
        (selectGate 1 4 (2 * n + 1) V_PQ) := by
      simp only [OracleCircuit.toCircuit_append]
      rw [← hsel_eq]
      simpa only [mul_assoc] using hmid
    have hMPQ : ImplementsWithAncillas
        (OracleCircuit.toCircuit U
          (cH3 ++ cS2 ++ (cPh ++ cBigP ++ cBigQ ++ cLoop) ++ cH3)) M_PQ := by
      rw [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
        OracleCircuit.toCircuit_append]
      simpa only [M_PQ, mul_assoc] using ((hH3_impl.append hS2_impl).append hmid').append hH3_impl
    have hall :=
      ((((hUnif_impl.append hHbPQ_impl).append hW_impl).append hMPQ).append hWadj_impl).append
        hHbPQ_impl
    simpa only [C_prep, U_prep, OracleCircuit.toCircuit_append, List.append_assoc, mul_assoc] using
      hall
  -- Exact matrix action of `M_PQ` and `W_ctrl`
  have hMPQ_mat := ntca_ctrlPQ_action n U_P U_Q V_P V_Q w3 hw3 rfl rfl
  have hW_mat : ∀ (y x : Fin (5 + (2 * n + 1)) → Bool),
      (W_ctrl : Matrix _ _ ℂ) y x =
        if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          if (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n y).2).1 =
              (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n x).2).1 then
            (bcaWGate n U (ntcaSplitPQ n x).1 : Matrix _ _ ℂ)
              (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n y).2).2
              (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n x).2).2
          else 0
        else 0 := by
    intro y x
    simp only [W_ctrl, place_apply, ntcaSharedWGate_apply]
    have hx0 : (x ∘ ntcaWEmb n) 0 = (ntcaSplitPQ n x).1 := by
      have h0 : (0 : Fin (1 + (2 * n + 1))) = Fin.castAdd (2 * n + 1) 0 := rfl
      rw [Function.comp_apply, h0, ntcaWEmb_castAdd, ntcaSplitPQ_fst]
    have hcomp1 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
        (splitBitsEquiv 1 (2 * n + 1) (z ∘ ntcaWEmb n)).1 0 = (ntcaSplitPQ n z).1 := fun z ↦ by
      simp
    have hiff : (∀ j, (¬∃ i, ntcaWEmb n i = j) → y j = x j) ∧
        (splitBitsEquiv 1 (2 * n + 1) (y ∘ ntcaWEmb n)).1 =
          (splitBitsEquiv 1 (2 * n + 1) (x ∘ ntcaWEmb n)).1 ↔
        (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 ∧
        (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n y).2).1 =
          (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n x).2).1 := by
      constructor
      · rintro ⟨hoff, h0⟩
        refine ⟨by have h := congrFun h0 0; rwa [hcomp1 y, hcomp1 x] at h, funext fun i ↦ ?_⟩
        have hnot : ¬∃ r, ntcaWEmb n r = ntcaInner4Emb n (Fin.castAdd (2 * n + 1) i) := by
          rintro ⟨r, hr⟩; revert hr
          refine Fin.addCases (fun t h ↦ ?_) (fun t h ↦ ?_) r
          · rw [ntcaWEmb_castAdd] at h
            have hv := congrArg Fin.val h
            simp only [ntcaInner4Emb_val, Fin.val_castAdd] at hv
            split_ifs at hv; omega
          · rw [ntcaWEmb_natAdd] at h
            have hv := congrArg Fin.val h
            simp only [ntcaInner4Emb_val, Fin.val_natAdd, Fin.val_castAdd] at hv
            split_ifs at hv <;> omega
        simpa using hoff _ hnot
      · rintro ⟨h1, h4⟩
        refine ⟨fun j hj ↦ ?_, funext fun i ↦ by
          rw [Subsingleton.elim i 0, hcomp1 y, hcomp1 x]; exact h1⟩
        have hj_lt : j.1 < 5 := by
          by_contra hge
          exact hj ⟨Fin.natAdd 1 ⟨j.1 - 5, by omega⟩, by
            rw [ntcaWEmb_natAdd]; exact Fin.ext (by simp; omega)⟩
        have hj_ne1 : j.1 ≠ 1 := fun h1' ↦ hj ⟨Fin.castAdd (2 * n + 1) 0, by
          rw [ntcaWEmb_castAdd]; exact Fin.ext h1'.symm⟩
        by_cases hj0 : j.1 = 0
        · have hjeq : j = ntcaInner4Emb n (Fin.castAdd (2 * n + 1) ⟨0, by omega⟩) :=
            Fin.ext (by simp [hj0])
          rw [hjeq]; simpa using congrFun h4 ⟨0, by omega⟩
        · have hjeq : j = ntcaInner4Emb n (Fin.castAdd (2 * n + 1) ⟨j.1 - 1, by omega⟩) := by
            have hne : j.1 - 1 ≠ 0 := by omega
            exact Fin.ext (by simp [hne]; omega)
          rw [hjeq]
          simpa only [splitBitsEquiv_fst, ntcaSplitPQ_snd] using
            congrFun h4 ⟨j.1 - 1, by omega⟩
    have hcomp2 : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
        (splitBitsEquiv 1 (2 * n + 1) (z ∘ ntcaWEmb n)).2 =
          (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n z).2).2 := fun z ↦ by
      ext r
      simp only [splitBitsEquiv_snd, Function.comp_apply, ntcaWEmb_natAdd, ntcaSplitPQ_snd]
      congr 1; apply Fin.ext
      simp; omega
    by_cases hc : (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 ∧
        (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n y).2).1 =
          (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n x).2).1
    · obtain ⟨hoff, h0⟩ := hiff.mpr hc
      simp only [eq_true hoff, h0, hc.1, hc.2, hcomp2, hx0, ↓reduceIte]
    · have hnot := hiff.not.mpr hc
      have hrhs : (if (ntcaSplitPQ n y).1 = (ntcaSplitPQ n x).1 then
          if (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n y).2).1 =
              (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n x).2).1 then
            (bcaWGate n U (ntcaSplitPQ n x).1 : Matrix _ _ ℂ)
              (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n y).2).2
              (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n x).2).2
          else 0 else 0) = 0 := by
        rcases not_and_or.mp hc with h1 | h4
        · simp only [h1, ↓reduceIte]
        · simp only [h4, ↓reduceIte, ite_self]
      rw [hrhs]
      by_cases hoff : ∀ j, (¬∃ i, ntcaWEmb n i = j) → y j = x j
      · have h0ne : (splitBitsEquiv 1 (2 * n + 1) (y ∘ ntcaWEmb n)).1 ≠
            (splitBitsEquiv 1 (2 * n + 1) (x ∘ ntcaWEmb n)).1 := fun h ↦ hnot ⟨hoff, h⟩
        simp only [eq_true hoff, h0ne, ↓reduceIte]
      · simp only [eq_false hoff, ↓reduceIte]
  -- Core eigenstate action of `star W_ctrl * M_PQ * W_ctrl`
  have hmid_entry : ∀ (b : Bool) (kBits : Fin n → Bool) (z : Fin (2 * n + 1) → Bool),
      ((star W_ctrl * M_PQ * W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ)
        ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) z))
        ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1)
          (bcaBits n kBits (zeroBits n) false))) =
      if z = bcaBits n kBits (zeroBits n) false then
        if b then Q_sc.eval (((preparedState U).ofLp kBits).im : ℂ)
        else P_sc.eval (((preparedState U).ofLp kBits).re : ℂ)
      else 0 := by
    intro b kBits z
    let u₀ : Fin (2 * n + 1) → Bool := bcaBits n kBits (zeroBits n) false
    let y0 := (ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) z)
    let x0 := (ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) u₀)
    have hW_ket : ∀ (v : Fin (2 * n + 1) → Bool),
        unitaryEquiv W_ctrl (ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) v))) =
        ∑ r : Fin (2 * n + 1) → Bool,
          (bcaWGate n U b : Matrix _ _ ℂ) r v •
            ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r)) := fun v ↦ by
      ext w
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hW_mat, Equiv.apply_symm_apply,
        splitBitsEquiv_zeroAncEmbed, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul]
      by_cases hwb : (ntcaSplitPQ n w).1 = b
      · by_cases hw4 : (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n w).2).1 = zeroBits 4
        · simp only [hwb, hw4, ↓reduceIte]
          have hw_eq : w = (ntcaSplitPQ n).symm
              (b, zeroAncEmbed 4 (2 * n + 1)
                (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n w).2).2) := by
            apply (ntcaSplitPQ n).injective
            rw [Equiv.apply_symm_apply]
            refine Prod.ext hwb ?_
            apply (splitBitsEquiv 4 (2 * n + 1)).injective
            rw [splitBitsEquiv_zeroAncEmbed]
            exact Prod.ext hw4 rfl
          rw [Finset.sum_eq_single (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n w).2).2
            (fun r _ hr ↦ by
              have hne : w ≠ (ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r) := by
                intro h; apply hr
                have h2 := congrArg
                  (fun u ↦ (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n u).2).2) h
                simpa [Equiv.apply_symm_apply, splitBitsEquiv_zeroAncEmbed] using h2.symm
              simp [hne]) (by simp)]
          simp only [eq_true hw_eq, ↓reduceIte]
        · simp only [hwb, hw4, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : w ≠ (ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r) := by
            intro h; apply hw4
            have h2 := congrArg (fun u ↦ (splitBitsEquiv 4 (2 * n + 1) (ntcaSplitPQ n u).2).1) h
            simpa [Equiv.apply_symm_apply, splitBitsEquiv_zeroAncEmbed] using h2
          simp [hne]
      · simp only [hwb, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : w ≠ (ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r) := by
          intro h; apply hwb
          have h2 := congrArg (fun u ↦ (ntcaSplitPQ n u).1) h
          simpa [Equiv.apply_symm_apply] using h2
        simp [hne]
    have hent : ((star W_ctrl * M_PQ * W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ) y0 x0 =
        inner ℂ (unitaryEquiv W_ctrl (ket y0))
          (unitaryEquiv M_PQ (unitaryEquiv W_ctrl (ket x0))) := by
      have h1 : ((star W_ctrl * M_PQ * W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ) y0 x0 =
          inner ℂ (ket y0) (unitaryEquiv (star W_ctrl * M_PQ * W_ctrl) (ket x0)) := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
          unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single y0 (fun _ _ h ↦ by simp [h]) (by simp)]
        simp
      rw [h1, unitaryEquiv_mul, unitaryEquiv_mul]
      have hadj := (unitaryEquiv W_ctrl).inner_map_map (ket y0)
        (unitaryEquiv (star W_ctrl) (unitaryEquiv M_PQ (unitaryEquiv W_ctrl (ket x0))))
      rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one] at hadj
      exact hadj.symm
    rw [hent, hW_ket z, hW_ket u₀, map_sum, sum_inner]
    have hMPQ_ket : ∀ r₁ r₂ : Fin (2 * n + 1) → Bool,
        inner ℂ (ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r₁)))
          (unitaryEquiv M_PQ (ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r₂)))) =
        (Polynomial.aeval (bcaHermOp n U b) (if b then Q_sc else P_sc)) r₁ r₂ := fun r₁ r₂ ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
        unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_eq_single ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r₁))
        (fun _ _ h ↦ by simp [h]) (by simp)]
      simp only [↓reduceIte, star_one, mul_one]
      rw [hMPQ_mat]
      simp only [Equiv.apply_symm_apply, ↓reduceIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [blockExtract_apply] using congrFun (congrFun hUP_be r₁) r₂
      · simp only [↓reduceIte]
        simpa [blockExtract_apply] using congrFun (congrFun hUQ_be r₁) r₂
    have hsum1 : ∑ r₁ : Fin (2 * n + 1) → Bool,
        inner ℂ ((bcaWGate n U b : Matrix _ _ ℂ) r₁ z •
          ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r₁)))
          (∑ r₂ : Fin (2 * n + 1) → Bool,
            unitaryEquiv M_PQ ((bcaWGate n U b : Matrix _ _ ℂ) r₂ u₀ •
              ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) r₂)))) =
        ∑ r₁ : Fin (2 * n + 1) → Bool, star ((bcaWGate n U b : Matrix _ _ ℂ) r₁ z) *
          (Polynomial.aeval (bcaHermOp n U b) (if b then Q_sc else P_sc) *ᵥ
            (bcaPsiState n U b kBits).ofLp) r₁ := by
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [inner_sum]
      simp only [map_smul, inner_smul_left, inner_smul_right, hMPQ_ket, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      have hpsi : (bcaPsiState n U b kBits).ofLp r₂ = (bcaWGate n U b : Matrix _ _ ℂ) r₂ u₀ := by
        simp only [bcaPsiState_eq, u₀, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hpsi, ← RCLike.star_def]; ring
    rw [hsum1]
    have heig := aeval_mulVec_of_eigenvec (bcaHermOp n U b) (bcaPsiState n U b kBits).ofLp _
      (bcaHermOp_eigenvec n U b kBits) (if b then Q_sc else P_sc)
    simp_rw [heig, Pi.smul_apply, smul_eq_mul]
    have hpsi : ∀ r₁, (bcaPsiState n U b kBits).ofLp r₁ = (bcaWGate n U b : Matrix _ _ ℂ) r₁ u₀ :=
      fun r₁ ↦ by
        simp only [bcaPsiState_eq, u₀, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hpsi]
    have hfac : (∑ r₁ : Fin (2 * n + 1) → Bool, star ((bcaWGate n U b : Matrix _ _ ℂ) r₁ z) *
        ((if b then Q_sc else P_sc).eval
          ((if b then ((preparedState U).ofLp kBits).im
            else ((preparedState U).ofLp kBits).re) : ℂ) *
          (bcaWGate n U b : Matrix _ _ ℂ) r₁ u₀)) =
        (if b then Q_sc else P_sc).eval
          ((if b then ((preparedState U).ofLp kBits).im
            else ((preparedState U).ofLp kBits).re) : ℂ) *
        ∑ r₁ : Fin (2 * n + 1) → Bool,
          star ((bcaWGate n U b : Matrix _ _ ℂ) r₁ z) * (bcaWGate n U b : Matrix _ _ ℂ) r₁ u₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ ↦ by ring
    rw [hfac]
    have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (bcaWGate n U b).2) z) u₀
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hunit
    rw [hunit]
    cases b <;> split_ifs <;> simp
  -- Evaluate `ancZeroPart 5 (2 * n + 1) (preparedState U_prep)`
  have hanc : ancZeroPart 5 (2 * n + 1) (preparedState U_prep) =
      (((8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin N₁,
          (P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
            Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)) •
          ket (zeroAncEmbed 5 (2 * n + 1)
            (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) := by
    have hunif_eval :
        unitaryEquiv (place (ntcaAdEmb n) U_unif) (ket (zeroBits (5 + (2 * n + 1)))) =
        (((Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin N₁,
          ket (zeroAncEmbed 5 (2 * n + 1)
            (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) := by
      have h0 := eval_uniformSuperposCircuit U N₁ n hN₁0 hN₁
      ext w
      simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply, PiLp.smul_apply,
        WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      have hzcomp : zeroBits (5 + (2 * n + 1)) ∘ ntcaAdEmb n = zeroBits n := rfl
      rw [hzcomp]
      have hu_ent : ∀ r : Fin n → Bool,
          (U_unif : Matrix _ _ ℂ) r (zeroBits n) =
            if ∃ j : Fin N₁, natToBitsEmb hN₁ j = r then (((Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ)
            else 0 := fun r ↦ by
        have h := congrFun (congrArg WithLp.ofLp h0) r
        simp only [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul] at h
        rw [h]
        by_cases hex : ∃ j : Fin N₁, natToBitsEmb hN₁ j = r
        · obtain ⟨j, rfl⟩ := hex
          simp only [exists_apply_eq_apply, ↓reduceIte]
          rw [Finset.sum_eq_single j (fun j' _ hne ↦ by
            simp [(natToBitsEmb hN₁).injective.ne hne.symm]) (by simp)]
          simp
        · simp only [hex, ↓reduceIte]
          rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : r ≠ natToBitsEmb hN₁ j := fun h ↦ hex ⟨j, h.symm⟩
            simp [hne], mul_zero]
      rw [hu_ent]
      have hzero_off : (∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaAdEmb n i = j) →
            w j = zeroBits (5 + (2 * n + 1)) j) ↔
          ∃ r : Fin n → Bool, w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) := by
        constructor
        · intro hoff
          refine ⟨w ∘ ntcaAdEmb n, funext fun j ↦ ?_⟩
          by_cases hj : ∃ i, ntcaAdEmb n i = j
          · obtain ⟨i, rfl⟩ := hj
            simp
          · rw [hoff j hj]
            have h1 : j.1 < 5 ∨ 5 + n ≤ j.1 := by
              by_contra h; push Not at h
              exact hj ⟨⟨j.1 - 5, by omega⟩, Fin.ext (by simp; omega)⟩
            rcases h1 with hlt | hge
            · have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
              rw [hjeq, zeroAncEmbed_castAdd, zeroBits_apply]
            · by_cases hda : j.1 < 5 + 2 * n
              · have hjeq : j = Fin.natAdd 5 (daWire n ⟨j.1 - (5 + n), by omega⟩) :=
                  Fin.ext (by simp; omega)
                rw [hjeq]; simp
              · have hjeq : j = Fin.natAdd 5 (bWire n) := Fin.ext (by simp; omega)
                rw [hjeq]; simp
        · rintro ⟨r, rfl⟩ j hj
          have h1 : j.1 < 5 ∨ 5 + n ≤ j.1 := by
            by_contra h; push Not at h
            exact hj ⟨⟨j.1 - 5, by omega⟩, Fin.ext (by simp; omega)⟩
          rcases h1 with hlt | hge
          · have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
            rw [hjeq, zeroAncEmbed_castAdd, zeroBits_apply]
          · by_cases hda : j.1 < 5 + 2 * n
            · have hjeq : j = Fin.natAdd 5 (daWire n ⟨j.1 - (5 + n), by omega⟩) :=
                Fin.ext (by simp; omega)
              rw [hjeq]; simp
            · have hjeq : j = Fin.natAdd 5 (bWire n) := Fin.ext (by simp; omega)
              rw [hjeq]; simp
      by_cases hoff : ∀ j, (¬∃ i, ntcaAdEmb n i = j) → w j = zeroBits (5 + (2 * n + 1)) j
      · obtain ⟨r, rfl⟩ := hzero_off.mp hoff
        have hcomp : zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) ∘ ntcaAdEmb n =
            r := by
          ext i; simp
        simp only [eq_true hoff, hcomp, ↓reduceIte]
        by_cases hex : ∃ j : Fin N₁, natToBitsEmb hN₁ j = r
        · obtain ⟨j, rfl⟩ := hex
          simp only [exists_apply_eq_apply, ↓reduceIte]
          rw [Finset.sum_eq_single j (fun j' _ hne ↦ by
            have hne2 : zeroAncEmbed 5 (2 * n + 1)
                  (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) ≠
                zeroAncEmbed 5 (2 * n + 1)
                  (bcaBits n (natToBitsEmb hN₁ j') (zeroBits n) false) := by
              intro h; apply hne
              have h1 := congrArg
                (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
              simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
              exact (natToBitsEmb hN₁).injective h1.symm
            simp [hne2]) (by simp)]
          simp
        · simp only [hex, ↓reduceIte]
          rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) ≠
                zeroAncEmbed 5 (2 * n + 1)
                  (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) := by
              intro h; apply hex; refine ⟨j, ?_⟩
              have h1 := congrArg
                (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
              simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
              exact h1.symm
            simp [hne], mul_zero]
      · simp only [eq_false hoff, ↓reduceIte]
        symm
        rw [Finset.sum_eq_zero fun j _ ↦ by
          have hne : w ≠ zeroAncEmbed 5 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) :=
            fun h ↦ hoff (hzero_off.mpr ⟨natToBitsEmb hN₁ j, h⟩)
          simp [hne], mul_zero]
    have hH_entry : ∀ (kBits : Fin n → Bool) (z : Fin (2 * n + 1) → Bool),
        ((H_bPQ * star W_ctrl * M_PQ * W_ctrl * H_bPQ : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ)
          (zeroAncEmbed 5 (2 * n + 1) z)
          (zeroAncEmbed 5 (2 * n + 1) (bcaBits n kBits (zeroBits n) false)) =
        if z = bcaBits n kBits (zeroBits n) false then
          (((8 * γ_eff : ℝ)⁻¹ : ℂ)) *
            (P'.eval (((preparedState U).ofLp kBits).re : ℂ) +
              Q'.eval (((preparedState U).ofLp kBits).im : ℂ))
        else 0 := by
      intro kBits z
      let u₀ := bcaBits n kBits (zeroBits n) false
      have hHstar : star H_bPQ = H_bPQ := by
        apply Subtype.ext; ext r s
        simp only [H_bPQ, Unitary.coe_star, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, place_apply]
        have hiff : (∀ j, (¬∃ i, wire1 (⟨1, by omega⟩ : Fin (5 + (2 * n + 1))) i = j) → s j = r j) ↔
            ∀ j, (¬∃ i, wire1 (⟨1, by omega⟩ : Fin (5 + (2 * n + 1))) i = j) → r j = s j :=
          ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
        by_cases h : ∀ j, (¬∃ i, wire1 (⟨1, by omega⟩ : Fin (5 + (2 * n + 1))) i = j) → r j = s j
        · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte, Gate.hadamard_apply,
            Function.comp_apply, Bool.and_comm, RCLike.star_def, map_mul, Complex.conj_ofReal]
          split_ifs <;> simp
        · simp only [eq_false h, eq_false (hiff.not.mpr h), ↓reduceIte, star_zero]
      have hzero_split : ∀ v : Fin (2 * n + 1) → Bool,
          zeroAncEmbed 5 (2 * n + 1) v =
            (ntcaSplitPQ n).symm (false, zeroAncEmbed 4 (2 * n + 1) v) := fun v ↦ by
        apply (ntcaSplitPQ n).injective
        rw [Equiv.apply_symm_apply]
        refine Prod.ext (by
          rw [ntcaSplitPQ_fst]
          have h1 : (⟨1, by omega⟩ : Fin (5 + (2 * n + 1))) =
              Fin.castAdd (2 * n + 1) ⟨1, by omega⟩ := rfl
          rw [h1]; simp) (funext fun j ↦ ?_)
        rw [ntcaSplitPQ_snd]
        by_cases hj : j.1 < 4
        · have hj' : (ntcaInner4Emb n j).1 < 5 := by
            simp only [ntcaInner4Emb_val]; split_ifs <;> omega
          have h1 : ntcaInner4Emb n j = Fin.castAdd (2 * n + 1) ⟨(ntcaInner4Emb n j).1, hj'⟩ :=
            Fin.ext rfl
          have h2 : j = Fin.castAdd (2 * n + 1) ⟨j.1, hj⟩ := Fin.ext rfl
          dsimp only
          rw [h1, zeroAncEmbed_castAdd]
          conv_rhs => rw [h2, zeroAncEmbed_castAdd]
        · have h1 : ntcaInner4Emb n j = Fin.natAdd 5 ⟨j.1 - 4, by omega⟩ := by
            have hne : j.1 ≠ 0 := by omega
            exact Fin.ext (by simp [hne]; omega)
          have h2 : j = Fin.natAdd 4 ⟨j.1 - 4, by omega⟩ := Fin.ext (by simp; omega)
          dsimp only
          rw [h1, zeroAncEmbed_natAdd]
          conv_rhs => rw [h2, zeroAncEmbed_natAdd]
      have hupd_split : ∀ (v : Fin (2 * n + 1) → Bool) (b : Bool),
          Function.update (zeroAncEmbed 5 (2 * n + 1) v) ⟨1, by omega⟩ b =
            (ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) v) := fun v b ↦ by
        apply (ntcaSplitPQ n).injective
        rw [Equiv.apply_symm_apply]
        refine Prod.ext (by simp) (funext fun j ↦ ?_)
        have hne : ntcaInner4Emb n j ≠ ⟨1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h
          simp only [ntcaInner4Emb_val] at hv
          split_ifs at hv; omega
        rw [ntcaSplitPQ_snd, Function.update_of_ne hne]
        have h0 := congrFun (congrArg Prod.snd (congrArg (ntcaSplitPQ n) (hzero_split v))) j
        simpa [Equiv.apply_symm_apply] using h0
      have hent : ((H_bPQ * star W_ctrl * M_PQ * W_ctrl * H_bPQ : Gate (5 + (2 * n + 1))) :
            Matrix _ _ ℂ) (zeroAncEmbed 5 (2 * n + 1) z) (zeroAncEmbed 5 (2 * n + 1) u₀) =
          inner ℂ (unitaryEquiv H_bPQ (ket (zeroAncEmbed 5 (2 * n + 1) z)))
            (unitaryEquiv (star W_ctrl * M_PQ * W_ctrl)
              (unitaryEquiv H_bPQ (ket (zeroAncEmbed 5 (2 * n + 1) u₀)))) := by
        have h1 : ((H_bPQ * star W_ctrl * M_PQ * W_ctrl * H_bPQ : Gate (5 + (2 * n + 1))) :
              Matrix _ _ ℂ) (zeroAncEmbed 5 (2 * n + 1) z) (zeroAncEmbed 5 (2 * n + 1) u₀) =
            inner ℂ (ket (zeroAncEmbed 5 (2 * n + 1) z))
              (unitaryEquiv (H_bPQ * (star W_ctrl * M_PQ * W_ctrl) * H_bPQ)
                (ket (zeroAncEmbed 5 (2 * n + 1) u₀))) := by
          simp only [mul_assoc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
            ket_apply, unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_eq_single (zeroAncEmbed 5 (2 * n + 1) z)
            (fun _ _ h ↦ by simp [h]) (by simp)]
          simp
        rw [h1, unitaryEquiv_mul, unitaryEquiv_mul]
        have hadj := (unitaryEquiv H_bPQ).inner_map_map (ket (zeroAncEmbed 5 (2 * n + 1) z))
          (unitaryEquiv H_bPQ (unitaryEquiv (star W_ctrl * M_PQ * W_ctrl)
            (unitaryEquiv H_bPQ (ket (zeroAncEmbed 5 (2 * n + 1) u₀)))))
        have hHsq : H_bPQ * H_bPQ = 1 := by
          conv_lhs => arg 1; rw [← hHstar]
          exact Unitary.star_mul_self H_bPQ
        rw [← unitaryEquiv_mul, hHsq, unitaryEquiv_one] at hadj
        exact hadj.symm
      rw [hent]
      simp only [H_bPQ, eval_place_hadamard_ket, hupd_split]
      have hbit0 : ∀ v : Fin (2 * n + 1) → Bool,
          zeroAncEmbed 5 (2 * n + 1) v ⟨1, by omega⟩ = false := fun v ↦ by
        have h : (⟨1, by omega⟩ : Fin (5 + (2 * n + 1))) =
            Fin.castAdd (2 * n + 1) ⟨1, by omega⟩ := rfl
        rw [h]; simp
      rw [hbit0 z, hbit0 u₀]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      have hcross : ∀ (b₁ b₂ : Bool), b₁ ≠ b₂ →
          inner ℂ (ket ((ntcaSplitPQ n).symm (b₁, zeroAncEmbed 4 (2 * n + 1) z)))
            (unitaryEquiv (star W_ctrl * M_PQ * W_ctrl)
              (ket ((ntcaSplitPQ n).symm (b₂, zeroAncEmbed 4 (2 * n + 1) u₀)))) = 0 := by
        intro b₁ b₂ hne
        have hent0 : inner ℂ (ket ((ntcaSplitPQ n).symm (b₁, zeroAncEmbed 4 (2 * n + 1) z)))
            (unitaryEquiv (star W_ctrl * M_PQ * W_ctrl)
              (ket ((ntcaSplitPQ n).symm (b₂, zeroAncEmbed 4 (2 * n + 1) u₀)))) =
            ((star W_ctrl * M_PQ * W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ)
              ((ntcaSplitPQ n).symm (b₁, zeroAncEmbed 4 (2 * n + 1) z))
              ((ntcaSplitPQ n).symm (b₂, zeroAncEmbed 4 (2 * n + 1) u₀)) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
            unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_eq_single ((ntcaSplitPQ n).symm (b₁, zeroAncEmbed 4 (2 * n + 1) z))
            (fun _ _ h ↦ by simp [h]) (by simp)]
          simp
        rw [hent0]
        have hWstar_pres : ∀ r s, (ntcaSplitPQ n r).1 ≠ (ntcaSplitPQ n s).1 →
            ((star W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ) r s = 0 := fun r s h ↦ by
          rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hW_mat]
          simp only [Ne.symm h, ↓reduceIte, star_zero]
        have hMPQ_pres : ∀ r s, (ntcaSplitPQ n r).1 ≠ (ntcaSplitPQ n s).1 →
            (M_PQ : Matrix _ _ ℂ) r s = 0 := fun r s h ↦ by
          rw [hMPQ_mat]; simp only [h, ↓reduceIte]
        have hW_pres : ∀ r s, (ntcaSplitPQ n r).1 ≠ (ntcaSplitPQ n s).1 →
            (W_ctrl : Matrix _ _ ℂ) r s = 0 := fun r s h ↦ by
          rw [hW_mat]; simp only [h, ↓reduceIte]
        simp only [Submonoid.coe_mul, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : (ntcaSplitPQ n p).1 = b₂
        · have hsum0 : (∑ q, ((star W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ)
              ((ntcaSplitPQ n).symm (b₁, zeroAncEmbed 4 (2 * n + 1) z)) q *
              M_PQ.1 q p) = 0 := by
            refine Finset.sum_eq_zero fun q _ ↦ ?_
            by_cases hq : (ntcaSplitPQ n q).1 = b₁
            · rw [hMPQ_pres q p (by rw [hq, hp]; exact hne), mul_zero]
            · rw [hWstar_pres _ q (by rw [Equiv.apply_symm_apply]; exact Ne.symm hq), zero_mul]
          rw [hsum0, zero_mul]
        · rw [hW_pres p _ (by rw [Equiv.apply_symm_apply]; exact hp), mul_zero]
      have hdiag : ∀ (b : Bool),
          inner ℂ (ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) z)))
            (unitaryEquiv (star W_ctrl * M_PQ * W_ctrl)
              (ket ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) u₀)))) =
          ((star W_ctrl * M_PQ * W_ctrl : Gate (5 + (2 * n + 1))) : Matrix _ _ ℂ)
            ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) z))
            ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) u₀)) := fun b ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, ket_apply,
          unitaryEquiv_apply, mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single ((ntcaSplitPQ n).symm (b, zeroAncEmbed 4 (2 * n + 1) z))
          (fun _ _ h ↦ by simp [h]) (by simp)]
        simp
      rw [hcross false true (by decide), hcross true false (by decide), hdiag false, hdiag true,
        hmid_entry false kBits z, hmid_entry true kBits z]
      have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num)]
        push_cast; ring
      by_cases hzu : z = bcaBits n kBits (zeroBits n) false
      · simp only [hzu, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, zero_add, P_sc, Q_sc,
          Polynomial.eval_mul, Polynomial.eval_C]
        have h8 : (1 / 2 : ℂ) * ((4 * (γ_eff : ℂ))⁻¹) = (8 * (γ_eff : ℂ))⁻¹ := by
          have hne : (γ_eff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hγ)
          field_simp [hne]; ring
        have h4c : ((4 * γ_eff : ℝ) : ℂ)⁻¹ = (4 * (γ_eff : ℂ))⁻¹ := by push_cast; rfl
        have h8c : ((8 * γ_eff : ℝ) : ℂ)⁻¹ = (8 * (γ_eff : ℂ))⁻¹ := by push_cast; rfl
        rw [h4c, h8c]
        calc (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ *
                ((4 * (γ_eff : ℂ))⁻¹ * P'.eval (((preparedState U).ofLp kBits).re : ℂ))) +
              (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ *
                ((4 * (γ_eff : ℂ))⁻¹ * Q'.eval (((preparedState U).ofLp kBits).im : ℂ)))
            = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (4 * (γ_eff : ℂ))⁻¹ *
                (P'.eval (((preparedState U).ofLp kBits).re : ℂ) +
                  Q'.eval (((preparedState U).ofLp kBits).im : ℂ)) := by ring
          _ = (8 * (γ_eff : ℂ))⁻¹ *
                (P'.eval (((preparedState U).ofLp kBits).re : ℂ) +
                  Q'.eval (((preparedState U).ofLp kBits).im : ℂ)) := by rw [hsq2, h8]
      · simp only [hzu, ↓reduceIte, mul_zero, add_zero]
    ext w
    simp only [ancZeroPart_apply, preparedState_eq, U_prep, unitaryEquiv_mul, hunif_eval, map_smul,
      map_sum, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    by_cases hw : (splitBitsEquiv 5 (2 * n + 1) w).1 = zeroBits 5
    · simp only [hw, ↓reduceIte]
      have hw_eq : w = zeroAncEmbed 5 (2 * n + 1) (splitBitsEquiv 5 (2 * n + 1) w).2 := by
        apply (splitBitsEquiv 5 (2 * n + 1)).injective
        rw [splitBitsEquiv_zeroAncEmbed]
        exact Prod.ext hw rfl
      rw [hw_eq]
      have hterm : ∀ j : Fin N₁,
          (unitaryEquiv H_bPQ (unitaryEquiv (star W_ctrl) (unitaryEquiv M_PQ
            (unitaryEquiv W_ctrl (unitaryEquiv H_bPQ
              (ket (zeroAncEmbed 5 (2 * n + 1)
                (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)))))))).ofLp
            (zeroAncEmbed 5 (2 * n + 1) (splitBitsEquiv 5 (2 * n + 1) w).2) =
          (((8 * γ_eff : ℝ)⁻¹ : ℂ)) *
            ((P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
              Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)) *
            (ket (zeroAncEmbed 5 (2 * n + 1)
              (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false))).ofLp
              (zeroAncEmbed 5 (2 * n + 1) (splitBitsEquiv 5 (2 * n + 1) w).2)) := fun j ↦ by
        rw [← unitaryEquiv_mul, ← unitaryEquiv_mul, ← unitaryEquiv_mul, ← unitaryEquiv_mul]
        simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          (zeroAncEmbed_injective 5 (2 * n + 1)).eq_iff]
        rw [hH_entry (natToBitsEmb hN₁ j) (splitBitsEquiv 5 (2 * n + 1) w).2]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by rw [preparedState_eq])
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, mul_comm]
    · simp only [hw, ↓reduceIte]
      symm
      rw [Finset.sum_eq_zero fun j _ ↦ by
        have hne : w ≠ zeroAncEmbed 5 (2 * n + 1)
            (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) := fun h ↦ by
          apply hw; rw [h, splitBitsEquiv_zeroAncEmbed]
        simp [hne], mul_zero]
  -- Exact squared norm of `ancZeroPart 5 (2 * n + 1) (preparedState U_prep)`
  have hnorm_sq : ‖ancZeroPart 5 (2 * n + 1) (preparedState U_prep)‖ ^ 2 =
      (64 * γ_eff ^ 2 * (N₁ : ℝ))⁻¹ *
        ∑ j : Fin N₁,
          ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
            Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2 := by
    rw [hanc, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹)]
    have hcoeff : ((8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹) ^ 2 = (64 * γ_eff ^ 2 * (N₁ : ℝ))⁻¹ := by
      rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N₁)]
      ring
    rw [hcoeff]; congr 1
    let emb : Fin N₁ ↪ (Fin (5 + (2 * n + 1)) → Bool) :=
      { toFun := fun j ↦ zeroAncEmbed 5 (2 * n + 1)
          (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)
        inj' := fun j₁ j₂ h ↦ by
          have h1 := congrArg (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
          simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
          exact (natToBitsEmb hN₁).injective h1 }
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_val : ∀ z : Fin (5 + (2 * n + 1)) → Bool,
        ‖(∑ j : Fin N₁,
          (P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
            Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)) •
          ket (emb j)).ofLp z‖ ^ 2 =
        ∑ j : Fin N₁, if emb j = z then
          ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
            Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2 else 0 := fun z ↦ by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
      by_cases hex : ∃ j : Fin N₁, emb j = z
      · obtain ⟨j, rfl⟩ := hex
        rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [emb.injective.ne hne.symm]) (by simp),
          Finset.sum_eq_single j (fun j' _ hne ↦ by simp [emb.injective.ne hne]) (by simp)]
        simp
      · rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : z ≠ emb j := fun h ↦ hex ⟨j, h.symm⟩
            simp [hne],
          Finset.sum_eq_zero fun j _ ↦ by
            have hne : emb j ≠ z := fun h ↦ hex ⟨j, h⟩
            simp [hne]]
        simp
    calc ∑ z : Fin (5 + (2 * n + 1)) → Bool,
          ‖(∑ j : Fin N₁,
            (P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
              Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)) •
            ket (emb j)).ofLp z‖ ^ 2
        = ∑ z : Fin (5 + (2 * n + 1)) → Bool, ∑ j : Fin N₁,
            if emb j = z then
              ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
                Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun z _ ↦ hsum_val z
      _ = ∑ j : Fin N₁, ∑ z : Fin (5 + (2 * n + 1)) → Bool,
            if emb j = z then
              ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
                Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2 else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin N₁,
            ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
              Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp
  refine ⟨U_prep, C_prep, hC_impl, hanc, hnorm_sq, ?_, ?_, ?_⟩
  · simp [C_prep, cUnif, cHbPQ, cW, cH3, cS2, cPh, cBigP, cBigQ, cLoop,
      oracleCount_uniformSuperposCircuit, oracleCount_selectProjPhaseCircuit,
      oracleCount_ntcaQsvtLoopCircuit]
  · simp only [C_prep, cUnif, cHbPQ, cW, cH3, cS2, cPh, cBigP, cBigQ, cLoop,
      OracleCircuit.ctrlOracleCount_append, OracleCircuit.ctrlOracleCount_mapWires,
      OracleCircuit.ctrlOracleCount_adjoint, ctrlOracleCount_uniformSuperposCircuit,
      ctrlOracleCount_cons_elemGate1, OracleCircuit.ctrlOracleCount_nil,
      ctrlOracleCount_ntcaSharedWCircuit, ctrlOracleCount_lcuHadamardCircuit,
      ctrlOracleCount_selectProjPhaseCircuit, ctrlOracleCount_multiCtrlBcaGtildeCircuit,
      ctrlOracleCount_ntcaQsvtLoopCircuit]
    omega
  · simp only [C_prep, cUnif, cHbPQ, cW, cH3, cS2, cPh, cBigP, cBigQ, cLoop,
      OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
      OracleCircuit.elemCount_adjoint, elemCount_cons_elemGate1, OracleCircuit.elemCount_nil,
      elemCount_lcuHadamardCircuit]
    have h1 := elemCount_uniformSuperposCircuit (k := n) N₁ n hN₁
    have h2 := elemCount_ntcaSharedWCircuit n
    have h3 : OracleCircuit.elemCount (selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) φ_PQ) ≤
        4992 := by
      simpa using elemCount_selectProjPhaseCircuit (k := n) 1 4 (2 * n + 1) φ_PQ
    have h4 := elemCount_multiCtrlBcaGtildeCircuit 2 n
      (fun i ↦ match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => bigP) false
    have h5 := elemCount_multiCtrlBcaGtildeCircuit 2 n
      (fun i ↦ match i with | ⟨0, _⟩ => true | ⟨1, _⟩ => bigQ) true
    have h6 := elemCount_ntcaQsvtLoopCircuit n m Ψ_PQ
    have hm_ge1 : 1 ≤ max d 1 := le_max_right d 1
    have hprod_le : (m + 1) * (128 * n + 5900) + 162 * n + 6300 ≤
        (max d 1) * (300 * n + 12500) := by
      rw [hm1]; nlinarith
    omega

end Papers.arxiv_2107_10764
