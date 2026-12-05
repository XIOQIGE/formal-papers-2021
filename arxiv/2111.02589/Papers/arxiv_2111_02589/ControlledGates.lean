module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02589.QuantumCircuits

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Barenco Control Gate Identities and Ancilla-Copy Controlled Pauli-String Circuits

This module formalizes Section II.F (`main.tex:338-360`) and Section III.C (`main.tex:621-632`)
of `arXiv:2111.02589`:
* Barenco singly-controlled `SU(2)` decomposition (`barenco_singlyControlled_su2`: 3 single-qubit
  gates + 2 CNOTs) and singly-controlled `R_z(θ)` decomposition (`barenco_singlyControlled_rz`:
  2 single-qubit `R_z` gates + 2 CNOTs).
* Barenco doubly-controlled unitary decomposition (`barenco_doublyControlled_eq`: 3
  singly-controlled unitaries + 2 CNOTs) and explicit 14-gate `C²(R_z(θ))` circuit
  (`barenco_doublyControlled_rz_eq`: 8 CNOTs + 6 single-qubit `R_z` gates).
* Section III.C ancilla-copy controlled Pauli-string exponential circuit
  (`ancilla_copy_controlled_pauli_exp`, Fig. `\ref{doubly controlled double}`).

## Main definitions

* `Papers.arxiv_2111_02589.barencoControlledRzCircuit`: 4-gate circuit for `C(R_z(θ))`.
* `Papers.arxiv_2111_02589.doublyControlled`: doubly-controlled single-qubit gate `Gate 3`.
* `Papers.arxiv_2111_02589.barencoDoublyControlledCircuit`: 5-gate Barenco decomposition.
* `Papers.arxiv_2111_02589.barencoDoublyControlledRzCircuit`: 14-gate circuit for `C²(R_z(θ))`.
* `Papers.arxiv_2111_02589.multiControlledRzMatrix`: multi-controlled `R_z(θ)` matrix.

## Main results

* `Papers.arxiv_2111_02589.barenco_singlyControlled_su2`,
  `Papers.arxiv_2111_02589.barenco_singlyControlled_rz`,
  `Papers.arxiv_2111_02589.barenco_doublyControlled_eq`,
  `Papers.arxiv_2111_02589.barenco_doublyControlled_rz_eq`.
* `Papers.arxiv_2111_02589.ancilla_copy_controlled_pauli_exp`.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex Cslib.Quantum
open scoped BigOperators

/-! ### Barenco control gate identities (`main.tex:338-360, 631`) -/

private def boolEquivFin1 : Bool ≃ (Fin 1 → Bool) :=
  { toFun := fun b _ ↦ b
    invFun := fun f ↦ f 0
    left_inv := fun _ ↦ rfl
    right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }

/-- **Barenco singly-controlled `SU(2)` decomposition (Fig. `\ref{singly ctrl unitary}`,
`main.tex:341`)**: If `U = A X B X C` with `A B C = 1`, then `Gate.controlled U` equals the
5-gate circuit of 3 single-qubit gates (`A, B, C`) and 2 CNOTs. -/
theorem barenco_singlyControlled_su2 (U A B C : Gate 1)
    (hABC : A * B * C = 1) (hU : U = A * Gate.not * B * Gate.not * C) :
    (Circuit.matrix
      ([placeSingle C 1, cnotPlaced 0 1 (by decide), placeSingle B 1,
       cnotPlaced 0 1 (by decide), placeSingle A 1] : Circuit 2) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (Gate.controlled U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  have hsingle : ∀ (V : Gate 1) (y x : Fin 2 → Bool),
      ((placeSingle (N := 2) V 1).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y 0 = x 0 then (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 1) (fun _ ↦ x 1)
        else 0 := by
    intro V y x
    change ((⟨1, V, singleWire (N := 2) 1⟩ : PlacedGate 2).matrix :
      Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x = _
    rw [PlacedGate.matrix_apply]
    dsimp only
    have hc : (∀ j : Fin 2, (¬ ∃ i : Fin 1, singleWire (N := 2) 1 i = j) → y j = x j) ↔
        y 0 = x 0 := by
      constructor
      · intro h
        exact h 0 (by rintro ⟨i, hi⟩; change (1 : Fin 2) = 0 at hi; exact absurd hi (by decide))
      · intro h j hj; fin_cases j
        · exact h
        · exfalso; exact hj ⟨0, rfl⟩
    exact if_congr hc rfl rfl
  have hcnot : ∀ (y x : Fin 2 → Bool),
      ((cnotPlaced (N := 2) 0 1 (by decide)).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) then 1 else 0 := by
    intro y x
    change ((⟨2, Gate.cnot, twoWires (N := 2) 0 1 (by decide)⟩ : PlacedGate 2).matrix :
      Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x = _
    rw [PlacedGate.matrix_apply]
    dsimp only
    have hc : ∀ j : Fin 2,
        (¬ ∃ i : Fin 2, twoWires (N := 2) 0 1 (by decide) i = j) → y j = x j := by
      intro j hj; exfalso; fin_cases j
      · exact hj ⟨0, rfl⟩
      · exact hj ⟨1, rfl⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), Gate.cnot_apply]
    have hiff : (y ∘ twoWires (N := 2) 0 1 (by decide) =
        Function.update (x ∘ twoWires (N := 2) 0 1 (by decide)) 1
          ((x ∘ twoWires (N := 2) 0 1 (by decide)) 1 ^^
            (x ∘ twoWires (N := 2) 0 1 (by decide)) 0)) ↔
        (y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0)) := by
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
      · rintro ⟨h0, h1⟩
        funext i; fin_cases i <;> simp [h0, h1]
    exact if_congr hiff rfl rfl
  have hprod_block : ∀ (M N : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (fM fN : Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      (∀ y x, M y x = if y 0 = x 0 then fM (x 0) (fun _ ↦ y 1) (fun _ ↦ x 1) else 0) →
      (∀ y x, N y x = if y 0 = x 0 then fN (x 0) (fun _ ↦ y 1) (fun _ ↦ x 1) else 0) →
      ∀ y x, (M * N) y x =
        if y 0 = x 0 then (fM (x 0) * fN (x 0)) (fun _ ↦ y 1) (fun _ ↦ x 1) else 0 := by
    intro M N fM fN hM hN y x
    rw [Matrix.mul_apply]
    let eqv : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun z ↦ (z 0, z 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun z ↦ by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [hM, hN]
    simp only [eqv, Equiv.coe_fn_mk, ↓reduceIte, Fin.one_eq_zero_iff]
    rw [Fintype.sum_bool]
    by_cases hyx : y 0 = x 0
    · cases hx : x 0 <;> rw [hyx, hx] <;>
        simp [Matrix.mul_apply, ← Fintype.sum_equiv boolEquivFin1 _ _ (fun _ ↦ rfl), boolEquivFin1]
    · cases hy : y 0 <;> cases hx : x 0 <;> simp_all
  have hcnot_block : ∀ y x : Fin 2 → Bool,
      ((cnotPlaced (N := 2) 0 1 (by decide)).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
        if y 0 = x 0 then
          (if x 0 then (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) else 1)
            (fun _ ↦ y 1) (fun _ ↦ x 1)
        else 0 := by
    intro y x
    rw [hcnot]
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply, Matrix.one_apply, funext_iff]
    rfl
  simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, Submonoid.coe_mul]
  let fA : Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    fun _ ↦ (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  let fB : Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    fun _ ↦ (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  let fC : Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    fun _ ↦ (C : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  let fCNOT : Bool → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    fun b ↦ if b then (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) else 1
  have h1 := hprod_block _ _ fA fCNOT (hsingle A) hcnot_block
  have h2 := hprod_block _ _ (fun b ↦ fA b * fCNOT b) fB h1 (hsingle B)
  have h3 := hprod_block _ _ (fun b ↦ fA b * fCNOT b * fB b) fCNOT h2 hcnot_block
  have h4 := hprod_block _ _ (fun b ↦ fA b * fCNOT b * fB b * fCNOT b) fC h3 (hsingle C)
  ext y x
  rw [h4, Gate.controlled_apply]
  dsimp only [fA, fB, fC, fCNOT]
  by_cases hyx : y 0 = x 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hyx), ite_eq_left_of_eq_true _ _ (eq_true hyx)]
    cases hx : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      have hABC' : ((A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (C : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) = 1 := by
        simpa only [Submonoid.coe_mul, Submonoid.coe_one] using congrArg Subtype.val hABC
      rw [hABC', Matrix.one_apply]
      have hiff : ((fun _ : Fin 1 ↦ y 1) = fun _ ↦ x 1) ↔ y 1 = x 1 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      exact if_congr hiff rfl rfl
    · simp only [↓reduceIte]
      have hU' : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
          (C : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
        simpa only [Submonoid.coe_mul] using congrArg Subtype.val hU
      rw [hU']
  · simp [hyx]

/-- Explicit 4-gate circuit (2 CNOTs + 2 single-qubit `R_z` gates) implementing
`Gate.controlled (gateRz θ)` (`main.tex:631`). -/
noncomputable def barencoControlledRzCircuit (θ : ℝ) : Circuit 2 :=
  [cnotPlaced 0 1 (by decide), placeSingle (gateRz (-(θ / 2))) 1,
   cnotPlaced 0 1 (by decide), placeSingle (gateRz (θ / 2)) 1]

/-- **Barenco singly-controlled `R_z(θ)` identity (`main.tex:631`)**: `Gate.controlled (gateRz θ)`
requires only 2 CNOTs and 2 single-qubit `R_z` gates. -/
theorem barenco_singlyControlled_rz (θ : ℝ) :
    ((barencoControlledRzCircuit θ).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (Gate.controlled (gateRz θ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  have hABC : gateRz (θ / 2) * gateRz (-(θ / 2)) * (1 : Gate 1) = 1 := by
    rw [mul_one, gateRz_mul, add_neg_cancel, gateRz_zero]
  have hconj : Gate.not * gateRz (-(θ / 2)) * Gate.not = gateRz (θ / 2) := by
    have hnot : ∀ a b : Fin 1 → Bool,
        (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
          if a 0 = !b 0 then 1 else 0 := fun a b ↦ by
      simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
      change (if a = (fun _ : Fin 1 ↦ !b 0) then (1 : ℂ) else 0) = _
      have hiff : (a = fun _ : Fin 1 ↦ !b 0) ↔ a 0 = !b 0 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
      exact if_congr hiff rfl rfl
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    simp only [e, Equiv.funUnique_symm_apply]
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool,
      ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    simp only [e, Equiv.funUnique_symm_apply, hnot, gateRz_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp <;>
      congr 1 <;> ring
  have hU : gateRz θ = gateRz (θ / 2) * Gate.not * gateRz (-(θ / 2)) * Gate.not * (1 : Gate 1) := by
    rw [mul_one, mul_assoc (gateRz (θ / 2)), mul_assoc (gateRz (θ / 2)), hconj, gateRz_mul]
    congr 1; ring
  have h := barenco_singlyControlled_su2 (gateRz θ) (gateRz (θ / 2)) (gateRz (-(θ / 2))) 1 hABC hU
  rw [← h]
  simp only [barencoControlledRzCircuit, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    placeSingle_one_matrix, mul_one]

/-- Doubly-controlled single-qubit unitary gate `C²(U) : Gate 3` (controlled on qubits `0, 1`,
acting on target qubit `2`, `main.tex:352`). -/
noncomputable def doublyControlled (U : Gate 1) : Gate 3 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2)
        else if y 2 = x 2 then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        star (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let eqv : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        invFun := fun z ↦ (z 0, z 1, z 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun z ↦ by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)]
    have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
    rw [if_congr hyx rfl rfl]
    have hunit : ∀ a c : Bool,
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ true) *
            (starRingEnd ℂ) ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ c) (fun _ ↦ true)) +
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ a) (fun _ ↦ false) *
            (starRingEnd ℂ) ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ c) (fun _ ↦ false)) =
          if a = c then 1 else 0 := by
      intro a c
      have h1 := congrFun (congrFun hU (fun _ ↦ a)) (fun _ ↦ c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [← Fintype.sum_equiv boolEquivFin1 _ _ (fun _ ↦ rfl), Fintype.sum_bool] at h1
      have hac : ((fun _ : Fin 1 ↦ a) = fun _ ↦ c) ↔ a = c :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      simpa only [boolEquivFin1, Equiv.coe_fn_mk, Matrix.star_apply, Complex.star_def, hac] using h1
    simp only [Fintype.sum_prod_type, eqv, Equiv.coe_fn_mk, Matrix.star_apply, Complex.star_def,
      Matrix.of_apply, Fintype.sum_bool]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;>
      simp [hunit] <;> cases y 2 <;> cases x 2 <;> simp⟩

/-- Entry formula for `doublyControlled U`. -/
theorem doublyControlled_apply (U : Gate 1) (y x : Fin 3 → Bool) :
    (doublyControlled U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = x 1 then
        if x 0 && x 1 then
          (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2)
        else if y 2 = x 2 then 1 else 0
      else 0 := by
  rfl

/-- Barenco 5-gate circuit decomposing `doublyControlled U` into 3 singly-controlled unitaries and
2 CNOTs (`main.tex:352`, Fig. `\ref{doubly ctrl unitary}`). -/
noncomputable def barencoDoublyControlledCircuit (V : Gate 1) : Circuit 3 :=
  [⟨2, Gate.controlled V, twoWires 1 2 (by decide)⟩,
   cnotPlaced 0 1 (by decide),
   ⟨2, Gate.controlled V⁻¹, twoWires 1 2 (by decide)⟩,
   cnotPlaced 0 1 (by decide),
   ⟨2, Gate.controlled V, twoWires 0 2 (by decide)⟩]

/-- **Barenco doubly-controlled unitary decomposition (Fig. `\ref{doubly ctrl unitary}`,
`main.tex:352, 631`)**: If `V * V = U`, then `barencoDoublyControlledCircuit V` (3 singly-controlled
unitaries + 2 CNOTs) equals `doublyControlled U`. -/
theorem barenco_doublyControlled_eq (U V : Gate 1) (hV : V * V = U) :
    ((barencoDoublyControlledCircuit V).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      (doublyControlled U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  -- Evaluate the action on every computational basis ket `|x⟩` by cases on `(x 0, x 1)`!
  have hctrl_ket : ∀ (W : Gate 1) (c : Fin 3) (hct : c ≠ 2) (x : Fin 3 → Bool),
      (PlacedGate.mk 2 (Gate.controlled W) (twoWires c 2 hct)).eval (ket x) =
        if x c then
          ∑ b : Bool, (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) •
            ket (Function.update x 2 b)
        else ket x := by
    intro W c hct x
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hsum : ∀ (P : Prop) [Decidable P],
        (if P then ∑ b : Bool, (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ b) (fun _ ↦ x 2) * (if y = Function.update x 2 b then 1 else 0)
         else if y = x then 1 else 0) =
        if ∀ j, j ≠ 2 → y j = x j then
          if P then (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 2) (fun _ ↦ x 2)
          else if y 2 = x 2 then 1 else 0
        else 0 := by
      intro P _
      have hyx : (y = x) ↔ ((∀ j, j ≠ 2 → y j = x j) ∧ y 2 = x 2) := by
        constructor
        · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
        · rintro ⟨h1, h2⟩; funext j; by_cases hj : j = 2
          · subst hj; exact h2
          · exact h1 j hj
      have hupd : ∀ b : Bool, (y = Function.update x 2 b) ↔
          ((∀ j, j ≠ 2 → y j = x j) ∧ y 2 = b) := fun b ↦ by
        constructor
        · intro h; subst h
          exact ⟨fun j hj ↦ Function.update_of_ne hj _ _, Function.update_self _ _ _⟩
        · rintro ⟨h1, h2⟩; funext j; by_cases hj : j = 2
          · subst hj; simp [h2]
          · simp [Function.update_of_ne hj, h1 j hj]
      by_cases hall : ∀ j, j ≠ 2 → y j = x j
      · by_cases hP : P
        · simp only [hP, ↓reduceIte, Fintype.sum_bool]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
          have htrue : (y = Function.update x 2 true) ↔ y 2 = true := by
            rw [hupd]; exact and_iff_right hall
          have hfalse : (y = Function.update x 2 false) ↔ y 2 = false := by
            rw [hupd]; exact and_iff_right hall
          simp only [htrue, hfalse]
          cases hy2 : y 2 <;> simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hP),
            ite_eq_left_of_eq_true _ _ (eq_true hall),
            ite_eq_right_of_eq_false _ _ (eq_false hP)]
          exact if_congr (by rw [hyx]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hall, h⟩⟩) rfl rfl
      · by_cases hP : P
        · simp [hP, hall, hupd]
        · simp [hP, hall, hyx]
    -- Apply hsum to the RHS
    have hRHS := hsum (x c = true)
    have hrhs_eq :
        (if x c = true then
          ∑ b : Bool, (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) •
            ket (Function.update x 2 b)
        else ket x).ofLp y =
        if x c = true then
          ∑ b : Bool, (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) *
            (if y = Function.update x 2 b then 1 else 0)
        else if y = x then 1 else 0 := by
      by_cases hxc : x c = true <;> simp [hxc, ket_apply]
    rw [hrhs_eq, hRHS]
    dsimp only
    rw [Gate.controlled_apply]
    have hcond : ((∀ j : Fin 3, (¬ ∃ i : Fin 2, twoWires c 2 hct i = j) → y j = x j) ∧
        y c = x c) ↔ (∀ j : Fin 3, j ≠ 2 → y j = x j) := by
      constructor
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjc : j = c
        · subst hjc; exact h2
        · exact h1 j (by
            rintro ⟨i, hi⟩
            fin_cases i
            · simp at hi; exact hjc hi.symm
            · simp at hi; exact hj hi.symm)
      · intro h
        exact ⟨fun j hj ↦ h j (fun h2 ↦ hj ⟨1, h2.symm⟩), h c hct⟩
    have htw0 : twoWires c 2 hct 0 = c := rfl
    have htw1 : twoWires c 2 hct 1 = 2 := rfl
    simp only [Function.comp_apply, htw0, htw1]
    by_cases h1 : ∀ j : Fin 3, (¬ ∃ i : Fin 2, twoWires c 2 hct i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      by_cases h2 : y c = x c
      · have hall : ∀ j : Fin 3, j ≠ 2 → y j = x j := hcond.mp ⟨h1, h2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true hall)]
      · have hnot : ¬ (∀ j : Fin 3, j ≠ 2 → y j = x j) := fun hall ↦ h2 (hall c hct)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · have hnot : ¬ (∀ j : Fin 3, j ≠ 2 → y j = x j) := fun hall ↦ h1 (hcond.mpr hall).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have heval : ∀ x : Fin 3 → Bool,
      Circuit.eval (barencoDoublyControlledCircuit V) (ket x) =
        unitaryEquiv (doublyControlled U) (ket x) := by
    intro x
    have hVinv : ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
      simpa only [Submonoid.coe_mul, Submonoid.coe_one] using
        congrArg Subtype.val (inv_mul_cancel V)
    have hVV : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hV
    have hVV_inv : (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
      simpa only [Submonoid.coe_mul, Submonoid.coe_one] using
        congrArg Subtype.val (mul_inv_cancel V)
    simp only [barencoDoublyControlledCircuit, Circuit.eval_cons, Circuit.eval_nil]
    rw [hctrl_ket V 1 (by decide) x]
    cases hx0 : x 0 <;> cases hx1 : x 1
    · -- (0, 0)
      have hupd0 : Function.update x 1 (x 1 ^^ x 0) = x := by
        funext i; fin_cases i <;> simp [hx0, hx1]
      simp only [Bool.false_eq_true, ↓reduceIte, cnotPlaced_eval_ket, hupd0]
      rw [hctrl_ket V⁻¹ 1 (by decide) x, hx1]
      simp only [Bool.false_eq_true, ↓reduceIte, cnotPlaced_eval_ket, hupd0]
      rw [hctrl_ket V 0 (by decide) x, hx0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ext y
      simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · rw [doublyControlled_apply, hx0, hx1]
        simp only [ket_apply, ↓reduceIte, mul_one, Bool.and_self, Bool.false_eq_true]
        have hyx : y = x ↔ (y 0 = false ∧ y 1 = false ∧ y 2 = x 2) := by
          constructor
          · intro h; subst h; exact ⟨hx0, hx1, rfl⟩
          · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2, hx0, hx1]
        rw [if_congr hyx rfl rfl]; split_ifs <;> simp_all
      · intro z _ hz; simp [ket_apply, hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · -- (0, 1)
      simp only [↓reduceIte, map_sum, map_smul, cnotPlaced_eval_ket]
      have hstep : ∀ b : Bool,
          Function.update (Function.update x 2 b) 1
            ((Function.update x 2 b) 1 ^^ (Function.update x 2 b) 0) =
            Function.update x 2 b := fun b ↦ by
        funext i; fin_cases i <;> simp [hx0, hx1]
      simp_rw [hstep, hctrl_ket V⁻¹ 1 (by decide)]
      have h1b : ∀ b : Bool, (Function.update x 2 b) 1 = true := fun b ↦ by simp [hx1]
      simp only [h1b, ↓reduceIte, map_sum, map_smul, cnotPlaced_eval_ket]
      have hupd2 : ∀ b c : Bool, Function.update (Function.update x 2 b) 2 c =
          Function.update x 2 c := fun b c ↦ Function.update_idem ..
      simp_rw [hupd2, hstep, hctrl_ket V 0 (by decide)]
      have h0c : ∀ c : Bool, (Function.update x 2 c) 0 = false := fun c ↦ by simp [hx0]
      simp only [h0c, Bool.false_eq_true, ↓reduceIte]
      ext y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · rw [doublyControlled_apply, hx0, hx1]
        simp only [↓reduceIte, mul_one, Bool.false_and, Bool.false_eq_true, Function.update_self]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol : ∀ c : Bool,
            ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) *
              (((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) *
                if y = Function.update x 2 c then 1 else 0) =
            (if c = x 2 then 1 else 0) * (if y = Function.update x 2 c then 1 else 0) := by
          intro c
          have hmul : ∑ b : Bool, ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ c) (fun _ ↦ b) *
              (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) =
              if c = x 2 then 1 else 0 := by
            have h := congrFun (congrFun hVinv (fun _ ↦ c)) (fun _ ↦ x 2)
            rw [Matrix.mul_apply, Matrix.one_apply] at h
            rw [← Fintype.sum_equiv boolEquivFin1 _ _ (fun _ ↦ rfl)] at h
            have hiff : ((fun _ : Fin 1 ↦ c) = fun _ ↦ x 2) ↔ c = x 2 :=
              ⟨fun h' ↦ congrFun h' 0, fun h' ↦ funext fun _ ↦ h'⟩
            simpa only [boolEquivFin1, Equiv.coe_fn_mk, hiff] using h
          calc ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) *
                (((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) *
                  if y = Function.update x 2 c then 1 else 0)
              = (∑ b : Bool, ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                  (fun _ ↦ c) (fun _ ↦ b) *
                  (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2)) *
                  (if y = Function.update x 2 c then 1 else 0) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
            _ = _ := by rw [hmul]
        simp_rw [hcol, Fintype.sum_bool]
        have hyx : (y = Function.update x 2 (x 2)) ↔
            (y 0 = false ∧ y 1 = true ∧ y 2 = x 2) := by
          rw [Function.update_eq_self]
          constructor
          · intro h; subst h; exact ⟨hx0, hx1, rfl⟩
          · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2, hx0, hx1]
        cases hx2 : x 2 <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          one_mul, zero_mul, add_zero, zero_add] <;>
          exact if_congr (by simpa [hx2] using hyx) rfl rfl |> fun h ↦ by
            rw [h]; split_ifs <;> simp_all
      · intro z _ hz; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · -- (1, 0)
      have hupd2 : ∀ b : Bool, Function.update (Function.update (Function.update x 1 true) 2 b) 1
          ((Function.update (Function.update x 1 true) 2 b) 1 ^^
            (Function.update (Function.update x 1 true) 2 b) 0) =
          Function.update x 2 b := fun b ↦ by
        funext i; fin_cases i <;> simp [hx0, hx1]
      have h0b : ∀ b : Bool, (Function.update x 2 b) 0 = true := fun b ↦ by simp [hx0]
      have hx1' : Function.update x 1 (x 1 ^^ x 0) = Function.update x 1 true := by
        simp [hx0, hx1]
      simp only [Bool.false_eq_true, ↓reduceIte, cnotPlaced_eval_ket, hx1',
        hctrl_ket V⁻¹ 1 (by decide), Function.update_self, map_sum, map_smul, hupd2,
        hctrl_ket V 0 (by decide), h0b]
      have hupd3 : ∀ b c : Bool, Function.update (Function.update x 2 b) 2 c =
          Function.update x 2 c := fun b c ↦ Function.update_idem ..
      simp_rw [hupd3]
      ext y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · rw [doublyControlled_apply, hx0, hx1]
        simp only [↓reduceIte, mul_one, Bool.and_false, Bool.false_eq_true]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol : ∀ c : Bool,
            ∑ b : Bool, ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ ↦ b) (fun _ ↦ (Function.update x 1 true) 2) *
              ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) *
                if y = Function.update x 2 c then 1 else 0) =
            (if c = x 2 then 1 else 0) * (if y = Function.update x 2 c then 1 else 0) := by
          intro c
          have h2 : (Function.update x 1 true) 2 = x 2 := by simp
          rw [h2]
          have hmul : ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ c) (fun _ ↦ b) *
              ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) =
              if c = x 2 then 1 else 0 := by
            have h := congrFun (congrFun hVV_inv (fun _ ↦ c)) (fun _ ↦ x 2)
            rw [Matrix.mul_apply, Matrix.one_apply] at h
            rw [← Fintype.sum_equiv boolEquivFin1 _ _ (fun _ ↦ rfl)] at h
            have hiff : ((fun _ : Fin 1 ↦ c) = fun _ ↦ x 2) ↔ c = x 2 :=
              ⟨fun h' ↦ congrFun h' 0, fun h' ↦ funext fun _ ↦ h'⟩
            simpa only [boolEquivFin1, Equiv.coe_fn_mk, hiff] using h
          calc ∑ b : Bool, ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ ↦ b) (fun _ ↦ x 2) *
                ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) *
                  if y = Function.update x 2 c then 1 else 0)
              = (∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                  (fun _ ↦ c) (fun _ ↦ b) *
                  ((V⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ ↦ b) (fun _ ↦ x 2)) *
                  (if y = Function.update x 2 c then 1 else 0) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
            _ = _ := by rw [hmul]
        simp_rw [hcol, Fintype.sum_bool]
        have hyx : (y = Function.update x 2 (x 2)) ↔
            (y 0 = true ∧ y 1 = false ∧ y 2 = x 2) := by
          rw [Function.update_eq_self]
          constructor
          · intro h; subst h; exact ⟨hx0, hx1, rfl⟩
          · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2, hx0, hx1]
        cases hx2 : x 2 <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          one_mul, zero_mul, add_zero, zero_add] <;>
          exact if_congr (by simpa [hx2] using hyx) rfl rfl |> fun h ↦ by
            rw [h]; split_ifs <;> simp_all
      · intro z _ hz; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · -- (1, 1)
      have hstep1 : ∀ b : Bool,
          Function.update (Function.update x 2 b) 1
            ((Function.update x 2 b) 1 ^^ (Function.update x 2 b) 0) =
            Function.update (Function.update x 2 b) 1 false := fun b ↦ by
        funext i; fin_cases i <;> simp [hx0, hx1]
      have hstep2 : ∀ b : Bool,
          Function.update (Function.update (Function.update x 2 b) 1 false) 1
            ((Function.update (Function.update x 2 b) 1 false) 1 ^^
              (Function.update (Function.update x 2 b) 1 false) 0) =
            Function.update x 2 b := fun b ↦ by
        funext i; fin_cases i <;> simp [hx0, hx1]
      have h1f : ∀ b : Bool, (Function.update (Function.update x 2 b) 1 false) 1 = false :=
        fun _ ↦ Function.update_self ..
      have h0b : ∀ b : Bool, (Function.update x 2 b) 0 = true := fun b ↦ by simp [hx0]
      have hupd3 : ∀ b c : Bool, Function.update (Function.update x 2 b) 2 c =
          Function.update x 2 c := fun b c ↦ Function.update_idem ..
      have hstep_all : ∀ b : Bool,
          (PlacedGate.mk 2 (Gate.controlled V) (twoWires 0 2 (by decide))).eval
            ((cnotPlaced 0 1 (by decide)).eval
              ((PlacedGate.mk 2 (Gate.controlled V⁻¹) (twoWires 1 2 (by decide))).eval
                ((cnotPlaced 0 1 (by decide)).eval (ket (Function.update x 2 b))))) =
            ∑ c : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) •
              ket (Function.update x 2 c) := fun b ↦ by
        rw [cnotPlaced_eval_ket, hstep1 b, hctrl_ket V⁻¹ 1 (by decide), h1f b]
        simp only [Bool.false_eq_true, ↓reduceIte, cnotPlaced_eval_ket]
        rw [hstep2 b, hctrl_ket V 0 (by decide), h0b b]
        simp only [↓reduceIte, Function.update_self, hupd3]
      simp only [↓reduceIte, map_sum, map_smul]
      have hsum_eq : ∑ b : Bool,
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) •
            (PlacedGate.mk 2 (Gate.controlled V) (twoWires 0 2 (by decide))).eval
              ((cnotPlaced 0 1 (by decide)).eval
                ((PlacedGate.mk 2 (Gate.controlled V⁻¹) (twoWires 1 2 (by decide))).eval
                  ((cnotPlaced 0 1 (by decide)).eval (ket (Function.update x 2 b))))) =
          ∑ b : Bool,
            (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) •
              ∑ c : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) •
                ket (Function.update x 2 c) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [hstep_all b]
      rw [hsum_eq]
      ext y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x]
      · rw [doublyControlled_apply, hx0, hx1]
        simp only [↓reduceIte, mul_one, Bool.and_self]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol : ∀ c : Bool,
            ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) *
              ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) *
                if y = Function.update x 2 c then 1 else 0) =
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ x 2) *
              (if y = Function.update x 2 c then 1 else 0) := by
          intro c
          have hmul : ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ c) (fun _ ↦ b) *
              (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) =
              (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ x 2) := by
            have h := congrFun (congrFun hVV (fun _ ↦ c)) (fun _ ↦ x 2)
            rw [Matrix.mul_apply] at h
            rw [← Fintype.sum_equiv boolEquivFin1 _ _ (fun _ ↦ rfl)] at h
            simpa only [boolEquivFin1, Equiv.coe_fn_mk] using h
          calc ∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2) *
                ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ c) (fun _ ↦ b) *
                  if y = Function.update x 2 c then 1 else 0)
              = (∑ b : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                  (fun _ ↦ c) (fun _ ↦ b) *
                  (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x 2)) *
                  (if y = Function.update x 2 c then 1 else 0) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
            _ = _ := by rw [hmul]
        simp_rw [hcol, Fintype.sum_bool]
        have hupd_eq : ∀ c : Bool, (y = Function.update x 2 c) ↔
            (y 0 = true ∧ y 1 = true ∧ y 2 = c) := fun c ↦ by
          constructor
          · intro h; subst h; exact ⟨by simp [hx0], by simp [hx1], by simp⟩
          · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2, hx0, hx1]
        cases hy2 : y 2 <;> simp [hupd_eq, hy2]
      · intro z _ hz; simp [hz]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  ext y x
  have hx := congrFun (congrArg WithLp.ofLp (heval x)) y
  have hcol : ∀ (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ),
      (M *ᵥ (ket x).ofLp) y = M y x := fun M ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro z _ hz; simp [ket_apply, hz]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simpa only [Circuit.eval, unitaryEquiv_apply, hcol] using hx

/-- Lift a 2-qubit circuit onto two wires `(c, t)` of a 3-qubit register. -/
def liftCircuit2To3 (c t : Fin 3) (h : c ≠ t) (C : Circuit 2) : Circuit 3 :=
  C.map fun g ↦ ⟨g.arity, g.gate, g.wires.trans (twoWires c t h)⟩

/-- Explicit 14-gate circuit (**8 CNOTs + 6 single-qubit `R_z` gates**) implementing
`doublyControlled (gateRz θ)` (`main.tex:631`). -/
noncomputable def barencoDoublyControlledRzCircuit (θ : ℝ) : Circuit 3 :=
  liftCircuit2To3 1 2 (by decide) (barencoControlledRzCircuit (θ / 2)) ++
  [cnotPlaced 0 1 (by decide)] ++
  liftCircuit2To3 1 2 (by decide) (barencoControlledRzCircuit (-(θ / 2))) ++
  [cnotPlaced 0 1 (by decide)] ++
  liftCircuit2To3 0 2 (by decide) (barencoControlledRzCircuit (θ / 2))

private lemma liftCircuit2To3_matrix (c t : Fin 3) (h : c ≠ t) (C : Circuit 2) :
    (liftCircuit2To3 c t h C).matrix = place (twoWires c t h) C.matrix := by
  induction C with
  | nil => simp [liftCircuit2To3]
  | cons g tl ih =>
    rw [liftCircuit2To3, List.map_cons, Circuit.matrix_cons, Circuit.matrix_cons, map_mul]
    change (liftCircuit2To3 c t h tl).matrix * _ = _
    rw [ih]
    congr 1
    apply Subtype.ext
    ext y x
    rw [PlacedGate.matrix_apply, place_apply]
    have hcomp : ∀ (z : Fin 3 → Bool), (z ∘ twoWires c t h) ∘ g.wires =
        z ∘ g.wires.trans (twoWires c t h) := fun _ ↦ rfl
    rw [PlacedGate.matrix_apply, hcomp]
    have hiff :
        (∀ j : Fin 3, (¬ ∃ i : Fin g.arity, (g.wires.trans (twoWires c t h)) i = j) → y j = x j) ↔
        ((∀ j : Fin 3, (¬ ∃ i : Fin 2, twoWires c t h i = j) → y j = x j) ∧
         (∀ k : Fin 2, (¬ ∃ i : Fin g.arity, g.wires i = k) →
           (y ∘ twoWires c t h) k = (x ∘ twoWires c t h) k)) := by
      constructor
      · intro h1
        refine ⟨fun j hj ↦ h1 j fun ⟨i, hi⟩ ↦ hj ⟨g.wires i, hi⟩, fun k hk ↦ ?_⟩
        exact h1 (twoWires c t h k) fun ⟨i, hi⟩ ↦ hk ⟨i, (twoWires c t h).injective hi⟩
      · rintro ⟨h2, h3⟩ j hj
        by_cases hj2 : ∃ k : Fin 2, twoWires c t h k = j
        · obtain ⟨k, rfl⟩ := hj2
          exact h3 k fun ⟨i, hi⟩ ↦ hj ⟨i, by simp [hi]⟩
        · exact h2 j hj2
    by_cases hL : ∀ j : Fin 3,
        (¬ ∃ i : Fin g.arity, (g.wires.trans (twoWires c t h)) i = j) → y j = x j
    · obtain ⟨h2, h3⟩ := hiff.mp hL
      rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true h3)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hL)]
      by_cases h2 : ∀ j : Fin 3, (¬ ∃ i : Fin 2, twoWires c t h i = j) → y j = x j
      · have h3 : ¬ (∀ k : Fin 2, (¬ ∃ i : Fin g.arity, g.wires i = k) →
            (y ∘ twoWires c t h) k = (x ∘ twoWires c t h) k) :=
          fun h3 ↦ hL (hiff.mpr ⟨h2, h3⟩)
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h3)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- **Section III.C (`main.tex:631`)**: `barencoDoublyControlledRzCircuit θ` implements
`doublyControlled (gateRz θ)` using exactly 8 CNOTs and 6 single-qubit `R_z` gates (14 gates). -/
theorem barenco_doublyControlled_rz_eq (θ : ℝ) :
    ((barencoDoublyControlledRzCircuit θ).matrix : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      (doublyControlled (gateRz θ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) ∧
    (barencoDoublyControlledRzCircuit θ).length = 14 := by
  refine ⟨?_, by simp [barencoDoublyControlledRzCircuit, liftCircuit2To3,
    barencoControlledRzCircuit]⟩
  have hsq : gateRz (θ / 2) * gateRz (θ / 2) = gateRz θ := by
    rw [gateRz_mul]; congr 1; ring
  have h1 : (barencoControlledRzCircuit (θ / 2)).matrix = Gate.controlled (gateRz (θ / 2)) :=
    Subtype.ext (barenco_singlyControlled_rz (θ / 2))
  have h2 : (barencoControlledRzCircuit (-(θ / 2))).matrix =
      Gate.controlled (gateRz (θ / 2))⁻¹ := by
    rw [← gateRz_neg]
    exact Subtype.ext (barenco_singlyControlled_rz (-(θ / 2)))
  have hEq : (barencoDoublyControlledRzCircuit θ).matrix =
      (barencoDoublyControlledCircuit (gateRz (θ / 2))).matrix := by
    simp only [barencoDoublyControlledRzCircuit, barencoDoublyControlledCircuit,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      liftCircuit2To3_matrix, h1, h2, PlacedGate.matrix, mul_assoc]
  rw [hEq]
  exact barenco_doublyControlled_eq (gateRz θ) (gateRz (θ / 2)) hsq

/-- Exact gate counts of `barencoControlledRzCircuit` (`main.tex:631`): 2 CNOTs and 2 `R_z`s. -/
theorem barencoControlledRzCircuit_gateCounts (θ : ℝ) :
    twoQubitGateCount (barencoControlledRzCircuit θ) = 2 ∧
    singleQubitGateCount (barencoControlledRzCircuit θ) = 2 := by
  simp [barencoControlledRzCircuit]

/-- Exact gate counts of `barencoDoublyControlledRzCircuit` (`main.tex:631`):
8 CNOTs and 6 single-qubit `R_z` gates. -/
theorem barencoDoublyControlledRzCircuit_gateCounts (θ : ℝ) :
    twoQubitGateCount (barencoDoublyControlledRzCircuit θ) = 8 ∧
    singleQubitGateCount (barencoDoublyControlledRzCircuit θ) = 6 := by
  simp [barencoDoublyControlledRzCircuit, liftCircuit2To3, barencoControlledRzCircuit]

/-! ### Section III.C ancilla-copy controlled Pauli-string circuit (`main.tex:621-629`) -/

/-- Copy-CNOT layer copying each control qubit `c` into its paired fresh ancilla qubit `α`. -/
noncomputable def copyControlsCircuit {N : ℕ}
    (pairs : List { p : Fin N × Fin N // p.1 ≠ p.2 }) : Circuit N :=
  pairs.map fun p ↦ cnotPlaced p.1.1 p.1.2 p.2

/-- `copyControlsCircuit` uses exactly `pairs.length` CNOTs. -/
theorem copyControlsCircuit_twoQubitGateCount {N : ℕ}
    (pairs : List { p : Fin N × Fin N // p.1 ≠ p.2 }) :
    twoQubitGateCount (copyControlsCircuit pairs) = pairs.length := by
  induction pairs with
  | nil => simp [copyControlsCircuit]
  | cons a tl ih =>
    simp only [copyControlsCircuit, List.map_cons, twoQubitGateCount_cons, cnotPlaced_arity,
      ↓reduceIte, List.length_cons]
    simp only [copyControlsCircuit] at ih
    omega

/-- Multi-controlled `R_z(θ)` unitary on `N` qubits controlled on every `α ∈ ancs` and acting on
target `t` (`t ∉ ancs`). -/
noncomputable def multiControlledRzMatrix {N : ℕ} (ancs : List (Fin N)) (t : Fin N) (θ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x ↦
    if ∀ α ∈ ancs, x α = true then
      if x t then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
    else 1

private lemma exp_i_phase_mul_conj (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) =
      1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : Complex.I * (r : ℂ) + (starRingEnd ℂ) (Complex.I * (r : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h, Complex.exp_zero]

/-- `multiControlledRzMatrix` is unitary. -/
theorem multiControlledRzMatrix_mem_unitaryGroup {N : ℕ} (ancs : List (Fin N)) (t : Fin N) (θ : ℝ) :
    multiControlledRzMatrix ancs t θ ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single x]
  · simp only [multiControlledRzMatrix, Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      split_ifs
      · simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using exp_i_phase_mul_conj (θ / 2)
      · have h := exp_i_phase_mul_conj (-(θ / 2))
        have heq : Complex.I * ((-(θ / 2) : ℝ) : ℂ) = -(Complex.I * ((θ : ℂ) / 2)) := by
          push_cast; ring
        simpa [heq] using h
      · simp
    · simp [hyx]
  · intro z _ hz
    simp [multiControlledRzMatrix, Matrix.star_apply, Matrix.diagonal_apply, Ne.symm hz]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Bitstring update induced by copying each control qubit in `ctrls` via CNOT into its paired
fresh copy-ancilla in `ancs`. -/
@[expose] def copyBitFn {N : ℕ} (ctrls ancs : List (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  (List.zip ctrls ancs).foldl (fun s p ↦ Function.update s p.2 (s p.2 ^^ s p.1)) x

private lemma foldl_copy_apply {N : ℕ} (ps : List (Fin N × Fin N)) (x : Fin N → Bool)
    (hdisj : ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2) (hnd : (ps.map Prod.snd).Nodup) (m : Fin N) :
    (ps.foldl (fun s p ↦ Function.update s p.2 (s p.2 ^^ s p.1)) x) m =
      match ps.find? (fun p ↦ p.2 == m) with
      | some p => x m ^^ x p.1
      | none => x m := by
  induction ps generalizing x with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hdisj_tl : ∀ a ∈ tl, ∀ b ∈ tl, a.1 ≠ b.2 := fun a ha b hb ↦
      hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.foldl_cons, List.find?_cons]
    rw [ih _ hdisj_tl hnd.2]
    by_cases hm : p.2 = m
    · subst hm
      simp only [beq_self_eq_true]
      have hnone : tl.find? (fun q ↦ q.2 == p.2) = none := by
        rw [List.find?_eq_none]
        intro q hq hbeq
        exact hnd.1 ((eq_of_beq hbeq) ▸ List.mem_map_of_mem hq)
      rw [hnone]
      dsimp only
      exact Function.update_self p.2 (x p.2 ^^ x p.1) x
    · rw [beq_false_of_ne hm]
      cases hfind : tl.find? (fun q ↦ q.2 == m) with
      | none =>
        dsimp only
        exact Function.update_of_ne (Ne.symm hm) _ _
      | some q =>
        dsimp only
        have hqmem : q ∈ tl := List.mem_of_find?_eq_some hfind
        have hq1 : q.1 ≠ p.2 := hdisj q (List.mem_cons_of_mem _ hqmem) p (List.mem_cons_self ..)
        rw [Function.update_of_ne (Ne.symm hm), Function.update_of_ne hq1]

private lemma copyBitFn_involutive {N : ℕ} {ctrls ancs : List (Fin N)}
    (hlen : ctrls.length = ancs.length) (hancs_nd : ancs.Nodup)
    (hdisj_ca : List.Disjoint ctrls ancs) :
    Function.Involutive (copyBitFn ctrls ancs) := by
  have hdisj_zip : ∀ p ∈ List.zip ctrls ancs, ∀ q ∈ List.zip ctrls ancs, p.1 ≠ q.2 := by
    intro p hp q hq heq
    exact hdisj_ca (List.of_mem_zip hp).1 (heq ▸ (List.of_mem_zip hq).2)
  have hnd_zip : ((List.zip ctrls ancs).map Prod.snd).Nodup := by
    have : (List.zip ctrls ancs).map Prod.snd = ancs := List.map_snd_zip (le_of_eq hlen.symm)
    rwa [this]
  intro x
  funext m
  dsimp only [copyBitFn]
  rw [foldl_copy_apply _ _ hdisj_zip hnd_zip m]
  cases hfind : (List.zip ctrls ancs).find? (fun p ↦ p.2 == m) with
  | none =>
    dsimp only
    rw [foldl_copy_apply _ _ hdisj_zip hnd_zip m, hfind]
  | some p =>
    dsimp only
    have hpmem : p ∈ List.zip ctrls ancs := List.mem_of_find?_eq_some hfind
    have hp1_none : (List.zip ctrls ancs).find? (fun q ↦ q.2 == p.1) = none := by
      rw [List.find?_eq_none]
      intro q hq hbeq
      exact hdisj_zip p hpmem q hq (eq_of_beq hbeq).symm
    rw [foldl_copy_apply _ _ hdisj_zip hnd_zip m, hfind,
      foldl_copy_apply _ _ hdisj_zip hnd_zip p.1, hp1_none]
    dsimp only
    simp

/-- **Section III.C (`main.tex:621-629`, Fig. `\ref{doubly controlled double}`)**:
On any computational basis state `|x⟩` whose copy-ancillas `ancs` start in `|0⟩`, copying the
control bits `ctrls` into `ancs` via CNOTs, executing the Pauli-string exponential circuit with
`multiControlledRzMatrix ancs last θ` in the middle (so `ancs` are untouched by the CNOT cascade),
and uncomputing `ancs` via the same CNOTs applies `exp (-i (θ / 2) P)` when all controls are `1`
and the identity otherwise — while cleanly restoring all `ancs` to `|0⟩`. -/
theorem ancilla_copy_controlled_pauli_exp {N : ℕ}
    (P : PauliString N) (wires : List (Fin N)) (hnd : wires.Nodup)
    (hsupp : ∀ m : Fin N, m ∈ wires ↔ P m ≠ .I) (hne : wires ≠ [])
    (ctrls ancs : List (Fin N)) (hlen : ctrls.length = ancs.length)
    (hancs_nd : ancs.Nodup)
    (hdisj_ca : List.Disjoint ctrls ancs)
    (hancs_off : ∀ α ∈ ancs, P α = .I)
    (hctrls_diag : ∀ c ∈ ctrls, P c = .I ∨ P c = .Z)
    (θ : ℝ) :
    let copyU : unitaryGroup (Fin N → Bool) ℂ :=
      ⟨Matrix.of fun y x ↦ if y = copyBitFn ctrls ancs x then 1 else 0, by
        have hfinv : Function.Involutive (copyBitFn ctrls ancs) :=
          copyBitFn_involutive hlen hancs_nd hdisj_ca
        rw [Matrix.mem_unitaryGroup_iff]
        ext y x
        rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (copyBitFn ctrls ancs y)]
        · simp only [Matrix.star_apply, Matrix.of_apply, hfinv y, ↓reduceIte, one_mul, eq_comm]
          by_cases hyx : y = x <;> simp [hyx]
        · intro z _ hz
          have hne' : y ≠ copyBitFn ctrls ancs z := fun h ↦ hz (by rw [h, hfinv z])
          simp [Matrix.of_apply, hne']
        · intro hm; exact (hm (Finset.mem_univ _)).elim⟩
    let midU : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      ((basisChangePost P).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      (Circuit.matrix (cnotCascade wires hnd).reverse :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      multiControlledRzMatrix ancs (wires.getLast hne) θ *
      ((cnotCascade wires hnd).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      ((basisChangePre P).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    ∀ x : Fin N → Bool, (∀ α ∈ ancs, x α = false) →
      ((copyU : Matrix _ _ ℂ) * midU * (copyU : Matrix _ _ ℂ)) *ᵥ (ket x).ofLp =
        if ∀ c ∈ ctrls, x c = true then
          NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliStringMatrix P) *ᵥ (ket x).ofLp
        else (ket x).ofLp := by
  intro copyU midU x hanc0
  let f := copyBitFn ctrls ancs
  have hff : Function.Involutive f := copyBitFn_involutive hlen hancs_nd hdisj_ca
  have hcopy_ket : ∀ z : Fin N → Bool,
      (copyU : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *ᵥ (ket z).ofLp = (ket (f z)).ofLp := by
    intro z
    ext y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
    · simp [copyU, ket_apply, f]
    · intro w _ hw; simp [ket_apply, hw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hdisj_zip : ∀ p ∈ List.zip ctrls ancs, ∀ q ∈ List.zip ctrls ancs, p.1 ≠ q.2 := by
    intro p hp q hq heq
    exact hdisj_ca (List.of_mem_zip hp).1 (heq ▸ (List.of_mem_zip hq).2)
  have hnd_zip : ((List.zip ctrls ancs).map Prod.snd).Nodup := by
    have : (List.zip ctrls ancs).map Prod.snd = ancs := List.map_snd_zip (le_of_eq hlen.symm)
    rwa [this]
  have hf_eval : ∀ z m, f z m = match (List.zip ctrls ancs).find? (fun p ↦ p.2 == m) with
      | some p => z m ^^ z p.1
      | none => z m := fun z m ↦ foldl_copy_apply _ z hdisj_zip hnd_zip m
  have hf_off_ancs : ∀ z m, m ∉ ancs → f z m = z m := by
    intro z m hm
    rw [hf_eval]
    have hnone : (List.zip ctrls ancs).find? (fun p ↦ p.2 == m) = none := by
      rw [List.find?_eq_none]
      intro p hp hbeq
      exact hm ((eq_of_beq hbeq) ▸ (List.of_mem_zip hp).2)
    rw [hnone]
  have hf_ancs_all : (∀ α ∈ ancs, f x α = true) ↔ (∀ c ∈ ctrls, x c = true) := by
    constructor
    · intro hall c hc
      obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hc
      have hk' : k < ancs.length := hlen ▸ hk
      have hpair : (ctrls[k], ancs[k]) ∈ List.zip ctrls ancs := by
        rw [← List.getElem_zip (i := k) (h := by simp [hk, hk'])]
        exact List.getElem_mem _
      have hα := hall ancs[k] (List.getElem_mem hk')
      rw [hf_eval] at hα
      cases hfind : (List.zip ctrls ancs).find? (fun p ↦ p.2 == ancs[k]) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind _ hpair
        simp at hnone
      | some p =>
        rw [hfind] at hα
        dsimp only at hα
        have hpmem : p ∈ List.zip ctrls ancs := List.mem_of_find?_eq_some hfind
        have hbeq : (p.2 == ancs[k]) = true :=
          List.find?_some (p := fun q : Fin N × Fin N ↦ q.2 == ancs[k]) hfind
        have hp2 : p.2 = ancs[k] := eq_of_beq hbeq
        have hp1 : p.1 = ctrls[k] := by
          obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hpmem
          simp only [List.length_zip, hlen, min_self] at hj
          rw [List.getElem_zip] at hpj
          have hjk : j = k := by
            have ha2 : ancs[j] = ancs[k] := by rw [← hp2, ← hpj]
            exact (List.Nodup.getElem_inj_iff hancs_nd).mp ha2
          subst hjk
          exact (congrArg Prod.fst hpj).symm
        rw [hp1, hck, hanc0 ancs[k] (List.getElem_mem hk'), Bool.false_xor] at hα
        exact hα
    · intro hall α hα
      rw [hf_eval]
      obtain ⟨k, hk, hαk⟩ := List.getElem_of_mem hα
      have hk' : k < ctrls.length := hlen.symm ▸ hk
      have hpair : (ctrls[k], ancs[k]) ∈ List.zip ctrls ancs := by
        rw [← List.getElem_zip (i := k) (h := by simp [hk, hk'])]
        exact List.getElem_mem _
      cases hfind : (List.zip ctrls ancs).find? (fun p ↦ p.2 == α) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind _ hpair
        simp [hαk] at hnone
      | some p =>
        dsimp only
        have hpmem : p ∈ List.zip ctrls ancs := List.mem_of_find?_eq_some hfind
        rw [hanc0 α hα, Bool.false_xor]
        exact hall p.1 (List.of_mem_zip hpmem).1
  -- Bind concrete matrix views to avoid transparency issues during rewriting.
  let Bpre : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (basisChangePre P).matrix
  let Bpost : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (basisChangePost P).matrix
  let Cas : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (cnotCascade wires hnd).matrix
  let CasRev : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    Circuit.matrix (cnotCascade wires hnd).reverse
  let RzMid : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    (placeSingle (gateRz θ) (wires.getLast hne)).matrix
  have hwires_off : ∀ α ∈ ancs, α ∉ wires := fun α hα hw ↦ (hsupp α).mp hw (hancs_off α hα)
  have hmid_ancs : ∀ z : Fin N → Bool, (∀ α ∈ ancs, z α = f x α) →
      midU *ᵥ (ket z).ofLp =
        if ∀ c ∈ ctrls, x c = true then
          NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliStringMatrix P) *ᵥ (ket z).ofLp
        else (ket z).ofLp := by
    intro z hz_ancs
    have hpre_ancs : ∀ w : Fin N → Bool, Bpre w z ≠ 0 → ∀ α ∈ ancs, w α = z α := by
      intro w hw α hα
      change ((basisChangePre P).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) w z ≠ 0 at hw
      rw [basisChangePre_eq_conjTranspose, Matrix.conjTranspose_apply,
        basisChangePost_matrix_apply] at hw
      by_contra hne'
      apply hw
      rw [star_eq_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ α) ?_
      rw [single_basis_matrix_apply, hancs_off α hα]
      simp [Ne.symm hne']
    have hcas_ancs : ∀ w : Fin N → Bool, ∀ α ∈ ancs, cascadeRun wires w α = w α := fun w α hα ↦
      cascadeRun_of_not_mem wires w (hwires_off α hα)
    have hmid_step : ∀ w : Fin N → Bool, (∀ α ∈ ancs, w α = f x α) →
        multiControlledRzMatrix ancs (wires.getLast hne) θ *ᵥ (ket w).ofLp =
          if ∀ c ∈ ctrls, x c = true then RzMid *ᵥ (ket w).ofLp else (ket w).ofLp := by
      intro w hw
      have hcond : (∀ α ∈ ancs, w α = true) ↔ (∀ c ∈ ctrls, x c = true) := by
        rw [← hf_ancs_all]
        exact ⟨fun h α hα ↦ hw α hα ▸ h α hα, fun h α hα ↦ (hw α hα).symm ▸ h α hα⟩
      ext y
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
      · simp only [multiControlledRzMatrix, Matrix.diagonal_apply, ket_apply, ↓reduceIte, mul_one]
        by_cases hyw : y = w
        · subst hyw
          simp only [↓reduceIte]
          by_cases hctrl : ∀ c ∈ ctrls, x c = true
          · have hw1 : ∀ α ∈ ancs, y α = true := hcond.mpr hctrl
            rw [ite_eq_left_of_eq_true _ _ (eq_true hw1),
              ite_eq_left_of_eq_true _ _ (eq_true hctrl)]
            have hR := congrFun (congrArg WithLp.ofLp
              (placeSingle_rz_eval_ket (wires.getLast hne) θ y)) y
            simp only [PlacedGate.eval, unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul,
              ket_apply, ↓reduceIte, mul_one] at hR
            change _ = (RzMid *ᵥ (ket y).ofLp) y
            rw [show (RzMid *ᵥ (ket y).ofLp) y = _ from hR]
          · have hw0 : ¬ (∀ α ∈ ancs, y α = true) := fun h ↦ hctrl (hcond.mp h)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hw0),
              ite_eq_right_of_eq_false _ _ (eq_false hctrl)]
            simp [ket_apply]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hyw)]
          by_cases hctrl : ∀ c ∈ ctrls, x c = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hctrl)]
            have hR := congrFun (congrArg WithLp.ofLp
              (placeSingle_rz_eval_ket (wires.getLast hne) θ w)) y
            simp only [PlacedGate.eval, unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul,
              ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hyw), mul_zero] at hR
            exact hR.symm
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hctrl)]
            simp [ket_apply, hyw]
      · intro u _ hu; simp [ket_apply, hu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hdecomp : Bpre *ᵥ (ket z).ofLp = ∑ w : Fin N → Bool, (Bpre w z) • (ket w).ofLp := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq Finset.univ y (fun w ↦ Bpre w z)]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
      · simp [ket_apply]
      · intro u _ hu; simp [ket_apply, hu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hact : (multiControlledRzMatrix ancs (wires.getLast hne) θ * Cas * Bpre) *ᵥ (ket z).ofLp =
        if ∀ c ∈ ctrls, x c = true then
          (RzMid * Cas * Bpre) *ᵥ (ket z).ofLp
        else (Cas * Bpre) *ᵥ (ket z).ofLp := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdecomp,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      by_cases hctrl : ∀ c ∈ ctrls, x c = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hctrl), Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hdecomp, Matrix.mulVec_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Matrix.mulVec_smul]
        by_cases hw0 : Bpre w z = 0
        · simp [hw0]
        · congr 1
          have hcas_ket : Cas *ᵥ (ket w).ofLp = (ket (cascadeRun wires w)).ofLp :=
            congrArg WithLp.ofLp (cnotCascade_eval_ket wires hnd w)
          rw [hcas_ket, hmid_step (cascadeRun wires w)
            (fun α hα ↦ by rw [hcas_ancs w α hα, hpre_ancs w hw0 α hα, hz_ancs α hα]),
            ite_eq_left_of_eq_true _ _ (eq_true hctrl)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hctrl)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Matrix.mulVec_smul]
        by_cases hw0 : Bpre w z = 0
        · simp [hw0]
        · congr 1
          have hcas_ket : Cas *ᵥ (ket w).ofLp = (ket (cascadeRun wires w)).ofLp :=
            congrArg WithLp.ofLp (cnotCascade_eval_ket wires hnd w)
          rw [hcas_ket, hmid_step (cascadeRun wires w)
            (fun α hα ↦ by rw [hcas_ancs w α hα, hpre_ancs w hw0 α hα, hz_ancs α hα]),
            ite_eq_right_of_eq_false _ _ (eq_false hctrl)]
    have hmid_assoc : midU = (Bpost * CasRev) *
        (multiControlledRzMatrix ancs (wires.getLast hne) θ * Cas * Bpre) := by
      simp only [midU, Bpost, CasRev, Cas, Bpre, Matrix.mul_assoc]
    rw [hmid_assoc, ← Matrix.mulVec_mulVec, hact]
    by_cases hctrl : ∀ c ∈ ctrls, x c = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hctrl),
        ite_eq_left_of_eq_true _ _ (eq_true hctrl), Matrix.mulVec_mulVec,
        ← pauliExpCircuit_matrix_eq P wires hnd hsupp hne θ,
        pauliExpCircuit_matrix_factor P wires hnd hne θ]
      congr 1
      simp only [Bpost, CasRev, RzMid, Cas, Bpre, Matrix.mul_assoc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hctrl),
        ite_eq_right_of_eq_false _ _ (eq_false hctrl), Matrix.mulVec_mulVec]
      have hcancel_cas : CasRev * Cas = 1 := by
        ext y u
        have h := congrFun (congrArg WithLp.ofLp (cnotCascade_reverse_eval wires hnd (ket u))) y
        have hcol : ∀ (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
            (M *ᵥ (ket u).ofLp) y = M y u := fun M ↦ by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u]
          · simp [ket_apply]
          · intro w _ hw; simp [ket_apply, hw]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec_mulVec] at h
        change (CasRev * Cas) y u = (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y u
        rw [← hcol (CasRev * Cas)]
        simpa [ket_apply, Matrix.one_apply, CasRev, Cas] using h
      have hcancel_b : Bpost * Bpre = 1 := by
        dsimp only [Bpost, Bpre]
        rw [basisChangePre_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp (Circuit.matrix (basisChangePost P)).2
      have hprod1 : (Bpost * CasRev) * (Cas * Bpre) = 1 := by
        calc (Bpost * CasRev) * (Cas * Bpre) = Bpost * (CasRev * Cas) * Bpre := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hcancel_cas, mul_one, hcancel_b]
      rw [hprod1, Matrix.one_mulVec]
  -- Finally, combine the initial copy, middle step, and final uncompute!
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcopy_ket x,
    hmid_ancs (f x) (fun _ _ ↦ rfl)]
  have hP_comm_copy :
      (copyU : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * pauliStringMatrix P =
        pauliStringMatrix P * (copyU : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    ext y z
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (f y)]
    · rw [Finset.sum_eq_single (f z)]
      · change (if y = f (f y) then (1 : ℂ) else 0) * pauliStringMatrix P (f y) z =
          pauliStringMatrix P y (f z) * (if f z = f z then 1 else 0)
        simp only [hff y, ↓reduceIte, one_mul, mul_one]
        rw [pauliStringMatrix_apply, pauliStringMatrix_apply]
        by_cases hctrl_eq : ∀ c ∈ ctrls, y c = z c
        · refine Finset.prod_congr rfl fun m _ ↦ ?_
          by_cases hm : m ∈ ancs
          · rw [hancs_off m hm, singlePauliMatrix_I, Matrix.one_apply, Matrix.one_apply]
            have hiff : (f y m = z m) ↔ (y m = f z m) := by
              rw [hf_eval y m, hf_eval z m]
              cases hfind : (List.zip ctrls ancs).find? (fun p ↦ p.2 == m) with
              | none => rfl
              | some p =>
                dsimp only
                have hp1 : p.1 ∈ ctrls := (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).1
                rw [hctrl_eq p.1 hp1]
                cases y m <;> cases z m <;> cases z p.1 <;> decide
            exact if_congr hiff rfl rfl
          · rw [hf_off_ancs y m hm, hf_off_ancs z m hm]
        · push Not at hctrl_eq
          obtain ⟨c, hc, hne_c⟩ := hctrl_eq
          have hc_not_ancs : c ∉ ancs := fun hca ↦ hdisj_ca hc hca
          have hzero : ∀ a b : Bool, a ≠ b → singlePauliMatrix (P c) a b = 0 := fun a b hab ↦ by
            rcases hctrls_diag c hc with hI | hZ
            · rw [hI, singlePauliMatrix_I, Matrix.one_apply_ne hab]
            · rw [hZ, singlePauliMatrix_Z, Cslib.Quantum.pauliZ_apply,
                ite_eq_right_of_eq_false _ _ (eq_false hab)]
          rw [Finset.prod_eq_zero (Finset.mem_univ c)
              (hzero _ _ (by rw [hf_off_ancs y c hc_not_ancs]; exact hne_c)),
            Finset.prod_eq_zero (Finset.mem_univ c)
              (hzero _ _ (by rw [hf_off_ancs z c hc_not_ancs]; exact hne_c))]
      · intro w _ hw
        change pauliStringMatrix P y w * (if w = f z then 1 else 0) = 0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hw), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro w _ hw
      have hne' : y ≠ f w := fun h ↦ hw (by rw [h, hff w])
      change (if y = f w then (1 : ℂ) else 0) * pauliStringMatrix P w z = 0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  split_ifs with hctrl
  · have hP_sq : pauliStringMatrix P ^ 2 = 1 := by rw [pow_two, pauliStringMatrix_mul_self]
    rw [exp_neg_i_half_of_sq_eq_one _ hP_sq θ, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP_comm_copy, ← Matrix.mulVec_mulVec,
      hcopy_ket (f x), hff x, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  · rw [hcopy_ket (f x), hff x]

end Papers.arxiv_2111_02589
