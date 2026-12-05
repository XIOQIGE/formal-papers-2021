module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Debasmita Bhoumik, Dhiraj
   Madan, Dhinakaran Vinayagamurthy, Shesha Raghunathan, Susmita Sur-Kolay, "Depth Optimized
   Ansatz Circuit in QAOA for Max-Cut", arXiv:2110.04637, https://arxiv.org/abs/2110.04637.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2110_04637.Defs

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QAOA for Max-Cut and Rooted Spanning Tree CNOT-Reduction

This module formalizes the quantum circuit model and ansatz equivalence results from Sections 1,
2.1, 2.2, and 5.2 of *Depth Optimized Ansatz Circuit in QAOA for Max-Cut* (`arXiv:2110.04637`),
built directly on `Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Gate.hadamard`,
`Gate.cnot`, `Gate.not`, `ket`) from `CslibFrontier`:

- Parameterized single-qubit rotation gates `gateRz` and `gateRx`, placed register gates
  (`placedHadamard`, `placedRz`, `placedRx`, `placedCnot`, `placedPauliX`), and the uniform
  superposition initial state `uniformSuperposition` (`|+⟩^{⊗ n}`, `main.tex:137`).
- Max-Cut problem Hamiltonian `H_P = ∑_{(j,k) ∈ E} (I - Z_j Z_k) / 2` (`maxCutHamiltonian`,
  `main.tex:139`), problem unitary factorization `U(H_P, γ) = ∏_{(j,k) ∈ E} U(H_P^{(j,k)})`
  (`maxCutUnitary_eq_noncommProd_edges`, Eq. (2), `main.tex:141-144`), level-`p` QAOA state
  `qaoaState` (Eq. (1), `main.tex:113-116`), and fidelity / success probability `successProb`
  (`P_success = |⟨ψ | ψ_e⟩|²`, `main.tex:539`).
- Full 2-CNOT edge circuit (`fullEdgeCircuit`, Fig. 1, `main.tex:150-155`) vs. reduced 1-CNOT
  edge circuit (`reducedEdgeCircuit`), exact phase-angle relations for `θ = -γ` and `θ = 2γ`,
  and commutativity of disjoint edge circuits (`disjoint_reducedEdgeCircuit_comm`).
- **Rooted Spanning Tree CNOT-Reduction Theorem (`ansatz_cnot_reduction_eval_eq`,
  `optimizedAnsatzCircuit_cnotCount`, `main.tex:176-206`)**: for any rooted spanning tree
  `(T, hT, r)` of `G` and any edge ordering `L` satisfying Conditions (i) and (ii) of Section 2.2
  (`ValidTreeEdgeOrder`), removing the first CNOT gate on all `n - 1` tree edges yields an
  identically equal quantum state on `|+⟩^{⊗ n}` while reducing the CNOT count by exactly `n - 1`.
- Non-equivalence witness at level `p = 2` (`reduced_ne_full_at_level_two`, `main.tex:184`) and
  layered ordering extraction from any `TreeStepSchedule` (`exists_validTreeEdgeOrder_of_schedule`).
-/

public section

namespace Papers.arxiv_2110_04637

open Cslib.Quantum Matrix SimpleGraph

/-! ### Single-Qubit Rotation Gates and Placed Register Gates -/

section Gates

private theorem exp_I_mul_conj_eq_one (a : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (a : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (a : ℂ) + (starRingEnd ℂ) (Complex.I * (a : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

/-- Single-qubit `Z`-rotation gate `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def gateRz (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
      else 0, by
    have hpos : Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℂ) / 2))) = 1 := by
      simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using exp_I_mul_conj_eq_one (θ / 2)
    have hneg : Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) = 1 := by
      have h := exp_I_mul_conj_eq_one (-(θ / 2))
      have heq : Complex.I * ((-(θ / 2) : ℝ) : ℂ) = -(Complex.I * ((θ : ℂ) / 2)) := by
        push_cast; ring
      rwa [heq] at h
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then
          if z 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
        else 0) *
        star (if x 0 = z 0 then
          if z 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
        else 0)) =
        ∑ b : Bool,
          (if y 0 = b then
            if b then Complex.exp (Complex.I * ((θ : ℂ) / 2))
            else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
          else 0) *
          star (if x 0 = b then
            if b then Complex.exp (Complex.I * ((θ : ℂ) / 2))
            else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
          else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hpos, hneg]⟩

/-- Matrix entries of `gateRz θ`. -/
@[simp]
theorem gateRz_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
      else 0 := by
  unfold gateRz
  rfl

/-- Single-qubit `X`-rotation gate `R_x(β) = cos(β/2) I - i sin(β/2) X` (`main.tex:137`). -/
noncomputable def gateRx (β : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (Real.cos (β / 2) : ℂ)
      else -Complex.I * (Real.sin (β / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos (β / 2) : ℂ) else -Complex.I * (Real.sin (β / 2) : ℂ)) *
        star (if x 0 = z 0 then (Real.cos (β / 2) : ℂ)
          else -Complex.I * (Real.sin (β / 2) : ℂ))) =
        ∑ b : Bool,
          (if y 0 = b then (Real.cos (β / 2) : ℂ) else -Complex.I * (Real.sin (β / 2) : ℂ)) *
          star (if x 0 = b then (Real.cos (β / 2) : ℂ)
            else -Complex.I * (Real.sin (β / 2) : ℂ)) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    have hcs : (Real.cos (β / 2) : ℂ) ^ 2 + (Real.sin (β / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (β / 2)
    have hnegI : (-Complex.I * (Real.sin (β / 2) : ℂ)) *
        (Complex.I * (Real.sin (β / 2) : ℂ)) = (Real.sin (β / 2) : ℂ) ^ 2 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(Real.sin (β / 2) : ℂ) ^ 2 * hI
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, RCLike.star_def, map_mul,
        map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    · rw [hnegI]; linear_combination hcs
    · ring
    · ring
    · rw [hnegI]; linear_combination hcs⟩

/-- Matrix entries of `gateRx β`. -/
@[simp]
theorem gateRx_apply (β : ℝ) (y x : Fin 1 → Bool) :
    (gateRx β : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (β / 2) : ℂ)
      else -Complex.I * (Real.sin (β / 2) : ℂ) := by
  unfold gateRx
  rfl

/-- Wire embedding picking a single qubit `k : Fin n`. -/
def singleWire (n : ℕ) (k : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ k, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Applying `singleWire n k` always returns `k`. -/
@[simp]
theorem singleWire_apply (n : ℕ) (k : Fin n) (i : Fin 1) : singleWire n k i = k := by
  unfold singleWire
  rfl

/-- Wire embedding picking two distinct qubits `(j, k)` (control `j`, target `k`). -/
def pairWire (n : ℕ) (j k : Fin n) (hjk : j ≠ k) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then j else k, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hjk
    · exact absurd hab.symm hjk
    · rfl⟩

/-- Applying `pairWire n j k hjk` to `0` gives the control qubit `j`. -/
@[simp]
theorem pairWire_apply_zero (n : ℕ) (j k : Fin n) (hjk : j ≠ k) :
    pairWire n j k hjk 0 = j := by
  unfold pairWire
  rfl

/-- Applying `pairWire n j k hjk` to `1` gives the target qubit `k`. -/
@[simp]
theorem pairWire_apply_one (n : ℕ) (j k : Fin n) (hjk : j ≠ k) :
    pairWire n j k hjk 1 = k := by
  unfold pairWire
  rfl

/-- Hadamard gate placed on qubit `k`. -/
noncomputable def placedHadamard (n : ℕ) (k : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, singleWire n k⟩

/-- `R_z(θ)` gate placed on qubit `k`. -/
noncomputable def placedRz (n : ℕ) (k : Fin n) (θ : ℝ) : PlacedGate n :=
  ⟨1, gateRz θ, singleWire n k⟩

/-- `R_x(β)` gate placed on qubit `k`. -/
noncomputable def placedRx (n : ℕ) (k : Fin n) (β : ℝ) : PlacedGate n :=
  ⟨1, gateRx β, singleWire n k⟩

/-- `CNOT` gate placed with control `j` and target `k`. -/
noncomputable def placedCnot (n : ℕ) (j k : Fin n) (hjk : j ≠ k) : PlacedGate n :=
  ⟨2, Gate.cnot, pairWire n j k hjk⟩

/-- Pauli-`X` (NOT) gate placed on qubit `k`. -/
noncomputable def placedPauliX (n : ℕ) (k : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, singleWire n k⟩

private theorem not_exists_fin1_eq_iff {n : ℕ} (k j : Fin n) :
    (¬∃ _ : Fin 1, k = j) ↔ j ≠ k := by
  constructor
  · intro h hjk
    exact h ⟨0, hjk.symm⟩
  · rintro h ⟨_, hi⟩
    exact h hi.symm

private theorem not_exists_pairWire_iff {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (i : Fin n) :
    (¬∃ a : Fin 2, pairWire n j k hjk a = i) ↔ i ≠ j ∧ i ≠ k := by
  constructor
  · intro h
    exact ⟨fun hij ↦ h ⟨0, hij.symm⟩, fun hik ↦ h ⟨1, hik.symm⟩⟩
  · rintro ⟨hij, hik⟩ ⟨a, ha⟩
    fin_cases a
    · exact hij ha.symm
    · exact hik ha.symm

/-- Action of a placed `R_z(θ)` gate on an `n`-qubit state. -/
theorem placedRz_eval_apply (n : ℕ) (k : Fin n) (θ : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedRz n k θ).eval ψ).ofLp y =
      (if y k then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) * ψ.ofLp y := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply,
    placedRz, Function.comp_apply, singleWire_apply, gateRz_apply, not_exists_fin1_eq_iff]
  have hrow : ∀ x : Fin n → Bool,
      (if ∀ j, j ≠ k → y j = x j then
        if y k = x k then
          if x k then Complex.exp (Complex.I * ((θ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
        else 0
      else 0) * ψ.ofLp x =
      if x = y then
        (if y k then Complex.exp (Complex.I * ((θ : ℂ) / 2))
          else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) * ψ.ofLp y
      else 0 := by
    intro x
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [ite_eq_right hxy]
      by_cases hall : ∀ j, j ≠ k → y j = x j
      · have hyk : y k ≠ x k := by
          intro hEq
          apply hxy
          funext j
          by_cases hjk : j = k
          · exact hjk ▸ hEq.symm
          · exact (hall j hjk).symm
        simp [hyk]
      · simp [hall]
  simp_rw [hrow]
  simp

/-- Action of a placed `CNOT(j, k)` gate on an `n`-qubit state. -/
theorem placedCnot_eval_apply (n : ℕ) (j k : Fin n) (hjk : j ≠ k) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedCnot n j k hjk).eval ψ).ofLp y = ψ.ofLp (Function.update y k (y k ^^ y j)) := by
  let f : (Fin n → Bool) → Fin n → Bool := fun x ↦ Function.update x k (x k ^^ x j)
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases hik : i = k
    · subst hik
      simp [f, hjk]
    · simp [f, hik]
  have hket : ∀ x, (placedCnot n j k hjk).eval (ket x) = ket (f x) := by
    intro x
    ext z
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
    change (if ∀ i, (¬∃ a : Fin 2, pairWire n j k hjk a = i) → z i = x i then
        (Gate.cnot : Matrix _ _ ℂ) (z ∘ pairWire n j k hjk) (x ∘ pairWire n j k hjk)
      else 0) = if z = f x then 1 else 0
    simp only [Gate.cnot_apply, not_exists_pairWire_iff hjk]
    have hiff :
        ((∀ i, i ≠ j ∧ i ≠ k → z i = x i) ∧
          z ∘ pairWire n j k hjk =
            Function.update (x ∘ pairWire n j k hjk) 1
              ((x ∘ pairWire n j k hjk) 1 ^^ (x ∘ pairWire n j k hjk) 0)) ↔
          z = f x := by
      constructor
      · rintro ⟨hoff, hon⟩
        funext i
        by_cases hij : i = j
        · subst hij
          have h0 := congrFun hon 0
          simp only [Function.comp_apply, pairWire_apply_zero, Function.update_of_ne
            (show (0 : Fin 2) ≠ 1 by decide)] at h0
          simp [f, hjk, h0]
        · by_cases hik : i = k
          · subst hik
            have h1 := congrFun hon 1
            simp only [Function.comp_apply, pairWire_apply_one, pairWire_apply_zero,
              Function.update_self] at h1
            simp [f, h1]
          · simp [f, hik, hoff i ⟨hij, hik⟩]
      · rintro rfl
        refine ⟨fun i ⟨_, hik⟩ ↦ by simp [f, hik], ?_⟩
        funext a
        fin_cases a
        · simp [f, hjk]
        · simp [f]
    by_cases hzf : z = f x
    · obtain ⟨h1, h2⟩ := hiff.mpr hzf
      rw [ite_eq_left hzf, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hzf]
      split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) hzf
      · rfl
      · rfl
  exact PlacedGate.eval_apply_of_involutive (placedCnot n j k hjk) hf hket ψ y

/-- Action of a placed Pauli-`X` (NOT) gate on an `n`-qubit state. -/
theorem placedPauliX_eval_apply (n : ℕ) (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedPauliX n k).eval ψ).ofLp y = ψ.ofLp (Function.update y k (!y k)) := by
  let f : (Fin n → Bool) → Fin n → Bool := fun x ↦ Function.update x k (!x k)
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases hik : i = k
    · subst hik; simp [f]
    · simp [f, hik]
  have hket : ∀ x, (placedPauliX n k).eval (ket x) = ket (f x) := by
    intro x
    ext z
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
    change (if ∀ i, (¬∃ a : Fin 1, singleWire n k a = i) → z i = x i then
        (Gate.not : Matrix _ _ ℂ) (z ∘ singleWire n k) (x ∘ singleWire n k)
      else 0) = if z = f x then 1 else 0
    simp only [Gate.not_apply, singleWire_apply, not_exists_fin1_eq_iff]
    have hiff :
        ((∀ i, i ≠ k → z i = x i) ∧
          z ∘ singleWire n k = fun _ : Fin 1 ↦ !(x ∘ singleWire n k) 0) ↔ z = f x := by
      constructor
      · rintro ⟨hoff, hon⟩
        funext i
        by_cases hik : i = k
        · subst hik
          have h0 := congrFun hon 0
          simp only [Function.comp_apply, singleWire_apply] at h0
          simp [f, h0]
        · simp [f, hik, hoff i hik]
      · rintro rfl
        refine ⟨fun i hik ↦ by simp [f, hik], funext fun _ ↦ by simp [f]⟩
    by_cases hzf : z = f x
    · obtain ⟨h1, h2⟩ := hiff.mpr hzf
      rw [ite_eq_left hzf, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hzf]
      split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) hzf
      · rfl
      · rfl
  exact PlacedGate.eval_apply_of_involutive (placedPauliX n k) hf hket ψ y

/-- Action of a placed Hadamard gate on an `n`-qubit state. -/
theorem placedHadamard_eval_apply (n : ℕ) (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedHadamard n k).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y k false) +
          (if y k then -1 else 1) * ψ.ofLp (Function.update y k true)) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply,
    placedHadamard, Function.comp_apply, singleWire_apply, Gate.hadamard_apply,
    not_exists_fin1_eq_iff]
  have hagree : ∀ x : Fin n → Bool,
      (∀ j, j ≠ k → y j = x j) ↔
        x = Function.update y k false ∨ x = Function.update y k true := by
    intro x
    constructor
    · intro h
      cases hxk : x k
      · left
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [hxk]
        · simp [hjk, (h j hjk).symm]
      · right
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [hxk]
        · simp [hjk, (h j hjk).symm]
    · rintro (rfl | rfl) j hjk <;> simp [hjk]
  have hne_upd : Function.update y k false ≠ Function.update y k true := by
    intro h
    have h0 := congrFun h k
    simp at h0
  rw [Finset.sum_eq_add (Function.update y k false) (Function.update y k true) hne_upd]
  · have h1 := (hagree (Function.update y k false)).mpr (Or.inl rfl)
    have h2 := (hagree (Function.update y k true)).mpr (Or.inr rfl)
    rw [ite_eq_left h1, ite_eq_left h2]
    simp only [Function.update_self, Bool.and_false, Bool.and_true]
    cases y k <;> simp <;> ring
  · rintro x _ ⟨hx1, hx2⟩
    have hnot : ¬ ∀ j, j ≠ k → y j = x j := by
      rw [hagree]
      rintro (rfl | rfl)
      · exact hx1 rfl
      · exact hx2 rfl
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of a placed `R_x(β)` gate on an `n`-qubit state. -/
theorem placedRx_eval_apply (n : ℕ) (k : Fin n) (β : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedRx n k β).eval ψ).ofLp y =
      (Real.cos (β / 2) : ℂ) * ψ.ofLp y +
        (-Complex.I * (Real.sin (β / 2) : ℂ)) * ψ.ofLp (Function.update y k (!y k)) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply,
    placedRx, Function.comp_apply, singleWire_apply, gateRx_apply, not_exists_fin1_eq_iff]
  have hagree : ∀ x : Fin n → Bool,
      (∀ j, j ≠ k → y j = x j) ↔ x = y ∨ x = Function.update y k (!y k) := by
    intro x
    constructor
    · intro h
      by_cases hxk : x k = y k
      · left
        funext j
        by_cases hjk : j = k
        · exact hjk ▸ hxk
        · exact (h j hjk).symm
      · right
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self]
          cases h1 : x j <;> cases h2 : y j <;> simp_all
        · simp [hjk, (h j hjk).symm]
    · rintro (rfl | rfl) j hjk
      · rfl
      · simp [hjk]
  have hne : y ≠ Function.update y k (!y k) := by
    intro h
    have h0 := congrFun h k
    cases hy : y k <;> simp [hy] at h0
  rw [Finset.sum_eq_add y (Function.update y k (!y k)) hne]
  · have h1 := (hagree y).mpr (Or.inl rfl)
    have h2 := (hagree (Function.update y k (!y k))).mpr (Or.inr rfl)
    have hneq : y k ≠ !y k := by cases y k <;> decide
    rw [ite_eq_left h1, ite_eq_left h2]
    simp only [↓reduceIte, Function.update_self, ite_eq_right hneq]
  · rintro x _ ⟨hx1, hx2⟩
    have hnot : ¬ ∀ j, j ≠ k → y j = x j := by
      rw [hagree]
      rintro (rfl | rfl)
      · exact hx1 rfl
      · exact hx2 rfl
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Initial Uniform Superposition, Max-Cut Hamiltonian, and QAOA State -/

/-- Layer of Hadamard gates applied simultaneously to all `n` qubits (`main.tex:137`). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map (placedHadamard n)

/-- Mixer layer `U(H_M, β)` applying `R_x(β)` simultaneously to all `n` qubits (`main.tex:137`). -/
noncomputable def mixerLayer (n : ℕ) (β : ℝ) : Circuit n :=
  (List.finRange n).map (fun k ↦ placedRx n k β)

/-- Equal superposition initial state `|ψ₀⟩ = H^{⊗ n} |0⟩^{⊗ n} = |+⟩^{⊗ n}` (`main.tex:137`). -/
noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  (hadamardLayer n).eval (ket fun _ ↦ false)

private theorem hadamardList_eval_ket_false (n : ℕ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ y : Fin n → Bool,
      (Circuit.eval (l.map (placedHadamard n)) (ket fun _ ↦ false)).ofLp y =
        if ∀ j, j ∉ l → y j = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length else 0 := by
  intro l
  induction l with
  | nil =>
    intro _ y
    simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
      forall_const, List.length_nil, pow_zero]
    exact if_congr funext_iff rfl rfl
  | cons k l ih =>
    intro hnd y
    obtain ⟨hk_not, hnd_l⟩ := List.nodup_cons.mp hnd
    have hcomm :
        Circuit.eval ((k :: l).map (placedHadamard n)) (ket fun _ ↦ false) =
          (placedHadamard n k).eval
            (Circuit.eval (l.map (placedHadamard n)) (ket fun _ ↦ false)) := by
      have hcomm_gate : ∀ (m : List (Fin n)), k ∉ m → ∀ φ : Qubits n,
          Circuit.eval (m.map (placedHadamard n)) ((placedHadamard n k).eval φ) =
          (placedHadamard n k).eval (Circuit.eval (m.map (placedHadamard n)) φ) := by
        intro m
        induction m with
        | nil => intro _ _; simp
        | cons a m ihm =>
          intro hkm φ
          have hka : k ≠ a := fun h ↦ hkm (h ▸ List.mem_cons_self)
          have hkm' : k ∉ m := fun h ↦ hkm (List.mem_cons_of_mem _ h)
          simp only [List.map_cons, Circuit.eval_cons]
          have hswap : ∀ ψ : Qubits n,
              (placedHadamard n a).eval ((placedHadamard n k).eval ψ) =
                (placedHadamard n k).eval ((placedHadamard n a).eval ψ) := by
            intro ψ
            ext z
            simp_rw [placedHadamard_eval_apply]
            simp only [Function.update_of_ne hka, Function.update_of_ne hka.symm]
            rw [Function.update_comm hka.symm false false z,
              Function.update_comm hka.symm false true z,
              Function.update_comm hka.symm true false z,
              Function.update_comm hka.symm true true z]
            cases z a <;> cases z k <;> simp <;> ring
          rw [hswap, ihm hkm']
      simp only [List.map_cons, Circuit.eval_cons]
      exact hcomm_gate l hk_not (ket fun _ ↦ false)
    rw [hcomm, placedHadamard_eval_apply, ih hnd_l, ih hnd_l]
    have htrue_zero : ¬ (∀ j, j ∉ l → Function.update y k true j = false) := by
      intro h
      have := h k hk_not
      simp at this
    rw [ite_eq_right htrue_zero, mul_zero, add_zero]
    have hiff : (∀ j, j ∉ l → Function.update y k false j = false) ↔
        ∀ j, j ∉ k :: l → y j = false := by
      constructor
      · intro h j hj
        have hjk : j ≠ k := fun hEq ↦ hj (hEq ▸ List.mem_cons_self)
        have hjl : j ∉ l := fun hmem ↦ hj (List.mem_cons_of_mem _ hmem)
        simpa [hjk] using h j hjl
      · intro h j hj
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [Function.update_of_ne hjk]
          exact h j (by simp [hjk, hj])
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp [pow_succ']

/-- Exact amplitude formula for the equal superposition state `|+⟩^{⊗ n}`: every computational
basis string `y` has amplitude `(√2)⁻ⁿ`. -/
theorem uniformSuperposition_apply (n : ℕ) (y : Fin n → Bool) :
    (uniformSuperposition n).ofLp y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  unfold uniformSuperposition hadamardLayer
  rw [hadamardList_eval_ket_false n (List.finRange n) (List.nodup_finRange n) y]
  simp [List.mem_finRange]

/-- The equal superposition state `|+⟩^{⊗ n}` is a unit vector. -/
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  unfold uniformSuperposition
  rw [Circuit.norm_eval, norm_ket]

/-- The equal superposition state is invariant under every single-qubit Pauli-`X` gate. -/
theorem uniformSuperposition_pauliX_invariant (n : ℕ) (k : Fin n) :
    (placedPauliX n k).eval (uniformSuperposition n) = uniformSuperposition n := by
  ext y
  rw [placedPauliX_eval_apply, uniformSuperposition_apply, uniformSuperposition_apply]

/-- Indicator of whether a bitstring `x` cuts an undirected edge `e`. -/
def edgeCutIndicator {n : ℕ} (x : Fin n → Bool) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun u v ↦ if x u ≠ x v then 1 else 0, fun _ _ ↦ by simp [ne_comm]⟩ e

/-- Number of edges of `G` cut by the vertex bipartition `x : Fin n → Bool`. -/
def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → Bool) : ℕ :=
  ∑ e ∈ G.edgeFinset, edgeCutIndicator x e

/-- Single-qubit diagonal Pauli-`Z` operator `Z_k` on an `n`-qubit register. -/
noncomputable def pauliZOp (n : ℕ) (k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x k then -1 else 1

/-- Two-qubit edge Hamiltonian `H_P^{(j,k)} = (I - Z_j Z_k) / 2` (`main.tex:139`). -/
noncomputable def edgeHamiltonian (n : ℕ) (j k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 : ℂ) / 2) • (1 - pauliZOp n j * pauliZOp n k)

/-- Edge Hamiltonian indexed by an undirected edge `e : Sym2 (Fin n)`. -/
noncomputable def edgeHamiltonianSym2 (n : ℕ) (e : Sym2 (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Sym2.lift ⟨fun j k ↦ edgeHamiltonian n j k, fun j k ↦ by
    dsimp only
    unfold edgeHamiltonian pauliZOp
    have hmul : Matrix.diagonal (fun x : Fin n → Bool ↦ (if x j then (-1 : ℂ) else 1)) *
        Matrix.diagonal (fun x ↦ if x k then (-1 : ℂ) else 1) =
        Matrix.diagonal (fun x ↦ if x k then (-1 : ℂ) else 1) *
        Matrix.diagonal (fun x ↦ if x j then (-1 : ℂ) else 1) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; ring
    rw [hmul]⟩ e

/-- Diagonal action of `H_P^{(j,k)} = (I - Z_j Z_k) / 2`: eigenvalue `1` on cut edges and `0` on
uncut edges. -/
theorem edgeHamiltonian_eq_diagonal (n : ℕ) (j k : Fin n) :
    edgeHamiltonian n j k =
      Matrix.diagonal (fun x : Fin n → Bool ↦ (edgeCutIndicator x s(j, k) : ℂ)) := by
  unfold edgeHamiltonian pauliZOp edgeCutIndicator
  rw [Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases hyx : y = x
  · subst hyx
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      smul_eq_mul, Sym2.lift_mk]
    cases y j <;> cases y k <;> norm_num
  · simp [hyx]

/-- Max-Cut Problem Hamiltonian `H_P = ∑_{(j,k) ∈ E} (I - Z_j Z_k) / 2` (`main.tex:139`). -/
noncomputable def maxCutHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, edgeHamiltonianSym2 n e

/-- The Max-Cut Problem Hamiltonian `H_P` is diagonal with eigenvalue equal to `cutSize G x`. -/
theorem maxCutHamiltonian_eq_diagonal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    maxCutHamiltonian G = Matrix.diagonal (fun x : Fin n → Bool ↦ (cutSize G x : ℂ)) := by
  unfold maxCutHamiltonian cutSize
  have hterm : ∀ e : Sym2 (Fin n),
      edgeHamiltonianSym2 n e = Matrix.diagonal (fun x ↦ (edgeCutIndicator x e : ℂ)) := by
    intro e
    induction e using Sym2.ind with
    | _ j k => exact edgeHamiltonian_eq_diagonal n j k
  simp_rw [hterm]
  ext y x
  by_cases hyx : y = x
  · subst hyx
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, hyx]

private theorem diagonal_unitary_of_norm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ x, d x * (starRingEnd ℂ) (d x) = 1) :
    Matrix.diagonal d ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Finset.sum_eq_single y]
    · simp [hd y]
    · intro z _ hzy; simp [Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hyx]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hyz : y = z
    · subst hyz; simp [Ne.symm hyx]
    · simp [hyz]

/-- Single-edge problem unitary `U(H_P^{(j,k)}, γ) = exp(-i γ (I - Z_j Z_k) / 2)`
(`main.tex:143`). -/
noncomputable def maxCutEdgeUnitary (n : ℕ) (j k : Fin n) (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal fun x ↦ if x j ≠ x k then Complex.exp (-Complex.I * (γ : ℂ)) else 1,
    diagonal_unitary_of_norm_one _ fun x ↦ by
      split_ifs
      · have h := exp_I_mul_conj_eq_one (-γ)
        have heq : Complex.I * ((-γ : ℝ) : ℂ) = -Complex.I * (γ : ℂ) := by push_cast; ring
        rwa [heq] at h
      · simp⟩

/-- Undirected edge unitary `U(H_P^{e}, γ)` for `e : Sym2 (Fin n)`. -/
noncomputable def maxCutEdgeUnitarySym2 (n : ℕ) (e : Sym2 (Fin n)) (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Sym2.lift ⟨fun j k ↦ maxCutEdgeUnitary n j k γ, fun j k ↦ by
    apply Subtype.ext
    change Matrix.diagonal _ = Matrix.diagonal _
    congr 1; funext x; simp [ne_comm]⟩ e

/-- Matrix entries of `maxCutEdgeUnitary n j k γ`. -/
theorem maxCutEdgeUnitary_apply (n : ℕ) (j k : Fin n) (γ : ℝ) (y x : Fin n → Bool) :
    (maxCutEdgeUnitary n j k γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x j ≠ x k then Complex.exp (-Complex.I * (γ : ℂ)) else 1) else 0 := by
  by_cases hyx : y = x
  · subst hyx
    simp [maxCutEdgeUnitary]
  · simp [maxCutEdgeUnitary, hyx]

/-- All single-edge Max-Cut unitaries commute pairwise. -/
theorem maxCutEdgeUnitarySym2_commute (n : ℕ) (γ : ℝ) (e₁ e₂ : Sym2 (Fin n)) :
    Commute (maxCutEdgeUnitarySym2 n e₁ γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (maxCutEdgeUnitarySym2 n e₂ γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  induction e₁ using Sym2.ind with
  | _ j₁ k₁ =>
    induction e₂ using Sym2.ind with
    | _ j₂ k₂ =>
      change (Matrix.diagonal fun x : Fin n → Bool ↦
            if x j₁ ≠ x k₁ then Complex.exp (-Complex.I * (γ : ℂ)) else 1) *
          (Matrix.diagonal fun x : Fin n → Bool ↦
            if x j₂ ≠ x k₂ then Complex.exp (-Complex.I * (γ : ℂ)) else 1) =
        (Matrix.diagonal fun x : Fin n → Bool ↦
            if x j₂ ≠ x k₂ then Complex.exp (-Complex.I * (γ : ℂ)) else 1) *
          (Matrix.diagonal fun x : Fin n → Bool ↦
            if x j₁ ≠ x k₁ then Complex.exp (-Complex.I * (γ : ℂ)) else 1)
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext x; ring

/-- Full Max-Cut problem unitary `U(H_P, γ) = exp(-i γ H_P)` (`main.tex:141-144`). -/
noncomputable def maxCutUnitary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ : ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (cutSize G x : ℂ)),
    diagonal_unitary_of_norm_one _ fun x ↦ by
      have h := exp_I_mul_conj_eq_one (-(γ * (cutSize G x : ℝ)))
      have heq : Complex.I * ((-(γ * (cutSize G x : ℝ)) : ℝ) : ℂ) =
          -Complex.I * (γ : ℂ) * (cutSize G x : ℂ) := by
        push_cast; ring
      rwa [heq] at h⟩

/-- **Equation (2) Factorization (`main.tex:141-144`)**: all edge unitaries `U(H_P^{(j,k)}, γ)`
commute pairwise and their product over `E(G)` equals `U(H_P, γ)`. -/
theorem maxCutUnitary_eq_noncommProd_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) :
    (maxCutUnitary G γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      G.edgeFinset.noncommProd
        (fun e ↦ (maxCutEdgeUnitarySym2 n e γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
        (fun e₁ _ e₂ _ _ ↦ maxCutEdgeUnitarySym2_commute n γ e₁ e₂) := by
  have hdiag : ∀ e : Sym2 (Fin n),
      (maxCutEdgeUnitarySym2 n e γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Matrix.diagonal fun x ↦
          Complex.exp (-Complex.I * (γ : ℂ) * (edgeCutIndicator x e : ℂ)) := by
    intro e
    induction e using Sym2.ind with
    | _ j k =>
      ext y x
      change (maxCutEdgeUnitary n j k γ : Matrix _ _ ℂ) y x = _
      rw [maxCutEdgeUnitary_apply, Matrix.diagonal_apply]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, edgeCutIndicator, Sym2.lift_mk]
        split_ifs <;> simp
      · simp [hyx]
  have hcomm : ∀ s : Finset (Sym2 (Fin n)),
      (s : Set (Sym2 (Fin n))).Pairwise
        (Function.onFun Commute fun e ↦
          (maxCutEdgeUnitarySym2 n e γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :=
    fun _ e₁ _ e₂ _ _ ↦ maxCutEdgeUnitarySym2_commute n γ e₁ e₂
  have hprod : ∀ s : Finset (Sym2 (Fin n)),
      s.noncommProd
        (fun e ↦ (maxCutEdgeUnitarySym2 n e γ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
        (hcomm s) =
        Matrix.diagonal
          (fun x : Fin n → Bool ↦
            Complex.exp (-Complex.I * (γ : ℂ) * (∑ e ∈ s, edgeCutIndicator x e : ℕ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.noncommProd_empty]
      ext y x
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    | cons a s has ih =>
      rw [Finset.noncommProd_cons, ih, hdiag a, Matrix.diagonal_mul_diagonal]
      congr 1; funext x
      rw [← Complex.exp_add, Finset.sum_cons, Nat.cast_add]
      congr 1; ring
  exact (hprod G.edgeFinset).symm

/-- **Equation (1) Level-`p` QAOA State (`main.tex:113-116`)**:
`|ψ(γ, β)⟩ = (∏_{l=1}^p e^{-i β_l H_M} e^{-i γ_l H_P}) |ψ₀⟩`. -/
noncomputable def qaoaState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Qubits n
  | 0, _, _ => uniformSuperposition n
  | p + 1, γ, β =>
      let prev := qaoaState G p (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc)
      (mixerLayer n (β (Fin.last p))).eval
        (unitaryEquiv (maxCutUnitary G (γ (Fin.last p))) prev)

/-- Every level-`p` QAOA state is a unit vector. -/
theorem norm_qaoaState {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) (γ β : Fin p → ℝ) :
    ‖qaoaState G p γ β‖ = 1 := by
  induction p with
  | zero => exact norm_uniformSuperposition n
  | succ p ih =>
    simp only [qaoaState, LinearIsometryEquiv.norm_map]
    exact ih _ _

/-- **Success probability (`main.tex:539`)**: `P_success = |⟨ψ | ψ_e⟩|²`, measuring fidelity
between ideal state `ψ` and noisy state `ψ_e`. -/
noncomputable def successProb {n : ℕ} (ψ ψe : Qubits n) : ℝ :=
  ‖@inner ℂ _ _ ψ ψe‖ ^ 2

/-- Success probability is always nonnegative. -/
theorem successProb_nonneg {n : ℕ} (ψ ψe : Qubits n) : 0 ≤ successProb ψ ψe :=
  sq_nonneg _

/-- For unit states `ψ` and `ψ_e`, `P_success ≤ 1`. -/
theorem successProb_le_one {n : ℕ} {ψ ψe : Qubits n} (hψ : ‖ψ‖ = 1) (hψe : ‖ψe‖ = 1) :
    successProb ψ ψe ≤ 1 := by
  unfold successProb
  have hcs : ‖@inner ℂ _ _ ψ ψe‖ ≤ ‖ψ‖ * ‖ψe‖ := norm_inner_le_norm ψ ψe
  rw [hψ, hψe, mul_one] at hcs
  nlinarith [norm_nonneg (@inner ℂ _ _ ψ ψe)]

/-- A unit state has success probability `1` with itself. -/
theorem successProb_self {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    successProb ψ ψ = 1 := by
  unfold successProb
  rw [inner_self_eq_norm_sq_to_K]
  simp [hψ]

/-! ### Fig. 1 Full vs. Reduced Edge Circuits and CNOT-Reduction -/

/-- Full 2-CNOT edge circuit from Fig. 1 (`main.tex:150-155`): `CNOT(j, k)`, `R_z(θ)` on `k`,
`CNOT(j, k)`. -/
noncomputable def fullEdgeCircuit (n : ℕ) (j k : Fin n) (hjk : j ≠ k) (θ : ℝ) : Circuit n :=
  [placedCnot n j k hjk, placedRz n k θ, placedCnot n j k hjk]

/-- Reduced 1-CNOT tree-edge circuit (`main.tex:184`): first `CNOT(j, k)` removed, leaving
`R_z(θ)` on `k` followed by `CNOT(j, k)`. -/
noncomputable def reducedEdgeCircuit (n : ℕ) (j k : Fin n) (hjk : j ≠ k) (θ : ℝ) : Circuit n :=
  [placedRz n k θ, placedCnot n j k hjk]

/-- Exact action of `fullEdgeCircuit n j k hjk θ`: diagonal operator `exp(-i (θ / 2) Z_j Z_k)`. -/
theorem fullEdgeCircuit_eval_apply (n : ℕ) (j k : Fin n) (hjk : j ≠ k) (θ : ℝ) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((fullEdgeCircuit n j k hjk θ).eval ψ).ofLp y =
      (if y k ^^ y j then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) * ψ.ofLp y := by
  simp only [fullEdgeCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [placedCnot_eval_apply, placedRz_eval_apply, placedCnot_eval_apply]
  simp only [Function.update_self, Function.update_of_ne hjk, Function.update_idem, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false, Function.update_eq_self]

/-- With `θ = -γ`, `fullEdgeCircuit` realizes `U(H_P^{(j,k)}, γ) = exp(-i γ (I - Z_j Z_k) / 2)`
up to global phase `e^{i γ / 2}`. -/
theorem fullEdgeCircuit_neg_gamma_eq_phase_maxCutEdge (n : ℕ) (j k : Fin n) (hjk : j ≠ k)
    (γ : ℝ) (ψ : Qubits n) :
    (fullEdgeCircuit n j k hjk (-γ)).eval ψ =
      Complex.exp (Complex.I * ((γ : ℂ) / 2)) •
        unitaryEquiv (maxCutEdgeUnitary n j k γ) ψ := by
  ext y
  rw [fullEdgeCircuit_eval_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply,
    mulVec, dotProduct]
  have hsum : (∑ x : Fin n → Bool,
      (maxCutEdgeUnitary n j k γ : Matrix _ _ ℂ) y x * ψ.ofLp x) =
      (if y j ≠ y k then Complex.exp (-Complex.I * (γ : ℂ)) else 1) * ψ.ofLp y := by
    rw [Finset.sum_eq_single y]
    · rw [maxCutEdgeUnitary_apply, ite_eq_left rfl]
    · intro x _ hxy
      rw [maxCutEdgeUnitary_apply, ite_eq_right (Ne.symm hxy), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  cases hyj : y j <;> cases hyk : y k
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, one_mul,
      Complex.ofReal_neg]
    congr 1; congr 1; ring
  · simp only [Bool.xor_false, ↓reduceIte, ne_eq, Bool.false_eq_true, not_false_eq_true,
      Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; ring
  · simp only [Bool.false_xor, ↓reduceIte, ne_eq, Bool.true_eq_false, not_false_eq_true,
      Complex.ofReal_neg, ← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; ring
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, one_mul,
      Complex.ofReal_neg]
    congr 1; congr 1; ring

/-- With Fig. 1's literal `R_z(2γ)` angle (`main.tex:152`), `fullEdgeCircuit` implements
`exp(-i γ Z_j Z_k) = e^{-i γ} U(H_P^{(j,k)}, -2γ)`. -/
theorem fullEdgeCircuit_two_gamma_eq_phase_maxCutEdge (n : ℕ) (j k : Fin n) (hjk : j ≠ k)
    (γ : ℝ) (ψ : Qubits n) :
    (fullEdgeCircuit n j k hjk (2 * γ)).eval ψ =
      Complex.exp (-Complex.I * (γ : ℂ)) •
        unitaryEquiv (maxCutEdgeUnitary n j k (-2 * γ)) ψ := by
  have h := fullEdgeCircuit_neg_gamma_eq_phase_maxCutEdge n j k hjk (-2 * γ) ψ
  have h1 : -(-2 * γ) = 2 * γ := by ring
  have h2 : Complex.I * (((-2 * γ : ℝ) : ℂ) / 2) = -Complex.I * (γ : ℂ) := by
    push_cast; ring
  rwa [h1, h2] at h

/-- Convention discrepancy witness between Eq. (2) (`main.tex:143`) and Fig. 1 (`main.tex:152`):
at `γ = π / 2`, `CNOT · R_z(2γ) · CNOT` is not a scalar multiple of `exp(-i γ (I - Z_0 Z_1) / 2)`
because the relative phase between cut and uncut states is `e^{2 i γ} = -1` rather than
`e^{-i γ} = -i`. -/
theorem fullEdgeCircuit_two_gamma_not_prop_maxCutEdge_pi_div_two :
    ¬ ∃ c : ℂ, ∀ ψ : Qubits 2,
      (fullEdgeCircuit 2 0 1 (by decide) (2 * (Real.pi / 2))).eval ψ =
        c • unitaryEquiv (maxCutEdgeUnitary 2 0 1 (Real.pi / 2)) ψ := by
  rintro ⟨c, hc⟩
  have h00 := congrArg (fun φ : Qubits 2 ↦ φ.ofLp (fun _ ↦ false)) (hc (ket fun _ ↦ false))
  have h01 := congrArg (fun φ : Qubits 2 ↦ φ.ofLp (fun i ↦ i = 1)) (hc (ket fun i ↦ i = 1))
  rw [fullEdgeCircuit_eval_apply] at h00 h01
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, mulVec, dotProduct,
    ket_apply, mul_ite, mul_one, mul_zero, ↓reduceIte, maxCutEdgeUnitary_apply] at h00 h01
  have h1 : c = Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) := by
    simpa [show ((2 * (Real.pi / 2) : ℝ) : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
      using h00.symm
  have h2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
      c * Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    simpa [show ((2 * (Real.pi / 2) : ℝ) : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring]
      using h01
  rw [h1, ← Complex.exp_add] at h2
  have hl : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hr : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) +
      -Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    have heq : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) + -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hl, hr] at h2
  have him := congrArg Complex.im h2
  norm_num at him

/-- Full edge circuits commute pairwise (any non-tree edges can execute in any order,
`main.tex:177`). -/
theorem fullEdgeCircuit_comm (n : ℕ) (j₁ k₁ j₂ k₂ : Fin n) (h₁ : j₁ ≠ k₁) (h₂ : j₂ ≠ k₂)
    (θ₁ θ₂ : ℝ) (ψ : Qubits n) :
    (fullEdgeCircuit n j₁ k₁ h₁ θ₁).eval ((fullEdgeCircuit n j₂ k₂ h₂ θ₂).eval ψ) =
      (fullEdgeCircuit n j₂ k₂ h₂ θ₂).eval ((fullEdgeCircuit n j₁ k₁ h₁ θ₁).eval ψ) := by
  ext y
  rw [fullEdgeCircuit_eval_apply, fullEdgeCircuit_eval_apply,
    fullEdgeCircuit_eval_apply, fullEdgeCircuit_eval_apply]
  ring

/-- Reduced edge circuits on vertex-disjoint edges commute and can execute in parallel
(`main.tex:146, 283`). -/
theorem disjoint_reducedEdgeCircuit_comm (n : ℕ) (j₁ k₁ j₂ k₂ : Fin n)
    (h₁ : j₁ ≠ k₁) (h₂ : j₂ ≠ k₂)
    (h12' : j₁ ≠ k₂) (h21 : k₁ ≠ j₂) (h22 : k₁ ≠ k₂)
    (θ₁ θ₂ : ℝ) (ψ : Qubits n) :
    (reducedEdgeCircuit n j₁ k₁ h₁ θ₁).eval ((reducedEdgeCircuit n j₂ k₂ h₂ θ₂).eval ψ) =
      (reducedEdgeCircuit n j₂ k₂ h₂ θ₂).eval ((reducedEdgeCircuit n j₁ k₁ h₁ θ₁).eval ψ) := by
  ext y
  simp only [reducedEdgeCircuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [placedCnot_eval_apply, placedRz_eval_apply, placedCnot_eval_apply, placedRz_eval_apply,
    placedCnot_eval_apply, placedRz_eval_apply, placedCnot_eval_apply, placedRz_eval_apply]
  simp only [Function.update_self, Function.update_of_ne h12', Function.update_of_ne h22,
    Function.update_of_ne h22.symm, Function.update_of_ne h21.symm]
  have hupd :
      Function.update (Function.update y k₁ (y k₁ ^^ y j₁)) k₂ (y k₂ ^^ y j₂) =
        Function.update (Function.update y k₂ (y k₂ ^^ y j₂)) k₁ (y k₁ ^^ y j₁) :=
    Function.update_comm h22 _ _ y
  rw [hupd]
  ring

/-! ### Pauli-`X` Invariance and Rooted Spanning Tree CNOT-Reduction Theorem -/

/-- A state `ψ` is invariant under Pauli-`X` on qubit `k` (`X_k |ψ⟩ = |ψ⟩`). -/
def IsPauliXInvariant {n : ℕ} (ψ : Qubits n) (k : Fin n) : Prop :=
  (placedPauliX n k).eval ψ = ψ

/-- If `X_k |ψ⟩ = |ψ⟩`, then `CNOT(j, k)` acts as the identity on `ψ`. -/
theorem placedCnot_eval_eq_self_of_isPauliXInvariant {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {ψ : Qubits n} (hinv : IsPauliXInvariant ψ k) :
    (placedCnot n j k hjk).eval ψ = ψ := by
  ext y
  rw [placedCnot_eval_apply]
  cases hyj : y j
  · simp [Function.update_eq_self]
  · have h := congrArg (fun φ : Qubits n ↦ φ.ofLp y) hinv
    rw [placedPauliX_eval_apply] at h
    simpa [Bool.xor_true] using h

/-- On any state invariant under `X_k`, removing the first `CNOT(j, k)` from the Fig. 1 circuit
preserves the output state exactly. -/
theorem reducedEdgeCircuit_eval_eq_fullEdgeCircuit {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (θ : ℝ)
    {ψ : Qubits n} (hinv : IsPauliXInvariant ψ k) :
    (reducedEdgeCircuit n j k hjk θ).eval ψ = (fullEdgeCircuit n j k hjk θ).eval ψ := by
  simp only [fullEdgeCircuit, reducedEdgeCircuit, Circuit.eval_cons]
  rw [placedCnot_eval_eq_self_of_isPauliXInvariant hjk hinv]

/-- Applying `fullEdgeCircuit` on `(j, k)` preserves Pauli-`X` invariance on every other qubit
`w ∉ {j, k}`. -/
theorem isPauliXInvariant_fullEdgeCircuit_of_ne {n : ℕ} {j k w : Fin n} (hjk : j ≠ k)
    (hwj : w ≠ j) (hwk : w ≠ k) (θ : ℝ) {ψ : Qubits n} (hinv : IsPauliXInvariant ψ w) :
    IsPauliXInvariant ((fullEdgeCircuit n j k hjk θ).eval ψ) w := by
  unfold IsPauliXInvariant
  ext y
  rw [placedPauliX_eval_apply, fullEdgeCircuit_eval_apply, fullEdgeCircuit_eval_apply]
  have h := congrArg (fun φ : Qubits n ↦ φ.ofLp y) hinv
  rw [placedPauliX_eval_apply] at h
  simp only [Function.update_of_ne hwj.symm, Function.update_of_ne hwk.symm, h]

/-- Full (2-CNOT per edge) circuit for a list of directed edges `L` (skipping self-loops). -/
noncomputable def fullEdgeListCircuit {n : ℕ} (L : List (Fin n × Fin n)) (θ : ℝ) : Circuit n :=
  L.flatMap fun e ↦ if h : e.1 ≠ e.2 then fullEdgeCircuit n e.1 e.2 h θ else []

/-- Reduced (1-CNOT per edge) circuit for a list of directed tree edges `L` (skipping
self-loops). -/
noncomputable def reducedEdgeListCircuit {n : ℕ} (L : List (Fin n × Fin n)) (θ : ℝ) : Circuit n :=
  L.flatMap fun e ↦ if h : e.1 ≠ e.2 then reducedEdgeCircuit n e.1 e.2 h θ else []

@[simp]
theorem fullEdgeListCircuit_nil {n : ℕ} (θ : ℝ) :
    fullEdgeListCircuit ([] : List (Fin n × Fin n)) θ = [] := by
  unfold fullEdgeListCircuit; rfl

@[simp]
theorem reducedEdgeListCircuit_nil {n : ℕ} (θ : ℝ) :
    reducedEdgeListCircuit ([] : List (Fin n × Fin n)) θ = [] := by
  unfold reducedEdgeListCircuit; rfl

/-- Inductive condition that each edge `(u, v)` in `L` targets a fresh qubit `v ∉ touched` not yet
touched by any earlier edge. -/
def FreshTargetOrder {n : ℕ} : Finset (Fin n) → List (Fin n × Fin n) → Prop
  | _, [] => True
  | touched, (u, v) :: rest =>
      u ≠ v ∧ v ∉ touched ∧ FreshTargetOrder (insert u (insert v touched)) rest

/-- Core inductive CNOT-reduction theorem: along any fresh-target edge list `L`, the reduced
1-CNOT circuit produces the exact same quantum state as the full 2-CNOT circuit whenever all
untouched qubits start in `X_w |ψ⟩ = |ψ⟩`. -/
theorem reducedEdgeListCircuit_eval_eq_full_of_fresh {n : ℕ} (θ : ℝ) :
    ∀ (L : List (Fin n × Fin n)) (touched : Finset (Fin n)) (ψ : Qubits n),
      FreshTargetOrder touched L →
      (∀ w, w ∉ touched → IsPauliXInvariant ψ w) →
      (reducedEdgeListCircuit L θ).eval ψ = (fullEdgeListCircuit L θ).eval ψ := by
  intro L
  induction L with
  | nil =>
    intro _ _ _ _
    simp [reducedEdgeListCircuit, fullEdgeListCircuit]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    intro touched ψ ⟨huv, hv_not, hrest⟩ hinv
    simp only [reducedEdgeListCircuit, fullEdgeListCircuit, List.flatMap_cons,
      dite_eq_left huv, Circuit.eval_append]
    rw [reducedEdgeCircuit_eval_eq_fullEdgeCircuit huv θ (hinv v hv_not)]
    refine ih (insert u (insert v touched)) ((fullEdgeCircuit n u v huv θ).eval ψ) hrest ?_
    intro w hw
    simp only [Finset.mem_insert, not_or] at hw
    exact isPauliXInvariant_fullEdgeCircuit_of_ne huv hw.1 hw.2.1 θ (hinv w hw.2.2)

/-- Conditions (i) and (ii) of Section 2.2 (`main.tex:179-182, 206`) on an ordered list `L` of
directed edges of a rooted tree `(T, hT, r)`:
- Condition (ii): every edge `(u, v) ∈ L` is oriented from parent `u` to child `v`.
- Coverage: every non-root vertex `v ≠ r` appears exactly once as a target in `L`.
- Condition (i): every ancestor edge appears strictly before its descendant edges in `L`. -/
structure ValidTreeEdgeOrder {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (L : List (Fin n × Fin n)) : Prop where
  /-- Every edge `(u, v)` in `L` is oriented from parent `u` (control) to child `v` (target). -/
  isChild : ∀ e ∈ L, hT.IsChild r e.1 e.2
  /-- Target vertices are pairwise distinct (no tree edge is repeated). -/
  nodup_targets : (L.map Prod.snd).Nodup
  /-- Every non-root vertex appears as the target of its parent edge in `L`. -/
  covers : ∀ v : Fin n, v ≠ r → v ∈ L.map Prod.snd
  /-- Ancestor edges strictly precede descendant edges in `L`. -/
  ancestor_before : ∀ (i j : Fin L.length),
    IsAncestorEdge hT r
      (parentEdge hT r (isChild (L.get i) (List.get_mem L i)).ne_root)
      (parentEdge hT r (isChild (L.get j) (List.get_mem L j)).ne_root) →
    i < j

/-- A valid tree edge ordering has length exactly `n - 1`. -/
theorem ValidTreeEdgeOrder.length_eq {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r : Fin n} {L : List (Fin n × Fin n)} (hL : ValidTreeEdgeOrder hT r L) :
    L.length = n - 1 := by
  have hset : (L.map Prod.snd).toFinset = Finset.univ.erase r := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
      exact (hL.isChild e he).ne_root
    · exact hL.covers v
  have hcard : (L.map Prod.snd).length = (L.map Prod.snd).toFinset.card :=
    (List.toFinset_card_of_nodup hL.nodup_targets).symm
  rw [List.length_map, hset, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

/-- Every `ValidTreeEdgeOrder` is a `FreshTargetOrder` starting from `{r}`: before each edge
`(u, v)` executes, qubit `v` has never appeared in any earlier edge. -/
theorem ValidTreeEdgeOrder.freshTargetOrder {n : ℕ} {T : SimpleGraph (Fin n)} {hT : T.IsTree}
    {r : Fin n} {L : List (Fin n × Fin n)} (hL : ValidTreeEdgeOrder hT r L) :
    FreshTargetOrder ({r} : Finset (Fin n)) L := by
  suffices hgen : ∀ (d k : ℕ), L.length - k = d → k ≤ L.length →
      ∀ touched : Finset (Fin n),
      (∀ w ∈ touched, w = r ∨ ∃ i : Fin L.length, i.1 < k ∧
        (w = (L.get i).1 ∨ w = (L.get i).2)) →
      FreshTargetOrder touched (L.drop k) by
    simpa using hgen L.length 0 (Nat.sub_zero _) (Nat.zero_le _) {r}
      (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
  intro d
  induction d with
  | zero =>
    intro k hd hk touched _
    have hkeq : k = L.length := by omega
    rw [hkeq, List.drop_length]
    trivial
  | succ d ih =>
    intro k hd hk touched htouch
    have hlt : k < L.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    set j : Fin L.length := ⟨k, hlt⟩
    have hj_child : hT.IsChild r (L.get j).1 (L.get j).2 :=
      hL.isChild (L.get j) (List.get_mem L j)
    refine ⟨hj_child.ne, ?_, ?_⟩
    · intro hv_mem
      rcases htouch _ hv_mem with hr | ⟨i, hik, hwu | hwv⟩
      · exact hj_child.ne_root hr
      · have hi_child : hT.IsChild r (L.get i).1 (L.get i).2 :=
          hL.isChild (L.get i) (List.get_mem L i)
        have hanc : IsAncestorEdge hT r
            (parentEdge hT r hj_child.ne_root) (parentEdge hT r hi_child.ne_root) := by
          have hci : hT.IsChild r (L.get j).2 (L.get i).2 := hwu ▸ hi_child
          exact isAncestorEdge_parentEdge_of_isChild hT hj_child.ne_root hci
        have hji : j < i := hL.ancestor_before j i hanc
        exact Nat.not_lt.mpr (le_of_lt hik) hji
      · have hij : i = j := by
          have hnd := List.nodup_iff_injective_get.mp hL.nodup_targets
          have heq : (L.map Prod.snd).get ⟨i.1, by simp⟩ =
              (L.map Prod.snd).get ⟨j.1, by simp⟩ := by
            simp only [List.get_eq_getElem, List.getElem_map]
            exact hwv.symm
          have hval : (⟨i.1, by simp⟩ : Fin (L.map Prod.snd).length).1 =
              (⟨j.1, by simp⟩ : Fin (L.map Prod.snd).length).1 := congrArg Fin.val (hnd heq)
          exact Fin.ext hval
        subst hij
        exact Nat.lt_irrefl _ hik
    · refine ih (k + 1) (by omega) (by omega)
        (insert (L.get j).1 (insert (L.get j).2 touched)) ?_
      intro w hw
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hw
      · exact Or.inr ⟨j, Nat.lt_succ_self k, Or.inl rfl⟩
      · exact Or.inr ⟨j, Nat.lt_succ_self k, Or.inr rfl⟩
      · rcases htouch w hw with rfl | ⟨i, hik, hiw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, hiw⟩

/-- **Rooted Spanning Tree CNOT-Reduction Theorem (Section 2.2, `main.tex:176-206`)**:
for any rooted spanning tree `(T, hT, r)` of `G`, any edge ordering `L` satisfying Conditions (i)
and (ii), any list `R` of remaining non-tree edges, and any rotation angle `θ : ℝ`, replacing each
2-CNOT tree-edge subcircuit by its reduced 1-CNOT subcircuit produces the **exact same quantum
state** when started from the QAOA equal superposition state `|+⟩^{⊗ n}`. -/
theorem ansatz_cnot_reduction_eval_eq {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (L R : List (Fin n × Fin n)) (hL : ValidTreeEdgeOrder hT r L) (θ : ℝ) :
    (reducedEdgeListCircuit L θ ++ fullEdgeListCircuit R θ).eval (uniformSuperposition n) =
      (fullEdgeListCircuit L θ ++ fullEdgeListCircuit R θ).eval (uniformSuperposition n) := by
  rw [Circuit.eval_append, Circuit.eval_append]
  congr 1
  exact reducedEdgeListCircuit_eval_eq_full_of_fresh θ L {r} (uniformSuperposition n)
    hL.freshTargetOrder (fun w _ ↦ uniformSuperposition_pauliX_invariant n w)

/-- Predicate identifying placed CNOT gates in a `Cslib.Quantum.Circuit`. -/
def isCnotGate {n : ℕ} (g : PlacedGate n) : Prop :=
  ∃ h : g.arity = 2, h ▸ g.gate = Gate.cnot

/-- Number of CNOT gates in a quantum circuit `C`. -/
noncomputable def cnotCount {n : ℕ} (C : Circuit n) : ℕ := by
  classical
  exact C.countP fun g ↦ decide (isCnotGate g)

private theorem isCnotGate_placedCnot (n : ℕ) (j k : Fin n) (hjk : j ≠ k) :
    isCnotGate (placedCnot n j k hjk) :=
  ⟨rfl, rfl⟩

private theorem not_isCnotGate_placedRz (n : ℕ) (k : Fin n) (θ : ℝ) :
    ¬ isCnotGate (placedRz n k θ) := by
  rintro ⟨h, _⟩
  cases h

private theorem cnotCount_append {n : ℕ} (C D : Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  classical
  simp [cnotCount, List.countP_append]

private theorem cnotCount_fullEdgeCircuit (n : ℕ) (j k : Fin n) (hjk : j ≠ k) (θ : ℝ) :
    cnotCount (fullEdgeCircuit n j k hjk θ) = 2 := by
  classical
  simp [cnotCount, fullEdgeCircuit, isCnotGate_placedCnot, not_isCnotGate_placedRz]

private theorem cnotCount_reducedEdgeCircuit (n : ℕ) (j k : Fin n) (hjk : j ≠ k) (θ : ℝ) :
    cnotCount (reducedEdgeCircuit n j k hjk θ) = 1 := by
  classical
  simp [cnotCount, reducedEdgeCircuit, isCnotGate_placedCnot, not_isCnotGate_placedRz]

/-- CNOT gate count of `fullEdgeListCircuit` on a loopless edge list equals `2 * L.length`. -/
theorem cnotCount_fullEdgeListCircuit {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ e ∈ L, e.1 ≠ e.2) (θ : ℝ) :
    cnotCount (fullEdgeListCircuit L θ) = 2 * L.length := by
  induction L with
  | nil =>
    classical
    simp [cnotCount, fullEdgeListCircuit]
  | cons e rest ih =>
    have he : e.1 ≠ e.2 := hL e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e'.1 ≠ e'.2 := fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
    have hcons : fullEdgeListCircuit (e :: rest) θ =
        fullEdgeCircuit n e.1 e.2 he θ ++ fullEdgeListCircuit rest θ := by
      simp [fullEdgeListCircuit, he]
    rw [hcons, cnotCount_append, cnotCount_fullEdgeCircuit, ih hrest, List.length_cons]
    omega

/-- CNOT gate count of `reducedEdgeListCircuit` on a loopless edge list equals `L.length`. -/
theorem cnotCount_reducedEdgeListCircuit {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ e ∈ L, e.1 ≠ e.2) (θ : ℝ) :
    cnotCount (reducedEdgeListCircuit L θ) = L.length := by
  induction L with
  | nil =>
    classical
    simp [cnotCount, reducedEdgeListCircuit]
  | cons e rest ih =>
    have he : e.1 ≠ e.2 := hL e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, e'.1 ≠ e'.2 := fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')
    have hcons : reducedEdgeListCircuit (e :: rest) θ =
        reducedEdgeCircuit n e.1 e.2 he θ ++ reducedEdgeListCircuit rest θ := by
      simp [reducedEdgeListCircuit, he]
    rw [hcons, cnotCount_append, cnotCount_reducedEdgeCircuit, ih hrest, List.length_cons]
    omega

/-- **Exact `n - 1` CNOT Gate Reduction (`main.tex:102, 124, 185`)**: the rooted-spanning-tree
optimized ansatz circuit uses exactly `n - 1` fewer CNOT gates than the traditional circuit. -/
theorem optimizedAnsatzCircuit_cnotCount {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (L R : List (Fin n × Fin n)) (hL : ValidTreeEdgeOrder hT r L)
    (hR : ∀ e ∈ R, e.1 ≠ e.2) (θ : ℝ) :
    cnotCount (reducedEdgeListCircuit L θ ++ fullEdgeListCircuit R θ) + (n - 1) =
      cnotCount (fullEdgeListCircuit L θ ++ fullEdgeListCircuit R θ) := by
  have hL_ne : ∀ e ∈ L, e.1 ≠ e.2 := fun e he ↦ (hL.isChild e he).ne
  rw [cnotCount_append, cnotCount_append, cnotCount_reducedEdgeListCircuit L hL_ne θ,
    cnotCount_fullEdgeListCircuit L hL_ne θ, cnotCount_fullEdgeListCircuit R hR θ, hL.length_eq]
  omega

/-- Every `TreeStepSchedule` induces a `ValidTreeEdgeOrder` (ordering edges by step index, so
each step layer consists of pairwise vertex-disjoint edges executing in parallel). -/
theorem exists_validTreeEdgeOrder_of_schedule {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) {d : ℕ} (s : TreeStepSchedule hT r d) :
    ∃ L : List (Fin n × Fin n), ValidTreeEdgeOrder hT r L := by
  classical
  let stepList : Fin d → List (Fin n × Fin n) := fun t ↦
    ((List.finRange n).filter fun v ↦
      if hv : v ≠ r then decide (s.toEdgeColoring (parentEdge hT r hv) = t) else false).map
      fun v ↦ (hT.treeParent r v, v)
  let L : List (Fin n × Fin n) := (List.finRange d).flatMap stepList
  have hmem_stepList : ∀ (t : Fin d) (e : Fin n × Fin n), e ∈ stepList t ↔
      ∃ hv : e.2 ≠ r, e.1 = hT.treeParent r e.2 ∧ s.toEdgeColoring (parentEdge hT r hv) = t := by
    intro t ⟨u, v⟩
    simp only [stepList, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨w, hw, rfl, rfl⟩
      by_cases hwr : w ≠ r
      · rw [dite_eq_left hwr, decide_eq_true_eq] at hw
        exact ⟨hwr, rfl, hw⟩
      · rw [dite_eq_right hwr] at hw
        cases hw
    · rintro ⟨hv, rfl, ht⟩
      refine ⟨v, ?_, rfl, rfl⟩
      rw [dite_eq_left hv, decide_eq_true_eq]
      exact ht
  have hmem_L : ∀ e : Fin n × Fin n, e ∈ L ↔ ∃ hv : e.2 ≠ r, e.1 = hT.treeParent r e.2 := by
    intro e
    simp only [L, List.mem_flatMap, List.mem_finRange, true_and, hmem_stepList]
    exact ⟨fun ⟨_, hv, hu, _⟩ ↦ ⟨hv, hu⟩, fun ⟨hv, hu⟩ ↦ ⟨_, hv, hu, rfl⟩⟩
  have hisChild : ∀ e ∈ L, hT.IsChild r e.1 e.2 := by
    intro e he
    obtain ⟨hv, hu⟩ := (hmem_L e).mp he
    rw [hu]
    exact hT.isChild_treeParent hv
  have hmap_step : ∀ t : Fin d, (stepList t).map Prod.snd =
      (List.finRange n).filter fun v ↦
        if hv : v ≠ r then decide (s.toEdgeColoring (parentEdge hT r hv) = t) else false := by
    intro t
    simp [stepList, List.map_map, Function.comp_def]
  have hnodup : (L.map Prod.snd).Nodup := by
    rw [List.map_flatMap]
    simp_rw [hmap_step]
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ (List.nodup_finRange n).filter _, ?_⟩
    refine (List.nodup_finRange d).imp_of_mem ?_
    intro t₁ t₂ _ _ hne v hv₁ hv₂
    simp only [List.mem_filter, List.mem_finRange, true_and] at hv₁ hv₂
    by_cases hvr : v ≠ r
    · rw [dite_eq_left hvr, decide_eq_true_eq] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
    · rw [dite_eq_right hvr] at hv₁
      cases hv₁
  have hcovers : ∀ v : Fin n, v ≠ r → v ∈ L.map Prod.snd := by
    intro v hv
    exact List.mem_map.mpr ⟨(hT.treeParent r v, v), (hmem_L _).mpr ⟨hv, rfl⟩, rfl⟩
  have hstep_mono : ∀ (i j : Fin L.length),
      s.toEdgeColoring (parentEdge hT r (hisChild (L.get i) (List.get_mem L i)).ne_root) <
        s.toEdgeColoring (parentEdge hT r (hisChild (L.get j) (List.get_mem L j)).ne_root) →
      i < j := by
    intro i j hlt
    by_contra hnot
    have hji : j ≤ i := not_lt.mp hnot
    have hsorted : ∀ (l : List (Fin d)), l.Pairwise (· < ·) →
        (l.flatMap stepList).Pairwise (fun e₁ e₂ ↦
          ∀ (h₁ : e₁.2 ≠ r) (h₂ : e₂.2 ≠ r),
            s.toEdgeColoring (parentEdge hT r h₁) ≤ s.toEdgeColoring (parentEdge hT r h₂)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons t l ihl =>
        intro hp
        obtain ⟨ht, hl⟩ := List.pairwise_cons.mp hp
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ihl hl, ?_⟩
        · refine List.pairwise_iff_getElem.mpr fun a b ha hb _ h₁ h₂ ↦ ?_
          have ha' := (hmem_stepList t _).mp (List.getElem_mem ha)
          have hb' := (hmem_stepList t _).mp (List.getElem_mem hb)
          rw [ha'.2.2, hb'.2.2]
        · intro e₁ he₁ e₂ he₂ h₁ h₂
          have h1 := (hmem_stepList t e₁).mp he₁
          rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂, he₂'⟩
          have h2 := (hmem_stepList t₂ e₂).mp he₂'
          rw [h1.2.2, h2.2.2]
          exact le_of_lt (ht t₂ ht₂)
    have hpw := hsorted (List.finRange d) (List.pairwise_lt_finRange d)
    rcases lt_or_eq_of_le hji with hlt' | rfl
    · have hle := List.pairwise_iff_getElem.mp hpw j.1 i.1 j.2 i.2 hlt'
        (hisChild (L.get j) (List.get_mem L j)).ne_root
        (hisChild (L.get i) (List.get_mem L i)).ne_root
      exact not_lt.mpr hle hlt
    · exact lt_irrefl _ hlt
  refine ⟨L, hisChild, hnodup, hcovers, fun i j hanc ↦ hstep_mono i j (s.ancestor_lt hanc)⟩

/-- **Non-equivalence for `p > 1` (`main.tex:184`)**: after applying one layer of `U(H_P, θ)`,
the reduced 1-CNOT circuit no longer agrees with the full 2-CNOT circuit in a second QAOA
layer. -/
theorem reduced_ne_full_at_level_two :
    let h01 : (0 : Fin 2) ≠ 1 := by decide
    let ψ₁ := (mixerLayer 2 0).eval ((fullEdgeCircuit 2 0 1 h01 (Real.pi / 2)).eval
      (uniformSuperposition 2))
    (reducedEdgeCircuit 2 0 1 h01 (Real.pi / 2)).eval ψ₁ ≠
      (fullEdgeCircuit 2 0 1 h01 (Real.pi / 2)).eval ψ₁ := by
  intro h01 ψ₁ heq
  let y10 : Fin 2 → Bool := fun i ↦ i = 0
  have hy10_0 : y10 0 = true := by decide
  have hy10_1 : y10 1 = false := by decide
  have h10 := congrArg (fun φ : Qubits 2 ↦ φ.ofLp y10) heq
  have hmix : ∀ φ : Qubits 2, (mixerLayer 2 0).eval φ = φ := by
    intro φ
    ext y
    have hfr : List.finRange 2 = [(0 : Fin 2), 1] := by decide
    change (Circuit.eval ((List.finRange 2).map fun k ↦ placedRx 2 k 0) φ).ofLp y = φ.ofLp y
    rw [hfr, List.map_cons, List.map_cons, List.map_nil, Circuit.eval_cons, Circuit.eval_cons,
      Circuit.eval_nil, placedRx_eval_apply, placedRx_eval_apply]
    simp
  have hψ₁ : ∀ y : Fin 2 → Bool, ψ₁.ofLp y =
      (if y 1 ^^ y 0 then Complex.exp (Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2))
        else Complex.exp (-(Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2)))) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 := by
    intro y
    change ((mixerLayer 2 0).eval
      ((fullEdgeCircuit 2 0 1 h01 (Real.pi / 2)).eval (uniformSuperposition 2))).ofLp y = _
    rw [hmix, fullEdgeCircuit_eval_apply, uniformSuperposition_apply]
  have hred : ((reducedEdgeCircuit 2 0 1 h01 (Real.pi / 2)).eval ψ₁).ofLp y10 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 := by
    simp only [reducedEdgeCircuit, Circuit.eval_cons, Circuit.eval_nil]
    rw [placedCnot_eval_apply, placedRz_eval_apply, hψ₁]
    simp only [Function.update_self, Function.update_of_ne h01, hy10_0, hy10_1,
      Bool.false_xor, Bool.xor_self, ↓reduceIte, Bool.false_eq_true, ← mul_assoc,
      ← Complex.exp_add]
    have h0 : Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2) +
        -(Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2)) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  have hfull : ((fullEdgeCircuit 2 0 1 h01 (Real.pi / 2)).eval ψ₁).ofLp y10 =
      Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 := by
    rw [fullEdgeCircuit_eval_apply, hψ₁]
    simp only [hy10_0, hy10_1, Bool.false_xor, ↓reduceIte, ← mul_assoc, ← Complex.exp_add]
    have hpi : Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2) +
        Complex.I * (((Real.pi / 2 : ℝ) : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [hred, hfull] at h10
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have h1 : (1 : ℂ) = Complex.I := mul_right_cancel₀ hsq (by simpa using h10)
  have him := congrArg Complex.im h1
  norm_num at him

end Gates

end Papers.arxiv_2110_04637
