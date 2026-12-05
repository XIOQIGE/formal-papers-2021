module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Quantum Computers Can
   Find Quadratic Nonresidues in Deterministic Polynomial Time", arXiv:2106.03991,
   https://arxiv.org/abs/2106.03991. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03991.GroverInversion
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.RingTheory.Algebraic.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `EQP_K` Gate Set and Exact Barenco Toffoli Compilation

Formalizes the Adleman–DeMarrais–Huang gate set `EQP_K` (`main.tex:350-355`) — single-qubit
unitaries and controlled single-qubit unitaries with matrix entries in `K ⊆ ℂ` — together with
single-qubit/controlled phase rotations and Barenco's exact 5-gate compilation of `Gate.toffoli`
into `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}` (`EQP_{ℚ̄} ⊆ EQP_ℂ`).

## Main definitions

* `Papers.arxiv_2106_03991.phaseGate`, `placedPhaseGate`, `placedCtrlPhaseGate`: single-qubit
  and controlled single-qubit phase gates `diag(1, e^{i φ})`.
* `Papers.arxiv_2106_03991.EqpGateSet`: single-qubit unitaries and controlled single-qubit
  unitaries with entries in `K ⊆ ℂ`.
* `Papers.arxiv_2106_03991.sqrtNotGate`, `toffoliDecomp3`: `V = (1 + i)/2 · I + (1 - i)/2 · X`
  and Barenco's 5-gate decomposition of `Gate.toffoli`.
* `Papers.arxiv_2106_03991.compileGateCodeToEqp`, `compileCodesToEqp`: compiles any `GateCode`
  list (`H`, `NOT`, `CNOT`, `Toffoli`) into an equivalent `Cslib.Quantum.Circuit` over
  `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`.

## Main results

* `eval_placedPhaseGate_apply`, `eval_placedCtrlPhaseGate_apply`: diagonal phase actions.
* `matrix_toffoliDecomp3`: `Circuit.matrix toffoliDecomp3 = Gate.toffoli`.
* `matrix_compileCodesToEqp`, `eval_compileCodesToEqp`: exact semantic preservation.
* `length_compileCodesToEqp_le`: at most `5×` gate overhead.
* `isOver_compileCodesToEqp`, `mem_eqpGateSet_algebraic_phaseGate`,
  `mem_eqpGateSet_algebraic_ctrlPhaseGate`, `mem_eqpGateSet_algebraic_negIdGate`: membership
  in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`.
-/

public section

namespace Papers.arxiv_2106_03991

open Cslib.Quantum Finset

/-! ### Phase gates and the `EQP_K` gate set -/

/-- Single-qubit phase rotation gate `P(φ) = diag(1, e^{i φ})` (`Cslib.Quantum.Gate 1`). -/
noncomputable def phaseGate (φ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool ↦
      if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with x : 1
    by_cases hx : x 0 = true
    · simp only [Pi.star_apply, hx, ↓reduceIte, RCLike.star_def]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    · simp [hx]⟩

/-- Matrix entries of `phaseGate φ`. -/
theorem phaseGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  by_cases h : y = x <;> simp [phaseGate, h]

/-- Placed single-qubit phase gate `P(φ)` on wire `t < m`. -/
noncomputable def placedPhaseGate {m : ℕ} (φ : ℝ) {t : ℕ} (ht : t < m) : PlacedGate m :=
  ⟨1, phaseGate φ, ⟨![⟨t, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩

/-- Placed controlled single-qubit phase gate `Λ(P(φ))` with control `c` and target `t`. -/
noncomputable def placedCtrlPhaseGate {m : ℕ} (φ : ℝ) {c t : ℕ}
    (hc : c < m) (ht : t < m) (hne : c ≠ t) : PlacedGate m :=
  ⟨2, Gate.controlled (phaseGate φ),
    ⟨![⟨c, hc⟩, ⟨t, ht⟩], by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Fin.val hij) hne
      · exact absurd (congrArg Fin.val hij).symm hne
      · rfl⟩⟩

/-- Action of `placedPhaseGate` on any state `ψ : Qubits m`. -/
theorem eval_placedPhaseGate_apply {m : ℕ} (φ : ℝ) {t : ℕ} (ht : t < m)
    (ψ : Qubits m) (y : Fin m → Bool) :
    ((placedPhaseGate φ ht).eval ψ).ofLp y =
      (if readBit y t then Complex.exp (Complex.I * (φ : ℂ)) else 1) * ψ.ofLp y := by
  dsimp only [PlacedGate.eval, PlacedGate.matrix, placedPhaseGate]
  rw [unitaryEquiv_place_of_diagonal _ _
    (fun x : Fin 1 → Bool ↦ if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) rfl ψ y]
  simp only [readBit_of_lt y ht]
  rfl

/-- Action of `placedCtrlPhaseGate` on any state `ψ : Qubits m`. -/
theorem eval_placedCtrlPhaseGate_apply {m : ℕ} (φ : ℝ) {c t : ℕ}
    (hc : c < m) (ht : t < m) (hne : c ≠ t) (ψ : Qubits m) (y : Fin m → Bool) :
    ((placedCtrlPhaseGate φ hc ht hne).eval ψ).ofLp y =
      (if readBit y c && readBit y t then Complex.exp (Complex.I * (φ : ℂ)) else 1) * ψ.ofLp y := by
  have hdiag : (Gate.controlled (phaseGate φ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Matrix.diagonal (fun x : Fin 2 → Bool ↦
        if x 0 && x 1 then Complex.exp (Complex.I * (φ : ℂ)) else 1) := by
    ext u v
    rw [Gate.controlled_apply, Matrix.diagonal_apply, phaseGate_apply]
    have huv : (u = v) ↔ u 0 = v 0 ∧ u 1 = v 1 := by
      simp [funext_iff, Fin.forall_fin_two]
    have huv1 : ((fun _ : Fin 1 ↦ u 1) = (fun _ : Fin 1 ↦ v 1)) ↔ u 1 = v 1 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    rw [if_congr huv rfl rfl, if_congr huv1 rfl rfl]
    cases u 0 <;> cases v 0 <;> cases u 1 <;> cases v 1 <;> simp
  dsimp only [PlacedGate.eval, PlacedGate.matrix, placedCtrlPhaseGate]
  rw [unitaryEquiv_place_of_diagonal _ _ _ hdiag ψ y]
  simp only [readBit_of_lt y hc, readBit_of_lt y ht]
  rfl

/-- Section 5.1 (`main.tex:350-355`): the Adleman–DeMarrais–Huang `EQP_K` gate set consisting of
single-qubit unitary gates `U : Gate 1` and controlled single-qubit unitary gates
`Gate.controlled U : Gate 2` whose matrix entries lie in `K ⊆ ℂ`. -/
def EqpGateSet (K : Set ℂ) : Set (Σ k, Gate k) :=
  {g | (∃ U : Gate 1,
        (∀ y x, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x ∈ K) ∧ g = ⟨1, U⟩) ∨
       (∃ U : Gate 1,
        (∀ y x, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x ∈ K) ∧
        g = ⟨2, Gate.controlled U⟩)}

/-- Monotonicity of `EqpGateSet` in the coefficient set `K`. -/
theorem eqpGateSet_mono {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) : EqpGateSet K₁ ⊆ EqpGateSet K₂ := by
  rintro g (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
  · exact Or.inl ⟨U, fun y x ↦ h (hU y x), rfl⟩
  · exact Or.inr ⟨U, fun y x ↦ h (hU y x), rfl⟩

/-! ### Exact Barenco compilation of `{H, NOT, CNOT, Toffoli}` into `EQP_{ℚ̄}` -/

/-- The square-root-of-NOT single-qubit unitary `V = (1 + i)/2 · I + (1 - i)/2 · X`. -/
noncomputable def sqrtNotGate : Gate 1 :=
  ⟨Matrix.of fun y x : Fin 1 → Bool ↦
      if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum (f : (Fin 1 → Bool) → ℂ) :
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [hsum, if_congr heq rfl rfl]
    have hconj1 : star ((1 + Complex.I) / 2) = (1 - Complex.I) / 2 := by
      rw [RCLike.star_def, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
      ring
    have hconj2 : star ((1 - Complex.I) / 2) = (1 + Complex.I) / 2 := by
      rw [RCLike.star_def, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
      ring
    cases hy0 : y 0 <;> cases hx0 : x 0 <;>
      simp only [Matrix.star_apply, Matrix.of_apply, hy0, hx0, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, hconj1, hconj2] <;>
      (ring_nf; rw [Complex.I_sq]; ring)⟩

/-- Matrix entries of `sqrtNotGate`. -/
theorem sqrtNotGate_apply (y x : Fin 1 → Bool) :
    (sqrtNotGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2 := by
  rfl

/-- `sqrtNotGate` squares to `Gate.not`. -/
theorem sqrtNotGate_mul_self : sqrtNotGate * sqrtNotGate = Gate.not := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Gate.not_apply]
  have hsum (f : (Fin 1 → Bool) → ℂ) :
      ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  have hne : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [hsum, if_congr hne rfl rfl]
  simp only [sqrtNotGate_apply]
  cases y 0 <;> cases x 0 <;>
    exact Complex.ext (by norm_num) (by norm_num)

/-- Matrix entries of `sqrtNotGate⁻¹`. -/
theorem sqrtNotGate_inv_apply (y x : Fin 1 → Bool) :
    ((sqrtNotGate⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (1 - Complex.I) / 2 else (1 + Complex.I) / 2 := by
  have hinv : ((sqrtNotGate⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      star (sqrtNotGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := rfl
  rw [hinv, Matrix.star_apply, sqrtNotGate_apply]
  cases y 0 <;> cases x 0 <;>
    simp [RCLike.star_def, Complex.conj_I, sub_eq_add_neg]

/-- `Gate.cnot` equals `Gate.controlled Gate.not`. -/
theorem cnot_eq_controlled_not : Gate.cnot = Gate.controlled Gate.not := by
  apply Subtype.ext
  ext y x
  rw [Gate.cnot_apply, Gate.controlled_apply, Gate.not_apply]
  have heq : (y = Function.update x 1 (x 1 ^^ x 0)) ↔
      y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) := by
    simp [funext_iff, Fin.forall_fin_two, Function.update_apply]
  have hnot1 : ((fun _ : Fin 1 ↦ y 1) = (fun _ : Fin 1 ↦ !x 1)) ↔ y 1 = !x 1 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  rw [if_congr heq rfl rfl, if_congr hnot1 rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

private def embTwoOfThree (a b : Fin 3) (hab : a ≠ b) : Fin 2 ↪ Fin 3 :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩

private theorem embTwoOfThree_zero (a b : Fin 3) (hab : a ≠ b) : embTwoOfThree a b hab 0 = a := rfl

private theorem embTwoOfThree_one (a b : Fin 3) (hab : a ≠ b) : embTwoOfThree a b hab 1 = b := rfl

/-- Barenco's 5-gate decomposition of the 3-qubit Toffoli gate into controlled single-qubit gates
(`Gate.controlled sqrtNotGate`, `Gate.controlled sqrtNotGate⁻¹`, `Gate.controlled Gate.not`). -/
noncomputable def toffoliDecomp3 : Circuit 3 :=
  [ ⟨2, Gate.controlled sqrtNotGate, embTwoOfThree 1 2 (by decide)⟩,
    ⟨2, Gate.controlled Gate.not, embTwoOfThree 0 1 (by decide)⟩,
    ⟨2, Gate.controlled sqrtNotGate⁻¹, embTwoOfThree 1 2 (by decide)⟩,
    ⟨2, Gate.controlled Gate.not, embTwoOfThree 0 1 (by decide)⟩,
    ⟨2, Gate.controlled sqrtNotGate, embTwoOfThree 0 2 (by decide)⟩ ]

private theorem eval_placedControlled_ket {n : ℕ} (V : Gate 1) (w : Fin 2 ↪ Fin n)
    (x : Fin n → Bool) :
    (PlacedGate.mk 2 (Gate.controlled V) w).eval (ket x) =
      if x (w 0) then
        ∑ b : Bool,
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x (w 1)) •
            ket (Function.update x (w 1) b)
      else ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.controlled_apply]
  have hcond : (∀ j, (¬ ∃ i, w i = j) → y j = x j) ↔ ∀ j, j ≠ w 0 → j ≠ w 1 → y j = x j := by
    refine forall_congr' fun j ↦ ⟨fun h h0 h1 ↦ h fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · exact h0 hi.symm
      · exact h1 hi.symm, fun h hne ↦ h (fun h0 ↦ hne ⟨0, h0.symm⟩) (fun h1 ↦ hne ⟨1, h1.symm⟩)⟩
  by_cases hx0 : x (w 0) = true
  · rw [ite_eq_left hx0, WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_bool]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Function.comp_apply]
    by_cases hrest : ∀ j, j ≠ w 0 → j ≠ w 1 → y j = x j
    · rw [ite_eq_left (hcond.mpr hrest)]
      by_cases hy0 : y (w 0) = x (w 0)
      · rw [ite_eq_left hy0, ite_eq_left hx0]
        have hupd (b : Bool) : y = Function.update x (w 1) b ↔ y (w 1) = b := by
          rw [funext_iff]
          constructor
          · intro h; simpa using h (w 1)
          · intro h j
            by_cases hj1 : j = w 1
            · subst hj1; simpa using h
            · rw [Function.update_of_ne hj1]
              by_cases hj0 : j = w 0
              · subst hj0; exact hy0
              · exact hrest j hj0 hj1
        simp only [hupd]
        cases y (w 1) <;> simp
      · rw [ite_eq_right hy0]
        have hne (b : Bool) : y ≠ Function.update x (w 1) b := by
          intro hEq
          have h0 := congrFun hEq (w 0)
          rw [Function.update_of_ne (w.injective.ne (by decide))] at h0
          exact hy0 h0
        simp [hne false, hne true]
    · rw [ite_eq_right (mt hcond.mp hrest)]
      have hne (b : Bool) : y ≠ Function.update x (w 1) b := by
        intro hEq
        apply hrest
        intro j hj0 hj1
        have hj := congrFun hEq j
        rwa [Function.update_of_ne hj1] at hj
      simp [hne false, hne true]
  · rw [ite_eq_right hx0, ket_apply]
    have hx0f : x (w 0) = false := Bool.eq_false_iff.mpr hx0
    simp only [Function.comp_apply, hx0f, Bool.false_eq_true, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx; simp [hx0f]
    · rw [ite_eq_right hyx]
      split_ifs with h1 h2 h3
      · exfalso; apply hyx; funext j
        by_cases hj0 : j = w 0
        · subst hj0; exact h2.trans hx0f.symm
        · by_cases hj1 : j = w 1
          · subst hj1; exact h3
          · exact hcond.mp h1 j hj0 hj1
      · rfl
      · rfl
      · rfl

/-- Barenco's 5-gate circuit `toffoliDecomp3` equals `Gate.toffoli` as a 3-qubit unitary. -/
theorem matrix_toffoliDecomp3 : Circuit.matrix toffoliDecomp3 = Gate.toffoli := by
  have hnot_eval (w : Fin 2 ↪ Fin 3) (u : Fin 3 → Bool) :
      (PlacedGate.mk 2 (Gate.controlled Gate.not) w).eval (ket u) =
        ket (Function.update u (w 1) (u (w 1) ^^ u (w 0))) := by
    rw [eval_placedControlled_ket]
    cases hu : u (w 0)
    · simp [Function.update_eq_self]
    · simp only [↓reduceIte, Fintype.sum_bool, Gate.not_apply]
      have hff : ((fun _ : Fin 1 ↦ false) = (fun _ : Fin 1 ↦ !u (w 1))) ↔ u (w 1) = true := by
        cases u (w 1) <;> simp [funext_iff]
      have htt : ((fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ !u (w 1))) ↔ u (w 1) = false := by
        cases u (w 1) <;> simp [funext_iff]
      rw [if_congr hff rfl rfl, if_congr htt rfl rfl]
      cases u (w 1) <;> simp
  have hupd1 (a b c d : Bool) : Function.update ![a, b, c] (1 : Fin 3) d = ![a, d, c] := by
    funext i; fin_cases i <;> rfl
  have hupd2 (a b c d : Bool) : Function.update ![a, b, c] (2 : Fin 3) d = ![a, b, d] := by
    funext i; fin_cases i <;> rfl
  have hvec2 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 2 = c := rfl
  have hmul_step (a b c : Bool) (U W : Gate 1) :
      ∑ r : Bool,
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ r) (fun _ ↦ c) •
          ∑ s : Bool,
            (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ s) (fun _ ↦ r) •
              ket ![a, b, s] =
        ∑ s : Bool,
          ((W * U : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ s) (fun _ ↦ c) •
            ket ![a, b, s] := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    have hsum (f : (Fin 1 → Bool) → ℂ) :
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    rw [hsum, Fintype.sum_bool]
    ring
  have heval (a b c : Bool) :
      Circuit.eval toffoliDecomp3 (ket ![a, b, c]) = ket ![a, b, c ^^ (a && b)] := by
    simp only [toffoliDecomp3, Circuit.eval_cons, Circuit.eval_nil]
    cases a <;> cases b
    · simp only [eval_placedControlled_ket, hnot_eval, embTwoOfThree_zero, embTwoOfThree_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
        Bool.xor_false, Bool.and_false, hupd1]
    · simp only [eval_placedControlled_ket, embTwoOfThree_zero, embTwoOfThree_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, ↓reduceIte, hupd2,
        map_sum, map_smul, hnot_eval, Bool.xor_false, hupd1, Bool.false_eq_true, Bool.false_and]
      rw [hmul_step, inv_mul_cancel]
      simp [Matrix.one_apply]
      have hne : ((fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ false)) ↔ False := by
        simp [funext_iff]
      have hne' : ((fun _ : Fin 1 ↦ false) = (fun _ : Fin 1 ↦ true)) ↔ False := by
        simp [funext_iff]
      cases c <;> simp [hne, hne']
    · simp only [eval_placedControlled_ket, embTwoOfThree_zero, embTwoOfThree_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, Bool.false_eq_true,
        ↓reduceIte, hnot_eval, Bool.false_xor, hupd1, hupd2, map_sum, map_smul, Bool.true_xor,
        Bool.not_true, Bool.and_false, Bool.xor_false]
      rw [hmul_step, mul_inv_cancel]
      simp [Matrix.one_apply]
      have hne : ((fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ false)) ↔ False := by
        simp [funext_iff]
      have hne' : ((fun _ : Fin 1 ↦ false) = (fun _ : Fin 1 ↦ true)) ↔ False := by
        simp [funext_iff]
      cases c <;> simp [hne, hne']
    · simp only [eval_placedControlled_ket, embTwoOfThree_zero, embTwoOfThree_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hvec2, ↓reduceIte, hupd2,
        map_sum, map_smul, hnot_eval, Bool.xor_true, Bool.not_true, Bool.not_false,
        hupd1, Bool.false_eq_true, Bool.and_self]
      rw [hmul_step, sqrtNotGate_mul_self]
      simp only [Fintype.sum_bool, Gate.not_apply]
      have hff : ((fun _ : Fin 1 ↦ false) = (fun _ : Fin 1 ↦ !c)) ↔ c = true := by
        cases c <;> simp [funext_iff]
      have htt : ((fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ !c)) ↔ c = false := by
        cases c <;> simp [funext_iff]
      rw [if_congr hff rfl rfl, if_congr htt rfl rfl]
      cases c <;> simp
  apply Subtype.ext
  ext y x
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  have h2 : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 :=
    Gate.ofPerm_apply _ y x
  rw [← Circuit.eval_ket_apply, h2, hx, heval, ket_apply, hupd2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hvec2]

/-- Compile a single `GateCode` into a circuit over `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`
(`1` gate for `H`, `NOT`, `CNOT`, and `5` gates for `Toffoli`). -/
noncomputable def compileGateCodeToEqp (m : ℕ) : GateCode → Circuit m
  | (true, t, []) =>
    if h : t < m then [⟨1, Gate.hadamard, ⟨![⟨t, h⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩]
    else []
  | (false, t, []) =>
    if h : t < m then [⟨1, Gate.not, ⟨![⟨t, h⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩]
    else []
  | (false, t, [c]) =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      [⟨2, Gate.controlled Gate.not, ⟨![⟨c, h.1⟩, ⟨t, h.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩⟩]
    else []
  | (false, t, [c₁, c₂]) =>
    if h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      Circuit.mapWires ⟨![⟨c₁, h.1⟩, ⟨c₂, h.2.1⟩, ⟨t, h.2.2.1⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩
        toffoliDecomp3
    else []
  | _ => []

/-- Compile a list of `GateCode`s into an equivalent `Cslib.Quantum.Circuit m` over
`EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`. -/
noncomputable def compileCodesToEqp (m : ℕ) (gs : List GateCode) : Circuit m :=
  gs.flatMap (compileGateCodeToEqp m)

/-- Compiling `gs` to `EqpGateSet` preserves the exact unitary matrix of `Circuit.ofCodes m gs`. -/
theorem matrix_compileCodesToEqp (m : ℕ) (gs : List GateCode) :
    Circuit.matrix (compileCodesToEqp m gs) = Circuit.matrix (Circuit.ofCodes m gs) := by
  have hsingle (g : GateCode) :
      Circuit.matrix (compileGateCodeToEqp m g) =
        Circuit.matrix ((GateCode.toPlacedGate? m g).toList) := by
    match g with
    | (true, t, []) =>
      by_cases h : t < m <;> simp [compileGateCodeToEqp, GateCode.toPlacedGate?, h]
    | (true, t, _ :: _) =>
      simp [compileGateCodeToEqp, GateCode.toPlacedGate?]
    | (false, t, []) =>
      by_cases h : t < m <;> simp [compileGateCodeToEqp, GateCode.toPlacedGate?, h]
    | (false, t, [c]) =>
      by_cases h : c < m ∧ t < m ∧ c ≠ t
      · rw [compileGateCodeToEqp, GateCode.toPlacedGate?, dite_eq_left h, dite_eq_left h]
        simp only [Option.toList_some, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          PlacedGate.matrix, cnot_eq_controlled_not]
      · simp [compileGateCodeToEqp, GateCode.toPlacedGate?, h]
    | (false, t, [c₁, c₂]) =>
      by_cases h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
      · rw [compileGateCodeToEqp, GateCode.toPlacedGate?, dite_eq_left h, dite_eq_left h]
        simp only [Option.toList_some, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          PlacedGate.matrix]
        apply Subtype.ext
        ext y x
        rw [Circuit.matrix_mapWires, matrix_toffoliDecomp3, place_apply]
        simp only [AgreeOff]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; exact h2 fun j hj ↦ h1 j fun i hi ↦ hj ⟨i, hi⟩
        · exfalso; exact h1 fun j hj ↦ h3 j fun ⟨i, hi⟩ ↦ hj i hi
        · rfl
      · simp [compileGateCodeToEqp, GateCode.toPlacedGate?, h]
    | (false, t, _ :: _ :: _ :: _) =>
      simp [compileGateCodeToEqp, GateCode.toPlacedGate?]
  induction gs with
  | nil => simp [compileCodesToEqp, Circuit.ofCodes]
  | cons g gs ih =>
    dsimp only [compileCodesToEqp, Circuit.ofCodes] at ih ⊢
    rw [List.flatMap_cons, Circuit.matrix_append, hsingle, ih]
    cases h : GateCode.toPlacedGate? m g <;> simp [h]

/-- Compiling `gs ++ hs` to `EqpGateSet` is the concatenation of compiling `gs` and `hs`. -/
theorem compileCodesToEqp_append (m : ℕ) (gs hs : List GateCode) :
    compileCodesToEqp m (gs ++ hs) = compileCodesToEqp m gs ++ compileCodesToEqp m hs := by
  exact List.flatMap_append

/-- Compiling `gs` to `EqpGateSet` preserves the exact state evaluation of
`Circuit.ofCodes m gs`. -/
theorem eval_compileCodesToEqp (m : ℕ) (gs : List GateCode) (ψ : Qubits m) :
    Circuit.eval (compileCodesToEqp m gs) ψ = Circuit.eval (Circuit.ofCodes m gs) ψ := by
  simp only [Circuit.eval, matrix_compileCodesToEqp]

/-- Compiling `gs` increases gate count by at most a factor of `5`. -/
theorem length_compileCodesToEqp_le (m : ℕ) (gs : List GateCode) :
    (compileCodesToEqp m gs).length ≤ 5 * gs.length := by
  have hsingle (g : GateCode) : (compileGateCodeToEqp m g).length ≤ 5 := by
    match g with
    | (true, t, []) => by_cases h : t < m <;> simp [compileGateCodeToEqp, h]
    | (true, t, _ :: _) => simp [compileGateCodeToEqp]
    | (false, t, []) => by_cases h : t < m <;> simp [compileGateCodeToEqp, h]
    | (false, t, [c]) => by_cases h : c < m ∧ t < m ∧ c ≠ t <;> simp [compileGateCodeToEqp, h]
    | (false, t, [c₁, c₂]) =>
      by_cases h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
      · simp [compileGateCodeToEqp, h, Circuit.mapWires, toffoliDecomp3]
      · simp [compileGateCodeToEqp, h]
    | (false, t, _ :: _ :: _ :: _) => simp [compileGateCodeToEqp]
  induction gs with
  | nil => simp [compileCodesToEqp]
  | cons g gs ih =>
    dsimp only [compileCodesToEqp] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hsingle g
    omega

private theorem isAlgebraic_zero_complex : IsAlgebraic ℚ (0 : ℂ) :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, by simp⟩

private theorem isAlgebraic_one_complex : IsAlgebraic ℚ (1 : ℂ) :=
  ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp⟩

private theorem isAlgebraic_neg_one_complex : IsAlgebraic ℚ (-1 : ℂ) :=
  ⟨Polynomial.X + 1, by
    intro h0
    have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 1) h0
    simp [Polynomial.coeff_one] at this, by simp⟩

private theorem isAlgebraic_inv_sqrt_two : IsAlgebraic ℚ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  refine ⟨2 * Polynomial.X ^ 2 - 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
    simp [Polynomial.coeff_one] at this
  · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Polynomial.eval₂_one]
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

private theorem isAlgebraic_neg_inv_sqrt_two : IsAlgebraic ℚ (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
  refine ⟨2 * Polynomial.X ^ 2 - 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
    simp [Polynomial.coeff_one] at this
  · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Polynomial.eval₂_one]
    rw [neg_sq, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

private theorem isAlgebraic_one_add_I_div_two : IsAlgebraic ℚ ((1 + Complex.I) / 2) := by
  refine ⟨2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
    simp [Polynomial.coeff_one, Polynomial.coeff_X] at this
  · simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      Polynomial.eval₂_one]
    ring_nf
    rw [Complex.I_sq]
    ring

private theorem isAlgebraic_one_sub_I_div_two : IsAlgebraic ℚ ((1 - Complex.I) / 2) := by
  refine ⟨2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 1, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
    simp [Polynomial.coeff_one, Polynomial.coeff_X] at this
  · simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      Polynomial.eval₂_one]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Every gate emitted by `compileCodesToEqp` belongs to `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`. -/
theorem isOver_compileCodesToEqp (m : ℕ) (gs : List GateCode) :
    Circuit.IsOver (EqpGateSet {z : ℂ | IsAlgebraic ℚ z}) (compileCodesToEqp m gs) := by
  have hH : ∀ y x, (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x ∈
      {z : ℂ | IsAlgebraic ℚ z} := by
    intro y x
    rw [Gate.hadamard_apply]
    cases y 0 <;> cases x 0 <;>
      simp only [Set.mem_ofPred_eq, Bool.false_and, Bool.and_false, Bool.and_self, ↓reduceIte,
        Bool.false_eq_true, one_mul, neg_one_mul]
    · exact isAlgebraic_inv_sqrt_two
    · exact isAlgebraic_inv_sqrt_two
    · exact isAlgebraic_inv_sqrt_two
    · exact isAlgebraic_neg_inv_sqrt_two
  have hN : ∀ y x, (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x ∈
      {z : ℂ | IsAlgebraic ℚ z} := by
    intro y x
    rw [Gate.not_apply]
    split_ifs <;> simp [isAlgebraic_one_complex, isAlgebraic_zero_complex]
  have hV : ∀ y x, (sqrtNotGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x ∈
      {z : ℂ | IsAlgebraic ℚ z} := by
    intro y x
    rw [sqrtNotGate_apply]
    split_ifs <;> simp [isAlgebraic_one_add_I_div_two, isAlgebraic_one_sub_I_div_two]
  have hVinv : ∀ y x,
      ((sqrtNotGate⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x ∈
        {z : ℂ | IsAlgebraic ℚ z} := by
    intro y x
    rw [sqrtNotGate_inv_apply]
    split_ifs <;> simp [isAlgebraic_one_add_I_div_two, isAlgebraic_one_sub_I_div_two]
  intro pg hpg
  obtain ⟨g, _, hpg⟩ := List.mem_flatMap.mp hpg
  match g with
  | (true, t, []) =>
    by_cases h : t < m
    · simp only [compileGateCodeToEqp, h, ↓reduceDIte, List.mem_singleton] at hpg
      subst hpg; exact Or.inl ⟨Gate.hadamard, hH, rfl⟩
    · simp [compileGateCodeToEqp, h] at hpg
  | (true, t, _ :: _) => simp [compileGateCodeToEqp] at hpg
  | (false, t, []) =>
    by_cases h : t < m
    · simp only [compileGateCodeToEqp, h, ↓reduceDIte, List.mem_singleton] at hpg
      subst hpg; exact Or.inl ⟨Gate.not, hN, rfl⟩
    · simp [compileGateCodeToEqp, h] at hpg
  | (false, t, [c]) =>
    by_cases h : c < m ∧ t < m ∧ c ≠ t
    · rw [compileGateCodeToEqp, dite_eq_left h] at hpg
      simp only [List.mem_singleton] at hpg
      subst hpg; exact Or.inr ⟨Gate.not, hN, rfl⟩
    · rw [compileGateCodeToEqp, dite_eq_right h] at hpg
      exact absurd hpg (List.not_mem_nil)
  | (false, t, [c₁, c₂]) =>
    by_cases h : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
    · rw [compileGateCodeToEqp, dite_eq_left h] at hpg
      simp only [toffoliDecomp3, Circuit.mapWires, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hpg
      rcases hpg with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨sqrtNotGate, hV, rfl⟩
      · exact Or.inr ⟨Gate.not, hN, rfl⟩
      · exact Or.inr ⟨sqrtNotGate⁻¹, hVinv, rfl⟩
      · exact Or.inr ⟨Gate.not, hN, rfl⟩
      · exact Or.inr ⟨sqrtNotGate, hV, rfl⟩
    · rw [compileGateCodeToEqp, dite_eq_right h] at hpg
      exact absurd hpg (List.not_mem_nil)
  | (false, t, _ :: _ :: _ :: _) => simp [compileGateCodeToEqp] at hpg

/-- `phaseGate φ` lies in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}` whenever `e^{i φ}` is algebraic. -/
theorem mem_eqpGateSet_algebraic_phaseGate {φ : ℝ}
    (hφ : IsAlgebraic ℚ (Complex.exp (Complex.I * (φ : ℂ)))) :
    (⟨1, phaseGate φ⟩ : Σ k, Gate k) ∈ EqpGateSet {z : ℂ | IsAlgebraic ℚ z} := by
  refine Or.inl ⟨phaseGate φ, fun y x ↦ ?_, rfl⟩
  rw [phaseGate_apply]
  split_ifs <;> simp [hφ, isAlgebraic_one_complex, isAlgebraic_zero_complex]

/-- `Gate.controlled (phaseGate φ)` lies in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}` whenever
`e^{i φ}` is algebraic. -/
theorem mem_eqpGateSet_algebraic_ctrlPhaseGate {φ : ℝ}
    (hφ : IsAlgebraic ℚ (Complex.exp (Complex.I * (φ : ℂ)))) :
    (⟨2, Gate.controlled (phaseGate φ)⟩ : Σ k, Gate k) ∈ EqpGateSet {z : ℂ | IsAlgebraic ℚ z} := by
  refine Or.inr ⟨phaseGate φ, fun y x ↦ ?_, rfl⟩
  rw [phaseGate_apply]
  split_ifs <;> simp [hφ, isAlgebraic_one_complex, isAlgebraic_zero_complex]

/-- `negIdGate` (`-I`) lies in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`. -/
theorem mem_eqpGateSet_algebraic_negIdGate :
    (⟨1, negIdGate⟩ : Σ k, Gate k) ∈ EqpGateSet {z : ℂ | IsAlgebraic ℚ z} := by
  refine Or.inl ⟨negIdGate, fun y x ↦ ?_, rfl⟩
  rw [negIdGate_apply]
  split_ifs <;> simp [isAlgebraic_neg_one_complex, isAlgebraic_zero_complex]

/-- `placedPhaseGate φ ht` lies in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}` whenever `e^{i φ}`
is algebraic. -/
theorem mem_eqpGateSet_algebraic_placedPhaseGate {m : ℕ} {φ : ℝ} {t : ℕ} (ht : t < m)
    (hφ : IsAlgebraic ℚ (Complex.exp (Complex.I * (φ : ℂ)))) :
    (⟨(placedPhaseGate φ ht).arity, (placedPhaseGate φ ht).gate⟩ : Σ k, Gate k) ∈
      EqpGateSet {z : ℂ | IsAlgebraic ℚ z} := by
  exact mem_eqpGateSet_algebraic_phaseGate hφ

/-- `placedCtrlPhaseGate φ hc ht hne` lies in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}` whenever
`e^{i φ}` is algebraic. -/
theorem mem_eqpGateSet_algebraic_placedCtrlPhaseGate {m : ℕ} {φ : ℝ} {c t : ℕ}
    (hc : c < m) (ht : t < m) (hne : c ≠ t)
    (hφ : IsAlgebraic ℚ (Complex.exp (Complex.I * (φ : ℂ)))) :
    (⟨(placedCtrlPhaseGate φ hc ht hne).arity, (placedCtrlPhaseGate φ hc ht hne).gate⟩ :
        Σ k, Gate k) ∈
      EqpGateSet {z : ℂ | IsAlgebraic ℚ z} := by
  exact mem_eqpGateSet_algebraic_ctrlPhaseGate hφ

/-- `negIdPlacedGate hm` lies in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`. -/
theorem mem_eqpGateSet_algebraic_negIdPlacedGate {m : ℕ} (hm : 0 < m) :
    (⟨(negIdPlacedGate hm).arity, (negIdPlacedGate hm).gate⟩ : Σ k, Gate k) ∈
      EqpGateSet {z : ℂ | IsAlgebraic ℚ z} := by
  exact mem_eqpGateSet_algebraic_negIdGate

end Papers.arxiv_2106_03991
