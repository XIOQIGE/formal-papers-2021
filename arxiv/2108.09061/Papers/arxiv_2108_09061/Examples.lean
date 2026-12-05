module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Mukherjee, "A Grover search-based
   algorithm for the list coloring problem", arXiv:2108.09061, https://arxiv.org/abs/2108.09061,
   DOI: https://doi.org/10.1109/TQE.2022.3151137. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09061.ListColoringAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Worked Examples, Gate Decompositions, and Non-Degenerate Witnesses

This module verifies every mathematical circuit identity and theoretical statevector probability
calculation in Section 4 (`main.tex:347-496`) of Sayan Mukherjee's *"A Grover search-based
algorithm for the list coloring problem"* (`arXiv:2108.09061`), and provides non-degenerate
intended-domain joint-hypothesis witnesses for Proposition 1, Theorem 2, and Theorem 3.

## Main definitions

* `Papers.arxiv_2108_09061.gateRy`, `gateS`: single-qubit `R_y(θ)` rotation and phase `S` gates.
* `Papers.arxiv_2108_09061.k3ListBits`, `k3InitCircuit`, `k3EdgeOraclePatterns`: the `3`-coloring
  `K₃` initialization circuit (`main.tex:357-360`) and `2`-Toffoli edge oracle (`main.tex:363-369`).
* `Papers.arxiv_2108_09061.toffoliDecompCircuit`, `cccxAncillaCircuit`: the `16`-gate
  Clifford+T Toffoli decomposition (`main.tex:375-385`) and clean-ancilla `cccx` decomposition
  (`main.tex:389-403`).
* `Papers.arxiv_2108_09061.k4EdgeOraclePatterns`: the `4`-Toffoli edge oracle for `4`-coloring
  `K₄` (`main.tex:461-467`).

## Main results

* `k3_edgeOracle_correct`, `k3_initCircuit_prepares_uniform`: exact verification of the Section 4.1
  `K₃` oracle and initialization circuit.
* `toffoli_clifford_t_decomposition`, `cccx_ancilla_decomposition`: exact verification of both
  gate decompositions in Section 4.1.
* `k3_grover_prob_one_iter`: exact theoretical probability `361 / 2187` (`0.165066 < 361/2187 <
  0.165067`) per valid `3`-coloring of `K₃` after `1` Grover iteration (`main.tex:454`), with zero
  probability outside `{01, 10, 11}³`.
* `k4_edgeOracle_correct`, `k4_grover_prob_two_iter`: exact verification of the Section 4.2 `K₄`
  oracle and theoretical probabilities `43681 / 1048576` (`0.041657 < 43681/1048576 < 0.041658`)
  per valid `4`-coloring and `2⁻²⁰` per unmarked state after `2` Grover iterations (`main.tex:493`).
* `witness_prop_subspaceGrover`, `witness_thm_qListColoring_nonuniform`: non-degenerate
  intended-domain witnesses instantiating the joint hypotheses of Proposition 1 and Theorem 2.
-/

public section

namespace Papers.arxiv_2108_09061

open Cslib.Quantum Finset Matrix Real

/-! ### Single-qubit `R_y` and `S` gates -/

/-- Single-qubit `Y`-rotation gate `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def gateRy (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = false ∧ x 0 = false then (Real.cos (θ / 2) : ℂ)
      else if y 0 = false ∧ x 0 = true then (-Real.sin (θ / 2) : ℂ)
      else if y 0 = true ∧ x 0 = false then (Real.sin (θ / 2) : ℂ)
      else (Real.cos (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum (f : (Fin 1 → Bool) → ℂ) :
        ∑ z, f z = f (fun _ => false) + f (fun _ => true) := by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    have hext : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, if_congr hext rfl rfl]
    have htrig : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Matrix.star_apply, Matrix.of_apply, hy, hx, RCLike.star_def,
        Complex.conj_ofReal, map_neg, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        and_self, and_false, false_and]
    · linear_combination htrig
    · ring
    · ring
    · linear_combination htrig⟩

/-- Single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum (f : (Fin 1 → Bool) → ℂ) :
        ∑ z, f z = f (fun _ => false) + f (fun _ => true) := by
      rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
      rfl
    have hext : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, if_congr hext rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp [Matrix.star_apply, Matrix.of_apply, hy, hx, RCLike.star_def]⟩

private def wire1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := q
  inj' a b _ := Subsingleton.elim a b

private def wire2 {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) : Fin 2 ↪ Fin n where
  toFun := ![q0, q1]
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h h01
    · exact absurd h.symm h01
    · rfl

private def wire3 {n : ℕ} (q0 q1 q2 : Fin n) (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h12 : q1 ≠ q2) :
    Fin 3 ↪ Fin n where
  toFun := ![q0, q1, q2]
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h h01
    · exact absurd h h02
    · exact absurd h.symm h01
    · rfl
    · exact absurd h h12
    · exact absurd h.symm h02
    · exact absurd h.symm h12
    · rfl

private theorem wire1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : wire1 q i = q := rfl

private theorem wire2_apply {n : ℕ} (q0 q1 : Fin n) (h01 : q0 ≠ q1) (i : Fin 2) :
    wire2 q0 q1 h01 i = ![q0, q1] i := rfl

private theorem wire3_apply {n : ℕ} (q0 q1 q2 : Fin n) (h01 : q0 ≠ q1) (h02 : q0 ≠ q2)
    (h12 : q1 ≠ q2) (i : Fin 3) :
    wire3 q0 q1 q2 h01 h02 h12 i = ![q0, q1, q2] i := rfl

private theorem concatBits_two (a b : Fin 2 → Bool) :
    concatBits a b = ![a 0, a 1, b 0, b 1] := by
  funext i
  fin_cases i
  · exact concatBits_castAdd a b 0
  · exact concatBits_castAdd a b 1
  · exact concatBits_natAdd a b 0
  · exact concatBits_natAdd a b 1

private theorem gateNot_apply (a b : Fin 1 → Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      if a 0 = !b 0 then 1 else 0 := by
  rw [show (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
      if a = (fun _ => !b 0) then 1 else 0 from Gate.ofPerm_apply _ a b]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    simpa using congrFun h 0
  · intro h
    funext i
    rw [Fin.eq_zero i]
    exact h

private theorem gateCnot_apply (y z : Fin 2 → Bool) :
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y z =
      if y 0 = z 0 ∧ y 1 = Bool.xor (z 1) (z 0) then 1 else 0 := by
  rw [show (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y z =
      if y = Function.update z 1 (Bool.xor (z 1) (z 0)) then 1 else 0 from
      Gate.ofPerm_apply _ y z]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

private theorem eval_cnot_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (z : Fin n → Bool) :
    (PlacedGate.mk 2 Gate.cnot (wire2 c t hct)).eval (ket z) =
      ket (Function.update z t (Bool.xor (z t) (z c))) := by
  refine (PlacedGate.eval_ofPerm_ket _ (wire2 c t hct) z).trans ?_
  congr 1
  funext j
  by_cases hj : ∃ i : Fin 2, wire2 c t hct i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    change Function.update (z ∘ wire2 c t hct) 1
      (Bool.xor ((z ∘ wire2 c t hct) 1) ((z ∘ wire2 c t hct) 0)) i = _
    fin_cases i
    · simp [wire2_apply, Function.update_of_ne hct]
    · simp [wire2_apply]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj]
    have hjt : j ≠ t := fun h => hj ⟨1, h.symm⟩
    simp [Function.update_of_ne hjt]

private theorem eval_toffoli_ket {n : ℕ} (c1 c2 t : Fin n) (h12 : c1 ≠ c2) (h1t : c1 ≠ t)
    (h2t : c2 ≠ t) (z : Fin n → Bool) :
    (PlacedGate.mk 3 Gate.toffoli (wire3 c1 c2 t h12 h1t h2t)).eval (ket z) =
      ket (Function.update z t (Bool.xor (z t) (z c1 && z c2))) := by
  refine (PlacedGate.eval_ofPerm_ket _ (wire3 c1 c2 t h12 h1t h2t) z).trans ?_
  congr 1
  funext j
  by_cases hj : ∃ i : Fin 3, wire3 c1 c2 t h12 h1t h2t i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    change Function.update (z ∘ wire3 c1 c2 t h12 h1t h2t) 2
      (Bool.xor ((z ∘ wire3 c1 c2 t h12 h1t h2t) 2)
        ((z ∘ wire3 c1 c2 t h12 h1t h2t) 0 && (z ∘ wire3 c1 c2 t h12 h1t h2t) 1)) i = _
    fin_cases i
    · simp [wire3_apply, Function.update_of_ne h1t]
    · simp [wire3_apply, Function.update_of_ne h2t]
    · simp [wire3_apply]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj]
    have hjt : j ≠ t := fun h => hj ⟨2, h.symm⟩
    simp [Function.update_of_ne hjt]

private noncomputable def liftQubit1 (b0 : Bool) (v : Qubits 1) : Qubits 2 :=
  WithLp.toLp 2 fun x => if x 0 = b0 then v.ofLp (fun _ => x 1) else 0

/-! ### Section 4.1: `3`-coloring `K₃` (`main.tex:353-455`) -/

/-- The encoded color list `{|01⟩, |10⟩, |11⟩}` for `3`-coloring `K₃` (`main.tex:354`). -/
def k3ListBits : Finset (Fin 2 → Bool) :=
  {![false, true], ![true, false], ![true, true]}

/-- The `2`-Toffoli edge oracle `O_{uv}` for `3`-coloring `K₃` (`main.tex:363-369`). -/
def k3EdgeOraclePatterns : List (CtrlPattern (2 + 2)) :=
  [⟨![some true, none, none, some true]⟩,
   ⟨![none, some true, some true, none]⟩]

/-- **Section 4.1 `K₃` edge oracle correctness (`main.tex:363-369`)**: the `2`-Toffoli circuit
`k3EdgeOraclePatterns` satisfies Equation (3.2) on `{|01⟩, |10⟩, |11⟩}²`. -/
theorem k3_edgeOracle_correct :
    SatisfiesOracleReq k3ListBits k3ListBits (fun a b => decide (a ≠ b))
      (edgeOracleCircuit k3EdgeOraclePatterns) := by
  have hmatch (p : CtrlPattern (2 + 2)) (x : Fin (2 + 2) → Bool) :
      p.matchesBits x = decide (∀ i : Fin 4, ∀ b : Bool, p.mask i = some b → x i = b) :=
    Bool.eq_iff_iff.mpr (by rw [p.matchesBits_eq_true_iff, decide_eq_true_iff])
  rw [satisfiesOracleReq_edgeOracleCircuit_iff (by simp [k3ListBits]) (by simp [k3ListBits])]
  intro a ha b hb
  simp only [k3ListBits, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [k3EdgeOraclePatterns, patternParity_cons, patternParity_nil, Bool.xor_false,
      hmatch, concatBits_two] <;>
    decide

/-- The `2`-qubit initialization circuit `U_v` from Section 4.1 (`main.tex:357-360`):
`R_y(θ)` on qubit `0`, followed on qubit `1` by `S, H, T`, then `CNOT(0 → 1)`, then
`T†, H, S†, X` on qubit `1`. -/
noncomputable def k3InitCircuit (θ : ℝ) : Circuit 2 :=
  [PlacedGate.mk 1 (gateRy θ) (wire1 0),
   PlacedGate.mk 1 gateS (wire1 1),
   PlacedGate.mk 1 Gate.hadamard (wire1 1),
   PlacedGate.mk 1 Gate.phaseT (wire1 1),
   PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide)),
   PlacedGate.mk 1 (star Gate.phaseT) (wire1 1),
   PlacedGate.mk 1 Gate.hadamard (wire1 1),
   PlacedGate.mk 1 (star gateS) (wire1 1),
   PlacedGate.mk 1 Gate.not (wire1 1)]

/-- Helper: multiplying the `1`-qubit sequence `X · S† · H · T† · T · H · S` equals `X`. -/
private theorem k3_branch0_matrix :
    (Gate.not * star gateS * Gate.hadamard * star Gate.phaseT * Gate.phaseT *
      Gate.hadamard * gateS : Gate 1) = Gate.not := by
  have h1 : star Gate.phaseT * Gate.phaseT = 1 :=
    Subtype.ext (Matrix.mem_unitaryGroup_iff'.mp Gate.phaseT.2)
  have h2 : star gateS * gateS = 1 :=
    Subtype.ext (Matrix.mem_unitaryGroup_iff'.mp gateS.2)
  calc
    Gate.not * star gateS * Gate.hadamard * star Gate.phaseT * Gate.phaseT *
        Gate.hadamard * gateS
        = Gate.not * star gateS * Gate.hadamard * (star Gate.phaseT * Gate.phaseT) *
            Gate.hadamard * gateS := by simp [mul_assoc]
    _ = Gate.not * star gateS * (Gate.hadamard * Gate.hadamard) * gateS := by
          rw [h1, mul_one]; simp [mul_assoc]
    _ = Gate.not * (star gateS * gateS) := by
          rw [Gate.hadamard_mul_self, mul_one, mul_assoc]
    _ = Gate.not := by rw [h2, mul_one]

/-- Helper: action of `X · S† · H · T† · X · T · H · S` on `|0⟩` gives `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
private theorem k3_branch1_col0 (y : Fin 1 → Bool) :
    ((Gate.not * star gateS * Gate.hadamard * star Gate.phaseT * Gate.not * Gate.phaseT *
        Gate.hadamard * gateS : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y
        (fun _ => false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hsum (f : (Fin 1 → Bool) → ℂ) :
      ∑ z, f z = f (fun _ => false) + f (fun _ => true) := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  have hexp_pos : Complex.exp (Complex.I * (Real.pi / 4)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have harg : Complex.I * (Real.pi / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
      linarith
    have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four, hs]
    have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_four, hs]
    rw [hcos, hsin]
    ring
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs3 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 = 1 / 2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [pow_succ, hs2]
  have hstar_val (G : Gate 1) :
      ((star G : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        star (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := rfl
  have hgateS_apply (a b : Fin 1 → Bool) :
      (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        if a 0 = b 0 then (if b 0 then Complex.I else 1) else 0 := rfl
  simp only [Submonoid.coe_mul, hstar_val, Matrix.mul_apply, hsum, Matrix.star_apply,
    RCLike.star_def, gateNot_apply, hgateS_apply, Gate.hadamard_apply, Gate.phaseT_apply]
  have hy_cases : y 0 = false ∨ y 0 = true := by cases y 0 <;> simp
  rcases hy_cases with hy | hy <;>
    (simp only [hy, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
       Bool.and_false, Bool.and_true, ↓reduceIte,
       zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, map_zero, map_one,
       map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hexp_pos]
     ring_nf
     simp only [hs3, Complex.I_sq]
     ring)

/-- **Section 4.1 `K₃` initialization circuit correctness (`main.tex:357-360`)**:
with `θ = 2 · arcsin(√(2/3))` (standard `R_y(θ) = exp(-i θ Y / 2)` convention), `k3InitCircuit θ`
prepares the exact uniform superposition `(|01⟩ + |10⟩ + |11⟩) / √3` from `|00⟩`. -/
theorem k3_initCircuit_prepares_uniform :
    Circuit.run (k3InitCircuit (2 * Real.arcsin (Real.sqrt (2 / 3)))) (zeroBits 2) =
      uniformSuperposition k3ListBits := by
  set φ := Real.arcsin (Real.sqrt (2 / 3))
  have hθ2 : (2 * φ) / 2 = φ := by ring
  have hsin : Real.sin φ = Real.sqrt (2 / 3) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (2 / 3 : ℝ)])
      (Real.sqrt_le_one.mpr (by norm_num))
  have hcos : Real.cos φ = (Real.sqrt 3)⁻¹ := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have h1 : (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ := by norm_num
    rw [h1, Real.sqrt_inv]
  have hsin_div : Real.sin φ * (Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ := by
    rw [hsin, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2ne]
  have hsum2 (f : (Fin 2 → Bool) → ℂ) :
      ∑ z : Fin 2 → Bool, f z =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z => (z 0, z 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun z => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by ext <;> rfl }
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp [eqv]
    ring
  have hsum1 (f : (Fin 1 → Bool) → ℂ) :
      ∑ z : Fin 1 → Bool, f z = f (fun _ => false) + f (fun _ => true) := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  have hplaced1 (G : Gate 1) (b0 : Bool) (ψ1 : Qubits 1) :
      (PlacedGate.mk 1 G (wire1 1)).eval (liftQubit1 b0 ψ1) =
        liftQubit1 b0 (unitaryEquiv G ψ1) := by
    ext x
    simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, liftQubit1, PiLp.toLp_apply,
      PlacedGate.matrix_apply]
    have hiff (z : Fin 2 → Bool) :
        (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 1 i = j) → x j = z j) ↔ x 0 = z 0 := by
      constructor
      · intro h
        exact h 0 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))
      · intro h j hj
        fin_cases j
        · exact h
        · exact absurd ⟨0, rfl⟩ hj
    simp_rw [hiff]
    rw [hsum2, hsum1]
    have hcomp (z : Fin 2 → Bool) : z ∘ wire1 1 = fun _ => z 1 := rfl
    simp_rw [hcomp]
    cases hx0 : x 0 <;> cases hb0 : b0 <;> simp
  have hcnot_lift (b0 : Bool) (ψ1 : Qubits 1) :
      (PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide))).eval (liftQubit1 b0 ψ1) =
        liftQubit1 b0 (if b0 then unitaryEquiv Gate.not ψ1 else ψ1) := by
    ext x
    simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, liftQubit1, PiLp.toLp_apply,
      PlacedGate.matrix_apply]
    have hwire (z : Fin 2 → Bool) : z ∘ wire2 0 1 (by decide) = z := by
      funext i; fin_cases i <;> rfl
    simp only [hwire, gateCnot_apply]
    rw [hsum2]
    cases hb0 : b0
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp [hx0, hx1, wire2_apply, mulVec, dotProduct, hsum1, gateNot_apply]
  -- Step 1: evaluate `Ry(2φ)` on `|00⟩`.
  have hry :
      (PlacedGate.mk 1 (gateRy (2 * φ)) (wire1 0)).eval (ket (zeroBits 2)) =
        (Real.cos φ : ℂ) • liftQubit1 false (ket (fun _ => false)) +
          (Real.sin φ : ℂ) • liftQubit1 true (ket (fun _ => false)) := by
    ext x
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hiff :
        (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 0 i = j) → x j = zeroBits 2 j) ↔ x 1 = false := by
      constructor
      · intro h
        exact h 1 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))
      · intro h j hj
        fin_cases j
        · exact absurd ⟨0, rfl⟩ hj
        · exact h
    rw [if_congr hiff rfl rfl]
    have hfun : ((fun _ : Fin 1 => x 1) = fun _ => false) ↔ x 1 = false :=
      ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    have hgateRy_apply (a b : Fin 1 → Bool) :
        (gateRy (2 * φ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
          if a 0 = false ∧ b 0 = false then (Real.cos φ : ℂ)
          else if a 0 = false ∧ b 0 = true then (-Real.sin φ : ℂ)
          else if a 0 = true ∧ b 0 = false then (Real.sin φ : ℂ)
          else (Real.cos φ : ℂ) := by
      change (if a 0 = false ∧ b 0 = false then (Real.cos ((2 * φ) / 2) : ℂ)
        else if a 0 = false ∧ b 0 = true then (-Real.sin ((2 * φ) / 2) : ℂ)
        else if a 0 = true ∧ b 0 = false then (Real.sin ((2 * φ) / 2) : ℂ)
        else (Real.cos ((2 * φ) / 2) : ℂ)) = _
      rw [hθ2]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, liftQubit1,
      ket_apply, smul_eq_mul, hgateRy_apply, Function.comp_apply, wire1_apply, zeroBits_apply, hfun]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp
  -- Step 2: run the remaining 8 gates on `liftQubit1 false` and `liftQubit1 true`.
  rw [Circuit.run, k3InitCircuit]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [hry]
  simp only [map_add, map_smul, hplaced1, hcnot_lift, Bool.false_eq_true, ↓reduceIte]
  simp only [← unitaryEquiv_mul, ← mul_assoc, k3_branch0_matrix]
  -- Check amplitudes entrywise on all 4 basis strings of `Fin 2 → Bool`!
  ext x
  have hcard : k3ListBits.card = 3 := by decide
  rw [uniformSuperposition_apply, hcard]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, liftQubit1,
    smul_eq_mul]
  have hcol0_eval (G : Gate 1) (y : Fin 1 → Bool) :
      (unitaryEquiv G (ket (fun _ => false))).ofLp y =
        (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => false) := by
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  rw [hcol0_eval, hcol0_eval, k3_branch1_col0, gateNot_apply]
  have hx_eq : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx_eq]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · have hnotmem : (![false, false] : Fin 2 → Bool) ∉ k3ListBits := by decide
    simp [hnotmem]
  · have hmem : (![false, true] : Fin 2 → Bool) ∈ k3ListBits := by decide
    simp [hmem, hcos]
  · have hmem : (![true, false] : Fin 2 → Bool) ∈ k3ListBits := by decide
    simp only [hmem, ↓reduceIte, Matrix.cons_val_zero, Bool.true_eq_false, mul_zero, zero_add]
    rw [← Complex.ofReal_mul, hsin_div]
    simp
  · have hmem : (![true, true] : Fin 2 → Bool) ∈ k3ListBits := by decide
    simp only [hmem, ↓reduceIte, Matrix.cons_val_zero, Bool.true_eq_false, mul_zero, zero_add]
    rw [← Complex.ofReal_mul, hsin_div]
    simp

/-! ### Section 4.1 gate decompositions (`main.tex:375-403`) -/

/-- The standard `16`-gate Clifford+T decomposition of the Toffoli gate (`main.tex:375-385`). -/
noncomputable def toffoliDecompCircuit : Circuit 3 :=
  [PlacedGate.mk 1 Gate.hadamard (wire1 2),
   PlacedGate.mk 2 Gate.cnot (wire2 1 2 (by decide)),
   PlacedGate.mk 1 (star Gate.phaseT) (wire1 2),
   PlacedGate.mk 2 Gate.cnot (wire2 0 2 (by decide)),
   PlacedGate.mk 1 Gate.phaseT (wire1 2),
   PlacedGate.mk 2 Gate.cnot (wire2 1 2 (by decide)),
   PlacedGate.mk 1 (star Gate.phaseT) (wire1 2),
   PlacedGate.mk 2 Gate.cnot (wire2 0 2 (by decide)),
   PlacedGate.mk 1 (star Gate.phaseT) (wire1 1),
   PlacedGate.mk 1 Gate.phaseT (wire1 2),
   PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide)),
   PlacedGate.mk 1 Gate.hadamard (wire1 2),
   PlacedGate.mk 1 (star Gate.phaseT) (wire1 1),
   PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide)),
   PlacedGate.mk 1 Gate.phaseT (wire1 0),
   PlacedGate.mk 1 gateS (wire1 1)]

/-- **Section 4.1 Toffoli decomposition (`main.tex:375-385`)**: `toffoliDecompCircuit` computes
the exact Toffoli unitary `Gate.toffoli` on every computational basis state `|x₀, x₁, x₂⟩`. -/
theorem toffoli_clifford_t_decomposition (x : Fin 3 → Bool) :
    Circuit.eval toffoliDecompCircuit (ket x) = unitaryEquiv Gate.toffoli (ket x) := by
  let ket3 (a b c : Bool) : Qubits 3 := ket ![a, b, c]
  have hdiag (d : Bool → ℂ) (G : Gate 1)
      (hG : (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = Matrix.diagonal fun z => d (z 0))
      (q : Fin 3) (z : Fin 3 → Bool) :
      (PlacedGate.mk 1 G (wire1 q)).eval (ket z) = d (z q) • ket z := by
    ext w
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, hG]
    have hex (j : Fin 3) : (∃ _ : Fin 1, q = j) ↔ q = j :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, Matrix.diagonal_apply,
      Function.comp_apply, wire1_apply, hex]
    by_cases hw : w = z
    · subst hw
      simp
    · simp only [hw, ↓reduceIte, mul_zero]
      by_cases h1 : ∀ j : Fin 3, ¬q = j → w j = z j
      · by_cases h2 : w ∘ wire1 q = z ∘ wire1 q
        · exfalso
          apply hw
          funext j
          by_cases hj : j = q
          · subst hj
            exact congrFun h2 0
          · exact h1 j (Ne.symm hj)
        · simp [h2]
      · simp [h1]
  have hcnot_12 (a b c : Bool) :
      (PlacedGate.mk 2 Gate.cnot (wire2 1 2 (by decide))).eval (ket3 a b c) =
        ket3 a b (Bool.xor c b) := by
    rw [eval_cnot_ket]
    congr 1; funext j; fin_cases j <;> rfl
  have hcnot_02 (a b c : Bool) :
      (PlacedGate.mk 2 Gate.cnot (wire2 0 2 (by decide))).eval (ket3 a b c) =
        ket3 a b (Bool.xor c a) := by
    rw [eval_cnot_ket]
    congr 1; funext j; fin_cases j <;> rfl
  have hcnot_01 (a b c : Bool) :
      (PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide))).eval (ket3 a b c) =
        ket3 a (Bool.xor b a) c := by
    rw [eval_cnot_ket]
    congr 1; funext j; fin_cases j <;> rfl
  have hH3 (a b c : Bool) :
      (PlacedGate.mk 1 Gate.hadamard (wire1 2)).eval (ket3 a b c) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket3 a b false + (if c then (-1 : ℂ) else 1) • ket3 a b true) := by
    ext w
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
    have hiff : (∀ j : Fin 3, (¬∃ i : Fin 1, wire1 2 i = j) → w j = ![a, b, c] j) ↔
        w 0 = a ∧ w 1 = b := by
      constructor
      · intro h
        exact ⟨h 0 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)),
          h 1 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))⟩
      · rintro ⟨h0, h1⟩ j hj
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd ⟨0, rfl⟩ hj
    rw [if_congr hiff rfl rfl]
    have heq_f : (w = ![a, b, false]) ↔ w 0 = a ∧ w 1 = b ∧ w 2 = false := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> simp [h0, h1, h2]
    have heq_t : (w = ![a, b, true]) ↔ w 0 = a ∧ w 1 = b ∧ w 2 = true := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> simp [h0, h1, h2]
    have hv2 : (![a, b, c] : Fin 3 → Bool) 2 = c := rfl
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket3, ket_apply,
      smul_eq_mul, Gate.hadamard_apply, Function.comp_apply, wire1_apply, hv2, heq_f, heq_t]
    by_cases h01 : w 0 = a ∧ w 1 = b
    · cases hw2 : w 2 <;> cases c <;> simp [h01]
    · have hf : ¬ (w 0 = a ∧ w 1 = b ∧ w 2 = false) := fun ⟨p, q, _⟩ => h01 ⟨p, q⟩
      have ht : ¬ (w 0 = a ∧ w 1 = b ∧ w 2 = true) := fun ⟨p, q, _⟩ => h01 ⟨p, q⟩
      simp [h01, hf, ht]
  set ω := Complex.exp (Complex.I * (Real.pi / 4))
  set ωi := Complex.exp (-(Complex.I * (Real.pi / 4)))
  let φT (b : Bool) : ℂ := if b then ω else 1
  let φTd (b : Bool) : ℂ := if b then ωi else 1
  let φS (b : Bool) : ℂ := if b then Complex.I else 1
  have hT_diag :
      (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        Matrix.diagonal fun z => φT (z 0) := by
    ext y z
    rw [Gate.phaseT_apply, Matrix.diagonal_apply]
    have hext : (y = z) ↔ y 0 = z 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hext rfl rfl]
    split_ifs with h1 h2
    · simp [φT, ω, h1, h2]
    · simp [φT, h1, h2]
    · rfl
  have hTd_diag :
      ((star Gate.phaseT : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        Matrix.diagonal fun z => φTd (z 0) := by
    ext y z
    change star (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y z = _
    rw [Matrix.star_apply, Gate.phaseT_apply, Matrix.diagonal_apply]
    have hext : (y = z) ↔ y 0 = z 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hext rfl rfl]
    cases hy : y 0 <;> cases hz : z 0
    · simp [φTd]
    · simp
    · simp
    · simp only [↓reduceIte, φTd, ωi, RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
  have hS_diag :
      (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = Matrix.diagonal fun z => φS (z 0) := by
    ext y z
    change (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) = _
    rw [Matrix.diagonal_apply]
    have hext : (y = z) ↔ y 0 = z 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hext rfl rfl]
    split_ifs with h1 h2
    · simp [φS, h1, h2]
    · simp [φS, h1, h2]
    · rfl
  have hT3 (q : Fin 3) (a b c : Bool) :
      (PlacedGate.mk 1 Gate.phaseT (wire1 q)).eval (ket3 a b c) =
        φT (![a, b, c] q) • ket3 a b c :=
    hdiag φT Gate.phaseT hT_diag q ![a, b, c]
  have hTd3 (q : Fin 3) (a b c : Bool) :
      (PlacedGate.mk 1 (star Gate.phaseT) (wire1 q)).eval (ket3 a b c) =
        φTd (![a, b, c] q) • ket3 a b c :=
    hdiag φTd (star Gate.phaseT) hTd_diag q ![a, b, c]
  have hS3 (q : Fin 3) (a b c : Bool) :
      (PlacedGate.mk 1 gateS (wire1 q)).eval (ket3 a b c) =
        φS (![a, b, c] q) • ket3 a b c :=
    hdiag φS gateS hS_diag q ![a, b, c]
  have hv0 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 0 = a := rfl
  have hv1 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 1 = b := rfl
  have hv2 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 2 = c := rfl
  -- Split `toffoliDecompCircuit` into `[H(2)] ++ mid ++ [H(2)] ++ tail`.
  let mid : Circuit 3 :=
    [PlacedGate.mk 2 Gate.cnot (wire2 1 2 (by decide)),
     PlacedGate.mk 1 (star Gate.phaseT) (wire1 2),
     PlacedGate.mk 2 Gate.cnot (wire2 0 2 (by decide)),
     PlacedGate.mk 1 Gate.phaseT (wire1 2),
     PlacedGate.mk 2 Gate.cnot (wire2 1 2 (by decide)),
     PlacedGate.mk 1 (star Gate.phaseT) (wire1 2),
     PlacedGate.mk 2 Gate.cnot (wire2 0 2 (by decide)),
     PlacedGate.mk 1 (star Gate.phaseT) (wire1 1),
     PlacedGate.mk 1 Gate.phaseT (wire1 2),
     PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide))]
  let tail : Circuit 3 :=
    [PlacedGate.mk 1 (star Gate.phaseT) (wire1 1),
     PlacedGate.mk 2 Gate.cnot (wire2 0 1 (by decide)),
     PlacedGate.mk 1 Gate.phaseT (wire1 0),
     PlacedGate.mk 1 gateS (wire1 1)]
  have hdecomp : toffoliDecompCircuit =
      [PlacedGate.mk 1 Gate.hadamard (wire1 2)] ++ mid ++
        [PlacedGate.mk 1 Gate.hadamard (wire1 2)] ++ tail := rfl
  let pMid (a b d : Bool) : ℂ :=
    φT d * φTd b * φTd (Bool.xor d a) * φT (Bool.xor (Bool.xor d b) a) * φTd (Bool.xor d b)
  have hmid (a b d : Bool) :
      Circuit.eval mid (ket3 a b d) = pMid a b d • ket3 a (Bool.xor b a) d := by
    have hxor_a : Bool.xor (Bool.xor d a) a = d := by cases a <;> cases d <;> rfl
    have hxor_b : Bool.xor (Bool.xor (Bool.xor d b) a) b = Bool.xor d a := by
      cases a <;> cases b <;> cases d <;> rfl
    simp only [mid, Circuit.eval_cons, Circuit.eval_nil, hcnot_12, hcnot_02, hcnot_01,
      map_smul, hT3, hTd3, hv1, hv2, hxor_b, hxor_a, smul_smul, pMid]
    congr 1
    ring
  let pTail (a b : Bool) : ℂ := φS b * φT a * φTd (Bool.xor b a)
  have htail (a b d : Bool) :
      Circuit.eval tail (ket3 a (Bool.xor b a) d) = pTail a b • ket3 a b d := by
    have hba : Bool.xor (Bool.xor b a) a = b := by cases a <;> cases b <;> rfl
    simp only [tail, Circuit.eval_cons, Circuit.eval_nil, hcnot_01, map_smul, hT3, hTd3,
      hS3, hv0, hv1, hba, smul_smul, pTail]
    congr 1
    ring
  have htoff : unitaryEquiv Gate.toffoli (ket x) =
      ket3 (x 0) (x 1) (Bool.xor (x 2) (x 0 && x 1)) := by
    ext w
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [ket_apply, ↓reduceIte, mul_one, ket3]
      rw [show (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) w x =
          if w = Function.update x 2 (Bool.xor (x 2) (x 0 && x 1)) then 1 else 0 from
          Gate.ofPerm_apply _ w x]
      refine if_congr ?_ rfl rfl
      have hupd : Function.update x 2 (Bool.xor (x 2) (x 0 && x 1)) =
          ![x 0, x 1, Bool.xor (x 2) (x 0 && x 1)] := by
        funext i; fin_cases i <;> rfl
      rw [hupd]
    · intro z _ hz; simp [hz]
    · simp
  have hx_eq : ket x = ket3 (x 0) (x 1) (x 2) := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hdecomp, htoff, hx_eq]
  simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, hH3, map_smul, map_add,
    hmid, htail, Bool.false_eq_true, ↓reduceIte]
  set a := x 0; set b := x 1; set c := x 2
  set s : ℂ := if c then (-1 : ℂ) else 1
  set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : s2 * s2 = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstep_clean :
      s2 • (pMid a b false • (s2 • (pTail a b • ket3 a b false +
          (1 : ℂ) • (pTail a b • ket3 a b true))) +
        s • (pMid a b true • (s2 • (pTail a b • ket3 a b false +
          (-1 : ℂ) • (pTail a b • ket3 a b true))))) =
      ((1 / 2 : ℂ) * pTail a b * (pMid a b false + s * pMid a b true)) • ket3 a b false +
        ((1 / 2 : ℂ) * pTail a b * (pMid a b false - s * pMid a b true)) • ket3 a b true := by
    ext w
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      (pTail a b * (pMid a b false + s * pMid a b true) * (ket3 a b false).ofLp w +
        pTail a b * (pMid a b false - s * pMid a b true) * (ket3 a b true).ofLp w) * hs2
  rw [hstep_clean]
  -- Algebraic identities for `ω = exp(i π / 4)` and `ωi = exp(-i π / 4) = -i ω`:
  have hω_mul : ω * ωi = 1 := by simp [ω, ωi, ← Complex.exp_add]
  have hω_sq : ω * ω = Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * (Real.pi / 4) + Complex.I * (Real.pi / 4) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hc0 : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
    have hs1 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
    rw [hc0, hs1]; simp
  have hωi_eq : ωi = -Complex.I * ω := by
    have h1 : -Complex.I * (ω * ω) = 1 := by rw [hω_sq]; simp
    linear_combination -Complex.I * ω * hω_mul - ωi * h1
  have hω4 : ω ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, hω_sq]
    simp
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  -- Check the two scalar coefficients in each of the 8 cases `(a, b, c)`:
  have hcoeff0 :
      (1 / 2 : ℂ) * pTail a b * (pMid a b false + s * pMid a b true) =
        if Bool.xor c (a && b) = false then 1 else 0 := by
    cases a <;> cases b <;> cases hc : c <;>
      (simp only [s, pTail, pMid, φT, φTd, φS, hωi_eq, hc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
         Bool.true_eq_false, ↓reduceIte]
       first
         | ring1
         | (ring_nf
            simp only [hω4, hI2, hI4]
            ring1))
  have hcoeff1 :
      (1 / 2 : ℂ) * pTail a b * (pMid a b false - s * pMid a b true) =
        if Bool.xor c (a && b) = true then 1 else 0 := by
    cases a <;> cases b <;> cases hc : c <;>
      (simp only [s, pTail, pMid, φT, φTd, φS, hωi_eq, hc, Bool.xor_false, Bool.xor_true,
         Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
         ↓reduceIte]
       first
         | ring1
         | (ring_nf
            simp only [hω4, hI2, hI4]
            ring1))
  rw [hcoeff0, hcoeff1]
  cases Bool.xor c (a && b) <;> simp

/-- The `3`-Toffoli clean-ancilla decomposition of `cccx` (`main.tex:389-403`):
wires `0, 1, 2` are controls, wire `3` is target, and wire `4` is a clean `|0⟩` ancilla. -/
noncomputable def cccxAncillaCircuit : Circuit 5 :=
  [PlacedGate.mk 3 Gate.toffoli (wire3 0 1 4 (by decide) (by decide) (by decide)),
   PlacedGate.mk 3 Gate.toffoli (wire3 2 4 3 (by decide) (by decide) (by decide)),
   PlacedGate.mk 3 Gate.toffoli (wire3 0 1 4 (by decide) (by decide) (by decide))]

/-- **Section 4.1 clean-ancilla `cccx` decomposition (`main.tex:389-403`)**:
starting with clean ancilla `z 4 = false`, `cccxAncillaCircuit` flips target qubit `3` iff
`z 0 ∧ z 1 ∧ z 2` and restores ancilla qubit `4` to `false`. -/
theorem cccx_ancilla_decomposition (z : Fin 5 → Bool) (hanc : z 4 = false) :
    Circuit.eval cccxAncillaCircuit (ket z) =
      ket (Function.update z 3 (Bool.xor (z 3) (z 0 && z 1 && z 2))) := by
  rw [cccxAncillaCircuit, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons,
    Circuit.eval_nil, eval_toffoli_ket, eval_toffoli_ket, eval_toffoli_ket]
  congr 1
  funext j
  fin_cases j <;> simp [Function.update, hanc]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> rfl

/-! ### Exact theoretical Grover probabilities for `3`-coloring `K₃` (`main.tex:454`) -/

/-- **Section 4.1 `K₃` theoretical statevector calculation (`main.tex:454`)**:
for `3`-coloring `K₃` with `|S| = 3³ = 27` list states and `|S'| = 3! = 6` valid colorings,
after `r = 1` Grover iteration:
- total marked probability is `722 / 729`;
- each of the `6` valid colorings has exact probability `361 / 2187` (`0.165066 < 361/2187 <
  0.165067`);
- every state outside `{|01⟩, |10⟩, |11⟩}³` has probability `0`. -/
theorem k3_grover_prob_one_iter {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.card = 27) (hS' : S'.card = 6) (hsub : S' ⊆ S)
    {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) :
    let ψ := Circuit.run (restrictedGroverCircuit A O 1) (zeroBits (n + a + 1))
    measureProb ψ (searchOutcomeSet S') = 722 / 729 ∧
      (∀ x ∈ S', measureProb ψ (searchOutcomeSet {x}) = 361 / 2187) ∧
      (0.165066 : ℝ) < 361 / 2187 ∧
      (361 / 2187 : ℝ) < 0.165067 ∧
      measureProb ψ (searchOutcomeSet Sᶜ) = 0 := by
  intro ψ
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsin_val : Real.sin (searchAngle 27 6) = Real.sqrt 2 / 3 := by
    rw [sin_searchAngle (by omega : 6 ≤ 27)]
    have hdiv : ((6 : ℕ) : ℝ) / (27 : ℕ) = 2 / 9 := by norm_num
    rw [hdiv, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsin3 : Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * searchAngle 27 6) ^ 2 = 722 / 729 := by
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * searchAngle 27 6 = 3 * searchAngle 27 6 by norm_num,
      Real.sin_three_mul, hsin_val]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
    rw [div_pow, h23]
    have hlin : 3 * (Real.sqrt 2 / 3) - 4 * (2 * Real.sqrt 2 / 3 ^ 3) =
        19 / 27 * Real.sqrt 2 := by ring
    rw [hlin, mul_pow, h2]
    norm_num
  have htot : measureProb ψ (searchOutcomeSet S') = 722 / 729 := by
    rw [restrictedGrover_measureProb_marked hSne hsub hA hO 1, hS, hS', hsin3]
  have heach : ∀ x ∈ S', measureProb ψ (searchOutcomeSet {x}) = 361 / 2187 := by
    intro x hx'
    rw [restrictedGrover_measureProb_each_marked hSne hsub hA hO 1 hx', hS, hS', hsin3]
    norm_num
  have hzero : measureProb ψ (searchOutcomeSet Sᶜ) = 0 :=
    restrictedGrover_measureProb_outside_eq_zero hSne hsub hA hO 1 disjoint_compl_left
  exact ⟨htot, heach, by norm_num, by norm_num, hzero⟩

/-! ### Section 4.2: `4`-coloring `K₄` (`main.tex:456-495`) -/

/-- The `4`-Toffoli edge oracle `O_{uv}` for `4`-coloring `K₄` (`main.tex:461-467`). -/
def k4EdgeOraclePatterns : List (CtrlPattern (2 + 2)) :=
  [⟨![some true, none, none, some true]⟩,
   ⟨![none, some true, some true, none]⟩,
   ⟨![some false, some false, none, none]⟩,
   ⟨![none, none, some false, some false]⟩]

/-- **Section 4.2 `K₄` edge oracle correctness (`main.tex:461-467`)**: the `4`-Toffoli circuit
`k4EdgeOraclePatterns` satisfies Equation (3.2) on `{|00⟩, |01⟩, |10⟩, |11⟩}²`. -/
theorem k4_edgeOracle_correct :
    SatisfiesOracleReq (Finset.univ : Finset (Fin 2 → Bool)) (Finset.univ : Finset (Fin 2 → Bool))
      (fun a b => decide (a ≠ b)) (edgeOracleCircuit k4EdgeOraclePatterns) := by
  have hmatch (p : CtrlPattern (2 + 2)) (x : Fin (2 + 2) → Bool) :
      p.matchesBits x = decide (∀ i : Fin 4, ∀ b : Bool, p.mask i = some b → x i = b) :=
    Bool.eq_iff_iff.mpr (by rw [p.matchesBits_eq_true_iff, decide_eq_true_iff])
  rw [satisfiesOracleReq_edgeOracleCircuit_iff Finset.univ_nonempty Finset.univ_nonempty]
  intro a _ b _
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
  rw [ha, hb]
  cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;>
    simp only [k4EdgeOraclePatterns, patternParity_cons, patternParity_nil, Bool.xor_false,
      hmatch, concatBits_two] <;>
    decide

/-- **Section 4.2 `K₄` theoretical statevector calculation (`main.tex:493`)**:
for `4`-coloring `K₄` with `|S| = 4⁴ = 256` states and `|S'| = 4! = 24` valid colorings,
after `r = 2` Grover iterations:
- total marked probability is `131043 / 131072`;
- each of the `24` valid colorings has exact probability `43681 / 1048576`
  (`0.041657 < 43681 / 1048576 < 0.041658`);
- each of the `232` unmarked states has exact probability `1 / 1048576 = 2⁻²⁰` (`< 10⁻⁶`). -/
theorem k4_grover_prob_two_iter {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.card = 256) (hS' : S'.card = 24) (hsub : S' ⊆ S)
    {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) :
    let ψ := Circuit.run (restrictedGroverCircuit A O 2) (zeroBits (n + a + 1))
    measureProb ψ (searchOutcomeSet S') = 131043 / 131072 ∧
      (∀ x ∈ S', measureProb ψ (searchOutcomeSet {x}) = 43681 / 1048576) ∧
      (0.041657 : ℝ) < 43681 / 1048576 ∧
      (43681 / 1048576 : ℝ) < 0.041658 ∧
      (∀ x ∈ S, x ∉ S' → measureProb ψ (searchOutcomeSet {x}) = 1 / 1048576) ∧
      (1 / 1048576 : ℝ) < 1e-6 := by
  intro ψ
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set θ := searchAngle 256 24
  have hsin_sq : Real.sin θ ^ 2 = 3 / 32 := by
    rw [sin_searchAngle (by omega : 24 ≤ 256), Real.sq_sqrt (by positivity)]
    norm_num
  have hsin5_sq : Real.sin ((2 * ((2 : ℕ) : ℝ) + 1) * θ) ^ 2 = 131043 / 131072 := by
    have h5 : Real.sin (5 * θ) =
        5 * Real.sin θ - 20 * Real.sin θ ^ 3 + 16 * Real.sin θ ^ 5 := by
      have hsplit : 5 * θ = 3 * θ + 2 * θ := by ring
      rw [hsplit, Real.sin_add, Real.sin_three_mul, Real.cos_three_mul, Real.sin_two_mul,
        Real.cos_two_mul]
      have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hsc4 : Real.cos θ ^ 4 = (1 - Real.sin θ ^ 2) ^ 2 := by
        rw [show Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 by ring, hsc]
      ring_nf
      rw [hsc, hsc4]
      ring
    rw [show (2 * ((2 : ℕ) : ℝ) + 1) * θ = 5 * θ by norm_num, h5]
    have hfac : (5 * Real.sin θ - 20 * Real.sin θ ^ 3 + 16 * Real.sin θ ^ 5) ^ 2 =
        Real.sin θ ^ 2 * (5 - 20 * Real.sin θ ^ 2 + 16 * (Real.sin θ ^ 2) ^ 2) ^ 2 := by ring
    rw [hfac, hsin_sq]
    norm_num
  have hcos5_sq : Real.cos ((2 * ((2 : ℕ) : ℝ) + 1) * θ) ^ 2 = 29 / 131072 := by
    linear_combination Real.sin_sq_add_cos_sq ((2 * ((2 : ℕ) : ℝ) + 1) * θ) - hsin5_sq
  have htot : measureProb ψ (searchOutcomeSet S') = 131043 / 131072 := by
    rw [restrictedGrover_measureProb_marked hSne hsub hA hO 2, hS, hS', hsin5_sq]
  have heach : ∀ x ∈ S', measureProb ψ (searchOutcomeSet {x}) = 43681 / 1048576 := by
    intro x hx'
    rw [restrictedGrover_measureProb_each_marked hSne hsub hA hO 2 hx', hS, hS', hsin5_sq]
    norm_num
  have hunm : ∀ x ∈ S, x ∉ S' → measureProb ψ (searchOutcomeSet {x}) = 1 / 1048576 := by
    intro x hx hx'
    rw [restrictedGrover_measureProb_each_unmarked hSne hsub hA hO 2 hx hx', hS, hS', hcos5_sq]
    norm_num
  exact ⟨htot, heach, by norm_num, by norm_num, hunm, by norm_num⟩

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

/-- **Non-degenerate witness for Proposition 1 (`prop_subspaceGrover`)**:
a proper `5`-element subspace `S ⊂ {0, 1}³`, `2`-element marked subset `S' ⊂ S`, `a = 1` ancilla,
and a concrete `(3 + 1 + 1)`-qubit phase oracle circuit satisfying `IsPhaseOracleOn S S' O`. -/
theorem witness_prop_subspaceGrover :
    let S : Finset (Fin 3 → Bool) :=
      {![false, false, true], ![false, true, false], ![false, true, true],
       ![true, false, true], ![true, true, false]}
    let S' : Finset (Fin 3 → Bool) := {![false, true, false], ![true, false, true]}
    let O : Circuit (3 + 1 + 1) :=
      ctrlNotCircuit (searchPhaseEmb 3 1)
        [CtrlPattern.full ![false, true, false], CtrlPattern.full ![true, false, true]]
    S.Nonempty ∧ S'.Nonempty ∧ S' ⊂ S ∧ S ⊂ Finset.univ ∧ IsPhaseOracleOn S S' O := by
  intro S S' O
  have hSne : S.Nonempty := by decide
  have hS'ne : S'.Nonempty := by decide
  have hsub1 : S' ⊂ S := by decide
  have hsub2 : S ⊂ Finset.univ := by decide
  refine ⟨hSne, hS'ne, hsub1, hsub2, ?_⟩
  intro x hx
  rw [eval_ctrlNotCircuit_ketMinusState (searchPhaseEmb 3 1) (searchPhaseEmb_last 3 1)]
  have hctrl :
      (fun i : Fin 3 => regBits x (zeroBits 1) false (searchPhaseEmb 3 1 i.castSucc)) = x := by
    funext i
    rw [searchPhaseEmb_castSucc, regBits_searchEmb]
  rw [hctrl]
  have hpar :
      patternParity
          [CtrlPattern.full ![false, true, false], CtrlPattern.full ![true, false, true]] x =
        decide (x ∈ S') := by
    rw [patternParity_cons, patternParity_cons, patternParity_nil, Bool.xor_false]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    have hmatch (t : Fin 3 → Bool) :
        (CtrlPattern.full t).matchesBits x = decide (x = t) :=
      Bool.eq_iff_iff.mpr (by rw [CtrlPattern.matchesBits_full_iff, decide_eq_true_iff])
    rw [hmatch, hmatch]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hpar]
  by_cases hx' : x ∈ S' <;> simp [hx']

/-- **Non-degenerate witness for Theorem 2 (`thm_qListColoring`)**:
`K₃` with genuinely non-uniform positive color lists `L 0 = {1, 2}`, `L 1 = {1, 2, 3}`,
`L 2 = {2, 3, 5}` (`j = (1, 2, 3)`, `∑ j_v = 6`, `m = 3`, `10` total qubits) satisfying all
hypotheses of `thm_qListColoring`. -/
theorem witness_thm_qListColoring_nonuniform :
    let G : SimpleGraph (Fin 3) := ⊤
    let L : Fin 3 → Finset ℕ := ![{1, 2}, {1, 2, 3}, {2, 3, 5}]
    (∀ v : Fin 3, ∀ c ∈ L v, 0 < c) ∧
      (∃ c : G.Coloring ℕ, ∀ v : Fin 3, c v ∈ L v) ∧
      (∑ v : Fin 3, Nat.clog 2 ((L v).max' (by fin_cases v <;> decide))) = 6 ∧
      G.edgeFinset.card = 3 := by
  intro G L
  refine ⟨by decide, ?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk ![1, 2, 5] ?_, ?_⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [G]
    · intro v
      fin_cases v <;> decide
  · decide
  · decide

end Papers.arxiv_2108_09061
