module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Evaluating NISQ Devices
   with Quadratic Nonresidues", arXiv:2110.09483, https://arxiv.org/abs/2110.09483. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2110_09483.NumberTheory
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Grover Inversion About the Mean and Complex QNR Amplification (Sections 3 and 4)

This module formalizes Grover's complex inversion about the mean (Section 3.1), exact amplitude
amplification of quadratic nonresidues via complex phase rotation (Section 4), and the worked
example `p = 41, N = 64` (Section 4.1) from Thomas G. Draper, *Evaluating NISQ Devices with
Quadratic Nonresidues* (`arXiv:2110.09483`).

All quantum states, gates, circuits, and measurement distributions are formulated on the canonical
`Cslib.Quantum` carriers (`Qubits n`, `Gate k`, `PlacedGate n`, `Circuit n`, `ket`, `measure`,
`measureProb`), `Cslib.BitString.equivFin`, and `Cslib.Probability.PMF.uniformOfFinset`.

## Main definitions

* `diagPhaseGate`, `fullPlacedGate`: diagonal unitary gates and full-width gate placement.
* `hadamardLayer`: the `n`-qubit Hadamard transform `H^{⊗ n}` via `Cslib.Quantum.hadamardCodes`.
* `zeroPhaseFlipGate`, `groverDiffusion`: the Grover zero-state phase flip and full diffusion
  circuit `H^{⊗ n} · G_0 · H^{⊗ n}`.
* `amplitudeMean`: the complex amplitude mean `ᾱ = 2^{-n} ∑_x α_x` (`main.tex:444`).
* `qnrIndicator`: the Jacobi-symbol indicator `f(x) = [(x / p) = -1 and 0 ≤ x < p]`
  (`main.tex:600-604`).
* `qnrRotationAngle`: `θ = arccos(1 - 2^n / (p - 1))` (Eq. `\ref{theta}`, `main.tex:545`).
* `qnrAmplifyCircuit`: the single-iteration complex-phase Grover circuit for QNRs.

## Main results

* `eval_hadamardLayer_apply`: exact action of `H^{⊗ n}` on arbitrary complex states
  (`main.tex:452`).
* `eval_groverDiffusion_neg_apply`: complex 2D inversion about the mean `α_x ↦ 2 ᾱ - α_x`
  (`main.tex:448-472`).
* `qnrPhaseGate_eq_mul`: two-step `-2θ` / `+θ` factorization (Algorithm 1 Steps 4–5).
* `qnrRotatedState_mean`, `qnrAmplify_prob_apply`, `qnrAmplify_measure_eq_uniform`: exact
  amplification to probability `2 / (p - 1)` on every QNR and `0` elsewhere (`main.tex:536-570`).
* `example41_cos_theta`, `example41_sin_theta`, `example41_rotated_amplitude_even`,
  `example41_rotated_amplitude_odd`, `example41_mean`, `example41_final_prob`: Section 4.1
  (`p = 41, N = 64`).
-/

public section

namespace Papers.arxiv_2110_09483

open Cslib.Quantum Cslib.BitString Finset

/-! ### Diagonal Unitary Gate Constructor and Helpers -/

/-- Build an `n`-qubit diagonal unitary gate from unit-modulus complex phases `φ`. -/
noncomputable def diagPhaseGate {n : ℕ} (φ : (Fin n → Bool) → ℂ)
    (hφ : ∀ x, ‖φ x‖ = 1) : Gate n :=
  ⟨Matrix.diagonal φ, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Complex.star_def]
        rw [Complex.conj_mul']
        norm_cast
        rw [hφ y, one_pow]
      · simp [hyx]
    · intro b _ hby
      simp [hby]
    · intro hy
      exact absurd (Finset.mem_univ y) hy⟩

/-- Matrix entry of `diagPhaseGate`. -/
theorem diagPhaseGate_apply {n : ℕ} (φ : (Fin n → Bool) → ℂ) (hφ : ∀ x, ‖φ x‖ = 1)
    (y x : Fin n → Bool) :
    (diagPhaseGate φ hφ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then φ x else 0 := by
  change Matrix.diagonal φ y x = _
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Placing a full-width `Gate n` on all `n` wires via the identity embedding. -/
noncomputable def fullPlacedGate {n : ℕ} (U : Gate n) : PlacedGate n :=
  ⟨n, U, Function.Embedding.refl _⟩

/-- Matrix of `fullPlacedGate U` equals `U`. -/
theorem fullPlacedGate_matrix {n : ℕ} (U : Gate n) :
    (fullPlacedGate U).matrix = U := by
  ext y x
  rw [PlacedGate.matrix_apply]
  have hvac : ∀ j : Fin n, (¬ ∃ i : Fin n, (Function.Embedding.refl (Fin n)) i = j) → y j = x j :=
    fun j h ↦ absurd ⟨j, rfl⟩ h
  change (if ∀ j : Fin n, (¬ ∃ i : Fin n, (Function.Embedding.refl (Fin n)) i = j) → y j = x j
    then (U : Matrix _ _ ℂ) (y ∘ Function.Embedding.refl _) (x ∘ Function.Embedding.refl _)
    else 0) = (U : Matrix _ _ ℂ) y x
  split_ifs
  rfl

/-- Evaluating `fullPlacedGate (diagPhaseGate φ hφ)` multiplies each amplitude by `φ x`. -/
theorem eval_fullPlacedGate_diagPhaseGate {n : ℕ} (φ : (Fin n → Bool) → ℂ)
    (hφ : ∀ x, ‖φ x‖ = 1) (ψ : Qubits n) (y : Fin n → Bool) :
    ((fullPlacedGate (diagPhaseGate φ hφ)).eval ψ).ofLp y = φ y * ψ.ofLp y := by
  change (unitaryEquiv (fullPlacedGate (diagPhaseGate φ hφ)).matrix ψ).ofLp y = _
  rw [fullPlacedGate_matrix, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · simp [diagPhaseGate_apply]
  · intro x _ hxy
    simp [diagPhaseGate_apply, Ne.symm hxy]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Evaluating `fullPlacedGate (diagPhaseGate φ hφ)` on a computational basis state `ket x`. -/
theorem eval_fullPlacedGate_diagPhaseGate_ket {n : ℕ} (φ : (Fin n → Bool) → ℂ)
    (hφ : ∀ x, ‖φ x‖ = 1) (x : Fin n → Bool) :
    (fullPlacedGate (diagPhaseGate φ hφ)).eval (ket x) = φ x • ket x := by
  ext y
  rw [eval_fullPlacedGate_diagPhaseGate, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Evaluating any placed diagonal phase gate on a computational basis state `ket x`. -/
theorem eval_placed_diagPhaseGate_ket {k n : ℕ} (φ : (Fin k → Bool) → ℂ)
    (hφ : ∀ u, ‖φ u‖ = 1) (e : Fin k ↪ Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk k (diagPhaseGate φ hφ) e).eval (ket x) = φ (x ∘ e) • ket x := by
  ext w
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, diagPhaseGate_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hwx : w = x
  · subst hwx
    simp
  · simp only [hwx, ↓reduceIte, mul_zero]
    split_ifs with h1 h2
    · exfalso
      apply hwx
      funext j
      by_cases hj : ∃ i : Fin k, e i = j
      · rcases hj with ⟨i, rfl⟩
        exact congrFun h2 i
      · exact h1 j hj
    · rfl
    · rfl

/-- Evaluating `fullPlacedGate (Gate.ofPerm σ)` on a computational basis state `ket x`. -/
theorem eval_fullPlacedGate_ofPerm_ket {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (x : Fin n → Bool) :
    (fullPlacedGate (Gate.ofPerm σ)).eval (ket x) = ket (σ x) := by
  change (PlacedGate.mk n (Gate.ofPerm σ) (Function.Embedding.refl _)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  exact splitEquiv_symm_apply_wire (Function.Embedding.refl (Fin n)) _ _ j

/-- `exp(I * θ)` has unit norm for real `θ`. -/
theorem norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-! ### Section 3.1: Hadamard Transform and Complex Inversion About the Mean -/

/-- Bitwise inner product `x · y` (`main.tex:452`) as the number of coordinates where both `x` and
`y` are `true`. -/
def bitInnerProd {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i && y i).card

/-- The `n`-qubit Hadamard transform `H^{⊗ n}` built directly from `Cslib.Quantum.hadamardCodes`. -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  Circuit.ofCodes n (hadamardCodes 0 n)

/-- Partial Hadamard layer on the first `k ≤ n` wires acting on an arbitrary computational basis
state `ket x`. -/
private theorem eval_hadamardCodes_prefix_ket {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool),
      Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 k)) (ket x) =
        ∑ r : Fin k → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
            (-1 : ℂ) ^ ((Finset.univ.filter fun i : Fin k ↦
              x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ && r i).card)) •
          ket (glue (blockEmb 0 (by omega)) r x) := by
  intro k
  induction k with
  | zero =>
    intro hk x
    have hg (r : Fin 0 → Bool) : glue (blockEmb 0 (by omega)) r x = x := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h ↦ by omega
    simp [hadamardCodes, hg]
  | succ k ih =>
    intro hk x
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hlt : k < n := hk
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range k).map (fun j ↦ ((true, 0 + j, []) : GateCode)) = hadamardCodes 0 k
      from rfl, ih hk' x]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? n (true, k, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨hlt, rfl⟩)
    have hC : Circuit.ofCodes n [(true, 0 + k, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil]
    simp_rw [GateCode.eval_toPlacedGate_hadamard_ket hg hlt]
    have hbit (r : Fin k → Bool) :
        glue (blockEmb 0 (by omega)) r x ⟨k, hlt⟩ = x ⟨k, hlt⟩ := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
    have hupd (r : Fin k → Bool) (c : Bool) :
        Function.update (glue (blockEmb 0 (by omega)) r x) ⟨k, hlt⟩ c =
          glue (blockEmb 0 (by omega)) (Fin.snoc r c) x := by
      funext i
      by_cases hi : (i : ℕ) = k
      · rw [show i = ⟨k, hlt⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + k
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - 0, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i - 0, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    simp only [hbit, hupd, smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hcard :
        (Finset.univ.filter fun i : Fin (k + 1) ↦
          x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ && (Fin.snocEquiv fun _ ↦ Bool) (c, r) i).card =
        (Finset.univ.filter fun i : Fin k ↦
          x ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩ && r i).card +
        if x ⟨k, hlt⟩ && c then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter]
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) ↦
        if x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ && (Fin.snocEquiv fun _ ↦ Bool) (c, r) i then
          (1 : ℕ)
        else 0)]
      simp [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hcard, pow_add, pow_succ]
    cases hx : x ⟨k, hlt⟩ <;> cases c <;> simp <;> ring

/-- Exact action of `H^{⊗ n}` on a computational basis state `ket x`. -/
theorem eval_hadamardLayer_ket (n : ℕ) (x : Fin n → Bool) :
    (hadamardLayer n).eval (ket x) =
      ∑ y : Fin n → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ (bitInnerProd x y)) • ket y := by
  have h := eval_hadamardCodes_prefix_ket n le_rfl x
  change Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 n)) (ket x) = _
  rw [h]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hglue : glue (blockEmb 0 (by omega)) y x = y := by
    funext i
    rw [glue_blockEmb_apply, dite_eq_left ⟨Nat.zero_le _, by simp⟩]
    simp
  rw [hglue]
  rfl

/-- Section 3.1, Step 2 (`main.tex:451-453`): exact action of `H^{⊗ n}` on an arbitrary complex
quantum state `ψ : Qubits n`. -/
theorem eval_hadamardLayer_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardLayer n).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ x : Fin n → Bool, (-1 : ℂ) ^ (bitInnerProd x y) * ψ.ofLp x := by
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum]
  simp_rw [map_smul, eval_hadamardLayer_ket]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Helper: `((-1 : ℂ) ^ (bitInnerProd x y)) = ∏ i, if x i && y i then -1 else 1`. -/
private theorem neg_one_pow_bitInnerProd {n : ℕ} (x y : Fin n → Bool) :
    (-1 : ℂ) ^ (bitInnerProd x y) = ∏ i : Fin n, if x i && y i then (-1 : ℂ) else 1 := by
  unfold bitInnerProd
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Walsh–Hadamard orthogonality: `∑_y (-1)^(x·y + y·z) = 2^n` if `x = z` and `0` otherwise. -/
theorem sum_neg_one_bitInnerProd {n : ℕ} (x z : Fin n → Bool) :
    ∑ y : Fin n → Bool, (-1 : ℂ) ^ (bitInnerProd x y) * (-1 : ℂ) ^ (bitInnerProd y z) =
      if x = z then (2 : ℂ) ^ n else 0 := by
  have hterm : ∀ y : Fin n → Bool,
      (-1 : ℂ) ^ (bitInnerProd x y) * (-1 : ℂ) ^ (bitInnerProd y z) =
        ∏ i : Fin n, (if y i then (if x i = z i then (1 : ℂ) else -1) else 1) := by
    intro y
    rw [neg_one_pow_bitInnerProd, neg_one_pow_bitInnerProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> cases z i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun i (b : Bool) ↦ if b = true then (if x i = z i then (1 : ℂ) else -1) else (1 : ℂ))]
  have hcoord : ∀ i : Fin n,
      (∑ b : Bool, if b = true then (if x i = z i then (1 : ℂ) else -1) else (1 : ℂ)) =
        if x i = z i then (2 : ℂ) else 0 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases h : x i = z i
    · simp only [h, ↓reduceIte]; norm_num
    · simp [h]
  simp_rw [hcoord]
  by_cases hxz : x = z
  · subst hxz
    simp
  · simp only [hxz, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, x i ≠ z i := Function.ne_iff.1 hxz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹`. -/
theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rw [inv_pow]

/-- `H^{⊗ n}` is an involution on `Qubits n`. -/
theorem eval_hadamardLayer_self {n : ℕ} (ψ : Qubits n) :
    (hadamardLayer n).eval ((hadamardLayer n).eval ψ) = ψ := by
  ext z
  rw [eval_hadamardLayer_apply]
  simp_rw [eval_hadamardLayer_apply]
  calc
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ y : Fin n → Bool, (-1 : ℂ) ^ bitInnerProd y z *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            ∑ x : Fin n → Bool, (-1 : ℂ) ^ bitInnerProd x y * ψ.ofLp x)
      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
          ∑ x : Fin n → Bool,
            (∑ y : Fin n → Bool,
              (-1 : ℂ) ^ bitInnerProd x y * (-1 : ℂ) ^ bitInnerProd y z) * ψ.ofLp x := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hswap :
            (∑ y : Fin n → Bool,
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                ((-1 : ℂ) ^ bitInnerProd y z *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                    ∑ x : Fin n → Bool, (-1 : ℂ) ^ bitInnerProd x y * ψ.ofLp x))) =
            ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
                (((-1 : ℂ) ^ bitInnerProd x y * (-1 : ℂ) ^ bitInnerProd y z) * ψ.ofLp x) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ((2 : ℂ) ^ n)⁻¹ *
          ∑ x : Fin n → Bool, (if x = z then (2 : ℂ) ^ n else 0) * ψ.ofLp x := by
        rw [inv_sqrt_two_pow_mul_self]
        simp_rw [sum_neg_one_bitInnerProd]
    _ = ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n * ψ.ofLp z) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = ψ.ofLp z := by
        have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
        field_simp [h2]

/-- The complex amplitude mean `ᾱ = 2^{-n} ∑_x α_x` (`main.tex:444`). -/
noncomputable def amplitudeMean {n : ℕ} (ψ : Qubits n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ψ.ofLp x

/-- The `n`-qubit Grover zero-state phase flip gate `|0⟩ ↦ -|0⟩` and `|x⟩ ↦ |x⟩` for `x ≠ 0`
(`main.tex:454, 959`). -/
noncomputable def zeroPhaseFlipGate (n : ℕ) : Gate n :=
  diagPhaseGate (fun x : Fin n → Bool ↦ if x = fun _ ↦ false then -1 else 1) (by
    intro x
    split_ifs <;> simp)

/-- Placed `n`-qubit Grover zero-state phase flip gate. -/
noncomputable def zeroPhaseFlipPlaced (n : ℕ) : PlacedGate n :=
  fullPlacedGate (zeroPhaseFlipGate n)

/-- Section 3.1, Step 3 (`main.tex:454-459`): negating the phase of `|0⟩` subtracts twice the
zero-state amplitude along `|0⟩`. -/
theorem eval_zeroPhaseFlipPlaced {n : ℕ} (φ : Qubits n) :
    (zeroPhaseFlipPlaced n).eval φ =
      φ - (2 * φ.ofLp (fun _ ↦ false)) • ket (fun _ ↦ false) := by
  ext y
  rw [zeroPhaseFlipPlaced, zeroPhaseFlipGate, eval_fullPlacedGate_diagPhaseGate]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hy : y = fun _ ↦ false
  · subst hy; simp; ring
  · simp [hy]

/-- Action of `fullPlacedGate (zeroPhaseFlipGate n)` on a computational basis state `ket x`. -/
theorem eval_zeroPhaseFlipGate_ket (n : ℕ) (x : Fin n → Bool) :
    (fullPlacedGate (zeroPhaseFlipGate n)).eval (ket x) =
      (if x = fun _ ↦ false then (-1 : ℂ) else 1) • ket x := by
  rw [zeroPhaseFlipGate, eval_fullPlacedGate_diagPhaseGate_ket]

/-- The `n`-qubit Grover diffusion circuit `H^{⊗ n} · G_0 · H^{⊗ n}` (`main.tex:447-468`). -/
noncomputable def groverDiffusion (n : ℕ) : Circuit n :=
  hadamardLayer n ++ [zeroPhaseFlipPlaced n] ++ hadamardLayer n

/-- Evaluation of `groverDiffusion n` as `H^{⊗ n} · G_0 · H^{⊗ n}`. -/
theorem eval_groverDiffusion_eq (n : ℕ) (ψ : Qubits n) :
    (groverDiffusion n).eval ψ =
      (hadamardLayer n).eval
        ((fullPlacedGate (zeroPhaseFlipGate n)).eval ((hadamardLayer n).eval ψ)) := by
  simp [groverDiffusion, zeroPhaseFlipPlaced, Circuit.eval_append, Circuit.eval_cons]

/-- Section 3.1, Step 4 (`main.tex:460-463`): `H^{⊗ n} G_0 H^{⊗ n} |ψ⟩ = ∑_x (α_x - 2 ᾱ) |x⟩`. -/
theorem eval_groverDiffusion_apply {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    ((groverDiffusion n).eval ψ).ofLp x = ψ.ofLp x - 2 * amplitudeMean ψ := by
  have hstep : (groverDiffusion n).eval ψ =
      (hadamardLayer n).eval
        ((zeroPhaseFlipPlaced n).eval ((hadamardLayer n).eval ψ)) := by
    simp [groverDiffusion, Circuit.eval_append, Circuit.eval_cons]
  rw [hstep, eval_zeroPhaseFlipPlaced, map_sub, map_smul, eval_hadamardLayer_self]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hzero : ((hadamardLayer n).eval ψ).ofLp (fun _ ↦ false) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ u : Fin n → Bool, ψ.ofLp u := by
    rw [eval_hadamardLayer_apply]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hb : bitInnerProd u (fun _ ↦ false) = 0 := by simp [bitInnerProd]
    simp [hb]
  have hket0 : ((hadamardLayer n).eval (ket (fun _ ↦ false))).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    rw [eval_hadamardLayer_ket]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hb : bitInnerProd (fun _ ↦ false) x = 0 := by simp [bitInnerProd]
    simp [hb]
  rw [hzero, hket0]
  unfold amplitudeMean
  calc
    ψ.ofLp x -
        2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ u : Fin n → Bool, ψ.ofLp u) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n
      = ψ.ofLp x -
          2 * (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
            ∑ u : Fin n → Bool, ψ.ofLp u) := by ring
    _ = ψ.ofLp x - 2 * (((2 : ℂ) ^ n)⁻¹ * ∑ u : Fin n → Bool, ψ.ofLp u) := by
        rw [inv_sqrt_two_pow_mul_self]

/-- Section 3.1, Step 5 (`main.tex:464-472`): up to global phase `-1`, Grover diffusion performs
exact complex inversion about the mean `α_x ↦ 2 ᾱ - α_x`. -/
theorem eval_groverDiffusion_neg_apply {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    (-((groverDiffusion n).eval ψ)).ofLp x = 2 * amplitudeMean ψ - ψ.ofLp x := by
  simp [eval_groverDiffusion_apply]

/-- The uniform superposition `H^{⊗ n} |0⟩` on `n` qubits. -/
theorem eval_hadamardLayer_zero (n : ℕ) (x : Fin n → Bool) :
    ((hadamardLayer n).eval (ket (fun _ ↦ false))).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [eval_hadamardLayer_ket]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hb : bitInnerProd (fun _ ↦ false) x = 0 := by simp [bitInnerProd]
  simp [hb]

/-! ### Section 4: Complex Phase Rotation and Exact QNR Amplification -/

/-- Indicator function `f(x) = [(x / p) = -1 and 0 ≤ x < p]` on `n`-bit strings (`main.tex:600-604`,
`main.tex:740-744`), using Mathlib's `jacobiSym` (which agrees with `legendreSym` on primes) and
`Cslib.BitString.equivFin n` decoding `x_0` as the least significant bit. -/
def qnrIndicator (p n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((equivFin n x).val < p ∧ jacobiSym (equivFin n x).val p = -1)

/-- At a prime `p`, `qnrIndicator p n x = true` iff `(equivFin n x).val < p` and
`legendreSym p (equivFin n x).val = -1`. -/
theorem qnrIndicator_eq_true_iff {p n : ℕ} [Fact p.Prime] (x : Fin n → Bool) :
    qnrIndicator p n x = true ↔
      (equivFin n x).val < p ∧ legendreSym p (equivFin n x).val = -1 := by
  simp [qnrIndicator, jacobiSym_eq_legendreSym]

/-- When `(equivFin n x).val < p`, `qnrIndicator p n x` simplifies to the Jacobi symbol test. -/
theorem qnrIndicator_of_lt {p n : ℕ} {x : Fin n → Bool} (h : (equivFin n x).val < p) :
    qnrIndicator p n x = decide (jacobiSym (equivFin n x).val p = -1) := by
  simp [qnrIndicator, h]

/-- The exact rotation angle `θ = arccos(1 - 2^n / (p - 1))` (Eq. `\ref{theta}`, `main.tex:545`). -/
noncomputable def qnrRotationAngle (p n : ℕ) : ℝ :=
  Real.arccos (1 - (2 ^ n : ℝ) / ((p : ℝ) - 1))

/-- When `2^n = 2 * (p - 1)` (full-width Fermat prime), `qnrRotationAngle p n = π`. -/
theorem qnrRotationAngle_eq_pi {p n : ℕ} (hp : 1 < p) (h : 2 ^ n = 2 * (p - 1)) :
    qnrRotationAngle p n = Real.pi := by
  unfold qnrRotationAngle
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  have hcast : (2 ^ n : ℝ) = 2 * ((p : ℝ) - 1) := by
    have h1 : (2 ^ n : ℝ) = (2 * (p - 1) : ℕ) := by exact_mod_cast h
    have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p))
    simpa [Nat.cast_mul, h2] using h1
  rw [hcast, mul_div_cancel_right₀ 2 hp1]
  norm_num

/-- When `2^n = p - 1` (reduced-width Fermat prime), `qnrRotationAngle p n = π / 2`. -/
theorem qnrRotationAngle_eq_pi_div_two {p n : ℕ} (hp : 1 < p) (h : 2 ^ n = p - 1) :
    qnrRotationAngle p n = Real.pi / 2 := by
  unfold qnrRotationAngle
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  have hcast : (2 ^ n : ℝ) = (p : ℝ) - 1 := by
    have h1 : (2 ^ n : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p))
    rwa [h2] at h1
  rw [hcast, div_self hp1, sub_self, Real.arccos_zero]

/-- Cosine of `qnrRotationAngle p n` equals `1 - 2^n / (p - 1)` whenever `p > 1` and
`2^n ≤ 2 * (p - 1)` (`main.tex:541-545`). -/
theorem cos_qnrRotationAngle {p n : ℕ} (hp : 1 < p) (hle : 2 ^ n ≤ 2 * (p - 1)) :
    Real.cos (qnrRotationAngle p n) = 1 - (2 ^ n : ℝ) / ((p : ℝ) - 1) := by
  unfold qnrRotationAngle
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  have hle' : (2 ^ n : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
    have h1 : (2 ^ n : ℝ) ≤ (2 * (p - 1) : ℕ) := by exact_mod_cast hle
    have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p))
    simpa [Nat.cast_mul, h2] using h1
  have hdiv_le : (2 ^ n : ℝ) / ((p : ℝ) - 1) ≤ 2 := (div_le_iff₀ hp1).2 hle'
  have hdiv_nonneg : 0 ≤ (2 ^ n : ℝ) / ((p : ℝ) - 1) := by positivity
  exact Real.cos_arccos (by linarith) (by linarith)

/-- Parity bit `x_0` of `x : Fin n → Bool` (`false` when `n = 0`). -/
def lowBit {n : ℕ} (x : Fin n → Bool) : Bool :=
  if h : 0 < n then x ⟨0, h⟩ else false

/-- For `n > 0`, `lowBit x = x ⟨0, hn⟩`. -/
theorem lowBit_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) : lowBit x = x ⟨0, hn⟩ := by
  simp [lowBit, hn]

/-- For `n ≥ 1`, `lowBit x = true` iff `(equivFin n x).val` is odd (`main.tex:356`). -/
theorem lowBit_eq_true_iff_odd {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    lowBit x = true ↔ Odd (equivFin n x).val := by
  simp only [lowBit, hn, ↓reduceDIte]
  rw [← testBit_equivFin x ⟨0, hn⟩, Nat.testBit_zero, decide_eq_true_eq]
  exact Nat.odd_iff.symm

/-- For `n ≥ 1`, `lowBit x = false` iff `(equivFin n x).val` is even (`main.tex:356`). -/
theorem lowBit_eq_false_iff_even {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    lowBit x = false ↔ Even (equivFin n x).val := by
  rw [← Bool.not_eq_true, lowBit_eq_true_iff_odd hn, Nat.not_odd_iff_even]

/-- The phase factor `exp(i θ f(x) (1 - 2 x_0))` applied to basis state `|x⟩`
(`main.tex:558, 625`): `exp(i θ)` on even QNRs `< p`, `exp(-i θ)` on odd QNRs `< p`, and `1`
otherwise. -/
noncomputable def qnrPhaseFactor (p n : ℕ) (x : Fin n → Bool) : ℂ :=
  if qnrIndicator p n x then
    if lowBit x then Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ))
    else Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ))
  else 1

/-- Value of `qnrPhaseFactor` on non-QNRs (or `x ≥ p`). -/
theorem qnrPhaseFactor_of_false {p n : ℕ} {x : Fin n → Bool} (h : qnrIndicator p n x = false) :
    qnrPhaseFactor p n x = 1 := by
  simp [qnrPhaseFactor, h]

/-- Value of `qnrPhaseFactor` on even QNRs `< p`. -/
theorem qnrPhaseFactor_of_true_false {p n : ℕ} {x : Fin n → Bool}
    (hq : qnrIndicator p n x = true) (hl : lowBit x = false) :
    qnrPhaseFactor p n x = Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) := by
  simp [qnrPhaseFactor, hq, hl]

/-- Value of `qnrPhaseFactor` on odd QNRs `< p`. -/
theorem qnrPhaseFactor_of_true_true {p n : ℕ} {x : Fin n → Bool}
    (hq : qnrIndicator p n x = true) (hl : lowBit x = true) :
    qnrPhaseFactor p n x = Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) := by
  simp [qnrPhaseFactor, hq, hl]

/-- Algorithm 1 Steps 4–5 (`main.tex:605, 622-625`): rotating odd QNRs by `-2θ` and then all QNRs
by `+θ` yields `qnrPhaseFactor p n x`. -/
theorem qnrPhaseFactor_eq_two_step (p n : ℕ) (x : Fin n → Bool) :
    qnrPhaseFactor p n x =
      (if qnrIndicator p n x then Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) else 1) *
      (if qnrIndicator p n x && lowBit x then
        Complex.exp (-2 * Complex.I * (qnrRotationAngle p n : ℂ)) else 1) := by
  unfold qnrPhaseFactor
  cases hq : qnrIndicator p n x <;> cases hl : lowBit x
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, ↓reduceIte, ← Complex.exp_add]
    congr 1
    ring

/-- Unit norm of `qnrPhaseFactor p n x`. -/
theorem norm_qnrPhaseFactor (p n : ℕ) (x : Fin n → Bool) : ‖qnrPhaseFactor p n x‖ = 1 := by
  unfold qnrPhaseFactor
  split_ifs
  · have h : -Complex.I * (qnrRotationAngle p n : ℂ) =
        Complex.I * ((-qnrRotationAngle p n : ℝ) : ℂ) := by
      push_cast; ring
    rw [h]
    exact norm_exp_I_mul_real _
  · exact norm_exp_I_mul_real _
  · simp

/-- The `n`-qubit QNR phase-rotation gate (`main.tex:483-488, 622-625`). -/
noncomputable def qnrPhaseGate (p n : ℕ) : Gate n :=
  diagPhaseGate (qnrPhaseFactor p n) (norm_qnrPhaseFactor p n)

/-- Step-4 gate: rotate odd QNRs `< p` by `-2θ` (`main.tex:622-623`). -/
noncomputable def qnrOddPhaseGate (p n : ℕ) : Gate n :=
  diagPhaseGate
    (fun x ↦ if qnrIndicator p n x && lowBit x then
      Complex.exp (-2 * Complex.I * (qnrRotationAngle p n : ℂ)) else 1)
    (fun x ↦ by
      split_ifs
      · have h : -2 * Complex.I * (qnrRotationAngle p n : ℂ) =
            Complex.I * ((-2 * qnrRotationAngle p n : ℝ) : ℂ) := by push_cast; ring
        rw [h]
        exact norm_exp_I_mul_real _
      · simp)

/-- Step-5 gate: rotate all QNRs `< p` by `+θ` (`main.tex:624-625`). -/
noncomputable def qnrAllPhaseGate (p n : ℕ) : Gate n :=
  diagPhaseGate
    (fun x ↦ if qnrIndicator p n x then
      Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) else 1)
    (fun x ↦ by
      split_ifs
      · exact norm_exp_I_mul_real _
      · simp)

/-- Exact gate decomposition of `qnrPhaseGate` into Steps 4 and 5 (`main.tex:605, 622-625`). -/
theorem qnrPhaseGate_eq_mul (p n : ℕ) :
    qnrPhaseGate p n = qnrAllPhaseGate p n * qnrOddPhaseGate p n := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, qnrPhaseGate, qnrAllPhaseGate, qnrOddPhaseGate,
    diagPhaseGate_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte]
      exact qnrPhaseFactor_eq_two_step p n y
    · simp [h]
  · intro b _ hbx
    simp [hbx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- The single-iteration complex-phase Grover amplification circuit for QNRs modulo `p` on `n`
qubits (`main.tex:481-491, 615-632`). -/
noncomputable def qnrAmplifyCircuit (p n : ℕ) : Circuit n :=
  hadamardLayer n ++ [fullPlacedGate (qnrPhaseGate p n)] ++ groverDiffusion n

/-- Count of even QNRs among `Fin n → Bool` when `p - 1 ≤ 2 ^ n` and `p ≡ 1 (mod 4)`. -/
theorem card_even_qnr_bits {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) :
    (Finset.univ.filter fun x : Fin n → Bool ↦
      qnrIndicator p n x = true ∧ lowBit x = false).card = (p - 1) / 4 := by
  rw [← card_even_qnr_range (p := p) hp4]
  refine Finset.card_bij (fun x _ ↦ (equivFin n x).val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, qnrIndicator_eq_true_iff,
      lowBit_eq_false_iff_even hn] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  · intro x₁ _ x₂ _ heq
    exact (equivFin n).injective (Fin.ext heq)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hlt_sub : m < p - 1 := lt_sub_one_of_qnr_of_mod_four_eq_one hp4 hm.1 hm.2.1
    have hlt2 : m < 2 ^ n := lt_of_lt_of_le hlt_sub hge
    refine ⟨(equivFin n).symm ⟨m, hlt2⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, qnrIndicator_eq_true_iff,
      lowBit_eq_false_iff_even hn, Equiv.apply_symm_apply]
    exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩

/-- Count of odd QNRs among `Fin n → Bool` when `p - 1 ≤ 2 ^ n` and `p ≡ 1 (mod 4)`. -/
theorem card_odd_qnr_bits {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) :
    (Finset.univ.filter fun x : Fin n → Bool ↦
      qnrIndicator p n x = true ∧ lowBit x = true).card = (p - 1) / 4 := by
  rw [← card_odd_qnr_range (p := p) hp4]
  refine Finset.card_bij (fun x _ ↦ (equivFin n x).val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, qnrIndicator_eq_true_iff,
      lowBit_eq_true_iff_odd hn] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  · intro x₁ _ x₂ _ heq
    exact (equivFin n).injective (Fin.ext heq)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hlt_sub : m < p - 1 := lt_sub_one_of_qnr_of_mod_four_eq_one hp4 hm.1 hm.2.1
    have hlt2 : m < 2 ^ n := lt_of_lt_of_le hlt_sub hge
    refine ⟨(equivFin n).symm ⟨m, hlt2⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, qnrIndicator_eq_true_iff,
      lowBit_eq_true_iff_odd hn, Equiv.apply_symm_apply]
    exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩

/-- Total count of QNRs among `Fin n → Bool` when `p - 1 ≤ 2 ^ n` and `p ≡ 1 (mod 4)`. -/
theorem card_qnr_bits {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = true).card = (p - 1) / 2 := by
  have he := card_even_qnr_bits (p := p) (n := n) hp4 hn hge
  have ho := card_odd_qnr_bits (p := p) (n := n) hp4 hn hge
  let sE := Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = true ∧ lowBit x = false
  let sO := Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = true ∧ lowBit x = true
  have hunion : sE ∪ sO = Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = true := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sE, sO]
    cases lowBit x <;> simp
  have hdisj : Disjoint sE sO := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change sE.card + sO.card = (p - 1) / 2
  have hEs : sE.card = (p - 1) / 4 := he
  have hOs : sO.card = (p - 1) / 4 := ho
  omega

/-- State right before Grover diffusion (after Hadamard + complex QNR phase rotation). -/
noncomputable def qnrRotatedState (p n : ℕ) : Qubits n :=
  (fullPlacedGate (qnrPhaseGate p n)).eval ((hadamardLayer n).eval (ket (fun _ ↦ false)))

/-- Amplitudes of `qnrRotatedState p n` (`main.tex:558, 627`). -/
theorem qnrRotatedState_apply (p n : ℕ) (x : Fin n → Bool) :
    (qnrRotatedState p n).ofLp x =
      qnrPhaseFactor p n x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [qnrRotatedState, qnrPhaseGate, eval_fullPlacedGate_diagPhaseGate, eval_hadamardLayer_zero]

/-- Section 4.2–4.3 (`main.tex:537-546, 561`): after rotating even QNRs by `θ` and odd QNRs by
`-θ`, the imaginary parts cancel and the complex amplitude mean equals `1 / (2 √N)`. -/
theorem qnrRotatedState_mean {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) (hle : 2 ^ n ≤ 2 * (p - 1)) :
    amplitudeMean (qnrRotatedState p n) =
      (2 : ℂ)⁻¹ * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  have hprime : p.Prime := Fact.out
  have hp1 : 1 < p := hprime.one_lt
  unfold amplitudeMean
  simp_rw [qnrRotatedState_apply, ← Finset.sum_mul]
  let sE := Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = true ∧ lowBit x = false
  let sO := Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = true ∧ lowBit x = true
  let sN := Finset.univ.filter fun x : Fin n → Bool ↦ qnrIndicator p n x = false
  have hdisjEO : Disjoint sE sO := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2
  have hdisjEN : Disjoint (sE ∪ sO) sN := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sE, sO, sN] at h1 h2
    rcases h1 with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] at h2 <;> exact Bool.noConfusion h2
  have huniv : (sE ∪ sO) ∪ sN = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sE, sO, sN]
    cases qnrIndicator p n x <;> cases lowBit x <;> simp
  have hsum_phase :
      ∑ x : Fin n → Bool, qnrPhaseFactor p n x =
        (sE.card : ℂ) * Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) +
        (sO.card : ℂ) * Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) +
        (sN.card : ℂ) := by
    rw [← huniv, Finset.sum_union hdisjEN, Finset.sum_union hdisjEO]
    have hE : ∑ x ∈ sE, qnrPhaseFactor p n x =
        (sE.card : ℂ) * Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) := by
      have hc : ∑ x ∈ sE, qnrPhaseFactor p n x =
          ∑ _x ∈ sE, Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sE] at hx
        simp [qnrPhaseFactor, hx.1, hx.2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hO : ∑ x ∈ sO, qnrPhaseFactor p n x =
        (sO.card : ℂ) * Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) := by
      have hc : ∑ x ∈ sO, qnrPhaseFactor p n x =
          ∑ _x ∈ sO, Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sO] at hx
        simp [qnrPhaseFactor, hx.1, hx.2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hN : ∑ x ∈ sN, qnrPhaseFactor p n x = (sN.card : ℂ) := by
      have hc : ∑ x ∈ sN, qnrPhaseFactor p n x = ∑ _x ∈ sN, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sN] at hx
        simp [qnrPhaseFactor, hx]
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hE, hO, hN]
  have hcE : sE.card = (p - 1) / 4 := card_even_qnr_bits hp4 hn hge
  have hcO : sO.card = (p - 1) / 4 := card_odd_qnr_bits hp4 hn hge
  have hcN : sN.card = 2 ^ n - (p - 1) / 2 := by
    have htot : (sE ∪ sO).card + sN.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisjEN, huniv, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisjEO, hcE, hcO] at htot
    omega
  rw [hsum_phase, hcE, hcO, hcN]
  have hcos_sum :
      Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) +
        Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) =
      2 * (Real.cos (qnrRotationAngle p n) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (qnrRotationAngle p n : ℂ) * Complex.I = Complex.I * (qnrRotationAngle p n : ℂ) :=
      mul_comm _ _
    have h2 :
        -(qnrRotationAngle p n : ℂ) * Complex.I = -Complex.I * (qnrRotationAngle p n : ℂ) := by
      ring
    rw [h1, h2]
    ring
  have hdiv4 : (4 : ℂ) * (((p - 1) / 4 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    have hnat : 4 * ((p - 1) / 4) = p - 1 := by omega
    have hcast : ((4 * ((p - 1) / 4) : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by exact_mod_cast hnat
    simpa [Nat.cast_sub (by omega : 1 ≤ p)] using hcast
  have hdiv2 : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast : ((2 * ((p - 1) / 2) : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by exact_mod_cast hnat
    simpa [Nat.cast_sub (by omega : 1 ≤ p)] using hcast
  have hsub_cast : ((2 ^ n - (p - 1) / 2 : ℕ) : ℂ) = (2 : ℂ) ^ n - (((p - 1) / 2 : ℕ) : ℂ) := by
    have hle' : (p - 1) / 2 ≤ 2 ^ n := by omega
    rw [Nat.cast_sub hle']
    push_cast
    rfl
  have hsum_val :
      (((p - 1) / 4 : ℕ) : ℂ) * Complex.exp (Complex.I * (qnrRotationAngle p n : ℂ)) +
        (((p - 1) / 4 : ℕ) : ℂ) * Complex.exp (-Complex.I * (qnrRotationAngle p n : ℂ)) +
        ((2 ^ n - (p - 1) / 2 : ℕ) : ℂ) =
      (2 : ℂ) ^ n * (2 : ℂ)⁻¹ := by
    rw [← mul_add, hcos_sum, cos_qnrRotationAngle hp1 hle, hsub_cast]
    push_cast
    have hp1c : (p : ℂ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hq4 : (((p - 1) / 4 : ℕ) : ℂ) = ((p : ℂ) - 1) / 4 := by
      rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0), mul_comm]; exact hdiv4
    have hq2 : (((p - 1) / 2 : ℕ) : ℂ) = ((p : ℂ) - 1) / 2 := by
      rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]; exact hdiv2
    rw [hq4, hq2]
    field_simp [hp1c]
    ring
  rw [hsum_val]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2n]

/-- Section 4.3: running `qnrAmplifyCircuit p n` on `|0⟩` applies Grover diffusion to
`qnrRotatedState p n`. -/
theorem qnrAmplifyCircuit_run_eq (p n : ℕ) :
    (qnrAmplifyCircuit p n).run (fun _ ↦ false) =
      (groverDiffusion n).eval (qnrRotatedState p n) := by
  simp [qnrAmplifyCircuit, Circuit.run, qnrRotatedState, Circuit.eval_append, Circuit.eval_cons]

/-- Section 4.3 (`main.tex:562, 629`): final amplitudes of `qnrAmplifyCircuit p n` on `|0⟩`
(up to global phase `-1`). -/
theorem qnrAmplify_eval_neg_apply {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) (hle : 2 ^ n ≤ 2 * (p - 1)) (x : Fin n → Bool) :
    (-((qnrAmplifyCircuit p n).run (fun _ ↦ false))).ofLp x =
      (1 - qnrPhaseFactor p n x) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [qnrAmplifyCircuit_run_eq, eval_groverDiffusion_neg_apply, qnrRotatedState_mean hp4 hn hge hle,
    qnrRotatedState_apply]
  ring

/-- Section 4.3 (`main.tex:564-570`): exact squared amplitude (measurement probability) after one
complex-phase Grover iteration is `2 / (p - 1)` on every QNR `< p` and `0` on every other state. -/
theorem qnrAmplify_prob_apply {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) (hle : 2 ^ n ≤ 2 * (p - 1)) (x : Fin n → Bool) :
    ‖((qnrAmplifyCircuit p n).run (fun _ ↦ false)).ofLp x‖ ^ 2 =
      if qnrIndicator p n x then 2 / ((p : ℝ) - 1) else 0 := by
  have hprime : p.Prime := Fact.out
  have hp1 : 1 < p := hprime.one_lt
  have hneg : ‖((qnrAmplifyCircuit p n).run (fun _ ↦ false)).ofLp x‖ =
      ‖(-((qnrAmplifyCircuit p n).run (fun _ ↦ false))).ofLp x‖ := by
    simp
  rw [hneg, qnrAmplify_eval_neg_apply hp4 hn hge hle, norm_mul, mul_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_pow : (((Real.sqrt 2)⁻¹) ^ n) ^ 2 = (2 ^ n : ℝ)⁻¹ := by
    rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
  rw [hnorm_pow]
  have hcos := cos_qnrRotationAngle (p := p) (n := n) hp1 hle
  have hsq_exp :
      ∀ s : ℝ, ‖(1 : ℂ) - Complex.exp (Complex.I * (s : ℂ))‖ ^ 2 = 2 * (1 - Real.cos s) := by
    intro s
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - Complex.exp (Complex.I * (s : ℂ))).re = 1 - Real.cos s := by
      rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp (Complex.I * (s : ℂ))).im = -Real.sin s := by
      rw [Complex.sub_im, Complex.one_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      ring
    rw [hre, him]
    have htrig : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    nlinarith
  unfold qnrPhaseFactor
  cases hq : qnrIndicator p n x
  · simp
  · simp only [↓reduceIte]
    cases hl : lowBit x
    · simp only [Bool.false_eq_true, ↓reduceIte, hsq_exp, hcos]
      have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
      have hp1r : (p : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
        linarith
      field_simp [h2n, hp1r]
      ring
    · simp only [↓reduceIte]
      have hnegI : -Complex.I * (qnrRotationAngle p n : ℂ) =
          Complex.I * ((-qnrRotationAngle p n : ℝ) : ℂ) := by push_cast; ring
      rw [hnegI, hsq_exp, Real.cos_neg, hcos]
      have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
      have hp1r : (p : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
        linarith
      field_simp [h2n, hp1r]
      ring

/-- Total measurement probability on the quadratic nonresidues is `1` (`main.tex:490, 749`). -/
theorem qnrAmplify_measureProb_qnr {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) (hle : 2 ^ n ≤ 2 * (p - 1)) :
    measureProb ((qnrAmplifyCircuit p n).run (fun _ ↦ false))
      (Finset.univ.filter fun x ↦ qnrIndicator p n x = true) = 1 := by
  unfold measureProb
  have hsum :
      (∑ x ∈ Finset.univ.filter (fun x ↦ qnrIndicator p n x = true),
        ‖((qnrAmplifyCircuit p n).run (fun _ ↦ false)).ofLp x‖ ^ 2) =
      ∑ _x ∈ Finset.univ.filter (fun x ↦ qnrIndicator p n x = true),
        (2 / ((p : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [qnrAmplify_prob_apply hp4 hn hge hle]
    simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, card_qnr_bits hp4 hn hge]
  have hprime : p.Prime := Fact.out
  have hp1 : 1 < p := hprime.one_lt
  have h2 : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    have hnat : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sub (by omega : 1 ≤ p)] using hcast
  have hp1r : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    linarith
  rw [mul_div_assoc', mul_comm (((p - 1) / 2 : ℕ) : ℝ) 2, h2, div_self hp1r]

/-- Section 4 & Algorithm 1 Step 8 (`main.tex:490, 630-631`): measuring the output of
`qnrAmplifyCircuit p n` yields the exact uniform distribution over all quadratic nonresidues
modulo `p`. -/
theorem qnrAmplify_measure_eq_uniform {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hn : 0 < n)
    (hge : p - 1 ≤ 2 ^ n) (hle : 2 ^ n ≤ 2 * (p - 1)) :
    Circuit.measure (qnrAmplifyCircuit p n) (fun _ ↦ false) =
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter fun x ↦ qnrIndicator p n x = true)
        (Finset.card_pos.mp (by
          rw [card_qnr_bits hp4 hn hge]
          have hprime : p.Prime := Fact.out
          have := hprime.two_le
          omega)) := by
  refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const _
    (c := ENNReal.ofReal (2 / ((p : ℝ) - 1))) fun x ↦ ?_
  rw [Circuit.measure_apply, qnrAmplify_prob_apply hp4 hn hge hle]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-! ### Section 4.1: Worked Example `p = 41, N = 64` (`n = 6`) -/

private theorem inv_sqrt_two_pow_six :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 = (8 : ℂ)⁻¹ := by
  have hreal : ((Real.sqrt 2)⁻¹ : ℝ) ^ 6 = (8 : ℝ)⁻¹ := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 2 ^ 6 = 8 := by
      calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [hsq]
        _ = 8 := by norm_num
    rw [inv_pow, h6]
  rw [← Complex.ofReal_pow, hreal]
  push_cast
  rfl

/-- Section 4.1 (`main.tex:507`): for `p = 41, N = 64`, `cos θ = -3 / 5`. -/
theorem example41_cos_theta : Real.cos (qnrRotationAngle 41 6) = -3 / 5 := by
  rw [cos_qnrRotationAngle (by norm_num) (by norm_num)]
  norm_num

/-- Section 4.1 (`main.tex:507-508`): for `p = 41, N = 64`, `sin θ = 4 / 5`. -/
theorem example41_sin_theta : Real.sin (qnrRotationAngle 41 6) = 4 / 5 := by
  unfold qnrRotationAngle
  rw [Real.sin_arccos]
  have h : 1 - (1 - (2 ^ 6 : ℝ) / ((41 : ℕ) - 1 : ℝ)) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Section 4.1 (`main.tex:508`): rotated amplitude of every even QNR mod 41 is `-3/40 + i/10`. -/
theorem example41_rotated_amplitude_even {x : Fin 6 → Bool}
    (hq : qnrIndicator 41 6 x = true) (hl : lowBit x = false) :
    (qnrRotatedState 41 6).ofLp x = (-3 / 40 : ℂ) + Complex.I / 10 := by
  rw [qnrRotatedState_apply]
  simp only [qnrPhaseFactor, hq, hl, Bool.false_eq_true, ↓reduceIte]
  rw [inv_sqrt_two_pow_six, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, example41_cos_theta, example41_sin_theta]
  push_cast
  ring

/-- Section 4.1 (`main.tex:508`): rotated amplitude of every odd QNR mod 41 is `-3/40 - i/10`. -/
theorem example41_rotated_amplitude_odd {x : Fin 6 → Bool}
    (hq : qnrIndicator 41 6 x = true) (hl : lowBit x = true) :
    (qnrRotatedState 41 6).ofLp x = (-3 / 40 : ℂ) - Complex.I / 10 := by
  rw [qnrRotatedState_apply]
  simp only [qnrPhaseFactor, hq, hl, ↓reduceIte]
  rw [inv_sqrt_two_pow_six]
  have hneg : -Complex.I * (qnrRotationAngle 41 6 : ℂ) =
      ((-qnrRotationAngle 41 6 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, example41_cos_theta, example41_sin_theta]
  push_cast
  ring

/-- Section 4.1 (`main.tex:512`): mean after rotation for `p = 41, N = 64` is `1 / 16`. -/
theorem example41_mean : amplitudeMean (qnrRotatedState 41 6) = 1 / 16 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [qnrRotatedState_mean (p := 41) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), inv_sqrt_two_pow_six]
  norm_num

/-- Section 4.1 (`main.tex:522-534`): final measurement probability for `p = 41, N = 64` is `1/20`
on each of the 20 QNRs and `0` elsewhere. -/
theorem example41_final_prob (x : Fin 6 → Bool) :
    ‖((qnrAmplifyCircuit 41 6).run (fun _ ↦ false)).ofLp x‖ ^ 2 =
      if qnrIndicator 41 6 x then 1 / 20 else 0 := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [qnrAmplify_prob_apply (p := 41) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

end Papers.arxiv_2110_09483
