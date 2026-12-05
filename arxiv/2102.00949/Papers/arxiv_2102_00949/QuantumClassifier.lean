module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Daróczy, Katalin Friedl, László
   Kabódi, Attila Pereszlényi, Dániel Szabó, "Quantum Inspired Adaptive Boosting",
   arXiv:2102.00949, https://arxiv.org/abs/2102.00949. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_00949.Defs
public import Papers.arxiv_2102_00949.RejectionSampling

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Section 3.1: The Original Quantum Ensemble Classifier

This module formalizes Section 3.1 of Bálint Daróczy, Katalin Friedl, László Kabódi, Attila
Pereszlényi, and Dániel Szabó, *"Quantum Inspired Adaptive Boosting"* (`arXiv:2102.00949`),
building directly on `Cslib.Quantum` (`CslibFrontier.Foundations.Quantum.Measurement`).

## Main definitions

* `Papers.arxiv_2102_00949.RegState`: computational basis
  `Fin (N + 1) × Bool × Fin W × Bool × Bool` for the five quantum registers `X`, `Y`, `H`, `G`, `Q`.
* `Papers.arxiv_2102_00949.sampleLoadU`, `labelLoadV`, `evalClassifierU`, `phaseRotU`,
  `sampleRoundU`, `trainingCircuitU`: explicit unitary operators (`LinearIsometryEquiv`) executing
  each step of the quantum ensemble training circuit (`main.tex:215-292`).
* `Papers.arxiv_2102_00949.initialSuperposition` and `hadamardQU`: initial uniform superposition
  on registers `H` and `Q`, and the Hadamard basis change to `{|+⟩, |-⟩}` on register `Q`.
* `Papers.arxiv_2102_00949.quantumSingleStep` and `quantumOutputPMF`: single-trial measurement
  distribution via `Cslib.Quantum.measure` and post-selected repeat-until-`|-⟩_Q` classifier
  distribution via `rejectionPMF`.
* `Papers.arxiv_2102_00949.quantumChi`: normalization constant `χ = ∑_θ sin²(π a_θ / 2)`.

## Main results

* `Papers.arxiv_2102_00949.trainingCircuitU_initialSuperposition`: exact final pre-measurement
  state (`main.tex:284-292`).
* `Papers.arxiv_2102_00949.thm_quant_output_prob`,
  `Papers.arxiv_2102_00949.thm_quant_postselect_fail_le`,
  `Papers.arxiv_2102_00949.thm_quant_expected_time_isBigO`,
  `Papers.arxiv_2102_00949.thm_quant_classify_prob`: Theorem 3.1 (``,
  `main.tex:313-329`).
* `Papers.arxiv_2102_00949.deferred_measurement_equiv`: equivalence between measuring `H` before
  classification and keeping `H` in superposition (`main.tex:305-311`).
* `Papers.arxiv_2102_00949.remark_sin_sq_not_proportional`: Remark 3.2 (`main.tex:331-337`).
* `Papers.arxiv_2102_00949.thm_quant_nonvacuity`: intended-domain non-vacuity witness.
-/

public section

namespace Papers.arxiv_2102_00949

open Finset Cslib.Quantum
open scoped ENNReal

section UnitaryHelpers

private noncomputable def permUnitary {α : Type*} [Fintype α] (e : Equiv.Perm α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  { toFun := fun ψ ↦ WithLp.toLp 2 fun s ↦ ψ.ofLp (e.symm s)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun ψ ↦ WithLp.toLp 2 fun s ↦ ψ.ofLp (e s)
    left_inv := fun ψ ↦ by
      ext s
      simp
    right_inv := fun ψ ↦ by
      ext s
      simp
    norm_map' := fun ψ ↦ by
      have hsq : ‖WithLp.toLp 2 (fun s ↦ ψ.ofLp (e.symm s))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e.symm fun s ↦ ‖ψ.ofLp s‖ ^ 2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma permUnitary_apply {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (ψ : EuclideanSpace ℂ α) (s : α) :
    (permUnitary e ψ).ofLp s = ψ.ofLp (e.symm s) :=
  rfl

private lemma permUnitary_symm_apply {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (ψ : EuclideanSpace ℂ α) (s : α) :
    ((permUnitary e).symm ψ).ofLp s = ψ.ofLp (e s) :=
  rfl

private noncomputable def diagPhaseUnitary {α : Type*} [Fintype α] (φ : α → ℝ) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  { toFun := fun ψ ↦ WithLp.toLp 2 fun s ↦ Complex.exp (Complex.I * (φ s : ℂ)) * ψ.ofLp s
    map_add' := fun ψ₁ ψ₂ ↦ by
      ext s
      simp [mul_add]
    map_smul' := fun c ψ ↦ by
      ext s
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    invFun := fun ψ ↦ WithLp.toLp 2 fun s ↦ Complex.exp (-(Complex.I * (φ s : ℂ))) * ψ.ofLp s
    left_inv := fun ψ ↦ by
      ext s
      simp only [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    right_inv := fun ψ ↦ by
      ext s
      simp only [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    norm_map' := fun ψ ↦ by
      have hsq :
          ‖WithLp.toLp 2 (fun s ↦ Complex.exp (Complex.I * (φ s : ℂ)) * ψ.ofLp s)‖ ^ 2 =
            ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma diagPhaseUnitary_apply {α : Type*} [Fintype α] (φ : α → ℝ)
    (ψ : EuclideanSpace ℂ α) (s : α) :
    (diagPhaseUnitary φ ψ).ofLp s = Complex.exp (Complex.I * (φ s : ℂ)) * ψ.ofLp s :=
  rfl

private lemma norm_one_sub_exp_I_mul_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hexp :
      Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add, zero_sub]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith

end UnitaryHelpers

section QuantumCircuit

variable {X : Type*}

/-- Computational basis states for the five registers `(X, Y, H, G, Q)` (`main.tex:208-212`).
Here `0 : Fin (N + 1)` is `|0...0⟩_X` and `i.succ` is `|i⟩_X` for sample `i : Fin N`. -/
abbrev RegState (N W : ℕ) : Type :=
  Fin (N + 1) × Bool × Fin W × Bool × Bool

/-- Classical reversible bit deciding whether register `X` holds a training index `i` on which
classifier `h θ` agrees with register `Y`. -/
def evalMatchBit {N W : ℕ} (x : Fin N → X) (h : Fin W → X → Bool)
    (xReg : Fin (N + 1)) (yReg : Bool) (hReg : Fin W) : Bool :=
  Fin.cases false (fun i ↦ h hReg (x i) == yReg) xReg

/-- Unitary `U_i` loading training sample index `i` onto register `X` (`main.tex:216-217`),
realized as the reversible swap `|0⟩_X ↔ |i+1⟩_X`. -/
noncomputable def sampleLoadU {N W : ℕ} (i : Fin N) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  permUnitary
    { toFun := fun s ↦ (Equiv.swap (0 : Fin (N + 1)) i.succ s.1, s.2)
      invFun := fun s ↦ (Equiv.swap (0 : Fin (N + 1)) i.succ s.1, s.2)
      left_inv := fun s ↦ by simp
      right_inv := fun s ↦ by simp }

/-- Unitary `V_i` loading training label `y_i` onto register `Y` (`main.tex:218`). -/
noncomputable def labelLoadV {N W : ℕ} (y : Fin N → Bool) (i : Fin N) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  permUnitary
    { toFun := fun s ↦ (s.1, xor s.2.1 (y i), s.2.2)
      invFun := fun s ↦ (s.1, xor s.2.1 (y i), s.2.2)
      left_inv := fun ⟨a, b, c⟩ ↦ by cases b <;> cases y i <;> rfl
      right_inv := fun ⟨a, b, c⟩ ↦ by cases b <;> cases y i <;> rfl }

/-- Reversible classifier-evaluation unitary flipping register `G` when `h_θ(x_i) = y`
(`main.tex:253-256`). -/
noncomputable def evalClassifierU {N W : ℕ} (x : Fin N → X) (h : Fin W → X → Bool) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  permUnitary
    { toFun := fun s ↦
        (s.1, s.2.1, s.2.2.1, xor s.2.2.2.1 (evalMatchBit x h s.1 s.2.1 s.2.2.1), s.2.2.2.2)
      invFun := fun s ↦
        (s.1, s.2.1, s.2.2.1, xor s.2.2.2.1 (evalMatchBit x h s.1 s.2.1 s.2.2.1), s.2.2.2.2)
      left_inv := fun ⟨a, b, c, d, q⟩ ↦ by
        cases d <;> cases hbit : evalMatchBit x h a b c <;> simp [hbit]
      right_inv := fun ⟨a, b, c, d, q⟩ ↦ by
        cases d <;> cases hbit : evalMatchBit x h a b c <;> simp [hbit] }

/-- Controlled phase rotation `|0⟩⟨0| + e^{i π / N} |1⟩⟨1|` on qubit `Q`, controlled on `G = 1`
(`main.tex:265-270`). -/
noncomputable def phaseRotU (N W : ℕ) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  diagPhaseUnitary fun s ↦ if s.2.2.2.1 && s.2.2.2.2 then Real.pi / N else 0

/-- Single-sample compute-rotate-uncompute unitary block for sample `i` (`main.tex:244-282`),
composed of 7 elementary unitaries `U_i`, `V_i`, `E`, `R_N`, `E†`, `V_i†`, `U_i†`. -/
noncomputable def sampleRoundU {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (i : Fin N) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  (sampleLoadU i).trans <|
    (labelLoadV y i).trans <|
      (evalClassifierU x h).trans <|
        (phaseRotU N W).trans <|
          (evalClassifierU x h).symm.trans <|
            (labelLoadV y i).symm.trans (sampleLoadU i).symm

/-- Number of elementary unitaries executed per training trial: 7 per sample (`U_i, V_i, E, R_N,
E†, V_i†, U_i†`) plus 2 for initial superposition and `{|+⟩, |-⟩}` basis change. -/
def quantumTrialGateCount (N : ℕ) : ℕ :=
  7 * N + 2

/-- Sequential unitary circuit iterating `sampleRoundU` over the first `k` samples (`k ≤ N`). -/
noncomputable def trainingPrefixU {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    (k : ℕ) → k ≤ N → (EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W))
  | 0, _ => LinearIsometryEquiv.refl ℂ _
  | k + 1, hk =>
      (trainingPrefixU x y h k (Nat.le_of_succ_le hk)).trans
        (sampleRoundU x y h ⟨k, hk⟩)

/-- Full quantum ensemble training unitary iterating over all `N` training samples
(`main.tex:282-292`). -/
noncomputable def trainingCircuitU {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  trainingPrefixU x y h N le_rfl

/-- Initial uniform superposition on registers `H` and `Q` (`main.tex:236-243`):
`(1 / √(2W)) ∑_θ |0⟩_X |0⟩_Y |θ⟩_H |0⟩_G (|0⟩_Q + |1⟩_Q)`. -/
noncomputable def initialSuperposition (N W : ℕ) : EuclideanSpace ℂ (RegState N W) :=
  WithLp.toLp 2 fun s ↦
    if s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false then
      ((Real.sqrt (2 * (W : ℝ)))⁻¹ : ℝ)
    else 0

theorem norm_initialSuperposition (N W : ℕ) [NeZero W] :
    ‖initialSuperposition N W‖ = 1 := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hsq : ‖initialSuperposition N W‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [initialSuperposition, Fintype.sum_prod_type]
    have hsum :
        (∑ a : Fin (N + 1), ∑ b : Bool, ∑ c : Fin W, ∑ d : Bool, ∑ e : Bool,
          ‖if a = 0 ∧ b = false ∧ d = false then
            (((Real.sqrt (2 * (W : ℝ)))⁻¹ : ℝ) : ℂ) else 0‖ ^ 2)
          = ∑ _c : Fin W, ∑ _e : Bool, (2 * (W : ℝ))⁻¹ := by
      rw [Finset.sum_eq_single (0 : Fin (N + 1)) (fun a _ ha ↦ by simp [ha]) (by simp)]
      rw [Finset.sum_eq_single false (fun b _ hb ↦ by simp [hb]) (by simp)]
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single false (fun d _ hd ↦ by simp [hd]) (by simp)]
      refine sum_congr rfl fun _ _ ↦ ?_
      simp only [and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (W : ℝ))]
    rw [hsum]
    simp only [sum_const, card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hWpos.ne']
    norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (initialSuperposition N W)])

private lemma sampleRoundU_apply_zero {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (i : Fin N) (ψ : EuclideanSpace ℂ (RegState N W))
    (θ : Fin W) (q : Bool) :
    (sampleRoundU x y h i ψ).ofLp (0, false, θ, false, q) =
      Complex.exp (Complex.I *
        ((if q then Real.pi * correctness x y (h θ) i / N else 0 : ℝ) : ℂ)) *
        ψ.ofLp (0, false, θ, false, q) := by
  have heval : evalMatchBit x h i.succ (y i) θ = (h θ (x i) == y i) := rfl
  have h1 :
      (sampleRoundU x y h i ψ).ofLp (0, false, θ, false, q) =
        Complex.exp (Complex.I *
          ((if (h θ (x i) == y i) && q then Real.pi / N else 0 : ℝ) : ℂ)) *
          ψ.ofLp (0, false, θ, false, q) := by
    simp only [sampleRoundU, LinearIsometryEquiv.trans_apply, sampleLoadU, labelLoadV,
      evalClassifierU, phaseRotU, permUnitary_apply, permUnitary_symm_apply,
      diagPhaseUnitary_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Bool.false_xor, heval, Bool.xor_self]
  rw [h1]
  congr 3
  rw [correctness_eq_ite]
  cases q <;> by_cases hEq : h θ (x i) = y i <;> simp [hEq]

private lemma sampleRoundU_apply_other {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (i : Fin N) (ψ : EuclideanSpace ℂ (RegState N W))
    (hsupp : ∀ s : RegState N W, ¬ (s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false) → ψ.ofLp s = 0)
    (s : RegState N W) (hs : ¬ (s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false)) :
    (sampleRoundU x y h i ψ).ofLp s = 0 := by
  rcases s with ⟨xReg, yReg, θ, gReg, q⟩
  have hstep :
      (sampleRoundU x y h i ψ).ofLp (xReg, yReg, θ, gReg, q) =
        Complex.exp (Complex.I *
          ((if xor gReg (evalMatchBit x h (Equiv.swap (0 : Fin (N + 1)) i.succ xReg)
              (xor yReg (y i)) θ) && q
            then Real.pi / N else 0 : ℝ) : ℂ)) *
          ψ.ofLp (xReg, yReg, θ, gReg, q) := by
    have hxor_y : xor (xor yReg (y i)) (y i) = yReg := by
      cases yReg <;> cases y i <;> rfl
    have hxor_g : ∀ b : Bool, xor (xor gReg b) b = gReg := fun b ↦ by
      cases gReg <;> cases b <;> rfl
    simp only [sampleRoundU, LinearIsometryEquiv.trans_apply, sampleLoadU, labelLoadV,
      evalClassifierU, phaseRotU, permUnitary_apply, permUnitary_symm_apply,
      diagPhaseUnitary_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Equiv.swap_apply_self, hxor_y, hxor_g]
  rw [hstep, hsupp _ hs, mul_zero]

private lemma trainingPrefixU_initialSuperposition {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (k : ℕ) (hk : k ≤ N) :
    ∀ s : RegState N W,
      (trainingPrefixU x y h k hk (initialSuperposition N W)).ofLp s =
        if s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false then
          (if s.2.2.2.2 then
            Complex.exp (Complex.I *
              ((Real.pi *
                (∑ j ∈ univ.filter (fun j : Fin N ↦ (j : ℕ) < k),
                  correctness x y (h s.2.2.1) j) / N : ℝ) : ℂ))
          else 1) * ((Real.sqrt (2 * (W : ℝ)))⁻¹ : ℝ)
        else 0 := by
  induction k with
  | zero =>
      intro s
      simp [trainingPrefixU, initialSuperposition]
  | succ k ih =>
      intro s
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      have ih' := ih hk'
      rw [trainingPrefixU, LinearIsometryEquiv.trans_apply]
      by_cases hs : s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false
      · rcases s with ⟨xReg, yReg, θ, gReg, q⟩
        rcases hs with ⟨rfl, rfl, rfl⟩
        rw [sampleRoundU_apply_zero, ih']
        simp only [and_self, ↓reduceIte]
        cases q
        · simp
        · simp only [↓reduceIte, ← mul_assoc, ← Complex.exp_add]
          congr 2
          have hsum_split :
              ∑ j ∈ univ.filter (fun j : Fin N ↦ (j : ℕ) < k + 1), correctness x y (h θ) j =
                correctness x y (h θ) ⟨k, hk⟩ +
                  ∑ j ∈ univ.filter (fun j : Fin N ↦ (j : ℕ) < k), correctness x y (h θ) j := by
            have hfilt :
                (univ.filter fun j : Fin N ↦ (j : ℕ) < k + 1) =
                  insert ⟨k, hk⟩ (univ.filter fun j : Fin N ↦ (j : ℕ) < k) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
              omega
            rw [hfilt, Finset.sum_insert (by simp)]
          rw [hsum_split]
          push_cast
          ring
      · rw [sampleRoundU_apply_other x y h ⟨k, hk⟩ _ (fun t ht ↦ by rw [ih' t]; simp [ht]) s hs]
        simp [hs]

/-- Exact pre-measurement state produced by the quantum ensemble training circuit
(`main.tex:284-292`):
`(1 / √(2W)) ∑_θ |0⟩_X |0⟩_Y |θ⟩_H |0⟩_G (|0⟩_Q + e^{i π a_θ} |1⟩_Q)`. -/
theorem trainingCircuitU_initialSuperposition {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (s : RegState N W) :
    (trainingCircuitU x y h (initialSuperposition N W)).ofLp s =
      if s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false then
        (if s.2.2.2.2 then
          Complex.exp (Complex.I * ((Real.pi * accuracy x y (h s.2.2.1) : ℝ) : ℂ))
        else 1) * ((Real.sqrt (2 * (W : ℝ)))⁻¹ : ℝ)
      else 0 := by
  rw [trainingCircuitU, trainingPrefixU_initialSuperposition x y h N le_rfl s]
  have hfilt : (univ.filter fun j : Fin N ↦ (j : ℕ) < N) = univ := by
    ext j
    simp
  simp only [hfilt, accuracy_eq_sum_div, mul_div_assoc]

/-- Hadamard unitary acting on qubit `Q`, mapping `{|+⟩_Q, |-⟩_Q}` to `{|0⟩_Q, |1⟩_Q}`
(`main.tex:293-299`). -/
noncomputable def hadamardQU (N W : ℕ) :
    EuclideanSpace ℂ (RegState N W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RegState N W) :=
  { toFun := fun ψ ↦ WithLp.toLp 2 fun s ↦
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if s.2.2.2.2 then
          ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) -
            ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true)
        else
          ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) +
            ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true)
    map_add' := fun ψ₁ ψ₂ ↦ by
      ext ⟨a, b, c, d, q⟩
      cases q <;> simp <;> ring
    map_smul' := fun r ψ ↦ by
      ext ⟨a, b, c, d, q⟩
      cases q <;> simp <;> ring
    invFun := fun ψ ↦ WithLp.toLp 2 fun s ↦
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if s.2.2.2.2 then
          ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) -
            ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true)
        else
          ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) +
            ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true)
    left_inv := fun ψ ↦ by
      ext ⟨a, b, c, d, q⟩
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      cases q
      · simp only [↓reduceIte, Bool.false_eq_true]
        linear_combination ψ.ofLp (a, b, c, d, false) * h2
      · simp only [↓reduceIte, Bool.false_eq_true]
        linear_combination ψ.ofLp (a, b, c, d, true) * h2
    right_inv := fun ψ ↦ by
      ext ⟨a, b, c, d, q⟩
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      cases q
      · simp only [↓reduceIte, Bool.false_eq_true]
        linear_combination ψ.ofLp (a, b, c, d, false) * h2
      · simp only [↓reduceIte, Bool.false_eq_true]
        linear_combination ψ.ofLp (a, b, c, d, true) * h2
    norm_map' := fun ψ ↦ by
      have hsq :
          ‖WithLp.toLp 2 (fun s : RegState N W ↦
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              if s.2.2.2.2 then
                ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) -
                  ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true)
              else
                ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) +
                  ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦
          sum_congr rfl fun d _ ↦ ?_
        simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        set z₀ : ℂ := ψ.ofLp (a, b, c, d, false)
        set z₁ : ℂ := ψ.ofLp (a, b, c, d, true)
        have hpar : ‖z₀ - z₁‖ ^ 2 + ‖z₀ + z₁‖ ^ 2 = 2 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im]
          ring
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma hadamardQU_apply {N W : ℕ} (ψ : EuclideanSpace ℂ (RegState N W)) (s : RegState N W) :
    (hadamardQU N W ψ).ofLp s =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if s.2.2.2.2 then
          ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) -
            ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true)
        else
          ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, false) +
            ψ.ofLp (s.1, s.2.1, s.2.2.1, s.2.2.2.1, true) :=
  rfl

/-- Final quantum state after the training circuit and Hadamard rotation on `Q` (so computational
basis `q = true` corresponds to `|-⟩_Q` and `q = false` to `|+⟩_Q`). -/
noncomputable def quantumMeasuredState {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) : EuclideanSpace ℂ (RegState N W) :=
  hadamardQU N W (trainingCircuitU x y h (initialSuperposition N W))

theorem norm_quantumMeasuredState {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    ‖quantumMeasuredState x y h‖ = 1 := by
  rw [quantumMeasuredState, (hadamardQU N W).norm_map, (trainingCircuitU x y h).norm_map,
    norm_initialSuperposition]

theorem quantumMeasuredState_apply_minus {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (θ : Fin W) :
    (quantumMeasuredState x y h).ofLp (0, false, θ, false, true) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((1 : ℂ) - Complex.exp (Complex.I * ((Real.pi * accuracy x y (h θ) : ℝ) : ℂ))) *
          ((Real.sqrt (2 * (W : ℝ)))⁻¹ : ℝ)) := by
  rw [quantumMeasuredState, hadamardQU_apply]
  simp only [↓reduceIte, trainingCircuitU_initialSuperposition, and_self, Bool.false_eq_true,
    one_mul]
  ring

theorem quantumMeasuredState_apply_other {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (s : RegState N W)
    (hs : ¬ (s.1 = 0 ∧ s.2.1 = false ∧ s.2.2.2.1 = false)) :
    (quantumMeasuredState x y h).ofLp s = 0 := by
  rcases s with ⟨a, b, c, d, q⟩
  rw [quantumMeasuredState, hadamardQU_apply]
  have h0 := trainingCircuitU_initialSuperposition x y h (a, b, c, d, false)
  have h1 := trainingCircuitU_initialSuperposition x y h (a, b, c, d, true)
  simp only [hs, ↓reduceIte] at h0 h1
  cases q <;> simp [h0, h1]

theorem norm_sq_quantumMeasuredState_minus {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (θ : Fin W) :
    ‖(quantumMeasuredState x y h).ofLp (0, false, θ, false, true)‖ ^ 2 =
      Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / W := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  rw [quantumMeasuredState_apply_minus, norm_mul, norm_mul, mul_pow, mul_pow,
    norm_one_sub_exp_I_mul_sq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (W : ℝ))]
  field_simp [hWpos.ne']
  ring

/-- Normalization constant `χ = ∑_{ϑ=1}^W sin²(π a_ϑ / 2)` from Theorem 3.1 (`main.tex:319`). -/
noncomputable def quantumChi {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) : ℝ :=
  ∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2

theorem quantumChi_eq_sum {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    quantumChi x y h = ∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 := by
  rfl

theorem quantumChi_nonneg {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    0 ≤ quantumChi x y h :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem quantumChi_le_card {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    quantumChi x y h ≤ W := by
  calc
    quantumChi x y h ≤ ∑ _θ : Fin W, (1 : ℝ) :=
      sum_le_sum fun θ _ ↦ Real.sin_sq_le_one _
    _ = W := by simp

theorem quantumChi_of_negationPairing {N W : ℕ} [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h) :
    quantumChi x y h = (W : ℝ) / 2 :=
  sum_sin_sq_accuracy_of_negationPairing hp

/-- Single-trial measurement outcome of the quantum ensemble algorithm: measure the post-Hadamard
state in the computational basis via `Cslib.Quantum.measure`, accepting and outputting `θ` on
register `H` when `Q` yields `|-⟩_Q` (`q = true`), and rejecting (`none`) on `|+⟩_Q`. -/
noncomputable def quantumSingleStep {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) : PMF (Option (Fin W)) :=
  (Cslib.Quantum.measure (quantumMeasuredState x y h)
    (norm_quantumMeasuredState x y h)).map fun s ↦
    if s.2.2.2.2 then some s.2.2.1 else none

theorem quantumSingleStep_some {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (θ : Fin W) :
    quantumSingleStep x y h (some θ) =
      ENNReal.ofReal (Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / W) := by
  classical
  rw [quantumSingleStep, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (0, false, θ, false, true)]
  · simp [norm_sq_quantumMeasuredState_minus]
  · intro s _ hs
    rcases s with ⟨a, b, c, d, q⟩
    by_cases hcond : a = 0 ∧ b = false ∧ d = false
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      cases q
      · simp
      · have hne : c ≠ θ := by
          intro hEq
          subst hEq
          exact hs rfl
        simp [hne.symm]
    · have hzero := quantumMeasuredState_apply_other x y h (a, b, c, d, q) hcond
      simp [hzero]
  · simp

theorem quantumSingleStep_some_toReal {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (θ : Fin W) :
    (quantumSingleStep x y h (some θ)).toReal =
      Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / W := by
  rw [quantumSingleStep_some, ENNReal.toReal_ofReal (by positivity)]

theorem quantumSingleStep_acceptProb {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    acceptProb (quantumSingleStep x y h) = ENNReal.ofReal (quantumChi x y h / W) := by
  rw [acceptProb_eq_tsum, tsum_fintype]
  simp_rw [quantumSingleStep_some]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), quantumChi, Finset.sum_div]

theorem quantumSingleStep_none_toReal {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    (quantumSingleStep x y h none).toReal = 1 - quantumChi x y h / W := by
  have h1 := step_none_add_acceptProb (quantumSingleStep x y h)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (step_none_ne_top _) (acceptProb_ne_top _), ENNReal.toReal_one,
    quantumSingleStep_acceptProb,
    ENNReal.toReal_ofReal (div_nonneg (quantumChi_nonneg x y h) (Nat.cast_nonneg W))] at h2
  linarith

theorem quantumSingleStep_none_lt_one {N W : ℕ} [NeZero W] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hchi : 0 < quantumChi x y h) :
    quantumSingleStep x y h none < 1 := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  apply step_none_lt_one_of_acceptProb_pos
  rw [quantumSingleStep_acceptProb]
  exact ENNReal.ofReal_pos.mpr (div_pos hchi hWpos)

/-- Post-selected output distribution of the quantum ensemble classifier (repeating until `|-⟩_Q`
is measured) (`main.tex:299-303`). -/
noncomputable def quantumOutputPMF {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) : PMF (Fin W) :=
  rejectionPMF (quantumSingleStep x y h) (quantumSingleStep_none_lt_one hchi)

theorem quantumOutputPMF_apply {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) (θ : Fin W) :
    quantumOutputPMF x y h hchi θ =
      quantumSingleStep x y h (some θ) / (1 - quantumSingleStep x y h none) :=
  rejectionPMF_apply (quantumSingleStep x y h) (quantumSingleStep_none_lt_one hchi) θ

/-- **Theorem 3.1 (``, Part 1, `main.tex:315-321`)**: The quantum ensemble
classifier outputs weak learner `θ` with probability `sin²(π a_θ / 2) / χ`. -/
theorem thm_quant_output_prob {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) (θ : Fin W) :
    (quantumOutputPMF x y h hchi θ).toReal =
      Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / quantumChi x y h := by
  have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  rw [quantumOutputPMF, rejectionPMF_toReal, quantumSingleStep_some_toReal,
    quantumSingleStep_none_toReal]
  have hsub : 1 - (1 - quantumChi x y h / W) = quantumChi x y h / W := by ring
  rw [hsub]
  field_simp [hWne, hchi.ne']

/-- **Theorem 3.1 (``, Part 2a, `main.tex:342-343`)**: Under negation pairing,
the post-selection failure probability is exactly `1 / 2` (and hence at most `3 / 4`), so the
expected number of repetitions is exactly `2`. -/
theorem thm_quant_postselect_fail_eq_half {N W : ℕ} [NeZero N] [NeZero W] {x : Fin N → X}
    {y : Fin N → Bool} {h : Fin W → X → Bool} (hp : HasNegationPairing h) :
    (quantumSingleStep x y h none).toReal = 1 / 2 := by
  have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  rw [quantumSingleStep_none_toReal, quantumChi_of_negationPairing hp]
  field_simp [hWne]
  ring

theorem thm_quant_postselect_fail_le {N W : ℕ} [NeZero N] [NeZero W] {x : Fin N → X}
    {y : Fin N → Bool} {h : Fin W → X → Bool} (hp : HasNegationPairing h) :
    (quantumSingleStep x y h none).toReal ≤ 3 / 4 := by
  rw [thm_quant_postselect_fail_eq_half hp]
  norm_num

theorem thm_quant_expected_trials {N W : ℕ} [NeZero N] [NeZero W] {x : Fin N → X}
    {y : Fin N → Bool} {h : Fin W → X → Bool} (hp : HasNegationPairing h) :
    expectedTrials (quantumSingleStep x y h)
      (quantumSingleStep_none_lt_one (by
        rw [quantumChi_of_negationPairing hp]
        exact div_pos (Nat.cast_pos.mpr (NeZero.pos W)) (by norm_num))) = 2 := by
  rw [expectedTrials_eq, thm_quant_postselect_fail_eq_half hp]
  norm_num

/-- **Theorem 3.1 (``, Part 2b, `main.tex:322`)**: Assuming each elementary unitary
takes constant time `c`, the expected training time of any family of negation-paired instances is
`O(N)`. -/
theorem thm_quant_expected_time_isBigO {c : ℝ} (hc : 0 ≤ c)
    (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (x : ∀ N, Fin N → X) (y : ∀ N, Fin N → Bool) (h : ∀ N, Fin (W N) → X → Bool)
    (hp : ∀ N, HasNegationPairing (h N)) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦
        if hN : N = 0 then (0 : ℝ)
        else
          have : NeZero N := ⟨hN⟩
          have hchi : 0 < quantumChi (x N) (y N) (h N) := by
            rw [quantumChi_of_negationPairing (hp N)]
            exact div_pos (Nat.cast_pos.mpr (NeZero.pos (W N))) (by norm_num)
          expectedTrials (quantumSingleStep (x N) (y N) (h N))
            (quantumSingleStep_none_lt_one hchi) *
            (c * (quantumTrialGateCount N : ℝ)))
      (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨18 * c, Filter.eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩⟩
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  simp only [hN0, ↓reduceDIte]
  have : NeZero N := ⟨hN0⟩
  rw [thm_quant_expected_trials (hp N), quantumTrialGateCount]
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- **Theorem 3.1 (``, Part 3, `main.tex:323-328`)**: The probability that the
post-selected classifier classifies an unknown input `x_new` as `1` (`true`) is
`(1 / χ) ∑_{θ : h_θ(x_new) = 1} sin²(π a_θ / 2)`. -/
theorem thm_quant_classify_prob {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) (x_new : X) :
    ∑ θ ∈ univ.filter (fun θ : Fin W ↦ h θ x_new = true),
        (quantumOutputPMF x y h hchi θ).toReal =
      (1 / quantumChi x y h) *
        ∑ θ ∈ univ.filter (fun θ : Fin W ↦ h θ x_new = true),
          Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 := by
  simp_rw [thm_quant_output_prob x y h hchi, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

/-- Post-selected state with register `H` kept in superposition and `h_θ(x_new)` reversibly
computed into an output qubit `O` (`main.tex:305-311`). -/
noncomputable def deferredOutputState {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (x_new : X) : EuclideanSpace ℂ (Fin W × Bool) :=
  WithLp.toLp 2 fun p ↦
    if p.2 = h p.1 x_new then
      (((Real.sqrt (quantumChi x y h / W))⁻¹ : ℝ) : ℂ) *
        (quantumMeasuredState x y h).ofLp (0, false, p.1, false, true)
    else 0

theorem norm_deferredOutputState {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) (x_new : X) :
    ‖deferredOutputState x y h x_new‖ = 1 := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hpos : 0 < quantumChi x y h / W := div_pos hchi hWpos
  have hsq : ‖deferredOutputState x y h x_new‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [deferredOutputState, Fintype.sum_prod_type]
    have hinner : ∀ θ : Fin W,
        ∑ b : Bool,
          ‖if b = h θ x_new then
            (((Real.sqrt (quantumChi x y h / W))⁻¹ : ℝ) : ℂ) *
              (quantumMeasuredState x y h).ofLp (0, false, θ, false, true)
          else 0‖ ^ 2 =
          (quantumChi x y h / W)⁻¹ *
            (Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / W) := by
      intro θ
      rw [Finset.sum_eq_single (h θ x_new) (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp only [↓reduceIte, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt hpos.le, norm_sq_quantumMeasuredState_minus]
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_div]
    change (quantumChi x y h / W)⁻¹ * (quantumChi x y h / W) = 1
    exact inv_mul_cancel₀ hpos.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (deferredOutputState x y h x_new)])

/-- **Deferred-measurement equivalence (`main.tex:305-311`)**: Measuring register `H` after
post-selection gives the exact same output distribution on the classification qubit `O` as keeping
`H` in superposition, reversibly computing `h_θ(x_new)` into `O`, and measuring `O` alone. -/
theorem deferred_measurement_equiv {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) (x_new : X) :
    ((Cslib.Quantum.measure (deferredOutputState x y h x_new)
        (norm_deferredOutputState x y h hchi x_new)).map Prod.snd true).toReal =
      ∑ θ ∈ univ.filter (fun θ : Fin W ↦ h θ x_new = true),
        (quantumOutputPMF x y h hchi θ).toReal := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hpos : 0 < quantumChi x y h / W := div_pos hchi hWpos
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hinner :
      (∑ x_1 : Fin W, ∑ y_1 : Bool,
        if true = (x_1, y_1).2 then
          Cslib.Quantum.measure (deferredOutputState x y h x_new)
            (norm_deferredOutputState x y h hchi x_new) (x_1, y_1)
        else 0) =
        ∑ θ : Fin W,
          ENNReal.ofReal
            (if h θ x_new = true then
              Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / quantumChi x y h
            else 0) := by
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_eq_single true (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp only [↓reduceIte, Cslib.Quantum.measure_apply, deferredOutputState]
    by_cases hEq : h θ x_new = true
    · simp only [hEq, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt hpos.le, norm_sq_quantumMeasuredState_minus]
      congr 1
      field_simp [hWpos.ne', hchi.ne']
    · simp [hEq]
  have htoReal :
      ((∑ x_1 : Fin W, ∑ y_1 : Bool,
        if true = (x_1, y_1).2 then
          Cslib.Quantum.measure (deferredOutputState x y h x_new)
            (norm_deferredOutputState x y h hchi x_new) (x_1, y_1)
        else 0) : ℝ≥0∞).toReal =
        (∑ θ : Fin W,
          ENNReal.ofReal
            (if h θ x_new = true then
              Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 / quantumChi x y h
            else 0)).toReal :=
    congrArg ENNReal.toReal hinner
  convert htoReal using 1
  · congr 1
    refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases hb : true = b <;> simp [hb]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ by split_ifs <;> positivity),
      ENNReal.toReal_ofReal (sum_nonneg fun θ _ ↦ by split_ifs <;> positivity),
      ← Finset.sum_filter]
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [thm_quant_output_prob]

/-- **Remark 3.2 (`main.tex:331-337`)**: The quantum selection weight `sin²(π a / 2)` is not
proportional to the accuracy `a` on `[0, 1]` (unlike what was claimed in Schuld–Petruccione 2018
and Abbas–Schuld–Petruccione 2020). -/
theorem remark_sin_sq_not_proportional :
    ¬ ∃ c : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, Real.sin (Real.pi * a / 2) ^ 2 = c * a := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 (by constructor <;> norm_num)
  have h13 := hc (1 / 3) (by constructor <;> norm_num)
  have hs1 : Real.sin (Real.pi * 1 / 2) ^ 2 = 1 := by
    rw [mul_one, Real.sin_pi_div_two]
    norm_num
  have hs13 : Real.sin (Real.pi * (1 / 3) / 2) ^ 2 = 1 / 4 := by
    have harg : Real.pi * (1 / 3) / 2 = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_div_six]
    norm_num
  linarith

/-- Intended-domain joint non-vacuity witness for Theorem 3.1: on a non-degenerate 3-sample
dataset in `ℝ` with 2 distinct negation-paired classifiers, all hypotheses of Theorem 3.1 hold
jointly and yield non-trivial output probabilities `3/4` and `1/4`. -/
theorem thm_quant_nonvacuity :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Bool) (h : Fin 2 → ℝ → Bool),
      Function.Injective x ∧ Function.Injective h ∧ HasNegationPairing h ∧
        ∃ hchi : 0 < quantumChi x y h,
          (quantumOutputPMF x y h hchi 0).toReal = 3 / 4 ∧
          (quantumOutputPMF x y h hchi 1).toReal = 1 / 4 := by
  let x : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 3 → Bool := ![false, false, true]
  let h : Fin 2 → ℝ → Bool := fun θ _ ↦ θ == 1
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hh : Function.Injective h := by
    intro a b hab
    have h0 := congrFun hab 0
    fin_cases a <;> fin_cases b <;> simp [h] at h0 ⊢
  have hp : HasNegationPairing h :=
    hasNegationPairing_of_perm (Equiv.swap 0 1) fun θ _ ↦ by fin_cases θ <;> rfl
  have ha0 : accuracy x y (h 0) = 2 / 3 := by
    rw [accuracy_eq_sum_div]
    simp only [Fin.sum_univ_three, correctness_eq_ite, y, h]
    norm_num
  have ha1 : accuracy x y (h 1) = 1 / 3 := by
    rw [accuracy_eq_sum_div]
    simp only [Fin.sum_univ_three, correctness_eq_ite, y, h]
    norm_num
  have hchi : quantumChi x y h = 1 := by
    rw [quantumChi_of_negationPairing hp]
    norm_num
  have hchi_pos : 0 < quantumChi x y h := by linarith
  refine ⟨x, y, h, hx, hh, hp, hchi_pos, ?_, ?_⟩
  · rw [thm_quant_output_prob, ha0, hchi, div_one]
    have harg : Real.pi * (2 / 3) / 2 = Real.pi / 3 := by ring
    rw [harg, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · rw [thm_quant_output_prob, ha1, hchi, div_one]
    have harg : Real.pi * (1 / 3) / 2 = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_div_six]
    norm_num

end QuantumCircuit

end Papers.arxiv_2102_00949
