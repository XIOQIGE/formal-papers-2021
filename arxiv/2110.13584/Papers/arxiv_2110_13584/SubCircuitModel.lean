module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Clinton, Johannes Bausch, Joel
   Klassen, Toby Cubitt, "Phase Estimation of Local Hamiltonians on NISQ Hardware",
   arXiv:2110.13584, https://arxiv.org/abs/2110.13584. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Circuit Model, Depolarizing Noise, and Runtime Bounds

This module formalizes Section 2.1 (`subsec:error-models`), Section 4.2 (`subsec:runtime`),
and the analytical Fermi-Hubbard resource formulas of Section 4.3 (`subsec:numerics`) of
Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt,
*Phase Estimation of Local Hamiltonians on NISQ Hardware* (`arXiv:2110.13584`).

## Main definitions

* `Papers.arxiv_2110_13584.pauliX`, `pauliY`, `pauliZ`, `twoQubitZZ`: single-qubit Pauli
  operators and the two-qubit `Z ⊗ Z` interaction Hamiltonian.
* `Papers.arxiv_2110_13584.twoQubitPulse`: variable-time two-qubit unitary
  `v(t) = exp (i t h)`.
* `Papers.arxiv_2110_13584.SubCircuitLayer`, `SubCircuit`: alternating layers of arbitrary
  single-qubit unitaries and disjoint variable-time two-qubit pulses (`def:short-pulse-circuit`).
* `Papers.arxiv_2110_13584.SubCircuit.cost`: physical run-time `𝒯(C)` (`def:time-cost`).
* `Papers.arxiv_2110_13584.depolarizingNoiseLayer`: per-layer depolarizing channel
  (`eq:noise-channel`).

## Main results

* `Papers.arxiv_2110_13584.cnot_eq_phase_singleQubit_zzPulse`: exact equivalence of `CNOT`
  to `exp (-i (π / 4) Z Z)` up to single-qubit unitaries and global phase (`main.tex:289`).
* `Papers.arxiv_2110_13584.isDensityMatrix_depolarizingNoiseLayer`: the depolarizing noise
  channel preserves `Cslib.Quantum.IsDensityMatrix` (`eq:noise-channel`).
* `Papers.arxiv_2110_13584.observable_error_le_of_mixture`: stochastic observable error bound
  for `0 ≤ O ≤ I` (`main.tex:335`).
* `Papers.arxiv_2110_13584.one_sub_prod_le_one_sub_rpow_volume` and
  `Papers.arxiv_2110_13584.stochastic_noise_bound_iff`: circuit-volume noise bound and its
  logarithmic inversion (`eq:stoch-noise-bound`, `main.tex:341-346`), together with
  `Papers.arxiv_2110_13584.counterexample_pulse_gt_one_rpow_bound` showing that unit-bounded
  layer pulse times (`|t^l| ≤ 1`) are required in the intermediate Bernoulli step.
* `Papers.arxiv_2110_13584.asymptotic_trotter_cost_delta` and
  `Papers.arxiv_2110_13584.asymptotic_trotter_cost_eps`: asymptotic sub-circuit Trotter
  runtime scaling (`eq:time-cost-delta`, `eq:time-cost`, `main.tex:712-716`).
* `Papers.arxiv_2110_13584.fermiHubbard_compact_localControl_qubits`,
  `Papers.arxiv_2110_13584.fermiHubbard_spectral_rescaling`, and
  `Papers.arxiv_2110_13584.fermiHubbard_standard_trotter_layer_cost`: analytical 2D spin
  Fermi-Hubbard resource formulas (`subsec:numerics`, `fig:connectivity`).
-/

public section

namespace Papers.arxiv_2110_13584

open Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### Pauli matrices and two-qubit interaction pulses -/

/-- Single-qubit Pauli `X` matrix indexed by `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def pauliX : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = !c then 1 else 0

/-- Single-qubit Pauli `Y` matrix indexed by `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = false ∧ c = true then -Complex.I
    else if b = true ∧ c = false then Complex.I
    else 0

/-- Single-qubit Pauli `Z` matrix indexed by `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def pauliZ : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = c then (if b then -1 else 1) else 0

/-- Two-qubit `Z ⊗ Z` interaction Hamiltonian on `Fin 2 → Bool`. -/
def twoQubitZZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 = x 1 then 1 else -1

@[simp]
theorem pauliX_apply (b c : Bool) : pauliX b c = if b = !c then 1 else 0 := by
  simp only [pauliX, Matrix.of_apply]

@[simp]
theorem pauliY_apply (b c : Bool) :
    pauliY b c =
      if b = false ∧ c = true then -Complex.I
      else if b = true ∧ c = false then Complex.I
      else 0 := by
  simp only [pauliY, Matrix.of_apply]

@[simp]
theorem pauliZ_apply (b c : Bool) :
    pauliZ b c = if b = c then (if b then -1 else 1) else 0 := by
  simp only [pauliZ, Matrix.of_apply]

@[simp]
theorem twoQubitZZ_apply (x y : Fin 2 → Bool) :
    twoQubitZZ x y = if x = y then (if x 0 = x 1 then 1 else -1) else 0 := by
  simp only [twoQubitZZ, Matrix.diagonal_apply]

/-- `pauliX` is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliZ` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliZ` squares to the identity. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `twoQubitZZ` is Hermitian. -/
theorem twoQubitZZ_isHermitian : twoQubitZZ.IsHermitian := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases h01 : x 0 = x 1 <;> simp [Matrix.conjTranspose_apply, h01]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

/-- The matrix exponential `exp (i t H)` of a real multiple of `i` times a Hermitian matrix is
unitary. -/
theorem expI_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  have hstar :
      star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
        NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      hH.eq, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul,
      neg_smul]
  rw [Matrix.mem_unitaryGroup_iff', hstar, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

/-- Variable-time two-qubit unitary pulse `v(t) = exp (i t h)` generated by a two-qubit Hermitian
interaction Hamiltonian `h` (`def:short-pulse-circuit`, `main.tex:285`). -/
noncomputable def twoQubitPulse (h : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (hh : h.IsHermitian) (t : ℝ) : Gate 2 :=
  ⟨NormedSpace.exp ((Complex.I * (t : ℂ)) • h), expI_mem_unitaryGroup h hh t⟩

/-- Explicit diagonal entries of the `Z ⊗ Z` pulse `exp (i t Z Z)`. -/
theorem twoQubitPulse_zz_apply (t : ℝ) (x y : Fin 2 → Bool) :
    (twoQubitPulse twoQubitZZ twoQubitZZ_isHermitian t : Matrix _ _ ℂ) x y =
      if x = y then
        Complex.exp (Complex.I * (t : ℂ) * (if x 0 = x 1 then 1 else -1))
      else 0 := by
  have hsmul :
      (Complex.I * (t : ℂ)) • twoQubitZZ =
        Matrix.diagonal fun z : Fin 2 → Bool ↦
          Complex.I * (t : ℂ) * (if z 0 = z 1 then 1 else -1) := by
    ext a b
    by_cases hab : a = b <;> simp [twoQubitZZ, hab]
  change (NormedSpace.exp ((Complex.I * (t : ℂ)) • twoQubitZZ)) x y = _
  rw [hsmul, Matrix.exp_diagonal]
  simp only [Matrix.diagonal_apply, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

/-- Single-qubit placement embedding of wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp]
theorem singleWire_apply {n : ℕ} (i : Fin n) (x : Fin 1) : singleWire i x = i := by
  rfl

/-- Single-qubit phase rotation `exp (i θ Z)` as a 1-qubit gate on `Fin 1 → Bool`. -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool ↦
      Complex.exp (Complex.I * (θ : ℂ) * (if x 0 then -1 else 1)),
    by
      rw [Matrix.mem_unitaryGroup_iff']
      ext x y
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.sum_eq_single x]
        · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, ite_true, Complex.star_def, ← Complex.exp_conj]
          cases hx0 : x 0
          · simp only [Bool.false_eq_true, ite_false, map_mul, Complex.conj_I,
              Complex.conj_ofReal, map_one, ← Complex.exp_add]
            rw [show -Complex.I * (θ : ℂ) * 1 + Complex.I * (θ : ℂ) * 1 = 0 by ring,
              Complex.exp_zero]
          · simp only [ite_true, map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg,
              map_one, ← Complex.exp_add]
            rw [show -Complex.I * (θ : ℂ) * -1 + Complex.I * (θ : ℂ) * -1 = 0 by ring,
              Complex.exp_zero]
        · intro b _ hbx
          simp [hbx]
        · intro hx
          exact (hx (Finset.mem_univ x)).elim
      · simp only [hxy, ite_false]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hbx : b = x
        · subst hbx; simp [hxy]
        · simp [hbx]⟩

/-- Exact sub-circuit equivalence of `CNOT` to `exp (-i (π / 4) Z Z)` up to single-qubit unitaries
and a global phase `exp (-i π / 4)` (`main.tex:289`). -/
theorem cnot_eq_phase_singleQubit_zzPulse :
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        ((place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ) *
          (place (singleWire (0 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
          (place (singleWire (1 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
          (twoQubitPulse twoQubitZZ twoQubitZZ_isHermitian (-(Real.pi / 4))).1 *
          (place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ)) := by
  -- First compute the diagonal middle product:
  -- `e^{-iπ/4} (R_z(π/4) ⊗ R_z(π/4)) e^{-i(π/4) ZZ} = CZ`
  have hcz :
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        ((place (singleWire (0 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
          (place (singleWire (1 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
          (twoQubitPulse twoQubitZZ twoQubitZZ_isHermitian (-(Real.pi / 4))).1) =
        Matrix.diagonal fun x : Fin 2 → Bool ↦ if x 0 && x 1 then -1 else 1 := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
      twoQubitPulse_zz_apply]
    have hp0 : ∀ a b : Fin 2 → Bool,
        (place (singleWire (0 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) a b =
          if a = b then
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (if a 0 then -1 else 1))
          else 0 := by
      intro a b
      rw [place_apply]
      by_cases hab : a = b
      · subst hab
        simp [rzGate]
      · split_ifs with hcond
        · simp only [rzGate, Matrix.diagonal_apply]
          have h0 : a ∘ singleWire (0 : Fin 2) ≠ b ∘ singleWire (0 : Fin 2) := by
            intro heq
            apply hab
            ext j
            fin_cases j
            · exact congrFun heq 0
            · exact hcond 1 (by rintro ⟨i, hi⟩; simp at hi)
          simp [h0]
        · rfl
    have hp1 : ∀ a b : Fin 2 → Bool,
        (place (singleWire (1 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) a b =
          if a = b then
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (if a 1 then -1 else 1))
          else 0 := by
      intro a b
      rw [place_apply]
      by_cases hab : a = b
      · subst hab
        simp [rzGate]
      · split_ifs with hcond
        · simp only [rzGate, Matrix.diagonal_apply]
          have h1 : a ∘ singleWire (1 : Fin 2) ≠ b ∘ singleWire (1 : Fin 2) := by
            intro heq
            apply hab
            ext j
            fin_cases j
            · exact hcond 0 (by rintro ⟨i, hi⟩; simp at hi)
            · exact congrFun heq 0
          simp [h1]
        · rfl
    simp_rw [hp0, hp1]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp only [ite_true]
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp only [Bool.false_and, Bool.true_and,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
          · convert Complex.exp_zero using 2; push_cast; ring
          · convert Complex.exp_zero using 2; push_cast; ring
          · convert Complex.exp_zero using 2; push_cast; ring
          · have hpi :
                -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
                  (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * -1 +
                    Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * -1 +
                    Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) * 1) =
                  -(Real.pi * Complex.I) := by
              push_cast; ring
            rw [hpi, Complex.exp_neg, Complex.exp_pi_mul_I]
            norm_num
        · intro b _ hbx; simp [hbx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro b _ hbx; simp [hbx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    · simp only [hxy, ite_false]
      have hzero : ∀ b : Fin 2 → Bool,
          (∑ c : Fin 2 → Bool,
            (if x = c then
                Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (if x 0 then -1 else 1))
              else 0) *
              if c = b then
                Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (if c 1 then -1 else 1))
              else 0) *
            (if b = y then
              Complex.exp
                (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) * (if b 0 = b 1 then 1 else -1))
            else 0) = 0 := by
        intro b
        by_cases hby : b = y
        · subst hby
          have hinner :
              ∑ c : Fin 2 → Bool,
                (if x = c then
                    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (if x 0 then -1 else 1))
                  else 0) *
                  (if c = b then
                    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (if c 1 then -1 else 1))
                  else 0) = 0 := by
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            by_cases hxc : x = c
            · subst hxc; simp [hxy]
            · simp [hxc]
          rw [hinner, zero_mul]
        · simp [hby]
      rw [Finset.sum_eq_zero fun b _ ↦ hzero b, mul_zero]
  -- Now conjugate `CZ` by `I ⊗ H` to obtain `CNOT`.
  have hsmul_assoc :
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
        ((place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ) *
          (place (singleWire (0 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
          (place (singleWire (1 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
          (twoQubitPulse twoQubitZZ twoQubitZZ_isHermitian (-(Real.pi / 4))).1 *
          (place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ)) =
        (place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ) *
          (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
            ((place (singleWire (0 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
              (place (singleWire (1 : Fin 2)) (rzGate (Real.pi / 4)) : Matrix _ _ ℂ) *
              (twoQubitPulse twoQubitZZ twoQubitZZ_isHermitian (-(Real.pi / 4))).1)) *
          (place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hsmul_assoc, hcz]
  have hH : ∀ a b : Fin 2 → Bool,
      (place (singleWire (1 : Fin 2)) Gate.hadamard : Matrix _ _ ℂ) a b =
        if a 0 = b 0 then
          (if a 1 && b 1 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro a b
    rw [place_apply, Gate.hadamard_apply]
    have hiff :
        (∀ j : Fin 2, (¬∃ i : Fin 1, singleWire (1 : Fin 2) i = j) → a j = b j) ↔
          a 0 = b 0 := by
      constructor
      · intro h
        exact h 0 (by rintro ⟨i, hi⟩; simp at hi)
      · intro h0 j hj
        fin_cases j
        · exact h0
        · exact (hj ⟨0, rfl⟩).elim
    rw [if_congr hiff rfl rfl]
    simp only [Function.comp_apply, singleWire_apply]
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext x y
  simp only [Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, hH]
  -- Rewrite sums over `Fin 2 → Bool` explicitly using `Fin 2` coordinates
  have heq_fn : ∀ u v : Fin 2 → Bool, u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := fun u v ↦
    ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℂ,
      ∑ z : Fin 2 → Bool, f z =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z ↦ (z 0, z 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun z ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by cases p; rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
    ring
  rw [hsum2]
  simp_rw [hsum2]
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
  rw [hx, hy]
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [sq, hsqrt]
  have hcnot_val : ∀ a b : Bool,
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
        (by intro z; ext i; fin_cases i <;> simp)) ![a, b] = ![a, b ^^ a] := by
    intro a b
    ext i
    change Function.update (![a, b] : Fin 2 → Bool) 1 ((![a, b] : Fin 2 → Bool) 1 ^^
      (![a, b] : Fin 2 → Bool) 0) i = _
    fin_cases i <;> simp
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp only [hcnot_val, heq_fn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      Bool.true_eq_false, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      and_self, and_false, false_and, ite_true, ite_false, mul_zero, zero_mul, add_zero,
      zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg] <;>
    ring_nf
  all_goals (rw [hsq2]; norm_num)

/-! ### Sub-circuit pulse sequences and run-time (`def:short-pulse-circuit`, `def:time-cost`) -/

/-- A single variable-time two-qubit pulse acting on an ordered pair of distinct qubits
`wires : Fin 2 ↪ Fin n` for pulse duration `time`. -/
@[ext]
structure TwoQubitPulseSpec (n : ℕ) where
  /-- The ordered pair of distinct qubits coupled by the pulse. -/
  wires : Fin 2 ↪ Fin n
  /-- Interaction pulse duration `t_{ij}^l`. -/
  time : ℝ

/-- One alternating layer `U_l V_l` of a sub-circuit pulse-sequence on `n` qubits with hardware
connectivity `I ⊆ Fin n × Fin n` and minimum switching time `tMin`
(`def:short-pulse-circuit`, `main.tex:284-287`). -/
@[ext]
structure SubCircuitLayer (n : ℕ) (I : Set (Fin n × Fin n)) (tMin : ℝ) where
  /-- Single-qubit unitary gate `u_i^l` on each qubit `i ∈ Fin n`. -/
  singleQubit : Fin n → Gate 1
  /-- List of variable-time two-qubit pulses `Γ_l`. -/
  pulses : List (TwoQubitPulseSpec n)
  /-- Every interacting pair belongs to the hardware interaction graph `I`. -/
  interactions_mem : ∀ p ∈ pulses, (p.wires 0, p.wires 1) ∈ I
  /-- Pulses in a single layer act on pairwise disjoint qubit pairs. -/
  pulses_disjoint : pulses.Pairwise fun p q ↦ Disjoint (Set.range p.wires) (Set.range q.wires)
  /-- Every pulse duration meets the minimum switching time `tMin`. -/
  times_ge_min : ∀ p ∈ pulses, tMin ≤ p.time

/-- A sub-circuit pulse-sequence `C = ∏_{l=1}^L U_l V_l` (`def:short-pulse-circuit`,
`main.tex:284-287`). -/
@[ext]
structure SubCircuit (n : ℕ) (I : Set (Fin n × Fin n)) (tMin : ℝ) where
  /-- Ordered list of alternating layers `(U_l, V_l)`. -/
  layers : List (SubCircuitLayer n I tMin)

/-- Single-qubit layer unitary `U_l = ∏_{i ∈ Q} u_i^l`. -/
noncomputable def SubCircuitLayer.singleLayerUnitary {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (L : SubCircuitLayer n I tMin) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (List.finRange n).foldl (fun acc i ↦ place (singleWire i) (L.singleQubit i) * acc) 1

/-- Two-qubit interaction layer unitary `V_l = ∏_{ij ∈ Γ_l} v_{ij}(t_{ij}^l)` generated by the
fixed two-qubit interaction Hamiltonian `h`. -/
noncomputable def SubCircuitLayer.interactionLayerUnitary {n : ℕ} {I : Set (Fin n × Fin n)}
    {tMin : ℝ} (h : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (hh : h.IsHermitian)
    (L : SubCircuitLayer n I tMin) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  L.pulses.foldl (fun acc p ↦ place p.wires (twoQubitPulse h hh p.time) * acc) 1

/-- Full unitary `U_l V_l` of one sub-circuit layer. -/
noncomputable def SubCircuitLayer.unitary {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (h : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (hh : h.IsHermitian)
    (L : SubCircuitLayer n I tMin) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  L.singleLayerUnitary * L.interactionLayerUnitary h hh

/-- Total unitary `∏_l U_l V_l` implemented by a sub-circuit pulse-sequence. -/
noncomputable def SubCircuit.unitary {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (h : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (hh : h.IsHermitian)
    (C : SubCircuit n I tMin) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  C.layers.foldl (fun acc L ↦ L.unitary h hh * acc) 1

/-- Layer pulse duration `|t^l| := max_{ij ∈ Γ_l} |t_{ij}^l|` (taking `0` on an empty pulse
layer), matching `main.tex:301` and `def:time-cost` (`main.tex:305-310`). -/
def SubCircuitLayer.layerCost {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (L : SubCircuitLayer n I tMin) : ℝ :=
  L.pulses.foldl (fun acc p ↦ max acc |p.time|) 0

/-- Physical run-time `𝒯(C) := ∑_l max_{ij ∈ Γ_l} |t_{ij}^l|` of a sub-circuit pulse-sequence
(`def:time-cost`, `main.tex:305-310`). -/
def SubCircuit.cost {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (C : SubCircuit n I tMin) : ℝ :=
  (C.layers.map SubCircuitLayer.layerCost).sum

private theorem foldl_max_ge_init {n : ℕ} (l : List (TwoQubitPulseSpec n)) (a : ℝ) :
    a ≤ l.foldl (fun acc p ↦ max acc |p.time|) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a |p.time|) (ih (max a |p.time|))

private theorem foldl_max_ge_mem {n : ℕ} {l : List (TwoQubitPulseSpec n)} {p : TwoQubitPulseSpec n}
    (hp : p ∈ l) (a : ℝ) :
    |p.time| ≤ l.foldl (fun acc q ↦ max acc |q.time|) a := by
  induction l generalizing a with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_trans (le_max_right a |p.time|) (foldl_max_ge_init qs _)
    · exact ih hmem (max a |q.time|)

private theorem foldl_max_le {n : ℕ} {l : List (TwoQubitPulseSpec n)} {a B : ℝ}
    (ha : a ≤ B) (hl : ∀ p ∈ l, |p.time| ≤ B) :
    l.foldl (fun acc q ↦ max acc |q.time|) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl q (List.mem_cons_self ..)))
      (fun p hp ↦ hl p (List.mem_cons_of_mem q hp))

/-- Every layer cost `|t^l|` is nonnegative. -/
theorem SubCircuitLayer.layerCost_nonneg {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (L : SubCircuitLayer n I tMin) : 0 ≤ L.layerCost :=
  foldl_max_ge_init L.pulses 0

/-- Every pulse duration `|p.time|` in a layer is bounded by `L.layerCost`. -/
theorem SubCircuitLayer.abs_time_le_layerCost {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (L : SubCircuitLayer n I tMin) {p : TwoQubitPulseSpec n} (hp : p ∈ L.pulses) :
    |p.time| ≤ L.layerCost :=
  foldl_max_ge_mem hp 0

/-- If every pulse in a layer satisfies `|p.time| ≤ B` for `0 ≤ B`, then `L.layerCost ≤ B`. -/
theorem SubCircuitLayer.layerCost_le {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (L : SubCircuitLayer n I tMin) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p ∈ L.pulses, |p.time| ≤ B) : L.layerCost ≤ B :=
  foldl_max_le hB h

/-- The physical run-time `𝒯(C)` of any sub-circuit is nonnegative. -/
theorem SubCircuit.cost_nonneg {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (C : SubCircuit n I tMin) : 0 ≤ C.cost :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨L, _, rfl⟩
    exact L.layerCost_nonneg

/-- Run-time is additive under concatenating sub-circuits. -/
theorem SubCircuit.cost_append {n : ℕ} {I : Set (Fin n × Fin n)} {tMin : ℝ}
    (C₁ C₂ : SubCircuit n I tMin) :
    (SubCircuit.mk (C₁.layers ++ C₂.layers)).cost = C₁.cost + C₂.cost := by
  simp [SubCircuit.cost, List.map_append, List.sum_append]

/-! ### Depolarizing noise and stochastic error (`eq:noise-channel`, `eq:stoch-noise-bound`) -/

/-- The maximally mixed state `I / 2^Q` on `Q` qubits. -/
noncomputable def maximallyMixed (Q : ℕ) : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ :=
  ((2 ^ Q : ℂ)⁻¹) • (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ)

/-- Explicit formula for the maximally mixed state `I / 2^Q`. -/
theorem maximallyMixed_eq (Q : ℕ) :
    maximallyMixed Q = ((2 ^ Q : ℂ)⁻¹) • (1 : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) := by
  rfl

/-- The maximally mixed state `I / 2^Q` is a density matrix. -/
theorem isDensityMatrix_maximallyMixed (Q : ℕ) : IsDensityMatrix (maximallyMixed Q) := by
  have hpos : (0 : ℝ) ≤ ((2 ^ Q : ℝ)⁻¹) := by positivity
  refine ⟨?_, ?_⟩
  · have hsmul : maximallyMixed Q = (((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
      simp [maximallyMixed]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hpos)
  · simp [maximallyMixed, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool]

/-- Per-layer depolarizing noise channel (`eq:noise-channel`, `main.tex:298-301`):
`𝒩_l(ρ) = (1 - q |t^l|) ρ + q |t^l| (I / 2^Q)`. -/
noncomputable def depolarizingNoiseLayer (Q : ℕ) (q tLayer : ℝ)
    (ρ : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ) :
    Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ :=
  ((1 - q * |tLayer| : ℝ) : ℂ) • ρ + ((q * |tLayer| : ℝ) : ℂ) • maximallyMixed Q

/-- The depolarizing noise channel maps density matrices to density matrices whenever
`0 ≤ q |t^l| ≤ 1` (`eq:noise-channel`). -/
theorem isDensityMatrix_depolarizingNoiseLayer {Q : ℕ} {q tLayer : ℝ}
    (hq0 : 0 ≤ q * |tLayer|) (hq1 : q * |tLayer| ≤ 1)
    {ρ : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingNoiseLayer Q q tLayer ρ) := by
  have hmix := isDensityMatrix_maximallyMixed Q
  refine ⟨?_, ?_⟩
  · have h1 : (0 : ℂ) ≤ ((1 - q * |tLayer| : ℝ) : ℂ) := by
      exact_mod_cast (sub_nonneg.mpr hq1)
    have h2 : (0 : ℂ) ≤ ((q * |tLayer| : ℝ) : ℂ) := by
      exact_mod_cast hq0
    exact (hρ.posSemidef.smul h1).add (hmix.posSemidef.smul h2)
  · simp only [depolarizingNoiseLayer, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hρ.trace_eq_one, hmix.trace_eq_one, mul_one]
    norm_cast
    ring

/-- Stochastic observable error bound (`main.tex:333-337`): if the noisy output is a convex mixture
`ρ_noisy = pOk • ρ_ideal + (1 - pOk) • σ` of density matrices with `pOk ≤ 1`, and `O` is a
POVM effect (`0 ≤ O ≤ I`), then `Re Tr ((ρ_ideal - ρ_noisy) O) ≤ 1 - pOk`. -/
theorem observable_error_le_of_mixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ_ideal σ O : Matrix ι ι ℂ} {pOk : ℝ}
    (hρ : IsDensityMatrix ρ_ideal) (hσ : IsDensityMatrix σ)
    (hO0 : O.PosSemidef) (hO1 : (1 - O).PosSemidef)
    (hp1 : pOk ≤ 1) :
    (((ρ_ideal - (((pOk : ℂ) • ρ_ideal) + (((1 - pOk : ℝ) : ℂ) • σ))) * O).trace).re ≤
      1 - pOk := by
  have hdiff :
      ρ_ideal - (((pOk : ℂ) • ρ_ideal) + (((1 - pOk : ℝ) : ℂ) • σ)) =
        (((1 - pOk : ℝ) : ℂ)) • (ρ_ideal - σ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hdiff, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr_σ : 0 ≤ ((σ * O).trace).re := by
    have hnn := hσ.posSemidef.trace_mul_nonneg hO0
    exact (Complex.le_def.mp hnn).1
  have htr_ρ : ((ρ_ideal * O).trace).re ≤ 1 := by
    have hnn := hρ.posSemidef.trace_mul_nonneg hO1
    have hre : 0 ≤ ((ρ_ideal * (1 - O)).trace).re := (Complex.le_def.mp hnn).1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.trace_eq_one,
      Complex.sub_re, Complex.one_re] at hre
    linarith
  have htr_diff : (((ρ_ideal - σ) * O).trace).re ≤ 1 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith
  have h1p : 0 ≤ 1 - pOk := sub_nonneg.mpr hp1
  nlinarith

/-- Bernoulli convexity inequality for sub-unit exponents: for `q ∈ [0, 1]` and `t ∈ [0, 1]`,
`(1 - q)^t ≤ 1 - q t`. -/
theorem one_sub_rpow_le_one_sub_mul {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - q) ^ t ≤ 1 - q * t := by
  by_cases hq : q = 1
  · subst hq
    by_cases ht : t = 0
    · subst ht; simp
    · rw [sub_self, Real.zero_rpow ht]
      linarith
  · have hpos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq)
    have hsec := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 - q)))
      (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log hpos] at hsec
    rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log (1 - q)) t]
    linarith

/-- Circuit-volume stochastic noise upper bound (`main.tex:341-342`): when every layer has
pulse duration `|t^l| ≤ 1` and `q ∈ [0, 1]`, the total no-error probability satisfies
`1 - ∏_l (1 - q |t^l|)^Q ≤ 1 - (1 - q)^{Q · 𝒯(C)}`. -/
theorem one_sub_prod_le_one_sub_rpow_volume {Q : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (layerTimes : List ℝ) (ht0 : ∀ t ∈ layerTimes, 0 ≤ t) (ht1 : ∀ t ∈ layerTimes, t ≤ 1) :
    1 - (layerTimes.map fun t ↦ (1 - q * t) ^ Q).prod ≤
      1 - (1 - q) ^ ((Q : ℝ) * layerTimes.sum) := by
  suffices h : (1 - q) ^ ((Q : ℝ) * layerTimes.sum) ≤
      (layerTimes.map fun t ↦ (1 - q * t) ^ Q).prod by linarith
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  induction layerTimes with
  | nil => simp
  | cons t ts ih =>
    have ht0' : 0 ≤ t := ht0 t (List.mem_cons_self ..)
    have ht1' : t ≤ 1 := ht1 t (List.mem_cons_self ..)
    have hts0 : ∀ s ∈ ts, 0 ≤ s := fun s hs ↦ ht0 s (List.mem_cons_of_mem t hs)
    have hts1 : ∀ s ∈ ts, s ≤ 1 := fun s hs ↦ ht1 s (List.mem_cons_of_mem t hs)
    have ih' := ih hts0 hts1
    simp only [List.sum_cons, List.map_cons, List.prod_cons, mul_add]
    have hstep : (1 - q) ^ ((Q : ℝ) * t) ≤ (1 - q * t) ^ Q := by
      have hbase := one_sub_rpow_le_one_sub_mul hq0 hq1 ht0' ht1'
      have hpow_nn : 0 ≤ (1 - q) ^ t := Real.rpow_nonneg h1q t
      have hmul : (1 - q) ^ ((Q : ℝ) * t) = ((1 - q) ^ t) ^ Q := by
        rw [mul_comm, Real.rpow_mul h1q, Real.rpow_natCast]
      rw [hmul]
      exact pow_le_pow_left₀ hpow_nn hbase Q
    by_cases hq : q = 1
    · subst hq
      simp only [sub_self, one_mul] at hstep ih' ⊢
      have hprod_nn : 0 ≤ (ts.map fun s ↦ (1 - s) ^ Q).prod :=
        List.prod_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
          exact pow_nonneg (sub_nonneg.mpr (hts1 s hs)) Q
      by_cases hQt : (Q : ℝ) * t = 0
      · rw [hQt, zero_add]
        have h1 : (1 - t) ^ Q ≥ 1 ∨ Q = 0 := by
          rcases mul_eq_zero.mp hQt with hQ0 | ht_eq0
          · right; exact_mod_cast hQ0
          · left; rw [ht_eq0]; simp
        rcases h1 with hge | hQ0
        · exact le_trans ih' (le_mul_of_one_le_left hprod_nn hge)
        · subst hQ0; simp
      · have hsum_pos : (Q : ℝ) * t + (Q : ℝ) * ts.sum ≠ 0 := by
          have h1 : 0 < (Q : ℝ) * t := lt_of_le_of_ne (by positivity) (Ne.symm hQt)
          have h2 : 0 ≤ (Q : ℝ) * ts.sum :=
            mul_nonneg (Nat.cast_nonneg Q) (List.sum_nonneg hts0)
          linarith
        rw [Real.zero_rpow hsum_pos]
        exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht1') Q) hprod_nn
    · have hpos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq1 hq)
      rw [Real.rpow_add hpos]
      exact mul_le_mul hstep ih' (Real.rpow_nonneg h1q _)
        (pow_nonneg (by nlinarith) Q)

/-- Counterexample showing that the Bernoulli inequality `1 - (1 - q t)^Q ≤ 1 - (1 - q)^{Q t}`
(`main.tex:341-342`) reverses when a layer pulse duration exceeds `1` (`t = 2`, `q = 1 / 4`,
`Q = 1`): `1 - (1 - q t) = 1 / 2 > 7 / 16 = 1 - (1 - q)^t`. -/
theorem counterexample_pulse_gt_one_rpow_bound :
    let q : ℝ := 1 / 4
    let t : ℝ := 2
    0 < q ∧ q < 1 ∧ 0 ≤ q * t ∧ q * t ≤ 1 ∧
      1 - (1 - q) ^ ((1 : ℝ) * t) < 1 - (1 - q * t) ^ (1 : ℕ) := by
  norm_num

/-- Logarithmic inversion of the stochastic noise bound (`eq:stoch-noise-bound`, `main.tex:346`):
for `Q > 0`, `q ∈ (0, 1)`, and `ε_tar < 1`,
`1 - (1 - q)^{Q T} ≤ ε_tar ↔ T ≤ log (1 - ε_tar) / (Q * log (1 - q))`. -/
theorem stochastic_noise_bound_iff {Q : ℕ} (hQ : 0 < Q) {q ε_tar T : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hε1 : ε_tar < 1) :
    1 - (1 - q) ^ ((Q : ℝ) * T) ≤ ε_tar ↔
      T ≤ Real.log (1 - ε_tar) / ((Q : ℝ) * Real.log (1 - q)) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_lt1 : 1 - q < 1 := by linarith
  have hlogq_neg : Real.log (1 - q) < 0 := Real.log_neg h1q_pos h1q_lt1
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hdenom_neg : (Q : ℝ) * Real.log (1 - q) < 0 := mul_neg_of_pos_of_neg hQ_pos hlogq_neg
  have h1ε_pos : 0 < 1 - ε_tar := sub_pos.mpr hε1
  have hpow_pos : 0 < (1 - q) ^ ((Q : ℝ) * T) := Real.rpow_pos_of_pos h1q_pos _
  constructor
  · intro h
    have hge : 1 - ε_tar ≤ (1 - q) ^ ((Q : ℝ) * T) := by linarith
    have hlog := Real.log_le_log h1ε_pos hge
    rw [Real.log_rpow h1q_pos] at hlog
    exact (le_div_iff_of_neg hdenom_neg).mpr (by linarith)
  · intro h
    have hmul : Real.log (1 - ε_tar) ≤ T * ((Q : ℝ) * Real.log (1 - q)) :=
      (le_div_iff_of_neg hdenom_neg).mp h
    have hge : Real.log (1 - ε_tar) ≤ Real.log ((1 - q) ^ ((Q : ℝ) * T)) := by
      rw [Real.log_rpow h1q_pos]
      linarith
    have hexp := Real.exp_le_exp.mpr hge
    rw [Real.exp_log h1ε_pos, Real.exp_log hpow_pos] at hexp
    linarith

/-! ### Asymptotic sub-circuit runtime scaling (`subsec:runtime`, `main.tex:711-722`) -/

/-- First-order Trotter sub-circuit runtime as a function of step size `δ` (`eq:time-cost-delta`,
`main.tex:712`): `T / δ` steps each of cost `C₁ δ^{1/k}` yield total cost
`C₁ T δ^{(1 - k)/k}`. -/
theorem asymptotic_trotter_cost_delta {k : ℕ} (hk : 0 < k) {T δ C₁ : ℝ} (hδ : 0 < δ) :
    (T / δ) * (C₁ * δ ^ ((1 : ℝ) / (k : ℝ))) =
      C₁ * T * δ ^ ((1 - (k : ℝ)) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsub : (1 - (k : ℝ)) / (k : ℝ) = (1 : ℝ) / (k : ℝ) - 1 := by
    field_simp
  rw [hsub, Real.rpow_sub hδ, Real.rpow_one]
  ring

/-- Eliminating the Trotter step size via `δ = ε / (C₂ T)` (`eq:time-cost`, `main.tex:716`) yields
`C₁ T δ^{(1 - k)/k} = C₁ C₂^{(k-1)/k} T^{1 + (k-1)/k} ε^{-(k-1)/k}`. -/
theorem asymptotic_trotter_cost_eps {k : ℕ} {T ε C₁ C₂ : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hC₂ : 0 < C₂) :
    let δ := ε / (C₂ * T)
    C₁ * T * δ ^ ((1 - (k : ℝ)) / (k : ℝ)) =
      C₁ * C₂ ^ (((k : ℝ) - 1) / (k : ℝ)) *
        T ^ (1 + ((k : ℝ) - 1) / (k : ℝ)) *
        ε ^ (-(((k : ℝ) - 1) / (k : ℝ))) := by
  intro δ
  set α : ℝ := ((k : ℝ) - 1) / (k : ℝ)
  have hneg : (1 - (k : ℝ)) / (k : ℝ) = -α := by
    dsimp [α]; ring
  have hC₂T_pos : 0 < C₂ * T := mul_pos hC₂ hT
  have hpow : δ ^ (-α) = (C₂ * T) ^ α * ε ^ (-α) := by
    dsimp [δ]
    rw [Real.div_rpow hε.le hC₂T_pos.le, div_eq_mul_inv, ← Real.rpow_neg hC₂T_pos.le, neg_neg,
      mul_comm]
  rw [hneg, hpow, Real.mul_rpow hC₂.le hT.le, Real.rpow_add hT, Real.rpow_one]
  ring

/-! ### Analytical Fermi-Hubbard resource formulas (`subsec:numerics`, `main.tex:743-820`) -/

/-- Total qubit count for the 2D `L × L` spin Fermi-Hubbard model under the compact encoding
with local control ancillas (`fig:connectivity`, `main.tex:800`):
`2 [L² + (L - 1)² + 2(L - 1)] = 4 L² - 2` (for `L ≥ 1`). -/
theorem fermiHubbard_compact_localControl_qubits (L : ℕ) (hL : 1 ≤ L) :
    2 * (L ^ 2 + (L - 1) ^ 2 + 2 * (L - 1)) = 4 * L ^ 2 - 2 := by
  zify [hL, show 2 ≤ 4 * L ^ 2 by nlinarith]
  ring

/-- Rescaling a Hamiltonian with `‖H‖ ≤ 5 Λ` (`Λ > 0`) by `1 / (10 Λ)` enforces the QEEP spectral
promise `‖H / (10 Λ)‖ ≤ 1 / 2` (`main.tex:806`). -/
theorem fermiHubbard_spectral_rescaling {normH Λ : ℝ} (hΛ : 0 < Λ) (hH : normH ≤ 5 * Λ) :
    normH / (10 * Λ) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Single Trotter-layer runtime under standard CNOT-based decomposition of the 3-local on-site
and 4-local hopping terms (`main.tex:817-820`): `g'_3 + 4 g'_4 = 45 π / 4`. -/
theorem fermiHubbard_standard_trotter_layer_cost :
    (5 * Real.pi / 4) + 4 * (5 * Real.pi / 2) = 45 * Real.pi / 4 := by
  ring

/-- Non-degenerate intended-domain witness for `SubCircuit`, `depolarizingNoiseLayer`, and
`stochastic_noise_bound_iff`: a 2-qubit interacting sub-circuit with pulse duration `t = 1 / 4`,
depolarizing rate `q = 1 / 1000`, and target error `ε_tar = 1 / 10`. -/
theorem exists_subcircuit_witness :
    ∃ (I : Set (Fin 2 × Fin 2)) (C : SubCircuit 2 I 0),
      C.layers.length = 1 ∧
      C.cost = 1 / 4 ∧
      IsDensityMatrix (depolarizingNoiseLayer 2 (1 / 1000) C.cost (maximallyMixed 2)) := by
  let w01 : Fin 2 ↪ Fin 2 := Equiv.refl (Fin 2) |>.toEmbedding
  let p : TwoQubitPulseSpec 2 := ⟨w01, 1 / 4⟩
  let I : Set (Fin 2 × Fin 2) := {(0, 1)}
  let L : SubCircuitLayer 2 I 0 :=
    { singleQubit := fun _ ↦ Gate.hadamard
      pulses := [p]
      interactions_mem := by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        simp [I, p, w01]
      pulses_disjoint := List.pairwise_singleton _ _
      times_ge_min := by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        norm_num [p] }
  refine ⟨I, ⟨[L]⟩, rfl, ?_, ?_⟩
  · simp [SubCircuit.cost, SubCircuitLayer.layerCost, L, p]
  · refine isDensityMatrix_depolarizingNoiseLayer ?_ ?_ (isDensityMatrix_maximallyMixed 2)
    · simp [SubCircuit.cost, SubCircuitLayer.layerCost, L, p]
    · simp [SubCircuit.cost, SubCircuitLayer.layerCost, L, p]; norm_num

end Papers.arxiv_2110_13584
