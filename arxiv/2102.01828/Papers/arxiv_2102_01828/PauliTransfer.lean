module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.ZXVariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 2-Copy Pauli-Transfer Engine: Basis Expansion and Clifford Pullbacks

Bridges genuine `PQC.unitary` gradient variances (`uniformVariance`) to exact finite-dimensional
2-copy Pauli-transfer operators for Section 4 (`main.tex:425-716`) and Appendix A
(`main.tex:754-790`).

## Main definitions

* `pauliCoord`, `pauliExpect`: Pauli basis coordinates `2⁻ⁿ Tr(A P_p)` and state expectations
  `Re Tr(ρ P_p)`.
* `pauliOuter`, `pauliDiag`, `circuit2CopyExpect`, `circuit2CopyDerivSq`: exact 2-copy
  expectation and squared-derivative functionals on `PQC`s.
* `hadamardPullback`, `cnotPullback`, `czPullback`, `diagHadamardPullback`, `diagCnotPullback`,
  `diagCzPullback`: exact backward 2-copy transfer operators for Clifford gates `{H, CNOT, CZ}`.

## Main results

* `matrix_eq_sum_pauliCoord`, `uniformVariance_pqc_eq_circuit2CopyDerivSq`: exact reduction of
  `uniformVariance` for any `PQC` with `DistinctParams` to `circuit2CopyDerivSq`.
* `circuit2CopyExpect_append_hadamard`, `circuit2CopyExpect_append_cnot`,
  `circuit2CopyExpect_append_czGadget`, `circuit2CopyDerivSq_append_hadamard`,
  `circuit2CopyDerivSq_append_cnot`, `circuit2CopyDerivSq_append_czGadget`: pointwise Clifford
  pullbacks.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-! ### Pauli basis coordinates and expansion -/

/-- Pauli basis coordinate `2⁻ⁿ Tr(A P_p)` of an `n`-qubit matrix `A`. -/
noncomputable def pauliCoord {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : Fin n → Fin 4) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * (A * pauliString p).trace

/-- Real Pauli expectation `Re Tr(ρ P_p)` of a state `ρ`. -/
noncomputable def pauliExpect {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : Fin n → Fin 4) : ℝ :=
  (ρ * pauliString p).trace.re

/-- Unfolding lemma for `pauliExpect`. -/
theorem pauliExpect_eq {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : Fin n → Fin 4) :
    pauliExpect ρ p = (ρ * pauliString p).trace.re := by
  unfold pauliExpect; rfl

/-- Pauli coordinates of a Hermitian matrix are real (`Im = 0`). -/
theorem pauliCoord_im_eq_zero {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A.IsHermitian) (p : Fin n → Fin 4) :
    (pauliCoord A p).im = 0 := by
  have htr : star (A * pauliString p).trace = (A * pauliString p).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
      (pauliString_isHermitian p).eq, Matrix.trace_mul_comm]
  have him : (A * pauliString p).trace.im = 0 := by
    have h := congrArg Complex.im htr
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  unfold pauliCoord
  have hpow : ((2 : ℂ) ^ n)⁻¹ = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_im, him, Complex.ofReal_im]
  ring

/-- Exact Pauli completeness relation on `1` qubit:
`∑_q (σ_q)_{y, x} (σ_q)_{z, w} = 2 δ_{y, w} δ_{x, z}`. -/
private theorem sum_pauliOp_completeness (y x z w : Bool) :
    (∑ q : Fin 4, pauliOp q y x * pauliOp q z w) =
      if y = w ∧ x = z then (2 : ℂ) else 0 := by
  rw [Fin.sum_univ_four]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases y <;> cases x <;> cases z <;> cases w <;>
    simp only [Fin.isValue, pauliOp_zero, pauliOp_one, pauliOp_two, pauliOp_three,
      Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, zero_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
      and_self, and_false, false_and]
  all_goals first | linear_combination -hI | linear_combination hI | ring

/-- Every `n`-qubit matrix equals its Pauli basis expansion
`A = ∑_p pauliCoord A p • pauliString p`. -/
theorem matrix_eq_sum_pauliCoord {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ p : Fin n → Fin 4, pauliCoord A p • pauliString p := by
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  unfold pauliCoord
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hrearr :
      (∑ p : Fin n → Fin 4,
        ((2 : ℂ) ^ n)⁻¹ * (∑ w : Fin n → Bool, ∑ z : Fin n → Bool, A w z * pauliString p z w) *
          pauliString p y x) =
      ((2 : ℂ) ^ n)⁻¹ *
        ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
          A w z * ∑ p : Fin n → Fin 4, pauliString p y x * pauliString p z w := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrearr]
  have hinner : ∀ w z : Fin n → Bool,
      (∑ p : Fin n → Fin 4, pauliString p y x * pauliString p z w) =
        if y = w ∧ x = z then (2 : ℂ) ^ n else 0 := by
    intro w z
    simp only [pauliString_apply]
    have hprod :
        (∑ p : Fin n → Fin 4,
          (∏ i : Fin n, pauliOp (p i) (y i) (x i)) *
            (∏ i : Fin n, pauliOp (p i) (z i) (w i))) =
        ∏ i : Fin n, ∑ q : Fin 4, pauliOp q (y i) (x i) * pauliOp q (z i) (w i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.prod_mul_distrib.symm
    rw [hprod]
    simp_rw [sum_pauliOp_completeness]
    by_cases h : y = w ∧ x = z
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin n, ¬(y i = w i ∧ x i = z i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hinner]
  have hsum_w :
      (∑ w : Fin n → Bool, ∑ z : Fin n → Bool, A w z * if y = w ∧ x = z then (2 : ℂ) ^ n else 0) =
        A y x * (2 : ℂ) ^ n := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [hw.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_w]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [mul_comm (A y x), ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Pauli expansion of `realCostExpectation` for Hermitian `H`. -/
theorem realCostExpectation_eq_sum_pauli {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    realCostExpectation ρ H U =
      ∑ p : Fin n → Fin 4, (pauliCoord H p).re * realCostExpectation ρ (pauliString p) U := by
  rw [realCostExpectation_eq, costExpectation_eq]
  conv_lhs => rw [matrix_eq_sum_pauliCoord H]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.mul_re, pauliCoord_im_eq_zero hH p, zero_mul, sub_zero, realCostExpectation_eq,
    costExpectation_eq]

/-- Pauli coordinate of a single Pauli string `pauliString q` is `δ_{p, q}`. -/
@[simp] theorem pauliCoord_pauliString {n : ℕ} (q p : Fin n → Fin 4) :
    pauliCoord (pauliString q) p = if q = p then 1 else 0 := by
  unfold pauliCoord
  rw [trace_pauliString_mul]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  split_ifs
  · exact inv_mul_cancel₀ h2ne
  · simp

/-- `pauliExpect (pureStateZero n) p` equals `1` if every coordinate is `I` or `Z`, and `0`
otherwise. -/
theorem pauliExpect_pureStateZero {n : ℕ} (p : Fin n → Fin 4) :
    pauliExpect (pureStateZero n) p = if ∀ i : Fin n, p i = 0 ∨ p i = 3 then 1 else 0 := by
  rw [pauliExpect_eq]
  have hce : (pureStateZero n * pauliString p).trace =
      costExpectation (pureStateZero n) (pauliString p) 1 := by
    rw [costExpectation_eq, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  rw [hce, costExpectation_pureStateZero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    pauliString_apply]
  have h1 : ∀ q : Fin 4, pauliOp q false false = if q = 0 ∨ q = 3 then 1 else 0 := by
    intro q; fin_cases q <;> simp [pauliX_apply, pauliY_apply, pauliZ_apply]
  simp_rw [h1]
  by_cases h : ∀ i : Fin n, p i = 0 ∨ p i = 3
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨i, hi0, hi3⟩
    have h0 : (∏ j : Fin n, if p j = 0 ∨ p j = 3 then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0, hi3])
    rw [h0, Complex.zero_re]

/-! ### 2-Copy Pauli-Pair Functionals -/

/-- A 2-copy Pauli-pair weight tensor `T : (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ`. -/
abbrev PauliPairTensor (n : ℕ) : Type := (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ

/-- Rank-1 outer product `T(p, q) = v(p) v(q)`. -/
def pauliOuter {n : ℕ} (v : (Fin n → Fin 4) → ℝ) : PauliPairTensor n :=
  fun p q => v p * v q

/-- Application formula for `pauliOuter`. -/
theorem pauliOuter_apply {n : ℕ} (v : (Fin n → Fin 4) → ℝ) (p q : Fin n → Fin 4) :
    pauliOuter v p q = v p * v q := by
  unfold pauliOuter; rfl

/-- Diagonal 2-copy Pauli tensor `T(p, q) = δ_{p, q} w(p)`. -/
def pauliDiag {n : ℕ} (w : (Fin n → Fin 4) → ℝ) : PauliPairTensor n :=
  fun p q => if p = q then w p else 0

/-- Application formula for `pauliDiag`. -/
theorem pauliDiag_apply {n : ℕ} (w : (Fin n → Fin 4) → ℝ) (p q : Fin n → Fin 4) :
    pauliDiag w p q = if p = q then w p else 0 := by
  unfold pauliDiag; rfl

/-- 2-copy expectation functional `∑_{p, q} T(p, q) ⟨P_p⟩_{U(θ)} ⟨P_q⟩_{U(θ)}`. -/
noncomputable def circuit2CopyExpect {n m : ℕ} (C : PQC n m) (T : PauliPairTensor n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) : ℝ :=
  ∑ p : Fin n → Fin 4, ∑ q : Fin n → Fin 4,
    T p q * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) *
      realCostExpectation ρ (pauliString q) (C.unitary θ : Matrix _ _ ℂ)

/-- Formula for `circuit2CopyExpect`. -/
theorem circuit2CopyExpect_eq {n m : ℕ} (C : PQC n m) (T : PauliPairTensor n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect C T ρ θ =
      ∑ p : Fin n → Fin 4, ∑ q : Fin n → Fin 4,
        T p q * realCostExpectation ρ (pauliString p) (C.unitary θ : Matrix _ _ ℂ) *
          realCostExpectation ρ (pauliString q) (C.unitary θ : Matrix _ _ ℂ) := by
  unfold circuit2CopyExpect; rfl

/-- 2-copy squared-derivative functional `∑_{p, q} T(p, q) (∂_j ⟨P_p⟩) (∂_j ⟨P_q⟩)`. -/
noncomputable def circuit2CopyDerivSq {n m : ℕ} (C : PQC n m) (j : Fin m)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) : ℝ :=
  ∑ p : Fin n → Fin 4, ∑ q : Fin n → Fin 4,
    T p q *
      partialDeriv (fun φ => realCostExpectation ρ (pauliString p) (C.unitary φ : Matrix _ _ ℂ)) j
        θ *
      partialDeriv (fun φ => realCostExpectation ρ (pauliString q) (C.unitary φ : Matrix _ _ ℂ)) j
        θ

/-- Formula for `circuit2CopyDerivSq`. -/
theorem circuit2CopyDerivSq_eq {n m : ℕ} (C : PQC n m) (j : Fin m)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyDerivSq C j T ρ θ =
      ∑ p : Fin n → Fin 4, ∑ q : Fin n → Fin 4,
        T p q *
          partialDeriv
            (fun φ => realCostExpectation ρ (pauliString p) (C.unitary φ : Matrix _ _ ℂ)) j θ *
          partialDeriv
            (fun φ => realCostExpectation ρ (pauliString q) (C.unitary φ : Matrix _ _ ℂ)) j θ := by
  unfold circuit2CopyDerivSq; rfl

/-- Base case (`C = []`) for `circuit2CopyExpect`. -/
theorem circuit2CopyExpect_nil {n m : ℕ} (T : PauliPairTensor n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect ([] : PQC n m) T ρ θ =
      ∑ p : Fin n → Fin 4, ∑ q : Fin n → Fin 4, T p q * pauliExpect ρ p * pauliExpect ρ q := by
  unfold circuit2CopyExpect
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have h1 : ∀ r : Fin n → Fin 4,
      realCostExpectation ρ (pauliString r) (PQC.unitary ([] : PQC n m) θ : Matrix _ _ ℂ) =
        pauliExpect ρ r := by
    intro r
    rw [PQC.unitary_nil, realCostExpectation_eq, costExpectation_eq, pauliExpect_eq]
    change (ρ * (1 : Matrix _ _ ℂ)ᴴ * pauliString r * 1).trace.re = _
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
  rw [h1 p, h1 q]

/-- Diagonal base case (`C = []`, `T = pauliDiag w`):
`circuit2CopyExpect [] (pauliDiag w) ρ θ = ∑_p w(p) · (pauliExpect ρ p)²`. -/
theorem circuit2CopyExpect_nil_diag {n m : ℕ} (w : (Fin n → Fin 4) → ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect ([] : PQC n m) (pauliDiag w) ρ θ =
      ∑ p : Fin n → Fin 4, w p * (pauliExpect ρ p) ^ 2 := by
  rw [circuit2CopyExpect_nil]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp [pauliDiag, sq, mul_assoc]
  · intro q _ hqp; simp [pauliDiag, hqp.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Continuity of `circuit2CopyExpect`. -/
theorem continuous_circuit2CopyExpect {n m : ℕ} (C : PQC n m) (T : PauliPairTensor n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Continuous (circuit2CopyExpect C T ρ) := by
  unfold circuit2CopyExpect
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  exact (continuous_const.mul (continuous_realCostExpectation_pqc C ρ (pauliString p))).mul
    (continuous_realCostExpectation_pqc C ρ (pauliString q))

/-- Continuity of `circuit2CopyDerivSq` under `C.DistinctParams`. -/
theorem continuous_circuit2CopyDerivSq {n m : ℕ} (C : PQC n m) (hdist : C.DistinctParams)
    (j : Fin m) (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Continuous (circuit2CopyDerivSq C j T ρ) := by
  unfold circuit2CopyDerivSq
  refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
  exact (continuous_const.mul (continuous_partialDeriv_pqc C hdist ρ (pauliString p) j)).mul
    (continuous_partialDeriv_pqc C hdist ρ (pauliString q) j)

/-- Exact reduction of `uniformVariance` of a `PQC` with `DistinctParams` to
`uniformExpect m (circuit2CopyDerivSq C j (pauliOuter (fun p => (pauliCoord H p).re)) ρ)`. -/
theorem uniformVariance_pqc_eq_circuit2CopyDerivSq {n m : ℕ} (C : PQC n m)
    (hdist : C.DistinctParams) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (j : Fin m) :
    uniformVariance m
        (fun θ => partialDeriv
          (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j θ) =
      uniformExpect m
        (circuit2CopyDerivSq C j (pauliOuter fun p => (pauliCoord H p).re) ρ) := by
  rw [uniformVariance_of_expect_zero (expectation_partialDeriv_pqc_eq_zero C hdist ρ H j)]
  refine uniformExpect_congr fun θ => ?_
  have hpd :
      partialDeriv (fun φ => realCostExpectation ρ H (C.unitary φ : Matrix _ _ ℂ)) j θ =
        ∑ p : Fin n → Fin 4, (pauliCoord H p).re *
          partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
            (C.unitary φ : Matrix _ _ ℂ)) j θ := by
    rw [pqc_parameter_shift_rule C hdist ρ H j θ]
    simp_rw [pqc_parameter_shift_rule C hdist ρ _ j θ]
    rw [realCostExpectation_eq_sum_pauli ρ hH, realCostExpectation_eq_sum_pauli ρ hH,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hpd, sq, Finset.sum_mul]
  unfold circuit2CopyDerivSq pauliOuter
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- Linearity of `circuit2CopyExpect` in `T`. -/
theorem circuit2CopyExpect_congr_tensor {n m : ℕ} (C : PQC n m) {T₁ T₂ : PauliPairTensor n}
    (h : ∀ p q, T₁ p q = T₂ p q) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect C T₁ ρ θ = circuit2CopyExpect C T₂ ρ θ := by
  unfold circuit2CopyExpect
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [h p q]

/-- Congruence of `circuit2CopyDerivSq` in `T`. -/
theorem circuit2CopyDerivSq_congr_tensor {n m : ℕ} (C : PQC n m) (j : Fin m)
    {T₁ T₂ : PauliPairTensor n} (h : ∀ p q, T₁ p q = T₂ p q)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyDerivSq C j T₁ ρ θ = circuit2CopyDerivSq C j T₂ ρ θ := by
  unfold circuit2CopyDerivSq
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [h p q]

/-! ### Exact Clifford Pauli conjugations (`H`, `CNOT`, `CZ`) -/

/-- Hadamard permutation on single-qubit Paulis: `I ↦ I`, `X ↦ Z`, `Y ↦ Y`, `Z ↦ X`. -/
@[expose] def hadamardPerm : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1

/-- Hadamard sign on single-qubit Paulis: `-1` on `Y`, `+1` on `{I, X, Z}`. -/
@[expose] def hadamardSign : Fin 4 → ℝ
  | 2 => -1
  | _ => 1

private theorem hadamardPerm_invol (a : Fin 4) : hadamardPerm (hadamardPerm a) = a := by
  fin_cases a <;> rfl

private theorem hadamardSign_sq (a : Fin 4) : (hadamardSign a) ^ 2 = 1 := by
  fin_cases a <;> simp [hadamardSign]

private theorem conj_pauliOp_hadamard (a : Fin 4) :
    Gate.hadamardMatrixᴴ * pauliOp a * Gate.hadamardMatrix =
      ((hadamardSign a : ℝ) : ℂ) • pauliOp (hadamardPerm a) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH : Gate.hadamardMatrixᴴ = Gate.hadamardMatrix := Gate.star_hadamardMatrix
  rw [hH]
  ext y x
  fin_cases a <;> cases y <;> cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hadamardSign, hadamardPerm,
      pauliOp_zero, pauliOp_one, pauliOp_two, pauliOp_three,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool,
      Gate.hadamardMatrix, Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_self, Bool.and_false, Bool.false_and,
      ↓reduceIte, mul_zero, mul_one, one_mul, add_zero, zero_add, neg_mul, mul_neg,
      neg_neg, Complex.ofReal_one, Complex.ofReal_neg]
  all_goals first | linear_combination 2 * h2 | linear_combination -2 * h2 |
    linear_combination (2 * Complex.I) * h2 | linear_combination (-2 * Complex.I) * h2 | ring

/-- Exact CNOT permutation on 2-qubit Pauli pairs `(ctrl, targ)`. -/
@[expose] def cnotPerm : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (0, 0)
  | (0, 1) => (0, 1)
  | (0, 2) => (3, 2)
  | (0, 3) => (3, 3)
  | (1, 0) => (1, 1)
  | (1, 1) => (1, 0)
  | (1, 2) => (2, 3)
  | (1, 3) => (2, 2)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (1, 3)
  | (2, 3) => (1, 2)
  | (3, 0) => (3, 0)
  | (3, 1) => (3, 1)
  | (3, 2) => (0, 2)
  | (3, 3) => (0, 3)

/-- `cnotPerm` fixes the identity pair `(0, 0)`. -/
@[simp] theorem cnotPerm_zero_zero : cnotPerm (0, 0) = (0, 0) := rfl

/-- `cnotPerm` on a pair with identity control `(0, b)`. -/
theorem cnotPerm_zero_left (b : Fin 4) :
    cnotPerm (0, b) = (if b = 0 ∨ b = 1 then 0 else 3, b) := by
  fin_cases b <;> rfl

/-- `cnotPerm` on a pair with `X` control `(1, b)`. -/
theorem cnotPerm_one_left (b : Fin 4) :
    cnotPerm (1, b) = match b with | 0 => (1, 1) | 1 => (1, 0) | 2 => (2, 3) | 3 => (2, 2) := by
  fin_cases b <;> rfl

/-- `cnotPerm` on a pair with `Y` control `(2, b)`. -/
theorem cnotPerm_two_left (b : Fin 4) :
    cnotPerm (2, b) = match b with | 0 => (2, 1) | 1 => (2, 0) | 2 => (1, 3) | 3 => (1, 2) := by
  fin_cases b <;> rfl

/-- `cnotPerm (a, b) = (0, 0)` iff `a = 0 ∧ b = 0`. -/
@[simp] theorem cnotPerm_eq_zero_iff (a b : Fin 4) :
    cnotPerm (a, b) = (0, 0) ↔ a = 0 ∧ b = 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Exact CNOT sign on 2-qubit Pauli pairs: `-1` on `(X, Z)` and `(Y, Y)`, `+1` otherwise. -/
@[expose] def cnotSign : Fin 4 × Fin 4 → ℝ
  | (1, 3) => -1
  | (2, 2) => -1
  | _ => 1

private theorem cnotPerm_invol (ab : Fin 4 × Fin 4) : cnotPerm (cnotPerm ab) = ab := by
  rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private theorem cnotSign_sq (ab : Fin 4 × Fin 4) : (cnotSign ab) ^ 2 = 1 := by
  rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [cnotSign]

private theorem conj_pauli2_cnot (a b : Fin 4) :
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ᴴ * pauliString ![a, b] *
        (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      ((cnotSign (a, b) : ℝ) : ℂ) • pauliString ![(cnotPerm (a, b)).1, (cnotPerm (a, b)).2] := by
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℂ,
      (∑ z : Fin 2 → Bool, f z) = ∑ b0 : Bool, ∑ b1 : Bool, f ![b0, b1] := fun f => by
    rw [← (Fintype.sum_equiv (finTwoArrowEquiv Bool).symm _ _ fun _ => rfl),
      Fintype.sum_prod_type]
    rfl
  ext y x
  have hy : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  rw [hy, hx]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    hsum2, Gate.cnot_apply, pauliString_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hupd : ∀ u0 u1 v0 v1 : Bool,
      (![u0, u1] : Fin 2 → Bool) = Function.update ![v0, v1] 1 (v1 ^^ v0) ↔
        u0 = v0 ∧ u1 = (v1 ^^ v0) := by
    intro u0 u1 v0 v1
    constructor
    · intro h; exact ⟨congrFun h 0, by simpa [Function.update] using congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; funext i; fin_cases i <;> simp [Function.update]
  simp only [hupd, Fintype.sum_bool]
  generalize y 0 = y0, y 1 = y1, x 0 = x0, x 1 = x1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases a <;> fin_cases b <;> cases y0 <;> cases y1 <;> cases x0 <;> cases x1 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cnotSign, cnotPerm,
      pauliOp_zero, pauliOp_one, pauliOp_two, pauliOp_three,
      Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.bne_false, Bool.bne_true,
      Bool.not_false, Bool.not_true, and_self, and_false, false_and, ↓reduceIte,
      star_zero, star_one, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      neg_mul, mul_neg, neg_neg, Complex.ofReal_one, Complex.ofReal_neg]
  all_goals first | linear_combination hI | linear_combination -hI | ring

/-- Exact CZ permutation on 2-qubit Pauli pairs `(a, b)`. -/
@[expose] def czPerm : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (0, 0)
  | (0, 1) => (3, 1)
  | (0, 2) => (3, 2)
  | (0, 3) => (0, 3)
  | (1, 0) => (1, 3)
  | (1, 1) => (2, 2)
  | (1, 2) => (2, 1)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (1, 2)
  | (2, 2) => (1, 1)
  | (2, 3) => (2, 0)
  | (3, 0) => (3, 0)
  | (3, 1) => (0, 1)
  | (3, 2) => (0, 2)
  | (3, 3) => (3, 3)

/-- `czPerm` on a pair with first entry `0`. -/
theorem czPerm_zero_left (b : Fin 4) :
    czPerm (0, b) = (if b = 1 ∨ b = 2 then 3 else 0, b) := by
  fin_cases b <;> rfl

/-- `czPerm` on a pair with first entry `1`. -/
theorem czPerm_one_left (b : Fin 4) :
    czPerm (1, b) = match b with | 0 => (1, 3) | 1 => (2, 2) | 2 => (2, 1) | 3 => (1, 0) := by
  fin_cases b <;> rfl

/-- `czPerm` on a pair with first entry `2`. -/
theorem czPerm_two_left (b : Fin 4) :
    czPerm (2, b) = match b with | 0 => (2, 3) | 1 => (1, 2) | 2 => (1, 1) | 3 => (2, 0) := by
  fin_cases b <;> rfl

/-- `czPerm` on a pair with first entry `3`. -/
theorem czPerm_three_left (b : Fin 4) :
    czPerm (3, b) = (if b = 1 ∨ b = 2 then 0 else 3, b) := by
  fin_cases b <;> rfl

/-- Exact CZ sign on 2-qubit Pauli pairs: `-1` on `(X, Y)` and `(Y, X)`, `+1` otherwise. -/
@[expose] def czSign : Fin 4 × Fin 4 → ℝ
  | (1, 2) => -1
  | (2, 1) => -1
  | _ => 1

private theorem czPerm_invol (ab : Fin 4 × Fin 4) : czPerm (czPerm ab) = ab := by
  rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private theorem czSign_sq (ab : Fin 4 × Fin 4) : (czSign ab) ^ 2 = 1 := by
  rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [czSign]

private theorem conj_pauli2_cz (a b : Fin 4) :
    (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ᴴ * pauliString ![a, b] *
        (gateCZ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      ((czSign (a, b) : ℝ) : ℂ) • pauliString ![(czPerm (a, b)).1, (czPerm (a, b)).2] := by
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℂ,
      (∑ z : Fin 2 → Bool, f z) = ∑ b0 : Bool, ∑ b1 : Bool, f ![b0, b1] := fun f => by
    rw [← (Fintype.sum_equiv (finTwoArrowEquiv Bool).symm _ _ fun _ => rfl),
      Fintype.sum_prod_type]
    rfl
  ext y x
  have hy : y = ![y 0, y 1] := funext fun i => by fin_cases i <;> rfl
  have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  rw [hy, hx]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    hsum2, gateCZ_apply, pauliString_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne2 : ∀ u0 u1 v0 v1 : Bool,
      (![u0, u1] : Fin 2 → Bool) = ![v0, v1] ↔ u0 = v0 ∧ u1 = v1 := by
    intro u0 u1 v0 v1; exact ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [hne2, Fintype.sum_bool]
  generalize y 0 = y0, y 1 = y1, x 0 = x0, x 1 = x1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases a <;> fin_cases b <;> cases y0 <;> cases y1 <;> cases x0 <;> cases x1 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, czSign, czPerm,
      pauliOp_zero, pauliOp_one, pauliOp_two, pauliOp_three,
      Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_self, Bool.and_false, Bool.false_and,
      and_self, and_false, false_and, ↓reduceIte,
      star_zero, star_one, star_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      neg_zero, neg_mul, mul_neg, neg_neg, Complex.ofReal_one, Complex.ofReal_neg]
  all_goals first | linear_combination hI | linear_combination -hI

/-! ### Lifting `1`- and `2`-qubit Pauli conjugations to `n` qubits -/

/-- Lift a single-qubit `1`-gate conjugation to `place (singleWire q) U` on `n` qubits. -/
theorem place_single_conj_pauliString {n : ℕ} (q : Fin n) (U : Gate 1)
    (M : Matrix Bool Bool ℂ) (hUM : ∀ a b : Bool, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => a) (fun _ => b) = M a b) (p : Fin n → Fin 4) :
    (place (singleWire q) U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * pauliString p *
        (place (singleWire q) U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      fun y x =>
        (Mᴴ * pauliOp (p q) * M) (y q) (x q) *
          ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (x i) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, place_apply, pauliString_apply]
  have hcond : ∀ a b : Fin n → Bool,
      (∀ j : Fin n, (¬∃ i : Fin 1, singleWire q i = j) → a j = b j) ↔
        ∀ j : Fin n, j ≠ q → a j = b j := by
    intro a b
    constructor
    · intro h j hj; exact h j (fun ⟨i, hi⟩ => hj (by rw [← hi, singleWire_apply]))
    · intro h j hj; exact h j (fun hq => hj ⟨0, by rw [singleWire_apply, hq]⟩)
  have hU_eq : ∀ a b : Fin n → Bool,
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (a ∘ singleWire q) (b ∘ singleWire q) =
        M (a q) (b q) := by
    intro a b
    have ha : a ∘ singleWire q = fun _ => a q := funext fun i => by simp [singleWire_apply]
    have hb : b ∘ singleWire q = fun _ => b q := funext fun i => by simp [singleWire_apply]
    rw [ha, hb, hUM]
  have hsum_upd : ∀ (u : Fin n → Bool) (f : (Fin n → Bool) → ℂ),
      (∑ z : Fin n → Bool, if (∀ j : Fin n, j ≠ q → z j = u j) then f z else 0) =
        ∑ b : Bool, f (Function.update u q b) := by
    intro u f
    rw [Fintype.sum_bool]
    have h1 : ∀ z : Fin n → Bool,
        (∀ j : Fin n, j ≠ q → z j = u j) ↔
          z = Function.update u q true ∨ z = Function.update u q false := by
      intro z
      constructor
      · intro h
        cases hz : z q
        · right; funext j; by_cases hj : j = q
          · subst hj; simp [hz]
          · simp [Function.update_of_ne hj, h j hj]
        · left; funext j; by_cases hj : j = q
          · subst hj; simp [hz]
          · simp [Function.update_of_ne hj, h j hj]
      · rintro (rfl | rfl) j hj <;> simp [Function.update_of_ne hj]
    have hne : Function.update u q true ≠ Function.update u q false := by
      intro h; have := congrFun h q; simp at this
    rw [Finset.sum_eq_add (Function.update u q true) (Function.update u q false) hne]
    · simp [h1]
    · intro z _ ⟨hz1, hz2⟩
      have : ¬(∀ j : Fin n, j ≠ q → z j = u j) := by rw [h1]; tauto
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinner_eq : ∀ z : Fin n → Bool,
      (∑ w : Fin n → Bool,
        star (if ∀ j, (¬∃ i, singleWire q i = j) → w j = y j then
            (U : Matrix _ _ ℂ) (w ∘ singleWire q) (y ∘ singleWire q) else 0) *
          ∏ i, pauliOp (p i) (w i) (z i)) =
      ∑ b₁ : Bool,
        star (M b₁ (y q)) * (pauliOp (p q) b₁ (z q) *
          ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (z i)) := by
    intro z
    have hstep : ∀ w : Fin n → Bool,
        star (if ∀ j, (¬∃ i, singleWire q i = j) → w j = y j then
            (U : Matrix _ _ ℂ) (w ∘ singleWire q) (y ∘ singleWire q) else 0) *
          (∏ i, pauliOp (p i) (w i) (z i)) =
        if ∀ j, j ≠ q → w j = y j then
          star (M (w q) (y q)) * ∏ i, pauliOp (p i) (w i) (z i) else 0 := by
      intro w
      rw [if_congr (hcond w y) rfl rfl]
      split_ifs
      · rw [hU_eq]
      · simp
    simp_rw [hstep]
    rw [hsum_upd y]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Function.update_self, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
      Function.update_self]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [hinner_eq]
  have houter : ∀ z : Fin n → Bool,
      (∑ b₁ : Bool, star (M b₁ (y q)) * (pauliOp (p q) b₁ (z q) *
          ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (z i))) *
        (if ∀ j, (¬∃ i, singleWire q i = j) → z j = x j then
          (U : Matrix _ _ ℂ) (z ∘ singleWire q) (x ∘ singleWire q) else 0) =
      if ∀ j, j ≠ q → z j = x j then
        (∑ b₁ : Bool, star (M b₁ (y q)) * (pauliOp (p q) b₁ (z q) *
          ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (z i))) * M (z q) (x q) else 0 := by
    intro z
    rw [if_congr (hcond z x) rfl rfl]
    split_ifs
    · rw [hU_eq]
    · simp
  simp_rw [houter]
  rw [hsum_upd x]
  simp only [Function.update_self]
  have hprod_upd : ∀ b₂ : Bool,
      (∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (Function.update x q b₂ i)) =
        ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (x i) := fun b₂ =>
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [hprod_upd]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  refine Finset.sum_congr rfl fun b₁ _ => by ring

/-- A product over `(univ.erase a).erase b` is unchanged when updating coordinates `a` and `b`. -/
private theorem prod_erase_two_update {n : ℕ} {α : Type*} (a b : Fin n) (g : Fin n → α)
    (u v : α) (F : Fin n → α → ℂ) :
    (∏ i ∈ (Finset.univ.erase a).erase b, F i (Function.update (Function.update g a u) b v i)) =
      ∏ i ∈ (Finset.univ.erase a).erase b, F i (g i) :=
  Finset.prod_congr rfl fun i hi => by
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [Function.update_of_ne hib, Function.update_of_ne hia]

/-- Lift a 2-qubit gate conjugation to `place (twoWire a b hne) U` on `n` qubits. -/
private theorem place_two_conj_pauliString {n : ℕ} (a b : Fin n) (hne : a ≠ b) (U : Gate 2)
    (p : Fin n → Fin 4) :
    (place (twoWire a b hne) U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ * pauliString p *
        (place (twoWire a b hne) U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      fun y x =>
        ((U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)ᴴ * pauliString ![p a, p b] *
            (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) ![y a, y b] ![x a, x b] *
          ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (y i) (x i) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, place_apply, pauliString_apply]
  have hcond : ∀ u v : Fin n → Bool,
      (∀ j : Fin n, (¬∃ i : Fin 2, twoWire a b hne i = j) → u j = v j) ↔
        ∀ j : Fin n, j ≠ a ∧ j ≠ b → u j = v j := by
    intro u v
    constructor
    · intro h j ⟨hja, hjb⟩
      exact h j (by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hja (by simpa [twoWire_zero] using hi.symm)
        · exact hjb (by simpa [twoWire_one] using hi.symm))
    · intro h j hj
      exact h j ⟨fun hja => hj ⟨0, by rw [twoWire_zero, hja]⟩,
                 fun hjb => hj ⟨1, by rw [twoWire_one, hjb]⟩⟩
  have hcomp : ∀ u : Fin n → Bool, u ∘ twoWire a b hne = ![u a, u b] := by
    intro u; funext i; fin_cases i
    · simp [twoWire_zero]
    · simp [twoWire_one]
  have hsum_upd2 : ∀ (u : Fin n → Bool) (f : (Fin n → Bool) → ℂ),
      (∑ z : Fin n → Bool, if (∀ j : Fin n, j ≠ a ∧ j ≠ b → z j = u j) then f z else 0) =
        ∑ v : Fin 2 → Bool, f (Function.update (Function.update u a (v 0)) b (v 1)) := by
    intro u f
    let φ : (Fin 2 → Bool) ↪ (Fin n → Bool) :=
      ⟨fun v => Function.update (Function.update u a (v 0)) b (v 1), by
        intro v₁ v₂ hv
        funext i
        fin_cases i
        · have h := congrFun hv a
          simpa [Function.update_of_ne hne] using h
        · have h := congrFun hv b
          simpa using h⟩
    have hφ : ∀ v : Fin 2 → Bool,
        φ v = Function.update (Function.update u a (v 0)) b (v 1) := fun _ => rfl
    have hfilt : Finset.univ.filter (fun z : Fin n → Bool => ∀ j, j ≠ a ∧ j ≠ b → z j = u j) =
        Finset.univ.map φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hz
        refine ⟨![z a, z b], ?_⟩
        rw [hφ]
        funext j
        by_cases hjb : j = b
        · subst hjb; simp
        · by_cases hja : j = a
          · subst hja; simp [Function.update_of_ne hne]
          · simp [Function.update_of_ne hjb, Function.update_of_ne hja, hz j ⟨hja, hjb⟩]
      · rintro ⟨v, rfl⟩ j ⟨hja, hjb⟩
        rw [hφ]
        simp [Function.update_of_ne hjb, Function.update_of_ne hja]
    rw [← Finset.sum_filter, hfilt, Finset.sum_map]
    rfl
  have hsplit_prod : ∀ u v : Fin n → Bool,
      (∏ i : Fin n, pauliOp (p i) (u i) (v i)) =
        pauliString ![p a, p b] ![u a, u b] ![v a, v b] *
          ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (u i) (v i) := by
    intro u v
    have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _ hba, pauliString_apply, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinner_eq : ∀ z : Fin n → Bool,
      (∑ w : Fin n → Bool,
        star (if ∀ j, (¬∃ i, twoWire a b hne i = j) → w j = y j then
            (U : Matrix _ _ ℂ) (w ∘ twoWire a b hne) (y ∘ twoWire a b hne) else 0) *
          ∏ i, pauliOp (p i) (w i) (z i)) =
      ∑ v₁ : Fin 2 → Bool,
        star ((U : Matrix _ _ ℂ) v₁ ![y a, y b]) *
          (pauliString ![p a, p b] v₁ ![z a, z b] *
            ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (y i) (z i)) := by
    intro z
    have hstep : ∀ w : Fin n → Bool,
        star (if ∀ j, (¬∃ i, twoWire a b hne i = j) → w j = y j then
            (U : Matrix _ _ ℂ) (w ∘ twoWire a b hne) (y ∘ twoWire a b hne) else 0) *
          (∏ i, pauliOp (p i) (w i) (z i)) =
        if ∀ j, j ≠ a ∧ j ≠ b → w j = y j then
          star ((U : Matrix _ _ ℂ) ![w a, w b] ![y a, y b]) *
            (pauliString ![p a, p b] ![w a, w b] ![z a, z b] *
              ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (w i) (z i)) else 0 := by
      intro w
      rw [if_congr (hcond w y) rfl rfl, hcomp w, hcomp y, hsplit_prod w z]
      split_ifs <;> simp
    simp_rw [hstep]
    rw [hsum_upd2 y]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    have hv1 : ![Function.update (Function.update y a (v₁ 0)) b (v₁ 1) a,
                 Function.update (Function.update y a (v₁ 0)) b (v₁ 1) b] = v₁ := by
      funext i; fin_cases i
      · simp [Function.update_of_ne hne]
      · simp
    rw [hv1]
    congr 2
    exact prod_erase_two_update a b y (v₁ 0) (v₁ 1) fun i bi => pauliOp (p i) bi (z i)
  simp_rw [hinner_eq]
  have houter : ∀ z : Fin n → Bool,
      (∑ v₁ : Fin 2 → Bool, star ((U : Matrix _ _ ℂ) v₁ ![y a, y b]) *
          (pauliString ![p a, p b] v₁ ![z a, z b] *
            ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (y i) (z i))) *
        (if ∀ j, (¬∃ i, twoWire a b hne i = j) → z j = x j then
          (U : Matrix _ _ ℂ) (z ∘ twoWire a b hne) (x ∘ twoWire a b hne) else 0) =
      if ∀ j, j ≠ a ∧ j ≠ b → z j = x j then
        (∑ v₁ : Fin 2 → Bool, star ((U : Matrix _ _ ℂ) v₁ ![y a, y b]) *
          (pauliString ![p a, p b] v₁ ![z a, z b] *
            ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (y i) (z i))) *
          (U : Matrix _ _ ℂ) ![z a, z b] ![x a, x b] else 0 := by
    intro z
    rw [if_congr (hcond z x) rfl rfl, hcomp z, hcomp x]
    split_ifs <;> simp
  simp_rw [houter]
  rw [hsum_upd2 x]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₂ _ => ?_
  have hv2 : ![Function.update (Function.update x a (v₂ 0)) b (v₂ 1) a,
               Function.update (Function.update x a (v₂ 0)) b (v₂ 1) b] = v₂ := by
    funext i; fin_cases i
    · simp [Function.update_of_ne hne]
    · simp
  have hprod_x :
      (∏ i ∈ (Finset.univ.erase a).erase b,
          pauliOp (p i) (y i) (Function.update (Function.update x a (v₂ 0)) b (v₂ 1) i)) =
        ∏ i ∈ (Finset.univ.erase a).erase b, pauliOp (p i) (y i) (x i) :=
    prod_erase_two_update a b x (v₂ 0) (v₂ 1) fun i bi => pauliOp (p i) (y i) bi
  rw [hv2]
  simp_rw [hprod_x]
  refine Finset.sum_congr rfl fun v₁ _ => by rw [pauliString_apply]; ring

/-- Exact conjugation of `pauliString p` by `place (singleWire q) Gate.hadamard`. -/
theorem conj_pauliString_hadamard {n : ℕ} (q : Fin n) (p : Fin n → Fin 4) :
    (place (singleWire q) Gate.hadamard : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        pauliString p *
        (place (singleWire q) Gate.hadamard : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((hadamardSign (p q) : ℝ) : ℂ) • pauliString (Function.update p q (hadamardPerm (p q))) := by
  rw [place_single_conj_pauliString q Gate.hadamard Gate.hadamardMatrix
    (fun a b => Gate.hadamard_apply _ _), conj_pauliOp_hadamard]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q), Function.update_self]
  have herase : (∏ i ∈ Finset.univ.erase q, pauliOp (Function.update p q (hadamardPerm (p q)) i)
      (y i) (x i)) = ∏ i ∈ Finset.univ.erase q, pauliOp (p i) (y i) (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase]
  ring

/-- Exact conjugation of `pauliString p` by `place (twoWire a b hne) Gate.cnot`. -/
theorem conj_pauliString_cnot {n : ℕ} (a b : Fin n) (hne : a ≠ b) (p : Fin n → Fin 4) :
    (place (twoWire a b hne) Gate.cnot : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        pauliString p *
        (place (twoWire a b hne) Gate.cnot : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((cnotSign (p a, p b) : ℝ) : ℂ) •
        pauliString (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
          (cnotPerm (p a, p b)).2) := by
  rw [place_two_conj_pauliString a b hne Gate.cnot p, conj_pauli2_cnot]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _ hba,
    Function.update_of_ne hne, Function.update_self, Function.update_self]
  rw [prod_erase_two_update a b p (cnotPerm (p a, p b)).1 (cnotPerm (p a, p b)).2
    fun i pi => pauliOp pi (y i) (x i)]
  ring

/-- Exact conjugation of `pauliString p` by `place (twoWire a b hne) gateCZ`. -/
theorem conj_pauliString_cz {n : ℕ} (a b : Fin n) (hne : a ≠ b) (p : Fin n → Fin 4) :
    (place (twoWire a b hne) gateCZ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        pauliString p *
        (place (twoWire a b hne) gateCZ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((czSign (p a, p b) : ℝ) : ℂ) •
        pauliString (Function.update (Function.update p a (czPerm (p a, p b)).1) b
          (czPerm (p a, p b)).2) := by
  rw [place_two_conj_pauliString a b hne gateCZ p, conj_pauli2_cz]
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, pauliString_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _ hba,
    Function.update_of_ne hne, Function.update_self, Function.update_self]
  rw [prod_erase_two_update a b p (czPerm (p a, p b)).1 (czPerm (p a, p b)).2
    fun i pi => pauliOp pi (y i) (x i)]
  ring

/-! ### Exact 2-copy Clifford pullback operators -/

/-- Backward 2-copy pullback for a Hadamard gate on qubit `q`. -/
def hadamardPullback {n : ℕ} (q : Fin n) (T : PauliPairTensor n) : PauliPairTensor n :=
  fun p₁ p₂ =>
    hadamardSign (p₁ q) * hadamardSign (p₂ q) *
      T (Function.update p₁ q (hadamardPerm (p₁ q)))
        (Function.update p₂ q (hadamardPerm (p₂ q)))

/-- Application formula for `hadamardPullback`. -/
theorem hadamardPullback_apply {n : ℕ} (q : Fin n) (T : PauliPairTensor n)
    (p₁ p₂ : Fin n → Fin 4) :
    hadamardPullback q T p₁ p₂ =
      hadamardSign (p₁ q) * hadamardSign (p₂ q) *
        T (Function.update p₁ q (hadamardPerm (p₁ q)))
          (Function.update p₂ q (hadamardPerm (p₂ q))) := by
  unfold hadamardPullback; rfl

/-- Diagonal Hadamard pullback (sign-free). -/
def diagHadamardPullback {n : ℕ} (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  fun p => w (Function.update p q (hadamardPerm (p q)))

/-- Application formula for `diagHadamardPullback`. -/
theorem diagHadamardPullback_apply {n : ℕ} (q : Fin n) (w : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    diagHadamardPullback q w p = w (Function.update p q (hadamardPerm (p q))) := by
  unfold diagHadamardPullback; rfl

/-- `hadamardPullback` preserves diagonality with zero signs. -/
theorem hadamardPullback_pauliDiag {n : ℕ} (q : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    hadamardPullback q (pauliDiag w) = pauliDiag (diagHadamardPullback q w) := by
  funext p₁ p₂
  unfold hadamardPullback pauliDiag diagHadamardPullback
  have heq : Function.update p₁ q (hadamardPerm (p₁ q)) =
      Function.update p₂ q (hadamardPerm (p₂ q)) ↔ p₁ = p₂ := by
    constructor
    · intro h
      funext i
      by_cases hi : i = q
      · subst hi
        have hq := congrFun h i
        simp only [Function.update_self] at hq
        rw [← hadamardPerm_invol (p₁ i), hq, hadamardPerm_invol]
      · have := congrFun h i; simpa [Function.update_of_ne hi] using this
    · rintro rfl; rfl
  rw [if_congr heq rfl rfl]
  split_ifs with h
  · subst h
    have hsq := hadamardSign_sq (p₁ q)
    rw [← sq, hsq, one_mul]
  · ring

/-- Backward 2-copy pullback for `CNOT(a → b)`. -/
def cnotPullback {n : ℕ} (a b : Fin n) (T : PauliPairTensor n) : PauliPairTensor n :=
  fun p₁ p₂ =>
    cnotSign (p₁ a, p₁ b) * cnotSign (p₂ a, p₂ b) *
      T (Function.update (Function.update p₁ a (cnotPerm (p₁ a, p₁ b)).1) b
          (cnotPerm (p₁ a, p₁ b)).2)
        (Function.update (Function.update p₂ a (cnotPerm (p₂ a, p₂ b)).1) b
          (cnotPerm (p₂ a, p₂ b)).2)

/-- Application formula for `cnotPullback`. -/
theorem cnotPullback_apply {n : ℕ} (a b : Fin n) (T : PauliPairTensor n)
    (p₁ p₂ : Fin n → Fin 4) :
    cnotPullback a b T p₁ p₂ =
      cnotSign (p₁ a, p₁ b) * cnotSign (p₂ a, p₂ b) *
        T (Function.update (Function.update p₁ a (cnotPerm (p₁ a, p₁ b)).1) b
            (cnotPerm (p₁ a, p₁ b)).2)
          (Function.update (Function.update p₂ a (cnotPerm (p₂ a, p₂ b)).1) b
            (cnotPerm (p₂ a, p₂ b)).2) := by
  unfold cnotPullback; rfl

/-- Diagonal CNOT pullback (sign-free). -/
def diagCnotPullback {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  fun p => w (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
    (cnotPerm (p a, p b)).2)

/-- Application formula for `diagCnotPullback`. -/
theorem diagCnotPullback_apply {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    diagCnotPullback a b w p =
      w (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
        (cnotPerm (p a, p b)).2) := by
  unfold diagCnotPullback; rfl

/-- `cnotPullback` preserves diagonality with zero signs. -/
theorem cnotPullback_pauliDiag {n : ℕ} (a b : Fin n) (hne : a ≠ b) (w : (Fin n → Fin 4) → ℝ) :
    cnotPullback a b (pauliDiag w) = pauliDiag (diagCnotPullback a b w) := by
  funext p₁ p₂
  unfold cnotPullback pauliDiag diagCnotPullback
  have heq :
      Function.update (Function.update p₁ a (cnotPerm (p₁ a, p₁ b)).1) b
          (cnotPerm (p₁ a, p₁ b)).2 =
        Function.update (Function.update p₂ a (cnotPerm (p₂ a, p₂ b)).1) b
          (cnotPerm (p₂ a, p₂ b)).2 ↔ p₁ = p₂ := by
    constructor
    · intro h
      have ha := congrFun h a
      have hb := congrFun h b
      simp only [Function.update_of_ne hne, Function.update_self] at ha hb
      have hpair : cnotPerm (p₁ a, p₁ b) = cnotPerm (p₂ a, p₂ b) := Prod.ext ha hb
      have hpair' : (p₁ a, p₁ b) = (p₂ a, p₂ b) := by
        rw [← cnotPerm_invol (p₁ a, p₁ b), hpair, cnotPerm_invol]
      funext i
      by_cases hib : i = b
      · subst hib; exact congrArg Prod.snd hpair'
      · by_cases hia : i = a
        · subst hia; exact congrArg Prod.fst hpair'
        · have hi := congrFun h i
          simpa [Function.update_of_ne hib, Function.update_of_ne hia] using hi
    · rintro rfl; rfl
  rw [if_congr heq rfl rfl]
  split_ifs with h
  · subst h
    have hsq := cnotSign_sq (p₁ a, p₁ b)
    rw [← sq, hsq, one_mul]
  · ring

/-- Backward 2-copy pullback for `CZ(a, b)`. -/
def czPullback {n : ℕ} (a b : Fin n) (T : PauliPairTensor n) : PauliPairTensor n :=
  fun p₁ p₂ =>
    czSign (p₁ a, p₁ b) * czSign (p₂ a, p₂ b) *
      T (Function.update (Function.update p₁ a (czPerm (p₁ a, p₁ b)).1) b
          (czPerm (p₁ a, p₁ b)).2)
        (Function.update (Function.update p₂ a (czPerm (p₂ a, p₂ b)).1) b
          (czPerm (p₂ a, p₂ b)).2)

/-- Application formula for `czPullback`. -/
theorem czPullback_apply {n : ℕ} (a b : Fin n) (T : PauliPairTensor n)
    (p₁ p₂ : Fin n → Fin 4) :
    czPullback a b T p₁ p₂ =
      czSign (p₁ a, p₁ b) * czSign (p₂ a, p₂ b) *
        T (Function.update (Function.update p₁ a (czPerm (p₁ a, p₁ b)).1) b
            (czPerm (p₁ a, p₁ b)).2)
          (Function.update (Function.update p₂ a (czPerm (p₂ a, p₂ b)).1) b
            (czPerm (p₂ a, p₂ b)).2) := by
  unfold czPullback; rfl

/-- Diagonal CZ pullback (sign-free). -/
def diagCzPullback {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ) :
    (Fin n → Fin 4) → ℝ :=
  fun p => w (Function.update (Function.update p a (czPerm (p a, p b)).1) b
    (czPerm (p a, p b)).2)

/-- Application formula for `diagCzPullback`. -/
theorem diagCzPullback_apply {n : ℕ} (a b : Fin n) (w : (Fin n → Fin 4) → ℝ)
    (p : Fin n → Fin 4) :
    diagCzPullback a b w p =
      w (Function.update (Function.update p a (czPerm (p a, p b)).1) b
        (czPerm (p a, p b)).2) := by
  unfold diagCzPullback; rfl

/-- `czPullback` preserves diagonality with zero signs. -/
theorem czPullback_pauliDiag {n : ℕ} (a b : Fin n) (hne : a ≠ b) (w : (Fin n → Fin 4) → ℝ) :
    czPullback a b (pauliDiag w) = pauliDiag (diagCzPullback a b w) := by
  funext p₁ p₂
  unfold czPullback pauliDiag diagCzPullback
  have heq :
      Function.update (Function.update p₁ a (czPerm (p₁ a, p₁ b)).1) b
          (czPerm (p₁ a, p₁ b)).2 =
        Function.update (Function.update p₂ a (czPerm (p₂ a, p₂ b)).1) b
          (czPerm (p₂ a, p₂ b)).2 ↔ p₁ = p₂ := by
    constructor
    · intro h
      have ha := congrFun h a
      have hb := congrFun h b
      simp only [Function.update_of_ne hne, Function.update_self] at ha hb
      have hpair : czPerm (p₁ a, p₁ b) = czPerm (p₂ a, p₂ b) := Prod.ext ha hb
      have hpair' : (p₁ a, p₁ b) = (p₂ a, p₂ b) := by
        rw [← czPerm_invol (p₁ a, p₁ b), hpair, czPerm_invol]
      funext i
      by_cases hib : i = b
      · subst hib; exact congrArg Prod.snd hpair'
      · by_cases hia : i = a
        · subst hia; exact congrArg Prod.fst hpair'
        · have hi := congrFun h i
          simpa [Function.update_of_ne hib, Function.update_of_ne hia] using hi
    · rintro rfl; rfl
  rw [if_congr heq rfl rfl]
  split_ifs with h
  · subst h
    have hsq := czSign_sq (p₁ a, p₁ b)
    rw [← sq, hsq, one_mul]
  · ring

/-! ### Generic Clifford pullback lemma for `circuit2CopyExpect` and `circuit2CopyDerivSq` -/

/-- Left-multiplication of `U` by `G` conjugates the observable in `realCostExpectation`. -/
theorem realCostExpectation_mul_left {n : ℕ}
    (ρ H G U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    realCostExpectation ρ H (G * U) = realCostExpectation ρ (Gᴴ * H * G) U := by
  rw [realCostExpectation_eq, realCostExpectation_eq, costExpectation_eq, costExpectation_eq,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem realCostExpectation_real_smul {n : ℕ}
    (ρ H U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (s : ℝ) :
    realCostExpectation ρ ((s : ℂ) • H) U = s * realCostExpectation ρ H U := by
  rw [realCostExpectation_eq, realCostExpectation_eq, costExpectation_eq, costExpectation_eq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp

private theorem clifford_peel_expect {n m : ℕ} (C G : PQC n m)
    (perm : (Fin n → Fin 4) ≃ (Fin n → Fin 4)) (sgn : (Fin n → Fin 4) → ℝ)
    (hG : ∀ (θ : Fin m → ℝ) (p : Fin n → Fin 4),
      (G.unitary θ : Matrix _ _ ℂ)ᴴ * pauliString p * (G.unitary θ : Matrix _ _ ℂ) =
        ((sgn p : ℝ) : ℂ) • pauliString (perm p))
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect (C ++ G) T ρ θ =
      circuit2CopyExpect C
        (fun p₁ p₂ => sgn (perm.symm p₁) * sgn (perm.symm p₂) * T (perm.symm p₁) (perm.symm p₂))
        ρ θ := by
  unfold circuit2CopyExpect
  have hstep : ∀ p : Fin n → Fin 4,
      realCostExpectation ρ (pauliString p) ((C ++ G).unitary θ : Matrix _ _ ℂ) =
        sgn p * realCostExpectation ρ (pauliString (perm p)) (C.unitary θ : Matrix _ _ ℂ) := by
    intro p
    rw [PQC.unitary_append]
    change realCostExpectation ρ (pauliString p)
      ((G.unitary θ : Matrix _ _ ℂ) * (C.unitary θ : Matrix _ _ ℂ)) = _
    rw [realCostExpectation_mul_left, hG θ p, realCostExpectation_real_smul]
  simp_rw [hstep]
  refine Fintype.sum_equiv perm _ _ fun p₁ => ?_
  refine Fintype.sum_equiv perm _ _ fun p₂ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

private theorem clifford_peel_derivSq {n m : ℕ} (C G : PQC n m) (j : Fin m)
    (hG0 : ∀ θ t, G.unitary (Function.update θ j t) = G.unitary θ)
    (perm : (Fin n → Fin 4) ≃ (Fin n → Fin 4)) (sgn : (Fin n → Fin 4) → ℝ)
    (hG : ∀ (θ : Fin m → ℝ) (p : Fin n → Fin 4),
      (G.unitary θ : Matrix _ _ ℂ)ᴴ * pauliString p * (G.unitary θ : Matrix _ _ ℂ) =
        ((sgn p : ℝ) : ℂ) • pauliString (perm p))
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyDerivSq (C ++ G) j T ρ θ =
      circuit2CopyDerivSq C j
        (fun p₁ p₂ => sgn (perm.symm p₁) * sgn (perm.symm p₂) * T (perm.symm p₁) (perm.symm p₂))
        ρ θ := by
  unfold circuit2CopyDerivSq
  have hstep : ∀ p : Fin n → Fin 4,
      partialDeriv (fun φ => realCostExpectation ρ (pauliString p)
          ((C ++ G).unitary φ : Matrix _ _ ℂ)) j θ =
        sgn p * partialDeriv (fun φ => realCostExpectation ρ (pauliString (perm p))
          (C.unitary φ : Matrix _ _ ℂ)) j θ := by
    intro p
    rw [partialDeriv_eq, partialDeriv_eq]
    have hfn : (fun t => realCostExpectation ρ (pauliString p)
        ((C ++ G).unitary (Function.update θ j t) : Matrix _ _ ℂ)) =
        fun t => sgn p * realCostExpectation ρ (pauliString (perm p))
          (C.unitary (Function.update θ j t) : Matrix _ _ ℂ) := by
      funext t
      rw [PQC.unitary_append, hG0 θ t]
      change realCostExpectation ρ (pauliString p)
        ((G.unitary θ : Matrix _ _ ℂ) * (C.unitary (Function.update θ j t) : Matrix _ _ ℂ)) = _
      rw [realCostExpectation_mul_left, hG θ p, realCostExpectation_real_smul]
    rw [hfn, deriv_const_mul_field]
  simp_rw [hstep]
  refine Fintype.sum_equiv perm _ _ fun p₁ => ?_
  refine Fintype.sum_equiv perm _ _ fun p₂ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

private def hadamardEquiv {n : ℕ} (q : Fin n) : (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
  { toFun := fun p => Function.update p q (hadamardPerm (p q))
    invFun := fun p => Function.update p q (hadamardPerm (p q))
    left_inv := fun p => by
      funext i; by_cases hi : i = q
      · subst hi; simp [hadamardPerm_invol]
      · simp [Function.update_of_ne hi]
    right_inv := fun p => by
      funext i; by_cases hi : i = q
      · subst hi; simp [hadamardPerm_invol]
      · simp [Function.update_of_ne hi] }

private def cnotEquiv {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
  { toFun := fun p => Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
      (cnotPerm (p a, p b)).2
    invFun := fun p => Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
      (cnotPerm (p a, p b)).2
    left_inv := fun p => by
      funext i
      dsimp only
      have ha : Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
          (cnotPerm (p a, p b)).2 a = (cnotPerm (p a, p b)).1 := by
        simp [Function.update_of_ne hne]
      have hb : Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
          (cnotPerm (p a, p b)).2 b = (cnotPerm (p a, p b)).2 := by simp
      have hin : cnotPerm (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
            (cnotPerm (p a, p b)).2 a,
          Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
            (cnotPerm (p a, p b)).2 b) = (p a, p b) := by
        rw [ha, hb, cnotPerm_invol]
      by_cases hib : i = b
      · subst hib; rw [Function.update_self]; exact congrArg Prod.snd hin
      · by_cases hia : i = a
        · subst hia
          rw [Function.update_of_ne hne, Function.update_self]
          exact congrArg Prod.fst hin
        · simp [Function.update_of_ne hib, Function.update_of_ne hia]
    right_inv := fun p => by
      funext i
      dsimp only
      have ha : Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
          (cnotPerm (p a, p b)).2 a = (cnotPerm (p a, p b)).1 := by
        simp [Function.update_of_ne hne]
      have hb : Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
          (cnotPerm (p a, p b)).2 b = (cnotPerm (p a, p b)).2 := by simp
      have hin : cnotPerm (Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
            (cnotPerm (p a, p b)).2 a,
          Function.update (Function.update p a (cnotPerm (p a, p b)).1) b
            (cnotPerm (p a, p b)).2 b) = (p a, p b) := by
        rw [ha, hb, cnotPerm_invol]
      by_cases hib : i = b
      · subst hib; rw [Function.update_self]; exact congrArg Prod.snd hin
      · by_cases hia : i = a
        · subst hia
          rw [Function.update_of_ne hne, Function.update_self]
          exact congrArg Prod.fst hin
        · simp [Function.update_of_ne hib, Function.update_of_ne hia] }

private def czEquiv {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    (Fin n → Fin 4) ≃ (Fin n → Fin 4) :=
  { toFun := fun p => Function.update (Function.update p a (czPerm (p a, p b)).1) b
      (czPerm (p a, p b)).2
    invFun := fun p => Function.update (Function.update p a (czPerm (p a, p b)).1) b
      (czPerm (p a, p b)).2
    left_inv := fun p => by
      funext i
      dsimp only
      have ha : Function.update (Function.update p a (czPerm (p a, p b)).1) b
          (czPerm (p a, p b)).2 a = (czPerm (p a, p b)).1 := by
        simp [Function.update_of_ne hne]
      have hb : Function.update (Function.update p a (czPerm (p a, p b)).1) b
          (czPerm (p a, p b)).2 b = (czPerm (p a, p b)).2 := by simp
      have hin : czPerm (Function.update (Function.update p a (czPerm (p a, p b)).1) b
            (czPerm (p a, p b)).2 a,
          Function.update (Function.update p a (czPerm (p a, p b)).1) b
            (czPerm (p a, p b)).2 b) = (p a, p b) := by
        rw [ha, hb, czPerm_invol]
      by_cases hib : i = b
      · subst hib; rw [Function.update_self]; exact congrArg Prod.snd hin
      · by_cases hia : i = a
        · subst hia
          rw [Function.update_of_ne hne, Function.update_self]
          exact congrArg Prod.fst hin
        · simp [Function.update_of_ne hib, Function.update_of_ne hia]
    right_inv := fun p => by
      funext i
      dsimp only
      have ha : Function.update (Function.update p a (czPerm (p a, p b)).1) b
          (czPerm (p a, p b)).2 a = (czPerm (p a, p b)).1 := by
        simp [Function.update_of_ne hne]
      have hb : Function.update (Function.update p a (czPerm (p a, p b)).1) b
          (czPerm (p a, p b)).2 b = (czPerm (p a, p b)).2 := by simp
      have hin : czPerm (Function.update (Function.update p a (czPerm (p a, p b)).1) b
            (czPerm (p a, p b)).2 a,
          Function.update (Function.update p a (czPerm (p a, p b)).1) b
            (czPerm (p a, p b)).2 b) = (p a, p b) := by
        rw [ha, hb, czPerm_invol]
      by_cases hib : i = b
      · subst hib; rw [Function.update_self]; exact congrArg Prod.snd hin
      · by_cases hia : i = a
        · subst hia
          rw [Function.update_of_ne hne, Function.update_self]
          exact congrArg Prod.fst hin
        · simp [Function.update_of_ne hib, Function.update_of_ne hia] }

/-- Pointwise Hadamard pullback for `circuit2CopyExpect`. -/
theorem circuit2CopyExpect_append_hadamard {n m : ℕ} (C : PQC n m) (q : Fin n)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect (C ++ [.hadamard q]) T ρ θ =
      circuit2CopyExpect C (hadamardPullback q T) ρ θ := by
  have hG : ∀ (φ : Fin m → ℝ) (p : Fin n → Fin 4),
      (PQC.unitary [.hadamard q] φ : Matrix _ _ ℂ)ᴴ * pauliString p *
          (PQC.unitary [.hadamard q] φ : Matrix _ _ ℂ) =
        ((hadamardSign (p q) : ℝ) : ℂ) • pauliString (hadamardEquiv q p) := by
    intro φ p
    rw [PQC.unitary_cons, PQC.unitary_nil, one_mul, ParameterizedGate.toPlacedGate_hadamard]
    exact conj_pauliString_hadamard q p
  rw [clifford_peel_expect C [.hadamard q] (hadamardEquiv q) (fun p => hadamardSign (p q)) hG]
  refine circuit2CopyExpect_congr_tensor C (fun p₁ p₂ => ?_) ρ θ
  have hs : ∀ p : Fin n → Fin 4, hadamardSign (hadamardPerm (p q)) = hadamardSign (p q) := by
    intro p; generalize p q = a; fin_cases a <;> rfl
  simp [hadamardPullback, hadamardEquiv, hs]

/-- Pointwise Hadamard pullback for `circuit2CopyDerivSq`. -/
theorem circuit2CopyDerivSq_append_hadamard {n m : ℕ} (C : PQC n m) (j : Fin m) (q : Fin n)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyDerivSq (C ++ [.hadamard q]) j T ρ θ =
      circuit2CopyDerivSq C j (hadamardPullback q T) ρ θ := by
  have hG0 : ∀ φ t, PQC.unitary ([.hadamard q] : PQC n m) (Function.update φ j t) =
      PQC.unitary [.hadamard q] φ := fun φ t => by
    simp [PQC.unitary_cons, PQC.unitary_nil]
  have hG : ∀ (φ : Fin m → ℝ) (p : Fin n → Fin 4),
      (PQC.unitary [.hadamard q] φ : Matrix _ _ ℂ)ᴴ * pauliString p *
          (PQC.unitary [.hadamard q] φ : Matrix _ _ ℂ) =
        ((hadamardSign (p q) : ℝ) : ℂ) • pauliString (hadamardEquiv q p) := by
    intro φ p
    rw [PQC.unitary_cons, PQC.unitary_nil, one_mul, ParameterizedGate.toPlacedGate_hadamard]
    exact conj_pauliString_hadamard q p
  rw [clifford_peel_derivSq C [.hadamard q] j hG0 (hadamardEquiv q) (fun p => hadamardSign (p q))
    hG]
  refine circuit2CopyDerivSq_congr_tensor C j (fun p₁ p₂ => ?_) ρ θ
  have hs : ∀ p : Fin n → Fin 4, hadamardSign (hadamardPerm (p q)) = hadamardSign (p q) := by
    intro p; generalize p q = a; fin_cases a <;> rfl
  simp [hadamardPullback, hadamardEquiv, hs]

/-- Pointwise CNOT pullback for `circuit2CopyExpect`. -/
theorem circuit2CopyExpect_append_cnot {n m : ℕ} (C : PQC n m) (a b : Fin n) (hne : a ≠ b)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect (C ++ [.cnot a b hne]) T ρ θ =
      circuit2CopyExpect C (cnotPullback a b T) ρ θ := by
  have hG : ∀ (φ : Fin m → ℝ) (p : Fin n → Fin 4),
      (PQC.unitary [.cnot a b hne] φ : Matrix _ _ ℂ)ᴴ * pauliString p *
          (PQC.unitary [.cnot a b hne] φ : Matrix _ _ ℂ) =
        ((cnotSign (p a, p b) : ℝ) : ℂ) • pauliString (cnotEquiv a b hne p) := by
    intro φ p
    rw [PQC.unitary_cons, PQC.unitary_nil, one_mul, ParameterizedGate.toPlacedGate_cnot]
    exact conj_pauliString_cnot a b hne p
  rw [clifford_peel_expect C [.cnot a b hne] (cnotEquiv a b hne)
    (fun p => cnotSign (p a, p b)) hG]
  refine circuit2CopyExpect_congr_tensor C (fun p₁ p₂ => ?_) ρ θ
  have hs : ∀ p : Fin n → Fin 4,
      cnotSign ((cnotEquiv a b hne).symm p a, (cnotEquiv a b hne).symm p b) =
        cnotSign (p a, p b) := by
    intro p
    simp only [cnotEquiv, Equiv.coe_fn_symm_mk, Function.update_of_ne hne, Function.update_self]
    generalize p a = u, p b = v; fin_cases u <;> fin_cases v <;> rfl
  rw [hs p₁, hs p₂]
  rfl

/-- Pointwise CNOT pullback for `circuit2CopyDerivSq`. -/
theorem circuit2CopyDerivSq_append_cnot {n m : ℕ} (C : PQC n m) (j : Fin m)
    (a b : Fin n) (hne : a ≠ b) (T : PauliPairTensor n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyDerivSq (C ++ [.cnot a b hne]) j T ρ θ =
      circuit2CopyDerivSq C j (cnotPullback a b T) ρ θ := by
  have hG0 : ∀ φ t, PQC.unitary ([.cnot a b hne] : PQC n m) (Function.update φ j t) =
      PQC.unitary [.cnot a b hne] φ := fun φ t => by
    simp [PQC.unitary_cons, PQC.unitary_nil]
  have hG : ∀ (φ : Fin m → ℝ) (p : Fin n → Fin 4),
      (PQC.unitary [.cnot a b hne] φ : Matrix _ _ ℂ)ᴴ * pauliString p *
          (PQC.unitary [.cnot a b hne] φ : Matrix _ _ ℂ) =
        ((cnotSign (p a, p b) : ℝ) : ℂ) • pauliString (cnotEquiv a b hne p) := by
    intro φ p
    rw [PQC.unitary_cons, PQC.unitary_nil, one_mul, ParameterizedGate.toPlacedGate_cnot]
    exact conj_pauliString_cnot a b hne p
  rw [clifford_peel_derivSq C [.cnot a b hne] j hG0 (cnotEquiv a b hne)
    (fun p => cnotSign (p a, p b)) hG]
  refine circuit2CopyDerivSq_congr_tensor C j (fun p₁ p₂ => ?_) ρ θ
  have hs : ∀ p : Fin n → Fin 4,
      cnotSign ((cnotEquiv a b hne).symm p a, (cnotEquiv a b hne).symm p b) =
        cnotSign (p a, p b) := by
    intro p
    simp only [cnotEquiv, Equiv.coe_fn_symm_mk, Function.update_of_ne hne, Function.update_self]
    generalize p a = u, p b = v; fin_cases u <;> fin_cases v <;> rfl
  rw [hs p₁, hs p₂]
  rfl

/-- Pointwise CZ pullback for `circuit2CopyExpect` (using `czGadget`). -/
theorem circuit2CopyExpect_append_czGadget {n m : ℕ} (C : PQC n m) (a b : Fin n) (hne : a ≠ b)
    (T : PauliPairTensor n) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyExpect (C ++ czGadget a b hne) T ρ θ =
      circuit2CopyExpect C (czPullback a b T) ρ θ := by
  have hG : ∀ (φ : Fin m → ℝ) (p : Fin n → Fin 4),
      ((czGadget a b hne).unitary φ : Matrix _ _ ℂ)ᴴ * pauliString p *
          ((czGadget a b hne).unitary φ : Matrix _ _ ℂ) =
        ((czSign (p a, p b) : ℝ) : ℂ) • pauliString (czEquiv a b hne p) := by
    intro φ p
    rw [czGadget_unitary]
    exact conj_pauliString_cz a b hne p
  rw [clifford_peel_expect C (czGadget a b hne) (czEquiv a b hne) (fun p => czSign (p a, p b)) hG]
  refine circuit2CopyExpect_congr_tensor C (fun p₁ p₂ => ?_) ρ θ
  have hs : ∀ p : Fin n → Fin 4,
      czSign ((czEquiv a b hne).symm p a, (czEquiv a b hne).symm p b) = czSign (p a, p b) := by
    intro p
    simp only [czEquiv, Equiv.coe_fn_symm_mk, Function.update_of_ne hne, Function.update_self]
    generalize p a = u, p b = v; fin_cases u <;> fin_cases v <;> rfl
  rw [hs p₁, hs p₂]
  rfl

/-- Pointwise CZ pullback for `circuit2CopyDerivSq` (using `czGadget`). -/
theorem circuit2CopyDerivSq_append_czGadget {n m : ℕ} (C : PQC n m) (j : Fin m)
    (a b : Fin n) (hne : a ≠ b) (T : PauliPairTensor n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : Fin m → ℝ) :
    circuit2CopyDerivSq (C ++ czGadget a b hne) j T ρ θ =
      circuit2CopyDerivSq C j (czPullback a b T) ρ θ := by
  have hG0 : ∀ φ t, (czGadget (m := m) a b hne).unitary (Function.update φ j t) =
      (czGadget a b hne).unitary φ := fun φ t => by
    rw [czGadget_unitary, czGadget_unitary]
  have hG : ∀ (φ : Fin m → ℝ) (p : Fin n → Fin 4),
      ((czGadget a b hne).unitary φ : Matrix _ _ ℂ)ᴴ * pauliString p *
          ((czGadget a b hne).unitary φ : Matrix _ _ ℂ) =
        ((czSign (p a, p b) : ℝ) : ℂ) • pauliString (czEquiv a b hne p) := by
    intro φ p
    rw [czGadget_unitary]
    exact conj_pauliString_cz a b hne p
  rw [clifford_peel_derivSq C (czGadget a b hne) j hG0 (czEquiv a b hne)
    (fun p => czSign (p a, p b)) hG]
  refine circuit2CopyDerivSq_congr_tensor C j (fun p₁ p₂ => ?_) ρ θ
  have hs : ∀ p : Fin n → Fin 4,
      czSign ((czEquiv a b hne).symm p a, (czEquiv a b hne).symm p b) = czSign (p a, p b) := by
    intro p
    simp only [czEquiv, Equiv.coe_fn_symm_mk, Function.update_of_ne hne, Function.update_self]
    generalize p a = u, p b = v; fin_cases u <;> fin_cases v <;> rfl
  rw [hs p₁, hs p₂]
  rfl

end Papers.arxiv_2102_01828
