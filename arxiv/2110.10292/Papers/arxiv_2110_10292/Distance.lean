module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2110_10292.Pauli

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Phase Invariant Distance and Composability

This module formalizes the global phase invariant distance $d(U, W)$ (Definition 2.1, Section 2.1)
and its tensor-product and multiplication composability bounds (Appendix A.3, Lemmas A.1 and A.2,
`\label{lem:composeTensor}` and `\label{lem:mult2}`) from Gheorghiu, Mosca, and Mukhopadhyay,
*"T-count and T-depth of any multi-qubit unitary"* (`arXiv:2110.10292`).

## Main definitions

* `Papers.arxiv_2110_10292.globalPhaseDist`:
  $d(U, W) = \sqrt{1 - |\mathrm{Tr}(U^\dagger W)| / 2^n}$ for $n$-qubit unitaries $U, W$.
* `Papers.arxiv_2110_10292.phaseGate`: scalar global-phase unitary $e^{i\phi} \mathbb{I}$.
* `Papers.arxiv_2110_10292.tensorProdGate`: multi-register tensor product $\bigotimes_i U_i$ on
  $\sum_i n_i$ qubits.

## Main results

* `Papers.arxiv_2110_10292.globalPhaseDist_eq_zero_iff`: $d(U, W) = 0$ iff $U = e^{i\phi} W$.
* `Papers.arxiv_2110_10292.globalPhaseDist_le_iff_norm_trace_ge`: Equation.
* `Papers.arxiv_2110_10292.lem_composeTensor_le`,
  `Papers.arxiv_2110_10292.lem_composeTensor_strict_lt`,
  `lem_composeTensor_strict_lt_counterexample`: Lemma A.1, its sharp strict-inequality
  condition, and counterexample to the
  unqualified strict inequality.
* `Papers.arxiv_2110_10292.lem_mult2_le`,
  `Papers.arxiv_2110_10292.lem_mult2_strict_lt`,
  `lem_mult2_strict_lt_counterexample`: Lemma A.2, its sharp strict-inequality condition, and
  counterexample to the
  unqualified strict inequality.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-- Scalar global phase unitary $e^{i\phi} \mathbb{I}_N$ on $n$ qubits. -/
noncomputable def phaseGate {n : ℕ} (φ : ℝ) : Gate n :=
  ⟨Complex.exp (Complex.I * φ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    have hmul : Complex.exp (Complex.I * φ) * star (Complex.exp (Complex.I * φ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [mul_comm, hmul, one_smul]⟩

@[simp] theorem coe_phaseGate {n : ℕ} (φ : ℝ) :
    (phaseGate (n := n) φ).val = Complex.exp (Complex.I * φ) • (1 : Matrix _ _ ℂ) := by rfl

/-- Normalized trace bound for any $n$-qubit unitary: `‖Tr(U)‖ ≤ 2 ^ n`. -/
theorem norm_trace_unitary_le {n : ℕ} (U : Gate n) :
    ‖U.val.trace‖ ≤ (2 ^ n : ℝ) := by
  have h := norm_pauliCoeff_le_one U (pauliId n)
  rw [pauliCoeff_id, norm_div] at h
  have hden : ‖((2 : ℂ) ^ n)‖ = (2 ^ n : ℝ) := by norm_num
  rw [hden] at h
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  exact (div_le_one hpos).mp h

/-- Normalized trace divided by `2 ^ n` is at most `1`. -/
theorem norm_trace_div_le_one {n : ℕ} (U : Gate n) :
    ‖U.val.trace‖ / (2 ^ n : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  exact (div_le_one hpos).mpr (norm_trace_unitary_le U)

/-- Definition 2.1 (`main.tex`, L370–375): global phase invariant distance
$d(U, W) = \sqrt{1 - |\mathrm{Tr}(U^\dagger W)| / 2^n}$ between $n$-qubit unitaries. -/
noncomputable def globalPhaseDist {n : ℕ} (U W : Gate n) : ℝ :=
  Real.sqrt (1 - ‖(U.valᴴ * W.val).trace‖ / (2 ^ n : ℝ))

theorem globalPhaseDist_nonneg {n : ℕ} (U W : Gate n) : 0 ≤ globalPhaseDist U W :=
  Real.sqrt_nonneg _

theorem globalPhaseDist_le_one {n : ℕ} (U W : Gate n) : globalPhaseDist U W ≤ 1 := by
  rw [globalPhaseDist]
  calc Real.sqrt (1 - ‖(U.valᴴ * W.val).trace‖ / (2 ^ n : ℝ))
      ≤ Real.sqrt 1 := by
        apply Real.sqrt_le_sqrt
        have h : 0 ≤ ‖(U.valᴴ * W.val).trace‖ / (2 ^ n : ℝ) := by positivity
        linarith
    _ = 1 := Real.sqrt_one

@[simp] theorem globalPhaseDist_self {n : ℕ} (U : Gate n) : globalPhaseDist U U = 0 := by
  rw [globalPhaseDist]
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hU, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hnorm : ‖((2 ^ n : ℕ) : ℂ)‖ = (2 ^ n : ℝ) := by norm_num
  rw [hnorm, div_self (by positivity), sub_self, Real.sqrt_zero]

theorem globalPhaseDist_symm {n : ℕ} (U W : Gate n) :
    globalPhaseDist U W = globalPhaseDist W U := by
  rw [globalPhaseDist, globalPhaseDist]
  have htr : (U.valᴴ * W.val).trace = star ((W.valᴴ * U.val).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [htr, norm_star]

theorem globalPhaseDist_phase_left {n : ℕ} (φ : ℝ) (U W : Gate n) :
    globalPhaseDist (phaseGate φ * U) W = globalPhaseDist U W := by
  rw [globalPhaseDist, globalPhaseDist]
  have hmul : (phaseGate φ * U).valᴴ * W.val =
      star (Complex.exp (Complex.I * φ)) • (U.valᴴ * W.val) := by
    simp only [Submonoid.coe_mul, coe_phaseGate, Matrix.smul_mul, Matrix.one_mul,
      conjTranspose_smul]
  rw [hmul, trace_smul, smul_eq_mul, norm_mul, norm_star, Complex.norm_exp_I_mul_ofReal, one_mul]

theorem globalPhaseDist_phase_right {n : ℕ} (φ : ℝ) (U W : Gate n) :
    globalPhaseDist U (phaseGate φ * W) = globalPhaseDist U W := by
  rw [globalPhaseDist_symm, globalPhaseDist_phase_left, globalPhaseDist_symm]

theorem globalPhaseDist_mul_left {n : ℕ} (A U W : Gate n) :
    globalPhaseDist (A * U) (A * W) = globalPhaseDist U W := by
  rw [globalPhaseDist, globalPhaseDist]
  have hA : A.valᴴ * A.val = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2
  have hmul : (A * U).valᴴ * (A * W).val = U.valᴴ * W.val := by
    simp only [Submonoid.coe_mul, conjTranspose_mul]
    calc U.valᴴ * A.valᴴ * (A.val * W.val)
        = U.valᴴ * (A.valᴴ * A.val) * W.val := by simp [Matrix.mul_assoc]
      _ = U.valᴴ * W.val := by rw [hA, Matrix.mul_one]
  rw [hmul]

theorem globalPhaseDist_mul_right {n : ℕ} (U W B : Gate n) :
    globalPhaseDist (U * B) (W * B) = globalPhaseDist U W := by
  rw [globalPhaseDist, globalPhaseDist]
  have hB : B.val * B.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp B.2
  have htr : ((U * B).valᴴ * (W * B).val).trace = (U.valᴴ * W.val).trace := by
    simp only [Submonoid.coe_mul, conjTranspose_mul]
    rw [Matrix.trace_mul_comm]
    calc (W.val * B.val * (B.valᴴ * U.valᴴ)).trace
        = (W.val * (B.val * B.valᴴ) * U.valᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (W.val * U.valᴴ).trace := by rw [hB, Matrix.mul_one]
      _ = (U.valᴴ * W.val).trace := Matrix.trace_mul_comm _ _
  rw [htr]

/-- Global phase invariant distance vanishes iff `U` and `W` differ only by a global phase. -/
theorem globalPhaseDist_eq_zero_iff {n : ℕ} (U W : Gate n) :
    globalPhaseDist U W = 0 ↔
      ∃ φ : ℝ, U.val = Complex.exp (Complex.I * φ) • W.val := by
  constructor
  · intro h
    let A : Gate n := U⁻¹ * W
    have hAcoe : A.val = U.valᴴ * W.val := by
      simp [A, star_eq_conjTranspose]
    have h1 : 1 - ‖A.val.trace‖ / (2 ^ n : ℝ) ≤ 0 := by
      rw [globalPhaseDist, ← hAcoe, Real.sqrt_eq_zero'] at h
      exact h
    have hle : ‖A.val.trace‖ / (2 ^ n : ℝ) ≤ 1 := norm_trace_div_le_one A
    have heq : ‖A.val.trace‖ / (2 ^ n : ℝ) = 1 := by linarith
    have hid : ‖pauliCoeff A.val (pauliId n)‖ = 1 := by
      rw [pauliCoeff_id, norm_div]
      have hden : ‖((2 : ℂ) ^ n)‖ = (2 ^ n : ℝ) := by norm_num
      rw [hden]
      exact heq
    have hsum : ∑ p : PauliLabel n, ‖pauliCoeff A.val p‖ ^ 2 = 1 :=
      sum_norm_sq_pauliCoeff_eq_one A
    have hrest : ∑ p ∈ univ.erase (pauliId n), ‖pauliCoeff A.val p‖ ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase univ
        (fun p : PauliLabel n ↦ ‖pauliCoeff A.val p‖ ^ 2) (mem_univ (pauliId n))
      rw [hid, one_pow] at hsplit
      linarith
    have hzero : ∀ p : PauliLabel n, p ≠ pauliId n → pauliCoeff A.val p = 0 := by
      intro p hp
      have hsq : ‖pauliCoeff A.val p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg _).mp hrest p
          (mem_erase.mpr ⟨hp, mem_univ p⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hAeq : A.val = pauliCoeff A.val (pauliId n) • 1 := by
      conv_lhs => rw [matrix_eq_sum_pauliCoeff A.val]
      rw [Finset.sum_eq_single (pauliId n)]
      · rw [pauliMat_id]
      · intro p _ hp; rw [hzero p hp, zero_smul]
      · intro hmem; exact (hmem (mem_univ _)).elim
    set c : ℂ := pauliCoeff A.val (pauliId n)
    have hc_norm : ‖c‖ = 1 := hid
    have hc_exp : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
      have := Complex.norm_mul_exp_arg_mul_I c
      rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at this
      exact this
    refine ⟨-Complex.arg c, ?_⟩
    have hW : W.val = c • U.val := by
      have hUU : U.val * U.valᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      calc W.val
          = (U.val * U.valᴴ) * W.val := by rw [hUU, Matrix.one_mul]
        _ = U.val * (U.valᴴ * W.val) := by rw [Matrix.mul_assoc]
        _ = U.val * (c • 1) := by rw [← hAcoe, hAeq]
        _ = c • U.val := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hW, smul_smul]
    have hmul1 : Complex.exp (Complex.I * ((-Complex.arg c : ℝ) : ℂ)) * c = 1 := by
      calc Complex.exp (Complex.I * ((-Complex.arg c : ℝ) : ℂ)) * c
          = Complex.exp (Complex.I * ((-Complex.arg c : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Complex.arg c : ℂ)) := by rw [hc_exp]
        _ = Complex.exp (Complex.I * ((-Complex.arg c : ℝ) : ℂ) +
              Complex.I * (Complex.arg c : ℂ)) := (Complex.exp_add _ _).symm
        _ = Complex.exp (0 : ℂ) := by congr 1; push_cast; ring
        _ = 1 := Complex.exp_zero
    rw [hmul1, one_smul]
  · rintro ⟨φ, hφ⟩
    have hU : U = phaseGate φ * W := Subtype.ext (by simp [hφ])
    rw [hU, globalPhaseDist_phase_left, globalPhaseDist_self]

/-- Equation (`\label{eqn:dVU}`, `main.tex` L426–428):
$d(W, U) \le \epsilon \implies |\mathrm{Tr}(W^\dagger U)| \ge 2^n (1 - \epsilon^2)$. -/
theorem norm_trace_ge_of_globalPhaseDist_le {n : ℕ} {W U : Gate n} {ε : ℝ}
    (hε : 0 ≤ ε) (hd : globalPhaseDist W U ≤ ε) :
    (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖(W.valᴴ * U.val).trace‖ := by
  have hrad : 0 ≤ 1 - ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ) := by
    have hle := norm_trace_div_le_one (W⁻¹ * U)
    have hcoe : (W⁻¹ * U).val = W.valᴴ * U.val := by
      simp [star_eq_conjTranspose]
    rw [hcoe] at hle
    linarith
  have hsq : 1 - ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ) ≤ ε ^ 2 := by
    rw [globalPhaseDist] at hd
    have hnn := Real.sqrt_nonneg (1 - ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ))
    calc 1 - ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ)
        = (Real.sqrt (1 - ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ))) ^ 2 :=
          (Real.sq_sqrt hrad).symm
      _ ≤ ε ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hdiv : 1 - ε ^ 2 ≤ ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ) := by linarith
  have hmul := (le_div_iff₀ hpos).mp hdiv
  linarith

/-- Equivalence form of Equation for `0 ≤ ε`. -/
theorem globalPhaseDist_le_iff_norm_trace_ge {n : ℕ} {W U : Gate n} {ε : ℝ} (hε : 0 ≤ ε) :
    globalPhaseDist W U ≤ ε ↔
      (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖(W.valᴴ * U.val).trace‖ := by
  constructor
  · exact norm_trace_ge_of_globalPhaseDist_le hε
  · intro htr
    rw [globalPhaseDist]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hε, ?_⟩
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hdiv : 1 - ε ^ 2 ≤ ‖(W.valᴴ * U.val).trace‖ / (2 ^ n : ℝ) :=
      (le_div_iff₀ hpos).mpr (by linarith)
    linarith

/-! ### Lemma A.1: Tensor-Product Composability -/

/-- Canonical bijection between dependent multi-register bit strings and flat bit strings of
length `∑ i, ns i`. -/
noncomputable def sigmaFinEquiv {m : ℕ} (ns : Fin m → ℕ) :
    (Σ i : Fin m, Fin (ns i)) ≃ Fin (∑ i : Fin m, ns i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

/-- Multi-register bit-string equivalence
`((i : Fin m) → Fin (ns i) → Bool) ≃ (Fin (∑ i, ns i) → Bool)`. -/
noncomputable def multiRegEquiv {m : ℕ} (ns : Fin m → ℕ) :
    ((i : Fin m) → Fin (ns i) → Bool) ≃ (Fin (∑ i : Fin m, ns i) → Bool) :=
  ({ toFun := fun f p ↦ f p.1 p.2
     invFun := fun g i j ↦ g ⟨i, j⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    ((i : Fin m) → Fin (ns i) → Bool) ≃ ((Σ i : Fin m, Fin (ns i)) → Bool)).trans
    (Equiv.arrowCongr (sigmaFinEquiv ns) (Equiv.refl Bool))

/-- Raw multi-register tensor product matrix $\bigotimes_{i=1}^m A_i$ indexed by
`(i : Fin m) → Fin (ns i) → Bool`. -/
noncomputable def rawTensorProdMat {m : ℕ} {ns : Fin m → ℕ}
    (A : ∀ i : Fin m, Matrix (Fin (ns i) → Bool) (Fin (ns i) → Bool) ℂ) :
    Matrix ((i : Fin m) → Fin (ns i) → Bool) ((i : Fin m) → Fin (ns i) → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ i : Fin m, A i (y i) (x i)

private lemma rawTensorProdMat_mul {m : ℕ} {ns : Fin m → ℕ}
    (A B : ∀ i : Fin m, Matrix (Fin (ns i) → Bool) (Fin (ns i) → Bool) ℂ) :
    rawTensorProdMat A * rawTensorProdMat B = rawTensorProdMat (fun i ↦ A i * B i) := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [rawTensorProdMat, Matrix.of_apply]
  have hprod : ∀ z : (i : Fin m) → Fin (ns i) → Bool,
      (∏ i : Fin m, A i (y i) (z i)) * (∏ i : Fin m, B i (z i) (x i)) =
        ∏ i : Fin m, A i (y i) (z i) * B i (z i) (x i) := fun z ↦ by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i z ↦ A i (y i) z * B i z (x i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]

private lemma rawTensorProdMat_conjTranspose {m : ℕ} {ns : Fin m → ℕ}
    (A : ∀ i : Fin m, Matrix (Fin (ns i) → Bool) (Fin (ns i) → Bool) ℂ) :
    (rawTensorProdMat A)ᴴ = rawTensorProdMat (fun i ↦ (A i)ᴴ) := by
  ext y x
  simp [rawTensorProdMat, conjTranspose_apply, star_prod]

private lemma rawTensorProdMat_one {m : ℕ} (ns : Fin m → ℕ) :
    rawTensorProdMat (fun i : Fin m ↦ (1 : Matrix (Fin (ns i) → Bool) (Fin (ns i) → Bool) ℂ)) =
      1 := by
  ext y x
  simp only [rawTensorProdMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

private lemma trace_rawTensorProdMat {m : ℕ} {ns : Fin m → ℕ}
    (A : ∀ i : Fin m, Matrix (Fin (ns i) → Bool) (Fin (ns i) → Bool) ℂ) :
    (rawTensorProdMat A).trace = ∏ i : Fin m, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, rawTensorProdMat, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun i x ↦ A i x x)]

/-- Multi-register tensor product $\bigotimes_{i=1}^m U_i \in \mathcal{U}_{\sum_i n_i}$
(`main.tex`, Appendix A.3, Lemma A.1). -/
noncomputable def tensorProdGate {m : ℕ} {ns : Fin m → ℕ}
    (U : ∀ i : Fin m, Gate (ns i)) : Gate (∑ i : Fin m, ns i) :=
  ⟨(rawTensorProdMat (fun i ↦ (U i).val)).submatrix
      (multiRegEquiv ns).symm (multiRegEquiv ns).symm, by
    rw [Matrix.submatrix_equiv_mem_unitary, Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
      rawTensorProdMat_conjTranspose, rawTensorProdMat_mul]
    have h1 : (fun i : Fin m ↦ (U i).val * (U i).valᴴ) =
        fun i : Fin m ↦ (1 : Matrix (Fin (ns i) → Bool) (Fin (ns i) → Bool) ℂ) :=
      funext fun i ↦ by simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U i).2
    rw [h1, rawTensorProdMat_one]⟩

private lemma trace_tensorProdGate_conjTranspose_mul {m : ℕ} {ns : Fin m → ℕ}
    (U V : ∀ i : Fin m, Gate (ns i)) :
    ((tensorProdGate U).valᴴ * (tensorProdGate V).val).trace =
      ∏ i : Fin m, ((U i).valᴴ * (V i).val).trace := by
  change (((rawTensorProdMat (fun i ↦ (U i).val)).submatrix
        (multiRegEquiv ns).symm (multiRegEquiv ns).symm)ᴴ *
      (rawTensorProdMat (fun i ↦ (V i).val)).submatrix
        (multiRegEquiv ns).symm (multiRegEquiv ns).symm).trace = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, rawTensorProdMat_conjTranspose,
    rawTensorProdMat_mul, ← trace_rawTensorProdMat]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (multiRegEquiv ns).symm _ _ fun _ ↦ rfl

/-- Weierstrass product lower bound: for `0 ≤ x i ≤ 1`, `1 - ∑ i, x i ≤ ∏ i, (1 - x i)`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ x a := hx0 a (mem_insert_self a t)
    have ha1 : x a ≤ 1 := hx1 a (mem_insert_self a t)
    have iht := ih (fun i hi ↦ hx0 i (mem_insert_of_mem hi))
      (fun i hi ↦ hx1 i (mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ t, x i :=
      Finset.sum_nonneg fun i hi ↦ hx0 i (mem_insert_of_mem hi)
    nlinarith

/-- Sum of squares is bounded by square of sum for nonnegative reals. -/
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (mem_insert_self a t)
    have hst : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)
    have iht := ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
    nlinarith

private lemma sum_sq_lt_sq_sum_of_two_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hfa : 0 < f a) (hfb : 0 < f b) :
    ∑ i ∈ s, f i ^ 2 < (∑ i ∈ s, f i) ^ 2 := by
  classical
  have hs1 := Finset.add_sum_erase s (fun i ↦ f i ^ 2) ha
  have hs2 := Finset.add_sum_erase s f ha
  have hbt : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hfb_le : f b ≤ ∑ i ∈ s.erase a, f i :=
    Finset.single_le_sum (fun i hi ↦ hf i (mem_of_mem_erase hi)) hbt
  have hsq_le : ∑ i ∈ s.erase a, f i ^ 2 ≤ (∑ i ∈ s.erase a, f i) ^ 2 :=
    sum_sq_le_sq_sum (s.erase a) (fun i hi ↦ hf i (mem_of_mem_erase hi))
  nlinarith

/-- Lemma A.1 (`\label{lem:composeTensor}`, `main.tex` L913–919), unconditionally valid form:
$d(\bigotimes_i U_i, \bigotimes_i V_i) \le \sqrt{1 - \prod_i (1 - \epsilon_i^2)} \le \sum_i
\epsilon_i$ for all $0 \le \epsilon_i \le 1$. -/
theorem lem_composeTensor_le {m : ℕ} {ns : Fin m → ℕ}
    (U V : ∀ i : Fin m, Gate (ns i)) (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hd : ∀ i, globalPhaseDist (U i) (V i) ≤ ε i) :
    globalPhaseDist (tensorProdGate U) (tensorProdGate V) ≤
      Real.sqrt (1 - ∏ i : Fin m, (1 - ε i ^ 2)) ∧
      Real.sqrt (1 - ∏ i : Fin m, (1 - ε i ^ 2)) ≤ ∑ i : Fin m, ε i := by
  have hprod_ge : ∏ i : Fin m, (1 - ε i ^ 2) ≤
      ‖((tensorProdGate U).valᴴ * (tensorProdGate V).val).trace‖ /
        (2 ^ (∑ i : Fin m, ns i) : ℝ) := by
    rw [trace_tensorProdGate_conjTranspose_mul, norm_prod]
    have hpow : (2 ^ (∑ i : Fin m, ns i) : ℝ) = ∏ i : Fin m, (2 ^ (ns i) : ℝ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · nlinarith [hε0 i, hε1 i]
    · have htr := norm_trace_ge_of_globalPhaseDist_le (hε0 i) (hd i)
      have hpos : (0 : ℝ) < (2 ^ (ns i) : ℝ) := by positivity
      exact (le_div_iff₀ hpos).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · rw [globalPhaseDist]
    apply Real.sqrt_le_sqrt
    linarith
  · have hweier : 1 - ∑ i : Fin m, ε i ^ 2 ≤ ∏ i : Fin m, (1 - ε i ^ 2) :=
      one_sub_sum_le_prod_one_sub univ (fun i _ ↦ sq_nonneg (ε i))
        (fun i _ ↦ by nlinarith [hε0 i, hε1 i])
    have hsq : ∑ i : Fin m, ε i ^ 2 ≤ (∑ i : Fin m, ε i) ^ 2 :=
      sum_sq_le_sq_sum univ (fun i _ ↦ hε0 i)
    have hsum_nn : 0 ≤ ∑ i : Fin m, ε i := Finset.sum_nonneg fun i _ ↦ hε0 i
    calc Real.sqrt (1 - ∏ i : Fin m, (1 - ε i ^ 2))
        ≤ Real.sqrt ((∑ i : Fin m, ε i) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ∑ i : Fin m, ε i := Real.sqrt_sq hsum_nn

/-- Sharp strict-inequality refinement of Lemma A.1:
$\sqrt{1 - \prod_i (1 - \epsilon_i^2)} < \sum_i \epsilon_i$ holds whenever at least two
$\epsilon_i$ are strictly positive. -/
theorem lem_composeTensor_strict_lt {m : ℕ} (ε : Fin m → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (htwo : ∃ i j : Fin m, i ≠ j ∧ 0 < ε i ∧ 0 < ε j) :
    Real.sqrt (1 - ∏ i : Fin m, (1 - ε i ^ 2)) < ∑ i : Fin m, ε i := by
  obtain ⟨i, j, hij, hi, hj⟩ := htwo
  have hweier : 1 - ∑ k : Fin m, ε k ^ 2 ≤ ∏ k : Fin m, (1 - ε k ^ 2) :=
    one_sub_sum_le_prod_one_sub univ (fun k _ ↦ sq_nonneg (ε k))
      (fun k _ ↦ by nlinarith [hε0 k, hε1 k])
  have hlt : ∑ k : Fin m, ε k ^ 2 < (∑ k : Fin m, ε k) ^ 2 :=
    sum_sq_lt_sq_sum_of_two_pos univ (fun k _ ↦ hε0 k) (mem_univ i) (mem_univ j) hij hi hj
  have hsum_pos : 0 < ∑ k : Fin m, ε k := by
    have : ε i ≤ ∑ k : Fin m, ε k := Finset.single_le_sum (fun k _ ↦ hε0 k) (mem_univ i)
    linarith
  exact (Real.sqrt_lt' hsum_pos).mpr (by linarith)

/-- Counterexample to the literal strict inequality `< ∑ i, ε i` in Lemma A.1
(`\label{lem:composeTensor}`, `main.tex` L913–919) when `m = 2`, `n₁ = n₂ = 1`, `ε₁ = 1/2`,
`ε₂ = 0` (all hypotheses `0 ≤ ε i < 1` hold, yet equality holds). -/
theorem lem_composeTensor_strict_lt_counterexample :
    ∃ (ns : Fin 2 → ℕ) (U V : ∀ i : Fin 2, Gate (ns i)) (ε : Fin 2 → ℝ),
      (∀ i, 0 ≤ ε i ∧ ε i < 1) ∧
      (∀ i, globalPhaseDist (U i) (V i) ≤ ε i) ∧
      ¬ Real.sqrt (1 - ∏ i : Fin 2, (1 - ε i ^ 2)) < ∑ i : Fin 2, ε i := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, ![1 / 2, 0], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; rw [globalPhaseDist_self]; fin_cases i <;> norm_num
  · simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, not_lt]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show (1 : ℝ) - (1 - (1 / 2 : ℝ) ^ 2) * (1 - (0 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num,
      Real.sqrt_inv, h4]
    norm_num

/-! ### Lemma A.2: Multiplication Composability -/

private lemma cos_arccos_add_arccos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.cos (Real.arccos a + Real.arccos b) =
      a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
  rw [Real.cos_add, Real.cos_arccos (by linarith) ha1, Real.cos_arccos (by linarith) hb1,
    Real.sin_arccos, Real.sin_arccos]

private lemma norm_trace_mul_div_ge_cos_sum {n : ℕ} (A B : Gate n) :
    let a := ‖A.val.trace‖ / (2 ^ n : ℝ)
    let b := ‖B.val.trace‖ / (2 ^ n : ℝ)
    a * b - Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) ≤
      ‖(A * B).val.trace‖ / (2 ^ n : ℝ) := by
  intro a b
  have hphase : ∀ U : Gate n, ∃ θ : ℝ,
      (phaseGate θ * U).val.trace / (2 ^ n : ℂ) =
        ((‖U.val.trace‖ / (2 ^ n : ℝ) : ℝ) : ℂ) := by
    intro U
    set z : ℂ := U.val.trace
    refine ⟨-Complex.arg z, ?_⟩
    simp only [Submonoid.coe_mul, coe_phaseGate, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    congr 1
    have harg := Complex.norm_mul_exp_arg_mul_I z
    calc Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z
        = Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by rw [harg]
      _ = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) * Complex.exp (0 : ℂ) := by
            rw [← Complex.exp_add]
            congr 2; push_cast; ring
      _ = (‖z‖ : ℂ) := by rw [Complex.exp_zero, mul_one]
  obtain ⟨θA, hθA⟩ := hphase A
  obtain ⟨θB, hθB⟩ := hphase B
  let A' : Gate n := phaseGate θA * A
  let B' : Gate n := phaseGate θB * B
  have htrA : pauliCoeff A'.val (pauliId n) = (a : ℂ) := by
    rw [pauliCoeff_id]; exact hθA
  have htrB : pauliCoeff B'.val (pauliId n) = (b : ℂ) := by
    rw [pauliCoeff_id]; exact hθB
  let A₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := A'.val - (a : ℂ) • 1
  let B₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := B'.val - (b : ℂ) • 1
  have hA₀_id : pauliCoeff A₀ (pauliId n) = 0 := by
    rw [show A₀ = A'.val + (-(a : ℂ)) • 1 by simp [A₀, sub_eq_add_neg]]
    rw [pauliCoeff_add, pauliCoeff_smul, ← pauliMat_id n, pauliCoeff_pauliMat]
    simp [htrA]
  have hB₀_id : pauliCoeff B₀ (pauliId n) = 0 := by
    rw [show B₀ = B'.val + (-(b : ℂ)) • 1 by simp [B₀, sub_eq_add_neg]]
    rw [pauliCoeff_add, pauliCoeff_smul, ← pauliMat_id n, pauliCoeff_pauliMat]
    simp [htrB]
  have hA₀_ne : ∀ p ≠ pauliId n, pauliCoeff A₀ p = pauliCoeff A'.val p := by
    intro p hp
    rw [show A₀ = A'.val + (-(a : ℂ)) • 1 by simp [A₀, sub_eq_add_neg]]
    rw [pauliCoeff_add, pauliCoeff_smul, ← pauliMat_id n, pauliCoeff_pauliMat]
    simp [hp.symm]
  have hB₀_ne : ∀ p ≠ pauliId n, pauliCoeff B₀ p = pauliCoeff B'.val p := by
    intro p hp
    rw [show B₀ = B'.val + (-(b : ℂ)) • 1 by simp [B₀, sub_eq_add_neg]]
    rw [pauliCoeff_add, pauliCoeff_smul, ← pauliMat_id n, pauliCoeff_pauliMat]
    simp [hp.symm]
  have hnormA₀ : ∑ p : PauliLabel n, ‖pauliCoeff A₀ᴴ p‖ ^ 2 = 1 - a ^ 2 := by
    have h1 := sum_norm_sq_pauliCoeff_eq_one A'
    have hsplit1 := Finset.add_sum_erase univ
      (fun p : PauliLabel n ↦ ‖pauliCoeff A₀ᴴ p‖ ^ 2) (mem_univ (pauliId n))
    have hsplit2 := Finset.add_sum_erase univ
      (fun p : PauliLabel n ↦ ‖pauliCoeff A'.val p‖ ^ 2) (mem_univ (pauliId n))
    have herase : ∑ p ∈ univ.erase (pauliId n), ‖pauliCoeff A₀ᴴ p‖ ^ 2 =
        ∑ p ∈ univ.erase (pauliId n), ‖pauliCoeff A'.val p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [pauliCoeff_conjTranspose, norm_star, hA₀_ne p (mem_erase.mp hp).1]
    have ha_nn : 0 ≤ a := by positivity
    rw [pauliCoeff_conjTranspose, hA₀_id, star_zero, norm_zero, zero_pow two_ne_zero, zero_add,
      herase] at hsplit1
    rw [htrA, Complex.norm_real, Real.norm_of_nonneg ha_nn] at hsplit2
    linarith
  have hnormB₀ : ∑ p : PauliLabel n, ‖pauliCoeff B₀ p‖ ^ 2 = 1 - b ^ 2 := by
    have h1 := sum_norm_sq_pauliCoeff_eq_one B'
    have hsplit1 := Finset.add_sum_erase univ
      (fun p : PauliLabel n ↦ ‖pauliCoeff B₀ p‖ ^ 2) (mem_univ (pauliId n))
    have hsplit2 := Finset.add_sum_erase univ
      (fun p : PauliLabel n ↦ ‖pauliCoeff B'.val p‖ ^ 2) (mem_univ (pauliId n))
    have herase : ∑ p ∈ univ.erase (pauliId n), ‖pauliCoeff B₀ p‖ ^ 2 =
        ∑ p ∈ univ.erase (pauliId n), ‖pauliCoeff B'.val p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hB₀_ne p (mem_erase.mp hp).1]
    have hb_nn : 0 ≤ b := by positivity
    rw [hB₀_id, norm_zero, zero_pow two_ne_zero, zero_add, herase] at hsplit1
    rw [htrB, Complex.norm_real, Real.norm_of_nonneg hb_nn] at hsplit2
    linarith
  have hdecomp : (A'.val * B'.val).trace / (2 ^ n : ℂ) =
      (a : ℂ) * (b : ℂ) + (A₀ * B₀).trace / (2 ^ n : ℂ) := by
    have hA' : A'.val = (a : ℂ) • 1 + A₀ := by simp [A₀]
    have hB' : B'.val = (b : ℂ) • 1 + B₀ := by simp [B₀]
    have htrA₀ : A₀.trace = 0 := by
      have h := hA₀_id
      rw [pauliCoeff_id] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero n (by norm_num))
    have htrB₀ : B₀.trace = 0 := by
      have h := hB₀_id
      rw [pauliCoeff_id] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero n (by norm_num))
    have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (2 ^ n : ℂ) := by
      rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_cast
    rw [hA', hB', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_add,
      trace_smul, smul_eq_mul, htrA₀, htrB₀, htr1, mul_zero, add_zero, zero_add]
    rw [add_div]
    congr 1
    rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero n (by norm_num)), mul_comm]
  have hcs : ‖(A₀ * B₀).trace / (2 ^ n : ℂ)‖ ≤
      Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
    have h := norm_trace_conjTranspose_mul_div_le A₀ᴴ B₀
    rw [Matrix.conjTranspose_conjTranspose, hnormA₀, hnormB₀] at h
    exact h
  have htr_norm : ‖(A'.val * B'.val).trace / (2 ^ n : ℂ)‖ =
      ‖(A * B).val.trace‖ / (2 ^ n : ℝ) := by
    have hprod : A'.val * B'.val =
        (Complex.exp (Complex.I * θA) * Complex.exp (Complex.I * θB)) • (A * B).val := by
      simp [A', B', smul_smul, mul_comm]
    rw [hprod, trace_smul, smul_eq_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, one_mul, one_mul]
    have hden : ‖((2 : ℂ) ^ n)‖ = (2 ^ n : ℝ) := by norm_num
    rw [hden]
  have hab_nn : 0 ≤ a * b := mul_nonneg (by positivity) (by positivity)
  have hrev : a * b - ‖(A₀ * B₀).trace / (2 ^ n : ℂ)‖ ≤
      ‖(a : ℂ) * (b : ℂ) + (A₀ * B₀).trace / (2 ^ n : ℂ)‖ := by
    have h1 := norm_sub_norm_le ((a : ℂ) * (b : ℂ)) (-(A₀ * B₀).trace / (2 ^ n : ℂ))
    rw [neg_div, sub_neg_eq_add, norm_neg] at h1
    have hnorm_ab : ‖(a : ℂ) * (b : ℂ)‖ = a * b := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hab_nn]
    rw [hnorm_ab] at h1
    linarith
  rw [← htr_norm, hdecomp]
  linarith

/-- Helper algebraic identity for the square root term in Lemma A.2. -/
private lemma sqrt_one_sub_sq_mul {ε₁ ε₂ : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    Real.sqrt (1 - (1 - ε₁ ^ 2) ^ 2) * Real.sqrt (1 - (1 - ε₂ ^ 2) ^ 2) =
      2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) := by
  have h1 : 1 - (1 - ε₁ ^ 2) ^ 2 = (2 * ε₁ ^ 2) * (1 - ε₁ ^ 2 / 2) := by ring
  have h2 : 1 - (1 - ε₂ ^ 2) ^ 2 = (2 * ε₂ ^ 2) * (1 - ε₂ ^ 2 / 2) := by ring
  have hc1 : 0 ≤ 1 - ε₁ ^ 2 / 2 := by nlinarith
  have hc2 : 0 ≤ 1 - ε₂ ^ 2 / 2 := by nlinarith
  rw [h1, h2, ← Real.sqrt_mul (by positivity)]
  have hprod : 2 * ε₁ ^ 2 * (1 - ε₁ ^ 2 / 2) * (2 * ε₂ ^ 2 * (1 - ε₂ ^ 2 / 2)) =
      (2 * ε₁ * ε₂) ^ 2 * ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) := by ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Lemma A.2 (`\label{lem:mult2}`, `main.tex` L921–927), unconditionally valid form for
all $0 \le \epsilon_1, \epsilon_2 \le 1$:
$d(U_2 U_1, V_2 V_1) \le \min(1, \sqrt{1 - (1-\epsilon_1^2)(1-\epsilon_2^2) +
2\epsilon_1\epsilon_2\sqrt{(1-\epsilon_1^2/2)(1-\epsilon_2^2/2)}}) \le \epsilon_1 + \epsilon_2$.
-/
theorem lem_mult2_le {n : ℕ} (U₁ U₂ V₁ V₂ : Gate n) {ε₁ ε₂ : ℝ}
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hd₁ : globalPhaseDist U₁ V₁ ≤ ε₁) (hd₂ : globalPhaseDist U₂ V₂ ≤ ε₂) :
    let bound := min 1 (Real.sqrt (1 - (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) +
      2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2))))
    globalPhaseDist (U₂ * U₁) (V₂ * V₁) ≤ bound ∧ bound ≤ ε₁ + ε₂ := by
  intro bound
  set R : ℝ := 1 - (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) +
    2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2))
  refine ⟨le_min (globalPhaseDist_le_one _ _) ?_, ?_⟩
  · let A : Gate n := U₁⁻¹ * (U₂⁻¹ * V₂) * U₁
    let B : Gate n := U₁⁻¹ * V₁
    have hAB : (A * B : Gate n) = (U₂ * U₁)⁻¹ * (V₂ * V₁) := by
      dsimp only [A, B]; group
    have htr_eq : (U₂ * U₁).valᴴ * (V₂ * V₁).val = (A * B).val := by
      rw [hAB]
      simp [star_eq_conjTranspose]
    have ha_ge : 1 - ε₂ ^ 2 ≤ ‖A.val.trace‖ / (2 ^ n : ℝ) := by
      have htrA : A.val.trace = (U₂.valᴴ * V₂.val).trace := by
        have hcoe : A.val = U₁.valᴴ * (U₂.valᴴ * V₂.val) * U₁.val := by
          simp [A, star_eq_conjTranspose]
        have hU1 : U₁.val * U₁.valᴴ = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₁.2
        rw [hcoe, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [htrA]
      have h2 := norm_trace_ge_of_globalPhaseDist_le hε₂0 hd₂
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      exact (le_div_iff₀ hpos).mpr (by linarith)
    have hb_ge : 1 - ε₁ ^ 2 ≤ ‖B.val.trace‖ / (2 ^ n : ℝ) := by
      have hcoe : B.val = U₁.valᴴ * V₁.val := by
        simp [B, star_eq_conjTranspose]
      rw [hcoe]
      have h1 := norm_trace_ge_of_globalPhaseDist_le hε₁0 hd₁
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      exact (le_div_iff₀ hpos).mpr (by linarith)
    set a := ‖A.val.trace‖ / (2 ^ n : ℝ)
    set b := ‖B.val.trace‖ / (2 ^ n : ℝ)
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := norm_trace_div_le_one A
    have hb0 : 0 ≤ b := by positivity
    have hb1 : b ≤ 1 := norm_trace_div_le_one B
    have ha'0 : 0 ≤ 1 - ε₂ ^ 2 := by nlinarith
    have ha'1 : 1 - ε₂ ^ 2 ≤ 1 := by nlinarith
    have hb'0 : 0 ≤ 1 - ε₁ ^ 2 := by nlinarith
    have hb'1 : 1 - ε₁ ^ 2 ≤ 1 := by nlinarith
    have hmono : Real.cos (Real.arccos (1 - ε₂ ^ 2) + Real.arccos (1 - ε₁ ^ 2)) ≤
        Real.cos (Real.arccos a + Real.arccos b) := by
      have hle_a : Real.arccos a ≤ Real.arccos (1 - ε₂ ^ 2) := Real.arccos_le_arccos ha_ge
      have hle_b : Real.arccos b ≤ Real.arccos (1 - ε₁ ^ 2) := Real.arccos_le_arccos hb_ge
      have ha_nn : 0 ≤ Real.arccos a := Real.arccos_nonneg a
      have hb_nn : 0 ≤ Real.arccos b := Real.arccos_nonneg b
      have ha'_pi : Real.arccos (1 - ε₂ ^ 2) ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr ha'0
      have hb'_pi : Real.arccos (1 - ε₁ ^ 2) ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr hb'0
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [cos_arccos_add_arccos ha'0 ha'1 hb'0 hb'1,
      cos_arccos_add_arccos ha0 ha1 hb0 hb1] at hmono
    have hcs := norm_trace_mul_div_ge_cos_sum A B
    have hsqrt_id := sqrt_one_sub_sq_mul hε₁0 hε₁1 hε₂0 hε₂1
    have hlow : 1 - R ≤ ‖(A * B).val.trace‖ / (2 ^ n : ℝ) := by
      have hstep : (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) -
          2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) = 1 - R := by
        dsimp only [R]; ring
      rw [← hstep, ← hsqrt_id]
      linarith
    rw [globalPhaseDist, htr_eq]
    apply Real.sqrt_le_sqrt
    linarith
  · have hc1 : 1 - ε₁ ^ 2 / 2 ≤ 1 := by nlinarith
    have hc2 : 1 - ε₂ ^ 2 / 2 ≤ 1 := by nlinarith
    have hc2_nn : 0 ≤ 1 - ε₂ ^ 2 / 2 := by nlinarith
    have hprod1 : (1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2) ≤ 1 := by nlinarith
    have hsqrt_le : Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) ≤ 1 := by
      calc Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2))
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod1
        _ = 1 := Real.sqrt_one
    have hR_le : R ≤ (ε₁ + ε₂) ^ 2 := by
      dsimp only [R]
      have hprod_le : 2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) ≤
          2 * ε₁ * ε₂ := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * ε₁ * ε₂ by positivity)
      nlinarith [sq_nonneg (ε₁ * ε₂)]
    exact (min_le_right _ _).trans
      ((Real.sqrt_le_sqrt hR_le).trans (le_of_eq (Real.sqrt_sq (by linarith))))

/-- Sharp strict-inequality refinement of Lemma A.2: the bound is strictly
less than `ε₁ + ε₂` whenever both `0 < ε₁` and `0 < ε₂`. -/
theorem lem_mult2_strict_lt {ε₁ ε₂ : ℝ} (hε₁0 : 0 < ε₁) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1) :
    min 1 (Real.sqrt (1 - (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) +
      2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)))) < ε₁ + ε₂ := by
  have hc1 : 1 - ε₁ ^ 2 / 2 ≤ 1 := by nlinarith
  have hc2 : 1 - ε₂ ^ 2 / 2 ≤ 1 := by nlinarith
  have hc2_nn : 0 ≤ 1 - ε₂ ^ 2 / 2 := by nlinarith
  have hprod1 : (1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2) ≤ 1 := by nlinarith
  have hsqrt_le : Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) ≤ 1 := by
    calc Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hprod1
      _ = 1 := Real.sqrt_one
  have hR_lt : 1 - (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) +
      2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) < (ε₁ + ε₂) ^ 2 := by
    have hprod_le : 2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)) ≤
        2 * ε₁ * ε₂ := by
      simpa [mul_one] using
        mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * ε₁ * ε₂ by positivity)
    have hsq_pos : 0 < ε₁ ^ 2 * ε₂ ^ 2 := by positivity
    nlinarith
  exact (min_le_right _ _).trans_lt ((Real.sqrt_lt' (by linarith)).mpr hR_lt)

/-- Counterexample to the literal strict inequality `< ε₁ + ε₂` in Lemma A.2
(`\label{lem:mult2}`, `main.tex` L921–927) when `ε₁ = 0` and `ε₂ = 1/2`. -/
theorem lem_mult2_strict_lt_counterexample :
    ∃ (U₁ U₂ V₁ V₂ : Gate 1) (ε₁ ε₂ : ℝ),
      (0 ≤ ε₁ ∧ ε₁ < 1) ∧ (0 ≤ ε₂ ∧ ε₂ < 1) ∧
      globalPhaseDist U₁ V₁ ≤ ε₁ ∧ globalPhaseDist U₂ V₂ ≤ ε₂ ∧
      ¬ min 1 (Real.sqrt (1 - (1 - ε₁ ^ 2) * (1 - ε₂ ^ 2) +
          2 * ε₁ * ε₂ * Real.sqrt ((1 - ε₁ ^ 2 / 2) * (1 - ε₂ ^ 2 / 2)))) < ε₁ + ε₂ := by
  refine ⟨1, 1, 1, 1, 0, 1 / 2, by norm_num, by norm_num, by simp, by simp, ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : Real.sqrt (1 - (1 - (0 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) +
      2 * 0 * (1 / 2) * Real.sqrt ((1 - (0 : ℝ) ^ 2 / 2) * (1 - (1 / 2 : ℝ) ^ 2 / 2))) =
      1 / 2 := by
    rw [show (1 : ℝ) - (1 - (0 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) +
      2 * 0 * (1 / 2) * Real.sqrt ((1 - (0 : ℝ) ^ 2 / 2) * (1 - (1 / 2 : ℝ) ^ 2 / 2)) =
      (4 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, h4]
    norm_num
  rw [hval]
  norm_num

end Papers.arxiv_2110_10292
