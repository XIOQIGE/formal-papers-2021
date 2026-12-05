module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.DiscreteModels

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norm Inequalities and Exponential Product Series

Establishes the Frobenius and `L²` operator norm estimates, unitary ensemble coupling bounds,
Lipschitz estimates for exponentials of Hermitian and skew-Hermitian matrices, and the Cauchy
product series for matrix exponentials, proved under standard Lean axioms.

## Main declarations

- Norm bridges and product/trace bounds: `opNorm_le_frobNorm`, `opNorm_unitary_le_one`,
  `frobNorm_mul_le_opNorm_mul_frobNorm`, `frobNorm_mul_le_frobNorm_mul_opNorm`,
  `frobNorm_mul_unitary`, `frobNorm_unitary_mul`, `frobNorm_one_eq_sqrt`,
  `norm_trace_mul_le_frobNorm`, `frobNorm_finProd_le`, `norm_trace_finProd_le`,
  `norm_trace_le_sqrt_mul_frobNorm`, `norm_trace_one_not_le_frobNorm`, `frobNorm_mul_sub_mul_le`,
  `frobNorm_finProd_sub_le`.
- Unitary ensemble coupling estimates: `frobNorm_unitary_comm_sub_le`,
  `frobNorm_skewCoupling_le_avg`, `opNorm_matrixMean_le_one`, `opNorm_skewCoupling_le_matrixMean`,
  `opNorm_skewCoupling_le_one`, `frobNorm_skewCoupling_sub_le`, `opNorm_skewCoupling_sub_le`,
  `relPosDist_le_add_ensembleDiam`, `frobNorm_skewCoupling_sub_le_relPosDist`.
- Matrix exponential Lipschitz bounds and binomial product series: `frobNorm_exp_I_sub_le`,
  `frobNorm_exp_neg_I_smul_sub_le`, `frobNorm_exp_skewHermitian_sub_le`, `binomMatrixDiff`,
  `binomMatrixDiff_succ`, `frobNorm_binomMatrixDiff_succ_le`, `summable_binomMatrixDiff_series`,
  `exp_neg_smul_mul_exp_smul_eq_tsum`.

## Source correspondence

Corresponds to Sections 5.1, 5.2, 6.1.1, and 6.1.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Preliminary matrix norm Lemmas 5.1, 5.2 (`\label{L5.2}`, with `k = 1`
  Remark 5.3), 5.4, and 5.5.
- Relative-position and coupling difference bounds (`main.tex` lines 1232–1233 and 1274).
- Hermitian and skew-Hermitian exponential Lipschitz estimate Lemma 6.1.
- Matrix exponential Cauchy product expansion `(D-8)` and Pascal identity (`main.tex` lines
  1265–1270) with `(D-13)` norm bound.

## Formalization notes

In `v3`, Lemma 5.2 (`\label{L5.2}`, `main.tex:829–835`) omits the condition `k \ge 2` while
retaining the immediately following `k = 1` Remark 5.3 (`|\mathrm{tr}(A)| \le \sqrt{d} ‖A‖_F`,
`main.tex:858–861`) and two-matrix proof (`k \ge 2`); the sharp domains are formalized in
`frobNorm_finProd_le` (`1 ≤ k`), `norm_trace_finProd_le` (`2 ≤ k`), and
`norm_trace_le_sqrt_mul_frobNorm` (`k = 1`), with `norm_trace_one_not_le_frobNorm` witnessing
failure of the `k = 1` trace bound at `d = 2`.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix

/-! ### Matrix Norm Inequalities (Sec. 5.1: Lemmas 5.1, 5.2, 5.4, `\label{L5.1}`–`\label{L5.3}`) -/

section MatrixNormInequalities

variable {d : ℕ}

private theorem frobNorm_sub_le_add (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]; exact (frobNorm_add_le A (-B)).trans_eq (by rw [frobNorm_neg])

private theorem opNorm_sub_le_add (A B : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg]; exact (opNorm_add_le A (-B)).trans_eq (by rw [opNorm_neg])

private theorem conjTranspose_mem_unitaryGroup {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hU.1)

private theorem frobNorm_sq_eq_sum (M : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm M ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 := by
  rw [frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius in
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq]

/-- The Euclidean `L²` operator norm of a complex `d × d` matrix is at most its Frobenius norm. -/
theorem opNorm_le_frobNorm (A : Matrix (Fin d) (Fin d) ℂ) : opNorm A ≤ frobNorm A := by
  rw [opNorm_eq_norm]
  open scoped Matrix.Norms.L2Operator in
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A).opNorm_le_bound
      (frobNorm_nonneg A) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A x).ofLp i‖ ^ 2 ≤
        (∑ j : Fin d, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := fun i ↦ by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, EuclideanSpace.norm_sq_eq]
      calc ‖∑ j : Fin d, A i j * x.ofLp j‖ ^ 2
          ≤ (∑ j : Fin d, ‖A i j * x.ofLp j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
        _ = (∑ j : Fin d, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ j : Fin d, ‖A i j‖ ^ 2) * ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
    rw [← Finset.sum_mul, ← frobNorm_sq_eq_sum A, ← mul_pow] at hsum
    exact hsum

/-- Every unitary `d × d` matrix has `L²` operator norm at most `1`. -/
theorem opNorm_unitary_le_one {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : opNorm U ≤ 1 := by
  have hsq : opNorm U * opNorm U ≤ 1 := by
    rw [opNorm_eq_norm]
    open scoped Matrix.Norms.L2Operator in
    · rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
      have hUU : Uᴴ * U = 1 := hU.1
      rw [hUU]; exact Matrix.l2_opNorm_one_le
  nlinarith [opNorm_nonneg U]

/-- Left operator-Frobenius submultiplicativity: `‖A B‖_F ≤ ‖A‖_op ‖B‖_F`. -/
theorem frobNorm_mul_le_opNorm_mul_frobNorm (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg B))).mp ?_
  have hcol : ∀ j : Fin d,
      ∑ i : Fin d, ‖(A * B) i j‖ ^ 2 ≤ opNorm A ^ 2 * ∑ i : Fin d, ‖B i j‖ ^ 2 := fun j ↦ by
    let b : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ B i j)
    let v : EuclideanSpace ℂ (Fin d) := (EuclideanSpace.equiv (Fin d) ℂ).symm (A *ᵥ b)
    have hv_norm : ‖v‖ ≤ opNorm A * ‖b‖ := by
      rw [opNorm_eq_norm]
      open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mulVec A b
    have hv_sq : ‖v‖ ^ 2 ≤ (opNorm A * ‖b‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (opNorm_nonneg A) (norm_nonneg b))).mpr hv_norm
    rw [EuclideanSpace.norm_sq_eq] at hv_sq
    have hb_sq : ‖b‖ ^ 2 = ∑ i : Fin d, ‖B i j‖ ^ 2 := EuclideanSpace.norm_sq_eq b
    have hv_eq : ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 = ∑ i : Fin d, ‖(A * B) i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [v, b, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hv_eq, mul_pow, hb_sq] at hv_sq; exact hv_sq
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcol j
  rw [Finset.sum_comm, ← Finset.mul_sum, Finset.sum_comm (f := fun j i ↦ ‖B i j‖ ^ 2)] at hsum
  rw [frobNorm_sq_eq_sum (A * B), mul_pow, frobNorm_sq_eq_sum B]
  exact hsum

/-- Right Frobenius-operator submultiplicativity: `‖A B‖_F ≤ ‖A‖_F ‖B‖_op`. -/
theorem frobNorm_mul_le_frobNorm_mul_opNorm (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  rw [← frobNorm_conjTranspose (A * B), Matrix.conjTranspose_mul]
  exact (frobNorm_mul_le_opNorm_mul_frobNorm Bᴴ Aᴴ).trans_eq
    (by rw [opNorm_conjTranspose, frobNorm_conjTranspose, mul_comm])

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobNorm_mul_unitary {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A * U) = frobNorm A := by
  have hUU : U * Uᴴ = 1 := hU.2
  have hsq : frobNorm (A * U) ^ 2 = frobNorm A ^ 2 := by
    rw [frobNorm_sq_eq_re_trace_mul_conjTranspose, frobNorm_sq_eq_re_trace_mul_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
  nlinarith [frobNorm_nonneg (A * U), frobNorm_nonneg A]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobNorm_unitary_mul {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (U * A) = frobNorm A := by
  rw [← frobNorm_conjTranspose (U * A), Matrix.conjTranspose_mul,
    frobNorm_mul_unitary (conjTranspose_mem_unitaryGroup hU), frobNorm_conjTranspose]

/-- The Frobenius norm of the `d × d` identity matrix equals `\sqrt{d}`. -/
theorem frobNorm_one_eq_sqrt (d : ℕ) :
    frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) = Real.sqrt d := by
  have hsq : frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) ^ 2 = d := by
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul]; simp [Matrix.trace]
  rw [← hsq, Real.sqrt_sq (frobNorm_nonneg _)]

/-- Cauchy-Schwarz inequality for the matrix trace: `|\mathrm{tr}(A B)| ≤ ‖A‖_F ‖B‖_F`. -/
theorem norm_trace_mul_le_frobNorm (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖(A * B).trace‖ ≤ frobNorm A * frobNorm B := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm]
  open scoped Matrix.Norms.Frobenius InnerProductSpace in
  · have htr : (A * B).trace = ⟪Aᴴ, B⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [htr, ← Matrix.frobenius_norm_conjTranspose A]
    exact norm_inner_le_norm Aᴴ B

/-- Submultiplicativity of the Frobenius norm across a nonempty finite product of matrices. -/
theorem frobNorm_finProd_le {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (List.ofFn A).prod ≤ ∏ i : Fin k, frobNorm (A i) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [List.ofFn_succ]
    | succ n =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      exact (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (ih (Nat.succ_pos n) (fun i ↦ A i.succ)) (frobNorm_nonneg (A 0)))

/-- Trace bound across a finite product of `k ≥ 2` matrices. -/
theorem norm_trace_finProd_le {k : ℕ} (hk : 2 ≤ k) (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    ‖(List.ofFn A).prod.trace‖ ≤ ∏ i : Fin k, frobNorm (A i) := by
  rcases k with _ | _ | m
  · omega
  · omega
  · rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (norm_trace_mul_le_frobNorm _ _).trans (mul_le_mul_of_nonneg_left
      (frobNorm_finProd_le (Nat.succ_pos m) (fun i ↦ A i.succ)) (frobNorm_nonneg (A 0)))

/-- Trace bound for a single `d × d` matrix: `|\mathrm{tr}(A)| ≤ \sqrt{d} ‖A‖_F`. -/
theorem norm_trace_le_sqrt_mul_frobNorm (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A.trace‖ ≤ Real.sqrt d * frobNorm A := by
  simpa [Matrix.one_mul, frobNorm_one_eq_sqrt] using
    norm_trace_mul_le_frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) A

/-- Sharpness witness for Lemma 5.2 (`\label{L5.2}`, `main.tex:829–835` in `arXiv:2110.12366v3`):
for `k = 1` and `d = 2`, the identity matrix `I_2` satisfies
`‖I_2‖_F = \sqrt{2} < 2 = |\mathrm{tr}(I_2)|`, showing that `k ≥ 2` is necessary for
`|\mathrm{tr}(A_1 \cdots A_k)| ≤ \prod_i ‖A_i‖_F`. -/
theorem norm_trace_one_not_le_frobNorm :
    frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) < ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).trace‖ := by
  rw [frobNorm_one_eq_sqrt, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Telescoping Frobenius bound for a product of two contractions in operator norm. -/
theorem frobNorm_mul_sub_mul_le {A₁ A₂ B₁ B₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₂ : opNorm A₂ ≤ 1) (hB₁ : opNorm B₁ ≤ 1) :
    frobNorm (A₁ * A₂ - B₁ * B₂) ≤ frobNorm (A₁ - B₁) + frobNorm (A₂ - B₂) := by
  have hid : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  rw [hid]
  have h1 := (frobNorm_mul_le_frobNorm_mul_opNorm (A₁ - B₁) A₂).trans
    (mul_le_of_le_one_right (frobNorm_nonneg _) hA₂)
  have h2 := (frobNorm_mul_le_opNorm_mul_frobNorm B₁ (A₂ - B₂)).trans
    (mul_le_of_le_one_left (frobNorm_nonneg _) hB₁)
  exact (frobNorm_add_le _ _).trans (add_le_add h1 h2)

private theorem opNorm_finProd_le_one (k : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, opNorm (A i) ≤ 1) : opNorm (List.ofFn A).prod ≤ 1 := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, opNorm_eq_norm]
    open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one_le
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have htail := ih (fun i ↦ A i.succ) (fun i ↦ hA i.succ)
    exact (opNorm_mul_le _ _).trans
      ((mul_le_of_le_one_right (opNorm_nonneg _) htail).trans (hA 0))

/-- Telescoping Frobenius bound across finite products of operator-norm contractions. -/
theorem frobNorm_finProd_sub_le (k : ℕ) (A B : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, opNorm (A i) ≤ 1) (hB : ∀ i, opNorm (B i) ≤ 1) :
    frobNorm ((List.ofFn A).prod - (List.ofFn B).prod) ≤ ∑ i : Fin k, frobNorm (A i - B i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    have hAt := opNorm_finProd_le_one m _ (fun i ↦ hA i.succ)
    exact (frobNorm_mul_sub_mul_le hAt (hB 0)).trans
      (add_le_add le_rfl (ih _ _ (fun i ↦ hA i.succ) (fun i ↦ hB i.succ)))

end MatrixNormInequalities

/-! ### Unitary Ensemble Coupling Estimates (Lemma 5.5 `\label{L5.4}` & Sec. 6.1.2) -/

section CouplingEstimates

variable {N d : ℕ}

/-- Commutator-like unitary difference bound: `‖U_i U_jᴴ - U_j U_iᴴ‖_F ≤ 2 ‖U_i - U_j‖_F`. -/
theorem frobNorm_unitary_comm_sub_le {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    frobNorm (U i * (U j)ᴴ - U j * (U i)ᴴ) ≤ 2 * frobNorm (U i - U j) := by
  have hUi : U i * (U i)ᴴ = 1 := (hU i).2
  have hid : U i * (U j)ᴴ - U j * (U i)ᴴ = (U i - U j) * (U i)ᴴ - U i * (U i - U j)ᴴ := by
    rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub, hUi, sub_sub_sub_cancel_left]
  rw [hid]
  refine (frobNorm_sub_le_add _ _).trans ?_
  rw [frobNorm_mul_unitary (conjTranspose_mem_unitaryGroup (hU i)),
    frobNorm_unitary_mul (hU i), frobNorm_conjTranspose, two_mul]

/-- Average Frobenius bound on `skewCoupling`:
`‖\Delta_i‖_F ≤ \frac{1}{N} \sum_{k=1}^N ‖U_k - U_i‖_F`. -/
theorem frobNorm_skewCoupling_le_avg {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    frobNorm (skewCoupling U i) ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, frobNorm (U k - U i) := by
  rw [skewCoupling_eq_sum, frobNorm_smul, norm_inv, norm_mul, Complex.norm_ofNat,
    Complex.norm_natCast]
  calc (2 * (N : ℝ))⁻¹ * frobNorm (∑ k : Fin N, (U k * (U i)ᴴ - U i * (U k)ᴴ))
      ≤ (2 * (N : ℝ))⁻¹ * ∑ k : Fin N, 2 * frobNorm (U k - U i) :=
        mul_le_mul_of_nonneg_left ((frobNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ frobNorm_unitary_comm_sub_le hU k i)) (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ k : Fin N, frobNorm (U k - U i) := by rw [← Finset.mul_sum]; ring

/-- The centroid `matrixMean U` of a unitary ensemble has `L²` operator norm at most `1`. -/
theorem opNorm_matrixMean_le_one {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) : opNorm (matrixMean U) ≤ 1 := by
  cases N with
  | zero => simp [matrixMean_def]
  | succ m =>
    have hN : (0 : ℝ) < m + 1 := by positivity
    rw [matrixMean_def, opNorm_smul, norm_inv, Complex.norm_natCast]
    calc ((m + 1 : ℕ) : ℝ)⁻¹ * opNorm (∑ j : Fin (m + 1), U j)
        ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (m + 1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((opNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ opNorm_unitary_le_one (hU j))) (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hN.ne']

/-- The operator norm of `skewCoupling U i` is bounded by the operator norm of `matrixMean U`. -/
theorem opNorm_skewCoupling_le_matrixMean {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    opNorm (skewCoupling U i) ≤ opNorm (matrixMean U) := by
  rw [skewCoupling_def, opNorm_smul, norm_inv, Complex.norm_ofNat]
  have hUi : opNorm (U i) ≤ 1 := opNorm_unitary_le_one (hU i)
  have h1 : opNorm (matrixMean U * (U i)ᴴ) ≤ opNorm (matrixMean U) :=
    (opNorm_mul_le (matrixMean U) (U i)ᴴ).trans
      (by rw [opNorm_conjTranspose]; exact mul_le_of_le_one_right (opNorm_nonneg _) hUi)
  have h2 : opNorm (U i * (matrixMean U)ᴴ) ≤ opNorm (matrixMean U) :=
    (opNorm_mul_le (U i) (matrixMean U)ᴴ).trans
      (by rw [opNorm_conjTranspose]; exact mul_le_of_le_one_left (opNorm_nonneg _) hUi)
  linarith [opNorm_sub_le_add (matrixMean U * (U i)ᴴ) (U i * (matrixMean U)ᴴ)]

/-- The operator norm of `skewCoupling U i` is at most `1` for any unitary ensemble `U`. -/
theorem opNorm_skewCoupling_le_one {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i : Fin N) :
    opNorm (skewCoupling U i) ≤ 1 :=
  (opNorm_skewCoupling_le_matrixMean hU i).trans (opNorm_matrixMean_le_one hU)

private theorem skewCoupling_sub_eq (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    skewCoupling U i - skewCoupling U j =
      ((2 : ℂ)⁻¹) • (matrixMean U * (U i - U j)ᴴ - (U i - U j) * (matrixMean U)ᴴ) := by
  rw [skewCoupling_def, skewCoupling_def, ← smul_sub, Matrix.conjTranspose_sub, Matrix.mul_sub,
    Matrix.sub_mul]
  congr 1; abel

/-- Pairwise Frobenius Lipschitz bound `‖\Delta_i - \Delta_j‖_F ≤ ‖U_i - U_j‖_F`. -/
theorem frobNorm_skewCoupling_sub_le {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    frobNorm (skewCoupling U i - skewCoupling U j) ≤ frobNorm (U i - U j) := by
  rw [skewCoupling_sub_eq, frobNorm_smul, norm_inv, Complex.norm_ofNat]
  have hUc : opNorm (matrixMean U) ≤ 1 := opNorm_matrixMean_le_one hU
  have h1 : frobNorm (matrixMean U * (U i - U j)ᴴ) ≤ frobNorm (U i - U j) :=
    (frobNorm_mul_le_opNorm_mul_frobNorm (matrixMean U) (U i - U j)ᴴ).trans
      (by rw [frobNorm_conjTranspose]; exact mul_le_of_le_one_left (frobNorm_nonneg _) hUc)
  have h2 : frobNorm ((U i - U j) * (matrixMean U)ᴴ) ≤ frobNorm (U i - U j) :=
    (frobNorm_mul_le_frobNorm_mul_opNorm (U i - U j) (matrixMean U)ᴴ).trans
      (by rw [opNorm_conjTranspose]; exact mul_le_of_le_one_right (frobNorm_nonneg _) hUc)
  linarith [frobNorm_sub_le_add (matrixMean U * (U i - U j)ᴴ) ((U i - U j) * (matrixMean U)ᴴ)]

/-- Pairwise operator-norm Lipschitz bound `‖\Delta_i - \Delta_j‖_op ≤ ‖U_i - U_j‖_op`. -/
theorem opNorm_skewCoupling_sub_le {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    opNorm (skewCoupling U i - skewCoupling U j) ≤ opNorm (U i - U j) := by
  rw [skewCoupling_sub_eq, opNorm_smul, norm_inv, Complex.norm_ofNat]
  have hUc : opNorm (matrixMean U) ≤ 1 := opNorm_matrixMean_le_one hU
  have h1 : opNorm (matrixMean U * (U i - U j)ᴴ) ≤ opNorm (U i - U j) :=
    (opNorm_mul_le (matrixMean U) (U i - U j)ᴴ).trans
      (by rw [opNorm_conjTranspose]; exact mul_le_of_le_one_left (opNorm_nonneg _) hUc)
  have h2 : opNorm ((U i - U j) * (matrixMean U)ᴴ) ≤ opNorm (U i - U j) :=
    (opNorm_mul_le (U i - U j) (matrixMean U)ᴴ).trans
      (by rw [opNorm_conjTranspose]; exact mul_le_of_le_one_right (opNorm_nonneg _) hUc)
  linarith [opNorm_sub_le_add (matrixMean U * (U i - U j)ᴴ) ((U i - U j) * (matrixMean U)ᴴ)]

/-- The relative-position distance between two unitary ensembles is at most the sum of their
ensemble diameters. -/
theorem relPosDist_le_add_ensembleDiam {U V : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    relPosDist U V ≤ ensembleDiam U + ensembleDiam V := by
  rw [relPosDist_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    have hUj : U j * (U j)ᴴ = 1 := (hU j).2
    have hVj : V j * (V j)ᴴ = 1 := (hV j).2
    have hid : U i * (U j)ᴴ - V i * (V j)ᴴ = (U i - U j) * (U j)ᴴ - (V i - V j) * (V j)ᴴ := by
      rw [Matrix.sub_mul, Matrix.sub_mul, hUj, hVj, sub_sub_sub_cancel_right]
    rw [hid]
    refine (frobNorm_sub_le_add _ _).trans ?_
    rw [frobNorm_mul_unitary (conjTranspose_mem_unitaryGroup (hU j)),
      frobNorm_mul_unitary (conjTranspose_mem_unitaryGroup (hV j))]
    exact add_le_add (frobNorm_sub_le_ensembleDiam U i j) (frobNorm_sub_le_ensembleDiam V i j)
  · exact add_nonneg (ensembleDiam_nonneg U) (ensembleDiam_nonneg V)

/-- The Frobenius difference of `skewCoupling` across two configurations is bounded by their
relative-position distance `relPosDist U V`. -/
theorem frobNorm_skewCoupling_sub_le_relPosDist (U V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i : Fin N) : frobNorm (skewCoupling U i - skewCoupling V i) ≤ relPosDist U V := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  rw [skewCoupling_eq_sum, skewCoupling_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    frobNorm_smul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  have hterm : ∀ k : Fin N,
      frobNorm ((U k * (U i)ᴴ - U i * (U k)ᴴ) - (V k * (V i)ᴴ - V i * (V k)ᴴ)) ≤
        2 * relPosDist U V := fun k ↦ by
    have hrew : (U k * (U i)ᴴ - U i * (U k)ᴴ) - (V k * (V i)ᴴ - V i * (V k)ᴴ) =
        (U k * (U i)ᴴ - V k * (V i)ᴴ) - (U i * (U k)ᴴ - V i * (V k)ᴴ) := by abel
    rw [hrew]
    linarith [frobNorm_sub_le_add (U k * (U i)ᴴ - V k * (V i)ᴴ) (U i * (U k)ᴴ - V i * (V k)ᴴ),
      frobNorm_relPos_le_relPosDist U V k i, frobNorm_relPos_le_relPosDist U V i k]
  calc (2 * (N : ℝ))⁻¹ *
        frobNorm (∑ k : Fin N, ((U k * (U i)ᴴ - U i * (U k)ᴴ) - (V k * (V i)ᴴ - V i * (V k)ᴴ)))
      ≤ (2 * (N : ℝ))⁻¹ * ∑ _k : Fin N, 2 * relPosDist U V :=
        mul_le_mul_of_nonneg_left ((frobNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ hterm k)) (by positivity)
    _ = relPosDist U V := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end CouplingEstimates

/-! ### Exponential Lipschitz Bounds and Binomial Series (Lemma 6.1 `\label{L6.1}`, `(D-8)`) -/

section ExponentialAndSeries

variable {d : ℕ}

private theorem frobNorm_exp_sub_le_of_skewHermitian {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    frobNorm (NormedSpace.exp X - NormedSpace.exp Y) ≤ frobNorm (X - Y) := by
  open scoped Matrix.Norms.Frobenius in
  · let g : ℝ → Matrix (Fin d) (Fin d) ℂ :=
      fun t ↦ NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • Y)
    let g' : ℝ → Matrix (Fin d) (Fin d) ℂ :=
      fun t ↦ NormedSpace.exp (t • (-X)) * (Y - X) * NormedSpace.exp (t • Y)
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      refine ((hasDerivAt_exp_smul_const (-X) t).mul
        (hasDerivAt_exp_smul_const' Y t)).congr_deriv ?_
      simp only [g', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc, neg_add_eq_sub]
      ext i j; rfl
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ frobNorm (X - Y) := fun t _ ↦ by
      have hu1 : NormedSpace.exp (t • (-X)) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
        exp_mem_unitaryGroup_of_skewHermitian (by
          rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, Matrix.conjTranspose_neg,
            hX, neg_neg, smul_neg, neg_neg])
      have hu2 : NormedSpace.exp (t • Y) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
        exp_mem_unitaryGroup_of_skewHermitian (by
          rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hY, smul_neg])
      rw [← frobNorm_eq_norm, frobNorm_mul_unitary hu2, frobNorm_unitary_mul hu1,
        frobNorm_sub_rev]
    have hmvt : frobNorm (g 1 - g 0) ≤ frobNorm (X - Y) := by
      rw [frobNorm_eq_norm]
      exact norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound
    have hg1 : NormedSpace.exp X * (g 1 - g 0) = NormedSpace.exp Y - NormedSpace.exp X := by
      simp only [g, zero_smul, one_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_sub,
        ← Matrix.mul_assoc]
      rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
        NormedSpace.exp_zero, Matrix.one_mul]
    rw [frobNorm_sub_rev, ← hg1, frobNorm_unitary_mul (exp_mem_unitaryGroup_of_skewHermitian hX)]
    exact hmvt

/-- Frobenius Lipschitz bound `‖e^{i A} - e^{i B}‖_F ≤ ‖A - B‖_F` for Hermitian `A, B`. -/
theorem frobNorm_exp_I_sub_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    frobNorm (NormedSpace.exp (Complex.I • A) - NormedSpace.exp (Complex.I • B)) ≤
      frobNorm (A - B) := by
  have hIA : (Complex.I • A)ᴴ = -(Complex.I • A) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hA.eq, neg_smul]
  have hIB : (Complex.I • B)ᴴ = -(Complex.I • B) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hB.eq, neg_smul]
  exact (frobNorm_exp_sub_le_of_skewHermitian hIA hIB).trans_eq
    (by rw [← smul_sub, frobNorm_smul, Complex.norm_I, one_mul])

/-- Scaled Frobenius Lipschitz bound `‖e^{-i r A} - e^{-i r B}‖_F ≤ |r| ‖A - B‖_F` for Hermitian
matrices `A, B` and `r : ℝ`. -/
theorem frobNorm_exp_neg_I_smul_sub_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℝ) :
    frobNorm (NormedSpace.exp (-(Complex.I * (r : ℂ)) • A) -
        NormedSpace.exp (-(Complex.I * (r : ℂ)) • B)) ≤ |r| * frobNorm (A - B) :=
  (frobNorm_exp_sub_le_of_skewHermitian (conjTranspose_neg_I_smul_of_isHermitian hA r)
    (conjTranspose_neg_I_smul_of_isHermitian hB r)).trans_eq
    (by rw [← smul_sub, frobNorm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs])

/-- Scaled Frobenius Lipschitz bound `‖e^{\beta X} - e^{\beta Y}‖_F ≤ |\beta| ‖X - Y‖_F` for
skew-Hermitian matrices `X, Y` and `\beta : ℝ`. -/
theorem frobNorm_exp_skewHermitian_sub_le {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (β : ℝ) :
    frobNorm (NormedSpace.exp ((β : ℂ) • X) - NormedSpace.exp ((β : ℂ) • Y)) ≤
      |β| * frobNorm (X - Y) := by
  have hβX : ((β : ℂ) • X)ᴴ = -((β : ℂ) • X) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg]
  have hβY : ((β : ℂ) • Y)ᴴ = -((β : ℂ) • Y) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY, smul_neg]
  exact (frobNorm_exp_sub_le_of_skewHermitian hβX hβY).trans_eq
    (by rw [← smul_sub, frobNorm_smul, Complex.norm_real, Real.norm_eq_abs])

/-- Noncommutative binomial difference polynomial `\sum_{k=0}^m \binom{m}{k} (-X)^k Y^{m-k}`. -/
noncomputable def binomMatrixDiff (X Y : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) • ((-X) ^ k * Y ^ (m - k))

theorem binomMatrixDiff_def (X Y : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    binomMatrixDiff X Y m =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) • ((-X) ^ k * Y ^ (m - k)) := by rfl

@[simp]
theorem binomMatrixDiff_zero (X Y : Matrix (Fin d) (Fin d) ℂ) : binomMatrixDiff X Y 0 = 1 := by
  simp [binomMatrixDiff_def]

/-- At degree `1`, `binomMatrixDiff X Y 1 = Y - X`. -/
theorem binomMatrixDiff_one (X Y : Matrix (Fin d) (Fin d) ℂ) :
    binomMatrixDiff X Y 1 = Y - X := by
  rw [binomMatrixDiff_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [sub_eq_add_neg]

private theorem conjTranspose_pow (A : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (A ^ k)ᴴ = (Aᴴ) ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.conjTranspose_mul, ih, pow_succ']

/-- Conjugate transpose of `binomMatrixDiff X Y m` for skew-Hermitian `X, Y`. -/
theorem conjTranspose_binomMatrixDiff_of_skewHermitian {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (m : ℕ) :
    (binomMatrixDiff X Y m)ᴴ = binomMatrixDiff Y X m := by
  rw [binomMatrixDiff_def, binomMatrixDiff_def, Matrix.conjTranspose_sum,
    ← Finset.sum_range_reflect (fun k ↦ (Nat.choose m k : ℂ) • ((-Y) ^ k * X ^ (m - k))) (m + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, Nat.sub_sub_self hkm, Nat.choose_symm hkm,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_natCast, Matrix.conjTranspose_mul,
    conjTranspose_pow, conjTranspose_pow, Matrix.conjTranspose_neg, hX, neg_neg, hY]

/-- Pascal telescoping identity:
`binomMatrixDiff X Y (m + 1) = \sum_{k=0}^m \binom{m}{k} (-X)^k (Y - X) Y^{m-k}`. -/
theorem binomMatrixDiff_succ (X Y : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    binomMatrixDiff X Y (m + 1) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) • ((-X) ^ k * (Y - X) * Y ^ (m - k)) := by
  have hsplit : ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℂ) • ((-X) ^ k * (Y - X) * Y ^ (m - k)) =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) • ((-X) ^ k * Y ^ (m + 1 - k))) +
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) • ((-X) ^ (k + 1) * Y ^ (m - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← smul_add, Nat.succ_sub hkm, pow_succ', pow_succ, Matrix.mul_sub, Matrix.sub_mul,
      sub_eq_add_neg]
    congr 1; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  rw [hsplit, binomMatrixDiff_def, Finset.sum_range_succ' _ (m + 1),
    Finset.sum_range_succ (fun k ↦ (Nat.choose (m + 1) (k + 1) : ℂ) •
      ((-X) ^ (k + 1) * Y ^ (m + 1 - (k + 1)))) m,
    Finset.sum_range_succ' (fun k ↦ (Nat.choose m k : ℂ) • ((-X) ^ k * Y ^ (m + 1 - k))) m,
    Finset.sum_range_succ (fun k ↦ (Nat.choose m k : ℂ) • ((-X) ^ (k + 1) * Y ^ (m - k))) m]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, Matrix.one_mul,
    Nat.sub_zero, Nat.choose_self, Nat.sub_self, Matrix.mul_one]
  have hmid : (∑ k ∈ Finset.range m,
        (Nat.choose (m + 1) (k + 1) : ℂ) • ((-X) ^ (k + 1) * Y ^ (m + 1 - (k + 1)))) =
      (∑ k ∈ Finset.range m,
        (Nat.choose m (k + 1) : ℂ) • ((-X) ^ (k + 1) * Y ^ (m + 1 - (k + 1)))) +
      ∑ k ∈ Finset.range m, (Nat.choose m k : ℂ) • ((-X) ^ (k + 1) * Y ^ (m - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, ← add_smul, ← Nat.cast_add, add_comm (Nat.choose m (k + 1)),
      ← Nat.choose_succ_succ]
  rw [hmid]; abel

private theorem opNorm_pow_le_one {A : Matrix (Fin d) (Fin d) ℂ} (hA : opNorm A ≤ 1) (k : ℕ) :
    opNorm (A ^ k) ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero, opNorm_eq_norm]
    open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_one_le
  | succ n ih =>
    rw [pow_succ]
    exact (opNorm_mul_le _ _).trans ((mul_le_of_le_one_left (opNorm_nonneg A) ih).trans hA)

/-- Frobenius norm bound `‖binomMatrixDiff X Y (m + 1)‖_F ≤ 2^m ‖Y - X‖_F` for operator-norm
contractions `X, Y`. -/
theorem frobNorm_binomMatrixDiff_succ_le {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : opNorm X ≤ 1) (hY : opNorm Y ≤ 1) (m : ℕ) :
    frobNorm (binomMatrixDiff X Y (m + 1)) ≤ (2 : ℝ) ^ m * frobNorm (Y - X) := by
  rw [binomMatrixDiff_succ]
  have hX' : opNorm (-X) ≤ 1 := by simpa only [opNorm_neg] using hX
  have hterm : ∀ k ∈ Finset.range (m + 1),
      frobNorm ((Nat.choose m k : ℂ) • ((-X) ^ k * (Y - X) * Y ^ (m - k))) ≤
        (Nat.choose m k : ℝ) * frobNorm (Y - X) := fun k _ ↦ by
    rw [frobNorm_smul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := (frobNorm_mul_le_frobNorm_mul_opNorm ((-X) ^ k * (Y - X)) (Y ^ (m - k))).trans
      (mul_le_of_le_one_right (frobNorm_nonneg _) (opNorm_pow_le_one hY _))
    exact h1.trans ((frobNorm_mul_le_opNorm_mul_frobNorm ((-X) ^ k) (Y - X)).trans
      (mul_le_of_le_one_left (frobNorm_nonneg _) (opNorm_pow_le_one hX' _)))
  calc frobNorm (∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) • ((-X) ^ k * (Y - X) * Y ^ (m - k)))
      ≤ ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * frobNorm (Y - X) :=
        (frobNorm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (2 : ℝ) ^ m * frobNorm (Y - X) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem hasSum_binomMatrixDiff_series (X Y : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    HasSum (fun m : ℕ ↦ ((β ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff X Y m)
      (NormedSpace.exp (-(β : ℂ) • X) * NormedSpace.exp ((β : ℂ) • Y)) := by
  open scoped Matrix.Norms.Frobenius in
  · let f : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ ((k.factorial : ℝ)⁻¹) • (β • (-X)) ^ k
    let g : ℕ → Matrix (Fin d) (Fin d) ℂ := fun l ↦ ((l.factorial : ℝ)⁻¹) • (β • Y) ^ l
    have hrad := (NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin d) (Fin d) ℂ)).symm
    have hf_norm : Summable (fun k ↦ ‖f k‖) :=
      NormedSpace.norm_expSeries_summable_of_mem_ball' (β • (-X)) (hrad ▸ edist_lt_top _ _)
    have hg_norm : Summable (fun l ↦ ‖g l‖) :=
      NormedSpace.norm_expSeries_summable_of_mem_ball' (β • Y) (hrad ▸ edist_lt_top _ _)
    have hprod : HasSum (fun m ↦ ∑ k ∈ Finset.range (m + 1), f k * g (m - k))
        ((∑' n, f n) * ∑' n, g n) := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    have hexp1 : ∑' n, f n = NormedSpace.exp (-(β : ℂ) • X) := by
      have hsmul : -(β : ℂ) • X = β • (-X) := by ext i j; simp [Complex.real_smul]
      rw [hsmul, NormedSpace.exp_eq_tsum ℝ]
    have hexp2 : ∑' n, g n = NormedSpace.exp ((β : ℂ) • Y) := by
      have hsmul : (β : ℂ) • Y = β • Y := by ext i j; simp [Complex.real_smul]
      rw [hsmul, NormedSpace.exp_eq_tsum ℝ]
    rw [hexp1, hexp2] at hprod
    refine hprod.congr_fun fun m ↦ ?_
    rw [binomMatrixDiff_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [f, g, smul_pow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    have hchoose : (Nat.choose m k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
        (m.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hpow : (β : ℂ) ^ k * (β : ℂ) ^ (m - k) = (β : ℂ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    have hck : (Nat.choose m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmkf : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hchoose, ← hpow]; field_simp

/-- Summability of the Cauchy product expansion of `e^{-\beta X} e^{\beta Y}` in the Frobenius
norm topology. -/
theorem summable_binomMatrixDiff_series (X Y : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    Summable (fun m : ℕ ↦ ((β ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff X Y m) := by
  open scoped Matrix.Norms.Frobenius in exact (hasSum_binomMatrixDiff_series X Y β).summable

/-- Cauchy product expansion `e^{-\beta X} e^{\beta Y} = \sum_{m=0}^\infty \frac{\beta^m}{m!}
binomMatrixDiff X Y m` in the Frobenius norm topology. -/
theorem exp_neg_smul_mul_exp_smul_eq_tsum (X Y : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    NormedSpace.exp (-(β : ℂ) • X) * NormedSpace.exp ((β : ℂ) • Y) =
      ∑' m : ℕ, ((β ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff X Y m := by
  open scoped Matrix.Norms.Frobenius in exact (hasSum_binomMatrixDiff_series X Y β).tsum_eq.symm

end ExponentialAndSeries

end Papers.arxiv_2110_12366
