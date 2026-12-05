module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Ergodic
   Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling",
   arXiv:2112.02311 (v1), https://arxiv.org/abs/2112.02311. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2112_02311.ErgodicCapacity
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Primal and Dual SVD-Reduced Ergodic Capacity and MIMO Reciprocity

Formalization (under standard Lean axioms) of the increasing Wishart eigenvalue vector, the
primal and dual singular-value-decomposition (SVD) reduced ergodic capacity expressions, MIMO
uplink/downlink reciprocity, and an explicit counterexample refuting general equality for
anisotropic IRS gains.

## Main declarations

* `Papers.arxiv_2112_02311.wishartIncreasingEigenvalues`,
  `Papers.arxiv_2112_02311.wishartIncreasingEigenvalues_def`,
  `Papers.arxiv_2112_02311.wishartIncreasingEigenvalues_nonneg`: increasing eigenvalues
  `w₁ ≤ ⋯ ≤ w_q` (`q = min M N`) of the fast-fading Wishart matrix `X₁ * X₁ᴴ` or `X₁ᴴ * X₁`.
* `Papers.arxiv_2112_02311.svdReducedDiag`,
  `Papers.arxiv_2112_02311.svdReducedDiag_def`: diagonal matrix
  `L_hat = diag(γ_i w_i)_{i=1}^{min(M, N)}` appearing in the SVD-reduced capacity integral.
* `Papers.arxiv_2112_02311.svdReducedCapacity`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_def`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_nonneg`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_zero_snr`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_zero_gains`: primal SVD-reduced ergodic capacity
  `E[log₂ det (I_K + (SNR / M) X̂₂ L̂ X̂₂ᴴ)]` (`R₂ = I_K`).
* `Papers.arxiv_2112_02311.dualSvdReducedCapacity`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_def`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_nonneg`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_zero_snr`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_zero_gains`: dual SVD-reduced ergodic capacity
  `E[log₂ det (I_M + (SNR / M) X̃₁ᴴ L̃ X̃₁)]` (`Λ_{T₁} P = I_M`, `q̃ = min K N`,
  `X̃₁ ∈ ℂ^{q̃ × M}`).
* `Papers.arxiv_2112_02311.ergodicCapacity_reciprocity_unit`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_eq_svdReducedCapacity`,
  `Papers.arxiv_2112_02311.ergodicCapacity_ne_svdReducedCapacity_anisotropic`: MIMO reciprocity
  for unit input covariance and SVD-reduced capacity, plus an explicit counterexample refuting
  general equality for anisotropic IRS gains.

## Source correspondence

Formalizes `CapacityIRS.tex` (`arXiv:2112.02311v1`),
Section III.A eqs. (9)--(14).

## Formalization Notes

* **SVD reduction with diagonal correlation and matrix dimensions (`CapacityIRS.tex`, Section
  III.A, eqs. (9)--(14))**: Eqs. (9)--(11) apply `X₁ = U₁ D₁ V₁ᴴ` and state that `U₁` is
  absorbed into `X₂` by unitary invariance, leaving `L_hat = diag(γ_i λ_i²)`. Because `U₁`
  depends on `X₁` and `Λ_{T₂}^{1/2} Θ Λ_{R₁}^{1/2}` is diagonal rather than scalar in general,
  `U₁` does not cancel unless the effective IRS gains are isotropic. Theorem
  `ergodicCapacity_ne_svdReducedCapacity_anisotropic` exhibits an explicit counterexample at
  `(K, N, M) = (1, 2, 1)` with passive reflections `Θ = practicalRBM 0 1 0 ![0, π / 2]` and
  `Θ' = practicalRBM 0 1 0 ![π / 2, 0]` (amplitudes `1 / 2, 1 ∈ [0, 1]`, squared gains `1 / 4, 1`).
  Furthermore, eq. (14) states `X̃₁ ~ CN(0, I_M ⊗ I_{q̃})` with `q̃ = min(K, N)`, which corresponds
  to an `M × q̃` matrix, whereas `X̃₁ᴴ L̃ X̃₁` inside the `M × M` determinant requires
  `X̃₁ ∈ ℂ^{q̃ × M}`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2112_02311

/-! ### Increasing Wishart eigenvalues and SVD-reduced capacity definitions -/

section SVDReducedDefs

/-- Increasing eigenvalues `w_0 ≤ ⋯ ≤ w_{q-1}` (`q = min M N`) of `X₁ * X₁ᴴ` (when `N ≤ M`) or
`X₁ᴴ * X₁` (when `M < N`). -/
def wishartIncreasingEigenvalues {N M : ℕ} (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    Fin (min M N) → ℝ :=
  if h : N ≤ M then
    fun i ↦
      (Matrix.isHermitian_mul_conjTranspose_self X₁).eigenvalues₀
        ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩
  else
    fun i ↦
      (Matrix.isHermitian_conjTranspose_mul_self X₁).eigenvalues₀
        ⟨M - 1 - i.val, by rw [Fintype.card_fin]; omega⟩

/-- Definitional expansion of `wishartIncreasingEigenvalues`. -/
theorem wishartIncreasingEigenvalues_def {N M : ℕ} (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    wishartIncreasingEigenvalues X₁ =
      if h : N ≤ M then
        fun i ↦
          (Matrix.isHermitian_mul_conjTranspose_self X₁).eigenvalues₀
            ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩
      else
        fun i ↦
          (Matrix.isHermitian_conjTranspose_mul_self X₁).eigenvalues₀
            ⟨M - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ := (rfl)

/-- Every entry of `wishartIncreasingEigenvalues X₁` is nonnegative. -/
theorem wishartIncreasingEigenvalues_nonneg {N M : ℕ} (X₁ : Matrix (Fin N) (Fin M) ℂ)
    (i : Fin (min M N)) : 0 ≤ wishartIncreasingEigenvalues X₁ i := by
  rw [wishartIncreasingEigenvalues_def]; split_ifs with h
  · exact (Matrix.posSemidef_self_mul_conjTranspose X₁).eigenvalues₀_nonneg _
  · exact (Matrix.posSemidef_conjTranspose_mul_self X₁).eigenvalues₀_nonneg _

/-- Diagonal matrix `L_hat = diag(γ_i w_i)_{i=1}^{min(M, N)}` in the SVD-reduced capacity. -/
def svdReducedDiag {N M : ℕ} (γ : Fin (min M N) → ℝ) (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin (min M N)) (Fin (min M N)) ℂ :=
  Matrix.diagonal fun i ↦ ((γ i * wishartIncreasingEigenvalues X₁ i : ℝ) : ℂ)

/-- Definitional expansion of `svdReducedDiag`. -/
theorem svdReducedDiag_def {N M : ℕ} (γ : Fin (min M N) → ℝ) (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    svdReducedDiag γ X₁ =
      Matrix.diagonal fun i ↦ ((γ i * wishartIncreasingEigenvalues X₁ i : ℝ) : ℂ) := (rfl)

/-- Primal SVD-reduced ergodic capacity `E[log₂ det (I_K + (SNR / M) X̂₂ L̂ X̂₂ᴴ)]` (`R₂ = I_K`). -/
def svdReducedCapacity {K N M : ℕ} (snr : ℝ) (γ : Fin (min M N) → ℝ) : ℝ :=
  ∫ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
    Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
      (p.2 * svdReducedDiag γ p.1 * p.2ᴴ)).det.re)
    ∂((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K (min M N)))

/-- Definitional expansion of `svdReducedCapacity`. -/
theorem svdReducedCapacity_def {K N M : ℕ} (snr : ℝ) (γ : Fin (min M N) → ℝ) :
    svdReducedCapacity (K := K) snr γ =
      ∫ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2 * svdReducedDiag γ p.1 * p.2ᴴ)).det.re)
        ∂((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K (min M N))) := (rfl)

/-- Dual SVD-reduced ergodic capacity `E[log₂ det (I_M + (SNR / M) X̃₁ᴴ L̃ X̃₁)]`
(`Λ_{T₁} P = I_M`, `q̃ = min K N`, `X̃₁ ∈ ℂ^{q̃ × M}`). -/
def dualSvdReducedCapacity {K N M : ℕ} (snr : ℝ) (γ : Fin (min K N) → ℝ) : ℝ :=
  ∫ p : Matrix (Fin K) (Fin N) ℂ × Matrix (Fin (min K N)) (Fin M) ℂ,
    Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
      (p.2ᴴ * svdReducedDiag γ p.1ᴴ * p.2)).det.re)
    ∂((unitComplexMatrixMeasure K N).prod (unitComplexMatrixMeasure (min K N) M))

/-- Definitional expansion of `dualSvdReducedCapacity`. -/
theorem dualSvdReducedCapacity_def {K N M : ℕ} (snr : ℝ) (γ : Fin (min K N) → ℝ) :
    dualSvdReducedCapacity (M := M) snr γ =
      ∫ p : Matrix (Fin K) (Fin N) ℂ × Matrix (Fin (min K N)) (Fin M) ℂ,
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2ᴴ * svdReducedDiag γ p.1ᴴ * p.2)).det.re)
        ∂((unitComplexMatrixMeasure K N).prod (unitComplexMatrixMeasure (min K N) M)) := (rfl)

private lemma posSemidef_svdReducedDiag {N M : ℕ} {γ : Fin (min M N) → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    (svdReducedDiag γ X₁).PosSemidef := by
  rw [svdReducedDiag_def, Matrix.posSemidef_diagonal_iff]
  intro i; exact_mod_cast mul_nonneg (hγ i) (wishartIncreasingEigenvalues_nonneg X₁ i)

/-- SVD-reduced capacity is nonnegative for `0 ≤ snr` and nonnegative gains `γ`. -/
theorem svdReducedCapacity_nonneg {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {γ : Fin (min M N) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    0 ≤ svdReducedCapacity (K := K) snr γ :=
  integral_nonneg fun p ↦
    logb_re_det_one_add_smul_nonneg
      ((posSemidef_svdReducedDiag hγ p.1).mul_mul_conjTranspose_same p.2)
      (div_nonneg hsnr (Nat.cast_nonneg M))

/-- Dual SVD-reduced capacity is nonnegative for `0 ≤ snr` and nonnegative gains `γ`. -/
theorem dualSvdReducedCapacity_nonneg {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {γ : Fin (min K N) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    0 ≤ dualSvdReducedCapacity (K := K) (N := N) (M := M) snr γ :=
  integral_nonneg fun p ↦
    logb_re_det_one_add_smul_nonneg
      ((posSemidef_svdReducedDiag hγ p.1ᴴ).conjTranspose_mul_mul_same p.2)
      (div_nonneg hsnr (Nat.cast_nonneg M))

/-- SVD-reduced capacity vanishes at `snr = 0`. -/
theorem svdReducedCapacity_zero_snr {K N M : ℕ} (γ : Fin (min M N) → ℝ) :
    svdReducedCapacity (K := K) 0 γ = 0 := by simp [svdReducedCapacity_def]

/-- Dual SVD-reduced capacity vanishes at `snr = 0`. -/
theorem dualSvdReducedCapacity_zero_snr {K N M : ℕ} (γ : Fin (min K N) → ℝ) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) 0 γ = 0 := by
  simp [dualSvdReducedCapacity_def]

/-- SVD-reduced capacity vanishes when all effective IRS gains vanish (`γ = 0`). -/
theorem svdReducedCapacity_zero_gains {K N M : ℕ} (snr : ℝ) :
    svdReducedCapacity (K := K) snr (0 : Fin (min M N) → ℝ) = 0 := by
  have hd : ∀ X₁, svdReducedDiag (0 : Fin (min M N) → ℝ) X₁ = 0 := fun X₁ ↦ by
    ext i j; simp [svdReducedDiag_def]
  simp_rw [svdReducedCapacity_def, hd]; simp

/-- Dual SVD-reduced capacity vanishes when all effective IRS gains vanish (`γ = 0`). -/
theorem dualSvdReducedCapacity_zero_gains {K N M : ℕ} (snr : ℝ) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) snr (0 : Fin (min K N) → ℝ) = 0 := by
  have hd : ∀ X₂ : Matrix (Fin K) (Fin N) ℂ, svdReducedDiag (0 : Fin (min K N) → ℝ) X₂ᴴ = 0 :=
    fun X₂ ↦ by ext i j; simp [svdReducedDiag_def]
  simp_rw [dualSvdReducedCapacity_def, hd]; simp

end SVDReducedDefs

/-! ### MIMO reciprocity and anisotropic counterexample -/

section ReciprocityAndCounterexample

private lemma cfc_sqrt_one {N : ℕ} : CFC.sqrt (1 : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  CFC.sqrt_unique (mul_one _) zero_le_one

private lemma cfc_sqrt_herm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma det_one_add_smul_mul_comm {p q : ℕ} (c : ℂ)
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin p) ℂ) :
    (1 + c • (A * B)).det = (1 + c • (B * A)).det := by
  have h1 : 1 + c • (A * B) = 1 - (-c) • (A * B) := by rw [neg_smul, sub_neg_eq_add]
  have h2 : 1 + c • (B * A) = 1 - (-c) • (B * A) := by rw [neg_smul, sub_neg_eq_add]
  rw [h1, h2, ← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]

private def frobSq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

private lemma frobSq_nonneg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma trace_re_mul_conjTranspose_eq_frobSq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    (A * Aᴴ).trace.re = frobSq A := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply, frobSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_conj]

private lemma frobSq_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin r) ℂ) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  have hentry : ∀ i k, Complex.normSq ((A * B) i k) ≤
      (∑ j, Complex.normSq (A i j)) * (∑ j, Complex.normSq (B j k)) := fun i k ↦ by
    rw [Complex.normSq_eq_norm_sq, Matrix.mul_apply]
    have htri : ‖∑ j : Fin q, A i j * B j k‖ ≤ ∑ j : Fin q, ‖A i j‖ * ‖B j k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun j ↦ ‖A i j‖) (fun j ↦ ‖B j k‖)
    simp only [← Complex.normSq_eq_norm_sq] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  calc frobSq (A * B)
      ≤ ∑ i : Fin p, ∑ k : Fin r, (∑ j, Complex.normSq (A i j)) * (∑ j, Complex.normSq (B j k)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hentry i k
    _ = (∑ i : Fin p, ∑ j, Complex.normSq (A i j)) *
          (∑ k : Fin r, ∑ j, Complex.normSq (B j k)) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
    _ = frobSq A * frobSq B := by
        rw [frobSq, frobSq]; congr 1; exact Finset.sum_comm

private lemma logb_re_det_one_add_smul_mul_conjTranspose_le {p q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (B : Matrix (Fin p) (Fin q) ℂ) :
    Real.logb 2 ((1 + (c : ℂ) • (B * Bᴴ)).det.re) ≤ (c / Real.log 2) * frobSq B := by
  have hA := Matrix.posSemidef_self_mul_conjTranspose B
  rw [logb_re_det_one_add_smul_eq_sum hA hc, ← trace_re_mul_conjTranspose_eq_frobSq B]
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card (Fin p)) ≃ Fin p,
      ∀ i, hA.isHermitian.eigenvalues (e i) = hA.isHermitian.eigenvalues₀ i :=
    ⟨Fintype.equivOfCardEq (Fintype.card_fin _), hA.isHermitian.eigenvalues_apply_equivOfCardEq⟩
  have htr : (B * Bᴴ).trace.re = ∑ i, hA.isHermitian.eigenvalues₀ i := by
    have h1 := congrArg Complex.re (hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1)
    rw [pow_one] at h1
    have h2 : (B * Bᴴ).trace.re = ∑ j : Fin p, hA.isHermitian.eigenvalues j := by
      simpa [Complex.ofReal_sum] using h1
    rw [h2]; exact (Fintype.sum_equiv e _ _ fun i ↦ (he i).symm).symm
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < 1 + c * hA.isHermitian.eigenvalues₀ i :=
    by linarith [mul_nonneg hc (hA.eigenvalues₀_nonneg i)]
  rw [Real.logb, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hpos])
    (Real.log_pos (by norm_num)).le

private lemma continuous_sum_finset {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {p q r : ℕ}
    {f : α → Matrix (Fin p) (Fin q) ℂ} {g : α → Matrix (Fin q) (Fin r) ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ f x * g x :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hg))

private lemma measurable_matrix_conjTranspose {α : Type*} [MeasurableSpace α] {p q : ℕ}
    {f : α → Matrix (Fin p) (Fin q) ℂ} (hf : Measurable f) : Measurable fun x ↦ (f x)ᴴ :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    continuous_star.measurable.comp ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf))

private lemma measurable_matrix_det {K : ℕ} :
    Measurable (Matrix.det : Matrix (Fin K) (Fin K) ℂ → ℂ) := by
  have heq : (Matrix.det : Matrix (Fin K) (Fin K) ℂ → ℂ) = fun M ↦
      ∑ σ : Equiv.Perm (Fin K), Equiv.Perm.sign σ • ∏ i : Fin K, M (σ i) i :=
    funext Matrix.det_apply
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ ↦ measurable_const.smul
    (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply (σ i)))

private lemma measurable_logb_det_one_add_smul {α : Type*} [MeasurableSpace α] {K : ℕ} (c : ℝ)
    {f : α → Matrix (Fin K) (Fin K) ℂ} (hf : Measurable f) :
    Measurable fun x ↦ Real.logb 2 ((1 + (c : ℂ) • f x).det.re) := by
  have h1 : Measurable fun x ↦ 1 + (c : ℂ) • f x :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.add (measurable_const.mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)))
  exact (Real.measurable_log.div_const (Real.log 2)).comp
    (Complex.continuous_re.measurable.comp (measurable_matrix_det.comp h1))

private lemma integrable_normSq_stdComplexGaussian :
    Integrable Complex.normSq stdComplexGaussian := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal 2).integrable_norm_pow two_ne_zero
  have hpair_meas : Measurable (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [h]; fun_prop
  rw [stdComplexGaussian_def,
    integrable_map_measure Complex.continuous_normSq.measurable.aestronglyMeasurable
      hpair_meas.aemeasurable]
  have hcomp : Complex.normSq ∘ (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
    ext ⟨a, b⟩; simp [Complex.normSq_apply, sq]
  rw [hcomp]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa using hsq.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hsq
  exact h1.add h2

private lemma integrable_frobSq_unitComplexMatrixMeasure (p q : ℕ) :
    Integrable (frobSq : Matrix (Fin p) (Fin q) ℂ → ℝ) (unitComplexMatrixMeasure p q) := by
  have hfrob_std : Integrable (frobSq : Matrix (Fin p) (Fin q) ℂ → ℝ)
      (stdComplexMatrixMeasure p q) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
      have hmp1 : MeasurePreserving (fun X : Matrix (Fin p) (Fin q) ℂ ↦ X i)
          (Measure.pi fun _ : Fin p ↦ stdComplexVecMeasure q) (stdComplexVecMeasure q) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin p ↦ stdComplexVecMeasure q) i
      have hmp2 : MeasurePreserving (fun v : Fin q → ℂ ↦ v j)
          (stdComplexVecMeasure q) stdComplexGaussian := by
        rw [stdComplexVecMeasure_def]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin q ↦ stdComplexGaussian) j
      have hmp : MeasurePreserving (fun X : Matrix (Fin p) (Fin q) ℂ ↦ X i j)
          (stdComplexMatrixMeasure p q) stdComplexGaussian := by
        rw [stdComplexMatrixMeasure_def]; exact hmp2.comp hmp1
      exact (hmp.integrable_comp Complex.continuous_normSq.measurable.aestronglyMeasurable).mpr
        integrable_normSq_stdComplexGaussian
  have hsc_meas : Measurable (fun X : Matrix (Fin p) (Fin q) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hfrob_meas : Measurable (frobSq : Matrix (Fin p) (Fin q) ℂ → ℝ) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      Complex.continuous_normSq.measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [unitComplexMatrixMeasure_def,
    integrable_map_measure hfrob_meas.aestronglyMeasurable hsc_meas.aemeasurable]
  have hcomp : (frobSq : Matrix (Fin p) (Fin q) ℂ → ℝ) ∘
      (fun X : Matrix (Fin p) (Fin q) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) =
      fun X ↦ (2⁻¹ : ℝ) * frobSq X := by
    ext X; simp only [Function.comp_apply, frobSq, Matrix.smul_apply, smul_eq_mul, map_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hns : Complex.normSq ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
    rw [hns]
  rw [hcomp]; exact hfrob_std.const_mul (2⁻¹)

private lemma wishartIncreasingEigenvalues_le_frobSq {N M : ℕ}
    (X₁ : Matrix (Fin N) (Fin M) ℂ) (k : Fin (min M N)) :
    wishartIncreasingEigenvalues X₁ k ≤ frobSq X₁ := by
  have hsum_eig : ∀ {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ} (hB : B.IsHermitian),
      B.trace.re = ∑ i, hB.eigenvalues₀ i := fun {r B} hB ↦ by
    obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card (Fin r)) ≃ Fin r,
        ∀ i, hB.eigenvalues (e i) = hB.eigenvalues₀ i :=
      ⟨Fintype.equivOfCardEq (Fintype.card_fin _), hB.eigenvalues_apply_equivOfCardEq⟩
    have htr1 := congrArg Complex.re (hB.trace_pow_eq_sum_eigenvalues_pow 1)
    rw [pow_one] at htr1
    have htr2 : B.trace.re = ∑ j : Fin r, hB.eigenvalues j := by
      simpa [Complex.ofReal_sum] using htr1
    rw [htr2]; exact (Fintype.sum_equiv e _ _ fun i ↦ (he i).symm).symm
  rw [wishartIncreasingEigenvalues_def]; split_ifs with h
  · have hre : frobSq X₁ =
        ∑ i, (Matrix.isHermitian_mul_conjTranspose_self X₁).eigenvalues₀ i := by
      rw [← trace_re_mul_conjTranspose_eq_frobSq X₁]
      exact hsum_eig (Matrix.isHermitian_mul_conjTranspose_self X₁)
    rw [hre]; exact Finset.single_le_sum
      (fun i _ ↦ (Matrix.posSemidef_self_mul_conjTranspose X₁).eigenvalues₀_nonneg i)
      (Finset.mem_univ _)
  · have hfrob : (X₁ᴴ * X₁).trace.re = frobSq X₁ := by
      have h1 : (X₁ᴴ * X₁).trace.re = (X₁ᴴ * X₁ᴴᴴ).trace.re := by simp
      rw [h1, trace_re_mul_conjTranspose_eq_frobSq, frobSq_conjTranspose]
    have hre : frobSq X₁ =
        ∑ i, (Matrix.isHermitian_conjTranspose_mul_self X₁).eigenvalues₀ i := by
      rw [← hfrob]; exact hsum_eig (Matrix.isHermitian_conjTranspose_mul_self X₁)
    rw [hre]; exact Finset.single_le_sum
      (fun i _ ↦ (Matrix.posSemidef_conjTranspose_mul_self X₁).eigenvalues₀_nonneg i)
      (Finset.mem_univ _)
where
  frobSq_conjTranspose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : frobSq Aᴴ = frobSq A := by
    simp only [frobSq, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
    rw [Finset.sum_comm]

private lemma continuous_eigenvalues₀_comp {N M n : ℕ}
    {f : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : Continuous f) (hh : ∀ X, (f X).IsHermitian) :
    Continuous fun X ↦ (hh X).eigenvalues₀ :=
  (Matrix.continuous_eigenvalues₀ (n := Fin n) (𝕜 := ℂ)).comp (hf.subtype_mk hh)

private lemma continuous_wishartIncreasingEigenvalues {N M : ℕ} :
    Continuous (wishartIncreasingEigenvalues (N := N) (M := M)) := by
  have hrow : ∀ r : Fin N, Continuous fun X₁ : Matrix (Fin N) (Fin M) ℂ ↦ X₁ r :=
    fun r ↦ continuous_apply r
  have hentry : ∀ (r : Fin N) (c : Fin M),
      Continuous fun X₁ : Matrix (Fin N) (Fin M) ℂ ↦ X₁ r c :=
    fun r c ↦ (continuous_apply c).comp (hrow r)
  have hmul₁ : Continuous fun X₁ : Matrix (Fin N) (Fin M) ℂ ↦ X₁ * X₁ᴴ :=
    continuous_pi fun i ↦ continuous_pi fun k ↦ by
      change Continuous fun X₁ : Matrix (Fin N) (Fin M) ℂ ↦ ∑ j : Fin M, X₁ i j * star (X₁ k j)
      exact continuous_sum_finset Finset.univ fun j _ ↦
        continuous_mul.comp ((hentry i j).prodMk (continuous_star.comp (hentry k j)))
  have hmul₂ : Continuous fun X₁ : Matrix (Fin N) (Fin M) ℂ ↦ X₁ᴴ * X₁ :=
    continuous_pi fun i ↦ continuous_pi fun k ↦ by
      change Continuous fun X₁ : Matrix (Fin N) (Fin M) ℂ ↦ ∑ j : Fin N, star (X₁ j i) * X₁ j k
      exact continuous_sum_finset Finset.univ fun j _ ↦
        continuous_mul.comp ((continuous_star.comp (hentry j i)).prodMk (hentry j k))
  by_cases h : N ≤ M
  · have heq : (wishartIncreasingEigenvalues (N := N) (M := M)) =
        fun X₁ i ↦
          (Matrix.isHermitian_mul_conjTranspose_self X₁).eigenvalues₀
            ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :=
      funext fun X₁ ↦ by rw [wishartIncreasingEigenvalues_def, dite_eq_left h]
    have heig := continuous_eigenvalues₀_comp hmul₁ Matrix.isHermitian_mul_conjTranspose_self
    rw [heq]
    exact continuous_pi fun i ↦
      (continuous_apply (⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin N)))).comp heig
  · have heq : (wishartIncreasingEigenvalues (N := N) (M := M)) =
        fun X₁ i ↦
          (Matrix.isHermitian_conjTranspose_mul_self X₁).eigenvalues₀
            ⟨M - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :=
      funext fun X₁ ↦ by rw [wishartIncreasingEigenvalues_def, dite_eq_right h]
    have heig := continuous_eigenvalues₀_comp hmul₂ Matrix.isHermitian_conjTranspose_mul_self
    rw [heq]
    exact continuous_pi fun i ↦
      (continuous_apply (⟨M - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin M)))).comp heig

private def svdSqrtDiag {N M : ℕ} (γ : Fin (min M N) → ℝ) (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin (min M N)) (Fin (min M N)) ℂ :=
  Matrix.diagonal fun i ↦ ((Real.sqrt (γ i * wishartIncreasingEigenvalues X₁ i) : ℝ) : ℂ)

private lemma svdSqrtDiag_mul_self {N M : ℕ} {γ : Fin (min M N) → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    svdSqrtDiag γ X₁ * svdSqrtDiag γ X₁ = svdReducedDiag γ X₁ := by
  rw [svdSqrtDiag, svdReducedDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt
    (mul_nonneg (hγ i) (wishartIncreasingEigenvalues_nonneg X₁ i))]

private lemma integrable_svdReducedCapacity {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {γ : Fin (min M N) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    Integrable
      (fun p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ ↦
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2 * svdReducedDiag γ p.1 * p.2ᴴ)).det.re))
      ((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K (min M N))) := by
  have hS_meas : Measurable (svdSqrtDiag γ : Matrix (Fin N) (Fin M) ℂ →
      Matrix (Fin (min M N)) (Fin (min M N)) ℂ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun X₁ ↦ svdSqrtDiag γ X₁ i j
    simp only [svdSqrtDiag, Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
        (measurable_const.mul ((continuous_apply _).measurable.comp
          continuous_wishartIncreasingEigenvalues.measurable)))
    · exact measurable_const
  have hS_herm : ∀ X₁, (svdSqrtDiag γ X₁)ᴴ = svdSqrtDiag γ X₁ := fun X₁ ↦
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simp [Real.sqrt_nonneg]).isHermitian.eq
  have hmat : ∀ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
      p.2 * svdReducedDiag γ p.1 * p.2ᴴ = (p.2 * svdSqrtDiag γ p.1) * (p.2 * svdSqrtDiag γ p.1)ᴴ :=
    fun p ↦ by
      rw [← svdSqrtDiag_mul_self hγ p.1, Matrix.conjTranspose_mul, hS_herm]
      simp only [Matrix.mul_assoc]
  have hSS : ∀ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (p.2 * svdReducedDiag γ p.1 * p.2ᴴ)).det.re) =
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
        ((p.2 * svdSqrtDiag γ p.1) * (p.2 * svdSqrtDiag γ p.1)ᴴ)).det.re) :=
    fun p ↦ by rw [hmat p]
  simp_rw [hSS]
  let B := fun p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ ↦
    p.2 * svdSqrtDiag γ p.1
  have hB_meas : Measurable B :=
    measurable_matrix_mul measurable_snd (hS_meas.comp measurable_fst)
  have hmeas := measurable_logb_det_one_add_smul (snr / (M : ℝ))
    (measurable_matrix_mul hB_meas (measurable_matrix_conjTranspose hB_meas))
  refine (((integrable_frobSq_unitComplexMatrixMeasure N M).mul_prod
      (integrable_frobSq_unitComplexMatrixMeasure K (min M N))).const_mul
      (((snr / (M : ℝ)) / Real.log 2) * (∑ i : Fin (min M N), γ i))).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  have hc : 0 ≤ snr / (M : ℝ) := div_nonneg hsnr (Nat.cast_nonneg M)
  rw [Real.norm_of_nonneg
    (logb_re_det_one_add_smul_nonneg (Matrix.posSemidef_self_mul_conjTranspose _) hc)]
  refine (logb_re_det_one_add_smul_mul_conjTranspose_le hc (B p)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc (Real.log_pos (by norm_num)).le)
  have hfrobS : frobSq (svdSqrtDiag γ p.1) ≤ (∑ i : Fin (min M N), γ i) * frobSq p.1 := by
    have h1 : frobSq (svdSqrtDiag γ p.1) =
        ∑ i : Fin (min M N), γ i * wishartIncreasingEigenvalues p.1 i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [svdSqrtDiag, Complex.normSq_ofReal, Real.mul_self_sqrt
          (mul_nonneg (hγ i) (wishartIncreasingEigenvalues_nonneg p.1 i))]
      · intro j _ hj; simp [svdSqrtDiag, hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (wishartIncreasingEigenvalues_le_frobSq p.1 i) (hγ i)
  calc frobSq (p.2 * svdSqrtDiag γ p.1) ≤ frobSq p.2 * frobSq (svdSqrtDiag γ p.1) := frobSq_mul _ _
    _ ≤ frobSq p.2 * ((∑ i, γ i) * frobSq p.1) :=
        mul_le_mul_of_nonneg_left hfrobS (frobSq_nonneg p.2)
    _ = (∑ i, γ i) * (frobSq p.1 * frobSq p.2) := by ring

private noncomputable def unitaryMulEquiv {p q : ℕ}
    (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) :
    Matrix (Fin p) (Fin q) ℂ ≃ᵐ Matrix (Fin p) (Fin q) ℂ where
  toFun X := U * X * V
  invFun Y := Uᴴ * Y * Vᴴ
  left_inv X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hU₁, hV₂, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU₂, hV₁, Matrix.one_mul, Matrix.mul_one]
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun X : Matrix (Fin p) (Fin q) ℂ ↦ (U * X * V) i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_matrix_entry l k)).mul measurable_const
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun Y : Matrix (Fin p) (Fin q) ℂ ↦ (Uᴴ * Y * Vᴴ) i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_matrix_entry l k)).mul measurable_const

private lemma measurePreserving_unitaryMulEquiv {p q : ℕ}
    (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ)
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) :
    MeasurePreserving (unitaryMulEquiv U V hU₁ hU₂ hV₁ hV₂)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure p q) := by
  have hR : MeasurePreserving (fun X : Matrix (Fin p) (Fin q) ℂ ↦ X * V)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure p q) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      change Measurable fun X : Matrix (Fin p) (Fin q) ℂ ↦ (X * V) i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        (measurable_matrix_entry i k).mul measurable_const,
      unitComplexMatrixMeasure_map_mul_right hV₁⟩
  have hL : MeasurePreserving (fun X : Matrix (Fin p) (Fin q) ℂ ↦ U * X)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure p q) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      change Measurable fun X : Matrix (Fin p) (Fin q) ℂ ↦ (U * X) i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_matrix_entry k j),
      unitComplexMatrixMeasure_map_mul_left hU₁⟩
  exact hR.comp hL

private noncomputable def conjTransposeMeasEquiv (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℂ ≃ᵐ Matrix (Fin q) (Fin p) ℂ where
  toFun := Matrix.conjTranspose
  invFun := Matrix.conjTranspose
  left_inv X := Matrix.conjTranspose_conjTranspose X
  right_inv Y := Matrix.conjTranspose_conjTranspose Y
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    continuous_star.measurable.comp (measurable_matrix_entry j i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    continuous_star.measurable.comp (measurable_matrix_entry j i)

private lemma measurePreserving_conjTranspose (p q : ℕ) :
    MeasurePreserving (conjTransposeMeasEquiv p q)
      (unitComplexMatrixMeasure p q) (unitComplexMatrixMeasure q p) := by
  have hstar_std : MeasurePreserving (star : ℂ → ℂ) stdComplexGaussian stdComplexGaussian := by
    let swapProd : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun x ↦ (x.1, -x.2), invFun := fun x ↦ (x.1, -x.2),
        left_inv := fun ⟨a, b⟩ ↦ by simp, right_inv := fun ⟨a, b⟩ ↦ by simp,
        measurable_toFun := measurable_fst.prodMk measurable_snd.neg,
        measurable_invFun := measurable_fst.prodMk measurable_snd.neg }
    have hpair : Measurable (fun x : ℝ × ℝ ↦ (⟨x.1, x.2⟩ : ℂ)) := by
      have h : (fun x : ℝ × ℝ ↦ (⟨x.1, x.2⟩ : ℂ)) =
          fun x ↦ (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by ext ⟨a, b⟩; simp [Complex.ext_iff]
      rw [h]; fun_prop
    have hneg_g : MeasurePreserving (Neg.neg : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
      refine ⟨measurable_neg, ?_⟩
      simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    have hsw : MeasurePreserving swapProd ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (MeasurePreserving.id _).prod hneg_g
    refine ⟨continuous_star.measurable, ?_⟩
    rw [stdComplexGaussian_def, Measure.map_map continuous_star.measurable hpair]
    have hcomp : star ∘ (fun x : ℝ × ℝ ↦ (⟨x.1, x.2⟩ : ℂ)) =
        (fun x : ℝ × ℝ ↦ (⟨x.1, x.2⟩ : ℂ)) ∘ swapProd := by
      ext ⟨a, b⟩; simp [swapProd, Complex.ext_iff]
    rw [hcomp, ← Measure.map_map hpair swapProd.measurable, hsw.map_eq]
  have hto_eq : ∀ {a b : ℕ},
      (stdComplexMatrixMeasure a b).map
        (fun X : Matrix (Fin a) (Fin b) ℂ ↦ fun k : Fin a × Fin b ↦ X k.1 k.2) =
      Measure.pi fun _ : Fin a × Fin b ↦ stdComplexGaussian := by
    intro a b
    let toP : Matrix (Fin a) (Fin b) ℂ → (Fin a × Fin b → ℂ) := fun X k ↦ X k.1 k.2
    have htoP : Measurable toP :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
    symm; refine Measure.pi_eq fun r hr ↦ ?_
    rw [Measure.map_apply htoP (MeasurableSet.univ_pi hr)]
    have hpre : toP ⁻¹' (Set.univ.pi r) =
        Set.univ.pi fun i : Fin a ↦ Set.univ.pi fun j : Fin b ↦ r (i, j) :=
      Set.ext fun X ↦
        ⟨fun h i _ j _ ↦ h (i, j) (Set.mem_univ _),
         fun h ⟨i, j⟩ _ ↦ h i (Set.mem_univ i) j (Set.mem_univ j)⟩
    rw [hpre, stdComplexMatrixMeasure_def]
    change (Measure.pi fun _ : Fin a ↦ stdComplexVecMeasure b)
      (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ r (i, j)) = _
    rw [Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [stdComplexVecMeasure_def, Measure.pi_pi]
  have hof_eq : ∀ {a b : ℕ},
      (Measure.pi fun _ : Fin a × Fin b ↦ stdComplexGaussian).map
        (fun f : Fin a × Fin b → ℂ ↦ (fun i j ↦ f (i, j) : Matrix (Fin a) (Fin b) ℂ)) =
      stdComplexMatrixMeasure a b := by
    intro a b
    let toP : Matrix (Fin a) (Fin b) ℂ → (Fin a × Fin b → ℂ) := fun X k ↦ X k.1 k.2
    let ofP : (Fin a × Fin b → ℂ) → Matrix (Fin a) (Fin b) ℂ := fun f i j ↦ f (i, j)
    have htoP : Measurable toP :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
    have hofP : Measurable ofP :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
    have hid : ofP ∘ toP = id := by ext X i j; rfl
    have h1 := congrArg (Measure.map ofP) hto_eq
    change Measure.map ofP (Measure.map toP (stdComplexMatrixMeasure a b)) = _ at h1
    rw [Measure.map_map hofP htoP, hid, Measure.map_id] at h1
    exact h1.symm
  have hct_std : MeasurePreserving (Matrix.conjTranspose : Matrix (Fin p) (Fin q) ℂ →
      Matrix (Fin q) (Fin p) ℂ) (stdComplexMatrixMeasure p q) (stdComplexMatrixMeasure q p) := by
    refine ⟨(conjTransposeMeasEquiv p q).measurable, ?_⟩
    let toP : Matrix (Fin p) (Fin q) ℂ → (Fin p × Fin q → ℂ) := fun X k ↦ X k.1 k.2
    let ofQ : (Fin q × Fin p → ℂ) → Matrix (Fin q) (Fin p) ℂ := fun f i j ↦ f (i, j)
    have htoP : Measurable toP :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
    have hofQ : Measurable ofQ :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
    let e_idx : (Fin p × Fin q) ≃ (Fin q × Fin p) := Equiv.prodComm (Fin p) (Fin q)
    let permStar : (Fin p × Fin q → ℂ) → (Fin q × Fin p → ℂ) := fun f k ↦ star (f (e_idx.symm k))
    have hperm : MeasurePreserving permStar
        (Measure.pi fun _ : Fin p × Fin q ↦ stdComplexGaussian)
        (Measure.pi fun _ : Fin q × Fin p ↦ stdComplexGaussian) :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin q × Fin p ↦ stdComplexGaussian) e_idx).comp
        (MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hstar_std)
    have hcomp : (Matrix.conjTranspose : Matrix (Fin p) (Fin q) ℂ → Matrix (Fin q) (Fin p) ℂ) =
        ofQ ∘ permStar ∘ toP := by ext X i j; rfl
    rw [hcomp, ← Measure.map_map hofQ (hperm.measurable.comp htoP),
      ← Measure.map_map hperm.measurable htoP, hto_eq, hperm.map_eq]
    dsimp only [ofQ]
    exact hof_eq
  refine ⟨(conjTransposeMeasEquiv p q).measurable, ?_⟩
  have hsc : Measurable (fun X : Matrix (Fin p) (Fin q) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hsc' : Measurable (fun Y : Matrix (Fin q) (Fin p) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • Y) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [unitComplexMatrixMeasure_def, unitComplexMatrixMeasure_def,
    Measure.map_map (conjTransposeMeasEquiv p q).measurable hsc]
  have hcomm : (conjTransposeMeasEquiv p q : Matrix (Fin p) (Fin q) ℂ → _) ∘
      (fun X : Matrix (Fin p) (Fin q) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) =
      (fun Y : Matrix (Fin q) (Fin p) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • Y) ∘
        (conjTransposeMeasEquiv p q) := by
    ext X i j
    change star (((Real.sqrt 2)⁻¹ : ℂ) • X j i) = ((Real.sqrt 2)⁻¹ : ℂ) • star (X j i)
    simp
  have hct_eq : (⇑(conjTransposeMeasEquiv p q) : Matrix (Fin p) (Fin q) ℂ → _) =
      Matrix.conjTranspose := rfl
  rw [hcomm, ← Measure.map_map hsc' (conjTransposeMeasEquiv p q).measurable, hct_eq,
    hct_std.map_eq]

private noncomputable def permMatrixC {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ := fun i j ↦ if σ i = j then 1 else 0

private lemma permMatrixC_conjTranspose_mul {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (permMatrixC σ)ᴴ * permMatrixC σ = 1 := by
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, permMatrixC]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
  · intro i _ hi
    have hne : σ i ≠ j := fun h ↦ hi (σ.injective (by simpa using h))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMatrixC_mul_diagonal_mul_conjTranspose {N : ℕ} (σ : Equiv.Perm (Fin N))
    (d : Fin N → ℂ) :
    permMatrixC σ * Matrix.diagonal d * (permMatrixC σ)ᴴ = Matrix.diagonal (d ∘ σ) := by
  ext i k; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, permMatrixC]
  rw [Finset.sum_eq_single (σ k)]
  · rw [Finset.sum_eq_single (σ i)]
    · by_cases hik : i = k
      · subst hik; simp
      · have hne : σ i ≠ σ k := fun h ↦ hik (σ.injective h)
        simp [hne, hik]
    · intro j _ hj; by_cases hjk : j = σ k
      · subst hjk; simp [Ne.symm hj]
      · simp [hjk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl; have hne : σ k ≠ l := Ne.symm hl; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- MIMO uplink/downlink reciprocity for `ergodicCapacity` with unit input covariance `Q = 1`
and `T₁ = 1, R₂ = 1`: swapping `(K, M)` and `(X₁, X₂)` with `(X₂ᴴ, X₁ᴴ)` rescales `snr` by
`K / M` and replaces `(R₁, T₂, Θ)` by `(T₂, R₁, Θᴴ)`. -/
theorem ergodicCapacity_reciprocity_unit (K N M : ℕ) (snr : ℝ)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₂ : Matrix (Fin N) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ergodicCapacity (K := K) (M := M) snr R₁ 1 1 T₂ Θ 1 =
      ergodicCapacity (K := M) (M := K) (snr * (K : ℝ) / (M : ℝ)) T₂ 1 1 R₁ Θᴴ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : ∀ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin 0) (Fin N) ℂ,
        instCapacity snr (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2) 1 = 0 :=
      fun p ↦ by simp [instCapacity_def]
    rw [ergodicCapacity_def]; simp_rw [h0]; simp [ergodicCapacity_zero_snr]
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h0 : ∀ p : Matrix (Fin N) (Fin 0) ℂ × Matrix (Fin K) (Fin N) ℂ,
          instCapacity snr (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2) 1 = 0 :=
        fun p ↦ by simp [instCapacity_def]
      rw [ergodicCapacity_def]; simp_rw [h0]; simp [ergodicCapacity_zero_snr]
    · have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hsnr_eq : (snr * (K : ℝ) / (M : ℝ)) / (K : ℝ) = snr / (M : ℝ) := by
        field_simp [hK_ne, hM_ne]
      let e₁ := conjTransposeMeasEquiv N M
      let e₂ := conjTransposeMeasEquiv K N
      let mp₁ := measurePreserving_conjTranspose N M
      let mp₂ := measurePreserving_conjTranspose K N
      let swapEq : (Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ) ≃ᵐ
          (Matrix (Fin N) (Fin K) ℂ × Matrix (Fin M) (Fin N) ℂ) :=
        (e₁.prodCongr e₂).trans MeasurableEquiv.prodComm
      have hswap_fn : (⇑swapEq : _ → _) = Prod.swap ∘ ⇑(e₁.prodCongr e₂) := rfl
      have hmp : MeasurePreserving swapEq
          ((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K N))
          ((unitComplexMatrixMeasure N K).prod (unitComplexMatrixMeasure M N)) := by
        rw [hswap_fn]
        exact MeasureTheory.Measure.measurePreserving_swap.comp (mp₁.prod mp₂)
      rw [ergodicCapacity_def, ergodicCapacity_def]
      conv_rhs => rw [← hmp.integral_comp swapEq.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      have hswap : swapEq p = (p.2ᴴ, p.1ᴴ) := rfl
      change instCapacity snr (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2) 1 =
        instCapacity (snr * ↑K / ↑M) (kroneckerChannel T₂ 1 (swapEq p).1) Θᴴ
          (kroneckerChannel 1 R₁ (swapEq p).2) 1
      rw [hswap]
      have hcas : (cascadedChannel (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2))ᴴ =
          cascadedChannel (kroneckerChannel T₂ 1 p.2ᴴ) Θᴴ (kroneckerChannel 1 R₁ p.1ᴴ) := by
        simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one,
          Matrix.one_mul, Matrix.conjTranspose_mul, cfc_sqrt_herm, Matrix.mul_assoc]
      have hdet : ((1 : Matrix (Fin K) (Fin K) ℂ) + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (cascadedChannel (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2) *
            (1 : Matrix (Fin M) (Fin M) ℂ) *
            (cascadedChannel (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2))ᴴ)).det =
          ((1 : Matrix (Fin M) (Fin M) ℂ) + (((snr * (K : ℝ) / (M : ℝ)) / (K : ℝ) : ℝ) : ℂ) •
          (cascadedChannel (kroneckerChannel T₂ 1 p.2ᴴ) Θᴴ (kroneckerChannel 1 R₁ p.1ᴴ) *
            (1 : Matrix (Fin K) (Fin K) ℂ) *
            (cascadedChannel (kroneckerChannel T₂ 1 p.2ᴴ) Θᴴ
              (kroneckerChannel 1 R₁ p.1ᴴ))ᴴ)).det := by
        rw [hsnr_eq, Matrix.mul_one, Matrix.mul_one, det_one_add_smul_mul_comm, ← hcas,
          Matrix.conjTranspose_conjTranspose]
      rw [instCapacity_def, instCapacity_def, hdet]

/-- Exact reciprocity identity equating `dualSvdReducedCapacity` at `(K, N, M, snr)` to
`svdReducedCapacity` at `(M, N, K, snr * K / M)` for nonnegative gains `γ`. -/
theorem dualSvdReducedCapacity_eq_svdReducedCapacity (K N M : ℕ) (snr : ℝ)
    {γ : Fin (min K N) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) snr γ =
      svdReducedCapacity (K := M) (N := N) (M := K) (snr * (K : ℝ) / (M : ℝ)) γ := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : ∀ p : Matrix (Fin 0) (Fin N) ℂ × Matrix (Fin (min 0 N)) (Fin M) ℂ,
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2ᴴ * svdReducedDiag γ p.1ᴴ * p.2)).det.re) = 0 := fun p ↦ by
      have hm0 : p.2ᴴ * svdReducedDiag γ p.1ᴴ * p.2 = 0 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (Fin.cast (Nat.zero_min N) k)
      simp [hm0]
    simp_rw [dualSvdReducedCapacity_def, h0]; simp [svdReducedCapacity_zero_snr]
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h0 : ∀ p : Matrix (Fin K) (Fin N) ℂ × Matrix (Fin (min K N)) (Fin 0) ℂ,
          Real.logb 2 ((1 + ((snr / (0 : ℕ) : ℝ) : ℂ) •
            (p.2ᴴ * svdReducedDiag γ p.1ᴴ * p.2)).det.re) = 0 := fun p ↦ by simp
      simp_rw [dualSvdReducedCapacity_def, h0]; simp [svdReducedCapacity_zero_snr]
    · have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hsnr_eq : (snr * (K : ℝ) / (M : ℝ)) / (K : ℝ) = snr / (M : ℝ) := by
        field_simp [hK_ne, hM_ne]
      let e₁ := conjTransposeMeasEquiv K N
      let e₂ := conjTransposeMeasEquiv (min K N) M
      let mp₁ := measurePreserving_conjTranspose K N
      let mp₂ := measurePreserving_conjTranspose (min K N) M
      rw [dualSvdReducedCapacity_def, svdReducedCapacity_def]
      conv_rhs => rw [← (mp₁.prod mp₂).integral_comp (e₁.prodCongr e₂).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      have he : (e₁.prodCongr e₂) p = (p.1ᴴ, p.2ᴴ) := rfl
      change Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2ᴴ * svdReducedDiag γ p.1ᴴ * p.2)).det.re) =
        Real.logb 2 ((1 + (((snr * (K : ℝ) / (M : ℝ)) / (K : ℝ) : ℝ) : ℂ) •
          (((e₁.prodCongr e₂) p).2 * svdReducedDiag γ ((e₁.prodCongr e₂) p).1 *
            ((e₁.prodCongr e₂) p).2ᴴ)).det.re)
      rw [he, hsnr_eq]
      let D := svdReducedDiag γ p.1ᴴ
      let S := svdSqrtDiag γ p.1ᴴ
      have hSS : S * S = D := svdSqrtDiag_mul_self hγ p.1ᴴ
      have hdet : (1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (p.2ᴴ * D * p.2)).det =
          (1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (p.2ᴴ * D * p.2ᴴᴴ)).det := by
        have h1 : p.2ᴴ * D * p.2 = (p.2ᴴ * S) * (S * p.2) := by
          rw [← hSS]; simp only [Matrix.mul_assoc]
        have h2 : p.2ᴴ * D * p.2ᴴᴴ = (p.2ᴴ * S) * (S * p.2) := by
          rw [Matrix.conjTranspose_conjTranspose, ← hSS]; simp only [Matrix.mul_assoc]
        rw [h1, h2]
      rw [hdet]

private lemma pos_measure_normSq_entry_gt_one (r s : ℕ) :
    0 < (unitComplexMatrixMeasure (r + 1) (s + 1))
      {X : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ | 1 < Complex.normSq (X 0 0)} := by
  let ev : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ → ℝ := fun X ↦ Real.sqrt 2 * (X 0 0).re
  have hev_meas : Measurable ev :=
    (measurable_const_mul _).comp (Complex.continuous_re.measurable.comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply 0)))
  have hsub : ev ⁻¹' Set.Ioi 2 ⊆ {X | 1 < Complex.normSq (X 0 0)} := by
    intro X hX; simp only [Set.mem_preimage, Set.mem_Ioi, ev] at hX
    have h1 : 4 < (Real.sqrt 2 * (X 0 0).re) ^ 2 := by nlinarith
    have h2 : (Real.sqrt 2 * (X 0 0).re) ^ 2 = 2 * (X 0 0).re ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1
    have h3 : (X 0 0).re ^ 2 ≤ Complex.normSq (X 0 0) := by rw [Complex.normSq_apply]; nlinarith
    calc (1 : ℝ) < 2 := by norm_num
      _ < (X 0 0).re ^ 2 := by linarith
      _ ≤ Complex.normSq (X 0 0) := h3
  have hsc : Measurable (fun X : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ ↦
      ((Real.sqrt 2)⁻¹ : ℂ) • X) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmp1 : MeasurePreserving (fun X : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ ↦ X 0)
      (Measure.pi fun _ : Fin (r + 1) ↦ stdComplexVecMeasure (s + 1))
      (stdComplexVecMeasure (s + 1)) :=
    MeasureTheory.measurePreserving_eval
      (fun _ : Fin (r + 1) ↦ stdComplexVecMeasure (s + 1)) 0
  have hmp2 : MeasurePreserving (fun v : Fin (s + 1) → ℂ ↦ v 0)
      (stdComplexVecMeasure (s + 1)) stdComplexGaussian := by
    rw [stdComplexVecMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin (s + 1) ↦ stdComplexGaussian) 0
  have hmp₀ : MeasurePreserving (fun X : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ ↦ X 0 0)
      (stdComplexMatrixMeasure (r + 1) (s + 1)) stdComplexGaussian := by
    rw [stdComplexMatrixMeasure_def]; exact hmp2.comp hmp1
  have hpair : Measurable (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [h]; fun_prop
  have hlaw : (unitComplexMatrixMeasure (r + 1) (s + 1)).map ev = gaussianReal 0 1 := by
    rw [unitComplexMatrixMeasure_def, Measure.map_map hev_meas hsc]
    have hcomp : ev ∘ (fun X : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ ↦
        ((Real.sqrt 2)⁻¹ : ℂ) • X) =
        (fun z : ℂ ↦ z.re) ∘ (fun X : Matrix (Fin (r + 1)) (Fin (s + 1)) ℂ ↦ X 0 0) := by
      ext X
      simp only [ev, Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
    rw [hcomp, ← Measure.map_map Complex.continuous_re.measurable hmp₀.measurable, hmp₀.map_eq,
      stdComplexGaussian_def, Measure.map_map Complex.continuous_re.measurable hpair]
    have : Complex.re ∘ (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = Prod.fst := rfl
    rw [this, MeasureTheory.measurePreserving_fst.map_eq]
  have hg_pos : 0 < (gaussianReal 0 1) (Set.Ioi 2) := by
    rw [pos_iff_ne_zero]; intro h0
    have hvol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
    simp [Real.volume_Ioi] at hvol
  calc 0 < (gaussianReal 0 1) (Set.Ioi 2) := hg_pos
    _ = ((unitComplexMatrixMeasure (r + 1) (s + 1)).map ev) (Set.Ioi 2) := by rw [hlaw]
    _ = (unitComplexMatrixMeasure (r + 1) (s + 1)) (ev ⁻¹' Set.Ioi 2) :=
        Measure.map_apply hev_meas measurableSet_Ioi
    _ ≤ _ := measure_mono hsub

private def gAniso (c : ℝ)
    (p : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 1) (Fin (min 1 2)) ℂ) : ℝ :=
  Real.logb 2 (((1 : Matrix (Fin 1) (Fin 1) ℂ) + ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ) •
    (p.2 * svdReducedDiag (fun _ ↦ c) p.1 * p.2ᴴ)).det.re)

private lemma svdReducedCapacity_quarter_lt_one :
    svdReducedCapacity (K := 1) (N := 2) (M := 1) 1 (![1 / 4] : Fin 1 → ℝ) <
      svdReducedCapacity (K := 1) (N := 2) (M := 1) 1 (![1] : Fin 1 → ℝ) := by
  let μ := (unitComplexMatrixMeasure 2 1).prod (unitComplexMatrixMeasure 1 (min 1 2))
  let idx0 : Fin (min 1 2) := ⟨0, by decide⟩
  have hg_eval : ∀ (c : ℝ) (p : Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 1) (Fin (min 1 2)) ℂ),
      gAniso c p = Real.logb 2 (1 + c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
        Complex.normSq (p.2 0 idx0)) := fun c p ↦ by
    have hw : wishartIncreasingEigenvalues p.1 idx0 =
        Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0) := by
      rw [wishartIncreasingEigenvalues_def, dite_eq_right (by omega : ¬ (2 ≤ 1))]
      let B := p.1ᴴ * p.1
      have hB : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self p.1
      obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card (Fin 1)) ≃ Fin 1,
          ∀ k, hB.eigenvalues (e k) = hB.eigenvalues₀ k :=
        ⟨Fintype.equivOfCardEq (Fintype.card_fin _), hB.eigenvalues_apply_equivOfCardEq⟩
      have htr := congrArg Complex.re (hB.trace_pow_eq_sum_eigenvalues_pow 1)
      rw [pow_one] at htr
      have h0 : e ⟨1 - 1 - idx0.val, by rw [Fintype.card_fin]; omega⟩ = 0 := Subsingleton.elim _ _
      rw [← he ⟨1 - 1 - idx0.val, by rw [Fintype.card_fin]; omega⟩, h0]
      have htr' : hB.eigenvalues 0 = (B.trace).re := by
        simpa [Complex.ofReal_sum] using htr.symm
      rw [htr']
      simp [B, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.normSq_apply]
    have hdet : (((1 : Matrix (Fin 1) (Fin 1) ℂ) + ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ) •
        (p.2 * svdReducedDiag (fun _ ↦ c) p.1 * p.2ᴴ)).det.re) =
        1 + c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
          Complex.normSq (p.2 0 idx0) := by
      rw [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.mul_apply]
      have hsum_k : (∑ k : Fin (min 1 2),
          (p.2 * svdReducedDiag (fun _ ↦ c) p.1) 0 k * p.2ᴴ k 0) =
          (p.2 * svdReducedDiag (fun _ ↦ c) p.1) 0 idx0 * p.2ᴴ idx0 0 := by
        refine Finset.sum_eq_single idx0 (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        exact absurd (Fin.ext (by dsimp [idx0]; omega)) hk
      have hsum_l : (p.2 * svdReducedDiag (fun _ ↦ c) p.1) 0 idx0 =
          p.2 0 idx0 * ((c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        refine (Finset.sum_eq_single idx0 (fun k _ hk ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
        · exact absurd (Fin.ext (by dsimp [idx0]; omega)) hk
        · rw [svdReducedDiag_def, Matrix.diagonal_apply_eq, hw, Complex.ofReal_mul]
      rw [hsum_k, hsum_l]
      simp only [Matrix.conjTranspose_apply, smul_eq_mul, Nat.cast_one, div_one,
        Complex.ofReal_one, one_mul]
      have hmul :
          p.2 0 idx0 * ((c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) : ℝ) : ℂ) *
            star (p.2 0 idx0) =
          ((c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
            Complex.normSq (p.2 0 idx0) : ℝ) : ℂ) := by
        calc p.2 0 idx0 * ((c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) : ℝ) : ℂ) *
              star (p.2 0 idx0)
            = ((c * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) : ℝ) : ℂ) *
                (p.2 0 idx0 * star (p.2 0 idx0)) := by ring
          _ = _ := by rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul]
      rw [hmul, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    rw [gAniso, hdet]
  have hint1 : Integrable (gAniso (1 / 4)) μ :=
    integrable_svdReducedCapacity (K := 1) (N := 2) (M := 1) zero_le_one fun _ ↦ by norm_num
  have hint2 : Integrable (gAniso 1) μ :=
    integrable_svdReducedCapacity (K := 1) (N := 2) (M := 1) zero_le_one fun _ ↦ zero_le_one
  let E₁ : Set (Matrix (Fin 2) (Fin 1) ℂ) := {X | 1 < Complex.normSq (X 0 0)}
  let E₂ : Set (Matrix (Fin 1) (Fin (min 1 2)) ℂ) := {Y | 1 < Complex.normSq (Y 0 idx0)}
  let E : Set (Matrix (Fin 2) (Fin 1) ℂ × Matrix (Fin 1) (Fin (min 1 2)) ℂ) := E₁ ×ˢ E₂
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const (Complex.continuous_normSq.measurable.comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply 0)))).prod
      (measurableSet_lt measurable_const (Complex.continuous_normSq.measurable.comp
        ((measurable_pi_apply idx0).comp (measurable_pi_apply 0))))
  have hE_pos : 0 < μ E := by
    rw [Measure.prod_prod]
    have hpos2 : 0 < (unitComplexMatrixMeasure 1 (min 1 2)) E₂ := by
      change 0 < (unitComplexMatrixMeasure 1 1) {Y | 1 < Complex.normSq (Y 0 0)}
      exact pos_measure_normSq_entry_gt_one 0 0
    exact ENNReal.mul_pos (pos_measure_normSq_entry_gt_one 1 0).ne' hpos2.ne'
  have hdiff_nn : ∀ p, 0 ≤ gAniso 1 p - gAniso (1 / 4) p := fun p ↦ by
    rw [hg_eval (1 / 4) p, hg_eval 1 p, sub_nonneg]
    have ha : 0 ≤ (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
        Complex.normSq (p.2 0 idx0) :=
      mul_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hlow : ∀ p ∈ E, Real.logb 2 (8 / 5) ≤ gAniso 1 p - gAniso (1 / 4) p := by
    intro p ⟨hp1, hp2⟩; rw [hg_eval (1 / 4) p, hg_eval 1 p]
    have ha : 1 < (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
        Complex.normSq (p.2 0 idx0) := by
      have hp1' : 1 < Complex.normSq (p.1 0 0) := hp1
      have hp2' : 1 < Complex.normSq (p.2 0 idx0) := hp2
      nlinarith [Complex.normSq_nonneg (p.1 0 0), Complex.normSq_nonneg (p.1 1 0),
        Complex.normSq_nonneg (p.2 0 idx0)]
    set a := (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) * Complex.normSq (p.2 0 idx0)
    have hdiv : Real.logb 2 (1 + 1 * a) - Real.logb 2 (1 + (1 / 4) * a) =
        Real.logb 2 ((1 + 1 * a) / (1 + (1 / 4) * a)) := by
      simp only [Real.logb, ← sub_div, ← Real.log_div (by linarith : (0 : ℝ) < 1 + 1 * a).ne'
        (by linarith : (0 : ℝ) < 1 + (1 / 4) * a).ne']
    have hrw1 : 1 + 1 * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
        Complex.normSq (p.2 0 idx0) = 1 + 1 * a := by dsimp [a]; ring
    have hrw2 : 1 + (1 / 4) * (Complex.normSq (p.1 0 0) + Complex.normSq (p.1 1 0)) *
        Complex.normSq (p.2 0 idx0) = 1 + (1 / 4) * a := by dsimp [a]; ring
    rw [hrw1, hrw2, hdiv]
    refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  have hint_ge : Real.logb 2 (8 / 5) * μ.real E ≤ ∫ p in E, (gAniso 1 p - gAniso (1 / 4) p) ∂μ := by
    calc Real.logb 2 (8 / 5) * μ.real E
        = ∫ _ in E, Real.logb 2 (8 / 5) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in E, (gAniso 1 p - gAniso (1 / 4) p) ∂μ := setIntegral_mono_on
          (integrableOn_const (hs := measure_ne_top μ E))
          (hint2.sub hint1).integrableOn hE_meas hlow
  have hdiff_pos : 0 < ∫ p, (gAniso 1 p - gAniso (1 / 4) p) ∂μ :=
    lt_of_lt_of_le (mul_pos (Real.logb_pos (by norm_num) (by norm_num))
      (ENNReal.toReal_pos hE_pos.ne' (measure_ne_top μ E)))
      (hint_ge.trans (setIntegral_le_integral (hint2.sub hint1) (Eventually.of_forall hdiff_nn)))
  rw [integral_sub hint2 hint1] at hdiff_pos
  have hvec1 : (![1 / 4] : Fin (min 1 2) → ℝ) = fun _ ↦ (1 / 4 : ℝ) := by
    funext i; fin_cases i; rfl
  have hvec2 : (![1] : Fin (min 1 2) → ℝ) = fun _ ↦ (1 : ℝ) := by
    funext i; fin_cases i; rfl
  rw [svdReducedCapacity_def, svdReducedCapacity_def, hvec1, hvec2]
  exact sub_pos.mp hdiff_pos

/-- Counterexample refuting general equality between `ergodicCapacity` and `svdReducedCapacity`
for anisotropic passive IRS reflections at `(K, N, M) = (1, 2, 1)`: swapping
`Θ = practicalRBM 0 1 0 ![0, π / 2]` (amplitudes `1 / 2, 1 ∈ [0, 1]`, squared gains `1 / 4, 1`)
and `Θ' = practicalRBM 0 1 0 ![π / 2, 0]` leaves `ergodicCapacity` invariant while strictly
changing `svdReducedCapacity` between `![1 / 4]` and `![1]`. -/
theorem ergodicCapacity_ne_svdReducedCapacity_anisotropic :
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := practicalRBM 0 1 0 ![0, Real.pi / 2]
    let Θ' : Matrix (Fin 2) (Fin 2) ℂ := practicalRBM 0 1 0 ![Real.pi / 2, 0]
    ergodicCapacity (K := 1) (N := 2) (M := 1) 1 1 1 1 1 Θ 1 =
      ergodicCapacity (K := 1) (N := 2) (M := 1) 1 1 1 1 1 Θ' 1 ∧
    svdReducedCapacity (K := 1) (N := 2) (M := 1) 1 (![1 / 4] : Fin 1 → ℝ) <
      svdReducedCapacity (K := 1) (N := 2) (M := 1) 1 (![1] : Fin 1 → ℝ) ∧
    (ergodicCapacity (K := 1) (N := 2) (M := 1) 1 1 1 1 1 Θ 1 ≠
        svdReducedCapacity (K := 1) (N := 2) (M := 1) 1 (![1 / 4] : Fin 1 → ℝ) ∨
      ergodicCapacity (K := 1) (N := 2) (M := 1) 1 1 1 1 1 Θ' 1 ≠
        svdReducedCapacity (K := 1) (N := 2) (M := 1) 1 (![1] : Fin 1 → ℝ)) := by
  dsimp only
  let Θ : Matrix (Fin 2) (Fin 2) ℂ := practicalRBM 0 1 0 ![0, Real.pi / 2]
  let Θ' : Matrix (Fin 2) (Fin 2) ℂ := practicalRBM 0 1 0 ![Real.pi / 2, 0]
  have h1 : ergodicCapacity (K := 1) (N := 2) (M := 1) 1 1 1 1 1 Θ 1 =
      ergodicCapacity (K := 1) (N := 2) (M := 1) 1 1 1 1 1 Θ' 1 := by
    let S := permMatrixC (Equiv.swap (0 : Fin 2) 1)
    have hS_sm : Sᴴ * S = 1 := permMatrixC_conjTranspose_mul _
    have hS_ms : S * Sᴴ = 1 := mul_eq_one_comm.mpr hS_sm
    have hS_Θ : S * Θ' * Sᴴ = Θ := by
      dsimp only [S, Θ, Θ']
      rw [practicalRBM_def, practicalRBM_def, reflectingBeamformingMatrix_def,
        reflectingBeamformingMatrix_def, permMatrixC_mul_diagonal_mul_conjTranspose]
      congr 1; funext i; fin_cases i <;> rfl
    let e₁ := unitaryMulEquiv (p := 2) (q := 1) Sᴴ 1
      (by simpa using hS_ms) (by simpa using hS_sm) (by simp) (by simp)
    let e₂ := unitaryMulEquiv (p := 1) (q := 2) 1 S
      (by simp) (by simp) hS_sm hS_ms
    have hmp := (measurePreserving_unitaryMulEquiv (p := 2) (q := 1) Sᴴ 1
      (by simpa using hS_ms) (by simpa using hS_sm) (by simp) (by simp)).prod
      (measurePreserving_unitaryMulEquiv (p := 1) (q := 2) 1 S
        (by simp) (by simp) hS_sm hS_ms)
    rw [ergodicCapacity_def, ergodicCapacity_def]
    conv_rhs => rw [← hmp.integral_comp (e₁.prodCongr e₂).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have he : (e₁.prodCongr e₂) p = (Sᴴ * p.1, p.2 * S) := by
      dsimp only [e₁, e₂, unitaryMulEquiv, MeasurableEquiv.prodCongr, Equiv.prodCongr]
      ext <;> simp [Matrix.mul_one, Matrix.one_mul]
    have hcas : cascadedChannel (kroneckerChannel 1 1 p.1) Θ (kroneckerChannel 1 1 p.2) =
        cascadedChannel (kroneckerChannel 1 1 (Sᴴ * p.1)) Θ' (kroneckerChannel 1 1 (p.2 * S)) := by
      simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one,
        Matrix.one_mul, ← hS_Θ, Matrix.mul_assoc]
    change instCapacity 1 (kroneckerChannel 1 1 p.1) Θ (kroneckerChannel 1 1 p.2) 1 =
      instCapacity 1 (kroneckerChannel 1 1 ((e₁.prodCongr e₂) p).1) Θ'
        (kroneckerChannel 1 1 ((e₁.prodCongr e₂) p).2) 1
    rw [he]; dsimp only; rw [instCapacity_def, instCapacity_def, hcas]
  have h2 := svdReducedCapacity_quarter_lt_one
  refine ⟨h1, h2, ?_⟩
  by_contra hcon; push Not at hcon; linarith [h1, h2, hcon.1, hcon.2]

end ReciprocityAndCounterexample

end Papers.arxiv_2112_02311
