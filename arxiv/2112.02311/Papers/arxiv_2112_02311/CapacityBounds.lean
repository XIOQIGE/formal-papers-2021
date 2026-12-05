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
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2112_02311.SVDReducedCapacity
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartSpectral
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Isotropic SVD Equivalence and Parameter Monotonicity Bounds

Formalization (under standard Lean axioms) of the exact equivalence between ergodic capacity and
primal/dual SVD-reduced capacity in the isotropic regime, together with parameter monotonicity
and ideal unit-amplitude upper-bound inequalities for IRS-assisted MIMO systems.

## Main declarations

* `Papers.arxiv_2112_02311.ergodicCapacity_eq_svdReducedCapacity_of_isotropic`,
  `Papers.arxiv_2112_02311.ergodicCapacity_eq_dualSvdReducedCapacity_of_isotropic`: exact
  equality of `ergodicCapacity` with `svdReducedCapacity` and `dualSvdReducedCapacity` in the
  primal and dual isotropic regimes.
* `Papers.arxiv_2112_02311.ergodicCapacity_mono_snr`,
  `Papers.arxiv_2112_02311.ergodicCapacity_mono_of_conjTranspose_mul_le`,
  `Papers.arxiv_2112_02311.ergodicCapacity_mono_kappa`,
  `Papers.arxiv_2112_02311.ergodicCapacity_anti_xi`,
  `Papers.arxiv_2112_02311.ergodicCapacity_le_ideal`: monotonicity of `ergodicCapacity` in SNR
  and `κ_min`, antitonicity in `ξ`, and ideal unit-amplitude upper bound.
* `Papers.arxiv_2112_02311.svdReducedCapacity_mono_gains`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_mono_kappa`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_anti_xi`,
  `Papers.arxiv_2112_02311.svdReducedCapacity_le_ideal`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_mono_gains`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_mono_kappa`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_anti_xi`,
  `Papers.arxiv_2112_02311.dualSvdReducedCapacity_le_ideal`: monotonicity and ideal upper
  bounds for primal and dual SVD-reduced capacities.

## Source correspondence

Formalizes `CapacityIRS.tex` (`arXiv:2112.02311v1`),
Section III.A eqs. (9)--(14) and Section IV capacity monotonicity properties.

## Formalization Notes

* **Isotropic condition for SVD reductions (`CapacityIRS.tex`, Section III.A, eqs. (9)--(14))**:
  Eqs. (9)--(11) hold exactly when `R₂ = I_K`, `T₁ = I_M`, `Q = I_M`, and
  `CFC.sqrt T₂ * Θ * R₁ * Θᴴ * CFC.sqrt T₂ = γ₀ • 1`
  (`ergodicCapacity_eq_svdReducedCapacity_of_isotropic`). Analogously, eqs. (12)--(14) require
  both `R₂ = I_K` and isotropic dual gains
  `CFC.sqrt R₁ * Θᴴ * T₂ * Θ * CFC.sqrt R₁ = γ₀ • 1`
  (`ergodicCapacity_eq_dualSvdReducedCapacity_of_isotropic`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2112_02311

/-! ### Private matrix, measurability, and spectral helpers -/

section PrivateHelpers

private lemma cfc_sqrt_one {N : ℕ} : CFC.sqrt (1 : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  CFC.sqrt_unique (mul_one _) zero_le_one

private lemma cfc_sqrt_herm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq

private def frobSq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

private lemma frobSq_nonneg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma frobSq_conjTranspose {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    frobSq Aᴴ = frobSq A := by
  simp only [frobSq, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  rw [Finset.sum_comm]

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

private lemma integrable_logb_det_mul_diag_mul_conjTranspose {K N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (L : Matrix (Fin K) (Fin K) ℂ) {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Integrable (fun Y : Matrix (Fin K) (Fin N) ℂ ↦
      Real.logb 2 ((1 + (c : ℂ) • ((L * Y) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
        (L * Y)ᴴ)).det.re)) (unitComplexMatrixMeasure K N) := by
  let S := Matrix.diagonal fun i : Fin N ↦ ((Real.sqrt (d i) : ℝ) : ℂ)
  have hS_psd : S.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simp [Real.sqrt_nonneg]
  have hSS : S * S = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  have hmeas : Measurable (fun Y : Matrix (Fin K) (Fin N) ℂ ↦
      Real.logb 2 ((1 + (c : ℂ) • ((L * Y) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
        (L * Y)ᴴ)).det.re)) :=
    measurable_logb_det_one_add_smul c (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_mul measurable_const measurable_id)
        measurable_const)
      (measurable_matrix_conjTranspose (measurable_matrix_mul measurable_const measurable_id)))
  have hpsd_diag : (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by exact_mod_cast hd i
  refine ((integrable_frobSq_unitComplexMatrixMeasure K N).const_mul
    ((c / Real.log 2) * (frobSq L * frobSq S))).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun Y ↦ ?_)
  rw [Real.norm_of_nonneg (logb_re_det_one_add_smul_nonneg
    (hpsd_diag.mul_mul_conjTranspose_same _) hc)]
  have hW : (L * Y) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (L * Y)ᴴ =
      (L * Y * S) * (L * Y * S)ᴴ := by
    calc (L * Y) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (L * Y)ᴴ
        = (L * Y) * (S * Sᴴ) * (L * Y)ᴴ := by rw [hS_psd.isHermitian.eq, hSS]
      _ = (L * Y * S) * (L * Y * S)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hW]; refine (logb_re_det_one_add_smul_mul_conjTranspose_le hc _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hc (Real.log_pos (by norm_num)).le)
  calc frobSq (L * Y * S) ≤ frobSq (L * Y) * frobSq S := frobSq_mul _ S
    _ ≤ (frobSq L * frobSq Y) * frobSq S :=
        mul_le_mul_of_nonneg_right (frobSq_mul L Y) (frobSq_nonneg S)
    _ = frobSq L * frobSq S * frobSq Y := by ring

private lemma integrable_logb_det_prod_bound {K N M Q : ℕ} {c C₀ : ℝ} (hc : 0 ≤ c)
    {B : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin Q) ℂ → Matrix (Fin K) (Fin M) ℂ}
    (hB_meas : Measurable B)
    (hB_bound : ∀ p, frobSq (B p) ≤ C₀ * (frobSq p.1 * frobSq p.2)) :
    Integrable (fun p ↦ Real.logb 2 ((1 + (c : ℂ) • (B p * (B p)ᴴ)).det.re))
      ((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K Q)) := by
  have hmeas := measurable_logb_det_one_add_smul c
    (measurable_matrix_mul hB_meas (measurable_matrix_conjTranspose hB_meas))
  refine (((integrable_frobSq_unitComplexMatrixMeasure N M).mul_prod
      (integrable_frobSq_unitComplexMatrixMeasure K Q)).const_mul
      ((c / Real.log 2) * C₀)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg
    (logb_re_det_one_add_smul_nonneg (Matrix.posSemidef_self_mul_conjTranspose _) hc)]
  refine (logb_re_det_one_add_smul_mul_conjTranspose_le hc (B p)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB_bound p) (div_nonneg hc (Real.log_pos (by norm_num)).le)

private lemma integrable_instCapacity {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) (T₂ : Matrix (Fin N) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    Integrable
      (fun p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ ↦
        instCapacity snr (kroneckerChannel R₁ T₁ p.1) Θ (kroneckerChannel R₂ T₂ p.2) Q)
      ((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K N)) := by
  let W : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ → Matrix (Fin K) (Fin M) ℂ :=
    fun p ↦ CFC.sqrt R₂ * p.2 * (CFC.sqrt T₂ * Θ * CFC.sqrt R₁) * p.1 *
      (CFC.sqrt T₁ * CFC.sqrt Q)
  have hW_meas : Measurable W :=
    measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_mul measurable_const measurable_snd)
      measurable_const) measurable_fst) measurable_const
  have hWW : ∀ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin N) ℂ,
      instCapacity snr (kroneckerChannel R₁ T₁ p.1) Θ (kroneckerChannel R₂ T₂ p.2) Q =
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (W p * (W p)ᴴ)).det.re) := fun p ↦ by
    have hmat : cascadedChannel (kroneckerChannel R₁ T₁ p.1) Θ (kroneckerChannel R₂ T₂ p.2) * Q *
        (cascadedChannel (kroneckerChannel R₁ T₁ p.1) Θ (kroneckerChannel R₂ T₂ p.2))ᴴ =
        W p * (W p)ᴴ := by
      simp only [W, cascadedChannel_def, kroneckerChannel_def, Matrix.conjTranspose_mul,
        cfc_sqrt_herm]
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
      simp only [Matrix.mul_assoc]
    rw [instCapacity_def, hmat]
  simp_rw [hWW]
  refine integrable_logb_det_prod_bound
    (C₀ := frobSq (CFC.sqrt R₂) * frobSq (CFC.sqrt T₂ * Θ * CFC.sqrt R₁) *
      frobSq (CFC.sqrt T₁ * CFC.sqrt Q))
    (div_nonneg hsnr (Nat.cast_nonneg M)) hW_meas fun p ↦ ?_
  have h1 := frobSq_mul (CFC.sqrt R₂ * p.2 * (CFC.sqrt T₂ * Θ * CFC.sqrt R₁) * p.1)
    (CFC.sqrt T₁ * CFC.sqrt Q)
  have h2 := frobSq_mul (CFC.sqrt R₂ * p.2 * (CFC.sqrt T₂ * Θ * CFC.sqrt R₁)) p.1
  have h3 := frobSq_mul (CFC.sqrt R₂ * p.2) (CFC.sqrt T₂ * Θ * CFC.sqrt R₁)
  have h4 := frobSq_mul (CFC.sqrt R₂) p.2
  have hnn := fun {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) ↦ frobSq_nonneg X
  calc frobSq (W p)
      ≤ frobSq (CFC.sqrt R₂ * p.2 * (CFC.sqrt T₂ * Θ * CFC.sqrt R₁) * p.1) *
          frobSq (CFC.sqrt T₁ * CFC.sqrt Q) := h1
    _ ≤ (frobSq (CFC.sqrt R₂ * p.2 * (CFC.sqrt T₂ * Θ * CFC.sqrt R₁)) * frobSq p.1) *
          frobSq (CFC.sqrt T₁ * CFC.sqrt Q) := mul_le_mul_of_nonneg_right h2 (hnn _)
    _ ≤ ((frobSq (CFC.sqrt R₂ * p.2) * frobSq (CFC.sqrt T₂ * Θ * CFC.sqrt R₁)) * frobSq p.1) *
          frobSq (CFC.sqrt T₁ * CFC.sqrt Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (hnn _)) (hnn _)
    _ ≤ (((frobSq (CFC.sqrt R₂) * frobSq p.2) * frobSq (CFC.sqrt T₂ * Θ * CFC.sqrt R₁)) *
          frobSq p.1) * frobSq (CFC.sqrt T₁ * CFC.sqrt Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h4 (hnn _)) (hnn _)) (hnn _)
    _ = (frobSq (CFC.sqrt R₂) * frobSq (CFC.sqrt T₂ * Θ * CFC.sqrt R₁) *
          frobSq (CFC.sqrt T₁ * CFC.sqrt Q)) * (frobSq p.1 * frobSq p.2) := by ring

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

private lemma continuous_eigenvalues₀_comp {N M n : ℕ}
    {f : Matrix (Fin N) (Fin M) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : Continuous f) (hh : ∀ X, (f X).IsHermitian) :
    Continuous fun X ↦ (hh X).eigenvalues₀ :=
  (Matrix.continuous_eigenvalues₀ (n := Fin n) (𝕜 := ℂ)).comp (hf.subtype_mk hh)

/-- Continuity of the increasing Wishart singular-value squares `wishartIncreasingEigenvalues`. -/
theorem continuous_wishartIncreasingEigenvalues {N M : ℕ} :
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

private def svdSqrtDiag' {N M : ℕ} (γ : Fin (min M N) → ℝ) (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin (min M N)) (Fin (min M N)) ℂ :=
  Matrix.diagonal fun i ↦ ((Real.sqrt (γ i * wishartIncreasingEigenvalues X₁ i) : ℝ) : ℂ)

/-- Integrability of the `svdReducedCapacity` integrand for `0 ≤ snr` and `0 ≤ γ i`. -/
theorem integrable_svdReducedCapacity {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {γ : Fin (min M N) → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    Integrable
      (fun p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ ↦
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2 * svdReducedDiag γ p.1 * p.2ᴴ)).det.re))
      ((unitComplexMatrixMeasure N M).prod (unitComplexMatrixMeasure K (min M N))) := by
  have hS_meas : Measurable (svdSqrtDiag' γ : Matrix (Fin N) (Fin M) ℂ →
      Matrix (Fin (min M N)) (Fin (min M N)) ℂ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun X₁ ↦ svdSqrtDiag' γ X₁ i j
    simp only [svdSqrtDiag', Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
        (measurable_const.mul ((continuous_apply _).measurable.comp
          continuous_wishartIncreasingEigenvalues.measurable)))
    · exact measurable_const
  have hS_herm : ∀ X₁, (svdSqrtDiag' γ X₁)ᴴ = svdSqrtDiag' γ X₁ := fun X₁ ↦
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simp [Real.sqrt_nonneg]).isHermitian.eq
  have hdiag : ∀ X₁, svdSqrtDiag' γ X₁ * svdSqrtDiag' γ X₁ = svdReducedDiag γ X₁ := fun X₁ ↦ by
    rw [svdSqrtDiag', svdReducedDiag_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt
      (mul_nonneg (hγ i) (wishartIncreasingEigenvalues_nonneg X₁ i))]
  have hmat : ∀ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
      p.2 * svdReducedDiag γ p.1 * p.2ᴴ =
        (p.2 * svdSqrtDiag' γ p.1) * (p.2 * svdSqrtDiag' γ p.1)ᴴ :=
    fun p ↦ by
      rw [← hdiag p.1, Matrix.conjTranspose_mul, hS_herm]
      simp only [Matrix.mul_assoc]
  have hSS : ∀ p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ,
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (p.2 * svdReducedDiag γ p.1 * p.2ᴴ)).det.re) =
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
        ((p.2 * svdSqrtDiag' γ p.1) * (p.2 * svdSqrtDiag' γ p.1)ᴴ)).det.re) :=
    fun p ↦ by rw [hmat p]
  simp_rw [hSS]
  let B := fun p : Matrix (Fin N) (Fin M) ℂ × Matrix (Fin K) (Fin (min M N)) ℂ ↦
    p.2 * svdSqrtDiag' γ p.1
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
  have hfrobS : frobSq (svdSqrtDiag' γ p.1) ≤ (∑ i : Fin (min M N), γ i) * frobSq p.1 := by
    have h1 : frobSq (svdSqrtDiag' γ p.1) =
        ∑ i : Fin (min M N), γ i * wishartIncreasingEigenvalues p.1 i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [svdSqrtDiag', Complex.normSq_ofReal, Real.mul_self_sqrt
          (mul_nonneg (hγ i) (wishartIncreasingEigenvalues_nonneg p.1 i))]
      · intro j _ hj; simp [svdSqrtDiag', hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (wishartIncreasingEigenvalues_le_frobSq p.1 i) (hγ i)
  calc frobSq (p.2 * svdSqrtDiag' γ p.1)
      ≤ frobSq p.2 * frobSq (svdSqrtDiag' γ p.1) := frobSq_mul _ _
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

private lemma eigenvalues₀_mul_conjTranspose_of_le {p q : ℕ} (hpq : p ≤ q)
    (A : Matrix (Fin p) (Fin q) ℂ) :
    let hAAH := Matrix.isHermitian_mul_conjTranspose_self A
    let hAHA := Matrix.isHermitian_conjTranspose_mul_self A
    (∀ i : Fin p,
      hAHA.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hpq⟩ =
        hAAH.eigenvalues₀ ⟨i.val, by rw [Fintype.card_fin]; exact i.isLt⟩) ∧
    (∀ j : Fin (Fintype.card (Fin q)), p ≤ j.val → hAHA.eigenvalues₀ j = 0) := by
  dsimp only
  let hAAH := Matrix.isHermitian_mul_conjTranspose_self A
  let hAHA := Matrix.isHermitian_conjTranspose_mul_self A
  have hcp : (Aᴴ * A).charpoly = Polynomial.X ^ (q - p) * (A * Aᴴ).charpoly := by
    simpa [Fintype.card_fin] using Matrix.charpoly_mul_comm_of_le Aᴴ A
      (by simp [hpq] : Fintype.card (Fin p) ≤ Fintype.card (Fin q))
  have hmult := hAHA.map_eigenvalues_of_charpoly_eq_X_pow_mul hAAH hcp
  have hm_eq : ∀ {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ} (hB : B.IsHermitian),
      Finset.univ.val.map hB.eigenvalues = Multiset.ofList (List.ofFn hB.eigenvalues₀) := by
    intro r B hB
    obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card (Fin r)) ≃ Fin r,
        ∀ k, hB.eigenvalues (e k) = hB.eigenvalues₀ k :=
      ⟨Fintype.equivOfCardEq (Fintype.card_fin _), hB.eigenvalues_apply_equivOfCardEq⟩
    have h1 : (Finset.univ : Finset (Fin r)).val =
        (Finset.univ : Finset (Fin (Fintype.card (Fin r)))).val.map e := by
      simp
    rw [h1, Multiset.map_map, show hB.eigenvalues ∘ e = hB.eigenvalues₀ from funext he,
      Fin.univ_val_map]
  rw [hm_eq hAHA, hm_eq hAAH, add_comm, ← Multiset.coe_replicate, Multiset.coe_add,
    Multiset.coe_eq_coe] at hmult
  have hlist_eq : List.ofFn hAHA.eigenvalues₀ =
      List.ofFn hAAH.eigenvalues₀ ++ List.replicate (q - p) 0 := by
    refine hmult.eq_of_pairwise (le := (· ≥ ·))
      (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hAHA.eigenvalues₀_antitone hij.le) ?_
    rw [List.pairwise_append]
    refine ⟨List.pairwise_ofFn.mpr fun _ _ hij ↦ hAAH.eigenvalues₀_antitone hij.le,
      List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb ↦ ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    rw [List.eq_of_mem_replicate hb]
    exact (Matrix.posSemidef_self_mul_conjTranspose A).eigenvalues₀_nonneg k
  constructor
  · intro i
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist_eq
    have hi_q : i.val < (List.ofFn hAHA.eigenvalues₀).length := by
      simp [lt_of_lt_of_le i.isLt hpq]
    have hi_p : i.val < (List.ofFn hAAH.eigenvalues₀).length := by simp [i.isLt]
    rw [List.getElem?_eq_getElem hi_q, List.getElem?_append_left hi_p,
      List.getElem?_eq_getElem hi_p] at hget
    simp only [List.getElem_ofFn, Option.some.injEq] at hget
    exact hget
  · intro j hj
    have hget := congrArg (fun l : List ℝ ↦ l[j.val]?) hlist_eq
    have hj_q : j.val < (List.ofFn hAHA.eigenvalues₀).length := by
      rw [List.length_ofFn]; exact j.isLt
    have hj_p : (List.ofFn hAAH.eigenvalues₀).length ≤ j.val := by
      rw [List.length_ofFn, Fintype.card_fin p]; exact hj
    have hj_rep : j.val - (List.ofFn hAAH.eigenvalues₀).length < q - p := by
      rw [List.length_ofFn, Fintype.card_fin p]
      have hjq : j.val < q := Eq.mp (congrArg (j.val < ·) (Fintype.card_fin q)) j.isLt
      omega
    rw [List.getElem?_eq_getElem hj_q, List.getElem?_append_right hj_p,
      List.getElem?_replicate] at hget
    split_ifs at hget
    simp only [List.getElem_ofFn, Option.some.injEq] at hget
    exact hget

private lemma eigenvalues₀_mul_conjTranspose_mono_of_conjTranspose_mul_le {N M : ℕ}
    {A B : Matrix (Fin N) (Fin M) ℂ} (hAB : Aᴴ * A ≤ Bᴴ * B)
    (j : Fin (Fintype.card (Fin N))) :
    (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀ j ≤
      (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀ j := by
  have hjN : j.val < N := by simpa [Fintype.card_fin] using j.isLt
  by_cases hNM : N ≤ M
  · rw [← (eigenvalues₀_mul_conjTranspose_of_le hNM A).1 ⟨j.val, hjN⟩,
      ← (eigenvalues₀_mul_conjTranspose_of_le hNM B).1 ⟨j.val, hjN⟩]
    exact eigenvalues₀_mono_of_le (Matrix.isHermitian_conjTranspose_mul_self A)
      (Matrix.isHermitian_conjTranspose_mul_self B) hAB _
  · push Not at hNM
    have hcardM : Fintype.card (Fin M) = M := Fintype.card_fin M
    by_cases hjM : j.val < M
    · have h1 : (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀ j =
          (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀
            ⟨j.val, hcardM.symm ▸ hjM⟩ := by
        simpa using (eigenvalues₀_mul_conjTranspose_of_le hNM.le Aᴴ).1 ⟨j.val, hjM⟩
      have h2 : (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀ j =
          (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀
            ⟨j.val, hcardM.symm ▸ hjM⟩ := by
        simpa using (eigenvalues₀_mul_conjTranspose_of_le hNM.le Bᴴ).1 ⟨j.val, hjM⟩
      rw [h1, h2]
      exact eigenvalues₀_mono_of_le (Matrix.isHermitian_conjTranspose_mul_self A)
        (Matrix.isHermitian_conjTranspose_mul_self B) hAB _
    · have h1 : (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues₀ j = 0 := by
        simpa using (eigenvalues₀_mul_conjTranspose_of_le hNM.le Aᴴ).2 j (by omega)
      have h2 : (Matrix.isHermitian_mul_conjTranspose_self B).eigenvalues₀ j = 0 := by
        simpa using (eigenvalues₀_mul_conjTranspose_of_le hNM.le Bᴴ).2 j (by omega)
      rw [h1, h2]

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

private lemma spectral_increasing_diag {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      W = U * Matrix.diagonal (fun i : Fin N ↦
        ((hW.eigenvalues₀ ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)) * Uᴴ := by
  obtain ⟨e_N, he_N⟩ : ∃ e : Fin (Fintype.card (Fin N)) ≃ Fin N,
      ∀ k, hW.eigenvalues (e k) = hW.eigenvalues₀ k :=
    ⟨Fintype.equivOfCardEq (Fintype.card_fin _), hW.eigenvalues_apply_equivOfCardEq⟩
  let rev_N : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    ⟨fun i ↦ ⟨N - 1 - i.val,
        Eq.mp (congrArg (N - 1 - i.val < ·) (Fintype.card_fin N).symm) (by omega)⟩,
     fun j ↦ ⟨N - 1 - j.val, by
        have hj : j.val < N := Eq.mp (congrArg (j.val < ·) (Fintype.card_fin N)) j.isLt
        omega⟩,
     fun i ↦ Fin.ext (by dsimp; omega),
     fun j ↦ Fin.ext (by
        have hj : j.val < N := Eq.mp (congrArg (j.val < ·) (Fintype.card_fin N)) j.isLt
        dsimp; omega)⟩
  let σ : Equiv.Perm (Fin N) := rev_N.trans e_N
  let U₀ : Matrix (Fin N) (Fin N) ℂ := hW.eigenvectorUnitary
  let P := permMatrixC σ
  have hU₀_sm : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hW.eigenvectorUnitary.2
  have hU₀_ms : U₀ * U₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hW.eigenvectorUnitary.2
  have hP_sm : Pᴴ * P = 1 := permMatrixC_conjTranspose_mul σ
  have hP_ms : P * Pᴴ = 1 := mul_eq_one_comm.mpr hP_sm
  let D_inc : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i : Fin N ↦
    ((hW.eigenvalues₀ ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)
  refine ⟨U₀ * Pᴴ, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc P * U₀ᴴ * (U₀ * Pᴴ) = P * (U₀ᴴ * U₀) * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU₀_sm, Matrix.mul_one, hP_ms]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc U₀ * Pᴴ * (P * U₀ᴴ) = U₀ * (Pᴴ * P) * U₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP_sm, Matrix.mul_one, hU₀_ms]
  · have hspec := hW.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    have hdiag : P * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) * Pᴴ = D_inc := by
      rw [permMatrixC_mul_diagonal_mul_conjTranspose σ]
      congr 1; funext i
      change ((hW.eigenvalues (e_N (rev_N i)) : ℝ) : ℂ) = _
      rw [he_N]; rfl
    calc W = U₀ * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) * U₀ᴴ := hspec
      _ = U₀ * ((Pᴴ * P) * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
            (Pᴴ * P)) * U₀ᴴ := by rw [hP_sm, Matrix.one_mul, Matrix.mul_one]
      _ = (U₀ * Pᴴ) * (P * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) * Pᴴ) *
            (U₀ * Pᴴ)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = (U₀ * Pᴴ) * D_inc * (U₀ * Pᴴ)ᴴ := by rw [hdiag]

private lemma map_submatrix_unitComplexMatrixMeasure {p₁ p₂ n₁ n₂ : ℕ}
    (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂) :
    (unitComplexMatrixMeasure p₂ n₂).map
        (fun X : Matrix (Fin p₂) (Fin n₂) ℂ ↦ X.submatrix (Fin.castLE hp) (Fin.castLE hn)) =
      unitComplexMatrixMeasure p₁ n₁ := by
  let proj : Matrix (Fin p₂) (Fin n₂) ℂ → Matrix (Fin p₁) (Fin n₁) ℂ :=
    fun X ↦ X.submatrix (Fin.castLE hp) (Fin.castLE hn)
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Fin.castLE hn j)).comp (measurable_pi_apply (Fin.castLE hp i))
  have hsc₁ : Measurable (fun X : Matrix (Fin p₂) (Fin n₂) ℂ ↦
      ((Real.sqrt 2)⁻¹ : ℂ) • X) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hsc₂ : Measurable (fun Y : Matrix (Fin p₁) (Fin n₁) ℂ ↦
      ((Real.sqrt 2)⁻¹ : ℂ) • Y) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hcomm : proj ∘ (fun X : Matrix (Fin p₂) (Fin n₂) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) =
      (fun Y : Matrix (Fin p₁) (Fin n₁) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • Y) ∘ proj := by
    ext X i j; rfl
  rw [unitComplexMatrixMeasure_def, unitComplexMatrixMeasure_def,
    Measure.map_map hproj hsc₁, hcomm, ← Measure.map_map hsc₂ hproj,
    ProbabilityTheory.map_submatrix_stdComplexMatrixMeasure hp hn]

private lemma mul_diag_pad_mul_conjTranspose {K N M : ℕ} (hMN : M ≤ N)
    (Y : Matrix (Fin K) (Fin N) ℂ) (d : Fin M → ℂ) :
    Y * Matrix.diagonal (fun j : Fin N ↦ if h : j.val < M then d ⟨j.val, h⟩ else 0) * Yᴴ =
      (Y.submatrix (Fin.castLE le_rfl) (Fin.castLE hMN)) * Matrix.diagonal d *
        (Y.submatrix (Fin.castLE le_rfl) (Fin.castLE hMN))ᴴ := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Fin.castLE_refl]
  have h1 : ∀ x : Fin N,
      (∑ x₁ : Fin N, Y r x₁ *
        (if x₁ = x then if h : x₁.val < M then d ⟨x₁.val, h⟩ else 0 else 0)) * star (Y s x) =
      if h : x.val < M then Y r x * d ⟨x.val, h⟩ * star (Y s x) else 0 := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∀ x : Fin M,
      (∑ x₁ : Fin M, Y r (Fin.castLE hMN x₁) * (if x₁ = x then d x₁ else 0)) *
        star (Y s (Fin.castLE hMN x)) =
      Y r (Fin.castLE hMN x) * d x * star (Y s (Fin.castLE hMN x)) := fun x ↦ by
    rw [Finset.sum_eq_single x]; · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, h2]
  let Yf : Fin K → Fin N → ℂ := Y
  change (∑ x : Fin N, if h : x.val < M then Yf r x * d ⟨x.val, h⟩ * star (Yf s x) else 0) =
    ∑ x : Fin M, Yf r (Fin.castLE hMN x) * d x * star (Yf s (Fin.castLE hMN x))
  symm
  calc ∑ x : Fin M, Yf r (Fin.castLE hMN x) * d x * star (Yf s (Fin.castLE hMN x))
      = ∑ x : Fin M, if h : (Fin.castLE hMN x).val < M then
          Yf r (Fin.castLE hMN x) * d ⟨(Fin.castLE hMN x).val, h⟩ *
            star (Yf s (Fin.castLE hMN x)) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dite_eq_left (by simp)]; rfl
    _ = ∑ y ∈ Finset.univ.image (Fin.castLE hMN),
          if h : y.val < M then Yf r y * d ⟨y.val, h⟩ * star (Yf s y) else 0 := by
        rw [Finset.sum_image]
        intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)
    _ = ∑ y : Fin N, if h : y.val < M then Yf r y * d ⟨y.val, h⟩ * star (Yf s y) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
        have hge : ¬ y.val < M := fun hlt ↦ hy (Finset.mem_image.mpr
          ⟨⟨y.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [dite_eq_right hge]

private lemma integral_logb_det_diag_cast {K q₁ q₂ : ℕ} (hq : q₁ = q₂) (c : ℝ)
    (d₁ : Fin q₁ → ℂ) (d₂ : Fin q₂ → ℂ)
    (hd : ∀ i : Fin q₁, d₁ i = d₂ (Fin.cast hq i)) :
    (∫ Y : Matrix (Fin K) (Fin q₁) ℂ,
      Real.logb 2 ((1 + (c : ℂ) • (Y * Matrix.diagonal d₁ * Yᴴ)).det.re)
      ∂(unitComplexMatrixMeasure K q₁)) =
    ∫ Z : Matrix (Fin K) (Fin q₂) ℂ,
      Real.logb 2 ((1 + (c : ℂ) • (Z * Matrix.diagonal d₂ * Zᴴ)).det.re)
      ∂(unitComplexMatrixMeasure K q₂) := by
  subst hq
  congr 1; funext Y; congr 3
  have hd_eq : d₁ = d₂ := funext fun i ↦ hd i
  rw [hd_eq]

private lemma eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B)
    (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  subst hAB; rfl

private lemma isotropic_svd_inner_integral_lt {K N M : ℕ} (hNM : M < N) (snr γ₀ : ℝ)
    (X₁ : Matrix (Fin N) (Fin M) ℂ) :
    let hW₁_herm : (X₁ * X₁ᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self X₁
    let d_inc : Fin N → ℂ := fun i ↦
      ((γ₀ * hW₁_herm.eigenvalues₀ ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)
    (∫ Y : Matrix (Fin K) (Fin N) ℂ,
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (Y * Matrix.diagonal d_inc * Yᴴ)).det.re)
      ∂(unitComplexMatrixMeasure K N)) =
      ∫ Y : Matrix (Fin K) (Fin (min M N)) ℂ,
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (Y * Matrix.diagonal (fun i ↦
            ((γ₀ * wishartIncreasingEigenvalues X₁ i : ℝ) : ℂ)) * Yᴴ)).det.re)
        ∂(unitComplexMatrixMeasure K (min M N)) := by
  dsimp only
  have hW₁_herm : (X₁ * X₁ᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self X₁
  let d_inc : Fin N → ℂ := fun i ↦
    ((γ₀ * hW₁_herm.eigenvalues₀ ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)
  have hmin : min M N = M := Nat.min_eq_left hNM.le
  have heig := eigenvalues₀_mul_conjTranspose_of_le hNM.le X₁ᴴ
  have heig1 : ∀ k : Fin (Fintype.card (Fin N)),
      (Matrix.isHermitian_conjTranspose_mul_self X₁ᴴ).eigenvalues₀ k = hW₁_herm.eigenvalues₀ k :=
    eigenvalues₀_congr _ _ (by rw [Matrix.conjTranspose_conjTranspose])
  have heig2 : ∀ k : Fin (Fintype.card (Fin M)),
      (Matrix.isHermitian_mul_conjTranspose_self X₁ᴴ).eigenvalues₀ k =
        (Matrix.isHermitian_conjTranspose_mul_self X₁).eigenvalues₀ k :=
    eigenvalues₀_congr _ _ (by rw [Matrix.conjTranspose_conjTranspose])
  let shift : Equiv.Perm (Fin N) :=
    { toFun := fun j ↦ if h : j.val < M then ⟨(N - M) + j.val, by omega⟩
        else ⟨j.val - M, by omega⟩
      invFun := fun k ↦ if h : k.val < N - M then ⟨k.val + M, by omega⟩
        else ⟨k.val - (N - M), by omega⟩
      left_inv := fun j ↦ by
        dsimp only
        by_cases hj : j.val < M
        · rw [dite_eq_left hj, dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right hj, dite_eq_left (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
      right_inv := fun k ↦ by
        dsimp only
        by_cases hk : k.val < N - M
        · rw [dite_eq_left hk, dite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right hk, dite_eq_left (by dsimp; omega)]; exact Fin.ext (by dsimp; omega) }
  let Ps := permMatrixC shift
  have hPs_sm : Psᴴ * Ps = 1 := permMatrixC_conjTranspose_mul shift
  have hPs_ms : Ps * Psᴴ = 1 := mul_eq_one_comm.mpr hPs_sm
  let d_sub : Fin M → ℂ := fun i ↦
    ((γ₀ * (Matrix.isHermitian_conjTranspose_mul_self X₁).eigenvalues₀
      ⟨M - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)
  let d_pad : Fin N → ℂ := fun j ↦ if h : j.val < M then d_sub ⟨j.val, h⟩ else 0
  have hPs_conj : Ps * Matrix.diagonal d_inc * Psᴴ = Matrix.diagonal d_pad := by
    rw [permMatrixC_mul_diagonal_mul_conjTranspose shift]
    congr 1; funext j
    simp only [Function.comp_apply, d_inc, d_pad, d_sub, shift, Equiv.coe_fn_mk]
    split_ifs with hj
    · have hidx : (⟨N - 1 - ((N - M) + j.val), by rw [Fintype.card_fin]; omega⟩ :
          Fin (Fintype.card (Fin N))) = ⟨M - 1 - j.val, by rw [Fintype.card_fin]; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, ← heig1, heig.1 ⟨M - 1 - j.val, by omega⟩, heig2]
    · rw [← heig1, heig.2 ⟨N - 1 - (j.val - M), by rw [Fintype.card_fin]; omega⟩
        (by dsimp; omega)]
      simp
  let ePs := unitaryMulEquiv (p := K) 1 Ps (by simp) (by simp) hPs_sm hPs_ms
  rw [integral_logb_det_diag_cast (K := K) hmin (snr / (M : ℝ))
    (fun i ↦ ((γ₀ * wishartIncreasingEigenvalues X₁ i : ℝ) : ℂ)) d_sub fun i ↦ by
      simp only [wishartIncreasingEigenvalues_def, dite_eq_right (not_le.mpr hNM), d_sub,
        Fin.val_cast]]
  conv_lhs =>
    rw [← (measurePreserving_unitaryMulEquiv (p := K) 1 Ps (by simp) (by simp)
      hPs_sm hPs_ms).integral_comp ePs.measurableEmbedding]
  let proj : Matrix (Fin K) (Fin N) ℂ → Matrix (Fin K) (Fin M) ℂ :=
    fun Y ↦ Y.submatrix (Fin.castLE le_rfl) (Fin.castLE hNM.le)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Fin.castLE hNM.le j)).comp (measurable_pi_apply (Fin.castLE le_rfl i))
  have hg_meas : Measurable (fun Z : Matrix (Fin K) (Fin M) ℂ ↦
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
        (Z * Matrix.diagonal d_sub * Zᴴ)).det.re)) :=
    measurable_logb_det_one_add_smul (snr / (M : ℝ)) (measurable_matrix_mul
      (measurable_matrix_mul measurable_id measurable_const)
      (measurable_matrix_conjTranspose measurable_id))
  conv_rhs =>
    rw [← map_submatrix_unitComplexMatrixMeasure (p₁ := K) (p₂ := K) le_rfl hNM.le,
      integral_map hproj_meas.aemeasurable hg_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  have hmul : ePs Y * Matrix.diagonal d_inc * (ePs Y)ᴴ =
      proj Y * Matrix.diagonal d_sub * (proj Y)ᴴ := by
    have hePs_eq : ePs Y = Y * Ps := by
      change (1 : Matrix (Fin K) (Fin K) ℂ) * Y * Ps = Y * Ps; simp only [Matrix.one_mul]
    have h1 : ePs Y * Matrix.diagonal d_inc * (ePs Y)ᴴ = Y * Matrix.diagonal d_pad * Yᴴ := by
      rw [← hPs_conj, hePs_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, mul_diag_pad_mul_conjTranspose hNM.le Y d_sub]
  dsimp only [proj] at hmul ⊢
  rw [hmul]

private lemma isotropic_svd_inner_integral_zero {K N M : ℕ} (snr : ℝ)
    {R₁ : Matrix (Fin N) (Fin N) ℂ} (hR₁ : R₁.PosSemidef)
    (T₂ Θ : Matrix (Fin N) (Fin N) ℂ) (X₁ : Matrix (Fin N) (Fin M) ℂ)
    (hiso0 : CFC.sqrt T₂ * Θ * R₁ * Θᴴ * CFC.sqrt T₂ = 0) :
    (∫ X₂ : Matrix (Fin K) (Fin N) ℂ,
      instCapacity snr (kroneckerChannel R₁ 1 X₁) Θ (kroneckerChannel 1 T₂ X₂) 1
      ∂(unitComplexMatrixMeasure K N)) =
    ∫ X₂ : Matrix (Fin K) (Fin (min M N)) ℂ,
      Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
        (X₂ * svdReducedDiag (fun _ ↦ 0) X₁ * X₂ᴴ)).det.re)
      ∂(unitComplexMatrixMeasure K (min M N)) := by
  let Kmat : Matrix (Fin N) (Fin N) ℂ := CFC.sqrt T₂ * Θ * CFC.sqrt R₁
  have hKK : Kmat * Kmatᴴ = 0 := by
    calc Kmat * Kmatᴴ
        = CFC.sqrt T₂ * Θ * (CFC.sqrt R₁ * CFC.sqrt R₁) * Θᴴ * CFC.sqrt T₂ := by
            simp only [Kmat, Matrix.conjTranspose_mul, cfc_sqrt_herm, Matrix.mul_assoc]
      _ = 0 := by rw [CFC.sqrt_mul_sqrt_self R₁ hR₁.nonneg, hiso0]
  have hK0 : Kmat = 0 := by
    have hf0 : frobSq Kmat = 0 := by rw [← trace_re_mul_conjTranspose_eq_frobSq Kmat, hKK]; simp
    ext i j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hf0 i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).mp h0 j (Finset.mem_univ j))
  have h1 : ∀ X₂ : Matrix (Fin K) (Fin N) ℂ,
      instCapacity snr (kroneckerChannel R₁ 1 X₁) Θ (kroneckerChannel 1 T₂ X₂) 1 = 0 := fun X₂ ↦ by
    have hcas : cascadedChannel (kroneckerChannel R₁ 1 X₁) Θ (kroneckerChannel 1 T₂ X₂) = 0 := by
      simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one,
        Matrix.one_mul]
      calc X₂ * CFC.sqrt T₂ * Θ * (CFC.sqrt R₁ * X₁)
          = X₂ * Kmat * X₁ := by simp only [Kmat, Matrix.mul_assoc]
        _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
    simp [instCapacity_def, hcas]
  have h2 : ∀ X₂ : Matrix (Fin K) (Fin (min M N)) ℂ,
      Real.logb 2 (((1 : Matrix (Fin K) (Fin K) ℂ) + ((snr / (M : ℝ) : ℝ) : ℂ) •
        (X₂ * svdReducedDiag (fun _ ↦ 0) X₁ * X₂ᴴ)).det.re) = 0 := fun X₂ ↦ by
    have hd0 : svdReducedDiag (fun _ ↦ 0) X₁ = 0 := by ext i j; simp [svdReducedDiag_def]
    rw [hd0]; simp
  simp_rw [h1, h2]; simp

end PrivateHelpers

/-! ### Isotropic equivalence for primal and dual SVD-reduced capacity -/

section IsotropicEquivalence

/-- Exact equality between `ergodicCapacity` and `svdReducedCapacity` in the isotropic or
single-IRS-element regime (`0 ≤ snr`, `R₂ = 1`, `T₁ = 1`, `Q = 1`, and
`CFC.sqrt T₂ * Θ * R₁ * Θᴴ * CFC.sqrt T₂ = γ₀ • 1`). -/
theorem ergodicCapacity_eq_svdReducedCapacity_of_isotropic (K N M : ℕ) {snr : ℝ} (hsnr : 0 ≤ snr)
    (γ₀ : ℝ) {R₁ : Matrix (Fin N) (Fin N) ℂ} (hR₁ : R₁.PosSemidef)
    (T₂ : Matrix (Fin N) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hiso : CFC.sqrt T₂ * Θ * R₁ * Θᴴ * CFC.sqrt T₂ = (γ₀ : ℂ) • 1) :
    ergodicCapacity (K := K) (M := M) snr R₁ 1 1 T₂ Θ 1 =
      svdReducedCapacity (K := K) (N := N) (M := M) snr (fun _ ↦ γ₀) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hmin : min M 0 = 0 := Nat.min_zero M
    have h1 : ∀ p : Matrix (Fin 0) (Fin M) ℂ × Matrix (Fin K) (Fin 0) ℂ,
        instCapacity snr (kroneckerChannel R₁ 1 p.1) Θ (kroneckerChannel 1 T₂ p.2) 1 = 0 :=
      fun p ↦ by
        have hc0 : cascadedChannel (kroneckerChannel R₁ 1 p.1) Θ
            (kroneckerChannel 1 T₂ p.2) = 0 := by
          ext i j; simp [cascadedChannel_def, Matrix.mul_apply]
        simp [instCapacity_def, hc0]
    have h2 : ∀ p : Matrix (Fin 0) (Fin M) ℂ × Matrix (Fin K) (Fin (min M 0)) ℂ,
        Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) •
          (p.2 * svdReducedDiag (fun _ ↦ γ₀) p.1 * p.2ᴴ)).det.re) = 0 := fun p ↦ by
      have hm0 : p.2 * svdReducedDiag (fun _ ↦ γ₀) p.1 * p.2ᴴ = 0 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (Fin.cast hmin k)
      simp [hm0]
    rw [ergodicCapacity_def, svdReducedCapacity_def]
    simp_rw [h1, h2]; simp
  · have hγ₀ : 0 ≤ γ₀ := by
      have hpsd : (CFC.sqrt T₂ * Θ * R₁ * Θᴴ * CFC.sqrt T₂).PosSemidef := by
        have hrew : CFC.sqrt T₂ * Θ * R₁ * Θᴴ * CFC.sqrt T₂ =
            (CFC.sqrt T₂ * Θ) * R₁ * (CFC.sqrt T₂ * Θ)ᴴ := by
          rw [Matrix.conjTranspose_mul, cfc_sqrt_herm]; simp only [Matrix.mul_assoc]
        rw [hrew]; exact hR₁.mul_mul_conjTranspose_same (CFC.sqrt T₂ * Θ)
      rw [hiso] at hpsd; simpa using hpsd.diag_nonneg (i := ⟨0, hN⟩)
    conv_lhs =>
      rw [ergodicCapacity_def,
        integral_prod _ (integrable_instCapacity hsnr R₁ 1 1 T₂ Θ Matrix.PosSemidef.one)]
    conv_rhs =>
      rw [svdReducedCapacity_def,
        integral_prod _ (integrable_svdReducedCapacity hsnr fun _ ↦ hγ₀)]
    refine integral_congr_ae (Eventually.of_forall fun X₁ ↦ ?_)
    rcases hγ₀.eq_or_lt with rfl | hγ₀_pos
    · exact isotropic_svd_inner_integral_zero snr hR₁ T₂ Θ X₁ (by simpa using hiso)
    · have hW₁_herm : (X₁ * X₁ᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self X₁
      obtain ⟨U₁, hU₁_sm, hU₁_ms, hW₁_spec⟩ := spectral_increasing_diag hW₁_herm
      let A : Matrix (Fin N) (Fin N) ℂ := CFC.sqrt T₂ * Θ * CFC.sqrt R₁ * U₁
      have hAA : A * Aᴴ = (γ₀ : ℂ) • 1 := by
        calc A * Aᴴ
            = CFC.sqrt T₂ * Θ * CFC.sqrt R₁ * (U₁ * U₁ᴴ) * CFC.sqrt R₁ * Θᴴ * (CFC.sqrt T₂)ᴴ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
                cfc_sqrt_herm]; simp only [A, Matrix.mul_assoc]
          _ = CFC.sqrt T₂ * Θ * (CFC.sqrt R₁ * CFC.sqrt R₁) * Θᴴ * CFC.sqrt T₂ := by
              rw [hU₁_ms, Matrix.mul_one, cfc_sqrt_herm]; simp only [Matrix.mul_assoc]
          _ = (γ₀ : ℂ) • 1 := by rw [CFC.sqrt_mul_sqrt_self R₁ hR₁.nonneg, hiso]
      let V : Matrix (Fin N) (Fin N) ℂ := ((Real.sqrt γ₀)⁻¹ : ℂ) • A
      have hV_ms : V * Vᴴ = 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAA, smul_smul]
        have hsc : ((Real.sqrt γ₀)⁻¹ : ℂ) * star ((Real.sqrt γ₀)⁻¹ : ℂ) * (γ₀ : ℂ) = 1 := by
          rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hγ₀_pos.le,
            inv_mul_cancel₀ hγ₀_pos.ne', Complex.ofReal_one]
        rw [hsc, one_smul]
      have hV_sm : Vᴴ * V = 1 := mul_eq_one_comm.mp hV_ms
      let d_inc : Fin N → ℂ := fun i ↦
        ((γ₀ * hW₁_herm.eigenvalues₀ ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)
      have hA_conj : A * Matrix.diagonal (fun i : Fin N ↦
          ((hW₁_herm.eigenvalues₀ ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)) * Aᴴ =
          V * Matrix.diagonal d_inc * Vᴴ := by
        have hA_eq : A = (Real.sqrt γ₀ : ℂ) • V := by
          simp only [V, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hγ₀_pos).ne', Complex.ofReal_one, one_smul]
        simp only [hA_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hsq : star (Real.sqrt γ₀ : ℂ) * (Real.sqrt γ₀ : ℂ) = (γ₀ : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt hγ₀_pos.le]
        rw [hsq]
        ext i j
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, d_inc,
          smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
      let eV := unitaryMulEquiv (p := K) 1 V (by simp) (by simp) hV_sm hV_ms
      have hstep1 : (∫ X₂ : Matrix (Fin K) (Fin N) ℂ,
          instCapacity snr (kroneckerChannel R₁ 1 X₁) Θ (kroneckerChannel 1 T₂ X₂) 1
          ∂(unitComplexMatrixMeasure K N)) =
          ∫ Y : Matrix (Fin K) (Fin N) ℂ,
            Real.logb 2 ((1 + ((snr / (M : ℝ) : ℝ) : ℂ) • (Y * Matrix.diagonal d_inc * Yᴴ)).det.re)
            ∂(unitComplexMatrixMeasure K N) := by
        conv_rhs =>
          rw [← (measurePreserving_unitaryMulEquiv (p := K) 1 V (by simp) (by simp) hV_sm hV_ms)
            |>.integral_comp eV.measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun X₂ ↦ ?_)
        have hgram : cascadedChannel (kroneckerChannel R₁ 1 X₁) Θ (kroneckerChannel 1 T₂ X₂) *
            (1 : Matrix (Fin M) (Fin M) ℂ) *
            (cascadedChannel (kroneckerChannel R₁ 1 X₁) Θ (kroneckerChannel 1 T₂ X₂))ᴴ =
            eV X₂ * Matrix.diagonal d_inc * (eV X₂)ᴴ := by
          simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one,
            Matrix.one_mul]
          calc X₂ * CFC.sqrt T₂ * Θ * (CFC.sqrt R₁ * X₁) *
                (X₂ * CFC.sqrt T₂ * Θ * (CFC.sqrt R₁ * X₁))ᴴ
              = X₂ * CFC.sqrt T₂ * Θ * CFC.sqrt R₁ * (X₁ * X₁ᴴ) *
                  CFC.sqrt R₁ * Θᴴ * CFC.sqrt T₂ * X₂ᴴ := by
                simp only [Matrix.conjTranspose_mul, cfc_sqrt_herm, Matrix.mul_assoc]
            _ = X₂ * (A * (Matrix.diagonal fun i : Fin N ↦
                  ((hW₁_herm.eigenvalues₀
                    ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩ : ℝ) : ℂ)) * Aᴴ) * X₂ᴴ := by
                conv_lhs => rw [hW₁_spec]
                simp only [A, Matrix.conjTranspose_mul, cfc_sqrt_herm, Matrix.mul_assoc]
            _ = X₂ * (V * Matrix.diagonal d_inc * Vᴴ) * X₂ᴴ := by rw [hA_conj]
            _ = eV X₂ * Matrix.diagonal d_inc * (eV X₂)ᴴ := by
                have heV_eq : eV X₂ = X₂ * V := by
                  change (1 : Matrix (Fin K) (Fin K) ℂ) * X₂ * V = X₂ * V
                  simp only [Matrix.one_mul]
                rw [heV_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        dsimp only; rw [instCapacity_def, hgram]
      dsimp only
      rw [hstep1, svdReducedDiag_def]
      by_cases hNM : N ≤ M
      · have hmin : min M N = N := Nat.min_eq_right hNM
        refine integral_logb_det_diag_cast hmin.symm (snr / (M : ℝ)) d_inc
          (fun i ↦ ((γ₀ * wishartIncreasingEigenvalues X₁ i : ℝ) : ℂ)) fun i ↦ ?_
        simp [d_inc, wishartIncreasingEigenvalues_def, dite_eq_left hNM]
      · exact isotropic_svd_inner_integral_lt (not_le.mp hNM) snr γ₀ X₁

/-- Exact equality between `ergodicCapacity` and `dualSvdReducedCapacity` in the dual isotropic
regime (`0 ≤ snr`, `T₁ = 1`, `R₂ = 1`, `Q = 1`, and
`CFC.sqrt R₁ * Θᴴ * T₂ * Θ * CFC.sqrt R₁ = γ₀ • 1`). -/
theorem ergodicCapacity_eq_dualSvdReducedCapacity_of_isotropic (K N M : ℕ) {snr : ℝ}
    (hsnr : 0 ≤ snr) (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀) (R₁ : Matrix (Fin N) (Fin N) ℂ)
    {T₂ : Matrix (Fin N) (Fin N) ℂ} (hT₂ : T₂.PosSemidef) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (hiso : CFC.sqrt R₁ * Θᴴ * T₂ * Θ * CFC.sqrt R₁ = (γ₀ : ℂ) • 1) :
    ergodicCapacity (K := K) (M := M) snr R₁ 1 1 T₂ Θ 1 =
      dualSvdReducedCapacity (K := K) (N := N) (M := M) snr (fun _ ↦ γ₀) := by
  rw [ergodicCapacity_reciprocity_unit K N M snr R₁ T₂ Θ,
    ergodicCapacity_eq_svdReducedCapacity_of_isotropic M N K (by positivity) γ₀ hT₂ R₁ Θᴴ
      (by simpa [Matrix.conjTranspose_conjTranspose] using hiso),
    dualSvdReducedCapacity_eq_svdReducedCapacity K N M snr fun _ ↦ hγ₀]

end IsotropicEquivalence

/-! ### Monotonicity and ideal upper bounds for ergodic and SVD-reduced capacity -/

section MonotonicityAndBounds

/-- Ergodic capacity is monotone increasing in `snr ≥ 0` when `Q` is positive semidefinite. -/
theorem ergodicCapacity_mono_snr {K N M : ℕ} {snr₁ snr₂ : ℝ} (hsnr₁ : 0 ≤ snr₁)
    (hsnr : snr₁ ≤ snr₂) (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) (T₂ : Matrix (Fin N) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    ergodicCapacity snr₁ R₁ T₁ R₂ T₂ Θ Q ≤ ergodicCapacity snr₂ R₁ T₁ R₂ T₂ Θ Q := by
  rw [ergodicCapacity_def, ergodicCapacity_def]
  exact integral_mono (integrable_instCapacity hsnr₁ R₁ T₁ R₂ T₂ Θ hQ)
    (integrable_instCapacity (hsnr₁.trans hsnr) R₁ T₁ R₂ T₂ Θ hQ)
    fun _ ↦ instCapacity_mono_snr hsnr₁ hsnr _ Θ _ hQ

/-- When `T₂ = 1` and `Q` is PSD, `ergodicCapacity` is monotone in `Θᴴ * Θ`. -/
theorem ergodicCapacity_mono_of_conjTranspose_mul_le {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {Θ₁ Θ₂ : Matrix (Fin N) (Fin N) ℂ} (hΘ : Θ₁ᴴ * Θ₁ ≤ Θ₂ᴴ * Θ₂) :
    ergodicCapacity snr R₁ T₁ R₂ 1 Θ₁ Q ≤ ergodicCapacity snr R₁ T₁ R₂ 1 Θ₂ Q := by
  let c : ℝ := snr / (M : ℝ)
  have hc : 0 ≤ c := div_nonneg hsnr (Nat.cast_nonneg M)
  rw [ergodicCapacity_def, ergodicCapacity_def,
    integral_prod _ (integrable_instCapacity hsnr R₁ T₁ R₂ 1 Θ₁ hQ),
    integral_prod _ (integrable_instCapacity hsnr R₁ T₁ R₂ 1 Θ₂ hQ)]
  refine integral_mono
    (integrable_instCapacity hsnr R₁ T₁ R₂ 1 Θ₁ hQ).integral_prod_left
    (integrable_instCapacity hsnr R₁ T₁ R₂ 1 Θ₂ hQ).integral_prod_left fun X₁ ↦ ?_
  let B := kroneckerChannel R₁ T₁ X₁ * CFC.sqrt Q
  have hC_le : (Θ₁ * B)ᴴ * (Θ₁ * B) ≤ (Θ₂ * B)ᴴ * (Θ₂ * B) := by
    rw [Matrix.le_iff] at hΘ ⊢
    rw [show (Θ₂ * B)ᴴ * (Θ₂ * B) - (Θ₁ * B)ᴴ * (Θ₁ * B) =
        Bᴴ * (Θ₂ᴴ * Θ₂ - Θ₁ᴴ * Θ₁) * B by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]]
    exact hΘ.conjTranspose_mul_mul_same B
  obtain ⟨U₁, hU₁_sm, hU₁_ms, hC₁_spec⟩ :=
    spectral_increasing_diag (Matrix.isHermitian_mul_conjTranspose_self (Θ₁ * B))
  obtain ⟨U₂, hU₂_sm, hU₂_ms, hC₂_spec⟩ :=
    spectral_increasing_diag (Matrix.isHermitian_mul_conjTranspose_self (Θ₂ * B))
  let d : Matrix (Fin N) (Fin M) ℂ → Fin N → ℝ := fun C i ↦
    (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues₀
      ⟨N - 1 - i.val, by rw [Fintype.card_fin]; omega⟩
  have hd_nn : ∀ C i, 0 ≤ d C i := fun C i ↦
    (Matrix.posSemidef_self_mul_conjTranspose C).eigenvalues₀_nonneg _
  have hrew : ∀ (Θ : Matrix (Fin N) (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      (Θ * B) * (Θ * B)ᴴ = U * Matrix.diagonal (fun i ↦ (d (Θ * B) i : ℂ)) * Uᴴ →
      (∫ X₂ : Matrix (Fin K) (Fin N) ℂ,
        instCapacity snr (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ 1 X₂) Q
        ∂(unitComplexMatrixMeasure K N)) =
      ∫ Y : Matrix (Fin K) (Fin N) ℂ,
        Real.logb 2 ((1 + (c : ℂ) • ((CFC.sqrt R₂ * Y) *
          Matrix.diagonal (fun i ↦ (d (Θ * B) i : ℂ)) * (CFC.sqrt R₂ * Y)ᴴ)).det.re)
        ∂(unitComplexMatrixMeasure K N) := by
    intro Θ U hU_sm hU_ms hspec
    let eU := unitaryMulEquiv (p := K) 1 U (by simp) (by simp) hU_sm hU_ms
    conv_rhs =>
      rw [← (measurePreserving_unitaryMulEquiv (p := K) 1 U (by simp) (by simp) hU_sm hU_ms)
        |>.integral_comp eU.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun X₂ ↦ ?_)
    have hgram : cascadedChannel (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ 1 X₂) * Q *
        (cascadedChannel (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ 1 X₂))ᴴ =
        (CFC.sqrt R₂ * eU X₂) * Matrix.diagonal (fun i ↦ (d (Θ * B) i : ℂ)) *
          (CFC.sqrt R₂ * eU X₂)ᴴ := by
      have h1 : cascadedChannel (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ 1 X₂) * Q *
          (cascadedChannel (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ 1 X₂))ᴴ =
          (CFC.sqrt R₂ * X₂) * ((Θ * B) * (Θ * B)ᴴ) * (CFC.sqrt R₂ * X₂)ᴴ := by
        simp only [cascadedChannel_def, kroneckerChannel_def, cfc_sqrt_one, Matrix.mul_one, B,
          Matrix.conjTranspose_mul, cfc_sqrt_herm]
        conv_lhs => rw [← CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
        simp only [Matrix.mul_assoc]
      have heU_eq : eU X₂ = X₂ * U := by
        change (1 : Matrix (Fin K) (Fin K) ℂ) * X₂ * U = X₂ * U
        simp only [Matrix.one_mul]
      rw [h1, hspec, heU_eq]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change instCapacity snr (kroneckerChannel R₁ T₁ X₁) Θ (kroneckerChannel R₂ 1 X₂) Q = _
    rw [instCapacity_def, hgram]
  rw [hrew Θ₁ U₁ hU₁_sm hU₁_ms hC₁_spec, hrew Θ₂ U₂ hU₂_sm hU₂_ms hC₂_spec]
  refine integral_mono
    (integrable_logb_det_mul_diag_mul_conjTranspose hc (CFC.sqrt R₂) (hd_nn (Θ₁ * B)))
    (integrable_logb_det_mul_diag_mul_conjTranspose hc (CFC.sqrt R₂) (hd_nn (Θ₂ * B))) fun Y ↦ ?_
  have hD_le : Matrix.diagonal (fun i ↦ (d (Θ₁ * B) i : ℂ)) ≤
      Matrix.diagonal (fun i ↦ (d (Θ₂ * B) i : ℂ)) := by
    rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i; rw [← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr
      (eigenvalues₀_mul_conjTranspose_mono_of_conjTranspose_mul_le hC_le _)
  have hle : (CFC.sqrt R₂ * Y) * Matrix.diagonal (fun i ↦ (d (Θ₁ * B) i : ℂ)) *
        (CFC.sqrt R₂ * Y)ᴴ ≤
      (CFC.sqrt R₂ * Y) * Matrix.diagonal (fun i ↦ (d (Θ₂ * B) i : ℂ)) *
        (CFC.sqrt R₂ * Y)ᴴ := by
    rw [Matrix.le_iff] at hD_le ⊢
    rw [show (CFC.sqrt R₂ * Y) * Matrix.diagonal (fun i ↦ (d (Θ₂ * B) i : ℂ)) *
          (CFC.sqrt R₂ * Y)ᴴ -
        (CFC.sqrt R₂ * Y) * Matrix.diagonal (fun i ↦ (d (Θ₁ * B) i : ℂ)) *
          (CFC.sqrt R₂ * Y)ᴴ =
        (CFC.sqrt R₂ * Y) * (Matrix.diagonal (fun i ↦ (d (Θ₂ * B) i : ℂ)) -
          Matrix.diagonal (fun i ↦ (d (Θ₁ * B) i : ℂ))) * (CFC.sqrt R₂ * Y)ᴴ by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
    exact hD_le.mul_mul_conjTranspose_same _
  have hpsd₁ : (Matrix.diagonal (fun i ↦ (d (Θ₁ * B) i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by exact_mod_cast hd_nn (Θ₁ * B) i
  have hpsd₂ : (Matrix.diagonal (fun i ↦ (d (Θ₂ * B) i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by exact_mod_cast hd_nn (Θ₂ * B) i
  exact logb_det_one_add_smul_mono hc
    (hpsd₁.mul_mul_conjTranspose_same _) (hpsd₂.mul_mul_conjTranspose_same _) hle

/-- When `T₂ = 1` and `Q` is PSD, `ergodicCapacity` with `practicalRBM` is monotone
increasing in `κ_min` (`0 ≤ κ₁ ≤ κ₂`, `0 ≤ ξ`). -/
theorem ergodicCapacity_mono_kappa {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {κ₁ κ₂ ξ ϑ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    ergodicCapacity snr R₁ T₁ R₂ 1 (practicalRBM κ₁ ξ ϑ φ) Q ≤
      ergodicCapacity snr R₁ T₁ R₂ 1 (practicalRBM κ₂ ξ ϑ φ) Q :=
  ergodicCapacity_mono_of_conjTranspose_mul_le hsnr R₁ T₁ R₂ hQ
    (practicalRBM_conjTranspose_mul_mono_kappa hκ₁ hκ hξ φ)

/-- When `T₂ = 1` and `Q` is PSD, `ergodicCapacity` with `practicalRBM` is monotone
decreasing in `ξ` (`0 ≤ κ_min ≤ 1`, `0 ≤ ξ₁ ≤ ξ₂`). -/
theorem ergodicCapacity_anti_xi {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {κ_min ξ₁ ξ₂ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1)
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) (φ : Fin N → ℝ) :
    ergodicCapacity snr R₁ T₁ R₂ 1 (practicalRBM κ_min ξ₂ ϑ φ) Q ≤
      ergodicCapacity snr R₁ T₁ R₂ 1 (practicalRBM κ_min ξ₁ ϑ φ) Q :=
  ergodicCapacity_mono_of_conjTranspose_mul_le hsnr R₁ T₁ R₂ hQ
    (practicalRBM_conjTranspose_mul_anti_xi hκ₀ hκ₁ hξ₁ hξ φ)

/-- When `T₂ = 1` and `Q` is PSD, `ergodicCapacity` with `practicalRBM` is bounded above by
`ergodicCapacity` with the ideal unit-amplitude reflecting beamforming matrix. -/
theorem ergodicCapacity_le_ideal {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    (R₁ : Matrix (Fin N) (Fin N) ℂ) (T₁ : Matrix (Fin M) (Fin M) ℂ)
    (R₂ : Matrix (Fin K) (Fin K) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {κ_min ξ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    ergodicCapacity snr R₁ T₁ R₂ 1 (practicalRBM κ_min ξ ϑ φ) Q ≤
      ergodicCapacity snr R₁ T₁ R₂ 1 (reflectingBeamformingMatrix (fun _ ↦ 1) φ) Q := by
  refine ergodicCapacity_mono_of_conjTranspose_mul_le hsnr R₁ T₁ R₂ hQ ?_
  change (practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ ≤
    (reflectingBeamformingMatrix 1 φ)ᴴ * reflectingBeamformingMatrix 1 φ
  rw [reflectingBeamformingMatrix_unitary_of_one φ rfl]
  exact practicalRBM_conjTranspose_mul_le_one hκ₀ hκ₁ hξ φ

/-- `svdReducedCapacity` is monotone in the gain vector `γ` (`0 ≤ γ₁ i ≤ γ₂ i`) for `0 ≤ snr`. -/
theorem svdReducedCapacity_mono_gains {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {γ₁ γ₂ : Fin (min M N) → ℝ} (hγ₁ : ∀ i, 0 ≤ γ₁ i) (hγ : ∀ i, γ₁ i ≤ γ₂ i) :
    svdReducedCapacity (K := K) snr γ₁ ≤ svdReducedCapacity (K := K) snr γ₂ := by
  rw [svdReducedCapacity_def, svdReducedCapacity_def]
  refine integral_mono (integrable_svdReducedCapacity hsnr hγ₁)
    (integrable_svdReducedCapacity hsnr fun i ↦ (hγ₁ i).trans (hγ i)) fun p ↦ ?_
  have hd_le : svdReducedDiag γ₁ p.1 ≤ svdReducedDiag γ₂ p.1 := by
    rw [Matrix.le_iff, svdReducedDiag_def, svdReducedDiag_def, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i; rw [← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (hγ i) (wishartIncreasingEigenvalues_nonneg p.1 i))
  have hgram_le : p.2 * svdReducedDiag γ₁ p.1 * p.2ᴴ ≤ p.2 * svdReducedDiag γ₂ p.1 * p.2ᴴ := by
    rw [Matrix.le_iff] at hd_le ⊢
    rw [show p.2 * svdReducedDiag γ₂ p.1 * p.2ᴴ - p.2 * svdReducedDiag γ₁ p.1 * p.2ᴴ =
        p.2 * (svdReducedDiag γ₂ p.1 - svdReducedDiag γ₁ p.1) * p.2ᴴ by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
    exact hd_le.mul_mul_conjTranspose_same p.2
  have hpsd₁ : (svdReducedDiag γ₁ p.1).PosSemidef := by
    rw [svdReducedDiag_def, Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast mul_nonneg (hγ₁ i) (wishartIncreasingEigenvalues_nonneg p.1 i)
  have hpsd₂ : (svdReducedDiag γ₂ p.1).PosSemidef := by
    rw [svdReducedDiag_def, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast mul_nonneg ((hγ₁ i).trans (hγ i)) (wishartIncreasingEigenvalues_nonneg p.1 i)
  exact logb_det_one_add_smul_mono (div_nonneg hsnr (Nat.cast_nonneg M))
    (hpsd₁.mul_mul_conjTranspose_same p.2) (hpsd₂.mul_mul_conjTranspose_same p.2) hgram_le

/-- `svdReducedCapacity` with practical phase-shift gains `w i * α(φ i)²` (`w i ≥ 0`) is monotone
increasing in `κ_min` (`0 ≤ κ₁ ≤ κ₂`, `0 ≤ ξ`). -/
theorem svdReducedCapacity_mono_kappa {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {w : Fin (min M N) → ℝ} (hw : ∀ i, 0 ≤ w i)
    {κ₁ κ₂ ξ ϑ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hξ : 0 ≤ ξ) (φ : Fin (min M N) → ℝ) :
    svdReducedCapacity (K := K) snr (fun i ↦ w i * practicalAmplitude κ₁ ξ ϑ (φ i) ^ 2) ≤
      svdReducedCapacity (K := K) snr (fun i ↦ w i * practicalAmplitude κ₂ ξ ϑ (φ i) ^ 2) := by
  refine svdReducedCapacity_mono_gains hsnr (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) fun i ↦ ?_
  have h0 : 0 ≤ practicalAmplitude κ₁ ξ ϑ (φ i) := practicalAmplitude_nonneg hκ₁ hξ
  have hle : practicalAmplitude κ₁ ξ ϑ (φ i) ≤ practicalAmplitude κ₂ ξ ϑ (φ i) :=
    practicalAmplitude_mono_kappa hκ hξ
  exact mul_le_mul_of_nonneg_left (by nlinarith) (hw i)

/-- `svdReducedCapacity` with practical phase-shift gains `w i * α(φ i)²` (`w i ≥ 0`) is monotone
decreasing in `ξ` (`0 ≤ κ_min ≤ 1`, `0 ≤ ξ₁ ≤ ξ₂`). -/
theorem svdReducedCapacity_anti_xi {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {w : Fin (min M N) → ℝ} (hw : ∀ i, 0 ≤ w i)
    {κ_min ξ₁ ξ₂ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1)
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) (φ : Fin (min M N) → ℝ) :
    svdReducedCapacity (K := K) snr (fun i ↦ w i * practicalAmplitude κ_min ξ₂ ϑ (φ i) ^ 2) ≤
      svdReducedCapacity (K := K) snr (fun i ↦ w i * practicalAmplitude κ_min ξ₁ ϑ (φ i) ^ 2) := by
  refine svdReducedCapacity_mono_gains hsnr (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) fun i ↦ ?_
  have h0 : 0 ≤ practicalAmplitude κ_min ξ₂ ϑ (φ i) :=
    practicalAmplitude_nonneg hκ₀ (hξ₁.trans hξ)
  have hle : practicalAmplitude κ_min ξ₂ ϑ (φ i) ≤ practicalAmplitude κ_min ξ₁ ϑ (φ i) :=
    practicalAmplitude_anti_xi hκ₁ hξ₁ hξ
  exact mul_le_mul_of_nonneg_left (by nlinarith) (hw i)

/-- `svdReducedCapacity` with practical phase-shift gains `w i * α(φ i)²` (`w i ≥ 0`) is bounded
above by the ideal unit-amplitude capacity `svdReducedCapacity snr w`. -/
theorem svdReducedCapacity_le_ideal {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {w : Fin (min M N) → ℝ} (hw : ∀ i, 0 ≤ w i)
    {κ_min ξ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin (min M N) → ℝ) :
    svdReducedCapacity (K := K) snr (fun i ↦ w i * practicalAmplitude κ_min ξ ϑ (φ i) ^ 2) ≤
      svdReducedCapacity (K := K) snr w := by
  refine svdReducedCapacity_mono_gains hsnr (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) fun i ↦ ?_
  have hmem := practicalAmplitude_mem_unitInterval (ϑ := ϑ) (φ := φ i) hκ₀ hκ₁ hξ
  have hsq : practicalAmplitude κ_min ξ ϑ (φ i) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
  simpa using mul_le_mul_of_nonneg_left hsq (hw i)

/-- `dualSvdReducedCapacity` is monotone in the gain vector `γ` (`0 ≤ γ₁ i ≤ γ₂ i`)
for `0 ≤ snr`. -/
theorem dualSvdReducedCapacity_mono_gains {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {γ₁ γ₂ : Fin (min K N) → ℝ} (hγ₁ : ∀ i, 0 ≤ γ₁ i) (hγ : ∀ i, γ₁ i ≤ γ₂ i) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) snr γ₁ ≤
      dualSvdReducedCapacity (K := K) (N := N) (M := M) snr γ₂ := by
  rw [dualSvdReducedCapacity_eq_svdReducedCapacity K N M snr hγ₁,
    dualSvdReducedCapacity_eq_svdReducedCapacity K N M snr fun i ↦ (hγ₁ i).trans (hγ i)]
  exact svdReducedCapacity_mono_gains (by positivity) hγ₁ hγ

/-- `dualSvdReducedCapacity` with practical phase-shift gains `w i * α(φ i)²` (`w i ≥ 0`) is
monotone increasing in `κ_min` (`0 ≤ κ₁ ≤ κ₂`, `0 ≤ ξ`). -/
theorem dualSvdReducedCapacity_mono_kappa {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {w : Fin (min K N) → ℝ} (hw : ∀ i, 0 ≤ w i)
    {κ₁ κ₂ ξ ϑ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hξ : 0 ≤ ξ) (φ : Fin (min K N) → ℝ) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) snr
        (fun i ↦ w i * practicalAmplitude κ₁ ξ ϑ (φ i) ^ 2) ≤
      dualSvdReducedCapacity (K := K) (N := N) (M := M) snr
        (fun i ↦ w i * practicalAmplitude κ₂ ξ ϑ (φ i) ^ 2) := by
  refine dualSvdReducedCapacity_mono_gains hsnr (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) fun i ↦ ?_
  have h0 : 0 ≤ practicalAmplitude κ₁ ξ ϑ (φ i) := practicalAmplitude_nonneg hκ₁ hξ
  have hle : practicalAmplitude κ₁ ξ ϑ (φ i) ≤ practicalAmplitude κ₂ ξ ϑ (φ i) :=
    practicalAmplitude_mono_kappa hκ hξ
  exact mul_le_mul_of_nonneg_left (by nlinarith) (hw i)

/-- `dualSvdReducedCapacity` with practical phase-shift gains `w i * α(φ i)²` (`w i ≥ 0`) is
monotone decreasing in `ξ` (`0 ≤ κ_min ≤ 1`, `0 ≤ ξ₁ ≤ ξ₂`). -/
theorem dualSvdReducedCapacity_anti_xi {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {w : Fin (min K N) → ℝ} (hw : ∀ i, 0 ≤ w i)
    {κ_min ξ₁ ξ₂ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1)
    (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) (φ : Fin (min K N) → ℝ) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) snr
        (fun i ↦ w i * practicalAmplitude κ_min ξ₂ ϑ (φ i) ^ 2) ≤
      dualSvdReducedCapacity (K := K) (N := N) (M := M) snr
        (fun i ↦ w i * practicalAmplitude κ_min ξ₁ ϑ (φ i) ^ 2) := by
  refine dualSvdReducedCapacity_mono_gains hsnr (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) fun i ↦ ?_
  have h0 : 0 ≤ practicalAmplitude κ_min ξ₂ ϑ (φ i) :=
    practicalAmplitude_nonneg hκ₀ (hξ₁.trans hξ)
  have hle : practicalAmplitude κ_min ξ₂ ϑ (φ i) ≤ practicalAmplitude κ_min ξ₁ ϑ (φ i) :=
    practicalAmplitude_anti_xi hκ₁ hξ₁ hξ
  exact mul_le_mul_of_nonneg_left (by nlinarith) (hw i)

/-- `dualSvdReducedCapacity` with practical phase-shift gains `w i * α(φ i)²` (`w i ≥ 0`) is
bounded above by the ideal unit-amplitude capacity `dualSvdReducedCapacity snr w`. -/
theorem dualSvdReducedCapacity_le_ideal {K N M : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {w : Fin (min K N) → ℝ} (hw : ∀ i, 0 ≤ w i)
    {κ_min ξ ϑ : ℝ} (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin (min K N) → ℝ) :
    dualSvdReducedCapacity (K := K) (N := N) (M := M) snr
        (fun i ↦ w i * practicalAmplitude κ_min ξ ϑ (φ i) ^ 2) ≤
      dualSvdReducedCapacity (K := K) (N := N) (M := M) snr w := by
  refine dualSvdReducedCapacity_mono_gains hsnr (fun i ↦ mul_nonneg (hw i) (sq_nonneg _)) fun i ↦ ?_
  have hmem := practicalAmplitude_mem_unitInterval (ϑ := ϑ) (φ := φ i) hκ₀ hκ₁ hξ
  have hsq : practicalAmplitude κ_min ξ ϑ (φ i) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
  simpa using mul_le_mul_of_nonneg_left hsq (hw i)

end MonotonicityAndBounds

end Papers.arxiv_2112_02311
