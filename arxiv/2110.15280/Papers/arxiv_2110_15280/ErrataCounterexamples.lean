module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Younus Bhat and Aamir Hamid Dar, "Quaternion Offset Linear Canonical Transform in One
dimensional Setting", arXiv:2110.15280 (v1), https://arxiv.org/abs/2110.15280. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_15280.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2110.15280v1`

This module provides compiling counterexamples on genuine carriers under all standing assumptions
of M. Y. Bhat and A. H. Dar, *"Quaternion Offset Linear Canonical Transform in One dimensional
Setting"* (`arXiv:2110.15280v1`), demonstrating why the repaired statements in
`Papers.arxiv_2110_15280.{CayleyDickson,Transform,Convolution}` are necessary:

1. **Quaternion unit squares (Section 2, line 106)**: `erratum_quat_unit_sq_ne_one` shows
   $e_1^2 \neq 1$, $e_2^2 \neq 1$, and $e_3^2 \neq 1$ (since $e_k^2 = -1$).
2. **Inverse-parameter kernel phase defect (`\label{def inverse}`, `\label{eqn inverse}`)**:
   `erratum_inverse_kernel_phase` exhibits $M \in \mathrm{SL}(2, \mathbb{R})$ with $M_{0,1} \neq 0$
   and offsets $(p, q)$ such that
   $\mathcal{K}^{e_2}_{\Lambda^{-1}}(w, t) \neq \overline{\mathcal{K}^{e_2}_\Lambda(t, w)}$.
3. **Semigroup composition degeneracy (`\label{def2 1D-QOLCT}`)**:
   `erratum_composition_degenerate_B` exhibits $\Lambda \in \mathrm{SL}(2, \mathbb{R})$ with
   $\Lambda_{0,1} \neq 0$ such that $(\Lambda^2)_{0,1} = 0$, leaving the integral kernel
   representation undefined for $\Lambda^2$ and $\Lambda^{-2}$.
4. **Conjugation matrix & inner automorphism (`\label{lem conju}`, Remark 3.3)**:
   `erratum_conjugation_inv_matrix_ne` exhibits $M \in \mathrm{SL}(2, \mathbb{R})$ with
   $M_{0,1} \neq 0$ such that $M^{-1} \neq \mathrm{offsetConj}(M)$, and
   `erratum_conjugation_quatSlice1_ne` exhibits $M \in \mathrm{SL}(2, \mathbb{R})$ with
   $M_{0,1} \neq 0$ and a signal
   $f \in L^1(\mathbb{R}, \mathbb{C}) \cap L^2(\mathbb{R}, \mathbb{C})$ such that
   $\mathcal{O}^{\mathbb{H}}_M[\overline{\iota_{e_1}(f)}](0) \neq
   \overline{\mathcal{O}^{\mathbb{H}}_{M^{-1}}[\iota_{e_1}(f)](0)}$.
5. **Cayley–Dickson conjugate product (`\label{thm pro}`, line 293)**:
   `erratum_cayleyDickson_star_mul` shows that $\overline{e_2 a_2}(e_2 b_2) = \overline{a_2} b_2$
   differs from $a_2 b_2$ when $a_2 = b_2 = \mathrm{i}$.

## Main declarations

* `Papers.arxiv_2110_15280.erratum_quat_unit_sq_ne_one`
* `Papers.arxiv_2110_15280.erratum_inverse_kernel_phase`
* `Papers.arxiv_2110_15280.erratum_composition_degenerate_B`
* `Papers.arxiv_2110_15280.erratum_conjugation_inv_matrix_ne`
* `Papers.arxiv_2110_15280.erratum_conjugation_quatSlice1_ne`
* `Papers.arxiv_2110_15280.erratum_cayleyDickson_star_mul`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.15280v1`, Sections 2–3)
and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup MeasureTheory
open scoped ENNReal MatrixGroups Quaternion Real

namespace Papers.arxiv_2110_15280

/-- Upper unitriangular shear matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$. -/
def upperShearOne : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply]⟩

/-- Hyperbolic Fibonacci matrix $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{R})$. -/
def fibMatrix : SL(2, ℝ) :=
  ⟨Matrix.of ![![2, 1], ![1, 1]], by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply]
    norm_num⟩

/-- Counterexample to Section 2 (`main.tex:106`): Hamilton's imaginary units satisfy
$e_k^2 = -1 \neq 1$ for $k = 1, 2, 3$. -/
theorem erratum_quat_unit_sq_ne_one :
    quatE1 ^ 2 ≠ 1 ∧ quatE2 ^ 2 ≠ 1 ∧ quatE3 ^ 2 ≠ 1 := by
  have hneg : (-1 : ℍ) ≠ 1 := by
    intro h
    have := congrArg QuaternionAlgebra.re h
    norm_num at this
  exact ⟨by rw [quatE1_sq]; exact hneg, by rw [quatE2_sq]; exact hneg,
    by rw [quatE3_sq]; exact hneg⟩

/-- Counterexample to `\label{def inverse}` (`\label{eqn inverse}`, `main.tex:162`): for
$M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$
($M_{0,1} = 1 \neq 0$) and offsets $(p, q) = (0, \sqrt{\pi})$, the inverse-parameter kernel at
$(0, 0)$ differs from $\overline{\mathcal{K}^{e_2}_\Lambda(0, 0)}$ by $-e_2$. -/
theorem erratum_inverse_kernel_phase :
    ∃ (M : SL(2, ℝ)) (p q t w : ℝ),
      M 0 1 ≠ 0 ∧
        qolctKernel1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) w t ≠
          star (qolctKernel1D M p q t w) := by
  refine ⟨upperShearOne, 0, Real.sqrt π, 0, 0, ?_, ?_⟩
  · simp [upperShearOne, Matrix.of_apply]
  · intro heq
    have hM00 : upperShearOne 0 0 = 1 := by simp [upperShearOne, Matrix.of_apply]
    have hM01 : upperShearOne 0 1 = 1 := by simp [upperShearOne, Matrix.of_apply]
    have hM10 : upperShearOne 1 0 = 0 := by simp [upperShearOne, Matrix.of_apply]
    have hM11 : upperShearOne 1 1 = 1 := by simp [upperShearOne, Matrix.of_apply]
    have hphase : offsetInvPhase upperShearOne 0 (Real.sqrt π) = π / 2 := by
      rw [offsetInvPhase_def, hM00, hM01, hM10, hM11, Real.sq_sqrt Real.pi_pos.le]
      ring
    have hinv := qolctKernel1D_inv (M := upperShearOne) (by simp [hM01]) 0 (Real.sqrt π) 0 0
    rw [heq, hphase] at hinv
    have hexp : Complex.exp (-(((π / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
      rw [show -(((π / 2 : ℝ) : ℂ) * Complex.I) = ((-(π / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp
    rw [hexp, map_neg, quatSlice2_I] at hinv
    set k : ℍ := qolctKernel1D upperShearOne 0 (Real.sqrt π) 0 0
    have hknorm : ‖k‖ ≠ 0 := by
      rw [norm_qolctKernel1D (by simp [hM01]), hM01, abs_one, mul_one]
      exact inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hmul : k * star k = k * (star k * (-quatE2)) := congrArg (fun x ↦ k * x) hinv
    rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self] at hmul
    have himJ := congrArg QuaternionAlgebra.imJ hmul
    have hk0 : k = 0 := by simpa [quatE2_def] using himJ
    exact hknorm (by rw [hk0, norm_zero])

/-- Counterexample to `\label{def2 1D-QOLCT}` (`main.tex:170`) and `\label{def con}`
(`main.tex:241`): for the 1D-QFT matrix
$\Lambda = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ ($\Lambda_{0,1} = 1 \neq 0$), both
$\Lambda^2$ and $\Lambda^{-2}$ have $(0, 1)$-entry $0$, violating the standing kernel hypothesis
$B \neq 0$. -/
theorem erratum_composition_degenerate_B :
    fourierMatrix 0 1 ≠ 0 ∧
      (fourierMatrix * fourierMatrix) 0 1 = 0 ∧
      (fourierMatrix⁻¹ * fourierMatrix⁻¹) 0 1 = 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

/-- Counterexample to `\label{lem conju}` (`main.tex:223`): for
$M = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$
($M_{0,1} = 1 \neq 0$), the inverse matrix $M^{-1}$ does not coincide with the conjugation matrix
$\tilde{M} = \mathrm{offsetConj}(M)$. -/
theorem erratum_conjugation_inv_matrix_ne :
    fibMatrix 0 1 ≠ 0 ∧ fibMatrix⁻¹ ≠ offsetConj fibMatrix := by
  refine ⟨by simp [fibMatrix, Matrix.of_apply], ?_⟩
  intro h
  have h00 := congrArg (fun A : SL(2, ℝ) ↦ A 0 0) h
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, offsetConj_apply_zero_zero] at h00
  simp [fibMatrix, Matrix.of_apply] at h00

/-- Counterexample to `\label{lem conju}` (`main.tex:223`) on a concrete signal
$f \in L^1(\mathbb{R}, \mathbb{C}) \cap L^2(\mathbb{R}, \mathbb{C})$: for
$M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $f(t) = \mathrm{i}\,\mathbf{1}_{(0, 1]}(t)$,
$\mathcal{O}^{\mathbb{H}}_M[\overline{\iota_{e_1}(f)}](0) \neq
\overline{\mathcal{O}^{\mathbb{H}}_{M^{-1}}[\iota_{e_1}(f)](0)}$. -/
theorem erratum_conjugation_quatSlice1_ne :
    ∃ (M : SL(2, ℝ)) (f : ℝ → ℂ),
      M 0 1 ≠ 0 ∧
      Integrable f volume ∧
      MemLp f 2 volume ∧
      qolct1D M 0 0 (fun t ↦ star (quatSlice1 (f t))) 0 ≠
        star (qolct1D M⁻¹ 0 0 (fun t ↦ quatSlice1 (f t)) 0) := by
  let M : SL(2, ℝ) := upperShearOne
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ Complex.I)
  have hb : M 0 1 ≠ 0 := by simp [M, upperShearOne, Matrix.of_apply]
  have hf_int : Integrable f volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hf_mem : MemLp f 2 volume := by
    dsimp only [MemLp]
    rw [eLpNorm_indicator_const (p := 2) measurableSet_Ioc.nullMeasurableSet
      (by norm_num) ENNReal.ofNat_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_Ioc_lt_top.ne)
  refine ⟨M, f, hb, hf_int, hf_mem, ?_⟩
  have hconj_eq : offsetConj upperShearOne = upperShearOne⁻¹ := by
    ext i j
    rw [offsetConj_def, Matrix.SpecialLinearGroup.SL2_inv_expl]
    fin_cases i <;> fin_cases j <;> simp [upperShearOne, Matrix.of_apply]
  change offsetConj M = M⁻¹ at hconj_eq
  have hL := qolct1D_star_quatSlice1 hb 0 0 hf_int 0
  rw [neg_zero, hconj_eq] at hL
  intro heq
  rw [hL] at heq
  have hre_f : (fun t : ℝ ↦ ((f t).re : ℂ)) = 0 := by
    funext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [f, ht]
  have him_f : (fun t : ℝ ↦ ((f t).im : ℂ)) = Set.indicator (Set.Ioc (0 : ℝ) 1) 1 := by
    funext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [f, ht]
  have hval : qolct1D M⁻¹ 0 0 (fun t ↦ quatSlice1 (f t)) 0 =
      quatE1 * quatSlice2 (olct1D M⁻¹ 0 0 (Set.indicator (Set.Ioc (0 : ℝ) 1) 1) 0) := by
    have hb_inv : (M⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simpa using neg_ne_zero.mpr hb
    rw [qolct1D_quatSlice1 hb_inv 0 0 hf_int 0, hre_f, him_f, kernelSliceCLE_apply]
    have hz0 : olct1D M⁻¹ 0 0 0 0 = 0 := by simp
    rw [hz0, map_zero, zero_add]
  set z : ℂ := olct1D M⁻¹ 0 0 (Set.indicator (Set.Ioc (0 : ℝ) 1) 1) 0
  rw [hval] at heq
  have hL_eval : -quatE3 * (quatE1 * quatSlice2 z) * quatE3 =
      -(quatE1 * quatSlice2 (star z)) := by
    have hks : quatE1 * quatSlice2 z = kernelSliceCLE (0, z) := by simp [kernelSliceCLE_apply]
    rw [hks, neg_quatE3_mul_kernelSlice_mul_quatE3, star_zero]
    simp [kernelSliceCLE_apply]
  have hR_eval : star (quatE1 * quatSlice2 z) = -(quatE1 * quatSlice2 z) := by
    rw [star_mul, star_quatE1, ← map_star, mul_neg, quatSlice2_mul_quatE1, star_star]
  rw [hL_eval, hR_eval] at heq
  have hst_q : quatSlice2 (star z) = quatSlice2 z := by
    have h1 := congrArg (fun x : ℍ ↦ -quatE1 * (-x)) heq
    simp only [neg_neg, ← mul_assoc, neg_mul, quatE1_mul_self, one_mul] at h1
    exact h1
  have hst : star z = z := quatSlice2_injective hst_q
  have him0 : z.im = 0 := by
    have := congrArg Complex.im hst
    simp at this
    linarith
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, Real.sin (-(t ^ 2 / 2) + π / 4) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    · exact (Real.continuous_sin.comp (by fun_prop)).continuousOn
    · intro t ht
      refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
      · have ht_le : t ≤ 1 := ht.2
        have ht_nonneg : 0 ≤ t := ht.1.le
        nlinarith [Real.two_le_pi]
      · have ht_nonneg : 0 ≤ t := ht.1.le
        nlinarith [Real.pi_pos]
    · norm_num [Real.sin_pi_div_four]
  have him_z : z.im = (Real.sqrt (2 * π))⁻¹ *
      ∫ t in (0 : ℝ)..1, Real.sin (-(t ^ 2 / 2) + π / 4) := by
    dsimp only [z]
    have hfn : (fun t ↦ (Set.Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) t *
        olctKernel1D M⁻¹ 0 0 t 0) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun t ↦ (1 : ℂ) * olctKernel1D M⁻¹ 0 0 t 0) := by
      funext t
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
    rw [olct1D_def, hfn, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
    have him_int : (∫ t in (0 : ℝ)..1,
        (1 : ℂ) * olctKernel1D M⁻¹ 0 0 t 0).im =
        ∫ t in (0 : ℝ)..1, ((1 : ℂ) * olctKernel1D M⁻¹ 0 0 t 0).im :=
      (Complex.imCLM.intervalIntegral_comp_comm
        ((continuous_const.mul
          (continuous_olctKernel1D_fst M⁻¹ 0 0 0)).intervalIntegrable 0 1)).symm
    rw [him_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hM00' : (M⁻¹ : SL(2, ℝ)) 0 0 = 1 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [M, upperShearOne, Matrix.of_apply]
    have hM01' : (M⁻¹ : SL(2, ℝ)) 0 1 = -1 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [M, upperShearOne, Matrix.of_apply]
    have hM11' : (M⁻¹ : SL(2, ℝ)) 1 1 = 1 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simp [M, upperShearOne, Matrix.of_apply]
    rw [one_mul, olctKernel1D_eq_exp M⁻¹ (by simp [hM01']) 0 0 t 0, hM00', hM01', hM11',
      lctNormConst_eq (by norm_num : (-1 : ℝ) ≠ 0), lctPhaseFactor_neg (by norm_num : (1 : ℝ) ≠ 0),
      lctPhaseFactor_of_pos (by norm_num : (0 : ℝ) < 1), ← Complex.exp_neg, neg_neg]
    have hexp1 : Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) *
        ((|-1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
        Complex.exp ((((1 * t ^ 2 - 2 * t * (0 - 0) - 2 * 0 * (1 * 0 - -1 * 0) +
          1 * (0 ^ 2 + 0 ^ 2)) / (2 * -1) : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
          Complex.exp (((-(t ^ 2 / 2) + π / 4 : ℝ) : ℂ) * Complex.I) := by
      have habs : (|-1| ^ (-(1 / 2 : ℝ)) : ℝ) = 1 := by norm_num
      rw [habs, Complex.ofReal_one, mul_one]
      have harg : (1 * t ^ 2 - 2 * t * (0 - 0) - 2 * 0 * (1 * 0 - -1 * 0) +
          1 * (0 ^ 2 + 0 ^ 2)) / (2 * -1) = -(t ^ 2 / 2) := by ring
      rw [harg, mul_comm (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hexp1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.I_re]
    ring
  rw [him0] at him_z
  exact (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)) hint_pos).ne' him_z.symm

/-- Counterexample to `\label{thm pro}` (`main.tex:293`): in Cayley–Dickson form, the product of
$\overline{e_2 a_2}$ and $e_2 b_2$ is $\overline{a_2} b_2$, which differs from $a_2 b_2$ when
$a_2 = b_2 = \mathrm{i}$. -/
theorem erratum_cayleyDickson_star_mul :
    star (cayleyDicksonCLE (0, Complex.I)) * cayleyDicksonCLE (0, Complex.I) ≠
      cayleyDicksonCLE (Complex.I * Complex.I, 0) := by
  rw [star_cayleyDickson, cayleyDickson_mul]
  intro h
  have := congrArg (fun q : ℍ ↦ (cayleyDicksonCLE.symm q).1) h
  simp at this
  norm_num at this

end Papers.arxiv_2110_15280

end
