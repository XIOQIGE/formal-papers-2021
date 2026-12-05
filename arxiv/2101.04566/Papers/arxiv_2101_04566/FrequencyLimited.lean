module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04566.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Frequency-Limited Gramians, Logarithmic Filters, and Error Block Splitting

This module formalizes the frequency-limited controllability and observability Gramians, closed-form
complex-logarithm representations of the resolvent filter integrals, the frequency-limited
$\mathcal{H}_{2,\omega}$-norm and its Gramian trace duality, and the six-equation block Lyapunov
decomposition of the error system on $[\omega_1, \omega_2]$ for Xin Du, M. Monir Uddin, A. Mostakim
Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, *Frequency Limited $\mathcal{H}_2$ Optimal
Model Reduction of Large-Scale Sparse Dynamical Systems* (`arXiv:2101.04566v1`):

1. **Closed-form complex-logarithm formulas for frequency-limited filters**:
   `integral_inv_imag_sub_eq_log`, `freqLimitedFilterLeft_eq_log_of_biorthogonal`, and
   `freqLimitedFilterRight_eq_log_of_biorthogonal`.
2. **Frequency-limited Gramians and $\mathcal{H}_{2,\omega}$-norm**: `freqLimitedCtrlGramian`,
   `freqLimitedObsGramian`, `freqLimitedH2NormSq`, `freqLimitedH2Norm`, and
   `freqLimitedH2NormSq_sub_transfer_eq_trace`.
3. **Frequency-limited Lyapunov equations and error-system block splitting**:
   `freqLimitedCtrlGramian_lyap`, `freqLimitedObsGramian_lyap`,
   `errorRealization_freqLimited_ctrlLyap_iff`, and `errorRealization_freqLimited_obsLyap_iff`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 3, lines 285--288, 308--311, 338--341, and Section 5, lines 521--524:
  `integral_inv_imag_sub_eq_log`, `freqLimitedFilterLeft_eq_log_of_biorthogonal`,
  `freqLimitedFilterRight_eq_log_of_biorthogonal`.
* Section 3, \eqref{eq:sec:flmor:flgram}, \eqref{eq:flmor:error}, \eqref{eq:flmor:eerr}:
  `freqLimitedCtrlGramian`, `freqLimitedObsGramian`, `freqLimitedH2NormSq`, `freqLimitedH2Norm`,
  `freqLimitedH2NormSq_sub_transfer_eq_trace`, `freqLimitedH2Norm_sub_transfer_eq_sqrt_trace`.
* Section 3, \eqref{eq:flmor:flimgrams}, \eqref{eq:flmor:rsm},
  \eqref{eq:flmor:splitedlyap1}--\eqref{eq:flmor:splitedlyap6}:
  `freqLimitedCtrlGramian_lyap`, `freqLimitedObsGramian_lyap`,
  `errorRealization_freqLimited_ctrlLyap_iff`, `errorRealization_freqLimited_obsLyap_iff`.

## Formalization Notes

* In \eqref{eq:sec:flmor:flgram} (lines 272--275), `freqLimitedCtrlGramian` and
  `freqLimitedObsGramian` include the exact adjoint resolvent factor
  $((\imath \nu E - A)^{-1})^\mathrm{H}$.
* In \eqref{eq:flmor:splitedlyap4}--\eqref{eq:flmor:splitedlyap6} (lines 330--335),
  `errorRealization_freqLimited_obsLyap_iff` uses the exact conjugate-transposed left factors
  $A^\mathrm{H}, E^\mathrm{H}, \hat A^\mathrm{H}$ and cross-term sign
  $-C_\omega^\mathrm{H} C^\mathrm{H} \hat C - C^\mathrm{H} \hat C \hat C_\omega$. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix MeasureTheory
open scoped Matrix

/-! ### 1. Closed-Form Complex-Logarithm Formulas for Frequency-Limited Filters -/

section LogarithmicFilterFormulas

open scoped Matrix.Norms.L2Operator

/-- Closed-form principal complex logarithm evaluation of the scalar imaginary-axis resolvent
integral: for any pole $\mu \in \mathbb{C}$ with $\mathrm{Re}(\mu) < 0$ and any
$\omega_1, \omega_2 \in \mathbb{R}$,
$\int_{\omega_1}^{\omega_2} (\imath \nu - \mu)^{-1} \, d\nu
= -\imath (\log(\imath \omega_2 - \mu) - \log(\imath \omega_1 - \mu))$. -/
theorem integral_inv_imag_sub_eq_log {μ : ℂ} (hμ : μ.re < 0) (ω₁ ω₂ : ℝ) :
    ∫ ν in ω₁..ω₂, (Complex.I * (ν : ℂ) - μ)⁻¹ =
      -Complex.I *
        (Complex.log (Complex.I * (ω₂ : ℂ) - μ) -
          Complex.log (Complex.I * (ω₁ : ℂ) - μ)) := by
  let f : ℝ → ℂ := fun ν ↦ Complex.I * (ν : ℂ) - μ
  have hf_re : ∀ ν : ℝ, 0 < (f ν).re := fun ν ↦ by
    simp only [f, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, zero_sub, neg_pos]
    exact hμ
  have hf_slit : ∀ ν : ℝ, f ν ∈ Complex.slitPlane :=
    fun ν ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hf_re ν))
  have hf_ne : ∀ ν : ℝ, f ν ≠ 0 := fun ν hz ↦ by
    have h0 := hf_re ν; rw [hz, Complex.zero_re] at h0; exact lt_irrefl 0 h0
  have hderiv : ∀ ν ∈ Set.uIcc ω₁ ω₂,
      HasDerivAt (fun t : ℝ ↦ -Complex.I * Complex.log (f t)) (f ν)⁻¹ ν := by
    intro ν _
    have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ν := by
      simpa using (hasDerivAt_id ν).ofReal_comp
    have hdf : HasDerivAt f Complex.I ν := by
      simpa only [f, mul_one] using (hc.const_mul Complex.I).sub_const μ
    refine ((hdf.clog_real (hf_slit ν)).const_mul (-Complex.I)).congr_deriv ?_
    rw [← mul_div_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_div]
  have hf_cont : Continuous fun ν : ℝ ↦ (f ν)⁻¹ :=
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).inv₀ hf_ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hf_cont.intervalIntegrable ω₁ ω₂)
  dsimp only [f] at hftc
  linear_combination hftc

private def diagConjCLM {n : Type*} [Fintype n] [DecidableEq n]
    (L R : Matrix n n ℂ) : (n → ℂ) →L[ℝ] Matrix n n ℂ where
  toFun d := L * diagonal d * R
  map_add' d₁ d₂ := by rw [Pi.add_def, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r d := by rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := by
    have hdiag : Continuous fun d : n → ℂ ↦ diagonal d :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        by_cases hij : i = j
        · subst hij; simpa using continuous_apply i
        · simpa [hij] using continuous_const
    exact (continuous_const.mul hdiag).mul continuous_const

private lemma filter_conj_diagonal_log {n : Type*} [Fintype n] [DecidableEq n]
    (L R : Matrix n n ℂ) {Λ : n → ℂ} (hΛ : ∀ k : n, (Λ k).re < 0) (ω₁ ω₂ : ℝ) :
    ((2 * Real.pi : ℂ)⁻¹) •
        (∫ ν in ω₁..ω₂, L * diagonal (fun k ↦ (Complex.I * (ν : ℂ) - Λ k)⁻¹) * R) =
      (-(Complex.I / (2 * Real.pi))) • (L * diagonal (fun k ↦
        Complex.log (Complex.I * (ω₂ : ℂ) - Λ k) -
          Complex.log (Complex.I * (ω₁ : ℂ) - Λ k)) * R) := by
  have hne : ∀ (ν : ℝ) (k : n), Complex.I * (ν : ℂ) ≠ Λ k := fun ν k hEq ↦
    (hΛ k).ne (hEq ▸ by simp)
  let g : ℝ → n → ℂ := fun ν k ↦ (Complex.I * (ν : ℂ) - Λ k)⁻¹
  have hg_cont : Continuous g := continuous_pi fun k ↦
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).inv₀
      fun ν ↦ sub_ne_zero.mpr (hne ν k)
  have hg_int : IntervalIntegrable g volume ω₁ ω₂ := hg_cont.intervalIntegrable ω₁ ω₂
  have hcomm := (diagConjCLM L R).intervalIntegral_comp_comm hg_int
  change ((2 * Real.pi : ℂ)⁻¹) • (∫ ν in ω₁..ω₂, diagConjCLM L R (g ν)) = _
  rw [hcomm]
  have hvec : (∫ ν in ω₁..ω₂, g ν) = (-Complex.I) • fun k ↦
      Complex.log (Complex.I * (ω₂ : ℂ) - Λ k) - Complex.log (Complex.I * (ω₁ : ℂ) - Λ k) := by
    ext k
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) k).intervalIntegral_comp_comm
      hg_int
    change ContinuousLinearMap.proj (R := ℝ) k (∫ ν in ω₁..ω₂, g ν) = _
    rw [← hp]; exact integral_inv_imag_sub_eq_log (hΛ k) ω₁ ω₂
  change ((2 * Real.pi : ℂ)⁻¹) • (L * diagonal (∫ ν in ω₁..ω₂, g ν) * R) = _
  rw [hvec, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; ring

/-- Spectral complex-logarithm formula for `freqLimitedFilterLeft` under a biorthogonal pencil
diagonalization `IsBiorthogonalPencil E A S T Λ` with Hurwitz eigenvalues
$\mathrm{Re}(\Lambda_k) < 0$:
$$B_\omega = -\frac{\imath}{2\pi} (S^\mathrm{H})^{-1}
  \mathrm{diag}_k\bigl(\log(\imath \omega_2 - \Lambda_k) - \log(\imath \omega_1 - \Lambda_k)\bigr)
  S^\mathrm{H}.$$ -/
theorem freqLimitedFilterLeft_eq_log_of_biorthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (hbio : IsBiorthogonalPencil E A S T Λ) (hΛ : ∀ k : n, (Λ k).re < 0) (ω₁ ω₂ : ℝ) :
    freqLimitedFilterLeft E A ω₁ ω₂ =
      (-(Complex.I / (2 * Real.pi))) • ((Sᴴ)⁻¹ * diagonal (fun k ↦
        Complex.log (Complex.I * (ω₂ : ℂ) - Λ k) -
          Complex.log (Complex.I * (ω₁ : ℂ) - Λ k)) * Sᴴ) := by
  have hSdet : IsUnit Sᴴ.det := (isUnit_iff_isUnit_det _).mp hbio.isUnit_conjTranspose_left
  have hET : E * T = (Sᴴ)⁻¹ := by
    calc E * T = ((Sᴴ)⁻¹ * Sᴴ) * E * T := by rw [Matrix.nonsing_inv_mul Sᴴ hSdet, Matrix.one_mul]
      _ = (Sᴴ)⁻¹ * (Sᴴ * E * T) := by simp only [Matrix.mul_assoc]
      _ = (Sᴴ)⁻¹ := by rw [hbio.1, Matrix.mul_one]
  have hne : ∀ (ν : ℝ) (k : n), Complex.I * (ν : ℂ) ≠ Λ k := fun ν k hEq ↦
    (hΛ k).ne (hEq ▸ by simp)
  rw [freqLimitedFilterLeft_def]
  have hfun : (fun ν : ℝ ↦ E * ((Complex.I * (ν : ℂ)) • E - A)⁻¹) =
      fun ν : ℝ ↦ (Sᴴ)⁻¹ * diagonal (fun k ↦ (Complex.I * (ν : ℂ) - Λ k)⁻¹) * Sᴴ := by
    funext ν
    rw [hbio.inv_pencil (hne ν), ← Matrix.mul_assoc E (T * _), ← Matrix.mul_assoc E T, hET]
  rw [hfun]; exact filter_conj_diagonal_log (Sᴴ)⁻¹ Sᴴ hΛ ω₁ ω₂

/-- Spectral complex-logarithm formula for `freqLimitedFilterRight` under a biorthogonal pencil
diagonalization `IsBiorthogonalPencil E A S T Λ` with Hurwitz eigenvalues
$\mathrm{Re}(\Lambda_k) < 0$:
$$C_\omega = -\frac{\imath}{2\pi} T
  \mathrm{diag}_k\bigl(\log(\imath \omega_2 - \Lambda_k) - \log(\imath \omega_1 - \Lambda_k)\bigr)
  T^{-1}.$$ -/
theorem freqLimitedFilterRight_eq_log_of_biorthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (hbio : IsBiorthogonalPencil E A S T Λ) (hΛ : ∀ k : n, (Λ k).re < 0) (ω₁ ω₂ : ℝ) :
    freqLimitedFilterRight E A ω₁ ω₂ =
      (-(Complex.I / (2 * Real.pi))) • (T * diagonal (fun k ↦
        Complex.log (Complex.I * (ω₂ : ℂ) - Λ k) -
          Complex.log (Complex.I * (ω₁ : ℂ) - Λ k)) * T⁻¹) := by
  have hTdet : IsUnit T.det := (isUnit_iff_isUnit_det _).mp hbio.isUnit_right
  have hSE : Sᴴ * E = T⁻¹ := by
    calc Sᴴ * E = (Sᴴ * E * T) * T⁻¹ := by
            rw [Matrix.mul_assoc (Sᴴ * E) T T⁻¹, Matrix.mul_nonsing_inv T hTdet, Matrix.mul_one]
      _ = T⁻¹ := by rw [hbio.1, Matrix.one_mul]
  have hne : ∀ (ν : ℝ) (k : n), Complex.I * (ν : ℂ) ≠ Λ k := fun ν k hEq ↦
    (hΛ k).ne (hEq ▸ by simp)
  rw [freqLimitedFilterRight_def]
  have hfun : (fun ν : ℝ ↦ ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * E) =
      fun ν : ℝ ↦ T * diagonal (fun k ↦ (Complex.I * (ν : ℂ) - Λ k)⁻¹) * T⁻¹ := by
    funext ν; rw [hbio.inv_pencil (hne ν), Matrix.mul_assoc _ Sᴴ E, hSE]
  rw [hfun]; exact filter_conj_diagonal_log T T⁻¹ hΛ ω₁ ω₂

end LogarithmicFilterFormulas

/-! ### 2. Frequency-Limited Gramians and $\mathcal{H}_{2,\omega}$-Norm -/

section FrequencyLimitedGramiansAndNorm

open scoped Matrix.Norms.L2Operator

/-- Frequency-limited controllability Gramian on $[\omega_1, \omega_2]$:
$P_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2}
(\imath \nu E - A)^{-1} B B^\mathrm{H} ((\imath \nu E - A)^{-1})^\mathrm{H} \, d\nu$. -/
noncomputable def freqLimitedCtrlGramian {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (E A : Matrix n n ℂ) (B : Matrix n p ℂ) (ω₁ ω₂ : ℝ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) •
    ∫ ν in ω₁..ω₂,
      ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) * (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ

/-- Definitional expansion of `freqLimitedCtrlGramian`. -/
theorem freqLimitedCtrlGramian_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (E A : Matrix n n ℂ) (B : Matrix n p ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedCtrlGramian E A B ω₁ ω₂ =
      ((2 * Real.pi : ℂ)⁻¹) •
        ∫ ν in ω₁..ω₂,
          ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
            (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ :=
  rfl

/-- Frequency-limited observability Gramian on $[\omega_1, \omega_2]$:
$Q_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2}
((\imath \nu E - A)^{-1})^\mathrm{H} C^\mathrm{H} C (\imath \nu E - A)^{-1} \, d\nu$. -/
noncomputable def freqLimitedObsGramian {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (E A : Matrix n n ℂ) (C : Matrix m n ℂ) (ω₁ ω₂ : ℝ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) •
    ∫ ν in ω₁..ω₂,
      (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) * ((Complex.I * (ν : ℂ)) • E - A)⁻¹

/-- Definitional expansion of `freqLimitedObsGramian`. -/
theorem freqLimitedObsGramian_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (E A : Matrix n n ℂ) (C : Matrix m n ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedObsGramian E A C ω₁ ω₂ =
      ((2 * Real.pi : ℂ)⁻¹) •
        ∫ ν in ω₁..ω₂,
          (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
            ((Complex.I * (ν : ℂ)) • E - A)⁻¹ :=
  rfl

@[simp, grind =]
theorem freqLimitedCtrlGramian_same {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (E A : Matrix n n ℂ) (B : Matrix n p ℂ) (ω : ℝ) :
    freqLimitedCtrlGramian E A B ω ω = 0 := by
  simp [freqLimitedCtrlGramian_def]

@[simp, grind =]
theorem freqLimitedObsGramian_same {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (E A : Matrix n n ℂ) (C : Matrix m n ℂ) (ω : ℝ) :
    freqLimitedObsGramian E A C ω ω = 0 := by
  simp [freqLimitedObsGramian_def]

/-- Squared frequency-limited $\mathcal{H}_{2,\omega}$-norm of
$H : \mathbb{C} \to M_{m \times p}(\mathbb{C})$ over $[\omega_1, \omega_2]$. -/
noncomputable def freqLimitedH2NormSq {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) (ω₁ ω₂ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ ν in ω₁..ω₂, ((H (Complex.I * (ν : ℂ)) * (H (Complex.I * (ν : ℂ)))ᴴ).trace).re

/-- Definitional expansion of `freqLimitedH2NormSq`. -/
theorem freqLimitedH2NormSq_def {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedH2NormSq H ω₁ ω₂ =
      (2 * Real.pi)⁻¹ *
        ∫ ν in ω₁..ω₂, ((H (Complex.I * (ν : ℂ)) * (H (Complex.I * (ν : ℂ)))ᴴ).trace).re :=
  rfl

/-- Frequency-limited $\mathcal{H}_{2,\omega}$-norm
$\|H\|_{\mathcal{H}_{2,\omega}} = \sqrt{\|H\|_{\mathcal{H}_{2,\omega}}^2}$. -/
noncomputable def freqLimitedH2Norm {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) (ω₁ ω₂ : ℝ) : ℝ :=
  Real.sqrt (freqLimitedH2NormSq H ω₁ ω₂)

/-- Definitional expansion of `freqLimitedH2Norm`. -/
theorem freqLimitedH2Norm_def {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedH2Norm H ω₁ ω₂ = Real.sqrt (freqLimitedH2NormSq H ω₁ ω₂) :=
  rfl

@[simp, grind =]
theorem freqLimitedH2NormSq_same {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) (ω : ℝ) :
    freqLimitedH2NormSq H ω ω = 0 := by
  simp [freqLimitedH2NormSq_def]

@[simp, grind =]
theorem freqLimitedH2Norm_same {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) (ω : ℝ) :
    freqLimitedH2Norm H ω ω = 0 := by
  simp [freqLimitedH2Norm_def]

private lemma trace_mul_conjTranspose_re_nonneg {m p : Type*} [Fintype m] [Fintype p]
    (M : Matrix m p ℂ) : 0 ≤ ((M * Mᴴ).trace).re := by
  change 0 ≤ (∑ i : m, (M * Mᴴ) i i).re
  have hsum : (∑ i : m, (M * Mᴴ) i i).re = ∑ i : m, ∑ j : p, Complex.normSq (M i j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Nonnegativity of `freqLimitedH2NormSq H ω₁ ω₂` for $\omega_1 \le \omega_2$. -/
theorem freqLimitedH2NormSq_nonneg {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) {ω₁ ω₂ : ℝ} (hω : ω₁ ≤ ω₂) :
    0 ≤ freqLimitedH2NormSq H ω₁ ω₂ :=
  mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg hω fun _ _ ↦ trace_mul_conjTranspose_re_nonneg _)

/-- Squaring `freqLimitedH2Norm` recovers `freqLimitedH2NormSq` whenever $\omega_1 \le \omega_2$. -/
theorem sq_freqLimitedH2Norm {m p : Type*} [Fintype m] [Fintype p]
    (H : ℂ → Matrix m p ℂ) {ω₁ ω₂ : ℝ} (hω : ω₁ ≤ ω₂) :
    freqLimitedH2Norm H ω₁ ω₂ ^ 2 = freqLimitedH2NormSq H ω₁ ω₂ :=
  Real.sq_sqrt (freqLimitedH2NormSq_nonneg H hω)

private lemma continuousOn_resolvent_imag {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} {ω₁ ω₂ : ℝ}
    (hunit : ∀ ν ∈ Set.uIcc ω₁ ω₂, IsUnit ((Complex.I * (ν : ℂ)) • E - A)) :
    ContinuousOn (fun ν : ℝ ↦ ((Complex.I * (ν : ℂ)) • E - A)⁻¹) (Set.uIcc ω₁ ω₂) := by
  intro ν hν
  have hdet_ne : ((Complex.I * (ν : ℂ)) • E - A).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hunit ν hν))
  have hlin : Continuous fun t : ℝ ↦ (Complex.I * (t : ℂ)) • E - A :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  have hinv_at : ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) ((Complex.I * (ν : ℂ)) • E - A) :=
    continuousAt_matrix_inv ((Complex.I * (ν : ℂ)) • E - A)
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne)
  exact (ContinuousAt.comp (g := fun M : Matrix n n ℂ ↦ M⁻¹)
    (f := fun t : ℝ ↦ (Complex.I * (t : ℂ)) • E - A) hinv_at hlin.continuousAt).continuousWithinAt

private def conjTransposeCLM {n : Type*} :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun X := Xᴴ
  map_add' X Y := conjTranspose_add X Y
  map_smul' _ X := by simp
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_matrix_trace {m : Type*} [Fintype m] :
    Continuous fun M : Matrix m m ℂ ↦ M.trace := by
  classical
  change Continuous fun M : Matrix m m ℂ ↦ ∑ i ∈ Finset.univ, M i i
  refine Finset.univ.induction (by simpa using continuous_const) fun i s hi ih ↦ ?_
  have hdiag : Continuous fun M : Matrix m m ℂ ↦ M i i :=
    (continuous_apply i).comp (continuous_apply i)
  simpa only [Finset.sum_insert hi, Pi.add_def] using hdiag.add ih

private def traceConjCtrlCLM {n m : Type*} [Fintype n] [Fintype m]
    (C : Matrix m n ℂ) : Matrix n n ℂ →L[ℝ] ℂ where
  toFun X := (C * X * Cᴴ).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' _ X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  cont := continuous_matrix_trace.comp
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

private def traceConjObsCLM {n p : Type*} [Fintype n] [Fintype p]
    (B : Matrix n p ℂ) : Matrix n n ℂ →L[ℝ] ℂ where
  toFun Y := (Bᴴ * Y * B).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  map_smul' _ Y := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, trace_smul]
  cont := continuous_matrix_trace.comp
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

/-- Squared frequency-limited $\mathcal{H}_{2,\omega}$-norm and Gramian trace duality for
`pencilTransfer E A B C` when $\imath \nu E - A$ is regular on
$\mathrm{uIcc}(\omega_1, \omega_2)$. -/
theorem freqLimitedH2NormSq_pencilTransfer_eq_trace {n p m : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype m] {E A : Matrix n n ℂ} (B : Matrix n p ℂ) (C : Matrix m n ℂ)
    {ω₁ ω₂ : ℝ} (hunit : ∀ ν ∈ Set.uIcc ω₁ ω₂, IsUnit ((Complex.I * (ν : ℂ)) • E - A)) :
    let Pω := freqLimitedCtrlGramian E A B ω₁ ω₂
    let Qω := freqLimitedObsGramian E A C ω₁ ω₂
    freqLimitedH2NormSq (pencilTransfer E A B C) ω₁ ω₂ = ((C * Pω * Cᴴ).trace).re ∧
      (C * Pω * Cᴴ).trace = (Bᴴ * Qω * B).trace := by
  intro Pω Qω
  have hR := continuousOn_resolvent_imag hunit
  have hR' := conjTransposeCLM.continuous.comp_continuousOn hR
  have hPcont : ContinuousOn (fun ν : ℝ ↦
      ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
        (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ) (Set.uIcc ω₁ ω₂) :=
    (hR.mul continuousOn_const).mul hR'
  have hfP : IntervalIntegrable _ volume ω₁ ω₂ := hPcont.intervalIntegrable
  have hfQ : IntervalIntegrable (fun ν : ℝ ↦
      (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
        ((Complex.I * (ν : ℂ)) • E - A)⁻¹) volume ω₁ ω₂ :=
    ((hR'.mul continuousOn_const).mul hR).intervalIntegrable
  have hpt : ∀ R : Matrix n n ℂ,
      (C * (R * (B * Bᴴ) * Rᴴ) * Cᴴ).trace = (Bᴴ * (Rᴴ * (Cᴴ * C) * R) * B).trace ∧
        (C * R * B * (C * R * B)ᴴ).trace = (C * (R * (B * Bᴴ) * Rᴴ) * Cᴴ).trace := fun R ↦ by
    have h1 : C * R * B * (C * R * B)ᴴ = C * (R * (B * Bᴴ) * Rᴴ) * Cᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h2 : (C * R * B * (C * R * B)ᴴ).trace = (Bᴴ * (Rᴴ * (Cᴴ * C) * R) * B).trace := by
      rw [Matrix.trace_mul_comm (C * R * B) (C * R * B)ᴴ]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    exact ⟨h1 ▸ h2, congrArg Matrix.trace h1⟩
  have hP_tr : (C * Pω * Cᴴ).trace =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ ν in ω₁..ω₂,
        (C * (((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
          (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ) * Cᴴ).trace := by
    simp only [Pω, freqLimitedCtrlGramian_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
    congr 1; exact ((traceConjCtrlCLM C).intervalIntegral_comp_comm hfP).symm
  have hQ_tr : (Bᴴ * Qω * B).trace =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ ν in ω₁..ω₂,
        (Bᴴ * ((((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
          ((Complex.I * (ν : ℂ)) • E - A)⁻¹) * B).trace := by
    simp only [Qω, freqLimitedObsGramian_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
    congr 1; exact ((traceConjObsCLM B).intervalIntegral_comp_comm hfQ).symm
  have h_eq : (C * Pω * Cᴴ).trace = (Bᴴ * Qω * B).trace := by
    rw [hP_tr, hQ_tr]; congr 1
    exact intervalIntegral.integral_congr fun ν _ ↦ (hpt (((Complex.I * (ν : ℂ)) • E - A)⁻¹)).1
  refine ⟨?_, h_eq⟩
  have hpi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have htr_int : IntervalIntegrable (fun ν : ℝ ↦ traceConjCtrlCLM C
      (((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
        (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ)) volume ω₁ ω₂ :=
    ((traceConjCtrlCLM C).continuous.comp_continuousOn hPcont).intervalIntegrable
  have hre : ((C * Pω * Cᴴ).trace).re =
      (2 * Real.pi)⁻¹ * ∫ ν in ω₁..ω₂,
        ((C * (((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
          (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ) * Cᴴ).trace).re := by
    rw [hP_tr, hpi, Complex.re_ofReal_mul]; congr 1
    exact (Complex.reCLM.intervalIntegral_comp_comm htr_int).symm
  rw [hre, freqLimitedH2NormSq_def]; congr 1
  exact intervalIntegral.integral_congr fun ν _ ↦ by
    rw [pencilTransfer_def, (hpt (((Complex.I * (ν : ℂ)) • E - A)⁻¹)).2]

/-- Squared frequency-limited $\mathcal{H}_{2,\omega}$-error trace identity: when `sys.D = red.D`
and both pencils $\imath \nu E - A$ and $\imath \nu \hat E - \hat A$ are invertible on
$\mathrm{uIcc}(\omega_1, \omega_2)$, the squared error norm equals both
`((ξ.C * Pξω * ξ.Cᴴ).trace).re` and `((ξ.Bᴴ * Qξω * ξ.B).trace).re`. -/
theorem freqLimitedH2NormSq_sub_transfer_eq_trace {n r p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℂ) (red : DescriptorRealization r p m ℂ)
    {ω₁ ω₂ : ℝ} (hD : sys.D = red.D)
    (hunit : ∀ ν ∈ Set.uIcc ω₁ ω₂,
      IsUnit ((Complex.I * (ν : ℂ)) • sys.E - sys.A) ∧
        IsUnit ((Complex.I * (ν : ℂ)) • red.E - red.A)) :
    let ξ := sys.errorRealization red
    let Pξω := freqLimitedCtrlGramian ξ.E ξ.A ξ.B ω₁ ω₂
    let Qξω := freqLimitedObsGramian ξ.E ξ.A ξ.C ω₁ ω₂
    freqLimitedH2NormSq (fun s ↦ sys.transfer s - red.transfer s) ω₁ ω₂ =
        ((ξ.C * Pξω * ξ.Cᴴ).trace).re ∧
      ((ξ.C * Pξω * ξ.Cᴴ).trace).re = ((ξ.Bᴴ * Qξω * ξ.B).trace).re := by
  intro ξ Pξω Qξω
  have hunit_ξ : ∀ ν ∈ Set.uIcc ω₁ ω₂, IsUnit ((Complex.I * (ν : ℂ)) • ξ.E - ξ.A) := by
    intro ν hν
    have hblk : (Complex.I * (ν : ℂ)) • ξ.E - ξ.A =
        fromBlocks ((Complex.I * (ν : ℂ)) • sys.E - sys.A) 0 0
          ((Complex.I * (ν : ℂ)) • red.E - red.A) := by
      ext x y; cases x <;> cases y <;> simp [ξ, fromBlocks]
    rw [hblk, isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, IsUnit.mul_iff]
    exact ⟨(isUnit_iff_isUnit_det _).mp (hunit ν hν).1,
      (isUnit_iff_isUnit_det _).mp (hunit ν hν).2⟩
  obtain ⟨hh2, htr⟩ := freqLimitedH2NormSq_pencilTransfer_eq_trace ξ.B ξ.C hunit_ξ
  have hdiff : freqLimitedH2NormSq (fun s ↦ sys.transfer s - red.transfer s) ω₁ ω₂ =
      freqLimitedH2NormSq (pencilTransfer ξ.E ξ.A ξ.B ξ.C) ω₁ ω₂ := by
    rw [freqLimitedH2NormSq_def, freqLimitedH2NormSq_def]; congr 1
    refine intervalIntegral.integral_congr fun ν hν ↦ ?_
    have herr := DescriptorRealization.transfer_errorRealization sys red
      (Complex.I * (ν : ℂ)) (hunit ν hν).1 (hunit ν hν).2
    have hξD : ξ.transfer (Complex.I * (ν : ℂ)) =
        pencilTransfer ξ.E ξ.A ξ.B ξ.C (Complex.I * (ν : ℂ)) := by
      rw [DescriptorRealization.transfer_def, DescriptorRealization.errorRealization_D,
        hD, sub_self, add_zero]
    change (((sys.transfer (Complex.I * (ν : ℂ)) - red.transfer (Complex.I * (ν : ℂ))) *
        (sys.transfer (Complex.I * (ν : ℂ)) - red.transfer (Complex.I * (ν : ℂ)))ᴴ).trace).re = _
    rw [← herr, hξD]
  exact ⟨hdiff.trans hh2, congrArg Complex.re htr⟩

/-- Unsquared frequency-limited $\mathcal{H}_{2,\omega}$-error norm trace characterization via the
error Gramians $P_{\Xi,\omega}$ and $Q_{\Xi,\omega}$. -/
theorem freqLimitedH2Norm_sub_transfer_eq_sqrt_trace {n r p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℂ) (red : DescriptorRealization r p m ℂ)
    {ω₁ ω₂ : ℝ} (hD : sys.D = red.D)
    (hunit : ∀ ν ∈ Set.uIcc ω₁ ω₂,
      IsUnit ((Complex.I * (ν : ℂ)) • sys.E - sys.A) ∧
        IsUnit ((Complex.I * (ν : ℂ)) • red.E - red.A)) :
    let ξ := sys.errorRealization red
    let Pξω := freqLimitedCtrlGramian ξ.E ξ.A ξ.B ω₁ ω₂
    let Qξω := freqLimitedObsGramian ξ.E ξ.A ξ.C ω₁ ω₂
    freqLimitedH2Norm (fun s ↦ sys.transfer s - red.transfer s) ω₁ ω₂ =
        Real.sqrt ((ξ.C * Pξω * ξ.Cᴴ).trace).re ∧
      freqLimitedH2Norm (fun s ↦ sys.transfer s - red.transfer s) ω₁ ω₂ =
        Real.sqrt ((ξ.Bᴴ * Qξω * ξ.B).trace).re := by
  intro ξ Pξω Qξω
  obtain ⟨h1, h2⟩ := freqLimitedH2NormSq_sub_transfer_eq_trace sys red hD hunit
  rw [freqLimitedH2Norm_def, h1]
  exact ⟨rfl, congrArg Real.sqrt h2⟩

/-! ### 3. Frequency-Limited Lyapunov Equations -/

private lemma resolvent_lyap_identity {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} {ν : ℝ}
    (hunit : IsUnit ((Complex.I * (ν : ℂ)) • E - A)) (M : Matrix n n ℂ) :
    let R := ((Complex.I * (ν : ℂ)) • E - A)⁻¹
    A * (R * M * Rᴴ) * Eᴴ + E * (R * M * Rᴴ) * Aᴴ + (E * R) * M + M * (E * R)ᴴ = 0 := by
  intro R
  have hdet : IsUnit ((Complex.I * (ν : ℂ)) • E - A).det := (isUnit_iff_isUnit_det _).mp hunit
  have hAR : A * R = (Complex.I * (ν : ℂ)) • (E * R) - 1 := by
    have h1 : (Complex.I * (ν : ℂ)) • (E * R) - A * R = 1 := by
      simpa only [Matrix.sub_mul, Matrix.smul_mul] using Matrix.mul_nonsing_inv _ hdet
    exact eq_sub_of_add_eq (add_comm (A * R) 1 ▸ (eq_add_of_sub_eq h1).symm)
  have hR'A' : Rᴴ * Aᴴ = (-(Complex.I * (ν : ℂ))) • (Rᴴ * Eᴴ) - 1 := by
    have hconj := congrArg Matrix.conjTranspose hAR
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul] at hconj
    simpa only [mul_comm (ν : ℂ) Complex.I] using hconj
  calc A * (R * M * Rᴴ) * Eᴴ + E * (R * M * Rᴴ) * Aᴴ + (E * R) * M + M * (E * R)ᴴ
      = ((Complex.I * (ν : ℂ)) • (E * R) - 1) * M * (Rᴴ * Eᴴ) +
          (E * R) * M * ((-(Complex.I * (ν : ℂ))) • (Rᴴ * Eᴴ) - 1) +
          (E * R) * M + M * (Rᴴ * Eᴴ) := by
          simp only [Matrix.mul_assoc, conjTranspose_mul, ← hAR, ← hR'A']
    _ = 0 := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, neg_smul, Matrix.mul_neg]; abel

private lemma dual_resolvent_lyap_identity {n : Type*} [Fintype n] [DecidableEq n]
    {E A : Matrix n n ℂ} {ν : ℝ}
    (hunit : IsUnit ((Complex.I * (ν : ℂ)) • E - A)) (M : Matrix n n ℂ) :
    let R := ((Complex.I * (ν : ℂ)) • E - A)⁻¹
    Aᴴ * (Rᴴ * M * R) * E + Eᴴ * (Rᴴ * M * R) * A + (R * E)ᴴ * M + M * (R * E) = 0 := by
  intro R
  have hpen : (Complex.I * ((-ν : ℝ) : ℂ)) • Eᴴ - Aᴴ = ((Complex.I * (ν : ℂ)) • E - A)ᴴ := by
    simp [conjTranspose_sub, conjTranspose_smul, mul_comm]
  have hu' : IsUnit ((Complex.I * ((-ν : ℝ) : ℂ)) • Eᴴ - Aᴴ) := by
    rw [hpen, isUnit_iff_isUnit_det, det_conjTranspose]
    exact (((isUnit_iff_isUnit_det _).mp hunit).map (starRingEnd ℂ))
  have hid := resolvent_lyap_identity hu' M
  dsimp only at hid
  have hR' : ((Complex.I * ((-ν : ℝ) : ℂ)) • Eᴴ - Aᴴ)⁻¹ = Rᴴ := by
    rw [hpen, ← conjTranspose_nonsing_inv]
  have hER : Eᴴ * Rᴴ = (R * E)ᴴ := (conjTranspose_mul R E).symm
  simpa only [hR', hER, conjTranspose_conjTranspose] using hid

private def ctrlLyapOpCLM {n : Type*} [Fintype n]
    (E A : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun X := A * X * Eᴴ + E * X * Aᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  cont := ((continuous_const.mul continuous_id).mul continuous_const).add
    ((continuous_const.mul continuous_id).mul continuous_const)

private lemma ctrlLyapOpCLM_apply {n : Type*} [Fintype n]
    (E A X : Matrix n n ℂ) : ctrlLyapOpCLM E A X = A * X * Eᴴ + E * X * Aᴴ := rfl

private def hermRightMulCLM {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun Y := Y * M + M * Yᴴ
  map_add' X Y := by simp only [Matrix.add_mul, conjTranspose_add, Matrix.mul_add]; abel
  map_smul' _ Y := by
    simp only [RingHom.id_apply, Matrix.smul_mul, conjTranspose_smul, star_trivial,
      Matrix.mul_smul, smul_add]
  cont := (continuous_id.mul continuous_const).add
    (continuous_const.mul conjTransposeCLM.continuous)

private lemma hermRightMulCLM_apply {n : Type*} [Fintype n]
    (M Y : Matrix n n ℂ) : hermRightMulCLM M Y = Y * M + M * Yᴴ := rfl

private def hermLeftMulCLM {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun Y := Yᴴ * M + M * Y
  map_add' X Y := by simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' _ Y := by
    simp only [RingHom.id_apply, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_add]
  cont := (conjTransposeCLM.continuous.mul continuous_const).add
    (continuous_const.mul continuous_id)

private lemma hermLeftMulCLM_apply {n : Type*} [Fintype n]
    (M Y : Matrix n n ℂ) : hermLeftMulCLM M Y = Yᴴ * M + M * Y := rfl

private lemma integral_lyap_clm_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (L₁ L₂ : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) {f₁ f₂ : ℝ → Matrix n n ℂ} {ω₁ ω₂ : ℝ}
    (hc₁ : ContinuousOn f₁ (Set.uIcc ω₁ ω₂)) (hc₂ : ContinuousOn f₂ (Set.uIcc ω₁ ω₂))
    (hpt : ∀ ν ∈ Set.uIcc ω₁ ω₂, L₁ (f₁ ν) + L₂ (f₂ ν) = 0) :
    L₁ (∫ ν in ω₁..ω₂, f₁ ν) + L₂ (∫ ν in ω₁..ω₂, f₂ ν) = 0 := by
  have hf₁ : IntervalIntegrable f₁ volume ω₁ ω₂ := hc₁.intervalIntegrable
  have hf₂ : IntervalIntegrable f₂ volume ω₁ ω₂ := hc₂.intervalIntegrable
  have i1 : IntervalIntegrable (fun ν ↦ L₁ (f₁ ν)) volume ω₁ ω₂ :=
    (L₁.continuous.comp_continuousOn hc₁).intervalIntegrable
  have i2 : IntervalIntegrable (fun ν ↦ L₂ (f₂ ν)) volume ω₁ ω₂ :=
    (L₂.continuous.comp_continuousOn hc₂).intervalIntegrable
  rw [← L₁.intervalIntegral_comp_comm hf₁, ← L₂.intervalIntegral_comp_comm hf₂,
    ← intervalIntegral.integral_add i1 i2, intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_zero]

/-- Frequency-limited controllability Lyapunov equation: whenever $\imath \nu E - A$ is invertible
for all $\nu \in \mathrm{uIcc}(\omega_1, \omega_2)$, `Pω := freqLimitedCtrlGramian E A B ω₁ ω₂` and
`Bω := freqLimitedFilterLeft E A ω₁ ω₂` satisfy
$A P_\omega E^\mathrm{H} + E P_\omega A^\mathrm{H}
+ B_\omega (B B^\mathrm{H}) + (B B^\mathrm{H}) B_\omega^\mathrm{H} = 0$. -/
theorem freqLimitedCtrlGramian_lyap {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {E A : Matrix n n ℂ} (B : Matrix n p ℂ) {ω₁ ω₂ : ℝ}
    (hunit : ∀ ν ∈ Set.uIcc ω₁ ω₂, IsUnit ((Complex.I * (ν : ℂ)) • E - A)) :
    let Pω := freqLimitedCtrlGramian E A B ω₁ ω₂
    let Bω := freqLimitedFilterLeft E A ω₁ ω₂
    A * Pω * Eᴴ + E * Pω * Aᴴ + Bω * (B * Bᴴ) + (B * Bᴴ) * Bωᴴ = 0 := by
  intro Pω Bω
  have hR := continuousOn_resolvent_imag hunit
  have hstar_pi : star ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by simp
  have hlhs : A * Pω * Eᴴ + E * Pω * Aᴴ + Bω * (B * Bᴴ) + (B * Bᴴ) * Bωᴴ =
      ((2 * Real.pi : ℂ)⁻¹) •
        (ctrlLyapOpCLM E A (∫ ν in ω₁..ω₂,
          ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
            (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ) +
         hermRightMulCLM (B * Bᴴ)
           (∫ ν in ω₁..ω₂, E * ((Complex.I * (ν : ℂ)) • E - A)⁻¹)) := by
    simp only [Pω, Bω, freqLimitedCtrlGramian_def, freqLimitedFilterLeft_def,
      ctrlLyapOpCLM_apply, hermRightMulCLM_apply, conjTranspose_smul, hstar_pi,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, add_assoc]
  have hz := integral_lyap_clm_eq_zero (ctrlLyapOpCLM E A) (hermRightMulCLM (B * Bᴴ))
    (f₁ := fun ν : ℝ ↦ ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * (B * Bᴴ) *
      (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ)
    (f₂ := fun ν : ℝ ↦ E * ((Complex.I * (ν : ℂ)) • E - A)⁻¹)
    ((hR.mul continuousOn_const).mul (conjTransposeCLM.continuous.comp_continuousOn hR))
    (continuousOn_const.mul hR) fun ν hν ↦ by
      simp only [ctrlLyapOpCLM_apply, hermRightMulCLM_apply]
      simpa only [add_assoc] using resolvent_lyap_identity (hunit ν hν) (B * Bᴴ)
  rw [hlhs, hz, smul_zero]

/-- Frequency-limited observability Lyapunov equation: whenever $\imath \nu E - A$ is invertible
for all $\nu \in \mathrm{uIcc}(\omega_1, \omega_2)$, `Qω := freqLimitedObsGramian E A C ω₁ ω₂` and
`Cω := freqLimitedFilterRight E A ω₁ ω₂` satisfy
$A^\mathrm{H} Q_\omega E + E^\mathrm{H} Q_\omega A
+ C_\omega^\mathrm{H} (C^\mathrm{H} C) + (C^\mathrm{H} C) C_\omega = 0$. -/
theorem freqLimitedObsGramian_lyap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {E A : Matrix n n ℂ} (C : Matrix m n ℂ) {ω₁ ω₂ : ℝ}
    (hunit : ∀ ν ∈ Set.uIcc ω₁ ω₂, IsUnit ((Complex.I * (ν : ℂ)) • E - A)) :
    let Qω := freqLimitedObsGramian E A C ω₁ ω₂
    let Cω := freqLimitedFilterRight E A ω₁ ω₂
    Aᴴ * Qω * E + Eᴴ * Qω * A + Cωᴴ * (Cᴴ * C) + (Cᴴ * C) * Cω = 0 := by
  intro Qω Cω
  have hR := continuousOn_resolvent_imag hunit
  have hstar_pi : star ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by simp
  have hlhs : Aᴴ * Qω * E + Eᴴ * Qω * A + Cωᴴ * (Cᴴ * C) + (Cᴴ * C) * Cω =
      ((2 * Real.pi : ℂ)⁻¹) •
        (ctrlLyapOpCLM Eᴴ Aᴴ (∫ ν in ω₁..ω₂,
          (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
            ((Complex.I * (ν : ℂ)) • E - A)⁻¹) +
         hermLeftMulCLM (Cᴴ * C)
           (∫ ν in ω₁..ω₂, ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * E)) := by
    simp only [Qω, Cω, freqLimitedObsGramian_def, freqLimitedFilterRight_def,
      ctrlLyapOpCLM_apply, hermLeftMulCLM_apply, conjTranspose_conjTranspose,
      conjTranspose_smul, hstar_pi, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_assoc]
  have hz := integral_lyap_clm_eq_zero (ctrlLyapOpCLM Eᴴ Aᴴ) (hermLeftMulCLM (Cᴴ * C))
    (f₁ := fun ν : ℝ ↦ (((Complex.I * (ν : ℂ)) • E - A)⁻¹)ᴴ * (Cᴴ * C) *
      ((Complex.I * (ν : ℂ)) • E - A)⁻¹)
    (f₂ := fun ν : ℝ ↦ ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * E)
    (((conjTransposeCLM.continuous.comp_continuousOn hR).mul continuousOn_const).mul hR)
    (hR.mul continuousOn_const) fun ν hν ↦ by
      simp only [ctrlLyapOpCLM_apply, hermLeftMulCLM_apply, conjTranspose_conjTranspose]
      simpa only [add_assoc] using dual_resolvent_lyap_identity (hunit ν hν) (Cᴴ * C)
  rw [hlhs, hz, smul_zero]

end FrequencyLimitedGramiansAndNorm

/-! ### 4. Frequency-Limited Error-System Block Splitting -/

section FrequencyLimitedBlockSplitting

variable {n r p m R : Type*} [Fintype n] [Fintype r] [CommRing R] [StarRing R]

/-- Frequency-limited controllability Lyapunov block decomposition for the error realization of
`sys` and `DescriptorRealization.std Ahat Bhat Chat Dhat`. -/
theorem errorRealization_freqLimited_ctrlLyap_iff [Fintype p] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (Pω : Matrix n n R) (Mω : Matrix n r R) (Phatω : Matrix r r R)
    (Bω : Matrix n n R) (Bhatω : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Pξ := fromBlocks Pω Mω Mωᴴ Phatω
    let Bξω := fromBlocks Bω 0 0 Bhatω
    ξ.A * Pξ * ξ.Eᴴ + ξ.E * Pξ * ξ.Aᴴ + Bξω * (ξ.B * ξ.Bᴴ) + (ξ.B * ξ.Bᴴ) * Bξωᴴ = 0 ↔
      (sys.A * Pω * sys.Eᴴ + sys.E * Pω * sys.Aᴴ +
        Bω * (sys.B * sys.Bᴴ) + (sys.B * sys.Bᴴ) * Bωᴴ = 0) ∧
      (Ahat * Phatω + Phatω * Ahatᴴ +
        Bhatω * (Bhat * Bhatᴴ) + (Bhat * Bhatᴴ) * Bhatωᴴ = 0) ∧
      (sys.A * Mω + sys.E * Mω * Ahatᴴ +
        Bω * (sys.B * Bhatᴴ) + (sys.B * Bhatᴴ) * Bhatωᴴ = 0) := by
  intro ξ Pξ Bξω
  have hE' : ξ.Eᴴ = fromBlocks sys.Eᴴ 0 0 (1 : Matrix r r R) := by
    simp [ξ, fromBlocks_conjTranspose]
  have hA' : ξ.Aᴴ = fromBlocks sys.Aᴴ 0 0 Ahatᴴ := by simp [ξ, fromBlocks_conjTranspose]
  have hB' : Bξωᴴ = fromBlocks Bωᴴ 0 0 Bhatωᴴ := by simp [Bξω, fromBlocks_conjTranspose]
  have hBB := DescriptorRealization.errorRealization_B_mul_conjTranspose sys
    (DescriptorRealization.std Ahat Bhat Chat Dhat)
  have hlhs :
      ξ.A * Pξ * ξ.Eᴴ + ξ.E * Pξ * ξ.Aᴴ + Bξω * (ξ.B * ξ.Bᴴ) + (ξ.B * ξ.Bᴴ) * Bξωᴴ =
      fromBlocks
        (sys.A * Pω * sys.Eᴴ + sys.E * Pω * sys.Aᴴ +
          Bω * (sys.B * sys.Bᴴ) + (sys.B * sys.Bᴴ) * Bωᴴ)
        (sys.A * Mω + sys.E * Mω * Ahatᴴ +
          Bω * (sys.B * Bhatᴴ) + (sys.B * Bhatᴴ) * Bhatωᴴ)
        (Ahat * Mωᴴ * sys.Eᴴ + Mωᴴ * sys.Aᴴ +
          Bhatω * (Bhat * sys.Bᴴ) + (Bhat * sys.Bᴴ) * Bωᴴ)
        (Ahat * Phatω + Phatω * Ahatᴴ +
          Bhatω * (Bhat * Bhatᴴ) + (Bhat * Bhatᴴ) * Bhatωᴴ) := by
    rw [hE', hA', hB', hBB]
    simp only [ξ, Pξ, Bξω, DescriptorRealization.errorRealization_A,
      DescriptorRealization.errorRealization_E, DescriptorRealization.std_A,
      DescriptorRealization.std_B, DescriptorRealization.std_E, fromBlocks_multiply,
      fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul]
  rw [hlhs, ← fromBlocks_zero, fromBlocks_inj]
  have hsym : Ahat * Mωᴴ * sys.Eᴴ + Mωᴴ * sys.Aᴴ +
      Bhatω * (Bhat * sys.Bᴴ) + (Bhat * sys.Bᴴ) * Bωᴴ =
      (sys.A * Mω + sys.E * Mω * Ahatᴴ +
        Bω * (sys.B * Bhatᴴ) + (sys.B * Bhatᴴ) * Bhatωᴴ)ᴴ := by
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    abel
  exact ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨h11, h22, h12⟩,
    fun ⟨h11, h22, h12⟩ ↦ ⟨h11, h12, by rw [hsym, h12, conjTranspose_zero], h22⟩⟩

/-- Frequency-limited observability Lyapunov block decomposition for the error realization of
`sys` and `DescriptorRealization.std Ahat Bhat Chat Dhat`. -/
theorem errorRealization_freqLimited_obsLyap_iff [Fintype m] [DecidableEq r]
    (sys : DescriptorRealization n p m R) (Ahat : Matrix r r R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Dhat : Matrix m p R)
    (Qω : Matrix n n R) (Nω : Matrix n r R) (Qhatω : Matrix r r R)
    (Cω : Matrix n n R) (Chatω : Matrix r r R) :
    let ξ := sys.errorRealization (DescriptorRealization.std Ahat Bhat Chat Dhat)
    let Qξ := fromBlocks Qω Nω Nωᴴ Qhatω
    let Cξω := fromBlocks Cω 0 0 Chatω
    ξ.Aᴴ * Qξ * ξ.E + ξ.Eᴴ * Qξ * ξ.A + Cξωᴴ * (ξ.Cᴴ * ξ.C) + (ξ.Cᴴ * ξ.C) * Cξω = 0 ↔
      (sys.Aᴴ * Qω * sys.E + sys.Eᴴ * Qω * sys.A +
        Cωᴴ * (sys.Cᴴ * sys.C) + (sys.Cᴴ * sys.C) * Cω = 0) ∧
      (Ahatᴴ * Qhatω + Qhatω * Ahat +
        Chatωᴴ * (Chatᴴ * Chat) + (Chatᴴ * Chat) * Chatω = 0) ∧
      (sys.Aᴴ * Nω + sys.Eᴴ * Nω * Ahat -
        Cωᴴ * (sys.Cᴴ * Chat) - (sys.Cᴴ * Chat) * Chatω = 0) := by
  intro ξ Qξ Cξω
  have hE' : ξ.Eᴴ = fromBlocks sys.Eᴴ 0 0 (1 : Matrix r r R) := by
    simp [ξ, fromBlocks_conjTranspose]
  have hA' : ξ.Aᴴ = fromBlocks sys.Aᴴ 0 0 Ahatᴴ := by simp [ξ, fromBlocks_conjTranspose]
  have hC' : Cξωᴴ = fromBlocks Cωᴴ 0 0 Chatωᴴ := by simp [Cξω, fromBlocks_conjTranspose]
  have hCC := DescriptorRealization.errorRealization_conjTranspose_C_mul sys
    (DescriptorRealization.std Ahat Bhat Chat Dhat)
  have hlhs :
      ξ.Aᴴ * Qξ * ξ.E + ξ.Eᴴ * Qξ * ξ.A + Cξωᴴ * (ξ.Cᴴ * ξ.C) + (ξ.Cᴴ * ξ.C) * Cξω =
      fromBlocks
        (sys.Aᴴ * Qω * sys.E + sys.Eᴴ * Qω * sys.A +
          Cωᴴ * (sys.Cᴴ * sys.C) + (sys.Cᴴ * sys.C) * Cω)
        (sys.Aᴴ * Nω + sys.Eᴴ * Nω * Ahat -
          Cωᴴ * (sys.Cᴴ * Chat) - (sys.Cᴴ * Chat) * Chatω)
        (Ahatᴴ * Nωᴴ * sys.E + Nωᴴ * sys.A -
          Chatωᴴ * (Chatᴴ * sys.C) - (Chatᴴ * sys.C) * Cω)
        (Ahatᴴ * Qhatω + Qhatω * Ahat +
          Chatωᴴ * (Chatᴴ * Chat) + (Chatᴴ * Chat) * Chatω) := by
    rw [hE', hA', hC', hCC]
    simp only [ξ, Qξ, Cξω, DescriptorRealization.errorRealization_A,
      DescriptorRealization.errorRealization_E, DescriptorRealization.std_A,
      DescriptorRealization.std_C, DescriptorRealization.std_E, fromBlocks_multiply,
      fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero, sub_eq_add_neg]
  rw [hlhs, ← fromBlocks_zero, fromBlocks_inj]
  have hsym : Ahatᴴ * Nωᴴ * sys.E + Nωᴴ * sys.A -
      Chatωᴴ * (Chatᴴ * sys.C) - (Chatᴴ * sys.C) * Cω =
      (sys.Aᴴ * Nω + sys.Eᴴ * Nω * Ahat -
        Cωᴴ * (sys.Cᴴ * Chat) - (sys.Cᴴ * Chat) * Chatω)ᴴ := by
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
    abel
  exact ⟨fun ⟨h11, h12, _, h22⟩ ↦ ⟨h11, h22, h12⟩,
    fun ⟨h11, h22, h12⟩ ↦ ⟨h11, h12, by rw [hsym, h12, conjTranspose_zero], h22⟩⟩

end FrequencyLimitedBlockSplitting

end Papers.arxiv_2101_04566
