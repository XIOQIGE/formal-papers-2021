module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, S.
   Serra-Capizzano, C. Tablino-Possio, "Fine spectral estimates with applications to the
   optimally fast solution of large FDE linear systems", arXiv:2112.02681,
   https://arxiv.org/abs/2112.02681. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2112_02681.Symbol

/-!
# Simple-Loop Toeplitz Test Vector and Kernel Estimates (`arXiv:2112.02681`)

This module formalizes the simple-loop test vector, exact minimum eigenvalue of the discrete
1D Dirichlet Laplacian Toeplitz matrix $T_n(a)$, trigonometric-polynomial eigenfunction $\psi_1$,
and rescaled kernel estimates from Section 2 of M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and
C. Tablino-Possio, *Fine spectral estimates with applications to the optimally fast solution of
large FDE linear systems* (`FirstEigenvaluePP.tex`, lines 248–263
and 299–304):

1. **Laplacian symbol and matrix `SpectralFDE.aSymbol`, `SpectralFDE.taMatrix`**:
   $a(\theta) = 4 \sin^2(\theta / 2) = -e^{-i\theta} + 2 - e^{i\theta}$ and its $n \times n$
   symmetric positive-definite tridiagonal Toeplitz matrix $T_n(a)$.
2. **Simple-loop test vector and exact spectrum**:
   shift $s_n = \pi / (n + 1)$, normalization
   $c_n = (n + 1) \sin(s_n) / \sqrt{2} \to \pi / \sqrt{2}$, unit eigenvector
   `SpectralFDE.simpleLoopVec` with $\lambda_{\min}(T_n(a)) = 4 \sin^2(s_n / 2)$
   (`SpectralFDE.minEigenvalue_taMatrix_eq`).
3. **Trigonometric-polynomial eigenfunction `SpectralFDE.psiOne`**:
   $\psi_1(\theta) = -e^{i\theta} P_w(\theta)$ with $\|\psi_1\|_{L^2(\mathbb{T})} = 1$
   (`SpectralFDE.parseval_psiOne`) and the closed-form formula `SpectralFDE.psiOne_eq_formula`.
4. **Rescaled kernel `SpectralFDE.simpleLoopKernel` and limit kernel
   `SpectralFDE.simpleLoopLimitKernel`**:
   exact value $1/2$ at $u = \pi$, integral $\int_0^{(n+1)\pi} K_n(u)\,du = \pi$, uniform
   `Real.sinc`-regularized formula (`SpectralFDE.simpleLoopKernel_eq_sinc`), $O((1 + u^4)^{-1})$
   polynomial tail bound, pointwise convergence, and quantitative $O((n+1)^{-2}(1+u^2)^{-1})$
   upper discrepancy bound (`SpectralFDE.simpleLoopKernel_sub_limit_le`).

## Main declarations

- **Symbol & matrix**: `SpectralFDE.aSymbol` (`_def`, `_apply`, `_neg`, `_nonneg`),
  `SpectralFDE.continuous_aSymbol`, `SpectralFDE.intervalIntegrable_aSymbol`,
  `SpectralFDE.aSymbol_eq_laurent`, `SpectralFDE.taMatrix` (`_def`, `_apply`),
  `SpectralFDE.taMatrix_eq_tridiag`, `SpectralFDE.isSymm_taMatrix`,
  `SpectralFDE.isHermitian_taMatrix`, `SpectralFDE.posDef_taMatrix`.
- **Shift, constant & test vector**: `SpectralFDE.simpleLoopShift` (`_def`, `_pos`, `_lt_pi`),
  `SpectralFDE.cnConst` (`_def`, `_eq_mul_sinc`, `_pos`, `_nonneg`, `_le`),
  `SpectralFDE.tendsto_cnConst`, `SpectralFDE.simpleLoopVec` (`_def`, `_apply`, `_pos`,
  `_dotProduct_self`), `SpectralFDE.taMatrix_mulVec_simpleLoopVec`,
  `SpectralFDE.minEigenvalue_taMatrix_eq`.
- **Eigenfunction & kernels**: `SpectralFDE.psiOne` (`_def`, `_apply`),
  `SpectralFDE.continuous_psiOne`, `SpectralFDE.norm_psiOne_eq_norm_trigPoly`,
  `SpectralFDE.norm_psiOne_neg`, `SpectralFDE.parseval_psiOne`, `SpectralFDE.psiOne_eq_formula`,
  `SpectralFDE.simpleLoopKernel` (`_def`, `_apply`, `_nonneg`, `_at_pi`),
  `SpectralFDE.continuous_simpleLoopKernel`, `SpectralFDE.integral_simpleLoopKernel_eq_pi`,
  `SpectralFDE.simpleLoopLimitKernel` (`_def`, `_apply`, `_nonneg`, `_at_pi`, `_eq_div`),
  `SpectralFDE.continuousOn_simpleLoopLimitKernel`, `SpectralFDE.simpleLoopKernel_eq_sinc`,
  `SpectralFDE.simpleLoopKernel_eq_limit_mul_sinc`,
  `SpectralFDE.simpleLoopLimitKernel_le_const_div_one_add_pow_four`,
  `SpectralFDE.simpleLoopKernel_le_const_div_one_add_pow_four`,
  `SpectralFDE.tendsto_simpleLoopKernel`, `SpectralFDE.simpleLoopKernel_sub_limit_le`,
  `SpectralFDE.taMatrix_two_witness`.

## Source correspondence

`FirstEigenvaluePP.tex`, Section 2 (`\label{sc:setting-sol}`):
- Line 249: `SpectralFDE.aSymbol`, `SpectralFDE.aSymbol_eq_laurent`, `SpectralFDE.taMatrix`.
- Lines 254–257 (`\label{eq:lapsi}`): `SpectralFDE.simpleLoopShift`, `SpectralFDE.cnConst`,
  `SpectralFDE.simpleLoopVec`, `SpectralFDE.minEigenvalue_taMatrix_eq`, `SpectralFDE.psiOne`,
  `SpectralFDE.psiOne_eq_formula`, `SpectralFDE.parseval_psiOne`.
- Lines 299–304 (`\label{eq:cnotn}`): `SpectralFDE.simpleLoopKernel`,
  `SpectralFDE.simpleLoopLimitKernel`, `SpectralFDE.tendsto_cnConst`,
  `SpectralFDE.tendsto_simpleLoopKernel`, and quantitative kernel decay/discrepancy estimates.

-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2112_02681

/-! ### Discrete Laplacian Symbol `aSymbol` -/

section ASymbol

/-- The discrete 1D Dirichlet Laplacian generating symbol `a(θ) = 4 * sin (θ / 2) ^ 2`. -/
noncomputable def aSymbol (θ : ℝ) : ℝ := 4 * Real.sin (θ / 2) ^ 2

/-- Definitional expansion of `SpectralFDE.aSymbol`. -/
theorem aSymbol_def (θ : ℝ) : aSymbol θ = 4 * Real.sin (θ / 2) ^ 2 := rfl

/-- Evaluation formula for `SpectralFDE.aSymbol`. -/
@[simp, grind =]
theorem aSymbol_apply (θ : ℝ) : aSymbol θ = 4 * Real.sin (θ / 2) ^ 2 := rfl

/-- `aSymbol` is an even function of `θ`. -/
theorem aSymbol_neg (θ : ℝ) : aSymbol (-θ) = aSymbol θ := by
  simp only [aSymbol_def, neg_div, Real.sin_neg, neg_sq]

/-- `aSymbol` takes nonnegative values everywhere. -/
theorem aSymbol_nonneg (θ : ℝ) : 0 ≤ aSymbol θ := by rw [aSymbol_def]; positivity

/-- `aSymbol` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_aSymbol : Continuous aSymbol := by
  rw [show aSymbol = fun θ ↦ 4 * Real.sin (θ / 2) ^ 2 from funext aSymbol_def]
  fun_prop

/-- `aSymbol` is interval integrable on every interval `a..b`. -/
theorem intervalIntegrable_aSymbol (a b : ℝ) : IntervalIntegrable aSymbol volume a b :=
  continuous_aSymbol.intervalIntegrable a b

/-- Laurent-polynomial form `-(e^{iθ})⁻¹ + 2 - e^{iθ} = aSymbol θ` for `θ : ℝ`. -/
theorem aSymbol_eq_laurent (θ : ℝ) :
    -(Complex.exp (Complex.I * θ))⁻¹ + 2 - Complex.exp (Complex.I * θ) = (aSymbol θ : ℂ) := by
  rw [← Complex.exp_neg, show Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I by ring,
    show -(((θ : ℝ) : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hsq : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [aSymbol_def, hsq]
  push_cast
  ring

end ASymbol

/-! ### Discrete Laplacian Toeplitz Matrix `taMatrix` -/

section TaMatrix

/-- The `n × n` real symmetric Toeplitz matrix `T_n(aSymbol)`. -/
noncomputable def taMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.realToeplitzSymbol n aSymbol

/-- Definitional expansion of `SpectralFDE.taMatrix`. -/
theorem taMatrix_def (n : ℕ) : taMatrix n = Matrix.realToeplitzSymbol n aSymbol := rfl

/-- Entry formula for `SpectralFDE.taMatrix`. -/
@[simp, grind =]
theorem taMatrix_apply (n : ℕ) (i j : Fin n) :
    taMatrix n i j =
      (2 * Real.pi)⁻¹ *
        ∫ θ in -Real.pi..Real.pi, aSymbol θ * Real.cos (((i : ℝ) - (j : ℝ)) * θ) := by
  rw [taMatrix_def, Matrix.realToeplitzSymbol_apply]

/-- Tridiagonal entry formula for `taMatrix n` (diagonal `2`, off-diagonal `-1`). -/
theorem taMatrix_eq_tridiag (n : ℕ) (i j : Fin n) :
    taMatrix n i j =
      if i = j then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 := by
  rw [taMatrix_def, (show aSymbol = fun θ ↦ 4 * Real.sin (θ / 2) ^ 2 from funext aSymbol_def)]
  exact Matrix.realToeplitzSymbol_four_mul_sin_sq_half n i j

/-- `taMatrix n` is real symmetric. -/
theorem isSymm_taMatrix (n : ℕ) : (taMatrix n).IsSymm := by
  rw [taMatrix_def]; exact Matrix.isSymm_realToeplitzSymbol n aSymbol

/-- `taMatrix n` is Hermitian. -/
theorem isHermitian_taMatrix (n : ℕ) : (taMatrix n).IsHermitian := by
  rw [taMatrix_def]; exact Matrix.isHermitian_realToeplitzSymbol n aSymbol

/-- For every `n : ℕ`, `taMatrix n` is positive definite. -/
theorem posDef_taMatrix (n : ℕ) : (taMatrix n).PosDef := by
  rw [taMatrix_def]
  refine Matrix.posDef_realToeplitzSymbol_of_nonneg_of_continuous_pos
    continuous_aSymbol.continuousOn (fun θ _ ↦ aSymbol_nonneg θ) ?_
  refine ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
  rw [aSymbol_def, Real.sin_pi_div_two]
  norm_num

end TaMatrix

/-! ### Simple-Loop Shift `simpleLoopShift` and Normalization `cnConst` -/

section ShiftAndConstant

/-- The simple-loop frequency shift `s_n = π / (n + 1)`. -/
noncomputable def simpleLoopShift (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 1)

/-- Definitional expansion of `SpectralFDE.simpleLoopShift`. -/
theorem simpleLoopShift_def (n : ℕ) : simpleLoopShift n = Real.pi / ((n : ℝ) + 1) := rfl

/-- `simpleLoopShift n` is strictly positive for all `n : ℕ`. -/
theorem simpleLoopShift_pos (n : ℕ) : 0 < simpleLoopShift n := by
  rw [simpleLoopShift_def]; positivity

/-- For `n ≥ 1`, `simpleLoopShift n < π`. -/
theorem simpleLoopShift_lt_pi (n : ℕ) [NeZero n] : simpleLoopShift n < Real.pi := by
  rw [simpleLoopShift_def]
  have h1 : (1 : ℝ) < (n : ℝ) + 1 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    linarith
  exact div_lt_self Real.pi_pos h1

private lemma simpleLoopShift_le_pi_div_two (n : ℕ) [NeZero n] :
    simpleLoopShift n ≤ Real.pi / 2 := by
  rw [simpleLoopShift_def]
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    linarith
  exact div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two h2

/-- The normalization constant `c_n = (n + 1) * sin (simpleLoopShift n) / √2`. -/
noncomputable def cnConst (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * Real.sin (simpleLoopShift n) / Real.sqrt 2

/-- Definitional expansion of `SpectralFDE.cnConst`. -/
theorem cnConst_def (n : ℕ) :
    cnConst n = ((n : ℝ) + 1) * Real.sin (simpleLoopShift n) / Real.sqrt 2 := rfl

/-- `Real.sinc` expression `cnConst n = (π / √2) * Real.sinc (simpleLoopShift n)`. -/
theorem cnConst_eq_mul_sinc (n : ℕ) :
    cnConst n = (Real.pi / Real.sqrt 2) * Real.sinc (simpleLoopShift n) := by
  have hs_ne : simpleLoopShift n ≠ 0 := (simpleLoopShift_pos n).ne'
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [cnConst_def, Real.sinc_of_ne_zero hs_ne, simpleLoopShift_def]
  field_simp [hn_ne, Real.pi_ne_zero]

/-- For `n ≥ 1`, `cnConst n` is strictly positive. -/
theorem cnConst_pos (n : ℕ) [NeZero n] : 0 < cnConst n := by
  rw [cnConst_def]
  have hsin : 0 < Real.sin (simpleLoopShift n) :=
    Real.sin_pos_of_pos_of_lt_pi (simpleLoopShift_pos n) (simpleLoopShift_lt_pi n)
  positivity

/-- `cnConst n` is nonnegative for all `n : ℕ`. -/
theorem cnConst_nonneg (n : ℕ) : 0 ≤ cnConst n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cnConst_def, simpleLoopShift_def]
  · have := NeZero.mk hn
    exact (cnConst_pos n).le

/-- Uniform upper bound `cnConst n ≤ π / √2` for all `n : ℕ`. -/
theorem cnConst_le (n : ℕ) : cnConst n ≤ Real.pi / Real.sqrt 2 := by
  rw [cnConst_eq_mul_sinc]
  exact mul_le_of_le_one_right (by positivity) (Real.sinc_le_one _)

/-- Convergence `cnConst n → π / √2` as `n → ∞`. -/
theorem tendsto_cnConst : Filter.Tendsto cnConst Filter.atTop (nhds (Real.pi / Real.sqrt 2)) := by
  have hshift : Filter.Tendsto simpleLoopShift Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    rw [show simpleLoopShift = fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1) from funext simpleLoopShift_def]
    exact tendsto_const_nhds.div_atTop hadd
  have hsinc : Filter.Tendsto (fun n ↦ Real.sinc (simpleLoopShift n)) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.sinc_zero] using
      (Real.continuous_sinc.continuousAt.tendsto).comp hshift
  have hmul :
      Filter.Tendsto (fun n ↦ (Real.pi / Real.sqrt 2) * Real.sinc (simpleLoopShift n))
        Filter.atTop (nhds ((Real.pi / Real.sqrt 2) * 1)) :=
    tendsto_const_nhds.mul hsinc
  rw [mul_one] at hmul
  exact hmul.congr fun n ↦ (cnConst_eq_mul_sinc n).symm

end ShiftAndConstant

/-! ### Simple-Loop Test Vector `simpleLoopVec` and Minimum Eigenvalue -/

section SimpleLoopVector

/-- The `n`-dimensional unit eigenvector `w_j = √(2 / (n + 1)) * sin ((j + 1) * simpleLoopShift n)`
of `taMatrix n` corresponding to its smallest eigenvalue. -/
noncomputable def simpleLoopVec (n : ℕ) (j : Fin n) : ℝ :=
  Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * simpleLoopShift n)

/-- Definitional expansion of `SpectralFDE.simpleLoopVec`. -/
theorem simpleLoopVec_def (n : ℕ) (j : Fin n) :
    simpleLoopVec n j =
      Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * simpleLoopShift n) :=
  rfl

/-- Evaluation formula for `SpectralFDE.simpleLoopVec`. -/
@[simp, grind =]
theorem simpleLoopVec_apply (n : ℕ) (j : Fin n) :
    simpleLoopVec n j =
      Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * simpleLoopShift n) :=
  rfl

/-- Every coordinate of `simpleLoopVec n` is strictly positive. -/
theorem simpleLoopVec_pos {n : ℕ} (j : Fin n) : 0 < simpleLoopVec n j := by
  rw [simpleLoopVec_def]
  have hsqrt : 0 < Real.sqrt (2 / ((n : ℝ) + 1)) := by positivity
  have hj_lt : ((j : ℝ) + 1) < (n : ℝ) + 1 := by
    have hlt : (j : ℝ) < n := Nat.cast_lt.mpr j.isLt
    linarith
  have harg_pos : 0 < ((j : ℝ) + 1) * simpleLoopShift n :=
    mul_pos (by positivity) (simpleLoopShift_pos n)
  have harg_lt : ((j : ℝ) + 1) * simpleLoopShift n < Real.pi := by
    rw [simpleLoopShift_def, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right hj_lt Real.pi_pos]
  exact mul_pos hsqrt (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- Normalization `simpleLoopVec n ⬝ᵥ simpleLoopVec n = 1` for `n ≥ 1`. -/
theorem simpleLoopVec_dotProduct_self (n : ℕ) [NeZero n] :
    simpleLoopVec n ⬝ᵥ simpleLoopVec n = 1 := by
  let s : ℝ := simpleLoopShift n
  have hs_pos : 0 < s := simpleLoopShift_pos n
  have hs_lt : s < Real.pi := simpleLoopShift_lt_pi n
  have h2sin_ne : 2 * Real.sin s ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hs_pos hs_lt).ne'
  have hcos_sum : ∑ j : Fin n, Real.cos (2 * ((j : ℝ) + 1) * s) = -1 := by
    let g : ℕ → ℝ := fun j ↦ Real.sin ((2 * (j : ℝ) + 1) * s)
    have hstep :
        ∀ j : ℕ, 2 * Real.sin s * Real.cos (2 * ((j : ℝ) + 1) * s) = g (j + 1) - g j := by
      intro j
      dsimp only [g]
      have hadd := Real.sin_add (2 * ((j : ℝ) + 1) * s) s
      have hsub := Real.sin_sub (2 * ((j : ℝ) + 1) * s) s
      have h1 : 2 * ((j : ℝ) + 1) * s + s = (2 * ((j + 1 : ℕ) : ℝ) + 1) * s := by
        push_cast
        ring
      have h2 : 2 * ((j : ℝ) + 1) * s - s = (2 * (j : ℝ) + 1) * s := by ring
      rw [h1] at hadd
      rw [h2] at hsub
      linarith
    have htele :
        2 * Real.sin s * ∑ j : Fin n, Real.cos (2 * ((j : ℝ) + 1) * s) = g n - g 0 := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦
        2 * Real.sin s * Real.cos (2 * ((j : ℝ) + 1) * s))]
      simp_rw [hstep]
      exact Finset.sum_range_sub g n
    have hg0 : g 0 = Real.sin s := by simp [g]
    have hgn : g n = -Real.sin s := by
      dsimp only [g]
      have hn_s : ((n : ℝ) + 1) * s = Real.pi := by
        dsimp only [s]
        rw [simpleLoopShift_def, mul_div_cancel₀ _ (by positivity)]
      have harg : (2 * (n : ℝ) + 1) * s = 2 * Real.pi - s := by linarith
      rw [harg, Real.sin_two_pi_sub]
    rw [hg0, hgn] at htele
    apply mul_left_cancel₀ h2sin_ne
    linarith
  have hsq_sum : ∑ j : Fin n, Real.sin (((j : ℝ) + 1) * s) ^ 2 = ((n : ℝ) + 1) / 2 := by
    have hterm :
        ∀ j : Fin n,
          Real.sin (((j : ℝ) + 1) * s) ^ 2 = (1 - Real.cos (2 * ((j : ℝ) + 1) * s)) / 2 := by
      intro j
      have h := Real.sin_sq_eq_half_sub (((j : ℝ) + 1) * s)
      rw [show 2 * (((j : ℝ) + 1) * s) = 2 * ((j : ℝ) + 1) * s by ring] at h
      linarith
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one, hcos_sum]
    ring
  have hprod :
      ∀ j : Fin n,
        simpleLoopVec n j * simpleLoopVec n j =
          (2 / ((n : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * s) ^ 2 := by
    intro j
    rw [simpleLoopVec_def, show (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * s)) *
        (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sin (((j : ℝ) + 1) * s)) =
        (Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1))) *
          Real.sin (((j : ℝ) + 1) * s) ^ 2 by ring, Real.mul_self_sqrt (by positivity)]
  rw [dotProduct]
  simp_rw [hprod, ← Finset.mul_sum, hsq_sum]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

private lemma taMatrix_mulVec_apply_of_neZero (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (taMatrix n *ᵥ v) i =
      2 * v i - (if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0) -
        (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit :
      ∀ j : Fin n,
        taMatrix n i j * v j =
          (if j = i then 2 * v j else 0) -
            (if j.1 = i.1 + 1 then v j else 0) -
            (if j.1 + 1 = i.1 then v j else 0) := by
    intro j
    rw [taMatrix_eq_tridiag]
    by_cases hij : i = j
    · subst hij
      split_ifs <;> first | (exfalso; omega) | ring
    · have hji : j ≠ i := Ne.symm hij
      split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have s1 : (∑ j : Fin n, if j = i then 2 * v j else 0) = 2 * v i := by
    simp
  have s2 :
      (∑ j : Fin n, if j.1 = i.1 + 1 then v j else 0) =
        if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · have hiff : ∀ j : Fin n, (j.1 = i.1 + 1) ↔ j = ⟨i.1 + 1, h⟩ := by
        intro j
        simp [Fin.ext_iff]
      simp_rw [hiff]
      simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hval
      · exact (h (hval ▸ j.isLt)).elim
      · rfl
  have s3 :
      (∑ j : Fin n, if j.1 + 1 = i.1 then v j else 0) =
        if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · have hiff : ∀ j : Fin n, (j.1 + 1 = i.1) ↔ j = ⟨i.1 - 1, by omega⟩ := by
        intro j
        simp only [Fin.ext_iff]
        omega
      simp_rw [hiff]
      simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hval
      · exact (h (by omega)).elim
      · rfl
  rw [s1, s2, s3]

/-- Eigenvalue equation `taMatrix n *ᵥ simpleLoopVec n = (4 * sin (s_n / 2) ^ 2) • simpleLoopVec n`
for every `n : ℕ`. -/
theorem taMatrix_mulVec_simpleLoopVec (n : ℕ) :
    taMatrix n *ᵥ simpleLoopVec n =
      (4 * Real.sin (simpleLoopShift n / 2) ^ 2) • simpleLoopVec n := by
  ext i
  rw [taMatrix_mulVec_apply_of_neZero, Pi.smul_apply, smul_eq_mul]
  let s : ℝ := simpleLoopShift n
  let c : ℝ := Real.sqrt (2 / ((n : ℝ) + 1))
  let v : ℤ → ℝ := fun k ↦ Real.sin ((k : ℝ) * s)
  have hv0 : v 0 = 0 := by simp [v]
  have hvn1 : v ((n : ℤ) + 1) = 0 := by
    dsimp only [v, s]
    rw [simpleLoopShift_def]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity), Real.sin_pi]
  have hw : ∀ j : Fin n, simpleLoopVec n j = c * v ((j : ℤ) + 1) := by
    intro j
    simp [c, v, s]
  have hnext :
      (if h : i.1 + 1 < n then simpleLoopVec n ⟨i.1 + 1, h⟩ else 0) = c * v ((i : ℤ) + 2) := by
    split_ifs with h
    · have hidx : ((⟨i.1 + 1, h⟩ : Fin n) : ℤ) + 1 = (i : ℤ) + 2 := by
        change ((i.1 + 1 : ℕ) : ℤ) + 1 = (i : ℤ) + 2
        omega
      rw [hw ⟨i.1 + 1, h⟩, hidx]
    · have hi_last : (i : ℤ) + 2 = (n : ℤ) + 1 := by omega
      rw [hi_last, hvn1, mul_zero]
  have hprev :
      (if h : 0 < i.1 then simpleLoopVec n ⟨i.1 - 1, by omega⟩ else 0) = c * v (i : ℤ) := by
    split_ifs with h
    · have hidx : ((⟨i.1 - 1, by omega⟩ : Fin n) : ℤ) + 1 = (i : ℤ) := by
        change ((i.1 - 1 : ℕ) : ℤ) + 1 = (i : ℤ)
        omega
      rw [hw ⟨i.1 - 1, by omega⟩, hidx]
    · have hi0 : (i : ℤ) = 0 := by omega
      rw [hi0, hv0, mul_zero]
  rw [hnext, hprev, hw i]
  have htrig :
      2 * v ((i : ℤ) + 1) - v ((i : ℤ) + 2) - v (i : ℤ) =
        (4 * Real.sin (s / 2) ^ 2) * v ((i : ℤ) + 1) := by
    dsimp only [v]
    have hadd := Real.sin_add (((i : ℤ) + 1 : ℤ) * s) s
    have hsub := Real.sin_sub (((i : ℤ) + 1 : ℤ) * s) s
    have h1 : (((i : ℤ) + 2 : ℤ) : ℝ) * s = (((i : ℤ) + 1 : ℤ) : ℝ) * s + s := by
      push_cast
      ring
    have h2 : ((i : ℤ) : ℝ) * s = (((i : ℤ) + 1 : ℤ) : ℝ) * s - s := by
      push_cast
      ring
    rw [h1, hadd, h2, hsub]
    have hhalf := Real.sin_sq_eq_half_sub (s / 2)
    rw [show 2 * (s / 2) = s by ring] at hhalf
    rw [hhalf]
    push_cast
    ring
  calc 2 * (c * v ((i : ℤ) + 1)) - c * v ((i : ℤ) + 2) - c * v (i : ℤ)
      = c * (2 * v ((i : ℤ) + 1) - v ((i : ℤ) + 2) - v (i : ℤ)) := by ring
    _ = c * ((4 * Real.sin (s / 2) ^ 2) * v ((i : ℤ) + 1)) := by rw [htrig]
    _ = 4 * Real.sin (s / 2) ^ 2 * (c * v ((i : ℤ) + 1)) := by ring

private lemma le_minEigenvalue_of_forall_mul_dotProduct_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ w : Fin N → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ A *ᵥ w) : c ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  set v : EuclideanSpace ℝ (Fin N) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖(WithLp.toLp 2 v.ofLp : EuclideanSpace ℝ (Fin N))‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    simpa [hv_norm] using hsq.symm
  have hv_eig : A *ᵥ v.ofLp = hA.minEigenvalue • v.ofLp := by
    simpa [hi, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hq := hc v.ofLp
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at hq
  exact hq

private lemma dotProduct_taMatrix_mulVec_succ (m : ℕ) (x y : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (taMatrix (m + 1) *ᵥ y) =
      2 * (x ⬝ᵥ y) - ∑ k : Fin m, (x k.castSucc * y k.succ + x k.succ * y k.castSucc) := by
  have hterm :
      ∀ i : Fin (m + 1),
        x i * (taMatrix (m + 1) *ᵥ y) i =
          2 * (x i * y i) -
            (if h : i.1 + 1 < m + 1 then x i * y ⟨i.1 + 1, h⟩ else 0) -
            (if h : 0 < i.1 then x i * y ⟨i.1 - 1, by omega⟩ else 0) := by
    intro i
    rw [taMatrix_mulVec_apply_of_neZero]
    split_ifs <;> ring
  rw [dotProduct]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have s1 : (∑ i : Fin (m + 1), 2 * (x i * y i)) = 2 * (x ⬝ᵥ y) := by
    rw [← Finset.mul_sum, dotProduct]
  have s2 :
      (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then x i * y ⟨i.1 + 1, h⟩ else 0) =
        ∑ k : Fin m, x k.castSucc * y k.succ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · congr 2
    · exfalso
      exact hk (by simp [Fin.val_castSucc])
  have s3 :
      (∑ i : Fin (m + 1), if h : 0 < i.1 then x i * y ⟨i.1 - 1, by omega⟩ else 0) =
        ∑ k : Fin m, x k.succ * y k.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · congr 2
    · exfalso
      exact hk (by simp)
  rw [s1, s2, s3, Finset.sum_add_distrib]
  ring

/-- Exact smallest eigenvalue of `taMatrix n` for `n ≥ 1`:
`λ_min(T_n(a)) = 4 * sin (s_n / 2) ^ 2`. -/
theorem minEigenvalue_taMatrix_eq (n : ℕ) [NeZero n] :
    (isHermitian_taMatrix n).minEigenvalue = 4 * Real.sin (simpleLoopShift n / 2) ^ 2 := by
  let lam : ℝ := 4 * Real.sin (simpleLoopShift n / 2) ^ 2
  refine le_antisymm ?_ ?_
  · have hray := (isHermitian_taMatrix n).minEigenvalue_mul_dotProduct_le (simpleLoopVec n)
    rw [taMatrix_mulVec_simpleLoopVec, dotProduct_smul, smul_eq_mul,
      simpleLoopVec_dotProduct_self, mul_one, mul_one] at hray
    exact hray
  · refine le_minEigenvalue_of_forall_mul_dotProduct_le (isHermitian_taMatrix n) fun v ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    let w : Fin (m + 1) → ℝ := simpleLoopVec (m + 1)
    have hw_pos : ∀ i : Fin (m + 1), 0 < w i := fun i ↦ simpleLoopVec_pos i
    have hvv := dotProduct_taMatrix_mulVec_succ m v v
    have hvw :
        lam * (v ⬝ᵥ v) =
          2 * (v ⬝ᵥ v) -
            ∑ k : Fin m,
              ((v k.castSucc ^ 2 / w k.castSucc) * w k.succ +
                (v k.succ ^ 2 / w k.succ) * w k.castSucc) := by
      let u : Fin (m + 1) → ℝ := fun i ↦ v i ^ 2 / w i
      have huw := dotProduct_taMatrix_mulVec_succ m u w
      have hlhs : u ⬝ᵥ (taMatrix (m + 1) *ᵥ w) = lam * (v ⬝ᵥ v) := by
        rw [show taMatrix (m + 1) *ᵥ w = lam • w from taMatrix_mulVec_simpleLoopVec (m + 1),
          dotProduct_smul, smul_eq_mul]
        congr 1
        simp only [dotProduct, u]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_mul_cancel₀ _ (hw_pos i).ne', sq]
      have huw_dot : u ⬝ᵥ w = v ⬝ᵥ v := by
        simp only [dotProduct, u]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_mul_cancel₀ _ (hw_pos i).ne', sq]
      rw [hlhs, huw_dot] at huw
      exact huw
    have hdiff :
        v ⬝ᵥ (taMatrix (m + 1) *ᵥ v) - lam * (v ⬝ᵥ v) =
          ∑ k : Fin m,
            w k.castSucc * w k.succ *
              (v k.succ / w k.succ - v k.castSucc / w k.castSucc) ^ 2 := by
      rw [hvv, hvw]
      have h1 :
          2 * (v ⬝ᵥ v) - ∑ k : Fin m, (v k.castSucc * v k.succ + v k.succ * v k.castSucc) -
            (2 * (v ⬝ᵥ v) -
              ∑ k : Fin m,
                ((v k.castSucc ^ 2 / w k.castSucc) * w k.succ +
                  (v k.succ ^ 2 / w k.succ) * w k.castSucc)) =
            ∑ k : Fin m,
              ((v k.castSucc ^ 2 / w k.castSucc) * w k.succ +
                (v k.succ ^ 2 / w k.succ) * w k.castSucc -
                (v k.castSucc * v k.succ + v k.succ * v k.castSucc)) := by
        rw [show ∀ a b c : ℝ, (a - b) - (a - c) = c - b from fun _ _ _ ↦ by ring,
          ← Finset.sum_sub_distrib]
      rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw1 : w k.castSucc ≠ 0 := (hw_pos k.castSucc).ne'
      have hw2 : w k.succ ≠ 0 := (hw_pos k.succ).ne'
      field_simp [hw1, hw2]
      ring
    have hnonneg :
        0 ≤ ∑ k : Fin m,
          w k.castSucc * w k.succ * (v k.succ / w k.succ - v k.castSucc / w k.castSucc) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hw_pos k.castSucc).le (hw_pos k.succ).le) (sq_nonneg _)
    linarith [hdiff, hnonneg]

end SimpleLoopVector

/-! ### Simple-Loop Eigenfunction `psiOne` -/

section PsiOne

/-- The simple-loop trigonometric-polynomial eigenfunction
`ψ₁(θ) = -e^{iθ} * trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ`. -/
noncomputable def psiOne (n : ℕ) (θ : ℝ) : ℂ :=
  -Complex.exp (Complex.I * θ) * Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ

/-- Definitional expansion of `SpectralFDE.psiOne`. -/
theorem psiOne_def (n : ℕ) (θ : ℝ) :
    psiOne n θ =
      -Complex.exp (Complex.I * θ) * Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ :=
  rfl

/-- Evaluation formula for `SpectralFDE.psiOne`. -/
@[simp, grind =]
theorem psiOne_apply (n : ℕ) (θ : ℝ) :
    psiOne n θ =
      -Complex.exp (Complex.I * θ) * Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ :=
  rfl

/-- `psiOne n` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_psiOne (n : ℕ) : Continuous (psiOne n) := by
  rw [show psiOne n = fun θ : ℝ ↦
      -Complex.exp (Complex.I * θ) * Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ
    from funext (psiOne_def n)]
  fun_prop

/-- `‖psiOne n θ‖ = ‖Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ‖`. -/
theorem norm_psiOne_eq_norm_trigPoly (n : ℕ) (θ : ℝ) :
    ‖psiOne n θ‖ = ‖Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ‖ := by
  rw [psiOne_def, norm_mul, norm_neg, Complex.norm_exp]
  have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul]

/-- `‖psiOne n (-θ)‖ = ‖psiOne n θ‖`. -/
theorem norm_psiOne_neg (n : ℕ) (θ : ℝ) : ‖psiOne n (-θ)‖ = ‖psiOne n θ‖ := by
  rw [norm_psiOne_eq_norm_trigPoly, norm_psiOne_eq_norm_trigPoly]
  exact Matrix.norm_trigPoly_ofReal_neg (simpleLoopVec n) θ

/-- Unit $L^2(\mathbb{T})$ normalization `(2π)⁻¹ ∫_{-π}^π ‖psiOne n θ‖ ^ 2 = 1` for `n ≥ 1`. -/
theorem parseval_psiOne (n : ℕ) [NeZero n] :
    (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖psiOne n θ‖ ^ 2 = 1 := by
  simp_rw [norm_psiOne_eq_norm_trigPoly]
  rw [Matrix.parseval_trigPoly_ofReal, simpleLoopVec_dotProduct_self]

/-- Closed-form eigenfunction formula away from the removable singularities
`sin ((θ ± s_n) / 2) = 0`. -/
theorem psiOne_eq_formula (n : ℕ) {θ : ℝ}
    (hminus : Real.sin ((θ - simpleLoopShift n) / 2) ≠ 0)
    (hplus : Real.sin ((θ + simpleLoopShift n) / 2) ≠ 0) :
    psiOne n θ =
      ((cnConst n : ℂ) * Complex.exp (Complex.I / 2 * ((n : ℝ) + 1) * θ) /
          ((((n : ℝ) + 1) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
        (Complex.cos (((n : ℝ) + 1) * θ / 2) /
          (Real.sin ((θ - simpleLoopShift n) / 2) * Real.sin ((θ + simpleLoopShift n) / 2))) := by
  let s : ℝ := simpleLoopShift n
  let N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let S : ℂ :=
    ∑ j ∈ Finset.range n,
      (Real.sin (((j : ℝ) + 1) * s) : ℂ) *
        Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ)
  have hpsi : psiOne n θ = -(Real.sqrt (2 / N) : ℂ) * S := by
    rw [psiOne_def, Matrix.trigPoly_apply, Finset.mul_sum]
    have hpull :
        ∑ j : Fin n, -Complex.exp (Complex.I * (θ : ℂ)) *
            ((simpleLoopVec n j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) =
          -(Real.sqrt (2 / N) : ℂ) * ∑ j : Fin n, (Real.sin (((j : ℝ) + 1) * s) : ℂ) *
            Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [simpleLoopVec_apply, ← show Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring
    rw [hpull]
    exact congrArg (-(Real.sqrt (2 / N) : ℂ) * ·) (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (Real.sin (((j : ℝ) + 1) * s) : ℂ) *
        Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ)) n)
  have hexp_pos :
      Complex.exp (Complex.I * θ) * S =
        (∑ j ∈ Finset.range n, (Real.sin ((j : ℝ) * s) : ℂ) *
            Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ)) +
          (Real.sin ((n : ℝ) * s) : ℂ) * Complex.exp (Complex.I * (N : ℂ) * θ) := by
    let f : ℕ → ℂ := fun j ↦
      (Real.sin ((j : ℝ) * s) : ℂ) * Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ)
    have hsucc := Finset.sum_range_succ f n
    have hsucc' := Finset.sum_range_succ' f n
    have hf0 : f 0 = 0 := by simp [f]
    have hsum_pos : Complex.exp (Complex.I * θ) * S = ∑ j ∈ Finset.range n, f (j + 1) := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      rw [← show Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((((j + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; ring
    have hfn : f n = (Real.sin ((n : ℝ) * s) : ℂ) * Complex.exp (Complex.I * (N : ℂ) * θ) := by
      simp [f, N]
    rw [hf0, add_zero] at hsucc'
    rw [hsum_pos, ← hsucc', hsucc, hfn]
  have hexp_neg :
      Complex.exp (-(Complex.I * θ)) * S = (Real.sin s : ℂ) +
        ∑ j ∈ Finset.range n, (Real.sin (((j : ℝ) + 2) * s) : ℂ) *
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ) := by
    let g : ℕ → ℂ := fun j ↦
      (Real.sin (((j : ℝ) + 1) * s) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ)
    have hsucc := Finset.sum_range_succ g n
    have hsucc' := Finset.sum_range_succ' g n
    have hgn : g n = 0 := by
      dsimp only [g, s]
      rw [simpleLoopShift_def, show Real.sin (((n : ℝ) + 1) * (Real.pi / ((n : ℝ) + 1))) = 0 by
        rw [mul_div_cancel₀ _ hN_pos.ne', Real.sin_pi], Complex.ofReal_zero, zero_mul]
    have hg0 : g 0 = (Real.sin s : ℂ) := by simp [g]
    have hsum_neg : Complex.exp (-(Complex.I * θ)) * S = ∑ j ∈ Finset.range n, g j := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      rw [← show Complex.exp (-(Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    have hg_shift : ∑ j ∈ Finset.range n, g (j + 1) =
        ∑ j ∈ Finset.range n, (Real.sin (((j : ℝ) + 2) * s) : ℂ) *
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]; push_cast; ring_nf
    rw [hgn, add_zero] at hsucc
    rw [hsum_neg, ← hsucc, hsucc', hg0, hg_shift, add_comm]
  have hcos_theta :
      Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) = (2 * Real.cos θ : ℂ) := by
    rw [show Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I by ring,
      show -(((θ : ℝ) : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin_n : Real.sin ((n : ℝ) * s) = Real.sin s := by
    dsimp only [s]
    rw [simpleLoopShift_def, show (n : ℝ) * (Real.pi / ((n : ℝ) + 1)) =
      Real.pi - Real.pi / ((n : ℝ) + 1) by field_simp [hN_pos.ne']; ring, Real.sin_pi_sub]
  have hsum_combine :
      (∑ j ∈ Finset.range n, (Real.sin ((j : ℝ) * s) : ℂ) *
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ)) +
        ∑ j ∈ Finset.range n, (Real.sin (((j : ℝ) + 2) * s) : ℂ) *
          Complex.exp (Complex.I * (((j : ℝ) + 1 : ℝ) : ℂ) * θ) =
        (2 * Real.cos s : ℂ) * S := by
    rw [← Finset.sum_add_distrib]
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htrig :
        Real.sin ((j : ℝ) * s) + Real.sin (((j : ℝ) + 2) * s) =
          2 * Real.cos s * Real.sin (((j : ℝ) + 1) * s) := by
      have hadd := Real.sin_add (((j : ℝ) + 1) * s) s
      have hsub := Real.sin_sub (((j : ℝ) + 1) * s) s
      rw [show ((j : ℝ) + 1) * s + s = ((j : ℝ) + 2) * s by ring] at hadd
      rw [show ((j : ℝ) + 1) * s - s = (j : ℝ) * s by ring] at hsub
      linarith
    have htrigC :
        (Real.sin ((j : ℝ) * s) : ℂ) + (Real.sin (((j : ℝ) + 2) * s) : ℂ) =
          (2 * Real.cos s : ℂ) * (Real.sin (((j : ℝ) + 1) * s) : ℂ) := by
      exact_mod_cast htrig
    rw [← add_mul, htrigC]; ring
  have hS_mul :
      (2 * (Real.cos s - Real.cos θ) : ℂ) * S =
        -(Real.sin s : ℂ) * (1 + Complex.exp (Complex.I * (N : ℂ) * θ)) := by
    have hadd := congrArg₂ (· + ·) hexp_pos hexp_neg
    rw [← add_mul, hcos_theta, hsin_n] at hadd
    have hadd' :
        (2 * Real.cos θ : ℂ) * S =
          (Real.sin s : ℂ) * (1 + Complex.exp (Complex.I * (N : ℂ) * θ)) +
            (2 * Real.cos s : ℂ) * S := by
      rw [hadd, ← hsum_combine]; ring
    linear_combination -hadd'
  have hcos_half :
      1 + Complex.exp (Complex.I * (N : ℂ) * θ) =
        2 * Complex.exp (Complex.I / 2 * N * θ) * Complex.cos ((N * θ / 2 : ℝ) : ℂ) := by
    have h1 :
        Complex.exp (Complex.I / 2 * (N : ℂ) * (θ : ℂ)) *
            Complex.exp (((N * θ / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * (N : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 :
        Complex.exp (Complex.I / 2 * (N : ℂ) * (θ : ℂ)) *
            Complex.exp ((-(N * θ / 2) : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show Complex.I / 2 * (N : ℂ) * (θ : ℂ) +
        ((-(N * θ / 2) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
    have htwo_cos :
        Complex.exp (((N * θ / 2 : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-(N * θ / 2) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.cos ((N * θ / 2 : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_cos]
      push_cast; ring
    rw [add_comm, ← h1, ← h2, ← mul_add, htwo_cos]; ring
  have hcos_diff :
      2 * (Real.cos s - Real.cos θ) =
        4 * Real.sin ((θ - s) / 2) * Real.sin ((θ + s) / 2) := by
    have hsub := Real.cos_sub ((θ + s) / 2) ((θ - s) / 2)
    have hadd := Real.cos_add ((θ + s) / 2) ((θ - s) / 2)
    rw [show (θ + s) / 2 - (θ - s) / 2 = s by ring] at hsub
    rw [show (θ + s) / 2 + (θ - s) / 2 = θ by ring] at hadd
    linarith
  have hdenom_ne : (4 * Real.sin ((θ - s) / 2) * Real.sin ((θ + s) / 2) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) hminus) hplus
  have hS_eq :
      S =
        -(Real.sin s : ℂ) * (2 * Complex.exp (Complex.I / 2 * N * θ) *
            Complex.cos ((N * θ / 2 : ℝ) : ℂ)) /
          (4 * Real.sin ((θ - s) / 2) * Real.sin ((θ + s) / 2) : ℂ) := by
    apply eq_div_of_mul_eq hdenom_ne
    rw [mul_comm S _, show (4 * Real.sin ((θ - s) / 2) * Real.sin ((θ + s) / 2) : ℂ) =
      (2 * (Real.cos s - Real.cos θ) : ℂ) by exact_mod_cast hcos_diff.symm, hS_mul, hcos_half]
  have hconst_real : Real.sqrt (2 / N) * (Real.sin s / 2) = cnConst n / N ^ (3 / 2 : ℝ) := by
    have hpow : N ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hpow, cnConst_def, Real.sqrt_div zero_le_two N]
    field_simp [hN_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hN_pos).ne']
    rw [Real.sq_sqrt zero_le_two]
    dsimp only [N, s]; ring
  have hconstC :
      (Real.sqrt (2 / N) : ℂ) * (Real.sin s : ℂ) / 2 =
        (cnConst n : ℂ) / ((N ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast (by simpa [mul_div_assoc] using hconst_real)
  rw [hpsi, hS_eq]
  have hsin_m_ne : (Real.sin ((θ - s) / 2) : ℂ) ≠ 0 := by exact_mod_cast hminus
  have hsin_p_ne : (Real.sin ((θ + s) / 2) : ℂ) ≠ 0 := by exact_mod_cast hplus
  calc -(Real.sqrt (2 / N) : ℂ) * (-(Real.sin s : ℂ) * (2 * Complex.exp (Complex.I / 2 * N * θ) *
          Complex.cos ((N * θ / 2 : ℝ) : ℂ)) /
        (4 * Real.sin ((θ - s) / 2) * Real.sin ((θ + s) / 2) : ℂ))
      = ((Real.sqrt (2 / N) : ℂ) * (Real.sin s : ℂ) / 2) *
          Complex.exp (Complex.I / 2 * N * θ) * Complex.cos ((N * θ / 2 : ℝ) : ℂ) /
          ((Real.sin ((θ - s) / 2) : ℂ) * (Real.sin ((θ + s) / 2) : ℂ)) := by
          push_cast; field_simp [hsin_m_ne, hsin_p_ne]; ring
    _ = ((cnConst n : ℂ) * Complex.exp (Complex.I / 2 * ((n : ℝ) + 1) * θ) /
            ((((n : ℝ) + 1) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) *
          (Complex.cos (((n : ℝ) + 1) * θ / 2) /
            (Real.sin ((θ - simpleLoopShift n) / 2) *
              Real.sin ((θ + simpleLoopShift n) / 2))) := by
          rw [hconstC]; dsimp only [N, s]; push_cast; ring

end PsiOne

/-! ### Rescaled Kernel, Limit Kernel, and Quantitative Tail/Discrepancy Bounds -/

section SimpleLoopKernel

/-- The rescaled simple-loop kernel `K_n(u) = ‖ψ₁(u / (n + 1))‖² / (n + 1)`. -/
noncomputable def simpleLoopKernel (n : ℕ) (u : ℝ) : ℝ :=
  ‖psiOne n (u / ((n : ℝ) + 1))‖ ^ 2 / ((n : ℝ) + 1)

/-- Definitional expansion of `SpectralFDE.simpleLoopKernel`. -/
theorem simpleLoopKernel_def (n : ℕ) (u : ℝ) :
    simpleLoopKernel n u = ‖psiOne n (u / ((n : ℝ) + 1))‖ ^ 2 / ((n : ℝ) + 1) :=
  rfl

/-- Evaluation formula for `SpectralFDE.simpleLoopKernel`. -/
@[simp, grind =]
theorem simpleLoopKernel_apply (n : ℕ) (u : ℝ) :
    simpleLoopKernel n u = ‖psiOne n (u / ((n : ℝ) + 1))‖ ^ 2 / ((n : ℝ) + 1) :=
  rfl

/-- `simpleLoopKernel n u` is nonnegative everywhere. -/
theorem simpleLoopKernel_nonneg (n : ℕ) (u : ℝ) : 0 ≤ simpleLoopKernel n u := by
  rw [simpleLoopKernel_def]
  positivity

/-- `simpleLoopKernel n` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_simpleLoopKernel (n : ℕ) : Continuous (simpleLoopKernel n) := by
  rw [show simpleLoopKernel n = fun u ↦ ‖psiOne n (u / ((n : ℝ) + 1))‖ ^ 2 / ((n : ℝ) + 1)
    from funext (simpleLoopKernel_def n)]
  fun_prop

/-- The limiting rescaled kernel `K_∞(u) = 2π² sinc((u - π) / 2)² / (u + π)²`. -/
noncomputable def simpleLoopLimitKernel (u : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2

/-- Definitional expansion of `SpectralFDE.simpleLoopLimitKernel`. -/
theorem simpleLoopLimitKernel_def (u : ℝ) :
    simpleLoopLimitKernel u =
      2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2 :=
  rfl

/-- Evaluation formula for `SpectralFDE.simpleLoopLimitKernel`. -/
@[simp, grind =]
theorem simpleLoopLimitKernel_apply (u : ℝ) :
    simpleLoopLimitKernel u =
      2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2 :=
  rfl

/-- `simpleLoopLimitKernel u` is nonnegative everywhere. -/
theorem simpleLoopLimitKernel_nonneg (u : ℝ) : 0 ≤ simpleLoopLimitKernel u := by
  rw [simpleLoopLimitKernel_def]
  positivity

/-- `simpleLoopLimitKernel` is continuous on `[0, ∞)`. -/
theorem continuousOn_simpleLoopLimitKernel : ContinuousOn simpleLoopLimitKernel (Set.Ici 0) := by
  rw [show simpleLoopLimitKernel =
      fun u ↦ 2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2
    from funext simpleLoopLimitKernel_def]
  refine ContinuousOn.div ?_ ?_ fun u hu ↦ ?_
  · exact (continuous_const.mul ((Real.continuous_sinc.comp
      ((continuous_id.sub continuous_const).div_const 2)).pow 2)).continuousOn
  · exact ((continuous_id.add continuous_const).pow 2).continuousOn
  · have hu_nonneg : 0 ≤ u := Set.mem_Ici.mp hu
    exact pow_ne_zero 2 (by linarith [Real.pi_pos])

/-- Value `simpleLoopLimitKernel π = 1 / 2`. -/
theorem simpleLoopLimitKernel_at_pi : simpleLoopLimitKernel Real.pi = 1 / 2 := by
  rw [simpleLoopLimitKernel_def, sub_self, zero_div, Real.sinc_zero, one_pow, mul_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Quotient formula `simpleLoopLimitKernel u = 8π² cos(u / 2)² / (u² - π²)²` for `u ≠ ±π`. -/
theorem simpleLoopLimitKernel_eq_div {u : ℝ} (hπ : u ≠ Real.pi) (hneg : u ≠ -Real.pi) :
    simpleLoopLimitKernel u =
      8 * Real.pi ^ 2 * Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2 := by
  have hhalf_ne : (u - Real.pi) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hπ) two_ne_zero
  have hup_ne : u + Real.pi ≠ 0 := fun h ↦ hneg (by linarith)
  have hum_ne : u - Real.pi ≠ 0 := sub_ne_zero.mpr hπ
  have hdiff_ne : u ^ 2 - Real.pi ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hup_ne hum_ne
  have hsin_cos : Real.sin ((u - Real.pi) / 2) = -Real.cos (u / 2) := by
    rw [show (u - Real.pi) / 2 = u / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  rw [simpleLoopLimitKernel_def, Real.sinc_of_ne_zero hhalf_ne, hsin_cos]
  field_simp [hum_ne, hup_ne, hdiff_ne]
  ring

private lemma sinc_pos_of_Icc_args (n : ℕ) [NeZero n] {u : ℝ}
    (hu : u ∈ Set.Icc 0 (((n : ℝ) + 1) * Real.pi)) :
    0 < Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ∧
      0 < Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) := by
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    linarith
  have hN_pos : 0 < (n : ℝ) + 1 := by linarith
  have hx1_abs : |(u - Real.pi) / (2 * ((n : ℝ) + 1))| < Real.pi := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ((n : ℝ) + 1)), div_lt_iff₀ (by positivity),
      abs_lt]
    constructor
    · nlinarith [hu.1, Real.pi_pos]
    · nlinarith [hu.2, Real.pi_pos]
  have hx2_abs : |(u + Real.pi) / (2 * ((n : ℝ) + 1))| < Real.pi := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ((n : ℝ) + 1)), div_lt_iff₀ (by positivity),
      abs_lt]
    constructor
    · nlinarith [hu.1, Real.pi_pos]
    · nlinarith [hu.2, Real.pi_pos]
  exact ⟨Real.sinc_pos hx1_abs, Real.sinc_pos hx2_abs⟩

/-- Regularized `Real.sinc` representation of `simpleLoopKernel n u` valid for all `n ≥ 1` and
all `u ∈ [0, (n + 1)π]`, including at the removable singularity `u = π`. -/
theorem simpleLoopKernel_eq_sinc (n : ℕ) [NeZero n] {u : ℝ}
    (hu : u ∈ Set.Icc 0 (((n : ℝ) + 1) * Real.pi)) :
    simpleLoopKernel n u =
      4 * cnConst n ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 /
        ((u + Real.pi) ^ 2 *
          Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
          Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2) := by
  let N : ℝ := (n : ℝ) + 1
  have hN2 : 2 ≤ N := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    dsimp only [N]
    linarith
  have hN_pos : 0 < N := by linarith
  let rhs : ℝ → ℝ := fun x ↦
    4 * cnConst n ^ 2 * Real.sinc ((x - Real.pi) / 2) ^ 2 /
      ((x + Real.pi) ^ 2 *
        Real.sinc ((x - Real.pi) / (2 * N)) ^ 2 *
        Real.sinc ((x + Real.pi) / (2 * N)) ^ 2)
  have hne_pi :
      ∀ {x : ℝ}, x ∈ Set.Icc 0 (N * Real.pi) → x ≠ Real.pi → simpleLoopKernel n x = rhs x := by
    intro x hx hx_ne
    have hsinc_pos := sinc_pos_of_Icc_args n hx
    have hx1_ne : (x - Real.pi) / (2 * N) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hx_ne) (by positivity)
    have hx2_ne : (x + Real.pi) / (2 * N) ≠ 0 := by
      have hxp : 0 < x + Real.pi := by linarith [hx.1, Real.pi_pos]
      exact div_ne_zero hxp.ne' (by positivity)
    have harg_m : (x / N - simpleLoopShift n) / 2 = (x - Real.pi) / (2 * N) := by
      rw [simpleLoopShift_def]; dsimp only [N]; field_simp [hN_pos.ne']
    have harg_p : (x / N + simpleLoopShift n) / 2 = (x + Real.pi) / (2 * N) := by
      rw [simpleLoopShift_def]; dsimp only [N]; field_simp [hN_pos.ne']
    have hsin_eq : ∀ y : ℝ, y ≠ 0 → Real.sin y = y * Real.sinc y := fun y hy ↦ by
      rw [Real.sinc_of_ne_zero hy, mul_div_cancel₀ _ hy]
    have hsin_m_ne : Real.sin ((x / N - simpleLoopShift n) / 2) ≠ 0 := by
      rw [harg_m, hsin_eq _ hx1_ne]; exact mul_ne_zero hx1_ne hsinc_pos.1.ne'
    have hsin_p_ne : Real.sin ((x / N + simpleLoopShift n) / 2) ≠ 0 := by
      rw [harg_p, hsin_eq _ hx2_ne]; exact mul_ne_zero hx2_ne hsinc_pos.2.ne'
    have hpsi := psiOne_eq_formula n (θ := x / N) hsin_m_ne hsin_p_ne
    have hnorm :
        ‖psiOne n (x / N)‖ = (cnConst n / N ^ (3 / 2 : ℝ)) * (|Real.cos (x / 2)| /
          (|Real.sin ((x - Real.pi) / (2 * N))| * |Real.sin ((x + Real.pi) / (2 * N))|)) := by
      rw [hpsi]
      have hargC : (((n : ℝ) : ℂ) + 1) * ((x / N : ℝ) : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by
        dsimp only [N]; push_cast; field_simp [hN_pos.ne']
      have hcosC : Complex.cos ((((n : ℝ) : ℂ) + 1) * ((x / N : ℝ) : ℂ) / 2) =
          (Real.cos (x / 2) : ℂ) := by rw [hargC, Complex.ofReal_cos]
      have hexp_norm : ‖Complex.exp (Complex.I / 2 * ((n : ℝ) + 1) * ((x / N : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have hden_pos : 0 < N ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      rw [norm_mul, norm_div, norm_mul, hexp_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cnConst_nonneg n), mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hden_pos, norm_div, hcosC, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, harg_m, harg_p]
    have hpow_sq : (N ^ (3 / 2 : ℝ)) ^ 2 = N ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hker_trig :
        simpleLoopKernel n x = (cnConst n ^ 2 / N ^ 4) * (Real.cos (x / 2) ^ 2 /
          (Real.sin ((x - Real.pi) / (2 * N)) ^ 2 *
            Real.sin ((x + Real.pi) / (2 * N)) ^ 2)) := by
      rw [simpleLoopKernel_def]
      change ‖psiOne n (x / N)‖ ^ 2 / N = _
      rw [hnorm, mul_pow, div_pow, div_pow, mul_pow, sq_abs, sq_abs, sq_abs, hpow_sq]
      field_simp [hN_pos.ne']
    have hcos_sin : Real.cos (x / 2) ^ 2 = Real.sin ((x - Real.pi) / 2) ^ 2 := by
      have h := Real.sin_sub_pi_div_two (x / 2)
      rw [show x / 2 - Real.pi / 2 = (x - Real.pi) / 2 by ring] at h
      rw [h, neg_sq]
    have hhalf_ne : (x - Real.pi) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx_ne) two_ne_zero
    rw [hker_trig, hcos_sin, hsin_eq _ hhalf_ne, hsin_eq _ hx1_ne, hsin_eq _ hx2_ne]
    dsimp only [rhs]
    have hxm_ne : x - Real.pi ≠ 0 := sub_ne_zero.mpr hx_ne
    have hxp_ne : x + Real.pi ≠ 0 := by linarith [hx.1, Real.pi_pos]
    field_simp [hN_pos.ne', hxm_ne, hxp_ne, hsinc_pos.1.ne', hsinc_pos.2.ne']
    ring
  rcases eq_or_ne u Real.pi with rfl | hu_ne
  · have hpi_mem : Real.pi ∈ Set.Icc 0 (N * Real.pi) :=
      ⟨Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
    have hsinc_pi := sinc_pos_of_Icc_args n hpi_mem
    have hrhs_cont : ContinuousAt rhs Real.pi := by
      dsimp only [rhs]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact continuousAt_const.mul ((Real.continuous_sinc.continuousAt.comp
          ((continuousAt_id.sub continuousAt_const).div_const 2)).pow 2)
      · exact (((continuousAt_id.add continuousAt_const).pow 2).mul
          ((Real.continuous_sinc.continuousAt.comp
            ((continuousAt_id.sub continuousAt_const).div_const (2 * N))).pow 2)).mul
          ((Real.continuous_sinc.continuousAt.comp
            ((continuousAt_id.add continuousAt_const).div_const (2 * N))).pow 2)
      · have h2pi : (Real.pi + Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Real.pi_pos])
        exact mul_ne_zero (mul_ne_zero h2pi (pow_ne_zero 2 hsinc_pi.1.ne'))
          (pow_ne_zero 2 hsinc_pi.2.ne')
    have hIoo_mem : Set.Ioo (0 : ℝ) (N * Real.pi) ∈ nhds Real.pi :=
      Ioo_mem_nhds Real.pi_pos (by nlinarith [Real.pi_pos])
    have hev : ∀ᶠ x in nhdsWithin Real.pi {Real.pi}ᶜ, simpleLoopKernel n x = rhs x := by
      filter_upwards [nhdsWithin_le_nhds hIoo_mem, self_mem_nhdsWithin] with x hx_oo hx_ne
      exact hne_pi ⟨hx_oo.1.le, hx_oo.2.le⟩ hx_ne
    exact tendsto_nhds_unique
      (((continuous_simpleLoopKernel n).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' hev)
      (hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hne_pi hu hu_ne

/-- Factorization `simpleLoopKernel n u = simpleLoopLimitKernel u * sincRatio` on `[0, (n+1)π]`. -/
theorem simpleLoopKernel_eq_limit_mul_sinc (n : ℕ) [NeZero n] {u : ℝ}
    (hu : u ∈ Set.Icc 0 (((n : ℝ) + 1) * Real.pi)) :
    simpleLoopKernel n u =
      simpleLoopLimitKernel u *
        (Real.sinc (simpleLoopShift n) ^ 2 /
          (Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
            Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2)) := by
  rw [simpleLoopKernel_eq_sinc n hu, simpleLoopLimitKernel_def, cnConst_eq_mul_sinc]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h4cn : 4 * ((Real.pi / Real.sqrt 2) * Real.sinc (simpleLoopShift n)) ^ 2 =
      2 * Real.pi ^ 2 * Real.sinc (simpleLoopShift n) ^ 2 := by
    rw [mul_pow, div_pow, hsqrt]
    ring
  have hsinc_pos := sinc_pos_of_Icc_args n hu
  have hup : u + Real.pi ≠ 0 := by linarith [hu.1, Real.pi_pos]
  rw [h4cn]
  field_simp [hup, hsinc_pos.1.ne', hsinc_pos.2.ne']

/-- Value `simpleLoopKernel n π = 1 / 2` for every `n ≥ 1`. -/
theorem simpleLoopKernel_at_pi (n : ℕ) [NeZero n] : simpleLoopKernel n Real.pi = 1 / 2 := by
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    linarith
  have hpi_mem : Real.pi ∈ Set.Icc 0 (((n : ℝ) + 1) * Real.pi) :=
    ⟨Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
  rw [simpleLoopKernel_eq_limit_mul_sinc n hpi_mem, simpleLoopLimitKernel_at_pi, sub_self,
    zero_div, Real.sinc_zero, one_pow, one_mul]
  have harg : (Real.pi + Real.pi) / (2 * ((n : ℝ) + 1)) = simpleLoopShift n := by
    rw [simpleLoopShift_def]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hsinc_pos : 0 < Real.sinc (simpleLoopShift n) := by
    refine Real.sinc_pos ?_
    rw [abs_of_pos (simpleLoopShift_pos n)]
    exact simpleLoopShift_lt_pi n
  rw [harg, div_self (pow_ne_zero 2 hsinc_pos.ne'), mul_one]

/-- Exact total mass `∫ u in 0..((n + 1) * π), simpleLoopKernel n u = π` for `n ≥ 1`. -/
theorem integral_simpleLoopKernel_eq_pi (n : ℕ) [NeZero n] :
    ∫ u in (0 : ℝ)..(((n : ℝ) + 1) * Real.pi), simpleLoopKernel n u = Real.pi := by
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint_full :
      ∫ θ in -Real.pi..Real.pi, ‖psiOne n θ‖ ^ 2 = 2 * Real.pi := by
    have hp := parseval_psiOne n
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    calc ∫ θ in -Real.pi..Real.pi, ‖psiOne n θ‖ ^ 2
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖psiOne n θ‖ ^ 2) := by
          field_simp [h2pi]
      _ = 2 * Real.pi := by rw [hp, mul_one]
  have hcont : Continuous (fun θ ↦ ‖psiOne n θ‖ ^ 2) :=
    ((continuous_psiOne n).norm).pow 2
  have hneg_int :
      ∫ θ in -Real.pi..0, ‖psiOne n θ‖ ^ 2 = ∫ θ in (0 : ℝ)..Real.pi, ‖psiOne n θ‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0)
      (f := fun θ ↦ ‖psiOne n θ‖ ^ 2)
    rw [neg_zero, neg_neg] at hcomp
    have heven : (fun θ ↦ ‖psiOne n (-θ)‖ ^ 2) = fun θ ↦ ‖psiOne n θ‖ ^ 2 := by
      ext θ
      rw [norm_psiOne_neg]
    rw [heven] at hcomp
    linarith
  have hi1 : IntervalIntegrable (fun θ ↦ ‖psiOne n θ‖ ^ 2) volume (-Real.pi) 0 :=
    hcont.intervalIntegrable (-Real.pi) 0
  have hi2 : IntervalIntegrable (fun θ ↦ ‖psiOne n θ‖ ^ 2) volume 0 Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hhalf : ∫ θ in (0 : ℝ)..Real.pi, ‖psiOne n θ‖ ^ 2 = Real.pi := by
    linarith [hsplit, hneg_int, hint_full]
  have hcomp := intervalIntegral.integral_comp_mul_right (fun θ ↦ ‖psiOne n θ‖ ^ 2)
    (a := (0 : ℝ)) (b := ((n : ℝ) + 1) * Real.pi) (inv_ne_zero hN_pos.ne')
  rw [zero_mul, show ((n : ℝ) + 1) * Real.pi * ((n : ℝ) + 1)⁻¹ = Real.pi by
    field_simp [hN_pos.ne'], hhalf, smul_eq_mul, inv_inv] at hcomp
  have hmul_div :
      (∫ u in (0 : ℝ)..(((n : ℝ) + 1) * Real.pi), ‖psiOne n (u * ((n : ℝ) + 1)⁻¹)‖ ^ 2) =
        ((n : ℝ) + 1) * Real.pi := hcomp
  simp_rw [simpleLoopKernel_def, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, hmul_div]
  field_simp [hN_pos.ne']

private lemma sinc_ge_two_div_three_pi_of_abs_le {x : ℝ} (hx : |x| ≤ 3 * Real.pi / 4) :
    2 / (3 * Real.pi) ≤ Real.sinc x := by
  wlog hx0 : 0 ≤ x
  · rw [← Real.sinc_neg]
    exact this (by rwa [abs_neg]) (neg_nonneg.mpr (le_of_not_ge hx0))
  rw [abs_of_nonneg hx0] at hx
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.sinc_zero, div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  · rcases le_or_gt x (Real.pi / 2) with hx_half | hx_half
    · have hsin : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0 hx_half
      have hsinc : 2 / Real.pi ≤ Real.sinc x := by
        rw [Real.sinc_of_ne_zero hx_pos.ne', le_div_iff₀ hx_pos]
        exact hsin
      have hdiv : 2 / (3 * Real.pi) ≤ 2 / Real.pi :=
        div_le_div_of_nonneg_left zero_le_two Real.pi_pos (by linarith [Real.pi_pos])
      exact hdiv.trans hsinc
    · have hpi_sub_nonneg : 0 ≤ Real.pi - x := by linarith [Real.pi_pos]
      have hpi_sub_le : Real.pi - x ≤ Real.pi / 2 := by linarith
      have hsin : 1 / 2 ≤ Real.sin x := by
        rw [← Real.sin_pi_sub x]
        calc (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4) := by
              field_simp [Real.pi_ne_zero]
              ring
          _ ≤ (2 / Real.pi) * (Real.pi - x) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ Real.sin (Real.pi - x) := Real.mul_le_sin hpi_sub_nonneg hpi_sub_le
      rw [Real.sinc_of_ne_zero hx_pos.ne']
      calc 2 / (3 * Real.pi) = (1 / 2) / (3 * Real.pi / 4) := by
            field_simp [Real.pi_ne_zero]
            ring
        _ ≤ Real.sin x / x := div_le_div₀ (by linarith) hsin hx_pos hx

private lemma abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  exact div_le_of_le_mul₀ (abs_nonneg x) (inv_nonneg.mpr (abs_nonneg x))
    (by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hx)]; exact Real.abs_sin_le_one x)

/-- Uniform $O((1 + u^4)^{-1})$ upper bound for `simpleLoopLimitKernel u` on `[0, ∞)`. -/
theorem simpleLoopLimitKernel_le_const_div_one_add_pow_four :
    ∃ C > 0, ∀ {u : ℝ}, 0 ≤ u → simpleLoopLimitKernel u ≤ C / (1 + u ^ 4) := by
  let C : ℝ := max (2 * Real.pi ^ 2 * (1 + (2 * Real.pi) ^ 4) / Real.pi ^ 2) (64 * Real.pi ^ 2)
  have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC_pos, fun {u} hu ↦ ?_⟩
  rw [simpleLoopLimitKernel_def]
  have hu_pi_pos : 0 < u + Real.pi := by linarith [Real.pi_pos]
  have hden_pos : 0 < 1 + u ^ 4 := by positivity
  rcases le_or_gt u (2 * Real.pi) with hu_le | hu_gt
  · have hsinc : Real.sinc ((u - Real.pi) / 2) ^ 2 ≤ 1 := by
      have h1 := Real.abs_sinc_le_one ((u - Real.pi) / 2)
      nlinarith [abs_nonneg (Real.sinc ((u - Real.pi) / 2)), sq_abs (Real.sinc ((u - Real.pi) / 2))]
    have hdiv :
        2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2 ≤
          2 * Real.pi ^ 2 / Real.pi ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) hsinc)
        (pow_pos Real.pi_pos 2) (pow_le_pow_left₀ Real.pi_pos.le (by linarith) 2)
    have hscale :
        2 * Real.pi ^ 2 / Real.pi ^ 2 ≤
          (2 * Real.pi ^ 2 * (1 + (2 * Real.pi) ^ 4) / Real.pi ^ 2) / (1 + u ^ 4) := by
      rw [le_div_iff₀ hden_pos]
      have hu4 : 1 + u ^ 4 ≤ 1 + (2 * Real.pi) ^ 4 := by gcongr
      calc (2 * Real.pi ^ 2 / Real.pi ^ 2) * (1 + u ^ 4)
          ≤ (2 * Real.pi ^ 2 / Real.pi ^ 2) * (1 + (2 * Real.pi) ^ 4) :=
            mul_le_mul_of_nonneg_left hu4 (by positivity)
        _ = 2 * Real.pi ^ 2 * (1 + (2 * Real.pi) ^ 4) / Real.pi ^ 2 := by ring
    exact hdiv.trans (hscale.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le))
  · have hu_pos : 0 < u := by linarith [Real.pi_pos]
    have hsub_pos : 0 < (u - Real.pi) / 2 := by linarith
    have hsinc_le : Real.sinc ((u - Real.pi) / 2) ^ 2 ≤ 16 / u ^ 2 := by
      have hsq0 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv_abs hsub_pos.ne') 2
      rw [sq_abs, inv_pow, ← one_div, abs_of_pos hsub_pos] at hsq0
      refine hsq0.trans ?_
      rw [div_le_div_iff₀ (pow_pos hsub_pos 2) (sq_pos_of_pos hu_pos)]
      nlinarith
    have hker_u4 :
        2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2 ≤
          32 * Real.pi ^ 2 / u ^ 4 := by
      calc 2 * Real.pi ^ 2 * Real.sinc ((u - Real.pi) / 2) ^ 2 / (u + Real.pi) ^ 2
          ≤ 2 * Real.pi ^ 2 * (16 / u ^ 2) / u ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsinc_le (by positivity))
              (sq_pos_of_pos hu_pos) (pow_le_pow_left₀ hu_pos.le (by linarith [Real.pi_pos]) 2)
        _ = 32 * Real.pi ^ 2 / u ^ 4 := by ring
    have hu4_double : 1 + u ^ 4 ≤ 2 * u ^ 4 := by
      have : 1 ≤ u ^ 4 := one_le_pow₀ (by linarith [Real.two_le_pi])
      linarith
    have hdiv_double : 32 * Real.pi ^ 2 / u ^ 4 ≤ 64 * Real.pi ^ 2 / (1 + u ^ 4) := by
      rw [div_le_div_iff₀ (pow_pos hu_pos 4) hden_pos]
      nlinarith [Real.pi_pos]
    exact hker_u4.trans (hdiv_double.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le))

/-- Uniform $O((1 + u^4)^{-1})$ upper bound for `simpleLoopKernel n u` on `[0, (n + 1)π]`. -/
theorem simpleLoopKernel_le_const_div_one_add_pow_four :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] {u : ℝ},
      u ∈ Set.Icc 0 (((n : ℝ) + 1) * Real.pi) →
        simpleLoopKernel n u ≤ C / (1 + u ^ 4) := by
  obtain ⟨Clim, hClim_pos, hClim⟩ := simpleLoopLimitKernel_le_const_div_one_add_pow_four
  let C : ℝ := Clim * (3 * Real.pi / 2) ^ 4
  have hC_pos : 0 < C := mul_pos hClim_pos (by positivity)
  refine ⟨C, hC_pos, fun n _ {u} hu ↦ ?_⟩
  rw [simpleLoopKernel_eq_limit_mul_sinc n hu]
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    linarith
  have hN_pos : 0 < (n : ℝ) + 1 := by linarith
  have hx1_abs : |(u - Real.pi) / (2 * ((n : ℝ) + 1))| ≤ 3 * Real.pi / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ((n : ℝ) + 1)), div_le_iff₀ (by positivity),
      abs_le]
    exact ⟨by nlinarith [hu.1, Real.pi_pos], by nlinarith [hu.2, Real.pi_pos]⟩
  have hx2_abs : |(u + Real.pi) / (2 * ((n : ℝ) + 1))| ≤ 3 * Real.pi / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ((n : ℝ) + 1)), div_le_iff₀ (by positivity),
      abs_le]
    exact ⟨by nlinarith [hu.1, Real.pi_pos], by nlinarith [hu.2, Real.pi_pos]⟩
  have hden_ge :
      (2 / (3 * Real.pi)) ^ 4 ≤
        Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
          Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 := by
    have hs1_sq := pow_le_pow_left₀ (by positivity) (sinc_ge_two_div_three_pi_of_abs_le hx1_abs) 2
    have hs2_sq := pow_le_pow_left₀ (by positivity) (sinc_ge_two_div_three_pi_of_abs_le hx2_abs) 2
    calc (2 / (3 * Real.pi)) ^ 4 = (2 / (3 * Real.pi)) ^ 2 * (2 / (3 * Real.pi)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul hs1_sq hs2_sq (by positivity) (sq_nonneg _)
  have hnum_le : Real.sinc (simpleLoopShift n) ^ 2 ≤ 1 := by
    have h1 := Real.abs_sinc_le_one (simpleLoopShift n)
    nlinarith [abs_nonneg (Real.sinc (simpleLoopShift n)), sq_abs (Real.sinc (simpleLoopShift n))]
  have hratio_le :
      Real.sinc (simpleLoopShift n) ^ 2 /
          (Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
            Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2) ≤ (3 * Real.pi / 2) ^ 4 := by
    calc Real.sinc (simpleLoopShift n) ^ 2 /
            (Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
              Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2)
        ≤ 1 / (2 / (3 * Real.pi)) ^ 4 :=
          div_le_div₀ zero_le_one hnum_le (by positivity) hden_ge
      _ = (3 * Real.pi / 2) ^ 4 := by field_simp [Real.pi_ne_zero]
  calc simpleLoopLimitKernel u * (Real.sinc (simpleLoopShift n) ^ 2 /
          (Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
            Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2))
      ≤ (Clim / (1 + u ^ 4)) * (3 * Real.pi / 2) ^ 4 :=
        mul_le_mul (hClim hu.1) hratio_le (by positivity) (by positivity)
    _ = C / (1 + u ^ 4) := by dsimp only [C]; ring

/-- Pointwise convergence `simpleLoopKernel n u → simpleLoopLimitKernel u` for all `u ≥ 0`. -/
theorem tendsto_simpleLoopKernel :
    ∀ u ≥ 0, Filter.Tendsto (fun n ↦ simpleLoopKernel n u)
      Filter.atTop (nhds (simpleLoopLimitKernel u)) := by
  intro u hu
  let ratio : ℕ → ℝ := fun n ↦
    Real.sinc (simpleLoopShift n) ^ 2 /
      (Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2 *
        Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2)
  have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hs0 : Filter.Tendsto simpleLoopShift Filter.atTop (nhds 0) := by
    rw [show simpleLoopShift = fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1) from funext simpleLoopShift_def]
    exact tendsto_const_nhds.div_atTop hadd
  have hx1 :
      Filter.Tendsto (fun n : ℕ ↦ (u - Real.pi) / (2 * ((n : ℝ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hadd.const_mul_atTop zero_lt_two)
  have hx2 :
      Filter.Tendsto (fun n : ℕ ↦ (u + Real.pi) / (2 * ((n : ℝ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hadd.const_mul_atTop zero_lt_two)
  have hratio : Filter.Tendsto ratio Filter.atTop (nhds 1) := by
    have hc0 :
        Filter.Tendsto (fun n : ℕ ↦ Real.sinc (simpleLoopShift n) ^ 2) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, Real.sinc_zero] using
        ((Real.continuous_sinc.continuousAt.tendsto).comp hs0).pow 2
    have hc1 :
        Filter.Tendsto (fun n : ℕ ↦ Real.sinc ((u - Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2)
          Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, Real.sinc_zero] using
        ((Real.continuous_sinc.continuousAt.tendsto).comp hx1).pow 2
    have hc2 :
        Filter.Tendsto (fun n : ℕ ↦ Real.sinc ((u + Real.pi) / (2 * ((n : ℝ) + 1))) ^ 2)
          Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, Real.sinc_zero] using
        ((Real.continuous_sinc.continuousAt.tendsto).comp hx2).pow 2
    have hmul : Filter.Tendsto ratio Filter.atTop (nhds (1 / (1 * 1))) :=
      hc0.div (hc1.mul hc2) (by norm_num)
    simpa only [div_one, mul_one] using hmul
  have hlim :
      Filter.Tendsto (fun n ↦ simpleLoopLimitKernel u * ratio n) Filter.atTop
        (nhds (simpleLoopLimitKernel u)) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hratio
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (u / Real.pi)
  have hev : ∀ᶠ n in Filter.atTop, simpleLoopKernel n u = simpleLoopLimitKernel u * ratio n := by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    have hne : n ≠ 0 := by omega
    have hnz : NeZero n := NeZero.mk hne
    have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by
      have : N₀ ≤ n := (le_max_left N₀ 1).trans hn
      exact_mod_cast (this.trans (Nat.le_succ n))
    have hu_le : u ≤ ((n : ℝ) + 1) * Real.pi := by
      have : u / Real.pi < (n : ℝ) + 1 := hN₀.trans_le hN₀_le
      exact (div_lt_iff₀ Real.pi_pos).mp this |>.le
    exact simpleLoopKernel_eq_limit_mul_sinc n ⟨hu, hu_le⟩
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma one_sub_sq_div_six_le_sinc (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · wlog hx_pos : 0 < x generalizing x
    · have hneg :=
        this (-x) (neg_ne_zero.mpr hx) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hx_pos) hx))
      simpa only [neg_sq, Real.sinc_neg] using hneg
    rw [Real.sinc_of_ne_zero hx, le_div_iff₀ hx_pos]
    calc (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 := by ring
      _ ≤ Real.sin x := Real.sin_ge_sub_cube hx_pos.le

private lemma one_sub_sq_div_three_le_sinc_sq {x : ℝ} (hx : x ^ 2 ≤ 6) :
    1 - x ^ 2 / 3 ≤ Real.sinc x ^ 2 := by
  have hlow : 1 - x ^ 2 / 6 ≤ Real.sinc x := one_sub_sq_div_six_le_sinc x
  have hsq : (1 - x ^ 2 / 6) ^ 2 ≤ Real.sinc x ^ 2 := pow_le_pow_left₀ (by linarith) hlow 2
  have hsq2 : 1 - x ^ 2 / 3 ≤ (1 - x ^ 2 / 6) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 / 6)]
  exact hsq2.trans hsq

/-- Quantitative `O((n + 1)⁻² (1 + u²)⁻¹)` upper discrepancy bound on `[0, (n + 1)π]`. -/
theorem simpleLoopKernel_sub_limit_le :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] {u : ℝ},
      u ∈ Set.Icc 0 (((n : ℝ) + 1) * Real.pi) →
        simpleLoopKernel n u - simpleLoopLimitKernel u ≤
          C / (((n : ℝ) + 1) ^ 2 * (1 + u ^ 2)) := by
  obtain ⟨Clim, hClim_pos, hClim⟩ := simpleLoopLimitKernel_le_const_div_one_add_pow_four
  obtain ⟨Ctail, hCtail_pos, hCtail⟩ := simpleLoopKernel_le_const_div_one_add_pow_four
  let C : ℝ := max ((8 / 7) * 26 * Clim) (6 * Ctail)
  have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC_pos, fun n _ {u} hu ↦ ?_⟩
  let N : ℝ := (n : ℝ) + 1
  have hN2 : 2 ≤ N := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    dsimp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hden_pos : 0 < N ^ 2 * (1 + u ^ 2) := by positivity
  rcases le_or_gt u (N / 2) with hu_half | hu_half
  · rw [simpleLoopKernel_eq_limit_mul_sinc n hu]
    let x1 : ℝ := (u - Real.pi) / (2 * N)
    let x2 : ℝ := (u + Real.pi) / (2 * N)
    have hx1_sq : x1 ^ 2 ≤ 1 := by
      have habs : |x1| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * N), div_le_one (by positivity), abs_le]
        exact ⟨by linarith [hu.1, Real.pi_le_four], by linarith [Real.pi_pos]⟩
      nlinarith [sq_abs x1, abs_nonneg x1]
    have hx2_sq : x2 ^ 2 ≤ 25 / 16 := by
      have hx2_nn : 0 ≤ x2 := by dsimp only [x2]; positivity [hu.1, Real.pi_pos]
      have hx2_le : x2 ≤ 5 / 4 := by
        dsimp only [x2]; rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_le_four]
      nlinarith
    have hs1_sq : 1 - x1 ^ 2 / 3 ≤ Real.sinc x1 ^ 2 :=
      one_sub_sq_div_three_le_sinc_sq (by linarith)
    have hs2_sq : 1 - x2 ^ 2 / 3 ≤ Real.sinc x2 ^ 2 :=
      one_sub_sq_div_three_le_sinc_sq (by linarith)
    have hprod_ge : 1 - (x1 ^ 2 + x2 ^ 2) / 3 ≤ Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2 := by
      have h1 : 1 - x1 ^ 2 / 3 - x2 ^ 2 / 3 ≤ (1 - x1 ^ 2 / 3) * (1 - x2 ^ 2 / 3) := by
        nlinarith [sq_nonneg x1, sq_nonneg x2]
      have h2 : (1 - x1 ^ 2 / 3) * (1 - x2 ^ 2 / 3) ≤ Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2 :=
        mul_le_mul hs1_sq hs2_sq (by linarith) (sq_nonneg _)
      linarith
    have hprod_seven : 7 / 48 ≤ Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2 := by linarith
    have hnum_le : Real.sinc (simpleLoopShift n) ^ 2 ≤ 1 := by
      have h1 := Real.abs_sinc_le_one (simpleLoopShift n)
      nlinarith [abs_nonneg (Real.sinc (simpleLoopShift n)), sq_abs (Real.sinc (simpleLoopShift n))]
    have hratio_sub :
        Real.sinc (simpleLoopShift n) ^ 2 / (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) - 1 ≤
          (8 / 7) * (u ^ 2 + Real.pi ^ 2) / N ^ 2 := by
      have hs1_ne : Real.sinc x1 ≠ 0 := by intro h0; rw [h0] at hs1_sq; linarith
      have hs2_ne : Real.sinc x2 ≠ 0 := by intro h0; rw [h0] at hs2_sq; linarith
      calc Real.sinc (simpleLoopShift n) ^ 2 / (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) - 1
          ≤ 1 / (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) - 1 := by gcongr
        _ = (1 - Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) / (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) := by
            field_simp [hs1_ne, hs2_ne]
        _ ≤ ((x1 ^ 2 + x2 ^ 2) / 3) / (7 / 48) :=
            div_le_div₀ (by positivity) (by linarith [hprod_ge]) (by norm_num) hprod_seven
        _ = (8 / 7) * (u ^ 2 + Real.pi ^ 2) / N ^ 2 := by
            dsimp only [x1, x2]; field_simp [hN_pos.ne']; ring
    have hu_poly : (u ^ 2 + Real.pi ^ 2) * (1 + u ^ 2) ≤ 26 * (1 + u ^ 4) := by
      have hpi_sq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
      have h2u : 2 * u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
      nlinarith [sq_nonneg u]
    calc simpleLoopLimitKernel u *
          (Real.sinc (simpleLoopShift n) ^ 2 / (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2)) -
          simpleLoopLimitKernel u
        = simpleLoopLimitKernel u *
            (Real.sinc (simpleLoopShift n) ^ 2 / (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) - 1) := by
          ring
      _ ≤ (Clim / (1 + u ^ 4)) * ((8 / 7) * (u ^ 2 + Real.pi ^ 2) / N ^ 2) := by
          rcases le_total (Real.sinc (simpleLoopShift n) ^ 2 /
              (Real.sinc x1 ^ 2 * Real.sinc x2 ^ 2) - 1) 0 with hr | hr
          · exact (mul_nonpos_of_nonneg_of_nonpos
              (simpleLoopLimitKernel_nonneg u) hr).trans (by positivity)
          · exact mul_le_mul (hClim hu.1) hratio_sub hr (by positivity)
      _ = ((8 / 7) * Clim) * ((u ^ 2 + Real.pi ^ 2) / (1 + u ^ 4)) / N ^ 2 := by ring
      _ ≤ ((8 / 7) * Clim) * (26 / (1 + u ^ 2)) / N ^ 2 := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg N)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact hu_poly
      _ = ((8 / 7) * 26 * Clim) / (N ^ 2 * (1 + u ^ 2)) := by field_simp [hN_pos.ne']
      _ ≤ C / (N ^ 2 * (1 + u ^ 2)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le
  · have htail := hCtail n hu
    have hN_sq : N ^ 2 ≤ 4 * u ^ 2 := by nlinarith [hN_pos]
    have hden_cmp : N ^ 2 * (1 + u ^ 2) ≤ 6 * (1 + u ^ 4) := by
      have h2u : 2 * u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
      nlinarith
    calc simpleLoopKernel n u - simpleLoopLimitKernel u
        ≤ simpleLoopKernel n u := sub_le_self _ (simpleLoopLimitKernel_nonneg u)
      _ ≤ Ctail / (1 + u ^ 4) := htail
      _ ≤ (6 * Ctail) / (N ^ 2 * (1 + u ^ 2)) := by
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          nlinarith [hCtail_pos]
      _ ≤ C / (N ^ 2 * (1 + u ^ 2)) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le

end SimpleLoopKernel

/-! ### Concrete `Fin 2` Non-Vacuity Witness -/

section Witness

/-- Concrete `2 × 2` sanity check verifying the tridiagonal structure of `taMatrix 2`, the exact
minimum eigenvalue `1`, unit Parseval normalization of `psiOne 2`,
and `simpleLoopKernel 2 π = 1 / 2`. -/
theorem taMatrix_two_witness :
    taMatrix 2 = (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1) ∧
      (isHermitian_taMatrix 2).minEigenvalue = 1 ∧
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖psiOne 2 θ‖ ^ 2 = 1 ∧
      simpleLoopKernel 2 Real.pi = 1 / 2 := by
  refine ⟨?_, ?_, parseval_psiOne 2, simpleLoopKernel_at_pi 2⟩
  · ext i j
    rw [taMatrix_eq_tridiag]
    fin_cases i <;> fin_cases j <;> simp
  · rw [minEigenvalue_taMatrix_eq 2, simpleLoopShift_def,
      show Real.pi / (((2 : ℕ) : ℝ) + 1) / 2 = Real.pi / 6 by norm_num; ring,
      Real.sin_pi_div_six]
    norm_num

end Witness

end Papers.arxiv_2112_02681
