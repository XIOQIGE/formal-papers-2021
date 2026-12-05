module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik A Dawi, Jose J Munoz, "Stability
   bounds of a delay visco-elastic rheological model with substrate friction", arXiv:2101.07372
   (v1), https://arxiv.org/abs/2101.07372. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2101_07372.Model

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Characteristic Quasipolynomial and D-Curves

This module formalizes the characteristic matrix, characteristic quasipolynomial, real/imaginary
decomposition, D-curves `R(ω)` and `S(ω)`, the linear lower bound `S⁻(ω)`, and non-crossing of
the imaginary axis for the delay visco-elastic model in Section 3.1 of Dawi and Muñoz
(`arXiv:2101.07372v1`).

## Main declarations

- `Papers.arxiv_2101_07372.charMatrix` and `Papers.arxiv_2101_07372.charFun`:
  characteristic matrix `m I + A + B exp(-m τ)` and its determinant `f(m)`.
- `Papers.arxiv_2101_07372.det_charMatrix_eq_charFun`: exact determinant identity.
- `Papers.arxiv_2101_07372.exists_nonzero_charVec_iff_charFun_eq_zero`: nontrivial exponential
  mode solutions exist if and only if `charFun` vanishes.
- `Papers.arxiv_2101_07372.real_part_exponential_mode_isLinearDelaySol` and
  `Papers.arxiv_2101_07372.sum_real_part_exponential_modes_isLinearDelaySol`: single and finite
  superposition exponential-mode solutions to the unloaded linear DDE.
- `Papers.arxiv_2101_07372.charFun_re` and `Papers.arxiv_2101_07372.charFun_im`:
  real and imaginary parts of `f(α + i β)`.
- `Papers.arxiv_2101_07372.dCurveRe`, `Papers.arxiv_2101_07372.dCurveIm`,
  `Papers.arxiv_2101_07372.dCurveImLower`, and `Papers.arxiv_2101_07372.stabilityMargin`:
  D-curves `R(ω)`, `S(ω)`, linear lower bound `S⁻(ω)`, and stability margin
  `k₁ + k₂ - γ η - k₁ γ τ`.
- `Papers.arxiv_2101_07372.charFun_ne_zero_of_re_eq_zero`: proof that `f(i ω) ≠ 0` for all
  `ω ∈ ℝ` whenever the stability margin is strictly positive.
- `Papers.arxiv_2101_07372.printedStepanSum_ne_neg_one_of_stable`: counterexample showing that
  the printed alternating sum without `sgn` in Stépán's stability condition fails to equal `-1`
  even at a Hurwitz-stable parameter point.

## Source correspondence

- `MalikMunoz_DDE.tex` Section 3.1 (``, ``,
  ``, ``, ``,
  ``, ``).

## Formalization Notes

- In Eq. (15) (``, `MalikMunoz_DDE.tex:265`), the stability condition
  quoted from Stépán's Theorem 2.19 is printed as `∑_{k=1}^r (-1)^k S(ρ_k) = -1`, omitting
  `sgn` around `S(ρ_k)`. As formalized in `printedStepanSum_ne_neg_one_of_stable`, at the
  Hurwitz-stable parameter point `(k₁, k₂, η, γ, τ) = (1, 1, 1, 1, 0)` the unique non-negative
  root of `R(ω)` is `ρ₁ = 1` with `S(1) = 3`, so `(-1)^1 S(ρ₁) = -3 ≠ -1`, whereas
  `(-1)^1 sgn(S(ρ₁)) = -1`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2101_07372

@[expose] public section

/-- Characteristic matrix `M(m) = m I + A + B exp(-m τ)` over `ℂ`. -/
noncomputable def charMatrix (k₁ k₂ η γ τ : ℝ) (m : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  m • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (stateMatrixA k₁ k₂ η).map Complex.ofReal +
    Complex.exp (-m * (τ : ℂ)) • (stateMatrixB γ).map Complex.ofReal

theorem charMatrix_def (k₁ k₂ η γ τ : ℝ) (m : ℂ) :
    charMatrix k₁ k₂ η γ τ m =
      m • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (stateMatrixA k₁ k₂ η).map Complex.ofReal +
        Complex.exp (-m * (τ : ℂ)) • (stateMatrixB γ).map Complex.ofReal :=
  rfl

@[simp]
theorem charMatrix_apply (k₁ k₂ η γ τ : ℝ) (m : ℂ) (i j : Fin 2) :
    charMatrix k₁ k₂ η γ τ m i j =
      m * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ((stateMatrixA k₁ k₂ η i j : ℝ) : ℂ) +
        Complex.exp (-m * (τ : ℂ)) * ((stateMatrixB γ i j : ℝ) : ℂ) := by
  simp only [charMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Characteristic quasipolynomial
`f(m) = m² + γ m exp(-m τ) + ((k₁ + k₂) / η) m + (γ k₁ / η) exp(-m τ)`. -/
noncomputable def charFun (k₁ k₂ η γ τ : ℝ) (m : ℂ) : ℂ :=
  m ^ 2 + (γ : ℂ) * m * Complex.exp (-m * (τ : ℂ)) +
    (((k₁ + k₂) / η : ℝ) : ℂ) * m +
    (((γ * k₁) / η : ℝ) : ℂ) * Complex.exp (-m * (τ : ℂ))

theorem charFun_def (k₁ k₂ η γ τ : ℝ) (m : ℂ) :
    charFun k₁ k₂ η γ τ m =
      m ^ 2 + (γ : ℂ) * m * Complex.exp (-m * (τ : ℂ)) +
        (((k₁ + k₂) / η : ℝ) : ℂ) * m +
        (((γ * k₁) / η : ℝ) : ℂ) * Complex.exp (-m * (τ : ℂ)) :=
  rfl

@[simp]
theorem charFun_apply (k₁ k₂ η γ τ : ℝ) (m : ℂ) :
    charFun k₁ k₂ η γ τ m =
      m ^ 2 + (γ : ℂ) * m * Complex.exp (-m * (τ : ℂ)) +
        (((k₁ + k₂) / η : ℝ) : ℂ) * m +
        (((γ * k₁) / η : ℝ) : ℂ) * Complex.exp (-m * (τ : ℂ)) :=
  rfl

/-- The determinant of the characteristic matrix `M(m)` equals `charFun`. -/
theorem det_charMatrix_eq_charFun {k₁ k₂ η γ τ : ℝ} (hη : η ≠ 0) (m : ℂ) :
    (charMatrix k₁ k₂ η γ τ m).det = charFun k₁ k₂ η γ τ m := by
  rw [Matrix.det_fin_two]
  simp only [charMatrix_apply, Matrix.one_apply, stateMatrixA_apply, stateMatrixB_apply,
    charFun_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_zero]
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  norm_num
  field_simp [hηC]
  ring

/-- Existence of a nonzero characteristic eigenvector `v ∈ ℂ²` for `M(m) v = 0` is equivalent to
`charFun k₁ k₂ η γ τ m = 0`. -/
theorem exists_nonzero_charVec_iff_charFun_eq_zero {k₁ k₂ η γ τ : ℝ} (hη : η ≠ 0) (m : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (charMatrix k₁ k₂ η γ τ m).mulVec v = 0) ↔
      charFun k₁ k₂ η γ τ m = 0 := by
  simpa only [det_charMatrix_eq_charFun hη] using
    (Matrix.exists_mulVec_eq_zero_iff (M := charMatrix k₁ k₂ η γ τ m))

/-- Every nontrivial characteristic root `m` with eigenvector `v` yields a real exponential-mode
solution `ℒ(t) = (l₀, l₀)ᵀ + Re(exp(m t) v)` to the unloaded linear DDE system. -/
theorem real_part_exponential_mode_isLinearDelaySol {k₁ k₂ η γ τ l₀ : ℝ}
    (hη : η ≠ 0) {m : ℂ} {v : Fin 2 → ℂ}
    (hv : (charMatrix k₁ k₂ η γ τ m).mulVec v = 0) :
    IsLinearDelaySol k₁ k₂ η γ τ l₀
      (fun t ↦ l₀ + (Complex.exp (m * (t : ℂ)) * v 0).re)
      (fun t ↦ l₀ + (Complex.exp (m * (t : ℂ)) * v 1).re) := by
  rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη]
  have hv0 : m * v 0 + (((k₁ + k₂) / η : ℝ) : ℂ) * v 0 +
      (((-k₂ / η : ℝ) : ℂ) * v 1) = 0 := by
    have h0 := congr_fun hv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, charMatrix_apply, Matrix.one_apply,
      stateMatrixA_apply, stateMatrixB_apply, Pi.zero_apply] at h0
    norm_num at h0
    push_cast at h0 ⊢
    linear_combination h0
  have hv1 : m * v 1 + Complex.exp (-m * (τ : ℂ)) * (-(γ : ℂ)) * v 0 +
      Complex.exp (-m * (τ : ℂ)) * (γ : ℂ) * v 1 = 0 := by
    have h1 := congr_fun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, charMatrix_apply, Matrix.one_apply,
      stateMatrixA_apply, stateMatrixB_apply, Pi.zero_apply] at h1
    norm_num at h1
    simp only [neg_mul] at h1 ⊢
    linear_combination h1
  intro t _
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (m * (s : ℂ)))
      (m * Complex.exp (m * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ m * (s : ℂ)) (m * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul m
    simpa [mul_one, mul_comm] using h1.cexp
  refine ⟨?_, ?_⟩
  · have hd0 : HasDerivAt (fun s : ℝ ↦ l₀ + (Complex.exp (m * (s : ℂ)) * v 0).re)
        ((m * Complex.exp (m * (t : ℂ)) * v 0).re) t := by
      have hre := (Complex.reCLM.hasFDerivAt (x := Complex.exp (m * (t : ℂ)) * v 0)).comp_hasDerivAt
        t (hd_exp.mul_const (v 0))
      simpa only [Function.comp_def, Complex.reCLM_apply] using hre.const_add l₀
    convert hd0 using 1
    have hmul : m * Complex.exp (m * (t : ℂ)) * v 0 =
        -(((((k₁ + k₂) / η : ℝ) : ℂ)) * (Complex.exp (m * (t : ℂ)) * v 0) +
          (((-k₂ / η : ℝ) : ℂ)) * (Complex.exp (m * (t : ℂ)) * v 1)) := by
      linear_combination Complex.exp (m * (t : ℂ)) * hv0
    rw [hmul]
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hη]
    ring
  · have hd1 : HasDerivAt (fun s : ℝ ↦ l₀ + (Complex.exp (m * (s : ℂ)) * v 1).re)
        ((m * Complex.exp (m * (t : ℂ)) * v 1).re) t := by
      have hre := (Complex.reCLM.hasFDerivAt (x := Complex.exp (m * (t : ℂ)) * v 1)).comp_hasDerivAt
        t (hd_exp.mul_const (v 1))
      simpa only [Function.comp_def, Complex.reCLM_apply] using hre.const_add l₀
    convert hd1 using 1
    have hexp_shift : Complex.exp (m * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (m * (t : ℂ)) * Complex.exp (-m * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hmul : m * Complex.exp (m * (t : ℂ)) * v 1 =
        (γ : ℂ) * (Complex.exp (m * (t : ℂ)) * Complex.exp (-m * (τ : ℂ)) * v 0 -
          Complex.exp (m * (t : ℂ)) * Complex.exp (-m * (τ : ℂ)) * v 1) := by
      linear_combination Complex.exp (m * (t : ℂ)) * hv1
    rw [hmul, ← hexp_shift]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_sub_add_left_eq_sub]

/-- Any finite superposition of characteristic exponential modes added to the rest state
`(l₀, l₀)` yields a real solution to the unloaded linear DDE system. -/
theorem sum_real_part_exponential_modes_isLinearDelaySol {ι : Type*} {k₁ k₂ η γ τ l₀ : ℝ}
    (hη : η ≠ 0) (s : Finset ι) (m : ι → ℂ) (v : ι → Fin 2 → ℂ)
    (hv : ∀ i ∈ s, (charMatrix k₁ k₂ η γ τ (m i)).mulVec (v i) = 0) :
    IsLinearDelaySol k₁ k₂ η γ τ l₀
      (fun t ↦ l₀ + ∑ i ∈ s, (Complex.exp (m i * (t : ℂ)) * v i 0).re)
      (fun t ↦ l₀ + ∑ i ∈ s, (Complex.exp (m i * (t : ℂ)) * v i 1).re) := by
  rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη]
  intro t ht
  have hmode : ∀ i ∈ s,
      HasDerivAt (fun x : ℝ ↦ (Complex.exp (m i * (x : ℂ)) * v i 0).re)
        ((-(k₁ * (Complex.exp (m i * (t : ℂ)) * v i 0).re) -
          k₂ * ((Complex.exp (m i * (t : ℂ)) * v i 0).re -
            (Complex.exp (m i * (t : ℂ)) * v i 1).re)) / η) t ∧
      HasDerivAt (fun x : ℝ ↦ (Complex.exp (m i * (x : ℂ)) * v i 1).re)
        (γ * ((Complex.exp (m i * ((t - τ : ℝ) : ℂ)) * v i 0).re -
          (Complex.exp (m i * ((t - τ : ℝ) : ℂ)) * v i 1).re)) t := by
    intro i hi
    have hsol := real_part_exponential_mode_isLinearDelaySol (l₀ := 0) hη (hv i hi)
    rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη] at hsol
    simpa only [zero_add, zero_sub, sub_zero] using hsol t ht
  refine ⟨?_, ?_⟩
  · have hsum := (HasDerivAt.fun_sum fun i hi ↦ (hmode i hi).1).const_add l₀
    convert hsum using 1
    rw [← Finset.sum_div]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      add_sub_cancel_left, add_sub_add_left_eq_sub, zero_sub]
  · have hsum := (HasDerivAt.fun_sum fun i hi ↦ (hmode i hi).2).const_add l₀
    convert hsum using 1
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, add_sub_add_left_eq_sub]

/-- Real part of `charFun` at `m = α + i β`. -/
theorem charFun_re (k₁ k₂ η γ τ α β : ℝ) :
    (charFun k₁ k₂ η γ τ ((α : ℂ) + (β : ℂ) * Complex.I)).re =
      α ^ 2 - β ^ 2 + (k₁ + k₂) / η * α +
        γ * Real.exp (-α * τ) * ((α + k₁ / η) * Real.cos (β * τ) + β * Real.sin (β * τ)) := by
  simp only [charFun_apply]
  have hexp : Complex.exp (-((α : ℂ) + (β : ℂ) * Complex.I) * (τ : ℂ)) =
      (Real.exp (-α * τ) : ℂ) *
        ((Real.cos (β * τ) : ℂ) - (Real.sin (β * τ) : ℂ) * Complex.I) := by
    have harg : -((α : ℂ) + (β : ℂ) * Complex.I) * (τ : ℂ) =
        ((-α * τ : ℝ) : ℂ) + ((-(β * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp]
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of `charFun` at `m = α + i β`. -/
theorem charFun_im (k₁ k₂ η γ τ α β : ℝ) :
    (charFun k₁ k₂ η γ τ ((α : ℂ) + (β : ℂ) * Complex.I)).im =
      2 * α * β + (k₁ + k₂) / η * β +
        γ * Real.exp (-α * τ) * (β * Real.cos (β * τ) - (α + k₁ / η) * Real.sin (β * τ)) := by
  simp only [charFun_apply]
  have hexp : Complex.exp (-((α : ℂ) + (β : ℂ) * Complex.I) * (τ : ℂ)) =
      (Real.exp (-α * τ) : ℂ) *
        ((Real.cos (β * τ) : ℂ) - (Real.sin (β * τ) : ℂ) * Complex.I) := by
    have harg : -((α : ℂ) + (β : ℂ) * Complex.I) * (τ : ℂ) =
        ((-α * τ : ℝ) : ℂ) + ((-(β * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp]
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Conjugate symmetry of the characteristic quasipolynomial: `f(m̄) = f(m)̄`. -/
theorem charFun_conj (k₁ k₂ η γ τ : ℝ) (m : ℂ) :
    charFun k₁ k₂ η γ τ (starRingEnd ℂ m) = starRingEnd ℂ (charFun k₁ k₂ η γ τ m) := by
  simp only [charFun_apply, map_add, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
    map_neg]

/-- The characteristic quasipolynomial is complex-differentiable everywhere on `ℂ`. -/
theorem differentiable_charFun (k₁ k₂ η γ τ : ℝ) : Differentiable ℂ (charFun k₁ k₂ η γ τ) := by
  intro m
  unfold charFun
  have hexp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-z * (τ : ℂ))) m :=
    (differentiableAt_id.neg.mul_const (τ : ℂ)).cexp
  exact (((differentiableAt_id.pow 2).add
    (((differentiableAt_const _).mul differentiableAt_id).mul hexp)).add
    ((differentiableAt_const _).mul differentiableAt_id)).add
    ((differentiableAt_const _).mul hexp)

/-- The characteristic quasipolynomial is analytic on any open set `s ⊆ ℂ`. -/
theorem analyticOnNhd_charFun (k₁ k₂ η γ τ : ℝ) {s : Set ℂ} (hs : IsOpen s) :
    AnalyticOnNhd ℂ (charFun k₁ k₂ η γ τ) s :=
  (differentiable_charFun k₁ k₂ η γ τ).differentiableOn.analyticOnNhd hs

/-- Real D-curve `R(ω) = Re f(i ω)`. -/
noncomputable def dCurveRe (k₁ η γ τ ω : ℝ) : ℝ :=
  -ω ^ 2 + γ * (k₁ / η * Real.cos (ω * τ) + ω * Real.sin (ω * τ))

theorem dCurveRe_def (k₁ η γ τ ω : ℝ) :
    dCurveRe k₁ η γ τ ω =
      -ω ^ 2 + γ * (k₁ / η * Real.cos (ω * τ) + ω * Real.sin (ω * τ)) :=
  rfl

@[simp]
theorem dCurveRe_apply (k₁ η γ τ ω : ℝ) :
    dCurveRe k₁ η γ τ ω =
      -ω ^ 2 + γ * (k₁ / η * Real.cos (ω * τ) + ω * Real.sin (ω * τ)) :=
  rfl

/-- Imaginary D-curve `S(ω) = Im f(i ω)`. -/
noncomputable def dCurveIm (k₁ k₂ η γ τ ω : ℝ) : ℝ :=
  (k₁ + k₂) / η * ω + γ * (ω * Real.cos (ω * τ) - k₁ / η * Real.sin (ω * τ))

theorem dCurveIm_def (k₁ k₂ η γ τ ω : ℝ) :
    dCurveIm k₁ k₂ η γ τ ω =
      (k₁ + k₂) / η * ω + γ * (ω * Real.cos (ω * τ) - k₁ / η * Real.sin (ω * τ)) :=
  rfl

@[simp]
theorem dCurveIm_apply (k₁ k₂ η γ τ ω : ℝ) :
    dCurveIm k₁ k₂ η γ τ ω =
      (k₁ + k₂) / η * ω + γ * (ω * Real.cos (ω * τ) - k₁ / η * Real.sin (ω * τ)) :=
  rfl

/-- Linear lower-bound polynomial `S⁻(ω) = ((k₁ + k₂) / η - γ - (k₁ / η) γ τ) ω`. -/
noncomputable def dCurveImLower (k₁ k₂ η γ τ ω : ℝ) : ℝ :=
  ((k₁ + k₂) / η - γ - k₁ / η * γ * τ) * ω

theorem dCurveImLower_def (k₁ k₂ η γ τ ω : ℝ) :
    dCurveImLower k₁ k₂ η γ τ ω = ((k₁ + k₂) / η - γ - k₁ / η * γ * τ) * ω :=
  rfl

@[simp]
theorem dCurveImLower_apply (k₁ k₂ η γ τ ω : ℝ) :
    dCurveImLower k₁ k₂ η γ τ ω = ((k₁ + k₂) / η - γ - k₁ / η * γ * τ) * ω :=
  rfl

/-- Analytical stability margin `k₁ + k₂ - γ η - k₁ γ τ`. -/
def stabilityMargin (k₁ k₂ η γ τ : ℝ) : ℝ :=
  k₁ + k₂ - γ * η - k₁ * γ * τ

theorem stabilityMargin_def (k₁ k₂ η γ τ : ℝ) :
    stabilityMargin k₁ k₂ η γ τ = k₁ + k₂ - γ * η - k₁ * γ * τ :=
  rfl

@[simp]
theorem stabilityMargin_apply (k₁ k₂ η γ τ : ℝ) :
    stabilityMargin k₁ k₂ η γ τ = k₁ + k₂ - γ * η - k₁ * γ * τ :=
  rfl

/-- `R(ω)` equals `Re f(i ω)`. -/
theorem dCurveRe_eq_charFun_re (k₁ k₂ η γ τ ω : ℝ) :
    dCurveRe k₁ η γ τ ω = (charFun k₁ k₂ η γ τ ((ω : ℂ) * Complex.I)).re := by
  have h := charFun_re k₁ k₂ η γ τ 0 ω
  simpa [dCurveRe_apply] using h.symm

/-- `S(ω)` equals `Im f(i ω)`. -/
theorem dCurveIm_eq_charFun_im (k₁ k₂ η γ τ ω : ℝ) :
    dCurveIm k₁ k₂ η γ τ ω = (charFun k₁ k₂ η γ τ ((ω : ℂ) * Complex.I)).im := by
  have h := charFun_im k₁ k₂ η γ τ 0 ω
  simpa [dCurveIm_apply] using h.symm

/-- Lower-bound inequality `S⁻(ω) ≤ S(ω)` for all `ω > 0`. -/
theorem dCurveImLower_le_dCurveIm {k₁ k₂ η γ τ ω : ℝ}
    (hk₁ : 0 < k₁) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ) (hω : 0 < ω) :
    dCurveImLower k₁ k₂ η γ τ ω ≤ dCurveIm k₁ k₂ η γ τ ω := by
  simp only [dCurveImLower_apply, dCurveIm_apply]
  have hcos : -1 ≤ Real.cos (ω * τ) := Real.neg_one_le_cos (ω * τ)
  have hsin : Real.sin (ω * τ) ≤ ω * τ := Real.sin_le (mul_nonneg hω.le hτ)
  have hkη : 0 < k₁ / η := div_pos hk₁ hη
  have h1 : -ω ≤ ω * Real.cos (ω * τ) := by nlinarith
  have h2 : -(k₁ / η * (ω * τ)) ≤ -(k₁ / η * Real.sin (ω * τ)) := by nlinarith
  have h3 : γ * (-ω - k₁ / η * (ω * τ)) ≤ γ * (ω * Real.cos (ω * τ) - k₁ / η * Real.sin (ω * τ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.le
  linarith

/-- Strict positivity `0 < S⁻(ω)` for `ω > 0` whenever the stability margin is positive. -/
theorem dCurveImLower_pos_of_stabilityMargin_pos {k₁ k₂ η γ τ ω : ℝ}
    (hη : 0 < η) (hω : 0 < ω) (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ) :
    0 < dCurveImLower k₁ k₂ η γ τ ω := by
  simp only [dCurveImLower_apply, stabilityMargin_apply] at hmargin ⊢
  have hcoeff : 0 < (k₁ + k₂) / η - γ - k₁ / η * γ * τ := by
    have hdiv : 0 < (k₁ + k₂ - γ * η - k₁ * γ * τ) / η := div_pos hmargin hη
    convert hdiv using 1
    field_simp [hη.ne']
  exact mul_pos hcoeff hω

/-- No root of the characteristic quasipolynomial lies on the imaginary axis when the stability
margin `k₁ + k₂ - γ η - k₁ γ τ` is strictly positive. -/
theorem charFun_ne_zero_of_re_eq_zero {k₁ k₂ η γ τ : ℝ}
    (hk₁ : 0 < k₁) (hη : 0 < η) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (hmargin : 0 < stabilityMargin k₁ k₂ η γ τ)
    {m : ℂ} (hre : m.re = 0) :
    charFun k₁ k₂ η γ τ m ≠ 0 := by
  have hm : m = (m.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
  rw [hm]
  rcases lt_trichotomy m.im 0 with hneg | hzero | hpos
  · intro hroot
    have hconj : charFun k₁ k₂ η γ τ (starRingEnd ℂ ((m.im : ℂ) * Complex.I)) = 0 := by
      rw [charFun_conj, hroot, map_zero]
    have hstar : starRingEnd ℂ ((m.im : ℂ) * Complex.I) = ((-m.im : ℝ) : ℂ) * Complex.I := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hstar] at hconj
    have him := congr_arg Complex.im hconj
    rw [← dCurveIm_eq_charFun_im, Complex.zero_im] at him
    have hpos_neg : 0 < -m.im := neg_pos.mpr hneg
    have hlt := lt_of_lt_of_le (dCurveImLower_pos_of_stabilityMargin_pos hη hpos_neg hmargin)
      (dCurveImLower_le_dCurveIm hk₁ hη hγ hτ hpos_neg)
    linarith
  · rw [hzero, Complex.ofReal_zero, zero_mul]
    intro hroot
    have h0 : charFun k₁ k₂ η γ τ 0 = (((γ * k₁) / η : ℝ) : ℂ) := by
      simp [charFun_apply]
    rw [h0, Complex.ofReal_eq_zero] at hroot
    have hpos0 : 0 < (γ * k₁) / η := div_pos (mul_pos hγ hk₁) hη
    linarith
  · intro hroot
    have him := congr_arg Complex.im hroot
    rw [← dCurveIm_eq_charFun_im, Complex.zero_im] at him
    have hlt := lt_of_lt_of_le (dCurveImLower_pos_of_stabilityMargin_pos hη hpos hmargin)
      (dCurveImLower_le_dCurveIm hk₁ hη hγ hτ hpos)
    linarith

/-- Counterexample showing that the printed alternating sum without the sign function fails to
equal `-1` at the Hurwitz-stable parameter point `(k₁, k₂, η, γ, τ) = (1, 1, 1, 1, 0)`: the
stability margin is strictly positive, `ω = 1` is the unique non-negative root of `R(ω)`, and
`S(1) = 3`, so `(-1)^1 S(1) = -3 ≠ -1`, whereas `(-1)^1 sgn(S(1)) = -1`. -/
theorem printedStepanSum_ne_neg_one_of_stable :
    0 < stabilityMargin 1 1 1 1 0 ∧
      dCurveRe 1 1 1 0 1 = 0 ∧
      (∀ ω : ℝ, 0 ≤ ω → dCurveRe 1 1 1 0 ω = 0 → ω = 1) ∧
      dCurveIm 1 1 1 1 0 1 = 3 ∧
      (-1 : ℝ) ^ 1 * dCurveIm 1 1 1 1 0 1 = -3 ∧
      (-1 : ℝ) ^ 1 * dCurveIm 1 1 1 1 0 1 ≠ -1 ∧
      (-1 : ℝ) ^ 1 * (if 0 < dCurveIm 1 1 1 1 0 1 then (1 : ℝ) else -1) = -1 := by
  have hS : dCurveIm 1 1 1 1 0 1 = 3 := by
    simp only [dCurveIm_apply]
    norm_num
  refine ⟨?_, ?_, ?_, hS, ?_, ?_, ?_⟩
  · simp only [stabilityMargin_apply]
    norm_num
  · simp only [dCurveRe_apply]
    norm_num
  · intro ω hω hR
    simp only [dCurveRe_apply, mul_zero, Real.cos_zero, Real.sin_zero, div_one, mul_one,
      add_zero] at hR
    nlinarith
  · rw [hS]
    norm_num
  · rw [hS]
    norm_num
  · rw [hS]
    norm_num

end

end Papers.arxiv_2101_07372
