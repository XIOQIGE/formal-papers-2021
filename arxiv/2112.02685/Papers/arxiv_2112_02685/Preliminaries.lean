module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, M. Mazza, S.
   Serra-Capizzano, "On the extreme eigenvalues and asymptotic conditioning of a class of
   Toeplitz matrix-sequences arising from fractional problems", arXiv:2112.02685,
   https://arxiv.org/abs/2112.02685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Toeplitz.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2112_02685.Defs

import PaperLib.Analysis.Toeplitz.Positivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Preliminaries on Toeplitz Linear Positive Operators and Loewner Spectral Bounds

This module formalizes Section 2 (`sec:preliminaries`) of Bogoya, Grudsky, Mazza, and
Serra-Capizzano (`arXiv:2112.02685`):
- Linearity, Hermiticity, real symmetry for even symbols, positivity, strong positivity, and
  monotonicity of the 1D Toeplitz operator `Matrix.toeplitz1D` on `L^1([-π, π])`.
- Quadratic-form integral representation of `Matrix.toeplitz1D` and a Parseval–Cauchy–Schwarz
  lower bound on the smallest eigenvalue.
- Loewner-order monotonicity for `minEigenvalue`, `maxEigenvalue`, positive scaling, and two-sided
  spectral / `l2CondNumber` bounds (`l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`).
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

namespace Papers.arxiv_2112_02685

/-! ### 1. Linearity, Hermiticity, and Real Symmetry of 1D Toeplitz Matrices -/

private lemma norm_exp_neg_I_mul_int (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * θ)‖ = 1 := by
  have harg : -Complex.I * (k : ℂ) * θ = ((-(k * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma integrableOn_mul_exp_neg_I {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume) (k : ℤ) :
    IntegrableOn (fun θ ↦ g θ * Complex.exp (-Complex.I * (k : ℂ) * θ))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * θ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with θ
  rw [norm_mul, norm_exp_neg_I_mul_int, mul_one]

/-- Almost-everywhere equal symbols on `[-π, π]` have identical 1D Fourier coefficients. -/
theorem fourierCoeff1D_congr_ae {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g₂) (k : ℤ) :
    MeasureTheory.fourierCoeff1D g₁ k = MeasureTheory.fourierCoeff1D g₂ k := by
  simp only [MeasureTheory.fourierCoeff1D_def]
  congr 1
  exact integral_congr_ae (h.mono fun θ hθ ↦ by dsimp only; rw [hθ])

/-- The 1D Fourier coefficients of the zero symbol vanish. -/
private lemma fourierCoeff1D_zero (k : ℤ) :
    MeasureTheory.fourierCoeff1D (0 : ℝ → ℂ) k = 0 := by
  simp [MeasureTheory.fourierCoeff1D_def]

/-- Additivity of 1D Fourier coefficients for integrable symbols on `[-π, π]`. -/
theorem fourierCoeff1D_add {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ g₁ θ + g₂ θ) k =
      MeasureTheory.fourierCoeff1D g₁ k + MeasureTheory.fourierCoeff1D g₂ k := by
  simp only [MeasureTheory.fourierCoeff1D_def, add_mul]
  rw [integral_add (integrableOn_mul_exp_neg_I hg₁ k) (integrableOn_mul_exp_neg_I hg₂ k), mul_add]

/-- Complex scalar homogeneity of 1D Fourier coefficients. -/
theorem fourierCoeff1D_smul (c : ℂ) (g : ℝ → ℂ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ c * g θ) k = c * MeasureTheory.fourierCoeff1D g k := by
  simp only [MeasureTheory.fourierCoeff1D_def, mul_assoc, integral_const_mul]
  ring

/-- Subtractivity of 1D Fourier coefficients for integrable symbols on `[-π, π]`. -/
theorem fourierCoeff1D_sub {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ g₁ θ - g₂ θ) k =
      MeasureTheory.fourierCoeff1D g₁ k - MeasureTheory.fourierCoeff1D g₂ k := by
  simp only [MeasureTheory.fourierCoeff1D_def, sub_mul]
  rw [integral_sub (integrableOn_mul_exp_neg_I hg₁ k) (integrableOn_mul_exp_neg_I hg₂ k), mul_sub]

/-- Finite-sum linearity of 1D Fourier coefficients for integrable symbols on `[-π, π]`. -/
theorem fourierCoeff1D_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Icc (-Real.pi) Real.pi) volume) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun θ ↦ ∑ i ∈ s, g i θ) k =
      ∑ i ∈ s, MeasureTheory.fourierCoeff1D (g i) k := by
  simp only [MeasureTheory.fourierCoeff1D_def, Finset.sum_mul]
  rw [integral_finsetSum s fun i hi ↦ integrableOn_mul_exp_neg_I (hg i hi) k, Finset.mul_sum]

/-- Almost-everywhere equal symbols on `[-π, π]` generate identical 1D Toeplitz matrices. -/
theorem toeplitz1D_congr_ae (n : ℕ) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g₂) :
    Matrix.toeplitz1D n g₁ = Matrix.toeplitz1D n g₂ := by
  ext s t
  simp only [Matrix.toeplitz1D_apply]
  exact fourierCoeff1D_congr_ae h _

/-- The zero symbol generates the zero Toeplitz matrix. -/
theorem toeplitz1D_zero (n : ℕ) : Matrix.toeplitz1D n (0 : ℝ → ℂ) = 0 := by
  ext s t
  simp [Matrix.toeplitz1D_apply, fourierCoeff1D_zero]

/-- Additivity of `Matrix.toeplitz1D` (Section 2, Linearity). -/
theorem toeplitz1D_add (n : ℕ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) :
    Matrix.toeplitz1D n (fun θ ↦ g₁ θ + g₂ θ) =
      Matrix.toeplitz1D n g₁ + Matrix.toeplitz1D n g₂ := by
  ext s t
  simp only [Matrix.toeplitz1D_apply, Matrix.add_apply]
  exact fourierCoeff1D_add hg₁ hg₂ _

/-- Scalar homogeneity of `Matrix.toeplitz1D` (Section 2, Linearity). -/
theorem toeplitz1D_smul (n : ℕ) (c : ℂ) (g : ℝ → ℂ) :
    Matrix.toeplitz1D n (fun θ ↦ c * g θ) = c • Matrix.toeplitz1D n g := by
  ext s t
  simp only [Matrix.toeplitz1D_apply, Matrix.smul_apply, smul_eq_mul]
  exact fourierCoeff1D_smul c g _

/-- Subtractivity of `Matrix.toeplitz1D`. -/
theorem toeplitz1D_sub (n : ℕ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) :
    Matrix.toeplitz1D n (fun θ ↦ g₁ θ - g₂ θ) =
      Matrix.toeplitz1D n g₁ - Matrix.toeplitz1D n g₂ := by
  ext s t
  simp only [Matrix.toeplitz1D_apply, Matrix.sub_apply]
  exact fourierCoeff1D_sub hg₁ hg₂ _

/-- Linearity `T_n(α f + β g) = α T_n(f) + β T_n(g)` of the Toeplitz operator (Section 2). -/
theorem toeplitz1D_linearComb (n : ℕ) (α β : ℂ) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) :
    Matrix.toeplitz1D n (fun θ ↦ α * g₁ θ + β * g₂ θ) =
      α • Matrix.toeplitz1D n g₁ + β • Matrix.toeplitz1D n g₂ := by
  rw [toeplitz1D_add n (hg₁.const_mul α) (hg₂.const_mul β),
    toeplitz1D_smul, toeplitz1D_smul]

/-- Finite-sum linearity of `Matrix.toeplitz1D`. -/
theorem toeplitz1D_sum (n : ℕ) {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Icc (-Real.pi) Real.pi) volume) :
    Matrix.toeplitz1D n (fun θ ↦ ∑ i ∈ s, g i θ) =
      ∑ i ∈ s, Matrix.toeplitz1D n (g i) := by
  ext a b
  simp only [Matrix.toeplitz1D_apply, Matrix.sum_apply]
  exact fourierCoeff1D_sum s g hg _

/-- Conjugate symmetry of 1D Fourier coefficients for real-valued symbols:
`star (fourierCoeff1D g k) = fourierCoeff1D g (-k)`. -/
theorem star_fourierCoeff1D_of_ae_real {g : ℝ → ℂ}
    (hg : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g θ).im = 0) (k : ℤ) :
    star (MeasureTheory.fourierCoeff1D g k) = MeasureTheory.fourierCoeff1D g (-k) := by
  rw [MeasureTheory.fourierCoeff1D_def, MeasureTheory.fourierCoeff1D_def,
    Complex.star_def, map_mul,
    show starRingEnd ℂ ((2 * (Real.pi : ℂ))⁻¹) = (2 * (Real.pi : ℂ))⁻¹ by
      simp [Complex.conj_ofReal, map_ofNat],
    ← integral_conj]
  congr 1
  refine integral_congr_ae (hg.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_eq_iff_im.mpr hθ, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_I]

/-- If `g` is real-valued a.e. on `[-π, π]`, then `T_n(g)` is Hermitian (Section 2). -/
theorem isHermitian_toeplitz1D_of_ae_real (n : ℕ) {g : ℝ → ℂ}
    (hg : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g θ).im = 0) :
    (Matrix.toeplitz1D n g).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, Matrix.toeplitz1D_apply]
  rw [star_fourierCoeff1D_of_ae_real hg, neg_sub]

/-- For any real-valued symbol `f : ℝ → ℝ`, `T_n(f)` is Hermitian. -/
theorem isHermitian_toeplitz1D_ofReal (n : ℕ) (f : ℝ → ℝ) :
    (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ))).IsHermitian :=
  isHermitian_toeplitz1D_of_ae_real n (Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_im _)

/-- Almost-everywhere evenness of `g` on `[-π, π]` implies
`fourierCoeff1D g (-k) = fourierCoeff1D g k`. -/
theorem fourierCoeff1D_neg_of_even {g : ℝ → ℂ}
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), g (-θ) = g θ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D g (-k) = MeasureTheory.fourierCoeff1D g k := by
  rw [MeasureTheory.fourierCoeff1D_def, MeasureTheory.fourierCoeff1D_def]
  congr 1
  let h₁ : ℝ → ℂ := fun θ ↦ g θ * Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * θ)
  let h₂ : ℝ → ℂ := fun θ ↦ g θ * Complex.exp (-Complex.I * (k : ℂ) * θ)
  have hmem : ∀ θ : ℝ, -θ ∈ Set.Icc (-Real.pi) Real.pi ↔ θ ∈ Set.Icc (-Real.pi) Real.pi :=
    fun θ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hind : (fun θ ↦ (Set.Icc (-Real.pi) Real.pi).indicator h₁ (-θ)) =ᵐ[volume]
      (Set.Icc (-Real.pi) Real.pi).indicator h₂ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp heven] with θ hθ_even
    by_cases hθ : θ ∈ Set.Icc (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem ((hmem θ).mpr hθ), Set.indicator_of_mem hθ]
      dsimp only [h₁, h₂]
      rw [hθ_even hθ]
      congr 2
      push_cast; ring
    · rw [Set.indicator_of_notMem (mt (hmem θ).mp hθ), Set.indicator_of_notMem hθ]
  calc ∫ θ in Set.Icc (-Real.pi) Real.pi, h₁ θ
      = ∫ θ, (Set.Icc (-Real.pi) Real.pi).indicator h₁ θ :=
        (integral_indicator measurableSet_Icc).symm
    _ = ∫ θ, (Set.Icc (-Real.pi) Real.pi).indicator h₁ (-θ) := (integral_neg_eq_self _ volume).symm
    _ = ∫ θ, (Set.Icc (-Real.pi) Real.pi).indicator h₂ θ := integral_congr_ae hind
    _ = ∫ θ in Set.Icc (-Real.pi) Real.pi, h₂ θ := integral_indicator measurableSet_Icc

/-- Almost-everywhere real-valued and even symbols on `[-π, π]` have purely real 1D Fourier
coefficients. -/
theorem fourierCoeff1D_im_eq_zero_of_ae_real_of_ae_even {g : ℝ → ℂ}
    (hreal : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g θ).im = 0)
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), g (-θ) = g θ) (k : ℤ) :
    (MeasureTheory.fourierCoeff1D g k).im = 0 := by
  have h1 : star (MeasureTheory.fourierCoeff1D g k) = MeasureTheory.fourierCoeff1D g (-k) :=
    star_fourierCoeff1D_of_ae_real hreal k
  have h2 : MeasureTheory.fourierCoeff1D g (-k) = MeasureTheory.fourierCoeff1D g k :=
    fourierCoeff1D_neg_of_even heven k
  exact Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, h1, h2])

/-- Almost-everywhere real-valued and even symbols generate matrices with all real entries
(Section 2). -/
theorem toeplitz1D_im_eq_zero_of_ae_real_of_ae_even (n : ℕ) {g : ℝ → ℂ}
    (hreal : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g θ).im = 0)
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), g (-θ) = g θ) (s t : Fin n) :
    (Matrix.toeplitz1D n g s t).im = 0 :=
  fourierCoeff1D_im_eq_zero_of_ae_real_of_ae_even hreal heven _

/-- Almost-everywhere even symbols generate symmetric Toeplitz matrices (Section 2). -/
theorem isSymm_toeplitz1D_of_ae_even (n : ℕ) {g : ℝ → ℂ}
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), g (-θ) = g θ) :
    (Matrix.toeplitz1D n g).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply, Matrix.toeplitz1D_apply]
  have hneg : (t.val : ℤ) - (s.val : ℤ) = -((s.val : ℤ) - (t.val : ℤ)) := by ring
  rw [hneg]
  exact fourierCoeff1D_neg_of_even heven _

/-- An a.e. real-valued, a.e. even symbol yields a Toeplitz matrix equal to the coercion of its
real part, which is real symmetric (Section 2). -/
theorem toeplitz1D_eq_map_re_of_ae_real_of_ae_even (n : ℕ) {g : ℝ → ℂ}
    (hreal : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g θ).im = 0)
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), g (-θ) = g θ) :
    Matrix.toeplitz1D n g = ((Matrix.toeplitz1D n g).map Complex.re).map Complex.ofReal := by
  ext s t
  simp only [Matrix.map_apply]
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using
      toeplitz1D_im_eq_zero_of_ae_real_of_ae_even n hreal heven s t

/-- Real-valued a.e. even symbols have purely real 1D Fourier coefficients. -/
theorem fourierCoeff1D_ofReal_im_eq_zero_of_even {f : ℝ → ℝ}
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f (-θ) = f θ) (k : ℤ) :
    (MeasureTheory.fourierCoeff1D (fun θ ↦ (f θ : ℂ)) k).im = 0 :=
  fourierCoeff1D_im_eq_zero_of_ae_real_of_ae_even
    (Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_im _)
    (heven.mono fun _ hθ ↦ congrArg Complex.ofReal hθ) k

/-- Real-valued a.e. even symbols generate complex matrices with all real entries (Section 2). -/
theorem toeplitz1D_ofReal_im_eq_zero_of_even (n : ℕ) {f : ℝ → ℝ}
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f (-θ) = f θ) (s t : Fin n) :
    (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) s t).im = 0 :=
  fourierCoeff1D_ofReal_im_eq_zero_of_even heven _

/-- Real-valued a.e. even symbols generate symmetric Toeplitz matrices (Section 2). -/
theorem isSymm_toeplitz1D_ofReal_of_even (n : ℕ) {f : ℝ → ℝ}
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f (-θ) = f θ) :
    (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ))).IsSymm :=
  isSymm_toeplitz1D_of_ae_even n (heven.mono fun _ hθ ↦ congrArg Complex.ofReal hθ)

/-- A real-valued a.e. even symbol yields a Toeplitz matrix equal to the coercion of its real
part, which is real symmetric. -/
theorem toeplitz1D_ofReal_eq_map_re_of_even (n : ℕ) {f : ℝ → ℝ}
    (heven : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f (-θ) = f θ) :
    Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) =
      ((Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ))).map Complex.re).map Complex.ofReal :=
  toeplitz1D_eq_map_re_of_ae_real_of_ae_even n
    (Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_im _)
    (heven.mono fun _ hθ ↦ congrArg Complex.ofReal hθ)

/-! ### 2. Quadratic Form Representation, Positivity, Strong Positivity, and Monotonicity -/

private lemma star_dotProduct_mulVec_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : Fin n → ℂ) :
    star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
  have hL : star (star x ⬝ᵥ (A *ᵥ x)) =
      ∑ i : Fin n, ∑ j : Fin n, star (x j) * star (A i j) * x i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : star x ⬝ᵥ (A *ᵥ x) =
      ∑ i : Fin n, ∑ j : Fin n, star (x i) * (A i j * x j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : star (A i j) = A j i := hA.apply j i
  rw [hji]
  ring

/-- Quadratic form identity for 1D Toeplitz matrices:
`x* T_n(g) x = (2π)^{-1} ∫_{-π}^{π} g(θ) |∑_s x_s e^{i s θ}|^2 dθ`. -/
theorem quadForm_toeplitz1D_eq_integral (n : ℕ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume) (x : Fin n → ℂ) :
    star x ⬝ᵥ (Matrix.toeplitz1D n g *ᵥ x) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi,
        g θ * ((‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm_sq (θ : ℝ) :
      ((‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ s : Fin n, ∑ t : Fin n,
          star (x s) * x t *
            Complex.exp (-Complex.I * (((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℂ) * θ) := by
    push_cast
    rw [← Complex.mul_conj', Finset.sum_mul]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj, ← Complex.star_def]
    have hexp :
        Complex.exp (Complex.I * (t : ℂ) * θ) *
          Complex.exp ((starRingEnd ℂ) (Complex.I * (s : ℂ) * θ)) =
          Complex.exp (-Complex.I * ((s.val : ℂ) - (t.val : ℂ)) * θ) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      ring
    calc (x t * Complex.exp (Complex.I * (t : ℂ) * θ)) *
            (star (x s) * Complex.exp ((starRingEnd ℂ) (Complex.I * (s : ℂ) * θ)))
        = star (x s) * x t * (Complex.exp (Complex.I * (t : ℂ) * θ) *
            Complex.exp ((starRingEnd ℂ) (Complex.I * (s : ℂ) * θ))) := by ring
      _ = star (x s) * x t *
            Complex.exp (-Complex.I * ((s.val : ℂ) - (t.val : ℂ)) * θ) := by
        rw [hexp]
  have hint_term (s t : Fin n) :
      IntegrableOn (fun θ ↦ star (x s) * x t *
        (g θ * Complex.exp (-Complex.I * (((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℂ) * θ)))
        (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_mul_exp_neg_I hg ((s.val : ℤ) - (t.val : ℤ))).const_mul _
  simp_rw [hnorm_sq, Finset.mul_sum]
  have hrearr :
      (fun θ ↦ ∑ s : Fin n, ∑ t : Fin n,
        g θ * (star (x s) * x t *
          Complex.exp (-Complex.I * (((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℂ) * θ))) =
      fun θ ↦ ∑ s : Fin n, ∑ t : Fin n,
        star (x s) * x t *
          (g θ * Complex.exp (-Complex.I * (((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℂ) * θ)) := by
    ext θ; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hrearr, integral_finsetSum Finset.univ fun s _ ↦
    integrable_finsetSum Finset.univ fun t _ ↦ hint_term s t]
  simp_rw [integral_finsetSum Finset.univ fun t _ ↦ hint_term _ t, integral_const_mul]
  rw [Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.toeplitz1D_apply,
    MeasureTheory.fourierCoeff1D_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Real quadratic form identity for a real-valued integrable symbol `f : ℝ → ℝ`. -/
theorem re_quadForm_toeplitz1D_ofReal (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume) (x : Fin n → ℂ) :
    (star x ⬝ᵥ (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) *ᵥ x)).re =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi,
        f θ * ‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ^ 2 := by
  have hfc : IntegrableOn (fun θ ↦ (f θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
    Complex.ofRealCLM.integrableOn_comp hf
  rw [quadForm_toeplitz1D_eq_integral n hfc x]
  have hofReal :
      (fun θ ↦ (f θ : ℂ) *
        ((‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ)) =
      fun θ ↦ ((f θ * ‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
    ext θ; push_cast; rfl
  rw [hofReal, integral_complex_ofReal]
  have h2pi : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2pi, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Positivity of `Matrix.toeplitz1D`: if `f ∈ L¹([-π, π])` satisfies `f ≥ 0` a.e., then
`T_n(f)` is Hermitian positive semidefinite (Section 2, Positivity). -/
theorem posSemidef_toeplitz1D_of_ae_nonneg (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hnonneg : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ f θ) :
    (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_toeplitz1D_ofReal n f) fun x ↦ ?_
  have hHerm := isHermitian_toeplitz1D_ofReal n f
  have hstar := star_dotProduct_mulVec_of_isHermitian hHerm x
  have him : (star x ⬝ᵥ (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) *ᵥ x)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rwa [← Complex.star_def])
  rw [Complex.le_def]
  refine ⟨?_, by simp [him]⟩
  simp only [Complex.zero_re]
  rw [re_quadForm_toeplitz1D_ofReal n hf x]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  exact hnonneg.mono fun θ hθ ↦ mul_nonneg hθ (sq_nonneg _)

/-- Strong positivity of `Matrix.toeplitz1D`: if `f ∈ L¹([-π, π])` satisfies `f ≥ 0` a.e. and
`f` is not a.e. zero on `[-π, π]`, then `T_n(f)` is Hermitian positive definite (Section 2). -/
theorem posDef_toeplitz1D_of_ae_nonneg_not_ae_zero (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hnonneg : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ f θ)
    (hne : ¬ f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] 0) :
    (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ))).PosDef := by
  let f' : ℝ → ℝ := fun θ ↦ max (f θ) 0
  have hae : f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f' :=
    hnonneg.mono fun θ hθ ↦ (max_eq_left hθ).symm
  have hf'_int : IntegrableOn f' (Set.Icc (-Real.pi) Real.pi) volume :=
    hf.congr_fun_ae hae
  have hpos_int : 0 < ∫ θ in Set.Icc (-Real.pi) Real.pi, f' θ := by
    have hge : 0 ≤ ∫ θ in Set.Icc (-Real.pi) Real.pi, f' θ :=
      integral_nonneg fun θ ↦ le_max_right _ _
    refine lt_of_le_of_ne hge fun hzero ↦ hne ?_
    have hae0 : f' =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun θ ↦ le_max_right (f θ) 0) hf'_int).mp hzero.symm
    exact hae.trans hae0
  have hTeq : Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) =
      Matrix.toeplitz1D n (fun θ ↦ (f' θ : ℂ)) :=
    toeplitz1D_congr_ae n (hae.mono fun θ hθ ↦ congrArg Complex.ofReal hθ)
  rw [hTeq]
  let n1 : Fin 1 → ℕ := fun _ ↦ n
  let g1 : (Fin 1 → ℝ) → ℂ := MeasureTheory.tensorProdFun (fun _ : Fin 1 ↦ fun θ ↦ (f' θ : ℂ))
  have hg1_int : IntegrableOn g1 (MeasureTheory.symmPiBox 1) volume :=
    MeasureTheory.integrableOn_tensorProdFun_symmPiBox _ fun _ ↦
      Complex.ofRealCLM.integrableOn_comp hf'_int
  have hg1_real : ∀ θ ∈ MeasureTheory.symmPiBox 1, (g1 θ).im = 0 := fun θ _ ↦ by
    simp [g1, MeasureTheory.tensorProdFun_apply]
  have hg1_nonneg : ∀ θ ∈ MeasureTheory.symmPiBox 1, 0 ≤ (g1 θ).re := fun θ _ ↦ by
    simp [g1, MeasureTheory.tensorProdFun_apply, f']
  have hg1_pos : 0 < ∫ θ in MeasureTheory.symmPiBox 1, (g1 θ).re := by
    have hre : (fun θ : Fin 1 → ℝ ↦ (g1 θ).re) = fun θ ↦ ∏ i : Fin 1, f' (θ i) := by
      ext θ; simp [g1, MeasureTheory.tensorProdFun_apply]
    rw [hre, MeasureTheory.symmPiBox_def, volume_pi, Measure.restrict_pi_pi,
      integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ) (fun _ ↦ f'),
      Fin.prod_univ_one]
    exact hpos_int
  have hpd_multi : (Matrix.multilevelToeplitz n1 g1).PosDef :=
    Matrix.posDef_multilevelToeplitz_of_nonneg n1 hg1_int hg1_real hg1_nonneg hg1_pos
  have hreindex : (Matrix.multilevelToeplitz n1 g1).reindex
      (finCongr (Fin.prod_univ_one n1)) (finCongr (Fin.prod_univ_one n1)) =
      Matrix.toeplitz1D n (fun θ ↦ (f' θ : ℂ)) := by
    rw [Matrix.multilevelToeplitz_kronProd, Matrix.kronProd_fin_one]
  rw [← hreindex]
  exact Matrix.PosDef.submatrix hpd_multi (finCongr (Fin.prod_univ_one n1)).symm.injective

/-- Monotonicity of `Matrix.toeplitz1D`: `f ≤ g` a.e. on `[-π, π]` implies
`T_n(f) ≤ T_n(g)` in the Loewner order (Section 2). -/
theorem toeplitz1D_le_toeplitz1D_of_ae_le (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume)
    (hle : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f θ ≤ g θ) :
    Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) ≤ Matrix.toeplitz1D n (fun θ ↦ (g θ : ℂ)) := by
  have hfc : IntegrableOn (fun θ ↦ (f θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
    Complex.ofRealCLM.integrableOn_comp hf
  have hgc : IntegrableOn (fun θ ↦ (g θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
    Complex.ofRealCLM.integrableOn_comp hg
  rw [Matrix.le_iff, ← toeplitz1D_sub n hgc hfc]
  have hsub : (fun θ ↦ ((g θ : ℂ) - (f θ : ℂ))) = fun θ ↦ (((g θ - f θ : ℝ) : ℂ)) := by
    ext θ; push_cast; rfl
  rw [hsub]
  exact posSemidef_toeplitz1D_of_ae_nonneg n (hg.sub hf)
    (hle.mono fun θ hθ ↦ sub_nonneg.mpr hθ)

/-- Strict monotonicity of `Matrix.toeplitz1D`: if `f ≤ g` a.e. and `g - f` is not a.e. zero on
`[-π, π]`, then `T_n(g) - T_n(f)` is Hermitian positive definite (Section 2). -/
theorem posDef_toeplitz1D_sub_of_ae_le_not_ae_eq (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume)
    (hle : ∀ᵐ θ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), f θ ≤ g θ)
    (hne : ¬ (fun θ ↦ g θ - f θ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] 0) :
    (Matrix.toeplitz1D n (fun θ ↦ (g θ : ℂ)) -
      Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ))).PosDef := by
  have hfc : IntegrableOn (fun θ ↦ (f θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
    Complex.ofRealCLM.integrableOn_comp hf
  have hgc : IntegrableOn (fun θ ↦ (g θ : ℂ)) (Set.Icc (-Real.pi) Real.pi) volume :=
    Complex.ofRealCLM.integrableOn_comp hg
  rw [← toeplitz1D_sub n hgc hfc]
  have hsub : (fun θ ↦ ((g θ : ℂ) - (f θ : ℂ))) = fun θ ↦ (((g θ - f θ : ℝ) : ℂ)) := by
    ext θ; push_cast; rfl
  rw [hsub]
  exact posDef_toeplitz1D_of_ae_nonneg_not_ae_zero n (hg.sub hf)
    (hle.mono fun θ hθ ↦ sub_nonneg.mpr hθ) hne

/-! ### 3. Loewner Order, Extreme Eigenvalues, and Spectral Condition Number -/

/-- Real scalar multiplication preserves Hermiticity of complex matrices. -/
theorem isHermitian_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (d : ℝ) : ((d : ℂ) • A).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, hA.apply s t, mul_comm]

/-- Positive real scaling preserves `PosDef` for complex matrices. -/
theorem posDef_smul_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    {d : ℝ} (hd : 0 < d) : ((d : ℂ) • A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_smul_real hA.isHermitian d) fun x hx ↦ ?_
  have h1 : star x ⬝ᵥ (((d : ℂ) • A) *ᵥ x) = (d : ℂ) * (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h1]
  exact mul_pos (Complex.zero_lt_real.mpr hd) (hA.dotProduct_mulVec_pos hx)

/-- Positive-coefficient finite sums of positive definite matrices are positive definite. -/
theorem posDef_sum_pos_smul {n : ℕ} {ι : Type*} [Nonempty ι] [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {A : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i, (A i).PosDef) :
    (∑ i : ι, (w i : ℂ) • A i).PosDef := by
  have hHerm : (∑ i : ι, (w i : ℂ) • A i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (isHermitian_smul_real (hA i).isHermitian (w i)).eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  exact (posDef_smul_real (hA i) (hw i)).dotProduct_mulVec_pos hx

/-- Monotonicity of `minEigenvalue` in the Loewner order: `A ≤ B → λ_min(A) ≤ λ_min(B)`. -/
theorem minEigenvalue_le_of_loewner {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hA.minEigenvalue ≤ hB.minEigenvalue := by
  have hC : (B - A).PosSemidef := hAB
  have hC_nonneg : 0 ≤ hC.isHermitian.minEigenvalue :=
    (hC.isHermitian.posSemidef_iff_minEigenvalue_nonneg).mp hC
  have hadd : hA.minEigenvalue + hC.isHermitian.minEigenvalue ≤
      (hA.add hC.isHermitian).minEigenvalue :=
    hA.le_minEigenvalue_add hC.isHermitian
  have heq : (hA.add hC.isHermitian).minEigenvalue = hB.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (add_sub_cancel A B) (hA.add hC.isHermitian) hB
  linarith

/-- Monotonicity of `maxEigenvalue` in the Loewner order: `A ≤ B → λ_max(A) ≤ λ_max(B)`. -/
theorem maxEigenvalue_le_of_loewner {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hA.maxEigenvalue ≤ hB.maxEigenvalue := by
  have hC : (B - A).PosSemidef := hAB
  have hC_nonneg : 0 ≤ hC.isHermitian.minEigenvalue :=
    (hC.isHermitian.posSemidef_iff_minEigenvalue_nonneg).mp hC
  have hneg_max : hC.isHermitian.neg.maxEigenvalue = -hC.isHermitian.minEigenvalue :=
    hC.isHermitian.maxEigenvalue_neg
  have hadd : (hB.add hC.isHermitian.neg).maxEigenvalue ≤
      hB.maxEigenvalue + hC.isHermitian.neg.maxEigenvalue :=
    hB.maxEigenvalue_add_le hC.isHermitian.neg
  have hmat : B + -(B - A) = A := by abel
  have heq : (hB.add hC.isHermitian.neg).maxEigenvalue = hA.maxEigenvalue := by
    have h1 := (hB.add hC.isHermitian.neg).minEigenvalue_neg
    have h2 := hA.minEigenvalue_neg
    have h3 : (hB.add hC.isHermitian.neg).neg.minEigenvalue = hA.neg.minEigenvalue :=
      Matrix.IsHermitian.minEigenvalue_congr (congrArg Neg.neg hmat) _ _
    linarith
  linarith

private lemma posSemidef_sub_minEigenvalue_one {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (A - (hA.minEigenvalue : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have hHermSub := hA.sub (isHermitian_smul_real Matrix.isHermitian_one hA.minEigenvalue)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermSub fun x ↦ ?_
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hinner := hA.minEigenvalue_mul_norm_sq_le_re_inner v
  have hnorm : ‖v‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [v, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      Complex.conj_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hquad : RCLike.re ⟪v, A.toEuclideanLin v⟫_ℂ = (star x ⬝ᵥ (A *ᵥ x)).re := by
    have h1 : ⟪v, A.toEuclideanLin v⟫_ℂ = star x ⬝ᵥ (A *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hlin : (A.toEuclideanLin v).ofLp = A *ᵥ x := rfl
      rw [hlin]
      simp only [v, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp [h1]
  have him : (star x ⬝ᵥ ((A - (hA.minEigenvalue : ℂ) • 1) *ᵥ x)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by
      rw [← Complex.star_def, star_dotProduct_mulVec_of_isHermitian hHermSub])
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hnorm, hquad] at hinner
    linarith
  · rw [Complex.zero_im, him]

private lemma minEigenvalue_smul_one {n : ℕ} [NeZero n] (c : ℝ) :
    (isHermitian_smul_real (Matrix.isHermitian_one (n := Fin n) (α := ℂ)) c).minEigenvalue = c := by
  let hC := isHermitian_smul_real (Matrix.isHermitian_one (n := Fin n) (α := ℂ)) c
  obtain ⟨i, hi⟩ := hC.isLeast_range_eigenvalues_minEigenvalue.1
  have hv := hC.mulVec_eigenvectorBasis i
  have hne : hC.eigenvectorBasis i ≠ 0 := hC.eigenvectorBasis.orthonormal.ne_zero i
  have hv' : (c : ℂ) • ⇑(hC.eigenvectorBasis i) =
      (hC.eigenvalues i : ℂ) • ⇑(hC.eigenvectorBasis i) := by
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using hv
  have hne' : (⇑(hC.eigenvectorBasis i) : Fin n → ℂ) ≠ 0 := by
    intro h0; apply hne; ext k; exact congrFun h0 k
  have hsc := smul_left_injective ℂ hne' hv'
  rw [← hi]
  exact_mod_cast hsc.symm

private lemma mul_minEigenvalue_le_smul {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {d : ℝ} (hd : 0 < d) :
    d * hA.minEigenvalue ≤ (isHermitian_smul_real hA d).minEigenvalue := by
  have h1 := posSemidef_sub_minEigenvalue_one hA
  have hfact : (d : ℂ) • A - ((d * hA.minEigenvalue : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (d : ℂ) • (A - (hA.minEigenvalue : ℂ) • 1) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
  have hpsd : ((d : ℂ) • A -
      ((d * hA.minEigenvalue : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    rw [hfact]
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_smul_real h1.isHermitian d) fun x ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (Complex.zero_le_real.mpr hd.le) (h1.dotProduct_mulVec_nonneg x)
  have hloew : ((d * hA.minEigenvalue : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ (d : ℂ) • A :=
    hpsd
  have hbound := minEigenvalue_le_of_loewner
    (isHermitian_smul_real Matrix.isHermitian_one (d * hA.minEigenvalue))
    (isHermitian_smul_real hA d) hloew
  rwa [minEigenvalue_smul_one] at hbound

/-- Positive real scaling of `minEigenvalue`: `λ_min(d • A) = d * λ_min(A)` for `d > 0`. -/
theorem minEigenvalue_smul_real {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {d : ℝ} (hd : 0 < d) :
    (isHermitian_smul_real hA d).minEigenvalue = d * hA.minEigenvalue := by
  have hle := mul_minEigenvalue_le_smul hA hd
  have hinv := mul_minEigenvalue_le_smul (isHermitian_smul_real hA d) (inv_pos.mpr hd)
  have hcancel : ((d⁻¹ : ℝ) : ℂ) • ((d : ℂ) • A) = A := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul]
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr hcancel
    (isHermitian_smul_real (isHermitian_smul_real hA d) d⁻¹) hA
  rw [hcongr] at hinv
  have hge : (isHermitian_smul_real hA d).minEigenvalue ≤ d * hA.minEigenvalue := by
    have hmul := mul_le_mul_of_nonneg_left hinv hd.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at hmul
  exact le_antisymm hge hle

/-- Positive real scaling of `maxEigenvalue`: `λ_max(d • A) = d * λ_max(A)` for `d > 0`. -/
theorem maxEigenvalue_smul_real {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {d : ℝ} (hd : 0 < d) :
    (isHermitian_smul_real hA d).maxEigenvalue = d * hA.maxEigenvalue := by
  have hneg := minEigenvalue_smul_real hA.neg hd
  have heq : (d : ℂ) • (-A) = -((d : ℂ) • A) := smul_neg (d : ℂ) A
  have hcongr := Matrix.IsHermitian.minEigenvalue_congr heq
    (isHermitian_smul_real hA.neg d) (isHermitian_smul_real hA d).neg
  rw [hcongr, (isHermitian_smul_real hA d).minEigenvalue_neg, hA.minEigenvalue_neg] at hneg
  linarith

/-- For a Hermitian positive definite matrix `A`, `A.l2CondNumber = λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def, hA.l2_opNorm_mul_l2_opNorm_inv]

/-- Two-sided Loewner equivalence `d_* B ≤ A ≤ d^* B` with `0 < d_*`, `0 < d^*`, and `B > 0`
implies `A > 0` together with two-sided bounds on `λ_min`, `λ_max`, and `μ_2`
(used in Theorems 3.1 and 3.2). -/
theorem spectral_bounds_of_loewner_equiv {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) ℂ} {d_star d_upper : ℝ}
    (hd_star : 0 < d_star) (hd_upper : 0 < d_upper)
    (hA_herm : A.IsHermitian) (hB : B.PosDef)
    (hlo : (d_star : ℂ) • B ≤ A) (hhi : A ≤ (d_upper : ℂ) • B) :
    A.PosDef ∧
      (d_star * hB.isHermitian.minEigenvalue ≤ hA_herm.minEigenvalue ∧
        hA_herm.minEigenvalue ≤ d_upper * hB.isHermitian.minEigenvalue) ∧
      (d_star * hB.isHermitian.maxEigenvalue ≤ hA_herm.maxEigenvalue ∧
        hA_herm.maxEigenvalue ≤ d_upper * hB.isHermitian.maxEigenvalue) ∧
      ((d_star / d_upper) * B.l2CondNumber ≤ A.l2CondNumber ∧
        A.l2CondNumber ≤ (d_upper / d_star) * B.l2CondNumber) := by
  have hmin_lo : d_star * hB.isHermitian.minEigenvalue ≤ hA_herm.minEigenvalue := by
    rw [← minEigenvalue_smul_real hB.isHermitian hd_star]
    exact minEigenvalue_le_of_loewner (isHermitian_smul_real hB.isHermitian d_star) hA_herm hlo
  have hmin_hi : hA_herm.minEigenvalue ≤ d_upper * hB.isHermitian.minEigenvalue := by
    rw [← minEigenvalue_smul_real hB.isHermitian hd_upper]
    exact minEigenvalue_le_of_loewner hA_herm (isHermitian_smul_real hB.isHermitian d_upper) hhi
  have hmax_lo : d_star * hB.isHermitian.maxEigenvalue ≤ hA_herm.maxEigenvalue := by
    rw [← maxEigenvalue_smul_real hB.isHermitian hd_star]
    exact maxEigenvalue_le_of_loewner (isHermitian_smul_real hB.isHermitian d_star) hA_herm hlo
  have hmax_hi : hA_herm.maxEigenvalue ≤ d_upper * hB.isHermitian.maxEigenvalue := by
    rw [← maxEigenvalue_smul_real hB.isHermitian hd_upper]
    exact maxEigenvalue_le_of_loewner hA_herm (isHermitian_smul_real hB.isHermitian d_upper) hhi
  have hBmin_pos : 0 < hB.isHermitian.minEigenvalue := hB.minEigenvalue_pos
  have hAmin_pos : 0 < hA_herm.minEigenvalue := lt_of_lt_of_le (mul_pos hd_star hBmin_pos) hmin_lo
  have hA : A.PosDef := (hA_herm.posDef_iff_minEigenvalue_pos).mpr hAmin_pos
  have hBmax_nonneg : 0 ≤ hB.isHermitian.maxEigenvalue :=
    le_trans hBmin_pos.le hB.isHermitian.minEigenvalue_le_maxEigenvalue
  have hcond_lo : (d_star / d_upper) * B.l2CondNumber ≤ A.l2CondNumber := by
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hB,
      l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA]
    have hnum : d_star * hB.isHermitian.maxEigenvalue ≤ hA.isHermitian.maxEigenvalue := hmax_lo
    have hden : hA.isHermitian.minEigenvalue ≤ d_upper * hB.isHermitian.minEigenvalue := hmin_hi
    calc (d_star / d_upper) * (hB.isHermitian.maxEigenvalue / hB.isHermitian.minEigenvalue)
        = (d_star * hB.isHermitian.maxEigenvalue) / (d_upper * hB.isHermitian.minEigenvalue) := by
          ring
      _ ≤ hA.isHermitian.maxEigenvalue / (d_upper * hB.isHermitian.minEigenvalue) :=
          div_le_div_of_nonneg_right hnum (mul_pos hd_upper hBmin_pos).le
      _ ≤ hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue :=
          div_le_div_of_nonneg_left (le_trans (mul_nonneg hd_star.le hBmax_nonneg) hnum)
            hAmin_pos hden
  have hcond_hi : A.l2CondNumber ≤ (d_upper / d_star) * B.l2CondNumber := by
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hB,
      l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA]
    have hnum : hA.isHermitian.maxEigenvalue ≤ d_upper * hB.isHermitian.maxEigenvalue := hmax_hi
    have hden : d_star * hB.isHermitian.minEigenvalue ≤ hA.isHermitian.minEigenvalue := hmin_lo
    calc hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue
        ≤ (d_upper * hB.isHermitian.maxEigenvalue) / hA.isHermitian.minEigenvalue :=
          div_le_div_of_nonneg_right hnum hAmin_pos.le
      _ ≤ (d_upper * hB.isHermitian.maxEigenvalue) / (d_star * hB.isHermitian.minEigenvalue) :=
          div_le_div_of_nonneg_left (mul_nonneg hd_upper.le hBmax_nonneg)
            (mul_pos hd_star hBmin_pos) hden
      _ = (d_upper / d_star) * (hB.isHermitian.maxEigenvalue / hB.isHermitian.minEigenvalue) := by
          ring
  exact ⟨hA, ⟨hmin_lo, hmin_hi⟩, ⟨hmax_lo, hmax_hi⟩, ⟨hcond_lo, hcond_hi⟩⟩

/-! ### 4. Parseval–Cauchy–Schwarz Lower Bound for Toeplitz Minimum Eigenvalues -/

private lemma fourierCoeff1D_one (k : ℤ) :
    MeasureTheory.fourierCoeff1D (fun _ : ℝ ↦ (1 : ℂ)) k = if k = 0 then 1 else 0 := by
  rw [MeasureTheory.fourierCoeff1D_def]
  simp only [one_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    have hsum : ((Real.pi + Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
    rw [hsum, inv_mul_cancel₀ h2pi]
  · have hkc : (-Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ (-Complex.I * (k : ℂ))⁻¹ * Complex.exp (-Complex.I * (k : ℂ) * t))
          (Complex.exp (-Complex.I * (k : ℂ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ (-Complex.I * (k : ℂ)) * (t : ℂ))
          (-Complex.I * (k : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (k : ℂ))
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((-Complex.I * (k : ℂ)) * (t : ℂ)))
          (Complex.exp ((-Complex.I * (k : ℂ)) * (x : ℂ)) * (-Complex.I * (k : ℂ))) x :=
        (Complex.hasDerivAt_exp _).comp x h1
      have h3 := h2.const_mul (-Complex.I * (k : ℂ))⁻¹
      have hcancel : (-Complex.I * (k : ℂ))⁻¹ *
          (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (-Complex.I * (k : ℂ))) =
          Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
        field_simp [hkc]
      simpa only [hcancel] using h3
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * t))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_eq : Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-k, ?_⟩
      push_cast; ring
    rw [hexp_eq, sub_self, mul_zero]

/-- `T_n(1) = I_n`. -/
theorem toeplitz1D_one (n : ℕ) : Matrix.toeplitz1D n (fun _ ↦ (1 : ℂ)) = 1 := by
  ext s t
  simp only [Matrix.toeplitz1D_apply, Matrix.one_apply, fourierCoeff1D_one]
  by_cases h : s = t
  · subst h; simp
  · have hne : (s.val : ℤ) - (t.val : ℤ) ≠ 0 := by
      intro h0; apply h; ext; omega
    simp [h, hne]

/-- If `f ∈ L¹([-π, π])` is nonnegative on `[-π, π]` and satisfies `c ≤ f(θ)` for `|θ| ≥ 1/n`,
then `(1 - 1/π) c ≤ λ_min(T_n(f))`. -/
theorem minEigenvalue_toeplitz1D_lower_bound_of_outer_ge (n : ℕ) [NeZero n]
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    {c : ℝ} (hc : 0 ≤ c)
    (hf_nonneg : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f θ)
    (hf_outer : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, stepSize n ≤ |θ| → c ≤ f θ) :
    (1 - 1 / Real.pi) * c ≤ (isHermitian_toeplitz1D_ofReal n f).minEigenvalue := by
  let hA := isHermitian_toeplitz1D_ofReal n f
  obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let v := hA.eigenvectorBasis i₀
  let x : Fin n → ℂ := fun s ↦ v s
  have hnorm_v : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  have hx_norm_sq : ∑ s : Fin n, ‖x s‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [hnorm_v, one_pow] at hsq
    simpa [x] using hsq.symm
  have hdot : star x ⬝ᵥ x = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have hterm : ∀ s : Fin n, star (x s) * x s = ((‖x s‖ ^ 2 : ℝ) : ℂ) := fun s ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj']
      push_cast; rfl
    simp_rw [hterm, ← Complex.ofReal_sum, hx_norm_sq, Complex.ofReal_one]
  have hquad_eig : (star x ⬝ᵥ (Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) *ᵥ x)).re =
      hA.minEigenvalue := by
    have hv_eig : Matrix.toeplitz1D n (fun θ ↦ (f θ : ℂ)) *ᵥ x = (hA.eigenvalues i₀ : ℂ) • x :=
      hA.mulVec_eigenvectorBasis i₀
    rw [hv_eig, dotProduct_smul, smul_eq_mul, ← hi₀, hdot, mul_one, Complex.ofReal_re]
  rw [← hquad_eig, re_quadForm_toeplitz1D_ofReal n hf x]
  let P : ℝ → ℝ := fun θ ↦ ‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ^ 2
  have hP_cont : Continuous P := by
    refine (Continuous.norm ?_).pow 2
    exact continuous_finsetSum _ fun s _ ↦
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hP_int : IntegrableOn P (Set.Icc (-Real.pi) Real.pi) volume :=
    hP_cont.continuousOn.integrableOn_Icc
  have hP_parseval : (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, P θ = 1 := by
    have h1 := re_quadForm_toeplitz1D_ofReal n (f := fun _ : ℝ ↦ (1 : ℝ))
      (continuousOn_const.integrableOn_Icc (a := -Real.pi) (b := Real.pi)) x
    have hT1 : Matrix.toeplitz1D n (fun _ ↦ ((1 : ℝ) : ℂ)) = 1 := by
      simpa only [Complex.ofReal_one] using toeplitz1D_one n
    rw [hT1, Matrix.one_mulVec, hdot, Complex.one_re] at h1
    simpa [P] using h1.symm
  have hP_le_n : ∀ θ : ℝ, P θ ≤ (n : ℝ) := fun θ ↦ by
    dsimp only [P]
    have htri : ‖∑ s : Fin n, x s * Complex.exp (Complex.I * (s : ℂ) * θ)‖ ≤
        ∑ s : Fin n, ‖x s‖ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have harg : Complex.I * (s : ℂ) * θ = (((s : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcs : (∑ s : Fin n, ‖x s‖) ^ 2 ≤ (n : ℝ) * ∑ s : Fin n, ‖x s‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun s ↦ ‖x s‖)
      simpa using h
    rw [hx_norm_sq, mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  let S_in : Set ℝ := Set.Icc (-stepSize n) (stepSize n)
  let S_all : Set ℝ := Set.Icc (-Real.pi) Real.pi
  have hSin_sub : S_in ⊆ S_all := by
    intro θ hθ
    have hlt := stepSize_lt_pi n
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hP_in_le : (2 * Real.pi)⁻¹ * ∫ θ in S_in, P θ ≤ 1 / Real.pi := by
    have hmono : ∫ θ in S_in, P θ ≤ ∫ _ in S_in, (n : ℝ) :=
      setIntegral_mono_on (hP_int.mono_set hSin_sub)
        (continuousOn_const.integrableOn_Icc) measurableSet_Icc fun θ _ ↦ hP_le_n θ
    have hconst : ∫ _ in S_in, (n : ℝ) = 2 * stepSize n * (n : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
      have hlen : stepSize n - -stepSize n = 2 * stepSize n := by ring
      rw [hlen, ENNReal.toReal_ofReal (by linarith [stepSize_pos n])]
    have hprod : 2 * stepSize n * (n : ℝ) = 2 := by
      rw [mul_assoc, mul_comm (stepSize n) (n : ℝ), natCast_mul_stepSize n, mul_one]
    rw [hconst, hprod] at hmono
    calc (2 * Real.pi)⁻¹ * ∫ θ in S_in, P θ
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 / Real.pi := by field_simp [Real.pi_ne_zero]
  have hP_out_ge : 1 - 1 / Real.pi ≤ (2 * Real.pi)⁻¹ * ∫ θ in S_all \ S_in, P θ := by
    have hsplit : ∫ θ in S_all, P θ = (∫ θ in S_in, P θ) + ∫ θ in S_all \ S_in, P θ := by
      have hunion : S_in ∪ (S_all \ S_in) = S_all := Set.union_sdiff_cancel hSin_sub
      calc ∫ θ in S_all, P θ
          = ∫ θ in S_in ∪ (S_all \ S_in), P θ := by rw [hunion]
        _ = (∫ θ in S_in, P θ) + ∫ θ in S_all \ S_in, P θ :=
            setIntegral_union disjoint_sdiff_self_right
              (measurableSet_Icc.diff measurableSet_Icc) (hP_int.mono_set hSin_sub)
              (hP_int.mono_set Set.sdiff_subset)
    have hmul_split : (2 * Real.pi)⁻¹ * ∫ θ in S_all, P θ =
        (2 * Real.pi)⁻¹ * (∫ θ in S_in, P θ) + (2 * Real.pi)⁻¹ * ∫ θ in S_all \ S_in, P θ := by
      rw [hsplit, mul_add]
    linarith
  have hfP_int : IntegrableOn (fun θ ↦ f θ * P θ) S_all volume := by
    refine (hf.norm.const_mul (n : ℝ)).mono'
      (hf.aestronglyMeasurable.mul hP_cont.aestronglyMeasurable) ?_
    filter_upwards with θ
    have hP_nonneg : 0 ≤ P θ := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hP_le_n θ) (abs_nonneg _)
  have hfP_ge_out : ∫ θ in S_all \ S_in, c * P θ ≤ ∫ θ in S_all, f θ * P θ := by
    have h1 : ∫ θ in S_all \ S_in, c * P θ ≤ ∫ θ in S_all \ S_in, f θ * P θ := by
      refine setIntegral_mono_on ((hP_int.mono_set Set.sdiff_subset).const_mul c)
        (hfP_int.mono_set Set.sdiff_subset) (measurableSet_Icc.diff measurableSet_Icc) fun θ hθ ↦ ?_
      have hgt : stepSize n ≤ |θ| := by
        by_contra hlt
        push Not at hlt
        exact hθ.2 (abs_le.mp hlt.le)
      exact mul_le_mul_of_nonneg_right (hf_outer θ hθ.1 hgt) (sq_nonneg _)
    have h2 : ∫ θ in S_all \ S_in, f θ * P θ ≤ ∫ θ in S_all, f θ * P θ :=
      setIntegral_mono_set hfP_int
        (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ ↦
          mul_nonneg (hf_nonneg θ hθ) (sq_nonneg _))
        (Filter.Eventually.of_forall Set.sdiff_subset)
    exact h1.trans h2
  calc (1 - 1 / Real.pi) * c
      ≤ ((2 * Real.pi)⁻¹ * ∫ θ in S_all \ S_in, P θ) * c :=
        mul_le_mul_of_nonneg_right hP_out_ge hc
    _ = (2 * Real.pi)⁻¹ * ∫ θ in S_all \ S_in, c * P θ := by
        rw [integral_const_mul]; ring
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in S_all, f θ * P θ :=
        mul_le_mul_of_nonneg_left hfP_ge_out (by positivity)

end Papers.arxiv_2112_02685

end
end
