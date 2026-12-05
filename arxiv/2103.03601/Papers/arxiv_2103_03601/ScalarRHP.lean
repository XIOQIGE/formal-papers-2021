module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huili Han, Hua Liu, Yufeng Wang, "The Strong Asymptotic Analysis of the first kind Orthogonal
Trigonometric Polynomial", arXiv:2103.03601 (2021-03-05), https://arxiv.org/abs/2103.03601.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, repaired where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.PeriodicCauchy.Basic
public import PaperLib.Analysis.Complex.PeriodicCauchy.RHP
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2103_03601.Defs
public import Papers.arxiv_2103_03601.PeriodicCauchyOp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Matrix and Scalar Riemann--Hilbert Problems for First-Kind OTPs

Formalization of the matrix Riemann--Hilbert problem `(2.1)`--`(2.3)` and its equivalence with the
four scalar Riemann--Hilbert problems `(2.4)`--`(2.7)` from Section 2 (`lines 276-545`) of *The
Strong Asymptotic Analysis of the first kind Orthogonal Trigonometric Polynomial*
(`main.tex`, `arXiv:2103.03601`).

## Main declarations

* `Papers.«arxiv-2103.03601».otpRHPJump`,
  `Papers.«arxiv-2103.03601».otpRHPAsympUpper`,
  `Papers.«arxiv-2103.03601».otpRHPAsympLower`.
* `Papers.«arxiv-2103.03601».IsMatrixOTPProblem`,
  `Papers.«arxiv-2103.03601».IsScalarRHP11`, `Papers.«arxiv-2103.03601».IsScalarRHP12`,
  `Papers.«arxiv-2103.03601».IsScalarRHP21`, `Papers.«arxiv-2103.03601».IsScalarRHP22`,
  `Papers.«arxiv-2103.03601».isMatrixOTPProblem_iff_scalar`.
* `Papers.«arxiv-2103.03601».exists_entire_of_periodicLineRHP_zero_jump`,
  `Papers.«arxiv-2103.03601».exists_entire_of_lineRHP_zero_jump`,
  `Papers.«arxiv-2103.03601».exists_trigPoly_of_col1_rhp`,
  `Papers.«arxiv-2103.03601».solve_second_column_rhp`.

## Source correspondence

* Eq. `(2.1)`--`(2.3)` (`lines 280-306`): `otpRHPJump`, `otpRHPAsympUpper`, `otpRHPAsympLower`,
  `IsMatrixOTPProblem`.
* Eq. `(2.4)`--`(2.7)` (`lines 317-354`): `IsScalarRHP11`, `IsScalarRHP12`, `IsScalarRHP21`,
  `IsScalarRHP22`, `isMatrixOTPProblem_iff_scalar`.
* Section 2 column-1 and column-2 scalar RHP reductions (`lines 388-545`):
  `exists_trigPoly_of_col1_rhp`, `solve_second_column_rhp`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Matrix and Scalar Riemann--Hilbert Definitions -/

/-- Jump matrix across `ℝ` for the periodic OTP Riemann--Hilbert problem. -/
@[expose] noncomputable def otpRHPJump (w : ℝ → ℝ) (n : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (w x : ℂ); 0, 1]

/-- Upper asymptotic normalization matrix `Ξ₁(z)` as `Im z → +∞`. -/
@[expose] noncomputable def otpRHPAsympUpper (n : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Complex.cos ((n : ℂ) * z))⁻¹, 0; 0, Complex.exp (Complex.I * z)]

/-- Lower asymptotic normalization matrix `Ξ₂(z)` as `Im z → -∞`. -/
@[expose] noncomputable def otpRHPAsympLower (n : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Complex.cos ((n : ℂ) * z))⁻¹, 0; 0, Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z)]

/-- Definitional formula for `otpRHPJump`. -/
theorem otpRHPJump_def (w : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    otpRHPJump w n x =
      !![(1 : ℂ), Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (w x : ℂ); 0, 1] := rfl

/-- Definitional formula for `otpRHPAsympUpper`. -/
theorem otpRHPAsympUpper_def (n : ℕ) (z : ℂ) :
    otpRHPAsympUpper n z =
      !![(Complex.cos ((n : ℂ) * z))⁻¹, 0; 0, Complex.exp (Complex.I * z)] := rfl

/-- Definitional formula for `otpRHPAsympLower`. -/
theorem otpRHPAsympLower_def (n : ℕ) (z : ℂ) :
    otpRHPAsympLower n z =
      !![(Complex.cos ((n : ℂ) * z))⁻¹, 0;
         0, Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z)] := rfl

/-- The homogeneous periodic `2 × 2` matrix Riemann--Hilbert problem characterizing first-kind
orthogonal trigonometric polynomials. -/
@[expose] def IsMatrixOTPProblem (w : ℝ → ℝ) (n : ℕ)
    (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Function.Periodic Y (2 * Real.pi) ∧
    (∀ i j, DifferentiableOn ℂ (fun z ↦ Y z i j) {z : ℂ | z.im ≠ 0}) ∧
    (∃ YPlus YMinus : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      Continuous YPlus ∧ Continuous YMinus ∧
      (∀ x : ℝ, Tendsto Y (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (YPlus x))) ∧
      (∀ x : ℝ, Tendsto Y (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (YMinus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), YPlus x = YMinus x * otpRHPJump w n x) ∧
    Tendsto (fun z ↦ Y z * otpRHPAsympUpper n z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
    Tendsto (fun z ↦ Y z * otpRHPAsympLower n z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 1)

/-- First scalar Riemann--Hilbert problem for the `(1, 1)` entry `Y_{1,1}`. -/
@[expose] def IsScalarRHP11 (n : ℕ) (Y11 : ℂ → ℂ) : Prop :=
  Function.Periodic Y11 (2 * Real.pi) ∧
    DifferentiableOn ℂ Y11 {z : ℂ | z.im ≠ 0} ∧
    (∃ Y11Plus Y11Minus : ℝ → ℂ,
      Continuous Y11Plus ∧ Continuous Y11Minus ∧
      (∀ x : ℝ, Tendsto Y11 (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (Y11Plus x))) ∧
      (∀ x : ℝ, Tendsto Y11 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y11Minus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Y11Plus x = Y11Minus x) ∧
    Tendsto (fun z ↦ Y11 z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
    Tendsto (fun z ↦ Y11 z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 1)

/-- Second scalar Riemann--Hilbert problem for the `(1, 2)` entry `Y_{1,2}` coupled to `Y_{1,1}`. -/
@[expose] def IsScalarRHP12 (w : ℝ → ℝ) (n : ℕ) (Y11 Y12 : ℂ → ℂ) : Prop :=
  Function.Periodic Y12 (2 * Real.pi) ∧
    DifferentiableOn ℂ Y12 {z : ℂ | z.im ≠ 0} ∧
    (∃ Y11Minus Y12Plus Y12Minus : ℝ → ℂ,
      Continuous Y12Plus ∧ Continuous Y12Minus ∧
      (∀ x : ℝ, Tendsto Y11 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y11Minus x))) ∧
      (∀ x : ℝ, Tendsto Y12 (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (Y12Plus x))) ∧
      (∀ x : ℝ, Tendsto Y12 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y12Minus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Y12Plus x = Y12Minus x +
          Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (w x : ℂ) * Y11Minus x) ∧
    Tendsto (fun z ↦ Complex.exp (Complex.I * z) * Y12 z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) ∧
    Tendsto (fun z ↦ Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * Y12 z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 0)

/-- Third scalar Riemann--Hilbert problem for the `(2, 1)` entry `Y_{2,1}`. -/
@[expose] def IsScalarRHP21 (n : ℕ) (Y21 : ℂ → ℂ) : Prop :=
  Function.Periodic Y21 (2 * Real.pi) ∧
    DifferentiableOn ℂ Y21 {z : ℂ | z.im ≠ 0} ∧
    (∃ Y21Plus Y21Minus : ℝ → ℂ,
      Continuous Y21Plus ∧ Continuous Y21Minus ∧
      (∀ x : ℝ, Tendsto Y21 (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (Y21Plus x))) ∧
      (∀ x : ℝ, Tendsto Y21 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y21Minus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Y21Plus x = Y21Minus x) ∧
    Tendsto (fun z ↦ Y21 z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) ∧
    Tendsto (fun z ↦ Y21 z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 0)

/-- Fourth scalar Riemann--Hilbert problem for the `(2, 2)` entry `Y_{2,2}` coupled to `Y_{2,1}`. -/
@[expose] def IsScalarRHP22 (w : ℝ → ℝ) (n : ℕ) (Y21 Y22 : ℂ → ℂ) : Prop :=
  Function.Periodic Y22 (2 * Real.pi) ∧
    DifferentiableOn ℂ Y22 {z : ℂ | z.im ≠ 0} ∧
    (∃ Y21Minus Y22Plus Y22Minus : ℝ → ℂ,
      Continuous Y22Plus ∧ Continuous Y22Minus ∧
      (∀ x : ℝ, Tendsto Y21 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y21Minus x))) ∧
      (∀ x : ℝ, Tendsto Y22 (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (Y22Plus x))) ∧
      (∀ x : ℝ, Tendsto Y22 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y22Minus x))) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Y22Plus x = Y22Minus x +
          Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (w x : ℂ) * Y21Minus x) ∧
    Tendsto (fun z ↦ Complex.exp (Complex.I * z) * Y22 z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
    Tendsto (fun z ↦ Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * Y22 z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 1)

private lemma mul_otpRHPAsympUpper_entries (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    (M * otpRHPAsympUpper n z) 0 0 = M 0 0 / Complex.cos ((n : ℂ) * z) ∧
      (M * otpRHPAsympUpper n z) 0 1 = Complex.exp (Complex.I * z) * M 0 1 ∧
      (M * otpRHPAsympUpper n z) 1 0 = M 1 0 / Complex.cos ((n : ℂ) * z) ∧
      (M * otpRHPAsympUpper n z) 1 1 = Complex.exp (Complex.I * z) * M 1 1 := by
  simp [otpRHPAsympUpper_def, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private lemma mul_otpRHPAsympLower_entries (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    (M * otpRHPAsympLower n z) 0 0 = M 0 0 / Complex.cos ((n : ℂ) * z) ∧
      (M * otpRHPAsympLower n z) 0 1 =
        Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * M 0 1 ∧
      (M * otpRHPAsympLower n z) 1 0 = M 1 0 / Complex.cos ((n : ℂ) * z) ∧
      (M * otpRHPAsympLower n z) 1 1 =
        Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * M 1 1 := by
  simp [otpRHPAsympLower_def, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private lemma mul_otpRHPJump_entries (w : ℝ → ℝ) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ) :
    (M * otpRHPJump w n x) 0 0 = M 0 0 ∧
      (M * otpRHPJump w n x) 0 1 =
        M 0 1 + Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (w x : ℂ) * M 0 0 ∧
      (M * otpRHPJump w n x) 1 0 = M 1 0 ∧
      (M * otpRHPJump w n x) 1 1 =
        M 1 1 + Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (w x : ℂ) * M 1 0 := by
  simp only [otpRHPJump_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma neBot_comap_im_atTop : Filter.NeBot (Filter.comap Complex.im Filter.atTop) :=
  Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atTop_sets.mp hs
    ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩

private lemma neBot_comap_im_atBot : Filter.NeBot (Filter.comap Complex.im Filter.atBot) :=
  Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atBot_sets.mp hs
    ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩

private lemma neBot_nhdsWithin_im_gt (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨(x : ℂ) + ((y₀ + ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          ((x : ℂ) + ((y₀ + ε / 2 : ℝ) : ℂ) * Complex.I) =
          -((ε / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]; linarith⟩

private lemma neBot_nhdsWithin_im_lt (y₀ x : ℝ) :
    Filter.NeBot (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨(x : ℂ) + ((y₀ - ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], by
      rw [dist_eq_norm, show ((x : ℂ) + (y₀ : ℂ) * Complex.I) -
          ((x : ℂ) + ((y₀ - ε / 2 : ℝ) : ℂ) * Complex.I) =
          ((ε / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]; linarith⟩

private lemma neBot_nhdsWithin_im_pos (x : ℝ) : Filter.NeBot (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
  simpa using neBot_nhdsWithin_im_gt 0 x

private lemma neBot_nhdsWithin_im_neg (x : ℝ) : Filter.NeBot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) := by
  simpa using neBot_nhdsWithin_im_lt 0 x

/-- Equivalence between the `2 × 2` matrix RHP and the system of four scalar RHPs. -/
theorem isMatrixOTPProblem_iff_scalar (w : ℝ → ℝ) (n : ℕ) (Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsMatrixOTPProblem w n Y ↔
      IsScalarRHP11 n (fun z ↦ Y z 0 0) ∧
      IsScalarRHP12 w n (fun z ↦ Y z 0 0) (fun z ↦ Y z 0 1) ∧
      IsScalarRHP21 n (fun z ↦ Y z 1 0) ∧
      IsScalarRHP22 w n (fun z ↦ Y z 1 0) (fun z ↦ Y z 1 1) := by
  constructor
  · rintro ⟨hper, hdiff, ⟨YP, YM, hYPc, hYMc, hYPl, hYMl, hjump⟩, htop, hbot⟩
    have hper_e (i j) : Function.Periodic (fun z ↦ Y z i j) (2 * Real.pi) := fun z ↦
      congrFun (congrFun (hper z) i) j
    have hYPc_e (i j) : Continuous (fun x ↦ YP x i j) :=
      (continuous_pi_iff.mp (continuous_pi_iff.mp hYPc i)) j
    have hYMc_e (i j) : Continuous (fun x ↦ YM x i j) :=
      (continuous_pi_iff.mp (continuous_pi_iff.mp hYMc i)) j
    have hYPl_e (i j) (x : ℝ) :
        Tendsto (fun z ↦ Y z i j) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (YP x i j)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hYPl x) i)) j
    have hYMl_e (i j) (x : ℝ) :
        Tendsto (fun z ↦ Y z i j) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (YM x i j)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hYMl x) i)) j
    have htop_e (i j) :
        Tendsto (fun z ↦ (Y z * otpRHPAsympUpper n z) i j)
          (Filter.comap Complex.im Filter.atTop) (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htop i)) j
    have hbot_e (i j) :
        Tendsto (fun z ↦ (Y z * otpRHPAsympLower n z) i j)
          (Filter.comap Complex.im Filter.atBot) (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hbot i)) j
    refine ⟨⟨hper_e 0 0, hdiff 0 0,
        ⟨fun x ↦ YP x 0 0, fun x ↦ YM x 0 0, hYPc_e 0 0, hYMc_e 0 0,
          hYPl_e 0 0, hYMl_e 0 0, fun x hx ↦ ?_⟩, ?_, ?_⟩,
      ⟨hper_e 0 1, hdiff 0 1,
        ⟨fun x ↦ YM x 0 0, fun x ↦ YP x 0 1, fun x ↦ YM x 0 1, hYPc_e 0 1, hYMc_e 0 1,
          hYMl_e 0 0, hYPl_e 0 1, hYMl_e 0 1, fun x hx ↦ ?_⟩, ?_, ?_⟩,
      ⟨hper_e 1 0, hdiff 1 0,
        ⟨fun x ↦ YP x 1 0, fun x ↦ YM x 1 0, hYPc_e 1 0, hYMc_e 1 0,
          hYPl_e 1 0, hYMl_e 1 0, fun x hx ↦ ?_⟩, ?_, ?_⟩,
      ⟨hper_e 1 1, hdiff 1 1,
        ⟨fun x ↦ YM x 1 0, fun x ↦ YP x 1 1, fun x ↦ YM x 1 1, hYPc_e 1 1, hYMc_e 1 1,
          hYMl_e 1 0, hYPl_e 1 1, hYMl_e 1 1, fun x hx ↦ ?_⟩, ?_, ?_⟩⟩
    · exact (congrFun (congrFun (hjump x hx) 0) 0).trans (mul_otpRHPJump_entries w n (YM x) x).1
    · simpa [mul_otpRHPAsympUpper_entries] using htop_e 0 0
    · simpa [mul_otpRHPAsympLower_entries] using hbot_e 0 0
    · exact (congrFun (congrFun (hjump x hx) 0) 1).trans (mul_otpRHPJump_entries w n (YM x) x).2.1
    · simpa [mul_otpRHPAsympUpper_entries] using htop_e 0 1
    · simpa [mul_otpRHPAsympLower_entries] using hbot_e 0 1
    · exact (congrFun (congrFun (hjump x hx) 1) 0).trans (mul_otpRHPJump_entries w n (YM x) x).2.2.1
    · simpa [mul_otpRHPAsympUpper_entries] using htop_e 1 0
    · simpa [mul_otpRHPAsympLower_entries] using hbot_e 1 0
    · exact (congrFun (congrFun (hjump x hx) 1) 1).trans (mul_otpRHPJump_entries w n (YM x) x).2.2.2
    · simpa [mul_otpRHPAsympUpper_entries] using htop_e 1 1
    · simpa [mul_otpRHPAsympLower_entries] using hbot_e 1 1
  · rintro ⟨⟨hp11, hd11, ⟨p11P, p11M, hc11P, hc11M, hl11P, hl11M, hj11⟩, ht11, hb11⟩,
      ⟨hp12, hd12, ⟨p11M', p12P, p12M, hc12P, hc12M, hl11M', hl12P, hl12M, hj12⟩, ht12, hb12⟩,
      ⟨hp21, hd21, ⟨p21P, p21M, hc21P, hc21M, hl21P, hl21M, hj21⟩, ht21, hb21⟩,
      ⟨hp22, hd22, ⟨p21M', p22P, p22M, hc22P, hc22M, hl21M', hl22P, hl22M, hj22⟩, ht22, hb22⟩⟩
    have hp11M_eq : p11M' = p11M := funext fun x ↦ by
      have : Filter.NeBot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) := neBot_nhdsWithin_im_neg x
      exact tendsto_nhds_unique (hl11M' x) (hl11M x)
    have hp21M_eq : p21M' = p21M := funext fun x ↦ by
      have : Filter.NeBot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) := neBot_nhdsWithin_im_neg x
      exact tendsto_nhds_unique (hl21M' x) (hl21M x)
    rcases hp11M_eq with rfl
    rcases hp21M_eq with rfl
    refine ⟨fun z ↦ ?_, fun i j ↦ ?_,
      ⟨fun x ↦ !![p11P x, p12P x; p21P x, p22P x],
       fun x ↦ !![p11M' x, p12M x; p21M' x, p22M x], ?_, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩,
      ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hp11 z, hp12 z, hp21 z, hp22 z]
    · fin_cases i <;> fin_cases j <;> assumption
    · refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simpa using ‹_›
    · refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simpa using ‹_›
    · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa using hl11P x
      · simpa using hl12P x
      · simpa using hl21P x
      · simpa using hl22P x
    · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa using hl11M x
      · simpa using hl12M x
      · simpa using hl21M x
      · simpa using hl22M x
    · ext i j; fin_cases i <;> fin_cases j
      · simpa [mul_otpRHPJump_entries] using hj11 x hx
      · simpa [mul_otpRHPJump_entries] using hj12 x hx
      · simpa [mul_otpRHPJump_entries] using hj21 x hx
      · simpa [mul_otpRHPJump_entries] using hj22 x hx
    · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa [mul_otpRHPAsympUpper_entries] using ht11
      · simpa [mul_otpRHPAsympUpper_entries] using ht12
      · simpa [mul_otpRHPAsympUpper_entries] using ht21
      · simpa [mul_otpRHPAsympUpper_entries] using ht22
    · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa [mul_otpRHPAsympLower_entries] using hb11
      · simpa [mul_otpRHPAsympLower_entries] using hb12
      · simpa [mul_otpRHPAsympLower_entries] using hb21
      · simpa [mul_otpRHPAsympLower_entries] using hb22

/-! ### 2. Periodic Painlevé Gluing and Column-1 / Column-2 RHP Solvers -/

/-- Boundedness at a filter from convergence to a limit. -/
theorem tendsto_boundedAtFilter_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {l : Filter ℂ} {f : ℂ → E} {c : E} (hlim : Tendsto f l (𝓝 c)) : BoundedAtFilter l f := by
  rw [BoundedAtFilter, Asymptotics.isBigO_iff]; refine ⟨‖c‖ + 1, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hlim) 1 one_pos] with z hz
  have h1 : ‖f z‖ ≤ ‖f z - c‖ + ‖c‖ := by simpa using norm_add_le (f z - c) c
  have h2 : ‖f z - c‖ < 1 := by simpa [dist_eq_norm] using hz
  simpa using by linarith

private lemma periodic_bdy_of_periodic_tendsto {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℂ → E} {fBdy : ℝ → E} (y₀ : ℝ) (hper : Function.Periodic f (2 * Real.pi))
    {P : ℂ → Prop} (hP_shift : ∀ w : ℂ, P w → P (w - (2 * Real.pi : ℝ)))
    (hP_neBot : ∀ x : ℝ, Filter.NeBot (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)))
    (hlim : ∀ x : ℝ,
      Tendsto f (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (fBdy x))) :
    Function.Periodic fBdy (2 * Real.pi) := fun x ↦ by
  let p : ℂ := ((x + 2 * Real.pi : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hshift : Tendsto (fun w : ℂ ↦ w - (2 * Real.pi : ℝ))
      (𝓝[{z : ℂ | P z}] p) (𝓝[{z : ℂ | P z}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, by
      filter_upwards [self_mem_nhdsWithin] with w hw; exact hP_shift w hw⟩
    rw [show ((x : ℂ) + (y₀ : ℂ) * Complex.I) = p - (2 * Real.pi : ℝ) by
      dsimp [p]; push_cast; ring]
    exact (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto f (𝓝[{z : ℂ | P z}] p) (𝓝 (fBdy x)) :=
    ((hlim x).comp hshift).congr fun w ↦ by
      dsimp only [Function.comp_def]
      conv_rhs => rw [show w = (w - (2 * Real.pi : ℝ)) + 2 * Real.pi by push_cast; ring, hper]
  have : Filter.NeBot (𝓝[{z : ℂ | P z}] p) := hP_neBot (x + 2 * Real.pi)
  exact tendsto_nhds_unique (hlim (x + 2 * Real.pi)) hlim2

/-- Extension of equality from `[0, 2π]` to all of `ℝ` for `2π`-periodic functions. -/
theorem eq_forall_real_of_periodic_eq_on_Icc {E : Type*} {g₁ g₂ : ℝ → E}
    (hp₁ : Function.Periodic g₁ (2 * Real.pi)) (hp₂ : Function.Periodic g₂ (2 * Real.pi))
    (heq : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g₁ x = g₂ x) (x : ℝ) : g₁ x = g₂ x := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  let x₀ : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hx₀_ge : 0 ≤ x₀ := by
    have hm := (mul_le_mul_iff_left₀ Real.two_pi_pos).mpr (Int.floor_le (x / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hm; dsimp [x₀]; linarith
  have hx₀_le : x₀ ≤ 2 * Real.pi := by
    have hm := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mpr
      (Int.lt_floor_add_one (x / (2 * Real.pi)))
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne', add_mul, one_mul] at hm; dsimp [x₀]; linarith
  rw [show x = x₀ + (k : ℝ) * (2 * Real.pi) by dsimp [x₀]; ring]
  simpa [zsmul_eq_mul] using
    (hp₁.int_mul k x₀).trans ((heq x₀ ⟨hx₀_ge, hx₀_le⟩).trans (hp₂.int_mul k x₀).symm)

/-- Periodic Painlevé gluing across a horizontal line `Im z = y₀` on an open set `Ω` with
zero jump on `[0, 2π]`. -/
theorem exists_entire_of_periodicLineRHP_zero_jump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {y₀ : ℝ} {f : ℂ → E}
    (hper : Function.Periodic f (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ f {z : ℂ | z.im ≠ y₀})
    {fPlus fMinus : ℝ → E} (hfPlus_cont : Continuous fPlus)
    (hfPlus_lim : ∀ x : ℝ,
      Tendsto f (𝓝[{z : ℂ | y₀ < z.im}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (fPlus x)))
    (hfMinus_lim : ∀ x : ℝ,
      Tendsto f (𝓝[{z : ℂ | z.im < y₀}] ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (𝓝 (fMinus x)))
    (hjump : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), fPlus x = fMinus x) :
    ∃ G : ℂ → E, Differentiable ℂ G ∧ Function.Periodic G (2 * Real.pi) ∧
      (∀ z : ℂ, z.im ≠ y₀ → G z = f z) ∧
      (∀ x : ℝ, G ((x : ℂ) + (y₀ : ℂ) * Complex.I) = fPlus x) := by
  have hpP := periodic_bdy_of_periodic_tendsto y₀ hper (fun w hw ↦ by simpa using hw)
    (neBot_nhdsWithin_im_gt y₀) hfPlus_lim
  have hpM := periodic_bdy_of_periodic_tendsto y₀ hper (fun w hw ↦ by simpa using hw)
    (neBot_nhdsWithin_im_lt y₀) hfMinus_lim
  have hjump_all := eq_forall_real_of_periodic_eq_on_Icc hpP hpM hjump
  let G : ℂ → E := fun w ↦ if w.im = y₀ then fPlus w.re else f w
  have hG_off : ∀ w : ℂ, w.im ≠ y₀ → G w = f w := fun w hw ↦ ite_eq_right hw
  have hG_line : ∀ x : ℝ, G ((x : ℂ) + (y₀ : ℂ) * Complex.I) = fPlus x := fun x ↦ by
    dsimp [G]; simp
  have hG_per : Function.Periodic G (2 * Real.pi) := fun w ↦ by
    by_cases hw : w.im = y₀
    · have hw' : (w + 2 * Real.pi).im = y₀ := by simpa using hw
      simp only [G]
      rw [ite_eq_left hw', ite_eq_left hw]
      simpa using hpP w.re
    · have hw' : (w + 2 * Real.pi).im ≠ y₀ := by simpa using hw
      rw [hG_off _ hw', hG_off _ hw]; exact hper w
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z₀ ↦ by
    by_cases hz₀ : z₀.im = y₀
    · rw [Metric.continuousAt_iff]; intro ε hε
      have hz₀_eq : (z₀.re : ℂ) + (y₀ : ℂ) * Complex.I = z₀ := by
        apply Complex.ext <;> simp [hz₀]
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hfPlus_cont.continuousAt ε hε
      have hp := (Metric.tendsto_nhdsWithin_nhds.mp (hfPlus_lim z₀.re)) ε hε
      rw [hz₀_eq] at hp; obtain ⟨δ₂, hδ₂, h2⟩ := hp
      have hm := (Metric.tendsto_nhdsWithin_nhds.mp (hfMinus_lim z₀.re)) ε hε
      rw [hz₀_eq, ← hjump_all z₀.re] at hm; obtain ⟨δ₃, hδ₃, h3⟩ := hm
      refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun w hw ↦ ?_⟩
      rw [show G z₀ = fPlus z₀.re from ite_eq_left hz₀]
      rcases lt_trichotomy w.im y₀ with hwlt | hweq | hwgt
      · exact hG_off w hwlt.ne ▸
          h3 hwlt (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      · rw [show G w = fPlus w.re from ite_eq_left hweq]
        have hlt : ‖w - z₀‖ < δ₁ :=
          (by simpa [dist_eq_norm] using hw : ‖w - z₀‖ < min δ₁ (min δ₂ δ₃)).trans_le
            (min_le_left _ _)
        exact h1 (by simpa [Real.dist_eq] using (Complex.abs_re_le_norm (w - z₀)).trans_lt hlt)
      · exact hG_off w hwgt.ne' ▸
          h2 hwgt (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · have hopen : IsOpen {w : ℂ | w.im ≠ y₀} := isOpen_ne.preimage Complex.continuous_im
      exact (hdiff.continuousOn.continuousAt (hopen.mem_nhds hz₀)).congr
        (Eventually.mono (hopen.mem_nhds hz₀) fun w hw ↦ (hG_off w hw).symm)
  exact ⟨G, differentiableOn_univ.mp <|
    Complex.differentiableOn_periodic_of_continuousOn_im_ne isOpen_univ hG_cont.continuousOn
      ((hdiff.congr fun w (hw : w.im ≠ y₀) ↦ hG_off w hw).mono fun _ hw ↦ hw.2),
    hG_per, hG_off, hG_line⟩

/-- Periodic Painlevé gluing across `ℝ` for scalar/vector functions with zero jump on `[0, 2π]`. -/
theorem exists_entire_of_lineRHP_zero_jump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} (hper : Function.Periodic f (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ f {z : ℂ | z.im ≠ 0})
    {fPlus fMinus : ℝ → E} (hfPlus_cont : Continuous fPlus)
    (hfPlus_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (fPlus x)))
    (hfMinus_lim : ∀ x : ℝ, Tendsto f (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (fMinus x)))
    (hjump : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), fPlus x = fMinus x) :
    ∃ G : ℂ → E, Differentiable ℂ G ∧ Function.Periodic G (2 * Real.pi) ∧
      (∀ z : ℂ, z.im ≠ 0 → G z = f z) ∧ (∀ x : ℝ, G (x : ℂ) = fPlus x) := by
  simpa using exists_entire_of_periodicLineRHP_zero_jump hper hdiff hfPlus_cont
    (fun x ↦ by simpa using hfPlus_lim x) (fun x ↦ by simpa using hfMinus_lim x) hjump

private lemma tendsto_exp_pos_mul_im_atTop' {m : ℕ} (hm : 0 < m) :
    Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (m : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr hm))).comp
      tendsto_comap)).congr fun z ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [Complex.norm_exp, show (Complex.I * (m : ℂ) * z).re = -(m : ℝ) * z.im by
    simp [Complex.mul_re]]

private lemma tendsto_exp_neg_mul_im_atBot' {m : ℕ} (hm : 0 < m) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-Complex.I * (m : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atBot (Nat.cast_pos.mpr hm)).comp tendsto_comap)).congr fun z ↦ ?_
  dsimp only [Function.comp_def, id_eq]
  rw [Complex.norm_exp, show (-Complex.I * (m : ℂ) * z).re = (m : ℝ) * z.im by
    simp [Complex.mul_re]]

/-- Solving the first-column scalar RHP (`(2.4)` or `(2.6)`): `F - L cos(nz) ∈ T_{2n-1}(ℂ)`. -/
theorem exists_trigPoly_of_col1_rhp {n : ℕ} (hn : 1 ≤ n) (L : ℂ) {F : ℂ → ℂ}
    (hper : Function.Periodic F (2 * Real.pi))
    (hdiff : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0})
    {FPlus FMinus : ℝ → ℂ} (hFPlus_cont : Continuous FPlus)
    (hFPlus_lim : ∀ x : ℝ, Tendsto F (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (FPlus x)))
    (hFMinus_lim : ∀ x : ℝ, Tendsto F (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (FMinus x)))
    (hjump : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), FPlus x = FMinus x)
    (htop : Tendsto (fun z ↦ F z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 L))
    (hbot : Tendsto (fun z ↦ F z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 L)) :
    ∃ G : ℂ → ℂ, (∀ z : ℂ, z.im ≠ 0 → G z = F z) ∧
      (∀ x : ℝ, G (x : ℂ) = FPlus x) ∧
      (fun z ↦ G z - L * Complex.cos ((n : ℂ) * z)) ∈ trigPolySpaceComplex (2 * n - 1) := by
  obtain ⟨G, hG_diff, hG_per, hG_off, hG_real⟩ :=
    exists_entire_of_lineRHP_zero_jump hper hdiff hFPlus_cont hFPlus_lim hFMinus_lim hjump
  have hG_top : Tendsto (fun z ↦ G z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 L) :=
    htop.congr' (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ)))
      fun z (hz : 0 < z.im) ↦ by dsimp only; rw [hG_off z hz.ne'])
  have hG_bot : Tendsto (fun z ↦ G z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 L) :=
    hbot.congr' (Eventually.mono (preimage_mem_comap (Iio_mem_atBot (0 : ℝ)))
      fun z (hz : z.im < 0) ↦ by dsimp only; rw [hG_off z hz.ne])
  obtain ⟨a, b, _, hG_sum⟩ := Complex.exists_trigSum_of_differentiable_periodic_div_cos_bounded
    hG_diff hG_per (tendsto_boundedAtFilter_of_tendsto hG_top)
    (tendsto_boundedAtFilter_of_tendsto hG_bot)
  obtain ⟨han, hbn⟩ := Complex.eq_coeff_of_trigSum_div_cos_tendsto hn a b
    (hG_top.congr fun z ↦ by rw [hG_sum z]) (hG_bot.congr fun z ↦ by rw [hG_sum z])
  have hanL : a n = L := by linear_combination han
  have hbn0 : b n = 0 := by
    have hb2 : 2 * Complex.I * b n = 0 := by
      rw [hbn]; field_simp [Complex.I_ne_zero]; ring
    exact (mul_eq_zero.mp hb2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine ⟨G, hG_off, hG_real, ?_⟩
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, mem_trigPolySpaceComplex_two_mul_add_one_iff]
  refine ⟨a, b, fun z ↦ ?_⟩
  rw [show n - 1 + 1 = n by omega, hG_sum z, Finset.sum_range_succ, hanL, hbn0]; ring

/-- Solving the second-column scalar RHP (`(2.5)` or `(2.7)`): representation via `otpCauchyOp`
together with the lower and top complex exponential moments of `G`. -/
theorem solve_second_column_rhp {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 2 ≤ n)
    {G Y2 : ℂ → ℂ} (hG_diff : Differentiable ℂ G) (hG_per : Function.Periodic G (2 * Real.pi))
    (hY2_per : Function.Periodic Y2 (2 * Real.pi))
    (hY2_diff : DifferentiableOn ℂ Y2 {z : ℂ | z.im ≠ 0})
    {Y2Plus Y2Minus : ℝ → ℂ} (hY2P_cont : Continuous Y2Plus)
    (hY2P_lim : ∀ x : ℝ, Tendsto Y2 (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (Y2Plus x)))
    (hY2M_lim : ∀ x : ℝ, Tendsto Y2 (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (Y2Minus x)))
    (hjump : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Y2Plus x = Y2Minus x +
        Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * (((w x).re : ℝ) : ℂ) * G (x : ℂ))
    {LTop LBot : ℂ}
    (htop : Tendsto (fun z ↦ Complex.exp (Complex.I * z) * Y2 z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 LTop))
    (hbot : Tendsto (fun z ↦ Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * Y2 z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 LBot)) :
    (∀ z : ℂ, z.im ≠ 0 → Y2 z = Complex.exp (-Complex.I * (n : ℂ) * z) *
      otpCauchyOp (fun t : ℝ ↦ (w t).re) G z) ∧
      (∀ k < n - 1,
        (∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * (((w τ).re : ℝ) : ℂ) = 0) ∧
          (∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * (((w τ).re : ℝ) : ℂ) = 0)) ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        G (τ : ℂ) * Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) *
          (((w τ).re : ℝ) : ℂ) = 2 * Real.pi * LTop) ∧
      (∫ τ in (0 : ℝ)..(2 * Real.pi),
        G (τ : ℂ) * Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) *
          (((w τ).re : ℝ) : ℂ) = -(2 * Real.pi) * LBot) := by
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  have hwR : IsPeriodicWeight wR := hw.isPeriodicWeight
  have hG_contR : Continuous fun x : ℝ ↦ G x := hG_diff.continuous.comp Complex.continuous_ofReal
  let H : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * (n : ℂ) * z) * Y2 z - otpCauchyOp wR G z
  have hExpP_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * (n : ℂ) * z)) := by
    fun_prop
  have hExpP_per : Function.Periodic (fun z : ℂ ↦ Complex.exp (Complex.I * (n : ℂ) * z))
      (2 * Real.pi) := fun z ↦ by
    dsimp only
    have heq : Complex.I * (n : ℂ) * (z + 2 * (Real.pi : ℂ)) =
        (Complex.I * (n : ℂ) * z) + ((n : ℤ) * (2 * Real.pi * Complex.I)) := by push_cast; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨CP, CM, hCPc, hCMc, hCPl, hCMl, hCj⟩ :=
    exists_boundaryLimits_otpCauchyOp hw hG_per hG_diff.differentiableOn
  have hExpP_contR : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) :=
    hExpP_diff.continuous.comp Complex.continuous_ofReal
  let HP : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * Y2Plus x - CP x
  let HM : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * Y2Minus x - CM x
  have hH_per : Function.Periodic H (2 * Real.pi) := fun z ↦ by
    dsimp only [H]
    have hp := hExpP_per z
    dsimp only at hp
    rw [hp, hY2_per z, periodic_otpCauchyOp wR G z]
  have hH_diff : DifferentiableOn ℂ H {z : ℂ | z.im ≠ 0} :=
    (hExpP_diff.differentiableOn.mul hY2_diff).sub (differentiableOn_otpCauchyOp hwR hG_contR)
  have hHP_lim : ∀ x : ℝ, Tendsto H (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (HP x)) := fun x ↦
    (((hExpP_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).mul
      (hY2P_lim x)).sub (hCPl x)
  have hHM_lim : ∀ x : ℝ, Tendsto H (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) (𝓝 (HM x)) := fun x ↦
    (((hExpP_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).mul
      (hY2M_lim x)).sub (hCMl x)
  have hH_jump : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HP x = HM x := fun x hx ↦ by
    dsimp [HP, HM]
    have hj1 := hjump x hx
    have hj2 := hCj x
    have hexp0 : Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    have hCP : CP x = CM x + G (x : ℂ) * (wR x : ℂ) := by
      dsimp [wR]; linear_combination hj2
    rw [hj1, hCP, mul_add, ← mul_assoc, ← mul_assoc, hexp0, one_mul]; ring
  obtain ⟨H_ent, hH_ent_diff, hH_ent_per, hH_ent_off, _⟩ :=
    exists_entire_of_lineRHP_zero_jump hH_per hH_diff (hExpP_contR.mul hY2P_cont |>.sub hCPc)
      hHP_lim hHM_lim hH_jump
  let c0 : ℂ := (4 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), G t * (wR t : ℂ)
  have hEY_top : Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (n : ℂ) * z) * Y2 z)
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) := by
    have hmul := (tendsto_exp_pos_mul_im_atTop' (by omega : 0 < n - 1)).mul htop
    rw [zero_mul] at hmul
    exact hmul.congr fun z ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hEY_bot : Tendsto (fun z : ℂ ↦ Complex.exp (Complex.I * (n : ℂ) * z) * Y2 z)
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
    have hmul := (tendsto_exp_neg_mul_im_atBot' (by omega : 0 < n - 1)).mul hbot
    rw [zero_mul] at hmul
    exact hmul.congr fun z ↦ by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hH_top : Tendsto H_ent (Filter.comap Complex.im Filter.atTop) (𝓝 (-c0)) := by
    have h1 := hEY_top.sub (tendsto_otpCauchyOp_im_atTop hwR hG_contR)
    rw [zero_sub] at h1
    exact h1.congr' (Eventually.mono (preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))) fun z
      (hz : 0 < z.im) ↦ (hH_ent_off z hz.ne').symm)
  have hH_bot : Tendsto H_ent (Filter.comap Complex.im Filter.atBot) (𝓝 c0) := by
    have h1 := hEY_bot.sub (tendsto_otpCauchyOp_im_atBot hwR hG_contR)
    have hneg0 : (0 : ℂ) - -(4 * Real.pi : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), G t * (wR t : ℂ) = c0 := by
      dsimp [c0]; ring
    rw [hneg0] at h1
    exact h1.congr' (Eventually.mono (preimage_mem_comap (Iio_mem_atBot (0 : ℝ))) fun z
      (hz : z.im < 0) ↦ (hH_ent_off z hz.ne).symm)
  obtain ⟨cH, hcH⟩ := Complex.eq_const_of_differentiable_periodic_bounded hH_ent_diff hH_ent_per
    (tendsto_boundedAtFilter_of_tendsto hH_top) (tendsto_boundedAtFilter_of_tendsto hH_bot)
  have : Filter.NeBot (Filter.comap Complex.im Filter.atTop) := neBot_comap_im_atTop
  have : Filter.NeBot (Filter.comap Complex.im Filter.atBot) := neBot_comap_im_atBot
  have hcH_top : cH = -c0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ (hcH z).symm) hH_top
  have hcH_bot : cH = c0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ (hcH z).symm) hH_bot
  have hc0 : c0 = 0 := by
    have hneg : c0 = -c0 := hcH_bot.symm.trans hcH_top
    have h2 : c0 + c0 = 0 := by
      calc c0 + c0 = c0 + -c0 := by conv_lhs => rhs; rw [hneg]
        _ = 0 := add_neg_cancel c0
    rw [← two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcH0 : cH = 0 := by rw [hcH_bot, hc0]
  have hH_zero : ∀ z : ℂ, z.im ≠ 0 → H z = 0 := fun z hz ↦ by rw [← hH_ent_off z hz, hcH z, hcH0]
  have hY2_eq : ∀ z : ℂ, z.im ≠ 0 →
      Y2 z = Complex.exp (-Complex.I * (n : ℂ) * z) * otpCauchyOp wR G z := fun z hz ↦ by
    have h0 := sub_eq_zero.mp (hH_zero z hz)
    have hexp0 : Complex.exp (-(Complex.I * (n : ℂ) * z)) *
        Complex.exp (Complex.I * (n : ℂ) * z) = 1 := by rw [← Complex.exp_add]; simp
    have hneg : -Complex.I * (n : ℂ) * z = -(Complex.I * (n : ℂ) * z) := by ring
    have h1 := congrArg (Complex.exp (-(Complex.I * (n : ℂ) * z)) * ·) h0
    rw [← mul_assoc, hexp0, one_mul] at h1
    rwa [hneg]
  have hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), G t * (wR t : ℂ) = 0 := by
    have hpi : (4 * Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact (mul_eq_zero.mp hc0).resolve_left hpi
  let g : ℝ → ℂ := fun t ↦ G t * (wR t : ℂ)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) :=
    hwR.intervalIntegrable_ofReal_mul hG_contR 0 (2 * Real.pi)
  have hC_eq_EY : ∀ z : ℂ, z.im ≠ 0 →
      Complex.periodicCauchyTransform g z = Complex.exp (Complex.I * (n : ℂ) * z) * Y2 z :=
    fun z hz ↦ by
      have h0 := hH_zero z hz
      dsimp [H] at h0; rw [otpCauchyOp_def] at h0
      linear_combination (norm := ring) -h0
  have hortho_lt : ∀ m ≤ n - 1,
      (m < n - 1 →
        (∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * (wR τ : ℂ) = 0) ∧
          (∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * (wR τ : ℂ) = 0)) ∧
      (m = n - 1 →
        (∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * (wR τ : ℂ) =
              2 * Real.pi * LTop) ∧
          (∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * (wR τ : ℂ) =
              -(2 * Real.pi) * LBot)) := by
    intro m hm_le
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun h0 ↦ by omega⟩ <;> simpa [g] using hint0
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hih_neg : ∀ k < m,
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0 := fun k hk ↦ by
          simpa [g, mul_comm, mul_left_comm, mul_assoc] using (ih k hk (by omega)).1 (by omega) |>.1
        have hih_pos : ∀ k < m,
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) * g τ = 0 := fun k hk ↦ by
          simpa [g, mul_comm, mul_left_comm, mul_assoc] using (ih k hk (by omega)).1 (by omega) |>.2
        have hlim_neg : Tendsto
            (fun z : ℂ ↦ Complex.exp (-Complex.I * (m : ℂ) * z) *
              Complex.periodicCauchyTransform g z)
            (Filter.comap Complex.im Filter.atTop) (𝓝 (if m = n - 1 then LTop else 0)) := by
          have hcongr : ∀ᶠ z in Filter.comap Complex.im Filter.atTop,
              Complex.exp (-Complex.I * (m : ℂ) * z) * Complex.periodicCauchyTransform g z =
                Complex.exp (Complex.I * ((n - 1 - m : ℕ) : ℂ) * z) *
                  (Complex.exp (Complex.I * z) * Y2 z) := by
            filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
            rw [hC_eq_EY z hz.ne', ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hm_le]; ring
          split_ifs with hmn
          · have h1 : ∀ z : ℂ, Complex.exp (Complex.I * ((n - 1 - m : ℕ) : ℂ) * z) = 1 :=
              fun z ↦ by rw [hmn, Nat.sub_self, Nat.cast_zero]; simp
            simp only [h1, one_mul] at hcongr
            exact htop.congr' (hcongr.mono fun z hz ↦ hz.symm)
          · have hmul := (tendsto_exp_pos_mul_im_atTop' (by omega : 0 < n - 1 - m)).mul htop
            rw [zero_mul] at hmul
            exact hmul.congr' (hcongr.mono fun z hz ↦ hz.symm)
        have hlim_pos : Tendsto
            (fun z : ℂ ↦ Complex.exp (Complex.I * (m : ℂ) * z) *
              Complex.periodicCauchyTransform g z)
            (Filter.comap Complex.im Filter.atBot) (𝓝 (if m = n - 1 then LBot else 0)) := by
          have hcongr : ∀ᶠ z in Filter.comap Complex.im Filter.atBot,
              Complex.exp (Complex.I * (m : ℂ) * z) * Complex.periodicCauchyTransform g z =
                Complex.exp (-Complex.I * ((n - 1 - m : ℕ) : ℂ) * z) *
                  (Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) * Y2 z) := by
            filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with z (hz : z.im < 0)
            rw [hC_eq_EY z hz.ne, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ n),
              Nat.cast_sub hm_le]; ring
          split_ifs with hmn
          · have h1 : ∀ z : ℂ, Complex.exp (-Complex.I * ((n - 1 - m : ℕ) : ℂ) * z) = 1 :=
              fun z ↦ by rw [hmn, Nat.sub_self, Nat.cast_zero]; simp
            simp only [h1, one_mul] at hcongr
            exact hbot.congr' (hcongr.mono fun z hz ↦ hz.symm)
          · have hmul := (tendsto_exp_neg_mul_im_atBot' (by omega : 0 < n - 1 - m)).mul hbot
            rw [zero_mul] at hmul
            exact hmul.congr' (hcongr.mono fun z hz ↦ hz.symm)
        have hint_n' : ∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (τ : ℂ)) * (wR τ : ℂ) =
            2 * Real.pi * (if m = n - 1 then LTop else 0) := by
          simpa [g, mul_comm, mul_left_comm, mul_assoc] using
            integral_exp_neg_I_mul_eq_of_tendsto hg_int hm1 hih_neg hlim_neg
        have hint_p' : ∫ τ in (0 : ℝ)..(2 * Real.pi),
            G (τ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (τ : ℂ)) * (wR τ : ℂ) =
            -(2 * Real.pi) * (if m = n - 1 then LBot else 0) := by
          simpa [g, mul_comm, mul_left_comm, mul_assoc] using
            integral_exp_I_mul_eq_of_tendsto hg_int hm1 hih_pos hlim_pos
        refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun heq ↦ ⟨?_, ?_⟩⟩
        · rw [hint_n', ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), mul_zero]
        · rw [hint_p', ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne), mul_zero]
        · rw [hint_n', ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
        · rw [hint_p', ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  exact ⟨hY2_eq, fun k hk ↦ (hortho_lt k (by omega)).1 hk,
    (hortho_lt (n - 1) le_rfl).2 rfl |>.1, (hortho_lt (n - 1) le_rfl).2 rfl |>.2⟩

end Papers.arxiv_2103_03601

end
