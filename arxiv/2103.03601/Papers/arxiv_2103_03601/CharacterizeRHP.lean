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
public import Papers.arxiv_2103_03601.ScalarRHP

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Fokas--Its--Kitaev Matrix Riemann--Hilbert Characterization of First-Kind OTPs

Formalization of Theorem 2.1 (`lines 370-553`) of *The Strong Asymptotic Analysis of the first kind
Orthogonal Trigonometric Polynomial* (`main.tex`,
`arXiv:2103.03601`):

1. **Theorem 2.1 (`Eq. (2.11)`, `(2.12)`)**: explicit solution `otpRHPSolution`,
   existence `isMatrixOTPProblem_otpRHPSolution`, uniqueness
   `eq_otpRHPSolution_of_isMatrixOTPProblem` for `z.im ≠ 0`, and
   `existsUnique_isMatrixOTPProblem`.
2. **Non-vacuity and erratum witnesses**: explicit verification at `w = 1, n = 2` (showing
   `a_2 = 2 i`, refuting `2π i / β_1^2 = 2π^2 i`) and failure of `(2.11)` at `w = 1, n = 1`.

## Main declarations

* `Papers.«arxiv-2103.03601».otpRHPLowerScale`, `Papers.«arxiv-2103.03601».otpRHPSolution`,
  `Papers.«arxiv-2103.03601».isMatrixOTPProblem_otpRHPSolution`,
  `Papers.«arxiv-2103.03601».eq_otpRHPSolution_of_isMatrixOTPProblem`,
  `Papers.«arxiv-2103.03601».existsUnique_isMatrixOTPProblem`.
* `Papers.«arxiv-2103.03601».isMatrixOTPProblem_otpRHPSolution_one_two`,
  `Papers.«arxiv-2103.03601».otpRHPLowerScale_one_two`,
  `Papers.«arxiv-2103.03601».otpRHPLowerScale_one_two_ne_printed`,
  `Papers.«arxiv-2103.03601».not_isMatrixOTPProblem_printed_scale_one_two`,
  `Papers.«arxiv-2103.03601».not_isMatrixOTPProblem_otpRHPSolution_one_one`.

## Source correspondence

* Theorem 2.1 (`lines 370-553`), `Eq. (2.11)`, `(2.12)`: `otpRHPLowerScale`,
  `otpRHPSolution`, `isMatrixOTPProblem_otpRHPSolution`,
  `eq_otpRHPSolution_of_isMatrixOTPProblem`, `existsUnique_isMatrixOTPProblem`.

## Formalization notes

* Eq. `(2.12)` (`line 383`) prints `a_n = 2\pi i / \beta_{n-1}^2`; the actual value required for
  `e^{iz} Y_{2,2}(z) \to 1` (`z \to +\infty i`) and `e^{i(2n-1)z} Y_{2,2}(z) \to 1`
  (`z \to -\infty i`) is `a_n = 2\pi i \beta_{n-1}^2` (`otpRHPLowerScale_one_two_ne_printed`
  and `not_isMatrixOTPProblem_printed_scale_one_two` witness the discrepancy at `w = 1, n = 2`).
* Theorem 2.1 (`line 370`) omits the hypothesis `n \ge 2` required for the lower-row formula
  `a_n \varpi_{2n-1}` (`not_isMatrixOTPProblem_otpRHPSolution_one_one` shows `(2.11)` fails at
  `w = 1, n = 1`).
* Eq. `(2.35)` (`line 548`) prints `Y_{2,1}(z) = a_n e^{-inz}\mathcal{C}_w[\varpi_{2n-1}](z)` for
  `Y_{2,2}(z)`.
-/

public section

namespace Papers.arxiv_2103_03601

open Filter Finset MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Explicit Matrix RHP Solution and Normalization Scale -/

/-- Lower-row normalization scale factor `a_n = 2π i β_{n-1}^2`. -/
@[expose] noncomputable def otpRHPLowerScale (w : ℝ → ℝ) (n : ℕ) : ℂ :=
  2 * Real.pi * Complex.I * ((secondKindLeadingCoeff w (n - 1) : ℝ) : ℂ) ^ 2

/-- Definitional formula for `otpRHPLowerScale`. -/
theorem otpRHPLowerScale_def (w : ℝ → ℝ) (n : ℕ) :
    otpRHPLowerScale w n =
      2 * Real.pi * Complex.I * ((secondKindLeadingCoeff w (n - 1) : ℝ) : ℂ) ^ 2 := rfl

/-- Nonvanishing of `otpRHPLowerScale w n` for every `2π`-periodic weight `w`. -/
theorem otpRHPLowerScale_ne_zero {w : ℝ → ℝ} (hw : IsPeriodicWeight w) (n : ℕ) :
    otpRHPLowerScale w n ≠ 0 := by
  rw [otpRHPLowerScale_def]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hβ : ((secondKindLeadingCoeff w (n - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (secondKindLeadingCoeff_pos hw (n - 1)).ne'
  exact mul_ne_zero (mul_ne_zero hpi Complex.I_ne_zero) (pow_ne_zero 2 hβ)

/-- Explicit Fokas--Its--Kitaev matrix RHP solution built from `ϖ_{2n}` and `ϖ_{2n-1}`. -/
@[expose] noncomputable def otpRHPSolution (w : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  let a : ℂ := otpRHPLowerScale wR n
  !![firstKindMonicOTP wR n z,
     Complex.exp (-Complex.I * (n : ℂ) * z) * otpCauchyOp wR (firstKindMonicOTP wR n) z;
     a * secondKindMonicOTP wR (n - 1) z,
     a * Complex.exp (-Complex.I * (n : ℂ) * z) *
       otpCauchyOp wR (secondKindMonicOTP wR (n - 1)) z]

/-- Definitional formula for `otpRHPSolution`. -/
theorem otpRHPSolution_def (w : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    otpRHPSolution w n z =
      let wR : ℝ → ℝ := fun x ↦ (w x).re
      let a : ℂ := otpRHPLowerScale wR n
      !![firstKindMonicOTP wR n z,
         Complex.exp (-Complex.I * (n : ℂ) * z) * otpCauchyOp wR (firstKindMonicOTP wR n) z;
         a * secondKindMonicOTP wR (n - 1) z,
         a * Complex.exp (-Complex.I * (n : ℂ) * z) *
           otpCauchyOp wR (secondKindMonicOTP wR (n - 1)) z] := rfl

private lemma tendsto_firstKindMonicOTP_div_cos {w : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun z : ℂ ↦ firstKindMonicOTP w n z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 1) ∧
    Tendsto (fun z : ℂ ↦ firstKindMonicOTP w n z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 1) := by
  have hsub := firstKindMonicOTP_sub_cos_mem w hn
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
    mem_trigPolySpaceComplex_two_mul_add_one_iff] at hsub
  obtain ⟨a₀, b₀, hsub_eq⟩ := hsub
  rw [show n - 1 + 1 = n by omega] at hsub_eq
  let a : ℕ → ℂ := fun k ↦ if k = n then 1 else a₀ k
  let b : ℕ → ℂ := fun k ↦ if k = n then 0 else b₀ k
  have hsum_eq : ∀ z : ℂ, firstKindMonicOTP w n z =
      ∑ k ∈ Finset.range (n + 1),
        (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z)) := fun z ↦ by
    rw [Finset.sum_range_succ]
    have hlow : (∑ k ∈ Finset.range n,
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) =
        ∑ k ∈ Finset.range n,
          (a₀ k * Complex.cos ((k : ℂ) * z) + b₀ k * Complex.sin ((k : ℂ) * z)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hne : k ≠ n := (Finset.mem_range.mp hk).ne
        simp [a, b, hne]
    rw [hlow, ← hsub_eq z]; simp [a, b]
  obtain ⟨htop, hbot⟩ := Complex.trigSum_div_cos_tendsto hn a b
  have han : a n = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hbn : b n = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  rw [han, hbn, mul_zero, add_zero] at htop
  rw [han, hbn, mul_zero, sub_zero] at hbot
  exact ⟨htop.congr fun z ↦ by rw [hsum_eq z], hbot.congr fun z ↦ by rw [hsum_eq z]⟩

private lemma tendsto_secondKindMonicOTP_div_cos {w : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n) (c : ℂ) :
    Tendsto (fun z : ℂ ↦ c * secondKindMonicOTP w (n - 1) z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atTop) (𝓝 0) ∧
    Tendsto (fun z : ℂ ↦ c * secondKindMonicOTP w (n - 1) z / Complex.cos ((n : ℂ) * z))
      (Filter.comap Complex.im Filter.atBot) (𝓝 0) := by
  have hmem := secondKindMonicOTP_mem_trigPolySpaceComplex w (n - 1)
  rw [mem_trigPolySpaceComplex_two_mul_add_one_iff] at hmem
  obtain ⟨a₀, b₀, hmem_eq⟩ := hmem
  rw [show n - 1 + 1 = n by omega] at hmem_eq
  let a : ℕ → ℂ := fun k ↦ if k = n then 0 else c * a₀ k
  let b : ℕ → ℂ := fun k ↦ if k = n then 0 else c * b₀ k
  have hsum_eq : ∀ z : ℂ, c * secondKindMonicOTP w (n - 1) z =
      ∑ k ∈ Finset.range (n + 1),
        (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z)) := fun z ↦ by
    rw [Finset.sum_range_succ]
    have hlow : (∑ k ∈ Finset.range n,
          (a k * Complex.cos ((k : ℂ) * z) + b k * Complex.sin ((k : ℂ) * z))) =
        c * ∑ k ∈ Finset.range n,
          (a₀ k * Complex.cos ((k : ℂ) * z) + b₀ k * Complex.sin ((k : ℂ) * z)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ n := (Finset.mem_range.mp hk).ne
      simp only [a, b, hne, ↓reduceIte]; ring
    rw [hlow, ← hmem_eq z]; simp [a, b]
  obtain ⟨htop, hbot⟩ := Complex.trigSum_div_cos_tendsto (by omega : 1 ≤ n) a b
  have han : a n = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hbn : b n = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  rw [han, hbn, mul_zero, add_zero] at htop
  rw [han, hbn, mul_zero, sub_zero] at hbot
  exact ⟨htop.congr fun z ↦ by rw [hsum_eq z], hbot.congr fun z ↦ by rw [hsum_eq z]⟩

/-! ### 2. Theorem 2.1: Existence and Uniqueness -/

/-- Existence part of Theorem 2.1: for an analytic periodic weight `w` and `n ≥ 2`,
`otpRHPSolution w n` solves the matrix Riemann--Hilbert problem. -/
theorem isMatrixOTPProblem_otpRHPSolution {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 2 ≤ n) :
    IsMatrixOTPProblem (fun x : ℝ ↦ (w x).re) n (otpRHPSolution w n) := by
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  have hwR : IsPeriodicWeight wR := hw.isPeriodicWeight
  let a : ℂ := otpRHPLowerScale wR n
  let P1 := firstKindMonicOTP wR n
  let P2 := secondKindMonicOTP wR (n - 1)
  have hP1_mem : P1 ∈ trigPolySpaceComplex (2 * n) :=
    firstKindMonicOTP_mem_trigPolySpaceComplex wR (by omega)
  have hP2_mem : P2 ∈ trigPolySpaceComplex (2 * (n - 1) + 1) :=
    secondKindMonicOTP_mem_trigPolySpaceComplex wR (n - 1)
  have hP1_diff : Differentiable ℂ P1 := differentiable_of_mem_trigPolySpaceComplex hP1_mem
  have hP2_diff : Differentiable ℂ P2 := differentiable_of_mem_trigPolySpaceComplex hP2_mem
  have hP1_per : Function.Periodic P1 (2 * Real.pi) :=
    periodic_of_mem_trigPolySpaceComplex hP1_mem
  have hP2_per : Function.Periodic P2 (2 * Real.pi) :=
    periodic_of_mem_trigPolySpaceComplex hP2_mem
  have hP1_contR : Continuous fun t : ℝ ↦ P1 t := hP1_diff.continuous.comp Complex.continuous_ofReal
  have hP2_contR : Continuous fun t : ℝ ↦ P2 t := hP2_diff.continuous.comp Complex.continuous_ofReal
  have hExp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-Complex.I * (n : ℂ) * z)) := by
    fun_prop
  have hExp_contR : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) :=
    hExp_diff.continuous.comp Complex.continuous_ofReal
  rw [isMatrixOTPProblem_iff_scalar]
  refine ⟨⟨hP1_per, hP1_diff.differentiableOn,
      ⟨fun x ↦ P1 x, fun x ↦ P1 x, hP1_contR, hP1_contR,
        fun x ↦ (hP1_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        fun x ↦ (hP1_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        fun _ _ ↦ rfl⟩,
      tendsto_firstKindMonicOTP_div_cos (by omega)⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun z ↦ by
      simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one]
      have hp : secondKindMonicOTP wR (n - 1) (z + 2 * Real.pi) =
          secondKindMonicOTP wR (n - 1) z := hP2_per z
      dsimp only [wR] at hp; rw [hp],
      ((differentiable_const a).mul hP2_diff).differentiableOn,
      ⟨fun x ↦ a * P2 x, fun x ↦ a * P2 x, continuous_const.mul hP2_contR,
        continuous_const.mul hP2_contR,
        fun x ↦ (((continuous_const.mul hP2_diff.continuous).continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds,
        fun x ↦ (((continuous_const.mul hP2_diff.continuous).continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds,
        fun _ _ ↦ rfl⟩,
      tendsto_secondKindMonicOTP_div_cos hn a⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hp := periodic_exp_neg_I_nat_mul n z
    dsimp only at hp
    rw [hp, periodic_otpCauchyOp wR P1 z]
  · exact hExp_diff.differentiableOn.mul (differentiableOn_otpCauchyOp hwR hP1_contR)
  · obtain ⟨C1P, C1M, hC1Pc, hC1Mc, hC1Pl, hC1Ml, hC1j⟩ :=
      exists_boundaryLimits_otpCauchyOp hw hP1_per hP1_diff.differentiableOn
    refine ⟨fun x ↦ P1 x,
      fun x ↦ Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * C1P x,
      fun x ↦ Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * C1M x,
      hExp_contR.mul hC1Pc, hExp_contR.mul hC1Mc,
      fun x ↦ (hP1_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      fun x ↦ ((hExp_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).mul
        (hC1Pl x),
      fun x ↦ ((hExp_diff.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).mul
        (hC1Ml x),
      fun x _ ↦ ?_⟩
    have hj := hC1j x
    linear_combination (norm := ring) Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * hj
  · have hcongr : (fun z : ℂ ↦ Complex.exp (Complex.I * z) * otpRHPSolution w n z 0 1) =
        fun z : ℂ ↦ Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * z) *
          Complex.periodicCauchyTransform (fun t : ℝ ↦ P1 t * (wR t : ℂ)) z := funext fun z ↦ by
      simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have he : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * (n : ℂ) * z) =
          Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      rw [← mul_assoc, he, otpCauchyOp_def]
    rw [hcongr]
    have hlim := tendsto_exp_neg_I_mul_periodicCauchyTransform_of_ortho
      (hwR.intervalIntegrable_ofReal_mul hP1_contR 0 (2 * Real.pi)) (by omega : 1 ≤ n - 1)
      (fun k hk ↦ by
        convert (firstKindMonicOTP_exp_ortho hwR (by omega)
          (lt_of_lt_of_le hk (Nat.sub_le n 1))).1 using 2
        ext τ; ring)
    have htop0 : (∫ τ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) * (P1 τ * (wR τ : ℂ))) = 0 := by
      convert (firstKindMonicOTP_exp_ortho hwR (by omega) (by omega : n - 1 < n)).1 using 2
      ext τ; ring
    rwa [htop0, mul_zero] at hlim
  · have hcongr : (fun z : ℂ ↦ Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
          otpRHPSolution w n z 0 1) =
        fun z : ℂ ↦ Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * z) *
          Complex.periodicCauchyTransform (fun t : ℝ ↦ P1 t * (wR t : ℂ)) z := funext fun z ↦ by
      simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have he : Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
          Complex.exp (-Complex.I * (n : ℂ) * z) =
          Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ n)]; ring
      rw [← mul_assoc, he, otpCauchyOp_def]
    rw [hcongr]
    have hlim := tendsto_exp_I_mul_periodicCauchyTransform_of_ortho
      (hwR.intervalIntegrable_ofReal_mul hP1_contR 0 (2 * Real.pi)) (by omega : 1 ≤ n - 1)
      (fun k hk ↦ by
        convert (firstKindMonicOTP_exp_ortho hwR (by omega)
          (lt_of_lt_of_le hk (Nat.sub_le n 1))).2 using 2
        ext τ; ring)
    have hbot0 : (∫ τ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) * (P1 τ * (wR τ : ℂ))) = 0 := by
      convert (firstKindMonicOTP_exp_ortho hwR (by omega) (by omega : n - 1 < n)).2 using 2
      ext τ; ring
    rwa [hbot0, mul_zero] at hlim
  · intro z
    simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hp := periodic_exp_neg_I_nat_mul n z
    dsimp only at hp
    rw [hp, periodic_otpCauchyOp wR P2 z]
  · exact ((differentiable_const a).mul hExp_diff).differentiableOn.mul
      (differentiableOn_otpCauchyOp hwR hP2_contR)
  · obtain ⟨C2P, C2M, hC2Pc, hC2Mc, hC2Pl, hC2Ml, hC2j⟩ :=
      exists_boundaryLimits_otpCauchyOp hw hP2_per hP2_diff.differentiableOn
    refine ⟨fun x ↦ a * P2 x,
      fun x ↦ a * Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * C2P x,
      fun x ↦ a * Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * C2M x,
      (continuous_const.mul hExp_contR).mul hC2Pc,
      (continuous_const.mul hExp_contR).mul hC2Mc,
      fun x ↦ (((continuous_const.mul hP2_diff.continuous).continuousAt).tendsto).mono_left
        nhdsWithin_le_nhds,
      fun x ↦ ((((continuous_const.mul hExp_diff.continuous).continuousAt).tendsto).mono_left
        nhdsWithin_le_nhds).mul (hC2Pl x),
      fun x ↦ ((((continuous_const.mul hExp_diff.continuous).continuousAt).tendsto).mono_left
        nhdsWithin_le_nhds).mul (hC2Ml x),
      fun x _ ↦ ?_⟩
    have hj := hC2j x
    linear_combination (norm := ring) a * Complex.exp (-Complex.I * (n : ℂ) * (x : ℂ)) * hj
  · have hcongr : (fun z : ℂ ↦ Complex.exp (Complex.I * z) * otpRHPSolution w n z 1 1) =
        fun z : ℂ ↦ a * (Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * z) *
          Complex.periodicCauchyTransform (fun t : ℝ ↦ P2 t * (wR t : ℂ)) z) := funext fun z ↦ by
      simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have he : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * (n : ℂ) * z) =
          Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      rw [otpCauchyOp_def]
      calc Complex.exp (Complex.I * z) * (a * Complex.exp (-Complex.I * (n : ℂ) * z) *
              Complex.periodicCauchyTransform (fun t : ℝ ↦ P2 t * (wR t : ℂ)) z)
          = a * ((Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * (n : ℂ) * z)) *
              Complex.periodicCauchyTransform (fun t : ℝ ↦ P2 t * (wR t : ℂ)) z) := by ring
        _ = _ := by rw [he]
    rw [hcongr]
    obtain ⟨hortho2, htop2, _⟩ := secondKindMonicOTP_exp_ortho_and_top hwR hn
    have hlim := (tendsto_exp_neg_I_mul_periodicCauchyTransform_of_ortho
      (hwR.intervalIntegrable_ofReal_mul hP2_contR 0 (2 * Real.pi)) (by omega : 1 ≤ n - 1)
      (fun k hk ↦ by
        convert (hortho2 k hk).1 using 2
        ext τ; ring)).const_mul a
    have htop2' : (∫ τ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) * (P2 τ * (wR τ : ℂ))) =
        -Complex.I * ((secondKindLeadingCoeff wR (n - 1) : ℝ) : ℂ)⁻¹ ^ 2 := by
      convert htop2 using 2; ext τ; ring
    rw [htop2'] at hlim
    have hval : a * ((2 * Real.pi : ℂ)⁻¹ *
        (-Complex.I * ((secondKindLeadingCoeff wR (n - 1) : ℝ) : ℂ)⁻¹ ^ 2)) = 1 := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hβ : ((secondKindLeadingCoeff wR (n - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (secondKindLeadingCoeff_pos hwR (n - 1)).ne'
      dsimp [a]; rw [otpRHPLowerScale_def]; field_simp [hpi, hβ]; ring_nf; simp [Complex.I_sq]
    rwa [hval] at hlim
  · have hcongr : (fun z : ℂ ↦ Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
          otpRHPSolution w n z 1 1) =
        fun z : ℂ ↦ a * (Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * z) *
          Complex.periodicCauchyTransform (fun t : ℝ ↦ P2 t * (wR t : ℂ)) z) := funext fun z ↦ by
      simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have he : Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
          Complex.exp (-Complex.I * (n : ℂ) * z) =
          Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 1 ≤ n)]; ring
      rw [otpCauchyOp_def]
      calc Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
            (a * Complex.exp (-Complex.I * (n : ℂ) * z) *
              Complex.periodicCauchyTransform (fun t : ℝ ↦ P2 t * (wR t : ℂ)) z)
          = a * ((Complex.exp (Complex.I * ((2 * n - 1 : ℕ) : ℂ) * z) *
              Complex.exp (-Complex.I * (n : ℂ) * z)) *
              Complex.periodicCauchyTransform (fun t : ℝ ↦ P2 t * (wR t : ℂ)) z) := by ring
        _ = _ := by rw [he]
    rw [hcongr]
    obtain ⟨hortho2, _, hbot2⟩ := secondKindMonicOTP_exp_ortho_and_top hwR hn
    have hlim := (tendsto_exp_I_mul_periodicCauchyTransform_of_ortho
      (hwR.intervalIntegrable_ofReal_mul hP2_contR 0 (2 * Real.pi)) (by omega : 1 ≤ n - 1)
      (fun k hk ↦ by
        convert (hortho2 k hk).2 using 2
        ext τ; ring)).const_mul a
    have hbot2' : (∫ τ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((n - 1 : ℕ) : ℂ) * (τ : ℂ)) * (P2 τ * (wR τ : ℂ))) =
        Complex.I * ((secondKindLeadingCoeff wR (n - 1) : ℝ) : ℂ)⁻¹ ^ 2 := by
      convert hbot2 using 2; ext τ; ring
    rw [hbot2'] at hlim
    have hval : a * (-(2 * Real.pi : ℂ)⁻¹ *
        (Complex.I * ((secondKindLeadingCoeff wR (n - 1) : ℝ) : ℂ)⁻¹ ^ 2)) = 1 := by
      have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hβ : ((secondKindLeadingCoeff wR (n - 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (secondKindLeadingCoeff_pos hwR (n - 1)).ne'
      dsimp [a]; rw [otpRHPLowerScale_def]; field_simp [hpi, hβ]; ring_nf; simp [Complex.I_sq]
    rwa [hval] at hlim

private lemma neBot_nhdsWithin_im_neg' (x : ℝ) : Filter.NeBot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) :=
  mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨(x : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], by
      rw [dist_eq_norm, show (x : ℂ) - ((x : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I) =
          ((ε / 2 : ℝ) : ℂ) * Complex.I by ring,
        norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]; linarith⟩

/-- Uniqueness part of Theorem 2.1: any solution `Y` to `IsMatrixOTPProblem` agrees with
`otpRHPSolution w n` on `ℂ \ ℝ` for `n ≥ 2`. -/
theorem eq_otpRHPSolution_of_isMatrixOTPProblem {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 2 ≤ n)
    {Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsMatrixOTPProblem (fun x : ℝ ↦ (w x).re) n Y) {z : ℂ} (hz : z.im ≠ 0) :
    Y z = otpRHPSolution w n z := by
  let wR : ℝ → ℝ := fun x ↦ (w x).re
  have hwR : IsPeriodicWeight wR := hw.isPeriodicWeight
  rw [isMatrixOTPProblem_iff_scalar] at hY
  obtain ⟨⟨hp11, hd11, ⟨p11P, p11M, hc11P, hc11M, hl11P, hl11M, hj11⟩, ht11, hb11⟩,
    ⟨hp12, hd12, ⟨p11M', p12P, p12M, hc12P, hc12M, hl11M', hl12P, hl12M, hj12⟩, ht12, hb12⟩,
    ⟨hp21, hd21, ⟨p21P, p21M, hc21P, hc21M, hl21P, hl21M, hj21⟩, ht21, hb21⟩,
    ⟨hp22, hd22, ⟨p21M', p22P, p22M, hc22P, hc22M, hl21M', hl22P, hl22M, hj22⟩, ht22, hb22⟩⟩ := hY
  have hp11M_eq : p11M' = p11M := funext fun x ↦ by
    have : Filter.NeBot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) := neBot_nhdsWithin_im_neg' x
    exact tendsto_nhds_unique (hl11M' x) (hl11M x)
  have hp21M_eq : p21M' = p21M := funext fun x ↦ by
    have : Filter.NeBot (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) := neBot_nhdsWithin_im_neg' x
    exact tendsto_nhds_unique (hl21M' x) (hl21M x)
  rcases hp11M_eq with rfl
  rcases hp21M_eq with rfl
  obtain ⟨G11, hG11_off, hG11_real, hG11_sub⟩ :=
    exists_trigPoly_of_col1_rhp (by omega : 1 ≤ n) 1 hp11 hd11 hc11P hl11P hl11M hj11 ht11 hb11
  obtain ⟨G21, hG21_off, hG21_real, hG21_sub⟩ :=
    exists_trigPoly_of_col1_rhp (by omega : 1 ≤ n) 0 hp21 hd21 hc21P hl21P hl21M hj21 ht21 hb21
  have hG11_mem : G11 ∈ trigPolySpaceComplex (2 * n) := by
    have h1 : (fun w : ℂ ↦ G11 w - Complex.cos ((n : ℂ) * w)) ∈
        trigPolySpaceComplex (2 * n - 1) := by simpa using hG11_sub
    have hcos : (fun w : ℂ ↦ Complex.cos ((n : ℂ) * w)) ∈ trigPolySpaceComplex (2 * n) := by
      rw [show (fun w : ℂ ↦ Complex.cos ((n : ℂ) * w)) = trigBasisFunComplex (2 * n - 1) by
        ext w; rw [trigBasisFunComplex_two_mul_sub_one (by omega)]]
      exact trigBasisFunComplex_mem_trigPolySpaceComplex (by omega)
    rw [show G11 = (fun w : ℂ ↦ G11 w - Complex.cos ((n : ℂ) * w)) +
        fun w : ℂ ↦ Complex.cos ((n : ℂ) * w) by ext w; simp]
    exact Submodule.add_mem _ (trigPolySpaceComplex_mono (by omega) h1) hcos
  have hG21_mem : G21 ∈ trigPolySpaceComplex (2 * n - 1) := by simpa using hG21_sub
  obtain ⟨hY12_eq, hortho11, htop11, hbot11⟩ := solve_second_column_rhp hw hn
    (differentiable_of_mem_trigPolySpaceComplex hG11_mem)
    (periodic_of_mem_trigPolySpaceComplex hG11_mem)
    hp12 hd12 hc12P hl12P hl12M
    (fun x hx ↦ by rw [hG11_real x, hj11 x hx]; exact hj12 x hx) ht12 hb12
  obtain ⟨hY22_eq, hortho21, htop21, hbot21⟩ := solve_second_column_rhp hw hn
    (differentiable_of_mem_trigPolySpaceComplex hG21_mem)
    (periodic_of_mem_trigPolySpaceComplex hG21_mem)
    hp22 hd22 hc22P hl22P hl22M
    (fun x hx ↦ by rw [hG21_real x, hj21 x hx]; exact hj22 x hx) ht22 hb22
  have hG11_contR : Continuous fun x : ℝ ↦ G11 x :=
    (differentiable_of_mem_trigPolySpaceComplex hG11_mem).continuous.comp Complex.continuous_ofReal
  have hG11_eq_P1 : G11 = firstKindMonicOTP wR n :=
    eq_firstKindMonicOTP_of_ortho hwR (by omega) (by simpa using hG11_sub)
      (integral_complex_mul_ofReal_weight_eq_zero_of_exp_ortho hwR (by omega) hG11_contR
        (fun k hk ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
          · exact (hortho11 k hlt).1
          · simpa using htop11)
        (fun k hk ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
          · exact (hortho11 k hlt).2
          · simpa using hbot11))
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hG21_contR : Continuous fun x : ℝ ↦ G21 x :=
    (differentiable_of_mem_trigPolySpaceComplex hG21_mem).continuous.comp Complex.continuous_ofReal
  have hG21_ortho : ∀ g ∈ trigPolySpaceReal (2 * m),
      ∫ x in (0 : ℝ)..(2 * Real.pi), G21 x * ((g x * wR x : ℝ) : ℂ) = 0 := by
    have hcos_m : ∫ x in (0 : ℝ)..(2 * Real.pi),
        G21 x * ((Real.cos ((m : ℕ) * x) : ℝ) : ℂ) * (wR x : ℂ) = 0 := by
      rw [integral_mul_ofReal_cos_eq hwR hG21_contR m,
        show (∫ x in (0 : ℝ)..(2 * Real.pi),
          G21 x * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) * (wR x : ℂ)) = -(2 * Real.pi) by
          simpa [m] using hbot21,
        show (∫ x in (0 : ℝ)..(2 * Real.pi),
          G21 x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * (wR x : ℂ)) = 2 * Real.pi by
          simpa [m] using htop21]
      ring
    intro g hg
    rw [mem_trigPolySpaceReal_two_mul_iff hm] at hg
    obtain ⟨ag, bg, hg_eq⟩ := hg
    have hlow_mem : (fun x : ℝ ↦ ∑ k ∈ Finset.range m,
        (ag k * Real.cos ((k : ℕ) * x) + bg k * Real.sin ((k : ℕ) * x))) ∈
        trigPolySpaceReal (2 * m - 1) := by
      rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, mem_trigPolySpaceReal_two_mul_add_one_iff]
      refine ⟨ag, bg, fun x ↦ ?_⟩
      rw [show m - 1 + 1 = m by omega]
    have hlow_zero := integral_complex_mul_ofReal_weight_eq_zero_of_exp_ortho hwR hm hG21_contR
      (fun k hk ↦ (hortho21 k hk).1) (fun k hk ↦ (hortho21 k hk).2) _ hlow_mem
    have hci := hwR.intervalIntegrable_ofReal_mul (hG21_contR.mul
      (by fun_prop : Continuous fun x : ℝ ↦ ((Real.cos ((m : ℕ) * x) : ℝ) : ℂ))) 0 (2 * Real.pi)
    have hlow_int := hwR.intervalIntegrable_ofReal_mul
      (hG21_contR.mul (by fun_prop : Continuous fun x : ℝ ↦
        ((∑ k ∈ Finset.range m,
          (ag k * Real.cos ((k : ℕ) * x) + bg k * Real.sin ((k : ℕ) * x)) : ℝ) : ℂ)))
      0 (2 * Real.pi)
    have hadd := intervalIntegral.integral_add (hci.const_mul (ag m : ℂ)) hlow_int
    dsimp only [Pi.mul_apply, Function.comp_apply] at hadd
    have hcongr : (fun x : ℝ ↦ G21 x * ((g x * wR x : ℝ) : ℂ)) =
        fun x : ℝ ↦
          (ag m : ℂ) * (G21 x * ((Real.cos ((m : ℕ) * x) : ℝ) : ℂ) * (wR x : ℂ)) +
          G21 x * ((∑ k ∈ Finset.range m,
            (ag k * Real.cos ((k : ℕ) * x) + bg k * Real.sin ((k : ℕ) * x)) : ℝ) : ℂ) *
            (wR x : ℂ) :=
      funext fun x ↦ by rw [hg_eq x]; push_cast; ring
    have hlow_zero' : (∫ x in (0 : ℝ)..(2 * Real.pi),
        G21 x * ((∑ k ∈ Finset.range m,
          (ag k * Real.cos ((k : ℕ) * x) + bg k * Real.sin ((k : ℕ) * x)) : ℝ) : ℂ) *
          (wR x : ℂ)) = 0 := by
      convert hlow_zero using 2; ext x; push_cast; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ congrFun hcongr x, hadd,
      intervalIntegral.integral_const_mul, hcos_m, hlow_zero']; ring
  have hG21_m : G21 ∈ trigPolySpaceComplex (2 * m + 1) := by
    rwa [show 2 * m + 1 = 2 * n - 1 by omega]
  rw [mem_trigPolySpaceComplex_two_mul_add_one_iff] at hG21_m
  obtain ⟨a2, b2, hG21_sum⟩ := hG21_m
  let R : ℂ → ℂ := fun w : ℂ ↦ G21 w - b2 m * Complex.sin ((m : ℂ) * w)
  have hR_mem : R ∈ trigPolySpaceComplex (2 * m) := by
    rw [mem_trigPolySpaceComplex_two_mul_iff hm]
    refine ⟨a2, b2, fun w ↦ ?_⟩
    dsimp [R]; rw [hG21_sum w, Finset.sum_range_succ]; ring
  have hG21_sin : ∫ x in (0 : ℝ)..(2 * Real.pi),
      G21 x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (wR x : ℂ) = 2 * Real.pi * Complex.I := by
    rw [integral_mul_ofReal_sin_eq hwR hG21_contR m,
      show (∫ x in (0 : ℝ)..(2 * Real.pi),
        G21 x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) * (wR x : ℂ)) = 2 * Real.pi by
        simpa [m] using htop21,
      show (∫ x in (0 : ℝ)..(2 * Real.pi),
        G21 x * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) * (wR x : ℂ)) = -(2 * Real.pi) by
        simpa [m] using hbot21]
    ring
  have hG21_P2 : ∫ x in (0 : ℝ)..(2 * Real.pi),
      G21 x * secondKindMonicOTP wR m x * (wR x : ℂ) = 2 * Real.pi * Complex.I := by
    rw [integral_mul_secondKindMonicOTP_eq_sin hwR hm hG21_contR hG21_ortho, hG21_sin]
  have hG21_P2' : ∫ x in (0 : ℝ)..(2 * Real.pi),
      G21 x * secondKindMonicOTP wR m x * (wR x : ℂ) =
      b2 m * ((secondKindLeadingCoeff wR m : ℝ) : ℂ)⁻¹ ^ 2 := by
    have hiR := hwR.intervalIntegrable_ofReal_mul
      (((differentiable_of_mem_trigPolySpaceComplex hR_mem).continuous.comp
        Complex.continuous_ofReal).mul
        ((differentiable_of_mem_trigPolySpaceComplex
          (secondKindMonicOTP_mem_trigPolySpaceComplex wR m)).continuous.comp
          Complex.continuous_ofReal)) 0 (2 * Real.pi)
    have hiS := hwR.intervalIntegrable_ofReal_mul
      (((differentiable_of_mem_trigPolySpaceComplex
        (secondKindMonicOTP_mem_trigPolySpaceComplex wR m)).continuous.comp
        Complex.continuous_ofReal).mul (by fun_prop : Continuous fun x : ℝ ↦
        ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ))) 0 (2 * Real.pi)
    have hadd := intervalIntegral.integral_add hiR (hiS.const_mul (b2 m))
    dsimp only [Pi.mul_apply, Function.comp_apply] at hadd
    have hcongr : (fun x : ℝ ↦ G21 x * secondKindMonicOTP wR m x * (wR x : ℂ)) =
        fun x : ℝ ↦ R x * secondKindMonicOTP wR m x * (wR x : ℂ) +
          b2 m * (secondKindMonicOTP wR m x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (wR x : ℂ)) :=
      funext fun x ↦ by
        change G21 x * secondKindMonicOTP wR m x * (wR x : ℂ) =
          (G21 x - b2 m * Complex.sin ((m : ℂ) * x)) * secondKindMonicOTP wR m x * (wR x : ℂ) +
          b2 m * (secondKindMonicOTP wR m x * ((Real.sin ((m : ℕ) * x) : ℝ) : ℂ) * (wR x : ℂ))
        push_cast; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ congrFun hcongr x, hadd,
      intervalIntegral.integral_const_mul,
      integral_trigPoly_mul_secondKindMonicOTP_eq_zero hwR m hR_mem,
      secondKindMonicOTP_integral_sin hwR hm, zero_add]
  have hb2m : b2 m = otpRHPLowerScale wR n := by
    have heq := hG21_P2'.symm.trans hG21_P2
    have hβ : ((secondKindLeadingCoeff wR m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (secondKindLeadingCoeff_pos hwR m).ne'
    rw [otpRHPLowerScale_def]; change _ = 2 * Real.pi * Complex.I *
      ((secondKindLeadingCoeff wR m : ℝ) : ℂ) ^ 2
    have hmul : b2 m * ((secondKindLeadingCoeff wR m : ℝ) : ℂ)⁻¹ ^ 2 *
        ((secondKindLeadingCoeff wR m : ℝ) : ℂ) ^ 2 =
        2 * Real.pi * Complex.I * ((secondKindLeadingCoeff wR m : ℝ) : ℂ) ^ 2 :=
      congrArg (· * ((secondKindLeadingCoeff wR m : ℝ) : ℂ) ^ 2) heq
    rwa [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hβ), mul_one] at hmul
  let a : ℂ := otpRHPLowerScale wR n
  have ha0 : a ≠ 0 := otpRHPLowerScale_ne_zero hwR n
  have hG21_eq_P2 : G21 = fun w : ℂ ↦ a * secondKindMonicOTP wR m w := by
    let F : ℂ → ℂ := fun w ↦ a⁻¹ * G21 w
    have hF_sub : (fun w : ℂ ↦ F w - Complex.sin ((m : ℂ) * w)) ∈
        trigPolySpaceComplex (2 * m) := by
      have heq : (fun w : ℂ ↦ F w - Complex.sin ((m : ℂ) * w)) = a⁻¹ • R := by
        ext w; dsimp [F, R]; rw [hb2m]; change a⁻¹ * G21 w - Complex.sin ((m : ℂ) * w) =
          a⁻¹ * (G21 w - a * Complex.sin ((m : ℂ) * w))
        field_simp [ha0]
      rw [heq]; exact Submodule.smul_mem _ _ hR_mem
    have hF_ortho : ∀ g ∈ trigPolySpaceReal (2 * m),
        ∫ x in (0 : ℝ)..(2 * Real.pi), F x * ((g x * wR x : ℝ) : ℂ) = 0 := fun g hg ↦ by
      rw [intervalIntegral.integral_congr
          (g := fun x : ℝ ↦ a⁻¹ * (G21 x * ((g x * wR x : ℝ) : ℂ))) fun x _ ↦ by
            dsimp [F]; ring,
        intervalIntegral.integral_const_mul, hG21_ortho g hg, mul_zero]
    have hF_eq := eq_secondKindMonicOTP_of_ortho hwR hm hF_sub hF_ortho
    ext w
    have hw_eq : a⁻¹ * G21 w = secondKindMonicOTP wR m w := congrFun hF_eq w
    have hmul : a * (a⁻¹ * G21 w) = a * secondKindMonicOTP wR m w := congrArg (a * ·) hw_eq
    rwa [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at hmul
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [otpRHPSolution_def, ← hG11_off z hz, hG11_eq_P1, wR]
  · rw [hY12_eq z hz]; simp [otpRHPSolution_def, hG11_eq_P1, wR]
  · simp [otpRHPSolution_def, ← hG21_off z hz, hG21_eq_P2, m, a, wR]
  · rw [hY22_eq z hz]
    simp [otpRHPSolution_def, hG21_eq_P2, otpCauchyOp_smul, mul_assoc, mul_left_comm, m, a, wR]

/-- Combined existence and uniqueness off `ℝ` for the matrix Riemann--Hilbert problem (`n ≥ 2`). -/
theorem existsUnique_isMatrixOTPProblem {w : ℂ → ℂ} {ρ : ℝ}
    (hw : IsAnalyticPeriodicWeight w ρ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      IsMatrixOTPProblem (fun x : ℝ ↦ (w x).re) n Y ∧
        ∀ Y' : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
          IsMatrixOTPProblem (fun x : ℝ ↦ (w x).re) n Y' →
            ∀ {z : ℂ}, z.im ≠ 0 → Y' z = Y z :=
  ⟨otpRHPSolution w n, isMatrixOTPProblem_otpRHPSolution hw hn,
    fun _ hY' {_} hz ↦ eq_otpRHPSolution_of_isMatrixOTPProblem hw hn hY' hz⟩

/-! ### 3. Non-Vacuity and Source Erratum Witnesses -/

/-- Non-vacuity witness: `otpRHPSolution (fun _ ↦ 1) 2` solves the matrix RHP for `w = 1, n = 2`. -/
theorem isMatrixOTPProblem_otpRHPSolution_one_two :
    IsMatrixOTPProblem (fun _ : ℝ ↦ (1 : ℝ)) 2 (otpRHPSolution (fun _ : ℂ ↦ (1 : ℂ)) 2) := by
  simpa using isMatrixOTPProblem_otpRHPSolution isAnalyticPeriodicWeight_one (le_rfl : 2 ≤ 2)

/-- Exact lower-row scale factor for `w = 1, n = 2`: `a_2 = 2 i`. -/
theorem otpRHPLowerScale_one_two :
    otpRHPLowerScale (fun _ : ℝ ↦ (1 : ℝ)) 2 = 2 * Complex.I := by
  rw [otpRHPLowerScale_def, show (2 - 1 : ℕ) = 1 by rfl,
    secondKindLeadingCoeff_one (le_rfl : 1 ≤ 1)]
  have hsq : (((Real.pi)⁻¹.sqrt : ℝ) : ℂ) ^ 2 = ((Real.pi : ℂ))⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hsq]; field_simp [hpi]

/-- Erratum witness: at `w = 1, n = 2`, `a_2 = 2 i ≠ 2π i / β_1^2 = 2π^2 i`. -/
theorem otpRHPLowerScale_one_two_ne_printed :
    otpRHPLowerScale (fun _ : ℝ ↦ (1 : ℝ)) 2 ≠
      2 * Real.pi * Complex.I /
        ((secondKindLeadingCoeff (fun _ : ℝ ↦ (1 : ℝ)) (2 - 1) : ℝ) : ℂ) ^ 2 := by
  rw [otpRHPLowerScale_one_two, show (2 - 1 : ℕ) = 1 by rfl,
    secondKindLeadingCoeff_one (le_rfl : 1 ≤ 1)]
  have hsq : (((Real.pi)⁻¹.sqrt : ℝ) : ℂ) ^ 2 = ((Real.pi : ℂ))⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv]
  rw [hsq, div_inv_eq_mul]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.I_im, mul_one,
    Complex.im_ofNat, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re,
    Complex.ofReal_im] at him
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- Erratum witness: replacing `a_2` by the printed formula `2π i / β_1^2` violates the matrix RHP
for `w = 1, n = 2`. -/
theorem not_isMatrixOTPProblem_printed_scale_one_two :
    ¬ IsMatrixOTPProblem (fun _ : ℝ ↦ (1 : ℝ)) 2
      (fun z : ℂ ↦
        let wR : ℝ → ℝ := fun _ ↦ 1
        let a_bad : ℂ := 2 * Real.pi * Complex.I /
          ((secondKindLeadingCoeff wR (2 - 1) : ℝ) : ℂ) ^ 2
        !![firstKindMonicOTP wR 2 z,
           Complex.exp (-Complex.I * (2 : ℂ) * z) * otpCauchyOp wR (firstKindMonicOTP wR 2) z;
           a_bad * secondKindMonicOTP wR (2 - 1) z,
           a_bad * Complex.exp (-Complex.I * (2 : ℂ) * z) *
             otpCauchyOp wR (secondKindMonicOTP wR (2 - 1)) z]) := by
  intro hbad
  have huniq := eq_otpRHPSolution_of_isMatrixOTPProblem isAnalyticPeriodicWeight_one
    (le_rfl : 2 ≤ 2) hbad (z := Complex.I) (by simp)
  have h10 := congrFun (congrFun huniq 1) 0
  simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one] at h10
  have hsin_ne : secondKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) (2 - 1) Complex.I ≠ 0 := by
    rw [show (2 - 1 : ℕ) = 1 by rfl, secondKindMonicOTP_one (le_rfl : 1 ≤ 1), Nat.cast_one,
      one_mul]
    intro hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp at him
  exact otpRHPLowerScale_one_two_ne_printed (mul_right_cancel₀ hsin_ne h10).symm

/-- Erratum witness: for `w = 1, n = 1`, `otpRHPSolution` does not solve `IsMatrixOTPProblem`
because `e^{iz} Y_{2,2}(z) = i / 2 ≠ 1` on `{0 < Im z}`. -/
theorem not_isMatrixOTPProblem_otpRHPSolution_one_one :
    ¬ IsMatrixOTPProblem (fun _ : ℝ ↦ (1 : ℝ)) 1 (otpRHPSolution (fun _ : ℂ ↦ (1 : ℂ)) 1) := by
  intro h1
  rw [isMatrixOTPProblem_iff_scalar] at h1
  obtain ⟨_, _, _, ⟨_, _, _, htop, _⟩⟩ := h1
  have hP0 : secondKindMonicOTP (fun _ : ℝ ↦ (1 : ℝ)) (1 - 1) = fun _ : ℂ ↦ (1 : ℂ) := by
    ext z
    rw [show (1 - 1 : ℕ) = 0 by rfl, secondKindMonicOTP_def, mul_zero, zero_add,
      complexifyTrigPoly_def, Finset.sum_range_one, trigBasisFunComplex_zero, mul_one,
      trigCoeff_def, trigGramSchmidt_zero]
    simp [trigBasisFun_zero, Real.two_pi_pos.ne']
  have ha1 : otpRHPLowerScale (fun _ : ℝ ↦ (1 : ℝ)) 1 = Complex.I := by
    rw [otpRHPLowerScale_def, show (1 - 1 : ℕ) = 0 by rfl, secondKindLeadingCoeff_def,
      trigGramSchmidt_zero, otpNormSq_eq_otpInner, otpInner_def]
    simp only [trigBasisFun_zero, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [Complex.ofReal_inv, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  have hev : ∀ᶠ z in Filter.comap Complex.im Filter.atTop,
      Complex.exp (Complex.I * z) * otpRHPSolution (fun _ : ℂ ↦ (1 : ℂ)) 1 z 1 1 =
        Complex.I / 2 := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z (hz : 0 < z.im)
    simp only [otpRHPSolution_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_one, mul_one, Complex.one_re, otpCauchyOp_def]
    rw [ha1, hP0]
    have h1C : (fun t : ℝ ↦ (1 : ℂ) * (((1 : ℝ) : ℝ) : ℂ)) = fun _ : ℝ ↦ (1 : ℂ) :=
      funext fun _ ↦ by simp
    rw [h1C, Complex.periodicCauchyTransform_one_of_im_pos hz]
    have hexp0 : Complex.exp (Complex.I * z) * Complex.exp (-Complex.I * z) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (norm := ring) (Complex.I * (1 / 2 : ℂ)) * hexp0
  have : Filter.NeBot (Filter.comap Complex.im Filter.atTop) :=
    Filter.comap_neBot fun _ hs ↦ let ⟨r, hr⟩ := Filter.mem_atTop_sets.mp hs
      ⟨(r : ℂ) * Complex.I, by simpa using hr r le_rfl⟩
  have heq : Complex.I / 2 = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htop
  have him := congrArg Complex.im heq
  simp at him

end Papers.arxiv_2103_03601

end
