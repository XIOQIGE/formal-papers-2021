module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, Borka Jadrijević, and László
   Remete, "Totally real Thue inequalities over imaginary quadratic fields: an improvement",
   arXiv:2102.12883v1, https://arxiv.org/abs/2102.12883v1 (Glasnik Matematički 55(2), 2020,
   191-194, DOI: 10.3336/gm.55.2.02). Original paper copyright (c) 2020-2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12883.Algorithm
public import Papers.arxiv_2102_12883.Remark2

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Concrete Non-Degenerate Witnesses for Relative Totally Real Thue Inequalities

Concrete intended-domain witnesses for Gaál–Jadrijević–Remete,
*Totally real Thue inequalities over imaginary quadratic fields: an improvement*
(`arXiv:2102.12883v1`), verifying joint satisfiability of all hypotheses across both congruence
classes (`m ≡ 3 (mod 4)` and `m ≡ 1, 2 (mod 4)`) and both reducible and `ℚ`-irreducible cubic
forms:

* **Reducible totally real cubic form `witnessCubicRed` (`X^3 - X Y^2`)**:
  exact evaluation of `constC` and `constG` (`witnessCubicRed_constC_constG`), large-`|y|`
  reduction witnesses for `(6)`, `(5)`, and `(4)` over `m = 3`
  (`witnessCubicRed_mod_three_I2`, `witnessCubicRed_mod_three_I1`,
  `witnessCubicRed_mod_three_cross_nonzero`) and over `m = 2` (`witnessCubicRed_mod_two_I2`,
  `witnessCubicRed_mod_two_I1`).
* **Irreducible totally real cubic form `witnessCubicIrr` (`X^3 - 3 X Y^2 + Y^3`)**:
  `ℚ`-irreducibility, real-rootedness, and Theorem 1 witness over `m = 3` where Remark 2's
  threshold `s^2 < m` does not hold (`witnessCubicIrr_thue_m3`), together with Remark 2 large-`m`
  reduction witnesses over `m = 7` (`s = 2`, `witnessCubicIrr_remark2_m7`) and `m = 5` (`s = 1`,
  `witnessCubicIrr_remark2_m5`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2102_12883

open Polynomial NumberField Complex

/-! ### 1. Reducible totally real cubic form `X^3 - X Y^2` -/

/-- Concrete reducible totally real cubic binary form `F(X, Y) = X^3 - X Y^2`. -/
noncomputable def witnessCubicRed : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2

private lemma witnessCubicRed_isHomogeneous : witnessCubicRed.IsHomogeneous 3 := by
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ 0
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ 1
  exact (hx0.pow 3).sub (hx0.mul (hx1.pow 2))

private lemma witnessCubicRed_dehomogenize :
    MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicRed =
      Polynomial.X ^ 3 - Polynomial.X := by
  simp [witnessCubicRed]

private lemma witnessCubicRed_monic :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicRed).Monic := by
  rw [witnessCubicRed_dehomogenize]
  exact (Polynomial.monic_X_pow 3).sub_of_left (by compute_degree!)

private lemma witnessCubicRed_roots_inj :
    Function.Injective (![-1, 0, 1] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

private lemma witnessCubicRed_roots_eq_zero :
    ∀ i : Fin 3,
      Polynomial.aeval ((![-1, 0, 1] : Fin 3 → ℝ) i)
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicRed) = 0 := by
  intro i
  rw [witnessCubicRed_dehomogenize]
  fin_cases i
  · simp; norm_num
  · simp
  · simp

private lemma aeval_witnessCubicRed_self_eq_zero (z : ℂ) :
    MvPolynomial.aeval ![z, z] witnessCubicRed = 0 := by
  simp only [witnessCubicRed, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma witnessCubicRed_norm_self_le_one {m : ℕ} [NeZero m] (x : 𝓞 (ImagQuadField m)) :
    ‖MvPolynomial.aeval
        ![complexEmbed m (x : ImagQuadField m), complexEmbed m (x : ImagQuadField m)]
        witnessCubicRed‖ ≤ 1 := by
  rw [aeval_witnessCubicRed_self_eq_zero, norm_zero]
  norm_num

private lemma witnessCubicRed_thue_reduction {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (x : 𝓞 (ImagQuadField m)) :
    (‖complexEmbed m (x : ImagQuadField m)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam m * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt m) ^ ((1 : ℝ) / (3 - 2 : ℕ))) →
        coord₂ hsf x * coord₁ hsf x = coord₁ hsf x * coord₂ hsf x) ∧
    (‖complexEmbed m (x : ImagQuadField m)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam m * constC ![-1, 0, 1] (1 / 2) 1) ^ ((1 : ℝ) / (3 - 1 : ℕ))) →
        (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = 0 →
        (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = 0) ∧
    (‖complexEmbed m (x : ImagQuadField m)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam m * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt m) ^ ((1 : ℝ) / (3 - 1 : ℕ))) →
        coord₂ hsf x = 0 → coord₂ hsf x = 0) :=
  (thue_inequality_reduction (by decide : 3 ≤ 3) witnessCubicRed_isHomogeneous
    witnessCubicRed_monic witnessCubicRed_roots_inj witnessCubicRed_roots_eq_zero
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hsf
    (witnessCubicRed_norm_self_le_one x)).2.2.2

/-- Exact evaluation of `constC` and `constG` for `witnessCubicRed` (`α = ![-1, 0, 1]`,
`ε = 1 / 2`, `K = 1`): `C = 4` and `G = 2`. -/
theorem witnessCubicRed_constC_constG :
    constC ![-1, 0, 1] (1 / 2) 1 = 4 ∧ constG ![-1, 0, 1] (1 / 2) 1 = 2 := by
  rw [constC_def, constG_def, rootMinProdSep_neg_one_zero_one, rootMinSep_neg_one_zero_one]
  norm_num

/-- Witness for `(6)` (`im_coord_eq_zero_of_norm_gt`) over `m = 3` (`s = 2`) using
`witnessCubicRed`: `x = y = (intCoordsEquiv hsf).symm (10, 0)` satisfies `‖F(ι x, ι y)‖ ≤ 1`,
`‖ι y‖ > max G ((s C / √3) ^ (1 / 2))`, `coord₂ hsf y = 0`, and `coord₂ hsf x = 0` via
`thue_inequality_reduction`. -/
theorem witnessCubicRed_mod_three_I2 :
    let hsf : Squarefree 3 := Nat.prime_three.squarefree
    let x := (intCoordsEquiv hsf).symm (10, 0)
    let y := (intCoordsEquiv hsf).symm (10, 0)
    ‖MvPolynomial.aeval ![complexEmbed 3 (x : ImagQuadField 3),
        complexEmbed 3 (y : ImagQuadField 3)] witnessCubicRed‖ ≤ 1 ∧
      ‖complexEmbed 3 (y : ImagQuadField 3)‖ > max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 3 * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt 3) ^ ((1 : ℝ) / (3 - 1 : ℕ))) ∧
      coord₁ hsf x ≠ 0 ∧ coord₁ hsf y ≠ 0 ∧ coord₂ hsf y = 0 ∧ coord₂ hsf x = 0 := by
  intro hsf x y
  have hs3 : sParam 3 = 2 := sParam_of_mod_four_eq_three (by decide)
  have hιy : complexEmbed 3 (y : ImagQuadField 3) = 10 := by
    rw [complexEmbed_coe hsf y]
    simp [y]
    norm_num
  have hnorm_y : ‖complexEmbed 3 (y : ImagQuadField 3)‖ = 10 := by
    rw [hιy]
    norm_num
  have hsol := witnessCubicRed_norm_self_le_one x
  obtain ⟨hC, hG⟩ := witnessCubicRed_constC_constG
  have hy_gt : ‖complexEmbed 3 (y : ImagQuadField 3)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 3 * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt 3) ^
          ((1 : ℝ) / (3 - 1 : ℕ))) := by
    rw [hnorm_y, hC, hG, hs3]
    norm_num only
    rw [gt_iff_lt, max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    rw [← Real.sqrt_eq_rpow]
    have h1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv : (8 : ℝ) / Real.sqrt 3 < 8 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hthue := witnessCubicRed_thue_reduction hsf x
  have hy2 : coord₂ hsf y = 0 := coord₂_intCoordsEquiv_symm hsf 10 0
  have hx2 : coord₂ hsf x = 0 := hthue.2.2 hy_gt hy2
  exact ⟨hsol, hy_gt, by simp [x], by simp [y], hy2, hx2⟩

/-- Witness for `(5)` (`re_coord_eq_zero_of_norm_gt`) over `m = 3` (`s = 2`) using
`witnessCubicRed`: `x = y = (intCoordsEquiv hsf).symm (-5, 10)` satisfies `‖F(ι x, ι y)‖ ≤ 1`,
`‖ι y‖ > max G ((s C) ^ (1 / 2))`, `2 y₁ + y₂ = 0`, all coordinates nonzero, and
`2 x₁ + x₂ = 0` via `thue_inequality_reduction`. -/
theorem witnessCubicRed_mod_three_I1 :
    let hsf : Squarefree 3 := Nat.prime_three.squarefree
    let x := (intCoordsEquiv hsf).symm (-5, 10)
    let y := (intCoordsEquiv hsf).symm (-5, 10)
    ‖MvPolynomial.aeval ![complexEmbed 3 (x : ImagQuadField 3),
        complexEmbed 3 (y : ImagQuadField 3)] witnessCubicRed‖ ≤ 1 ∧
      ‖complexEmbed 3 (y : ImagQuadField 3)‖ > max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 3 * constC ![-1, 0, 1] (1 / 2) 1) ^ ((1 : ℝ) / (3 - 1 : ℕ))) ∧
      (sParam 3 : ℤ) * coord₁ hsf y + ((sParam 3 : ℤ) - 1) * coord₂ hsf y = 0 ∧
      coord₁ hsf x ≠ 0 ∧ coord₂ hsf x ≠ 0 ∧ coord₁ hsf y ≠ 0 ∧ coord₂ hsf y ≠ 0 ∧
      (sParam 3 : ℤ) * coord₁ hsf x + ((sParam 3 : ℤ) - 1) * coord₂ hsf x = 0 := by
  intro hsf x y
  have hs3 : sParam 3 = 2 := sParam_of_mod_four_eq_three (by decide)
  have hιy : complexEmbed 3 (y : ImagQuadField 3) = 5 * (Real.sqrt 3 : ℂ) * Complex.I := by
    rw [complexEmbed_coe hsf y]
    simp [y]
    ring
  have hnorm_y : ‖complexEmbed 3 (y : ImagQuadField 3)‖ = 5 * Real.sqrt 3 := by
    rw [hιy, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsol := witnessCubicRed_norm_self_le_one x
  obtain ⟨hC, hG⟩ := witnessCubicRed_constC_constG
  have hy_gt : ‖complexEmbed 3 (y : ImagQuadField 3)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 3 * constC ![-1, 0, 1] (1 / 2) 1) ^ ((1 : ℝ) / (3 - 1 : ℕ))) := by
    rw [hnorm_y, hC, hG, hs3]
    norm_num only
    have h1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h8 : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [gt_iff_lt, max_lt_iff, ← Real.sqrt_eq_rpow]
    exact ⟨by linarith, by linarith⟩
  have hthue := witnessCubicRed_thue_reduction hsf x
  have hy0 : (sParam 3 : ℤ) * coord₁ hsf y + ((sParam 3 : ℤ) - 1) * coord₂ hsf y = 0 := by
    simp [y]
  have hx0 : (sParam 3 : ℤ) * coord₁ hsf x + ((sParam 3 : ℤ) - 1) * coord₂ hsf x = 0 :=
    hthue.2.1 hy_gt hy0
  exact ⟨hsol, hy_gt, hy0, by simp [x], by simp [x], by simp [y], by simp [y], hx0⟩

/-- Witness for `(4)` (`coord_cross_eq_of_norm_gt`) over `m = 3` (`s = 2`) with all
coordinates nonzero: `x = y = (intCoordsEquiv hsf).symm (10, 10)` satisfies `‖F(ι x, ι y)‖ ≤ 1`,
`‖ι y‖ > max G ((s C / √3) ^ (1 / (3 - 2)))`, and `x₂ y₁ = x₁ y₂` via
`thue_inequality_reduction`. -/
theorem witnessCubicRed_mod_three_cross_nonzero :
    let hsf : Squarefree 3 := Nat.prime_three.squarefree
    let x := (intCoordsEquiv hsf).symm (10, 10)
    let y := (intCoordsEquiv hsf).symm (10, 10)
    ‖MvPolynomial.aeval ![complexEmbed 3 (x : ImagQuadField 3),
        complexEmbed 3 (y : ImagQuadField 3)] witnessCubicRed‖ ≤ 1 ∧
      ‖complexEmbed 3 (y : ImagQuadField 3)‖ > max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 3 * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt 3) ^ ((1 : ℝ) / (3 - 2 : ℕ))) ∧
      coord₁ hsf x ≠ 0 ∧ coord₂ hsf x ≠ 0 ∧ coord₁ hsf y ≠ 0 ∧ coord₂ hsf y ≠ 0 ∧
      coord₂ hsf x * coord₁ hsf y = coord₁ hsf x * coord₂ hsf y := by
  intro hsf x y
  have hs3 : sParam 3 = 2 := sParam_of_mod_four_eq_three (by decide)
  have hιy : complexEmbed 3 (y : ImagQuadField 3) = 15 + 5 * (Real.sqrt 3 : ℂ) * Complex.I := by
    rw [complexEmbed_coe hsf y]
    simp [y]
    ring
  have hnorm_y : ‖complexEmbed 3 (y : ImagQuadField 3)‖ = Real.sqrt 300 := by
    rw [hιy, Complex.norm_def, Complex.normSq_apply]
    have hre : (15 + 5 * (Real.sqrt 3 : ℂ) * Complex.I).re = 15 := by simp
    have him : (15 + 5 * (Real.sqrt 3 : ℂ) * Complex.I).im = 5 * Real.sqrt 3 := by simp
    rw [hre, him]
    have hsq : 15 * 15 + 5 * Real.sqrt 3 * (5 * Real.sqrt 3) = 300 := by
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hsq]
  have hsol := witnessCubicRed_norm_self_le_one x
  obtain ⟨hC, hG⟩ := witnessCubicRed_constC_constG
  have hy_gt : ‖complexEmbed 3 (y : ImagQuadField 3)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 3 * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt 3) ^
          ((1 : ℝ) / (3 - 2 : ℕ))) := by
    rw [hnorm_y, hC, hG, hs3]
    norm_num only
    have h1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv : (8 : ℝ) / Real.sqrt 3 < 8 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have h8 : (8 : ℝ) < Real.sqrt 300 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.rpow_one, gt_iff_lt, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hthue := witnessCubicRed_thue_reduction hsf x
  have hcross : coord₂ hsf x * coord₁ hsf y = coord₁ hsf x * coord₂ hsf y :=
    hthue.1 hy_gt
  exact ⟨hsol, hy_gt, by simp [x], by simp [x], by simp [y], by simp [y], hcross⟩

/-- Witness for `(6)` (`im_coord_eq_zero_of_norm_gt`) over `m = 2` (`s = 1`) using
`witnessCubicRed`: `x = y = (intCoordsEquiv hsf).symm (10, 0)` satisfies `‖F(ι x, ι y)‖ ≤ 1`,
`‖ι y‖ > max G ((s C / √2) ^ (1 / 2))`, `coord₂ hsf y = 0`, and `coord₂ hsf x = 0` via
`thue_inequality_reduction`. -/
theorem witnessCubicRed_mod_two_I2 :
    let hsf : Squarefree 2 := Nat.prime_two.squarefree
    let x := (intCoordsEquiv hsf).symm (10, 0)
    let y := (intCoordsEquiv hsf).symm (10, 0)
    ‖MvPolynomial.aeval
        ![complexEmbed 2 (x : ImagQuadField 2), complexEmbed 2 (y : ImagQuadField 2)]
        witnessCubicRed‖ ≤ 1 ∧
      ‖complexEmbed 2 (y : ImagQuadField 2)‖ >
        max (constG ![-1, 0, 1] (1 / 2) 1)
          ((sParam 2 * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt 2) ^
            ((1 : ℝ) / (3 - 1 : ℕ))) ∧
      coord₁ hsf x ≠ 0 ∧ coord₁ hsf y ≠ 0 ∧ coord₂ hsf y = 0 ∧ coord₂ hsf x = 0 := by
  intro hsf x y
  have hs2 : sParam 2 = 1 := sParam_of_mod_four_ne_three (by decide)
  have hιy : complexEmbed 2 (y : ImagQuadField 2) = 10 := by
    rw [complexEmbed_coe hsf y]
    simp [y]
  have hnorm_y : ‖complexEmbed 2 (y : ImagQuadField 2)‖ = 10 := by
    rw [hιy]
    norm_num
  have hsol := witnessCubicRed_norm_self_le_one x
  obtain ⟨hC, hG⟩ := witnessCubicRed_constC_constG
  have hy_gt : ‖complexEmbed 2 (y : ImagQuadField 2)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 2 * constC ![-1, 0, 1] (1 / 2) 1 / Real.sqrt 2) ^
          ((1 : ℝ) / (3 - 1 : ℕ))) := by
    rw [hnorm_y, hC, hG, hs2]
    norm_num only
    rw [gt_iff_lt, max_lt_iff]
    refine ⟨by norm_num, ?_⟩
    rw [← Real.sqrt_eq_rpow]
    have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv : (4 : ℝ) / Real.sqrt 2 < 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hthue := witnessCubicRed_thue_reduction hsf x
  have hy2 : coord₂ hsf y = 0 := coord₂_intCoordsEquiv_symm hsf 10 0
  have hx2 : coord₂ hsf x = 0 := hthue.2.2 hy_gt hy2
  exact ⟨hsol, hy_gt, by simp [x], by simp [y], hy2, hx2⟩

/-- Witness for `(5)` (`re_coord_eq_zero_of_norm_gt`) over `m = 2` (`s = 1`) using
`witnessCubicRed`: `x = y = (intCoordsEquiv hsf).symm (0, 10)` satisfies `‖F(ι x, ι y)‖ ≤ 1`,
`‖ι y‖ > max G ((s C) ^ (1 / 2))`, `y₁ = 0`, `x₂ ≠ 0`, `y₂ ≠ 0`, and `x₁ = 0` via
`thue_inequality_reduction`. -/
theorem witnessCubicRed_mod_two_I1 :
    let hsf : Squarefree 2 := Nat.prime_two.squarefree
    let x := (intCoordsEquiv hsf).symm (0, 10)
    let y := (intCoordsEquiv hsf).symm (0, 10)
    ‖MvPolynomial.aeval
        ![complexEmbed 2 (x : ImagQuadField 2), complexEmbed 2 (y : ImagQuadField 2)]
        witnessCubicRed‖ ≤ 1 ∧
      ‖complexEmbed 2 (y : ImagQuadField 2)‖ >
        max (constG ![-1, 0, 1] (1 / 2) 1)
          ((sParam 2 * constC ![-1, 0, 1] (1 / 2) 1) ^ ((1 : ℝ) / (3 - 1 : ℕ))) ∧
      (sParam 2 : ℤ) * coord₁ hsf y + ((sParam 2 : ℤ) - 1) * coord₂ hsf y = 0 ∧
      coord₂ hsf x ≠ 0 ∧ coord₂ hsf y ≠ 0 ∧
      (sParam 2 : ℤ) * coord₁ hsf x + ((sParam 2 : ℤ) - 1) * coord₂ hsf x = 0 := by
  intro hsf x y
  have hs2 : sParam 2 = 1 := sParam_of_mod_four_ne_three (by decide)
  have hιy : complexEmbed 2 (y : ImagQuadField 2) = 10 * (Real.sqrt 2 : ℂ) * Complex.I := by
    rw [complexEmbed_coe hsf y]
    simp [y]
  have hnorm_y : ‖complexEmbed 2 (y : ImagQuadField 2)‖ = 10 * Real.sqrt 2 := by
    rw [hιy, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsol := witnessCubicRed_norm_self_le_one x
  obtain ⟨hC, hG⟩ := witnessCubicRed_constC_constG
  have hy_gt : ‖complexEmbed 2 (y : ImagQuadField 2)‖ >
      max (constG ![-1, 0, 1] (1 / 2) 1)
        ((sParam 2 * constC ![-1, 0, 1] (1 / 2) 1) ^ ((1 : ℝ) / (3 - 1 : ℕ))) := by
    rw [hnorm_y, hC, hG, hs2]
    norm_num only
    have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [gt_iff_lt, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hthue := witnessCubicRed_thue_reduction hsf x
  have hy0 : (sParam 2 : ℤ) * coord₁ hsf y + ((sParam 2 : ℤ) - 1) * coord₂ hsf y = 0 := by
    simp [y]
  have hx0 : (sParam 2 : ℤ) * coord₁ hsf x + ((sParam 2 : ℤ) - 1) * coord₂ hsf x = 0 :=
    hthue.2.1 hy_gt hy0
  exact ⟨hsol, hy_gt, hy0, by simp [x], by simp [y], hx0⟩

/-! ### 2. Irreducible totally real cubic form `X^3 - 3 X Y^2 + Y^3` -/

/-- Concrete `ℚ`-irreducible totally real cubic binary form `F(X, Y) = X^3 - 3 X Y^2 + Y^3`. -/
noncomputable def witnessCubicIrr : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 3 - 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 3

private lemma witnessCubicIrr_isHomogeneous : witnessCubicIrr.IsHomogeneous 3 := by
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ 0
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℤ 1
  have h3 : (MvPolynomial.C (3 : ℤ) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) (3 : ℤ)
  have hmid : (3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous
      3 := by
    simpa only [map_ofNat, zero_add, one_mul, Nat.reduceAdd] using (h3.mul hx0).mul (hx1.pow 2)
  exact ((hx0.pow 3).sub hmid).add (hx1.pow 3)

private lemma witnessCubicIrr_dehomogenize :
    MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicIrr =
      Polynomial.X ^ 3 - 3 * Polynomial.X + 1 := by
  simp [witnessCubicIrr]

private lemma witnessCubicIrr_monic :
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicIrr).Monic := by
  rw [witnessCubicIrr_dehomogenize]
  have hdeg : (-3 * (Polynomial.X : Polynomial ℤ) + 1).degree <
      ((Polynomial.X : Polynomial ℤ) ^ 3).degree := by
    compute_degree!
  have hmon : ((Polynomial.X : Polynomial ℤ) ^ 3 + (-3 * Polynomial.X + 1)).Monic :=
    (Polynomial.monic_X_pow 3).add_of_left hdeg
  convert hmon using 1
  ring

private lemma witnessCubicIrr_irreducible :
    Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicIrr).map
        (Int.castRingHom ℚ)) := by
  rw [witnessCubicIrr_dehomogenize]
  set p : Polynomial ℚ :=
    (Polynomial.X ^ 3 - 3 * (Polynomial.X : Polynomial ℤ) + 1).map (Int.castRingHom ℚ)
  have hp_eq : p = Polynomial.X ^ 3 - 3 * Polynomial.X + 1 := by
    simp [p]
  have hp_deg : p.natDegree = 3 := by
    rw [hp_eq]
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide) ?_
  intro r hr
  rw [Polynomial.IsRoot.def, hp_eq] at hr
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one] at hr
  set a : ℤ := r.num
  set b : ℤ := (r.den : ℤ)
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hr_eq : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
  rw [hr_eq] at hr
  have habℚ : ((a ^ 3 - 3 * a * b ^ 2 + b ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    calc (a : ℚ) ^ 3 - 3 * (a : ℚ) * (b : ℚ) ^ 2 + (b : ℚ) ^ 3
        = (((a : ℚ) / (b : ℚ)) ^ 3 - 3 * ((a : ℚ) / (b : ℚ)) + 1) * (b : ℚ) ^ 3 := by
          field_simp
      _ = 0 * (b : ℚ) ^ 3 := by rw [hr]
      _ = 0 := zero_mul _
  have hab : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 0 := Int.cast_eq_zero.mp habℚ
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have ha2 : 2 ∣ a.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero ha)
    have hb2 : 2 ∣ r.den := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hb)
    have hgcd : 2 ∣ Nat.gcd a.natAbs r.den := Nat.dvd_gcd ha2 hb2
    rw [r.reduced] at hgcd
    omega
  · have ha' : a = 2 * (a / 2) := by omega
    have hb' : b = 2 * (b / 2) + 1 := by omega
    rw [ha', hb'] at hab
    ring_nf at hab
    omega
  · have ha' : a = 2 * (a / 2) + 1 := by omega
    have hb' : b = 2 * (b / 2) := by omega
    rw [ha', hb'] at hab
    ring_nf at hab
    omega
  · have ha' : a = 2 * (a / 2) + 1 := by omega
    have hb' : b = 2 * (b / 2) + 1 := by omega
    rw [ha', hb'] at hab
    ring_nf at hab
    omega

private lemma witnessCubicIrr_exists_roots :
    ∃ α : Fin 3 → ℝ, Function.Injective α ∧
      ∀ i, Polynomial.aeval (α i)
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicIrr) = 0 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 - 3 * x + 1
  have hg : Continuous g := by fun_prop
  have hm2 : g (-2) = -1 := by norm_num [g]
  have h0 : g 0 = 1 := by norm_num [g]
  have h1 : g 1 = -1 := by norm_num [g]
  have h2 : g 2 = 3 := by norm_num [g]
  have hivt0 : (0 : ℝ) ∈ g '' Set.Icc (-2 : ℝ) 0 := by
    refine intermediate_value_Icc (by norm_num) hg.continuousOn ?_
    rw [hm2, h0]
    exact ⟨by norm_num, by norm_num⟩
  have hivt1 : (0 : ℝ) ∈ g '' Set.Icc (0 : ℝ) 1 := by
    refine intermediate_value_Icc' (by norm_num) hg.continuousOn ?_
    rw [h0, h1]
    exact ⟨by norm_num, by norm_num⟩
  have hivt2 : (0 : ℝ) ∈ g '' Set.Icc (1 : ℝ) 2 := by
    refine intermediate_value_Icc (by norm_num) hg.continuousOn ?_
    rw [h1, h2]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨r₀, hr₀_mem, hr₀⟩ := hivt0
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := hivt1
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := hivt2
  have hr₀_lt : r₀ < 0 := by
    rcases lt_or_eq_of_le hr₀_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hr₁_gt : 0 < r₁ := by
    rcases lt_or_eq_of_le hr₁_mem.1 with hlt | rfl
    · exact hlt
    · linarith
  have hr₁_lt : r₁ < 1 := by
    rcases lt_or_eq_of_le hr₁_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hr₂_gt : 1 < r₂ := by
    rcases lt_or_eq_of_le hr₂_mem.1 with hlt | rfl
    · exact hlt
    · linarith
  refine ⟨![r₀, r₁, r₂], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i
    rw [witnessCubicIrr_dehomogenize]
    simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
    fin_cases i
    · exact hr₀
    · exact hr₁
    · exact hr₂

/-- Witness over `m = 3` (`s = 2`) for `witnessCubicIrr` (`X^3 - 3 X Y^2 + Y^3`): here
`s^2 = 4 > 3` so Remark 2's largeness threshold does not apply, while `witnessCubicIrr(X, 1)` is
`ℚ`-irreducible, `(x, y) = (1, 0)` satisfies `‖F(ι x, ι y)‖ = 1`, and `thue_inequality_reduction`
holds on `(x, y)`. -/
theorem witnessCubicIrr_thue_m3 :
    let hsf : Squarefree 3 := Nat.prime_three.squarefree
    let x : 𝓞 (ImagQuadField 3) := 1
    let y : 𝓞 (ImagQuadField 3) := 0
    Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicIrr).map
        (Int.castRingHom ℚ)) ∧
    ‖MvPolynomial.aeval
      ![complexEmbed 3 (x : ImagQuadField 3), complexEmbed 3 (y : ImagQuadField 3)]
      witnessCubicIrr‖ = 1 ∧
    ∃ α : Fin 3 → ℝ, Function.Injective α ∧
      (∀ i, Polynomial.aeval (α i)
        (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] witnessCubicIrr) = 0) ∧
      |((MvPolynomial.eval
          ![(sParam 3 : ℤ) * coord₁ hsf x + ((sParam 3 : ℤ) - 1) * coord₂ hsf x,
            (sParam 3 : ℤ) * coord₁ hsf y + ((sParam 3 : ℤ) - 1) * coord₂ hsf y]
          witnessCubicIrr : ℤ) : ℝ)| ≤ (sParam 3 : ℝ) ^ 3 * 1 ∧
      |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] witnessCubicIrr : ℤ) : ℝ)| ≤
        (sParam 3 : ℝ) ^ 3 * 1 / (Real.sqrt 3) ^ 3 ∧
      |((MvPolynomial.eval
          ![(sParam 3 : ℤ) * coord₁ hsf x + ((sParam 3 : ℤ) - 1) * coord₂ hsf x,
            (sParam 3 : ℤ) * coord₁ hsf y + ((sParam 3 : ℤ) - 1) * coord₂ hsf y]
          witnessCubicIrr : ℤ) : ℝ)| *
        |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] witnessCubicIrr : ℤ) : ℝ)| ≤
          (sParam 3 : ℝ) ^ (2 * 3) * 1 ^ 2 / ((2 : ℝ) ^ 3 * (Real.sqrt 3) ^ 3) ∧
      (‖complexEmbed 3 (y : ImagQuadField 3)‖ >
        max (constG α (1 / 2) 1)
          ((sParam 3 * constC α (1 / 2) 1 / Real.sqrt 3) ^ ((1 : ℝ) / (3 - 2 : ℕ))) →
          coord₂ hsf x * coord₁ hsf y = coord₁ hsf x * coord₂ hsf y) ∧
      (‖complexEmbed 3 (y : ImagQuadField 3)‖ >
        max (constG α (1 / 2) 1)
          ((sParam 3 * constC α (1 / 2) 1) ^ ((1 : ℝ) / (3 - 1 : ℕ))) →
          (sParam 3 : ℤ) * coord₁ hsf y + ((sParam 3 : ℤ) - 1) * coord₂ hsf y = 0 →
          (sParam 3 : ℤ) * coord₁ hsf x + ((sParam 3 : ℤ) - 1) * coord₂ hsf x = 0) ∧
      (‖complexEmbed 3 (y : ImagQuadField 3)‖ >
        max (constG α (1 / 2) 1)
          ((sParam 3 * constC α (1 / 2) 1 / Real.sqrt 3) ^ ((1 : ℝ) / (3 - 1 : ℕ))) →
          coord₂ hsf y = 0 → coord₂ hsf x = 0) := by
  intro hsf x y
  have hnorm : ‖MvPolynomial.aeval
      ![complexEmbed 3 (x : ImagQuadField 3), complexEmbed 3 (y : ImagQuadField 3)]
      witnessCubicIrr‖ = 1 := by
    simp [x, y, witnessCubicIrr]
  obtain ⟨α, hinj, hroots⟩ := witnessCubicIrr_exists_roots
  have hthue := thue_inequality_reduction (by decide : 3 ≤ 3)
    witnessCubicIrr_isHomogeneous witnessCubicIrr_monic hinj hroots
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hsf (le_of_eq hnorm)
  exact ⟨witnessCubicIrr_irreducible, hnorm, α, hinj, hroots, hthue⟩

/-- Remark 2 witness over `m = 7` (`s = 2`) for `witnessCubicIrr`: since `2^3 · 1 = 8 < (√7)^3`,
Remark 2's large-`m` reduction equivalence holds for all `(x, y) ∈ 𝓞(ℚ(i√7))²`, and `(1, 1)` is a
concrete non-degenerate solution with `‖F(ι 1, ι 1)‖ = 1`. -/
theorem witnessCubicIrr_remark2_m7 :
    let hsf : Squarefree 7 := Nat.prime_seven.squarefree
    (sParam 7 : ℝ) ^ 3 * 1 < (Real.sqrt 7) ^ 3 ∧
      (∀ x y : 𝓞 (ImagQuadField 7),
        ‖MvPolynomial.aeval
            ![complexEmbed 7 (x : ImagQuadField 7), complexEmbed 7 (y : ImagQuadField 7)]
            witnessCubicIrr‖ ≤ 1 ↔
          coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
            |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] witnessCubicIrr : ℤ) : ℝ)| ≤ 1) ∧
      ‖MvPolynomial.aeval
          ![complexEmbed 7 ((1 : 𝓞 (ImagQuadField 7)) : ImagQuadField 7),
            complexEmbed 7 ((1 : 𝓞 (ImagQuadField 7)) : ImagQuadField 7)]
          witnessCubicIrr‖ = 1 := by
  intro hsf
  have hs7 : sParam 7 = 2 := sParam_of_mod_four_eq_three (by decide)
  have hthresh : (sParam 7 : ℝ) ^ 3 * 1 < (Real.sqrt 7) ^ 3 := by
    rw [hs7]
    have h2 : (2 : ℝ) < Real.sqrt 7 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    calc ((2 : ℕ) : ℝ) ^ 3 * 1 = 8 := by norm_num
      _ < 7 * Real.sqrt 7 := by linarith
      _ = Real.sqrt 7 ^ 2 * Real.sqrt 7 := by rw [hsq]
      _ = Real.sqrt 7 ^ 3 := by ring
  obtain ⟨α, hinj, hroots⟩ := witnessCubicIrr_exists_roots
  have hiff : ∀ x y : 𝓞 (ImagQuadField 7),
      ‖MvPolynomial.aeval
          ![complexEmbed 7 (x : ImagQuadField 7), complexEmbed 7 (y : ImagQuadField 7)]
          witnessCubicIrr‖ ≤ 1 ↔
        coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
          |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] witnessCubicIrr : ℤ) : ℝ)| ≤ 1 :=
    norm_aeval_le_iff_of_large_m_of_irreducible (by decide : 2 ≤ 3)
      witnessCubicIrr_isHomogeneous witnessCubicIrr_monic hinj hroots
      witnessCubicIrr_irreducible hsf hthresh
  have hnorm1 : ‖MvPolynomial.aeval
      ![complexEmbed 7 ((1 : 𝓞 (ImagQuadField 7)) : ImagQuadField 7),
        complexEmbed 7 ((1 : 𝓞 (ImagQuadField 7)) : ImagQuadField 7)]
      witnessCubicIrr‖ = 1 := by
    simp [witnessCubicIrr]
    norm_num
  exact ⟨hthresh, hiff, hnorm1⟩

/-- Remark 2 witness over `m = 5` (`s = 1`) for `witnessCubicIrr`: since `1^3 · 1 = 1 < (√5)^3`,
Remark 2's large-`m` reduction equivalence holds for all `(x, y) ∈ 𝓞(ℚ(i√5))²`, and `(1, 1)` is a
concrete non-degenerate solution with `‖F(ι 1, ι 1)‖ = 1`. -/
theorem witnessCubicIrr_remark2_m5 :
    let hsf : Squarefree 5 := Nat.prime_five.squarefree
    (sParam 5 : ℝ) ^ 3 * 1 < (Real.sqrt 5) ^ 3 ∧
      (∀ x y : 𝓞 (ImagQuadField 5),
        ‖MvPolynomial.aeval
            ![complexEmbed 5 (x : ImagQuadField 5), complexEmbed 5 (y : ImagQuadField 5)]
            witnessCubicIrr‖ ≤ 1 ↔
          coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
            |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] witnessCubicIrr : ℤ) : ℝ)| ≤ 1) ∧
      ‖MvPolynomial.aeval
          ![complexEmbed 5 ((1 : 𝓞 (ImagQuadField 5)) : ImagQuadField 5),
            complexEmbed 5 ((1 : 𝓞 (ImagQuadField 5)) : ImagQuadField 5)]
          witnessCubicIrr‖ = 1 := by
  intro hsf
  have hs5 : sParam 5 = 1 := sParam_of_mod_four_ne_three (by decide)
  have hthresh : (sParam 5 : ℝ) ^ 3 * 1 < (Real.sqrt 5) ^ 3 := by
    rw [hs5]
    have h1 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    simpa using one_lt_pow₀ h1 (by decide : 3 ≠ 0)
  obtain ⟨α, hinj, hroots⟩ := witnessCubicIrr_exists_roots
  have hiff : ∀ x y : 𝓞 (ImagQuadField 5),
      ‖MvPolynomial.aeval
          ![complexEmbed 5 (x : ImagQuadField 5), complexEmbed 5 (y : ImagQuadField 5)]
          witnessCubicIrr‖ ≤ 1 ↔
        coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
          |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] witnessCubicIrr : ℤ) : ℝ)| ≤ 1 :=
    norm_aeval_le_iff_of_large_m_of_irreducible (by decide : 2 ≤ 3)
      witnessCubicIrr_isHomogeneous witnessCubicIrr_monic hinj hroots
      witnessCubicIrr_irreducible hsf hthresh
  have hnorm1 : ‖MvPolynomial.aeval
      ![complexEmbed 5 ((1 : 𝓞 (ImagQuadField 5)) : ImagQuadField 5),
        complexEmbed 5 ((1 : 𝓞 (ImagQuadField 5)) : ImagQuadField 5)]
      witnessCubicIrr‖ = 1 := by
    simp [witnessCubicIrr]
    norm_num
  exact ⟨hthresh, hiff, hnorm1⟩

end Papers.arxiv_2102_12883
