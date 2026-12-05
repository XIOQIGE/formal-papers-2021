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

public import Papers.arxiv_2102_12883.Defs

/-!
# Theorem 1: Improved Reduction of Totally Real Relative Thue Inequalities

Formalization of Theorem 1 (and all intermediate proof estimates) from Gaál–Jadrijević–Remete,
*Totally real Thue inequalities over imaginary quadratic fields: an improvement*
(`arXiv:2102.12883v1`), Section 1 (lines 119–248):

* **Unconditional coordinate bounds (`(2)`)**:
  `abs_eval_re_le` and `abs_eval_im_le` bounding
  `|F(s x₁ + (s - 1) x₂, s y₁ + (s - 1) y₂)| ≤ s^n K` and `|F(x₂, y₂)| ≤ s^n K / (√m)^n`.
* **Combined product bound (`(3)`)**:
  `abs_eval_re_mul_abs_eval_im_le` bounding
  `|F(s x₁ + (s - 1) x₂, s y₁ + (s - 1) y₂)| · |F(x₂, y₂)| ≤ s^(2n) K^2 / (2^n (√m)^n)`.
* **Small linear form estimate (`(8)`, `(9)`, `(10)`)**:
  `exists_index_norm_sub_root_le_and_forall_ne`, `exists_index_norm_sub_root_le`, and
  `abs_im_mul_conj_le`.
* **Large-`|y|` proportionality and vanishing criteria (`(4)`, `(5)`, `(6)`)**:
  `coord_cross_eq_of_norm_gt`, `re_coord_eq_zero_of_norm_gt`, `im_coord_eq_zero_of_norm_gt`.
* **Master theorem (`Theorem 1`)**: `thue_inequality_reduction` and embedding-invariant form
  `thue_inequality_reduction_of_ringHom`.

## Source correspondence

Corresponds to Theorem 1 (equations `(2)`–`(6)`) and its proof (equations `(7)`–`(10)`) in
`main.tex` (`arXiv:2102.12883v1`), inside `namespace Papers.«arxiv-2102.12883»`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_12883

open Polynomial NumberField Complex ComplexConjugate

section ProofHelpers

private lemma re_realCast_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp

private lemma im_realCast_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp

private lemma re_sub_real_coord {n : ℕ} {α : Fin n → ℝ} {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (x y : 𝓞 (ImagQuadField m)) (j : Fin n) :
    (complexEmbed m (x : ImagQuadField m) -
        (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).re =
      (((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℝ) /
          (sParam m : ℝ) -
        α j * ((((sParam m : ℤ) * coord₁ hsf y +
          ((sParam m : ℤ) - 1) * coord₂ hsf y : ℤ) : ℝ) / (sParam m : ℝ)) := by
  rw [Complex.sub_re, re_realCast_mul, re_complexEmbed_coe hsf x, re_complexEmbed_coe hsf y]

private lemma im_sub_real_coord {n : ℕ} {α : Fin n → ℝ} {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (x y : 𝓞 (ImagQuadField m)) (j : Fin n) :
    (complexEmbed m (x : ImagQuadField m) -
        (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).im =
      (Real.sqrt m / (sParam m : ℝ)) * ((coord₂ hsf x : ℝ) - α j * (coord₂ hsf y : ℝ)) := by
  rw [Complex.sub_im, im_realCast_mul, im_complexEmbed_coe hsf x, im_complexEmbed_coe hsf y]
  ring

private lemma prod_abs_re_eq {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (x y : 𝓞 (ImagQuadField m)) :
    ∏ j : Fin n,
        |(complexEmbed m (x : ImagQuadField m) -
          (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).re| =
      |((MvPolynomial.eval
          ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
            (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
          F : ℤ) : ℝ)| / (sParam m : ℝ) ^ n := by
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hterm : ∀ j : Fin n,
      |(complexEmbed m (x : ImagQuadField m) -
          (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).re| =
        |((((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℝ) -
          α j * (((sParam m : ℤ) * coord₁ hsf y +
            ((sParam m : ℤ) - 1) * coord₂ hsf y : ℤ) : ℝ))| / (sParam m : ℝ) := by
    intro j
    rw [re_sub_real_coord hsf x y j, mul_div_assoc', ← sub_div, abs_div, abs_of_pos hs_pos]
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  rw [eval_int_eq_prod hF hmonic hinj hroots, Finset.abs_prod]

private lemma prod_abs_im_eq {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (x y : 𝓞 (ImagQuadField m)) :
    ∏ j : Fin n,
        |(complexEmbed m (x : ImagQuadField m) -
          (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).im| =
      (Real.sqrt m) ^ n / (sParam m : ℝ) ^ n *
        |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| := by
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hterm : ∀ j : Fin n,
      |(complexEmbed m (x : ImagQuadField m) -
          (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).im| =
        (Real.sqrt m / (sParam m : ℝ)) *
          |((coord₂ hsf x : ℝ) - α j * (coord₂ hsf y : ℝ))| := by
    intro j
    rw [im_sub_real_coord hsf x y j, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hs_pos]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, div_pow]
  rw [eval_int_eq_prod hF hmonic hinj hroots, Finset.abs_prod]

private lemma prod_norm_sub_eq {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (x y : ℂ) :
    ∏ j : Fin n, ‖x - (α j : ℂ) * y‖ = ‖MvPolynomial.aeval ![x, y] F‖ := by
  rw [aeval_complex_eq_prod hF hmonic hinj hroots, norm_prod]

private lemma lt_pow_of_rpow_one_div_lt {a b : ℝ} {k : ℕ} (hk : 0 < k) (ha : 0 ≤ a)
    (h : a ^ ((1 : ℝ) / k) < b) : a < b ^ k := by
  have hpow_nonneg : 0 ≤ a ^ ((1 : ℝ) / k) := Real.rpow_nonneg ha _
  have hlt := pow_lt_pow_left₀ h hpow_nonneg hk.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hleft : (a ^ ((1 : ℝ) / k)) ^ k = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_cancel hk_ne, Real.rpow_one]
  rwa [hleft] at hlt

private lemma int_eq_zero_of_abs_cast_lt_one {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at h
  have h1 : z.natAbs < 1 := by exact_mod_cast h
  omega

private lemma im_mul_conj_complexEmbed {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (x y : 𝓞 (ImagQuadField m)) :
    (complexEmbed m (x : ImagQuadField m) * conj (complexEmbed m (y : ImagQuadField m))).im =
      (Real.sqrt m / (sParam m : ℝ)) *
        ((coord₂ hsf x * coord₁ hsf y - coord₁ hsf x * coord₂ hsf y : ℤ) : ℝ) := by
  have hs_ne : (sParam m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (sParam_ne_zero m)
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im,
    re_complexEmbed_coe hsf x, im_complexEmbed_coe hsf x,
    re_complexEmbed_coe hsf y, im_complexEmbed_coe hsf y]
  push_cast
  field_simp
  ring

end ProofHelpers

/-! ### Part 1: Unconditional coordinate bounds (`(2)` and `(3)`) -/

section UnconditionalBounds

/-- First inequality of Theorem 1 (`(2)`):
`|F(s x₁ + (s - 1) x₂, s y₁ + (s - 1) y₂)| ≤ s^n K`. -/
theorem abs_eval_re_le {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    |((MvPolynomial.eval
        ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
          (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
        F : ℤ) : ℝ)| ≤ (sParam m : ℝ) ^ n * K := by
  have hs_pos : (0 : ℝ) < (sParam m : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (sParam_pos m)) n
  have hprod : ∏ j : Fin n,
        |(complexEmbed m (x : ImagQuadField m) -
          (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).re| ≤ K := by
    calc ∏ j : Fin n,
          |(complexEmbed m (x : ImagQuadField m) -
            (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).re|
        ≤ ∏ j : Fin n,
            ‖complexEmbed m (x : ImagQuadField m) -
              (α j : ℂ) * complexEmbed m (y : ImagQuadField m)‖ := by
          gcongr with j
          exact Complex.abs_re_le_norm _
      _ = ‖MvPolynomial.aeval
            ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ :=
          prod_norm_sub_eq hF hmonic hinj hroots _ _
      _ ≤ K := hsol
  rw [prod_abs_re_eq hF hmonic hinj hroots hsf x y, div_le_iff₀ hs_pos] at hprod
  linarith

/-- Second inequality of Theorem 1 (`(2)`):
`|F(x₂, y₂)| ≤ s^n K / (√m)^n`. -/
theorem abs_eval_im_le {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| ≤
      (sParam m : ℝ) ^ n * K / (Real.sqrt m) ^ n := by
  have hs_pos : (0 : ℝ) < (sParam m : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (sParam_pos m)) n
  have hm_pos : (0 : ℝ) < (Real.sqrt m) ^ n :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))) n
  have hprod : ∏ j : Fin n,
        |(complexEmbed m (x : ImagQuadField m) -
          (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).im| ≤ K := by
    calc ∏ j : Fin n,
          |(complexEmbed m (x : ImagQuadField m) -
            (α j : ℂ) * complexEmbed m (y : ImagQuadField m)).im|
        ≤ ∏ j : Fin n,
            ‖complexEmbed m (x : ImagQuadField m) -
              (α j : ℂ) * complexEmbed m (y : ImagQuadField m)‖ := by
          gcongr with j
          exact Complex.abs_im_le_norm _
      _ = ‖MvPolynomial.aeval
            ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ :=
          prod_norm_sub_eq hF hmonic hinj hroots _ _
      _ ≤ K := hsol
  rw [prod_abs_im_eq hF hmonic hinj hroots hsf x y] at hprod
  rw [le_div_iff₀ hm_pos]
  calc |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| * (Real.sqrt m) ^ n
      = ((Real.sqrt m) ^ n / (sParam m : ℝ) ^ n *
          |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)|) *
          (sParam m : ℝ) ^ n := by field_simp
    _ ≤ K * (sParam m : ℝ) ^ n := mul_le_mul_of_nonneg_right hprod hs_pos.le
    _ = (sParam m : ℝ) ^ n * K := mul_comm _ _

/-- Product inequality of Theorem 1 (`(3)`):
`|F(s x₁ + (s - 1) x₂, s y₁ + (s - 1) y₂)| · |F(x₂, y₂)| ≤ s^(2n) K^2 / (2^n (√m)^n)`. -/
theorem abs_eval_re_mul_abs_eval_im_le {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    |((MvPolynomial.eval
        ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
          (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
        F : ℤ) : ℝ)| *
      |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| ≤
        (sParam m : ℝ) ^ (2 * n) * K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n) := by
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hm_pos : (0 : ℝ) < (Real.sqrt m) ^ n :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))) n
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set xℂ := complexEmbed m (x : ImagQuadField m)
  set yℂ := complexEmbed m (y : ImagQuadField m)
  set β : Fin n → ℂ := fun j ↦ xℂ - (α j : ℂ) * yℂ
  have hprod_le : (∏ j : Fin n, |(β j).re|) * (∏ j : Fin n, |(β j).im|) ≤ K ^ 2 / (2 : ℝ) ^ n := by
    have hterm : ∀ j : Fin n, |(β j).re| * |(β j).im| ≤ ‖β j‖ ^ 2 / 2 := by
      intro j
      have hsq : ‖β j‖ ^ 2 = (β j).re ^ 2 + (β j).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      nlinarith [sq_nonneg (|(β j).re| - |(β j).im|), sq_abs (β j).re, sq_abs (β j).im]
    calc (∏ j : Fin n, |(β j).re|) * (∏ j : Fin n, |(β j).im|)
        = ∏ j : Fin n, (|(β j).re| * |(β j).im|) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ j : Fin n, (‖β j‖ ^ 2 / 2) := by
          gcongr with j
          exact hterm j
      _ = (∏ j : Fin n, ‖β j‖) ^ 2 / (2 : ℝ) ^ n := by
          simp_rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_fin]
      _ ≤ K ^ 2 / (2 : ℝ) ^ n := by
          gcongr
          rw [prod_norm_sub_eq hF hmonic hinj hroots]
          exact hsol
  rw [prod_abs_re_eq hF hmonic hinj hroots hsf x y,
    prod_abs_im_eq hF hmonic hinj hroots hsf x y] at hprod_le
  rw [le_div_iff₀ (mul_pos h2_pos hm_pos)]
  have hs2n : (sParam m : ℝ) ^ (2 * n) = (sParam m : ℝ) ^ n * (sParam m : ℝ) ^ n := by
    rw [two_mul, pow_add]
  have hs_pow_pos : (0 : ℝ) < (sParam m : ℝ) ^ (2 * n) := pow_pos hs_pos (2 * n)
  calc |((MvPolynomial.eval
          ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
            (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
          F : ℤ) : ℝ)| *
        |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| *
        ((2 : ℝ) ^ n * (Real.sqrt m) ^ n)
      = ((|((MvPolynomial.eval
          ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
            (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
          F : ℤ) : ℝ)| / (sParam m : ℝ) ^ n) *
        ((Real.sqrt m) ^ n / (sParam m : ℝ) ^ n *
          |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)|)) *
        ((2 : ℝ) ^ n * (sParam m : ℝ) ^ (2 * n)) := by
          rw [hs2n]
          field_simp
    _ ≤ (K ^ 2 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (sParam m : ℝ) ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right hprod_le (mul_pos h2_pos hs_pow_pos).le
    _ = (sParam m : ℝ) ^ (2 * n) * K ^ 2 := by
          field_simp

end UnconditionalBounds

/-! ### Part 2: Small linear form estimate and large-`|y|` criteria -/

section LargeYBounds

/-- Detailed small linear form estimate (`(8)`, `(9)`, `(10)`):
for `2 ≤ n` and `‖y‖ ≥ G`, some index `i₀ : Fin n` simultaneously satisfies the lower bounds
`(1 - ε) * |α j - α i₀| * ‖y‖ ≤ ‖x - α j · y‖` for all `j ≠ i₀` and the upper bound
`‖x - α i₀ · y‖ ≤ C / ‖y‖^(n - 1)`. -/
theorem exists_index_norm_sub_root_le_and_forall_ne {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K) {x y : ℂ}
    (hsol : ‖MvPolynomial.aeval ![x, y] F‖ ≤ K) (hyG : constG α ε K ≤ ‖y‖) :
    ∃ i₀ : Fin n,
      (∀ j : Fin n, j ≠ i₀ → (1 - ε) * |α j - α i₀| * ‖y‖ ≤ ‖x - (α j : ℂ) * y‖) ∧
        ‖x - (α i₀ : ℂ) * y‖ ≤ constC α ε K / ‖y‖ ^ (n - 1) := by
  have hn_pos : 0 < n := by omega
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let β : Fin n → ℂ := fun j ↦ x - (α j : ℂ) * y
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun j ↦ ‖β j‖) hfin_ne
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (constG_pos hn hinj hε0 hK) hyG
  have hi₀_pow : ‖β i₀‖ ^ n ≤ K := by
    calc ‖β i₀‖ ^ n = ∏ _j : Fin n, ‖β i₀‖ := by simp
      _ ≤ ∏ j : Fin n, ‖β j‖ := by
          gcongr with j
          exact hi₀_min j (Finset.mem_univ j)
      _ = ‖MvPolynomial.aeval ![x, y] F‖ := prod_norm_sub_eq hF hmonic hinj hroots x y
      _ ≤ K := hsol
  have hi₀_le_Kn : ‖β i₀‖ ≤ K ^ ((1 : ℝ) / n) := by
    refine le_of_pow_le_pow_left₀ hn_pos.ne' (Real.rpow_nonneg hK.le _) ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hpow : (K ^ ((1 : ℝ) / n)) ^ n = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le, one_div_mul_cancel hn_ne, Real.rpow_one]
    rwa [hpow]
  have hbj : ∀ j : Fin n, j ≠ i₀ → (1 - ε) * |α j - α i₀| * ‖y‖ ≤ ‖β j‖ := by
    intro j hij
    have hdiff : ‖β j - β i₀‖ = |α j - α i₀| * ‖y‖ := by
      have hsub : β j - β i₀ = ((α i₀ - α j : ℝ) : ℂ) * y := by
        simp only [β]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have htri : |α j - α i₀| * ‖y‖ - ‖β i₀‖ ≤ ‖β j‖ := by
      have hle := norm_sub_le (β j) (β i₀)
      linarith
    have hA_pos : 0 < rootMinSep α := rootMinSep_pos hn hinj
    have hG_mul : K ^ ((1 : ℝ) / n) ≤ ε * rootMinSep α * ‖y‖ := by
      rw [constG_def, div_le_iff₀ (mul_pos hε0 hA_pos)] at hyG
      linarith
    have hA_le : rootMinSep α ≤ |α j - α i₀| := rootMinSep_le α hij
    have hK_le : K ^ ((1 : ℝ) / n) ≤ ε * |α j - α i₀| * ‖y‖ := by
      calc K ^ ((1 : ℝ) / n) ≤ ε * rootMinSep α * ‖y‖ := hG_mul
        _ ≤ ε * |α j - α i₀| * ‖y‖ := by gcongr
    linarith
  refine ⟨i₀, hbj, ?_⟩
  have hprod_erase : (1 - ε) ^ (n - 1) * rootMinProdSep α * ‖y‖ ^ (n - 1) ≤
      ∏ j ∈ Finset.univ.erase i₀, ‖β j‖ := by
    have hcard : (Finset.univ.erase i₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have h1 : ∏ j ∈ Finset.univ.erase i₀, ((1 - ε) * |α j - α i₀| * ‖y‖) ≤
        ∏ j ∈ Finset.univ.erase i₀, ‖β j‖ := by
      gcongr with j hj
      exact hbj j (Finset.mem_erase.mp hj).1
    have hsplit : ∏ j ∈ Finset.univ.erase i₀, ((1 - ε) * |α j - α i₀| * ‖y‖) =
        (1 - ε) ^ (n - 1) * (∏ j ∈ Finset.univ.erase i₀, |α j - α i₀|) * ‖y‖ ^ (n - 1) := by
      simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hsplit] at h1
    have hB_le : rootMinProdSep α ≤ ∏ j ∈ Finset.univ.erase i₀, |α j - α i₀| :=
      rootMinProdSep_le α i₀
    calc (1 - ε) ^ (n - 1) * rootMinProdSep α * ‖y‖ ^ (n - 1)
        ≤ (1 - ε) ^ (n - 1) * (∏ j ∈ Finset.univ.erase i₀, |α j - α i₀|) * ‖y‖ ^ (n - 1) := by
          gcongr
      _ ≤ ∏ j ∈ Finset.univ.erase i₀, ‖β j‖ := h1
  have hB_pos : 0 < rootMinProdSep α := rootMinProdSep_pos (by omega) hinj
  have hD_pos : 0 < (1 - ε) ^ (n - 1) * rootMinProdSep α * ‖y‖ ^ (n - 1) :=
    mul_pos (mul_pos (pow_pos (sub_pos.mpr hε1) _) hB_pos) (pow_pos hy_pos _)
  have hmul_le : ‖β i₀‖ * ((1 - ε) ^ (n - 1) * rootMinProdSep α * ‖y‖ ^ (n - 1)) ≤ K := by
    calc ‖β i₀‖ * ((1 - ε) ^ (n - 1) * rootMinProdSep α * ‖y‖ ^ (n - 1))
        ≤ ‖β i₀‖ * ∏ j ∈ Finset.univ.erase i₀, ‖β j‖ :=
          mul_le_mul_of_nonneg_left hprod_erase (norm_nonneg _)
      _ = ∏ j : Fin n, ‖β j‖ :=
          Finset.mul_prod_erase Finset.univ (fun j ↦ ‖β j‖) (Finset.mem_univ _)
      _ = ‖MvPolynomial.aeval ![x, y] F‖ := prod_norm_sub_eq hF hmonic hinj hroots x y
      _ ≤ K := hsol
  rw [constC_def, div_div]
  exact (le_div_iff₀ hD_pos).mpr hmul_le

/-- Key small linear form estimate (`(8)`, `(9)`, `(10)`):
for `2 ≤ n` and `‖ι y‖ ≥ G`, some index `i₀ : Fin n` satisfies
`‖ι x - α i₀ · ι y‖ ≤ C / ‖ι y‖^(n - 1)`. -/
theorem exists_index_norm_sub_root_le {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K) {x y : ℂ}
    (hsol : ‖MvPolynomial.aeval ![x, y] F‖ ≤ K) (hyG : constG α ε K ≤ ‖y‖) :
    ∃ i₀ : Fin n, ‖x - (α i₀ : ℂ) * y‖ ≤ constC α ε K / ‖y‖ ^ (n - 1) := by
  obtain ⟨i₀, -, hi₀⟩ :=
    exists_index_norm_sub_root_le_and_forall_ne hn hF hmonic hinj hroots hε0 hε1 hK hsol hyG
  exact ⟨i₀, hi₀⟩

/-- Imaginary part bound `|Im(x * conj y)| ≤ C / |y|^(n - 2)` for `2 ≤ n` and `‖y‖ ≥ G`. -/
theorem abs_im_mul_conj_le {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K) {x y : ℂ}
    (hsol : ‖MvPolynomial.aeval ![x, y] F‖ ≤ K) (hyG : constG α ε K ≤ ‖y‖) :
    |(x * conj y).im| ≤ constC α ε K / ‖y‖ ^ (n - 2) := by
  obtain ⟨i₀, hi₀⟩ := exists_index_norm_sub_root_le hn hF hmonic hinj hroots hε0 hε1 hK hsol hyG
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (constG_pos hn hinj hε0 hK) hyG
  have him_eq : (x * conj y).im = -((α i₀ : ℂ) * (‖y‖ ^ 2 : ℝ) - x * conj y).im := by
    have hreal : ((α i₀ : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_im]
    rw [Complex.sub_im, hreal, zero_sub, neg_neg]
  have hprod_eq : (α i₀ : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) - x * conj y =
      -(x - (α i₀ : ℂ) * y) * conj y := by
    have hconj : ((‖y‖ ^ 2 : ℝ) : ℂ) = y * conj y := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [hconj]
    ring
  calc |(x * conj y).im|
      = |((α i₀ : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) - x * conj y).im| := by rw [him_eq, abs_neg]
    _ ≤ ‖(α i₀ : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) - x * conj y‖ := Complex.abs_im_le_norm _
    _ = ‖x - (α i₀ : ℂ) * y‖ * ‖y‖ := by
        rw [hprod_eq, norm_mul, norm_neg, Complex.norm_conj]
    _ ≤ (constC α ε K / ‖y‖ ^ (n - 1)) * ‖y‖ :=
        mul_le_mul_of_nonneg_right hi₀ (norm_nonneg _)
    _ = constC α ε K / ‖y‖ ^ (n - 2) := by
        have hsub : n - 1 = (n - 2) + 1 := by omega
        rw [hsub, pow_succ]
        field_simp [hy_pos.ne']

/-- Third conclusion of Theorem 1 (`(4)`):
if `3 ≤ n` and `‖ι y‖ > max G ((s C / √m) ^ (1 / (n - 2)))`, then `x₂ y₁ = x₁ y₂`. -/
theorem coord_cross_eq_of_norm_gt {n : ℕ} (hn : 3 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K)
    (hy : ‖complexEmbed m (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 2 : ℕ)))) :
    coord₂ hsf x * coord₁ hsf y = coord₁ hsf x * coord₂ hsf y := by
  have hyG : constG α ε K ≤ ‖complexEmbed m (y : ImagQuadField m)‖ :=
    (le_max_left _ _).trans hy.le
  have hyC : (sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 2 : ℕ)) <
      ‖complexEmbed m (y : ImagQuadField m)‖ :=
    lt_of_le_of_lt (le_max_right _ _) hy
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hC_nonneg : 0 ≤ constC α ε K := constC_nonneg (by omega) hinj hε1 hK.le
  have hpow_lt : sParam m * constC α ε K / Real.sqrt m <
      ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 2) :=
    lt_pow_of_rpow_one_div_lt (by omega) (div_nonneg (mul_nonneg hs_pos.le hC_nonneg) hm_pos.le) hyC
  have hy_pos : 0 < ‖complexEmbed m (y : ImagQuadField m)‖ :=
    lt_of_lt_of_le (constG_pos (by omega) hinj hε0 hK) hyG
  have hy_pow_pos : 0 < ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 2) :=
    pow_pos hy_pos _
  have hC_lt : constC α ε K / ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 2) <
      Real.sqrt m / (sParam m : ℝ) := by
    rw [div_lt_div_iff₀ hy_pow_pos hs_pos]
    have hmul := (div_lt_iff₀ hm_pos).mp hpow_lt
    linarith
  have him_le := abs_im_mul_conj_le (by omega) hF hmonic hinj hroots hε0 hε1 hK hsol hyG
  rw [im_mul_conj_complexEmbed hsf x y, abs_mul, abs_of_pos (div_pos hm_pos hs_pos)] at him_le
  have hlt : (Real.sqrt m / (sParam m : ℝ)) *
      |((coord₂ hsf x * coord₁ hsf y - coord₁ hsf x * coord₂ hsf y : ℤ) : ℝ)| <
      Real.sqrt m / (sParam m : ℝ) :=
    lt_of_le_of_lt him_le hC_lt
  have habs_lt : |((coord₂ hsf x * coord₁ hsf y - coord₁ hsf x * coord₂ hsf y : ℤ) : ℝ)| < 1 := by
    nlinarith [div_pos hm_pos hs_pos]
  have hzero := int_eq_zero_of_abs_cast_lt_one habs_lt
  omega

/-- Fourth conclusion of Theorem 1 (`(5)`):
if `2 ≤ n`, `‖ι y‖ > max G ((s C) ^ (1 / (n - 1)))`, and `s y₁ + (s - 1) y₂ = 0`, then
`s x₁ + (s - 1) x₂ = 0`. -/
theorem re_coord_eq_zero_of_norm_gt {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K)
    (hy : ‖complexEmbed m (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K) ^ ((1 : ℝ) / (n - 1 : ℕ))))
    (hy0 : (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y = 0) :
    (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = 0 := by
  have hyG : constG α ε K ≤ ‖complexEmbed m (y : ImagQuadField m)‖ :=
    (le_max_left _ _).trans hy.le
  have hyC : (sParam m * constC α ε K) ^ ((1 : ℝ) / (n - 1 : ℕ)) <
      ‖complexEmbed m (y : ImagQuadField m)‖ :=
    lt_of_le_of_lt (le_max_right _ _) hy
  obtain ⟨i₀, hi₀⟩ := exists_index_norm_sub_root_le hn hF hmonic hinj hroots hε0 hε1 hK hsol hyG
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hC_nonneg : 0 ≤ constC α ε K := constC_nonneg (by omega) hinj hε1 hK.le
  have hpow_lt : sParam m * constC α ε K < ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) :=
    lt_pow_of_rpow_one_div_lt (by omega) (mul_nonneg hs_pos.le hC_nonneg) hyC
  have hy_pos : 0 < ‖complexEmbed m (y : ImagQuadField m)‖ :=
    lt_of_lt_of_le (constG_pos hn hinj hε0 hK) hyG
  have hre_le : |(complexEmbed m (x : ImagQuadField m) -
      (α i₀ : ℂ) * complexEmbed m (y : ImagQuadField m)).re| ≤
      constC α ε K / ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) :=
    (Complex.abs_re_le_norm _).trans hi₀
  have hre_eq : |(complexEmbed m (x : ImagQuadField m) -
      (α i₀ : ℂ) * complexEmbed m (y : ImagQuadField m)).re| =
      |(((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℝ)| /
        (sParam m : ℝ) := by
    rw [re_sub_real_coord hsf x y i₀]
    have hy0R : (((sParam m : ℤ) * coord₁ hsf y +
        ((sParam m : ℤ) - 1) * coord₂ hsf y : ℤ) : ℝ) = 0 := by exact_mod_cast hy0
    rw [hy0R, zero_div, mul_zero, sub_zero, abs_div, abs_of_pos hs_pos]
  rw [hre_eq, div_le_iff₀ hs_pos] at hre_le
  have habs_lt :
      |(((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℝ)| < 1 := by
    calc |(((sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x : ℤ) : ℝ)|
        ≤ constC α ε K / ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) * sParam m := hre_le
      _ = (sParam m * constC α ε K) / ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) := by ring
      _ < 1 := (div_lt_one (pow_pos hy_pos _)).mpr hpow_lt
  exact int_eq_zero_of_abs_cast_lt_one habs_lt

/-- Fifth conclusion of Theorem 1 (`(6)`):
if `2 ≤ n`, `‖ι y‖ > max G ((s C / √m) ^ (1 / (n - 1)))`, and `y₂ = 0`, then `x₂ = 0`. -/
theorem im_coord_eq_zero_of_norm_gt {n : ℕ} (hn : 2 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K)
    (hy : ‖complexEmbed m (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 1 : ℕ))))
    (hy2 : coord₂ hsf y = 0) :
    coord₂ hsf x = 0 := by
  have hyG : constG α ε K ≤ ‖complexEmbed m (y : ImagQuadField m)‖ :=
    (le_max_left _ _).trans hy.le
  have hyC : (sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 1 : ℕ)) <
      ‖complexEmbed m (y : ImagQuadField m)‖ :=
    lt_of_le_of_lt (le_max_right _ _) hy
  obtain ⟨i₀, hi₀⟩ := exists_index_norm_sub_root_le hn hF hmonic hinj hroots hε0 hε1 hK hsol hyG
  have hs_pos : (0 : ℝ) < sParam m := Nat.cast_pos.mpr (sParam_pos m)
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hC_nonneg : 0 ≤ constC α ε K := constC_nonneg (by omega) hinj hε1 hK.le
  have hpow_lt : sParam m * constC α ε K / Real.sqrt m <
      ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) :=
    lt_pow_of_rpow_one_div_lt (by omega) (div_nonneg (mul_nonneg hs_pos.le hC_nonneg) hm_pos.le) hyC
  have hy_pos : 0 < ‖complexEmbed m (y : ImagQuadField m)‖ :=
    lt_of_lt_of_le (constG_pos hn hinj hε0 hK) hyG
  have him_le : |(complexEmbed m (x : ImagQuadField m) -
      (α i₀ : ℂ) * complexEmbed m (y : ImagQuadField m)).im| ≤
      constC α ε K / ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) :=
    (Complex.abs_im_le_norm _).trans hi₀
  have him_eq : |(complexEmbed m (x : ImagQuadField m) -
      (α i₀ : ℂ) * complexEmbed m (y : ImagQuadField m)).im| =
      (Real.sqrt m / (sParam m : ℝ)) * |(coord₂ hsf x : ℝ)| := by
    rw [im_sub_real_coord hsf x y i₀, hy2]
    simp [abs_mul, abs_div, abs_of_pos hm_pos, abs_of_pos hs_pos]
  rw [him_eq] at him_le
  have hC_lt : constC α ε K / ‖complexEmbed m (y : ImagQuadField m)‖ ^ (n - 1) <
      Real.sqrt m / (sParam m : ℝ) := by
    rw [div_lt_div_iff₀ (pow_pos hy_pos _) hs_pos]
    have hmul := (div_lt_iff₀ hm_pos).mp hpow_lt
    linarith
  have hlt : (Real.sqrt m / (sParam m : ℝ)) * |(coord₂ hsf x : ℝ)| <
      Real.sqrt m / (sParam m : ℝ) :=
    lt_of_le_of_lt him_le hC_lt
  have habs_lt : |(coord₂ hsf x : ℝ)| < 1 := by
    nlinarith [div_pos hm_pos hs_pos]
  exact int_eq_zero_of_abs_cast_lt_one habs_lt

end LargeYBounds

/-! ### Part 3: Master Theorem (`Theorem 1`) -/

section MainTheorem

/-- **Theorem 1** of Gaál–Jadrijević–Remete (`arXiv:2102.12883v1`):
for a binary form `F` of degree `n ≥ 3` whose dehomogenization `F(X, 1)` is monic with distinct
real roots `α₁, ..., αₙ`, parameters `0 < ε < 1` and `1 ≤ K`, squarefree `m ≥ 1`, and any
solution `(x, y) ∈ 𝓞(ℚ(i√m))²` of `|F(x, y)| ≤ K`, all five reduction inequalities (`(2)`–`(6)`)
hold simultaneously. -/
theorem thue_inequality_reduction {n : ℕ} (hn : 3 ≤ n) {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    |((MvPolynomial.eval
        ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
          (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
        F : ℤ) : ℝ)| ≤ (sParam m : ℝ) ^ n * K ∧
    |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| ≤
      (sParam m : ℝ) ^ n * K / (Real.sqrt m) ^ n ∧
    |((MvPolynomial.eval
        ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
          (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
        F : ℤ) : ℝ)| *
      |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| ≤
        (sParam m : ℝ) ^ (2 * n) * K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n) ∧
    (‖complexEmbed m (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 2 : ℕ))) →
        coord₂ hsf x * coord₁ hsf y = coord₁ hsf x * coord₂ hsf y) ∧
    (‖complexEmbed m (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K) ^ ((1 : ℝ) / (n - 1 : ℕ))) →
        (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y = 0 →
        (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = 0) ∧
    (‖complexEmbed m (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 1 : ℕ))) →
        coord₂ hsf y = 0 → coord₂ hsf x = 0) := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  exact ⟨abs_eval_re_le hF hmonic hinj hroots hsf hsol,
    abs_eval_im_le hF hmonic hinj hroots hsf hsol,
    abs_eval_re_mul_abs_eval_im_le hF hmonic hinj hroots hsf hsol,
    fun hy ↦ coord_cross_eq_of_norm_gt hn hF hmonic hinj hroots hε0 hε1 hK_pos hsf hsol hy,
    fun hy hy0 ↦ re_coord_eq_zero_of_norm_gt (by omega) hF hmonic hinj hroots hε0 hε1 hK_pos
      hsf hsol hy hy0,
    fun hy hy2 ↦ im_coord_eq_zero_of_norm_gt (by omega) hF hmonic hinj hroots hε0 hε1 hK_pos
      hsf hsol hy hy2⟩

/-- **Theorem 1** stated for an arbitrary complex embedding
`φ : ImagQuadField m →+* ℂ` (reflecting the conjugate-embedding invariance noted at the start of
Section 1). -/
theorem thue_inequality_reduction_of_ringHom {n : ℕ} (hn : 3 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K)
    {m : ℕ} [NeZero m] (hsf : Squarefree m) (φ : ImagQuadField m →+* ℂ)
    {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![φ (x : ImagQuadField m), φ (y : ImagQuadField m)] F‖ ≤ K) :
    |((MvPolynomial.eval
        ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
          (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
        F : ℤ) : ℝ)| ≤ (sParam m : ℝ) ^ n * K ∧
    |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| ≤
      (sParam m : ℝ) ^ n * K / (Real.sqrt m) ^ n ∧
    |((MvPolynomial.eval
        ![(sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x,
          (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y]
        F : ℤ) : ℝ)| *
      |((MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F : ℤ) : ℝ)| ≤
        (sParam m : ℝ) ^ (2 * n) * K ^ 2 / ((2 : ℝ) ^ n * (Real.sqrt m) ^ n) ∧
    (‖φ (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 2 : ℕ))) →
        coord₂ hsf x * coord₁ hsf y = coord₁ hsf x * coord₂ hsf y) ∧
    (‖φ (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K) ^ ((1 : ℝ) / (n - 1 : ℕ))) →
        (sParam m : ℤ) * coord₁ hsf y + ((sParam m : ℤ) - 1) * coord₂ hsf y = 0 →
        (sParam m : ℤ) * coord₁ hsf x + ((sParam m : ℤ) - 1) * coord₂ hsf x = 0) ∧
    (‖φ (y : ImagQuadField m)‖ >
      max (constG α ε K) ((sParam m * constC α ε K / Real.sqrt m) ^ ((1 : ℝ) / (n - 1 : ℕ))) →
        coord₂ hsf y = 0 → coord₂ hsf x = 0) := by
  rw [norm_aeval_ringHom_eq] at hsol
  rw [norm_ringHom_eq]
  exact thue_inequality_reduction hn hF hmonic hinj hroots hε0 hε1 hK hsf hsol

end MainTheorem

end Papers.arxiv_2102_12883
