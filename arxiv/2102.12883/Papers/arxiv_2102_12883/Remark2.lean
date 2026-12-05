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

public import Papers.arxiv_2102_12883.Theorem1
public import Papers.arxiv_2102_12883.IrreducibleForm

/-!
# Remark 2: Reduction to Rational Integers for Sufficiently Large `m`

Formalization of Remark 2 (lines 289–292) from Gaál–Jadrijević–Remete,
*Totally real Thue inequalities over imaginary quadratic fields: an improvement*
(`arXiv:2102.12883v1`):

* `threshold_lt_sqrt_pow_iff`: equivalence between `(sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n`
  and `(sParam m : ℝ) ^ 2 * K ^ ((2 : ℝ) / n) < (m : ℝ)`.
* `eval_im_eq_zero_of_large_m`: for `(sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n`, every solution
  `(x, y)` of `(1)` satisfies `F(x₂, y₂) = 0`.
* `eq_intCast_of_large_m_of_irreducible`: when `2 ≤ n` and `F(X, 1)` is `ℚ`-irreducible, every
  solution `(x, y)` satisfies `x₂ = 0`, `y₂ = 0`, `x = x₁`, and `y = y₁` in `𝓞(ℚ(i√m))`.
* `norm_aeval_le_iff_of_large_m_of_irreducible`,
  `norm_aeval_le_iff_of_sq_mul_rpow_lt_of_irreducible`, and
  `norm_aeval_le_iff_of_large_m_of_form_irreducible`: full bidirectional reductions of the
  relative Thue inequality `|F(x, y)| ≤ K` over `𝓞(ℚ(i√m))` to the rational integer Thue
  inequality `|F(x₁, y₁)| ≤ K` with `x₂ = y₂ = 0`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to Remark 2 (lines 289–292) of `main.tex`
(`arXiv:2102.12883v1`), inside `namespace Papers.«arxiv-2102.12883»`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_12883

open Polynomial NumberField Complex

section Helpers

private lemma int_eq_zero_of_abs_cast_lt_one {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at h
  have h1 : z.natAbs < 1 := by exact_mod_cast h
  omega

private lemma norm_aeval_eq_abs_eval_coord₁ {F : MvPolynomial (Fin 2) ℤ} {m : ℕ} [NeZero m]
    (hsf : Squarefree m) {x y : 𝓞 (ImagQuadField m)}
    (hx2 : coord₂ hsf x = 0) (hy2 : coord₂ hsf y = 0) :
    ‖MvPolynomial.aeval
        ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ =
      |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] F : ℤ) : ℝ)| := by
  have hx_int : (x : ImagQuadField m) = (coord₁ hsf x : ImagQuadField m) := by
    have h := congrArg (algebraMap (𝓞 (ImagQuadField m)) (ImagQuadField m))
      (eq_intCast_of_coord₂_eq_zero hsf hx2)
    simpa [RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 (ImagQuadField m)) (ImagQuadField m)] using h
  have hy_int : (y : ImagQuadField m) = (coord₁ hsf y : ImagQuadField m) := by
    have h := congrArg (algebraMap (𝓞 (ImagQuadField m)) (ImagQuadField m))
      (eq_intCast_of_coord₂_eq_zero hsf hy2)
    simpa [RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 (ImagQuadField m)) (ImagQuadField m)] using h
  rw [hx_int, hy_int, complexEmbed_intCast, complexEmbed_intCast]
  have heval : MvPolynomial.aeval ![(coord₁ hsf x : ℂ), (coord₁ hsf y : ℂ)] F =
      ((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] F : ℤ) : ℂ) := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def]
    change MvPolynomial.eval₂ (algebraMap ℤ ℂ) _ F =
      Int.castRingHom ℂ (MvPolynomial.eval₂ (RingHom.id ℤ) ![coord₁ hsf x, coord₁ hsf y] F)
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Int.castRingHom ℂ).comp (RingHom.id ℤ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hcomp]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [heval, Complex.norm_intCast]

end Helpers

section Remark2

/-- Equivalent reformulation of the largeness condition `s^n K < (√m)^n` from Remark 2 as
`s^2 K^(2/n) < m`. -/
theorem threshold_lt_sqrt_pow_iff {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : 0 ≤ K) (m : ℕ) :
    (sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n ↔
      (sParam m : ℝ) ^ 2 * K ^ ((2 : ℝ) / n) < (m : ℝ) := by
  have hs_nonneg : (0 : ℝ) ≤ sParam m := Nat.cast_nonneg (sParam m)
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha_nonneg : 0 ≤ (sParam m : ℝ) ^ n * K := mul_nonneg (pow_nonneg hs_nonneg n) hK
  have hb_nonneg : 0 ≤ (Real.sqrt m) ^ n := pow_nonneg (Real.sqrt_nonneg m) n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_pos : (0 : ℝ) < (2 : ℝ) / n := div_pos zero_lt_two hn_pos
  have hexp_mul : (n : ℝ) * ((2 : ℝ) / n) = 2 := mul_div_cancel₀ _ hn_pos.ne'
  rw [← Real.rpow_lt_rpow_iff ha_nonneg hb_nonneg hexp_pos,
    Real.mul_rpow (pow_nonneg hs_nonneg n) hK]
  have hleft : ((sParam m : ℝ) ^ n) ^ ((2 : ℝ) / n) = (sParam m : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_nonneg, hexp_mul, Real.rpow_two]
  have hright : ((Real.sqrt m) ^ n) ^ ((2 : ℝ) / n) = (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg m), hexp_mul, Real.rpow_two,
      Real.sq_sqrt hm_nonneg]
  rw [hleft, hright]

/-- First part of Remark 2: if `s^n K < (√m)^n`, then `|F(x₂, y₂)| < 1` by `(2)`,
and since `F(x₂, y₂) ∈ ℤ`, we must have `F(x₂, y₂) = 0`. -/
theorem eval_im_eq_zero_of_large_m {n : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm : (sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n)
    {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    MvPolynomial.eval ![coord₂ hsf x, coord₂ hsf y] F = 0 := by
  have hm_pos : (0 : ℝ) < (Real.sqrt m) ^ n :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))) n
  have hbound := abs_eval_im_le hF hmonic hinj hroots hsf hsol
  have hlt1 : (sParam m : ℝ) ^ n * K / (Real.sqrt m) ^ n < 1 := (div_lt_one hm_pos).mpr hm
  exact int_eq_zero_of_abs_cast_lt_one (lt_of_le_of_lt hbound hlt1)

/-- Second part of Remark 2: when `2 ≤ n`, `s^n K < (√m)^n`, and `F(X, 1)` is `ℚ`-irreducible,
every solution `(x, y)` of `(1)` satisfies `x₂ = y₂ = 0`, so `x` and `y` lie in `ℤ`. -/
theorem eq_intCast_of_large_m_of_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (hirr : Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)))
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm : (sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n)
    {x y : 𝓞 (ImagQuadField m)}
    (hsol : ‖MvPolynomial.aeval
      ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K) :
    coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
      x = algebraMap ℤ (𝓞 (ImagQuadField m)) (coord₁ hsf x) ∧
      y = algebraMap ℤ (𝓞 (ImagQuadField m)) (coord₁ hsf y) := by
  have hev0 := eval_im_eq_zero_of_large_m hF hmonic hinj hroots hsf hm hsol
  obtain ⟨hx2, hy2⟩ := (eval_eq_zero_iff_of_roots_of_irreducible hn hF hmonic hinj hroots hirr
    (coord₂ hsf x) (coord₂ hsf y)).mp hev0
  exact ⟨hx2, hy2, eq_intCast_of_coord₂_eq_zero hsf hx2, eq_intCast_of_coord₂_eq_zero hsf hy2⟩

/-- Full bidirectional reduction of Remark 2 when `2 ≤ n`, `F(X, 1)` is `ℚ`-irreducible, and
`s^n K < (√m)^n`: `(x, y)` solves `|F(x, y)| ≤ K` in `𝓞(ℚ(i√m))` if and only if `x₂ = y₂ = 0`
and `(x₁, y₁)` solves `|F(x₁, y₁)| ≤ K` in `ℤ`. -/
theorem norm_aeval_le_iff_of_large_m_of_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (hirr : Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)))
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm : (sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n)
    (x y : 𝓞 (ImagQuadField m)) :
    ‖MvPolynomial.aeval
        ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
      coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
        |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] F : ℤ) : ℝ)| ≤ K := by
  constructor
  · intro hsol
    obtain ⟨hx2, hy2, -, -⟩ :=
      eq_intCast_of_large_m_of_irreducible hn hF hmonic hinj hroots hirr hsf hm hsol
    refine ⟨hx2, hy2, ?_⟩
    rwa [← norm_aeval_eq_abs_eval_coord₁ hsf hx2 hy2]
  · rintro ⟨hx2, hy2, hle⟩
    rwa [norm_aeval_eq_abs_eval_coord₁ hsf hx2 hy2]

/-- Full bidirectional reduction of Remark 2 formulated directly in terms of
`s^2 K^(2/n) < m` for `0 ≤ K`. -/
theorem norm_aeval_le_iff_of_sq_mul_rpow_lt_of_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (hirr : Irreducible
      ((MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).map (Int.castRingHom ℚ)))
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm : (sParam m : ℝ) ^ 2 * K ^ ((2 : ℝ) / n) < (m : ℝ))
    (x y : 𝓞 (ImagQuadField m)) :
    ‖MvPolynomial.aeval
        ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
      coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
        |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] F : ℤ) : ℝ)| ≤ K :=
  norm_aeval_le_iff_of_large_m_of_irreducible hn hF hmonic hinj hroots hirr hsf
    ((threshold_lt_sqrt_pow_iff (by omega) hK m).mpr hm) x y

/-- Full bidirectional reduction of Remark 2 when `F` is `ℚ`-irreducible as a bivariate form. -/
theorem norm_aeval_le_iff_of_large_m_of_form_irreducible {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous n)
    (hmonic : (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F).Monic)
    {α : Fin n → ℝ} (hinj : Function.Injective α)
    (hroots : ∀ i,
      Polynomial.aeval (α i) (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), 1] F) = 0)
    (hirrF : Irreducible (F.map (Int.castRingHom ℚ)))
    {K : ℝ} {m : ℕ} [NeZero m] (hsf : Squarefree m)
    (hm : (sParam m : ℝ) ^ n * K < (Real.sqrt m) ^ n)
    (x y : 𝓞 (ImagQuadField m)) :
    ‖MvPolynomial.aeval
        ![complexEmbed m (x : ImagQuadField m), complexEmbed m (y : ImagQuadField m)] F‖ ≤ K ↔
      coord₂ hsf x = 0 ∧ coord₂ hsf y = 0 ∧
        |((MvPolynomial.eval ![coord₁ hsf x, coord₁ hsf y] F : ℤ) : ℝ)| ≤ K := by
  constructor
  · intro hsol
    have hev0 := eval_im_eq_zero_of_large_m hF hmonic hinj hroots hsf hm hsol
    obtain ⟨hx2, hy2⟩ :=
      (eval_eq_zero_iff_of_form_irreducible hn hF hirrF (coord₂ hsf x) (coord₂ hsf y)).mp hev0
    refine ⟨hx2, hy2, ?_⟩
    rwa [← norm_aeval_eq_abs_eval_coord₁ hsf hx2 hy2]
  · rintro ⟨hx2, hy2, hle⟩
    rwa [norm_aeval_eq_abs_eval_coord₁ hsf hx2 hy2]

end Remark2

end Papers.arxiv_2102_12883
