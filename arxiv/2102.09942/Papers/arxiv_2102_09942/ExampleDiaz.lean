module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "Calculating "small" solutions
   of inhomogeneous relative Thue inequalities", arXiv:2102.09942 (arXiv:2102.09942v1),
   https://arxiv.org/abs/2102.09942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09942.ElementaryEstimates
public import Papers.arxiv_2102_09942.ExampleVoight
public import Papers.arxiv_2102_09942.ImaginaryQuadratic

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Worked Example 5.2: Relative Resultant Inequality over $\mathbb{Q}(i\sqrt{2})$

This module formalizes Section 5.2 of István Gaál, *Calculating "small" solutions of inhomogeneous
relative Thue inequalities* (`arXiv:2102.09942v1`), under standard Lean axioms.

Section 5.2 studies a relative resultant inequality $|\mathrm{Res}_M(f, g)| \le 25$ over the
imaginary quadratic field $M = \mathbb{Q}(i\sqrt{2})$ for Diaz y Diaz's totally real quintic $f(t)$
and monic quadratics $g(t) = t^2 - Y t + X \in \mathcal{O}_M[t]$, establishes the equivalence with
the relative norm inequality $|\mathrm{N}_{K/M}(X - \alpha Y + \alpha^2)| \le 25$, reduces it to a
pair of integer Thue inequalities over $\mathbb{Z}$, derives closed polynomial formulas for both
resultants over arbitrary commutative rings, and enumerates the exact solution sets on the small
coordinate boxes ($27$ inhomogeneous pairs, $11$ homogeneous pairs, and $39$ combined solutions).

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_09942`:

- `diazPoly`, `diazPoly_monic`, `diazPoly_natDegree`, `diazPoly_irreducible_int`,
  `diazPoly_irreducible_rat`, `diazPoly_irreducible_imagQuadTwo`, `diazPoly_has_five_real_roots`:
  Diaz y Diaz's totally real quintic, irreducibility over $\mathbb{Z}$, $\mathbb{Q}$, and
  $\mathbb{Q}(i\sqrt{2})$, and localization of its five distinct nonzero real roots.
- `imagQuadTwoEmbedEquiv`, `constC6_imagQuadTwo`, `constC7_imagQuadTwo`,
  `imagQuadTwo_coordBound_le_of_houseMax_lt`, `diazPoly_norm_quadratic_resultant_le_iff`,
  `diazExample_resultant_implies_inhom_and_hom`: complex embeddings and constants for
  $\mathbb{Q}(i\sqrt{2})$, resultant-to-norm equivalence, and reduction to the integer
  inhomogeneous and homogeneous quintic Thue inequalities.
- `diazQuadResultant`, `diazPoly_resultant_quadratic_eq`, `diazHomForm`, `diazInhomSolutions`,
  `diazHomSolutions`, `diazResultantSolutions`, `diazInhomSolutions_card`, `diazHomSolutions_card`,
  `diazResultantSolutions_card`: universal polynomial formula for $\mathrm{Res}(f, t^2 - Y_0 t +
  X_0)$, homogeneous quintic norm form, and exact counts ($27$, $11$, and $39$ solutions) on the
  small coordinate boxes.

## Source correspondence

- Section 5.2 (``, eqs. ``, ``, ``,
  ``, ``, ``, lines 899–987): `diazPoly`,
  `diazPoly_irreducible_imagQuadTwo`, `diazPoly_has_five_real_roots`, `constC7_imagQuadTwo`,
  `imagQuadTwo_coordBound_le_of_houseMax_lt`, `diazPoly_norm_quadratic_resultant_le_iff`,
  `diazExample_resultant_implies_inhom_and_hom`, `diazPoly_resultant_quadratic_eq`,
  `diazInhomSolutions_card`, `diazHomSolutions_card`, `diazResultantSolutions_card`.

## Formalization Notes

None in Section 5.2 itself (uses the repaired imaginary shift from Section 4, Theorem 4).
-/

public section

open Matrix Module NumberField Polynomial
open scoped NumberField

namespace Papers.arxiv_2102_09942

/-! ### 1. Section 5.2: Relative Resultant Inequality over $\mathbb{Q}(i\sqrt{2})$ -/

section DiazExample

/-- Diaz y Diaz's totally real quintic polynomial
$f(t) = t^5 - t^4 - 4t^3 + 3t^2 + 3t - 1 \in \mathbb{Z}[X]$. -/
noncomputable def diazPoly : ℤ[X] :=
  X ^ 5 - X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 3 * X - 1

/-- Definitional unfolding of `diazPoly`. -/
theorem diazPoly_def :
    diazPoly = X ^ 5 - X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 3 * X - 1 := by
  rfl

/-- `diazPoly` is monic. -/
theorem diazPoly_monic : diazPoly.Monic := by
  rw [diazPoly_def]
  monicity!

/-- `diazPoly` has degree $5$. -/
theorem diazPoly_natDegree : diazPoly.natDegree = 5 := by
  rw [diazPoly_def]
  compute_degree!

private lemma diazPoly_irreducible_zmod2 :
    Irreducible (diazPoly.map (Int.castRingHom (ZMod 2))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set f₂ : (ZMod 2)[X] := diazPoly.map (Int.castRingHom (ZMod 2))
  have h2 : (2 : (ZMod 2)[X]) = 0 := zmod2_poly_two_eq_zero
  have hf₂_eq : f₂ = X ^ 5 + X ^ 4 + X ^ 2 + X + 1 := by
    simp only [f₂, diazPoly_def, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
    linear_combination (-X ^ 4 - 2 * X ^ 3 + X ^ 2 + X - 1) * h2
  have hf₂_monic : f₂.Monic := diazPoly_monic.map (Int.castRingHom (ZMod 2))
  have hf₂_deg : f₂.natDegree = 5 := by rw [diazPoly_monic.natDegree_map, diazPoly_natDegree]
  have hf₂_0 : f₂.eval 0 ≠ 0 := by rw [hf₂_eq]; simp
  have hf₂_1 : f₂.eval 1 ≠ 0 := by
    rw [hf₂_eq]; simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]
    decide
  by_contra hnot_irr
  obtain ⟨p, hp_monic, hp_dvd, hp_lo, hp_hi, hp0, hp1⟩ :=
    exists_monic_factor_zmod2 hf₂_monic (by omega) hf₂_0 hf₂_1 hnot_irr
  rw [hf₂_deg] at hp_hi
  have hndvd_2 : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ f₂ := by
    refine not_dvd_of_eq_mul_add (q := X ^ 3 + X) (r := 1) ?_ one_ne_zero ?_
    · rw [hf₂_eq]; linear_combination -(X ^ 3) * h2
    · have h2' : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      simp [h2']
  have hp_sum := p.as_sum_range_C_mul_X_pow
  interval_cases hd : p.natDegree
  · have hc1 : p.coeff 1 = 1 := by
      have hlc := hp_monic.leadingCoeff; dsimp only [Polynomial.leadingCoeff] at hlc
      rwa [hd] at hlc
    have hp_sum1 : p = C (p.coeff 0) * X ^ 0 + C (p.coeff 1) * X ^ 1 := by
      simpa [hd, Finset.sum_range_succ, Finset.sum_range_one] using hp_sum
    rw [pow_zero, mul_one, pow_one, hc1] at hp_sum1
    set c₀ := p.coeff 0
    rcases zmod2_eq_zero_or_one c₀ with h0 | h1
    · rw [hp_sum1, h0] at hp0; simp at hp0
    · rw [hp_sum1, h1] at hp1
      simp only [C_1, one_mul, eval_add, eval_X, eval_one] at hp1
      exact hp1 (by decide)
  · have hc2 : p.coeff 2 = 1 := by
      have hlc := hp_monic.leadingCoeff; dsimp only [Polynomial.leadingCoeff] at hlc
      rwa [hd] at hlc
    have hp_sum2 : p = C (p.coeff 0) * X ^ 0 + C (p.coeff 1) * X ^ 1 + C (p.coeff 2) * X ^ 2 := by
      simpa [hd, Finset.sum_range_succ, Finset.sum_range_one, add_assoc] using hp_sum
    rw [pow_zero, mul_one, pow_one, hc2] at hp_sum2
    set c₀ := p.coeff 0; set c₁ := p.coeff 1
    rcases zmod2_eq_zero_or_one c₀ with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one c₁ with h1 | h1
    · rw [hp_sum2, h0, h1] at hp0; simp at hp0
    · rw [hp_sum2, h0, h1] at hp0; simp at hp0
    · rw [hp_sum2, h0, h1] at hp1
      simp only [C_0, zero_mul, add_zero, C_1, one_mul, eval_add, eval_pow, eval_X, eval_one,
        one_pow] at hp1
      exact hp1 (by decide)
    · have hp_eq : p = X ^ 2 + X + 1 := by
        rw [hp_sum2, h0, h1]; simp; ring
      exact hndvd_2 (hp_eq ▸ hp_dvd)

/-- `diazPoly` is irreducible in $\mathbb{Z}[X]$. -/
theorem diazPoly_irreducible_int : Irreducible diazPoly := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) diazPoly
    diazPoly_monic diazPoly_irreducible_zmod2

/-- `diazPoly` is irreducible over $\mathbb{Q}$. -/
theorem diazPoly_irreducible_rat : Irreducible (diazPoly.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    diazPoly_monic.isPrimitive).mp diazPoly_irreducible_int

/-- `diazPoly` remains irreducible over the imaginary quadratic field $\mathbb{Q}(i\sqrt{2})$. -/
theorem diazPoly_irreducible_imagQuadTwo :
    Irreducible (diazPoly.map (algebraMap ℤ (ImagQuadField 2))) := by
  have hmap : diazPoly.map (algebraMap ℤ (ImagQuadField 2)) =
      (diazPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ (ImagQuadField 2)) := by
    rw [Polynomial.map_map]
    rfl
  rw [hmap]
  refine irreducible_map_of_monic_of_coprime_finrank
    (diazPoly_monic.map (Int.castRingHom ℚ)) diazPoly_irreducible_rat (ImagQuadField 2) ?_
  rw [diazPoly_monic.natDegree_map, diazPoly_natDegree, finrank_rat_quadraticAlgebra]
  decide

/-- Lower endpoints of isolating open intervals for the five real roots of `diazPoly`. -/
noncomputable def diazRootLo : Fin 5 → ℝ := ![-2, -1, 1 / 4, 1, 3 / 2]

/-- Definitional unfolding of `diazRootLo`. -/
theorem diazRootLo_def : diazRootLo = ![-2, -1, 1 / 4, 1, 3 / 2] := by rfl

/-- Upper endpoints of isolating open intervals for the five real roots of `diazPoly`. -/
noncomputable def diazRootHi : Fin 5 → ℝ := ![-3 / 2, -1 / 2, 1 / 2, 3 / 2, 2]

/-- Definitional unfolding of `diazRootHi`. -/
theorem diazRootHi_def : diazRootHi = ![-3 / 2, -1 / 2, 1 / 2, 3 / 2, 2] := by rfl

/-- `diazPoly` splits completely over $\mathbb{R}$ into five distinct nonzero real roots
strictly ordered inside `(diazRootLo i, diazRootHi i)`. -/
theorem diazPoly_has_five_real_roots :
    ∃ α : Fin 5 → ℝ,
      (∀ i, diazRootLo i < α i ∧ α i < diazRootHi i) ∧
      StrictMono α ∧
      (∀ i, α i ≠ 0) ∧
      (∀ i, Polynomial.aeval (α i) diazPoly = 0) ∧
      diazPoly.map (Int.castRingHom ℝ) = ∏ i : Fin 5, (X - C (α i)) := by
  refine exists_roots_strictMono_prod diazPoly_monic diazPoly_natDegree diazRootLo
    diazRootHi ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [diazRootLo_def, diazRootHi_def]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [diazRootLo_def, diazRootHi_def]
  · intro i; fin_cases i <;> norm_num [diazRootLo_def, diazRootHi_def]
  · intro i
    have haeval : ∀ x : ℝ, Polynomial.aeval x diazPoly =
        x ^ 5 - x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2 + 3 * x - 1 := by
      intro x
      rw [diazPoly_def, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_one]
      norm_num
    fin_cases i <;> simp only [haeval] <;> norm_num [diazRootLo_def, diazRootHi_def]

/-- Equivalence indexing the two complex embeddings $i\sqrt{2} \mapsto \pm i\sqrt{2}$ of
$\mathbb{Q}(i\sqrt{2})$. -/
noncomputable def imagQuadTwoEmbedEquiv : Fin 2 ≃ (ImagQuadField 2 →+* ℂ) :=
  Equiv.ofBijective ![imagQuadEmbed 2, (starRingEnd ℂ).comp (imagQuadEmbed 2)]
    (by
      have hne : imagQuadEmbed 2 ≠ (starRingEnd ℂ).comp (imagQuadEmbed 2) := by
        intro h
        have hw := RingHom.congr_fun h QuadraticAlgebra.omega
        rw [RingHom.comp_apply, imagQuadEmbed_omega] at hw
        have him := congrArg Complex.im hw
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, one_mul, zero_mul, Complex.conj_im] at him
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (2 : ℕ))]
      refine ⟨?_, fun σ ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij hne.symm
        · rfl
      · rcases eq_imagQuadEmbed_or_conj σ with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩)

@[simp, grind =]
theorem imagQuadTwoEmbedEquiv_zero : imagQuadTwoEmbedEquiv 0 = imagQuadEmbed 2 := by
  rw [imagQuadTwoEmbedEquiv]
  exact Equiv.ofBijective_apply _ _ 0

@[simp, grind =]
theorem imagQuadTwoEmbedEquiv_one :
    imagQuadTwoEmbedEquiv 1 = (starRingEnd ℂ).comp (imagQuadEmbed 2) := by
  rw [imagQuadTwoEmbedEquiv]
  exact Equiv.ofBijective_apply _ _ 1

/-- Coordinate element reconstruction in `basisMod4Eq12` for $\mathbb{Q}(i\sqrt{2})$. -/
theorem coordElem_basisMod4Eq12_two (x : Fin 2 → ℤ) :
    coordElem (basisMod4Eq12 Nat.prime_two.squarefree (Or.inr rfl)) x =
      mkIntMod4Eq12 (x 0) (x 1) := by
  rw [coordElem_def, Fin.sum_univ_two, basisMod4Eq12_zero, basisMod4Eq12_one]
  apply NumberField.RingOfIntegers.ext
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_zsmul, map_zsmul, map_one,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, mkIntMod4Eq12_def, mkIntMod4Eq12_def]
  ext <;> simp [zsmul_eq_mul]

/-- For $M = \mathbb{Q}(i\sqrt{2})$ with integral basis $\{1, i\sqrt{2}\}$, the conjugate basis
matrix norm is $c_6 = 1 + \sqrt{2}$. -/
theorem constC6_imagQuadTwo :
    constC6 (basisMod4Eq12 Nat.prime_two.squarefree (Or.inr rfl)) imagQuadTwoEmbedEquiv =
      1 + Real.sqrt 2 := by
  rw [constC6_def]
  set ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
  have h00 : basisConjMatrix ω imagQuadTwoEmbedEquiv 0 0 = 1 := by
    rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_zero, basisMod4Eq12_zero]
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
  have h01 : basisConjMatrix ω imagQuadTwoEmbedEquiv 0 1 =
      Complex.I * (Real.sqrt (2 : ℕ) : ℂ) := by
    rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_zero, basisMod4Eq12_one,
      imagQuadEmbed_mkIntMod4Eq12]
    simp
  have h10 : basisConjMatrix ω imagQuadTwoEmbedEquiv 1 0 = 1 := by
    rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_one, RingHom.comp_apply, basisMod4Eq12_zero]
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one, map_one]
  have h11 : basisConjMatrix ω imagQuadTwoEmbedEquiv 1 1 =
      -(Complex.I * (Real.sqrt (2 : ℕ) : ℂ)) := by
    rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_one, RingHom.comp_apply,
      basisMod4Eq12_one, imagQuadEmbed_mkIntMod4Eq12]
    simp
  refine rowSumNorm_eq_of_fin_two _ (by positivity) ?_ ?_
  · rw [Fin.sum_univ_two, h00, h01, norm_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Nat.cast_ofNat]
  · rw [Fin.sum_univ_two, h10, h11, norm_one, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Nat.cast_ofNat]

/-- For $M = \mathbb{Q}(i\sqrt{2})$ with integral basis $\{1, i\sqrt{2}\}$, the inverse conjugate
basis matrix norm is $c_7 = 1$. -/
theorem constC7_imagQuadTwo :
    constC7 (basisMod4Eq12 Nat.prime_two.squarefree (Or.inr rfl)) imagQuadTwoEmbedEquiv = 1 := by
  set ω := basisMod4Eq12 (d := 2) Nat.prime_two.squarefree (Or.inr rfl)
  set w : ℂ := Complex.I * (Real.sqrt (2 : ℕ) : ℂ)
  have hw_ne : w ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  let T : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1 / 2, 1 / 2], ![1 / (2 * w), -1 / (2 * w)]]
  have hTS : T * basisConjMatrix ω imagQuadTwoEmbedEquiv = 1 := by
    have h00 : basisConjMatrix ω imagQuadTwoEmbedEquiv 0 0 = 1 := by
      rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_zero, basisMod4Eq12_zero]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
    have h01 : basisConjMatrix ω imagQuadTwoEmbedEquiv 0 1 = w := by
      rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_zero, basisMod4Eq12_one,
        imagQuadEmbed_mkIntMod4Eq12]
      simp [w]
    have h10 : basisConjMatrix ω imagQuadTwoEmbedEquiv 1 0 = 1 := by
      rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_one, RingHom.comp_apply, basisMod4Eq12_zero]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_one, map_one, map_one]
    have h11 : basisConjMatrix ω imagQuadTwoEmbedEquiv 1 1 = -w := by
      rw [basisConjMatrix_apply, imagQuadTwoEmbedEquiv_one, RingHom.comp_apply,
        basisMod4Eq12_one, imagQuadEmbed_mkIntMod4Eq12]
      simp [w]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11, T,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by field_simp [hw_ne]; ring⟩⟩
  rw [constC7_def, Matrix.inv_eq_left_inv hTS]
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, show (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 by
      rw [Real.sq_sqrt (by norm_num)]; norm_num]
  refine rowSumNorm_eq_of_fin_two T zero_le_one ?_ ?_
  · rw [Fin.sum_univ_two]
    change ‖(1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ = 1
    norm_num
  · rw [Fin.sum_univ_two]
    change ‖(1 / (2 * w) : ℂ)‖ + ‖(-1 / (2 * w) : ℂ)‖ ≤ 1
    rw [neg_div, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hnw : ‖w‖ = Real.sqrt 2 := by
      simp [w, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnw]
    have hdiv : 1 / (2 * Real.sqrt 2) + 1 / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
    rw [hdiv, div_le_one (by positivity)]
    exact hsqrt_gt1.le

/-- Over $M = \mathbb{Q}(i\sqrt{2})$ with integral basis $\{1, i\sqrt{2}\}$, the strict house bound
$\max(\overline{|X|}, \overline{|Y|}) < 10^{100}$ implies the strict coordinate bound
$\max(|x_1|, |x_2|, |y_1|, |y_2|) < 10^{100}$ (and in particular $\le 10^{100}$). -/
theorem imagQuadTwo_coordBound_le_of_houseMax_lt (x y : Fin 2 → ℤ)
    (hZ : houseMax
      ((coordElem (basisMod4Eq12 Nat.prime_two.squarefree (Or.inr rfl)) x :
        𝓞 (ImagQuadField 2)) : ImagQuadField 2)
      ((coordElem (basisMod4Eq12 Nat.prime_two.squarefree (Or.inr rfl)) y :
        𝓞 (ImagQuadField 2)) : ImagQuadField 2) < (10 : ℝ) ^ 100) :
    coordBound x y < (10 : ℝ) ^ 100 ∧ coordBound x y ≤ (10 : ℝ) ^ 100 := by
  have hlt := coordBound_lt_of_houseMax_lt
    (basisMod4Eq12 Nat.prime_two.squarefree (Or.inr rfl)) imagQuadTwoEmbedEquiv x y hZ
  rw [constC7_imagQuadTwo, one_mul] at hlt
  exact ⟨hlt, hlt.le⟩

/-- Equivalence between the quadratic resultant inequality $|\mathrm{Res}_M(f, X^2 - Y_0 X + X_0)|
\le 25$ and the relative norm inequality $|\mathrm{N}_{K/M}(X_0 - \alpha Y_0 + \alpha^2)| \le 25$
for $K = M(\alpha)$ over $M = \mathbb{Q}(i\sqrt{2})$. -/
theorem diazPoly_norm_quadratic_resultant_le_iff {K : Type*} [Field K]
    [Algebra (ImagQuadField 2) K] [Algebra (𝓞 (ImagQuadField 2)) K]
    [IsScalarTower (𝓞 (ImagQuadField 2)) (ImagQuadField 2) K] {α : K}
    (hα : Polynomial.aeval α (diazPoly.map (algebraMap ℤ (ImagQuadField 2))) = 0)
    (hadj : IntermediateField.adjoin (ImagQuadField 2) {α} = ⊤)
    (X₀ Y₀ : 𝓞 (ImagQuadField 2)) :
    ‖imagQuadEmbed 2 (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)
        ((diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).resultant
          (X ^ 2 - C Y₀ * X + C X₀)))‖ ≤ 25 ↔
      ‖imagQuadEmbed 2 (Algebra.norm (ImagQuadField 2)
        (algebraMap (𝓞 (ImagQuadField 2)) K X₀ -
          α * algebraMap (𝓞 (ImagQuadField 2)) K Y₀ + α ^ 2))‖ ≤ 25 := by
  have hmap : (diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).map
      (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)) =
      diazPoly.map (algebraMap ℤ (ImagQuadField 2)) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  exact norm_quadratic_resultant_le_iff
    (diazPoly_monic.map (algebraMap ℤ (𝓞 (ImagQuadField 2))))
    (hmap ▸ diazPoly_irreducible_imagQuadTwo) (hmap ▸ hα) hadj (imagQuadEmbed 2) X₀ Y₀ 25

/-- Canonical degree-$10$ extension $K = \mathbb{Q}(i\sqrt{2})[X] / (f(X))$ witnessing the
hypotheses of `diazPoly_norm_quadratic_resultant_le_iff`. -/
theorem exists_diazFieldExtension :
    let fM : (ImagQuadField 2)[X] := diazPoly.map (algebraMap ℤ (ImagQuadField 2))
    let _ : Fact (Irreducible fM) := ⟨diazPoly_irreducible_imagQuadTwo⟩
    let α : AdjoinRoot fM := AdjoinRoot.root fM
    Polynomial.aeval α fM = 0 ∧ IntermediateField.adjoin (ImagQuadField 2) {α} = ⊤ := by
  dsimp only
  let fM : (ImagQuadField 2)[X] := diazPoly.map (algebraMap ℤ (ImagQuadField 2))
  let _ : Fact (Irreducible fM) := ⟨diazPoly_irreducible_imagQuadTwo⟩
  refine ⟨AdjoinRoot.aeval_eq fM |>.trans (AdjoinRoot.mk_self), ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  have hmem : ∀ q : (ImagQuadField 2)[X],
      Polynomial.aeval (AdjoinRoot.root fM) q ∈
        IntermediateField.adjoin (ImagQuadField 2) {AdjoinRoot.root fM} := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact add_mem hp₁ hp₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact IntermediateField.smul_mem _
        (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) n)
  exact hmem p

/-- Complex evaluation of $\mathrm{Res}(f, X^2 - Y_0 X + X_0)$ over
$\mathcal{O}_{\mathbb{Q}(i\sqrt{2})}$ as a product over the five real roots of `diazPoly`. -/
theorem imagQuadEmbed_diazPoly_resultant_quadratic {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    (X₀ Y₀ : 𝓞 (ImagQuadField 2)) :
    imagQuadEmbed 2 (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)
        ((diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).resultant
          (X ^ 2 - C Y₀ * X + C X₀))) =
      ∏ j : Fin 5, (imagQuadEmbed 2 (X₀ : ImagQuadField 2) -
        (α j : ℂ) * imagQuadEmbed 2 (Y₀ : ImagQuadField 2) + (α j : ℂ) ^ 2) := by
  set φ : 𝓞 (ImagQuadField 2) →+* ℂ :=
    (imagQuadEmbed 2).comp (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2))
  set fO : (𝓞 (ImagQuadField 2))[X] := diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))
  set gO : (𝓞 (ImagQuadField 2))[X] := X ^ 2 - C Y₀ * X + C X₀
  have hfO_monic : fO.Monic := diazPoly_monic.map _
  have hgO_monic : gO.Monic := by dsimp [gO]; monicity!
  have hres := Polynomial.resultant_map_of_natDegree_eq φ (hfO_monic.natDegree_map φ)
    (hgO_monic.natDegree_map φ)
  change φ (fO.resultant gO) = _
  rw [← hres]
  have hf_map : fO.map φ = ∏ j : Fin 5, (X - C (α j : ℂ)) := by
    have hcomp : φ.comp (algebraMap ℤ (𝓞 (ImagQuadField 2))) =
        Complex.ofRealHom.comp (Int.castRingHom ℝ) := RingHom.ext fun n ↦ by simp [φ]
    calc fO.map φ = diazPoly.map (φ.comp (algebraMap ℤ (𝓞 (ImagQuadField 2)))) := by
          rw [Polynomial.map_map]
      _ = (diazPoly.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
          rw [hcomp, ← Polynomial.map_map]
      _ = ∏ j : Fin 5, (X - C (α j : ℂ)) := by
          rw [hprod_eq, Polynomial.map_prod]
          exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hg_map : gO.map φ = X ^ 2 - C (φ Y₀) * X + C (φ X₀) := by simp [gO]
  rw [hg_map, resultant_prod_linear_left hf_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, φ, RingHom.comp_apply,
    NumberField.RingOfIntegers.coe_eq_algebraMap]
  ring

/-- Reduction of the relative resultant inequality $|\mathrm{Res}_M(f, X^2 - Y X + X)| \le 25$ over
$\mathcal{O}_{\mathbb{Q}(i\sqrt{2})}$ to the inhomogeneous integer quintic inequality
$|\prod_{j=1}^5 (x_1 - \alpha_j y_1 + \alpha_j^2)| \le 25$ and the homogeneous integer quintic
Thue inequality $|\prod_{j=1}^5 (x_2 - \alpha_j y_2)| \le 25 / (\sqrt{2})^5$. -/
theorem diazExample_resultant_implies_inhom_and_hom {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    {x₁ x₂ y₁ y₂ : ℤ}
    (hres : ‖imagQuadEmbed 2 (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)
        ((diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).resultant
          (X ^ 2 - C (mkIntMod4Eq12 y₁ y₂) * X + C (mkIntMod4Eq12 x₁ x₂))))‖ ≤ 25) :
    |∏ j : Fin 5, ((x₁ : ℝ) - α j * (y₁ : ℝ) + (α j) ^ 2)| ≤ 25 ∧
      |∏ j : Fin 5, ((x₂ : ℝ) - α j * (y₂ : ℝ))| ≤ 25 / (Real.sqrt 2) ^ 5 := by
  rw [imagQuadEmbed_diazPoly_resultant_quadratic hprod_eq] at hres
  have hre : ‖∏ j : Fin 5,
      (imagQuadEmbed 2 (mkIntMod4Eq12 (d := 2) x₁ x₂ : ImagQuadField 2) -
        (α j : ℂ) * imagQuadEmbed 2 (mkIntMod4Eq12 (d := 2) y₁ y₂ : ImagQuadField 2) +
        ((((α j) ^ 2 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))‖ ≤ 25 := by
    simpa using hres
  obtain ⟨h1, h2⟩ := abs_prod_re_im_of_mod4_eq_one_or_two (d := 2) rfl rfl α
    (fun j ↦ (α j) ^ 2) (fun _ ↦ 0) hre
  simp only [one_div, mul_zero, add_zero, Nat.cast_ofNat] at h2
  exact ⟨h1, h2⟩

/-- Closed universal polynomial expression for
$\mathrm{Res}(t^5 - t^4 - 4t^3 + 3t^2 + 3t - 1, t^2 - Y_0 t + X_0)$ over any commutative ring. -/
def diazQuadResultant {R : Type*} [CommRing R] (X₀ Y₀ : R) : R :=
  X₀ ^ 5 - X₀ ^ 4 * Y₀ - 4 * X₀ ^ 3 * Y₀ ^ 2 + 3 * X₀ ^ 2 * Y₀ ^ 3 +
    3 * X₀ * Y₀ ^ 4 - Y₀ ^ 5 + 9 * X₀ ^ 4 - 5 * X₀ ^ 3 * Y₀ -
    15 * X₀ ^ 2 * Y₀ ^ 2 + 2 * X₀ * Y₀ ^ 3 + Y₀ ^ 4 + 28 * X₀ ^ 3 -
    8 * X₀ ^ 2 * Y₀ - 16 * X₀ * Y₀ ^ 2 + 4 * Y₀ ^ 3 + 35 * X₀ ^ 2 -
    3 * X₀ * Y₀ - 3 * Y₀ ^ 2 + 15 * X₀ - 3 * Y₀ + 1

/-- Definitional unfolding of `diazQuadResultant`. -/
theorem diazQuadResultant_def {R : Type*} [CommRing R] (X₀ Y₀ : R) :
    diazQuadResultant X₀ Y₀ =
      X₀ ^ 5 - X₀ ^ 4 * Y₀ - 4 * X₀ ^ 3 * Y₀ ^ 2 + 3 * X₀ ^ 2 * Y₀ ^ 3 +
        3 * X₀ * Y₀ ^ 4 - Y₀ ^ 5 + 9 * X₀ ^ 4 - 5 * X₀ ^ 3 * Y₀ -
        15 * X₀ ^ 2 * Y₀ ^ 2 + 2 * X₀ * Y₀ ^ 3 + Y₀ ^ 4 + 28 * X₀ ^ 3 -
        8 * X₀ ^ 2 * Y₀ - 16 * X₀ * Y₀ ^ 2 + 4 * Y₀ ^ 3 + 35 * X₀ ^ 2 -
        3 * X₀ * Y₀ - 3 * Y₀ ^ 2 + 15 * X₀ - 3 * Y₀ + 1 := by
  rfl

/-- Ring homomorphisms commute with `diazQuadResultant`. -/
theorem map_diazQuadResultant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (X₀ Y₀ : R) :
    φ (diazQuadResultant X₀ Y₀) = diazQuadResultant (φ X₀) (φ Y₀) := by
  simp only [diazQuadResultant_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- Over every commutative ring $R$, the resultant of `diazPoly` with $X^2 - Y_0 X + X_0$ equals
`diazQuadResultant X₀ Y₀`. -/
theorem diazPoly_resultant_quadratic_eq {R : Type*} [CommRing R] (X₀ Y₀ : R) :
    (diazPoly.map (Int.castRingHom R)).resultant (X ^ 2 - C Y₀ * X + C X₀) =
      diazQuadResultant X₀ Y₀ := by
  nontriviality R
  set f : R[X] := diazPoly.map (Int.castRingHom R)
  set g : R[X] := X ^ 2 - C Y₀ * X + C X₀
  have hf_deg : f.natDegree = 5 := by
    rw [diazPoly_monic.natDegree_map, diazPoly_natDegree]
  have hg_monic : g.Monic := by dsimp [g]; monicity!
  have hg_deg : g.natDegree = 2 := by dsimp [g]; compute_degree!
  let A : R := Y₀ ^ 4 - 3 * X₀ * Y₀ ^ 2 - Y₀ ^ 3 + X₀ ^ 2 + 2 * X₀ * Y₀ - 4 * Y₀ ^ 2 +
    4 * X₀ + 3 * Y₀ + 3
  let B : R := -(X₀ * Y₀ ^ 3) + 2 * X₀ ^ 2 * Y₀ + X₀ * Y₀ ^ 2 - X₀ ^ 2 + 4 * X₀ * Y₀ -
    3 * X₀ - 1
  let r : R[X] := C A * X + C B
  let q : R[X] := X ^ 3 + C (Y₀ - 1) * X ^ 2 + C (Y₀ ^ 2 - Y₀ - X₀ - 4) * X +
    C (Y₀ ^ 3 - Y₀ ^ 2 - 2 * X₀ * Y₀ - 4 * Y₀ + X₀ + 3)
  have hf_div : f = r + g * q := by
    have hf_exp : f = X ^ 5 - X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + 3 * X - 1 := by
      simp [f, diazPoly_def]
    rw [hf_exp]
    simp only [r, g, q, A, B, C_add, C_sub, C_neg, C_mul, C_pow, C_1, C_ofNat]
    ring
  have hr_deg : r.natDegree ≤ 1 := by dsimp only [r]; compute_degree!
  have hq_deg : q.natDegree ≤ 3 := by dsimp only [q]; compute_degree!
  change f.resultant g f.natDegree g.natDegree = _
  rw [hf_deg, hg_deg, hf_div, Polynomial.resultant_add_mul_left r g q 5 2 (by omega)
    (by rw [hg_deg]), show (5 : ℕ) = 1 + 4 from rfl,
    Polynomial.resultant_add_left_deg r g 1 2 4 hr_deg, show g.coeff 2 = 1 from hg_deg ▸ hg_monic]
  simp only [pow_mul, neg_one_sq, one_pow, one_mul, Polynomial.resultant]
  rw [Matrix.det_fin_three]
  have h00 : r.sylvester g 1 2 0 0 = X₀ := by
    rw [sylvester_apply_of_lt _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [g]
  have h01 : r.sylvester g 1 2 0 1 = B := by
    rw [sylvester_apply_of_le _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [r]
  have h02 : r.sylvester g 1 2 0 2 = 0 := by
    rw [sylvester_apply_of_le _ _ _ _ (by decide), ite_eq_right (by decide)]
  have h10 : r.sylvester g 1 2 1 0 = -Y₀ := by
    rw [sylvester_apply_of_lt _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [g]
  have h11 : r.sylvester g 1 2 1 1 = A := by
    rw [sylvester_apply_of_le _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [r]
  have h12 : r.sylvester g 1 2 1 2 = B := by
    rw [sylvester_apply_of_le _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [r]
  have h20 : r.sylvester g 1 2 2 0 = 1 := by
    rw [sylvester_apply_of_lt _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [g]
  have h21 : r.sylvester g 1 2 2 1 = 0 := by
    rw [sylvester_apply_of_le _ _ _ _ (by decide), ite_eq_right (by decide)]
  have h22 : r.sylvester g 1 2 2 2 = A := by
    rw [sylvester_apply_of_le _ _ _ _ (by decide), ite_eq_left (by decide)]; simp [r]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, diazQuadResultant_def]
  dsimp only [A, B]
  ring

/-- Over $\mathbb{R}$, the product $\prod_{j=1}^5 (x_1 - \alpha_j y_1 + \alpha_j^2)$ over the
roots of `diazPoly` equals the integer resultant `diazQuadResultant x₁ y₁`. -/
theorem diazInhom_prod_eq_diazQuadResultant {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    (x₁ y₁ : ℤ) :
    (∏ j : Fin 5, ((x₁ : ℝ) - α j * (y₁ : ℝ) + (α j) ^ 2)) =
      (diazQuadResultant x₁ y₁ : ℝ) := by
  have hres := diazPoly_resultant_quadratic_eq (x₁ : ℝ) (y₁ : ℝ)
  rw [resultant_prod_linear_left hprod_eq] at hres
  have hlhs : (∏ j : Fin 5, (X ^ 2 - C (y₁ : ℝ) * X + C (x₁ : ℝ)).eval (α j)) =
      ∏ j : Fin 5, ((x₁ : ℝ) - α j * (y₁ : ℝ) + (α j) ^ 2) :=
    Finset.prod_congr rfl fun j _ ↦ by simp; ring
  have hmap : diazQuadResultant (x₁ : ℝ) (y₁ : ℝ) = (diazQuadResultant x₁ y₁ : ℝ) := by
    simp
  rw [hlhs, hmap] at hres
  exact hres

/-- Homogeneous quintic norm form
$F(x_2, y_2) = x_2^5 - x_2^4 y_2 - 4 x_2^3 y_2^2 + 3 x_2^2 y_2^3 + 3 x_2 y_2^4 - y_2^5$ associated
with `diazPoly`. -/
def diazHomForm (x₂ y₂ : ℤ) : ℤ :=
  x₂ ^ 5 - x₂ ^ 4 * y₂ - 4 * x₂ ^ 3 * y₂ ^ 2 + 3 * x₂ ^ 2 * y₂ ^ 3 + 3 * x₂ * y₂ ^ 4 - y₂ ^ 5

/-- Definitional unfolding of `diazHomForm`. -/
theorem diazHomForm_def (x₂ y₂ : ℤ) :
    diazHomForm x₂ y₂ =
      x₂ ^ 5 - x₂ ^ 4 * y₂ - 4 * x₂ ^ 3 * y₂ ^ 2 + 3 * x₂ ^ 2 * y₂ ^ 3 +
        3 * x₂ * y₂ ^ 4 - y₂ ^ 5 := by
  rfl

/-- `diazHomForm` agrees with `homogenizeEval diazPoly`. -/
theorem diazHomForm_eq_homogenizeEval (x₂ y₂ : ℤ) :
    diazHomForm x₂ y₂ = homogenizeEval diazPoly x₂ y₂ := by
  rw [homogenizeEval_def, diazPoly_natDegree]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hpoly : diazPoly = C (-1) + C 3 * X + C 3 * X ^ 2 + C (-4) * X ^ 3 +
      C (-1) * X ^ 4 + C 1 * X ^ 5 := by
    rw [diazPoly_def]
    simp only [C_neg, C_1, C_ofNat]
    ring
  have hc0 : diazPoly.coeff 0 = -1 := by
    rw [hpoly]; simp only [coeff_add, coeff_C_zero, coeff_C_mul_X_pow]; norm_num
  have hc1 : diazPoly.coeff 1 = 3 := by
    rw [hpoly]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hc2 : diazPoly.coeff 2 = 3 := by
    rw [hpoly]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hc3 : diazPoly.coeff 3 = -4 := by
    rw [hpoly]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hc4 : diazPoly.coeff 4 = -1 := by
    rw [hpoly]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  have hc5 : diazPoly.coeff 5 = 1 := by
    rw [hpoly]; simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
  rw [hc0, hc1, hc2, hc3, hc4, hc5, diazHomForm_def]
  ring

/-- Over $\mathbb{R}$, the homogeneous product $\prod_{j=1}^5 (x_2 - \alpha_j y_2)$ over the roots
of `diazPoly` equals `diazHomForm x₂ y₂`. -/
theorem diazHom_prod_eq_diazHomForm {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    (x₂ y₂ : ℤ) :
    (∏ j : Fin 5, ((x₂ : ℝ) - α j * (y₂ : ℝ))) = (diazHomForm x₂ y₂ : ℝ) := by
  set fR : ℝ[X] := diazPoly.map (Int.castRingHom ℝ)
  set gR : ℝ[X] := C (x₂ : ℝ) - C (y₂ : ℝ) * X
  have hfR_deg : fR.natDegree = 5 := by
    rw [diazPoly_monic.natDegree_map, diazPoly_natDegree]
  have hgR_deg : gR.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hhom := resultant_C_sub_C_mul_X_eq_homogenizeEval fR (x₂ : ℝ) (y₂ : ℝ)
  have hhom_int :
      homogenizeEval fR (x₂ : ℝ) (y₂ : ℝ) = ((homogenizeEval diazPoly x₂ y₂ : ℤ) : ℝ) := by
    rw [homogenizeEval_def, homogenizeEval_def, hfR_deg, diazPoly_natDegree]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [fR]
  have hprod_deg : (∏ j : Fin 5, (X - C (α j))).natDegree = 5 := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)]
    simp
  have hres_eq : fR.resultant gR 5 1 =
      (∏ j : Fin 5, (X - C (α j))).resultant gR (∏ j : Fin 5, (X - C (α j))).natDegree 1 := by
    rw [hprod_eq, hprod_deg]
  have hprod_res :
      (∏ j : Fin 5, (X - C (α j))).resultant gR (∏ j : Fin 5, (X - C (α j))).natDegree 1 =
        ∏ j : Fin 5, ((x₂ : ℝ) - α j * (y₂ : ℝ)) := by
    rw [Polynomial.resultant_prod_left Finset.univ (fun j : Fin 5 ↦ X - C (α j)) gR 1 (by simp)
      hgR_deg]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hgR_deg]
    simp [gR]; ring
  rw [diazHomForm_eq_homogenizeEval, ← hhom_int, ← hhom, hfR_deg]
  exact (hres_eq.trans hprod_res).symm

/-- Exact integer characterization of the homogeneous Thue inequality
$|\prod_{j=1}^5 (x_2 - \alpha_j y_2)| \le 25 / (\sqrt{2})^5$. -/
theorem diazHom_ineq_iff {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    (x₂ y₂ : ℤ) :
    |∏ j : Fin 5, ((x₂ : ℝ) - α j * (y₂ : ℝ))| ≤ 25 / (Real.sqrt 2) ^ 5 ↔
      (diazHomForm x₂ y₂) ^ 2 * 32 ≤ 625 := by
  rw [diazHom_prod_eq_diazHomForm hprod_eq]
  have hsqrt_pos : 0 < (Real.sqrt 2) ^ 5 := pow_pos (Real.sqrt_pos.mpr two_pos) 5
  have hsq32 : ((Real.sqrt 2) ^ 5) ^ 2 = 32 := by
    rw [← pow_mul, show 5 * 2 = 2 * 5 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [le_div_iff₀ hsqrt_pos]
  constructor
  · intro h
    have hsq : (|(diazHomForm x₂ y₂ : ℝ)| * (Real.sqrt 2) ^ 5) ^ 2 ≤ (25 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq_abs, hsq32] at hsq
    exact_mod_cast (by linarith : (diazHomForm x₂ y₂ : ℝ) ^ 2 * 32 ≤ 625)
  · intro h
    have hR : (|(diazHomForm x₂ y₂ : ℝ)| * (Real.sqrt 2) ^ 5) ^ 2 ≤ (25 : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs, hsq32]
      have hcast : (diazHomForm x₂ y₂ : ℝ) ^ 2 * 32 ≤ 625 := by exact_mod_cast h
      linarith
    nlinarith [abs_nonneg (diazHomForm x₂ y₂ : ℝ), hsqrt_pos]

/-- Exact integer quadratic-norm characterization of the relative resultant inequality
$|\mathrm{Res}_M(f, X^2 - Y X + X)| \le 25$ over $\mathcal{O}_{\mathbb{Q}(i\sqrt{2})}$. -/
theorem diazResultant_norm_le_25_iff (x₁ x₂ y₁ y₂ : ℤ) :
    ‖imagQuadEmbed 2 (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)
        ((diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).resultant
          (X ^ 2 - C (mkIntMod4Eq12 y₁ y₂) * X + C (mkIntMod4Eq12 x₁ x₂))))‖ ≤ 25 ↔
      (let z : QuadraticAlgebra ℤ (-2) 0 := diazQuadResultant ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
       z.re ^ 2 + 2 * z.im ^ 2 ≤ 625) := by
  have hmap_f : diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2))) =
      diazPoly.map (Int.castRingHom (𝓞 (ImagQuadField 2))) := by
    congr 1
  rw [hmap_f, diazPoly_resultant_quadratic_eq, map_diazQuadResultant]
  let ι : QuadraticAlgebra ℤ (-2) 0 →+* ImagQuadField 2 :=
    { toFun := fun z ↦ ⟨z.re, z.im⟩
      map_one' := by ext <;> rfl
      map_mul' := fun u v ↦ by ext <;> simp
      map_zero' := by ext <;> rfl
      map_add' := fun u v ↦ by ext <;> simp }
  have hX : (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2) (mkIntMod4Eq12 x₁ x₂)) =
      ι ⟨x₁, x₂⟩ := by
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, mkIntMod4Eq12_def]; rfl
  have hY : (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2) (mkIntMod4Eq12 y₁ y₂)) =
      ι ⟨y₁, y₂⟩ := by
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap, mkIntMod4Eq12_def]; rfl
  rw [hX, hY, ← map_diazQuadResultant ι]
  set z : QuadraticAlgebra ℤ (-2) 0 := diazQuadResultant ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  have hsq_eq : ‖imagQuadEmbed 2 (ι z)‖ ^ 2 = ((z.re ^ 2 + 2 * z.im ^ 2 : ℤ) : ℝ) := by
    rw [norm_sq_imagQuadEmbed]
    change ((z.re : ℚ) : ℝ) ^ 2 + (2 : ℕ) * ((z.im : ℚ) : ℝ) ^ 2 = _
    push_cast
    ring
  constructor
  · intro hle
    have hsq : ‖imagQuadEmbed 2 (ι z)‖ ^ 2 ≤ (25 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hsq_eq] at hsq
    exact_mod_cast (by linarith : ((z.re ^ 2 + 2 * z.im ^ 2 : ℤ) : ℝ) ≤ 625)
  · intro hle
    have hsq : ‖imagQuadEmbed 2 (ι z)‖ ^ 2 ≤ (25 : ℝ) ^ 2 := by
      rw [hsq_eq]
      have hR : ((z.re ^ 2 + 2 * z.im ^ 2 : ℤ) : ℝ) ≤ 625 := by exact_mod_cast hle
      linarith
    nlinarith [norm_nonneg (imagQuadEmbed 2 (ι z))]

/-- Finite set of integer pairs $(x_1, y_1) \in [-4, 4]^2$ solving the inhomogeneous quintic
inequality $|\mathrm{Res}(f, t^2 - y_1 t + x_1)| \le 25$. -/
def diazInhomSolutions : Finset (ℤ × ℤ) :=
  (Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).filter
    (fun p ↦ |diazQuadResultant p.1 p.2| ≤ 25)

/-- Definitional unfolding of `diazInhomSolutions`. -/
theorem diazInhomSolutions_def :
    diazInhomSolutions =
      (Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).filter
        (fun p ↦ |diazQuadResultant p.1 p.2| ≤ 25) := by
  rfl

/-- Membership in `diazInhomSolutions` characterized via the real-root product of `diazPoly`. -/
theorem mem_diazInhomSolutions_iff {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    (x₁ y₁ : ℤ) :
    (x₁, y₁) ∈ diazInhomSolutions ↔
      x₁ ∈ Finset.Icc (-4) 4 ∧ y₁ ∈ Finset.Icc (-4) 4 ∧
        |∏ j : Fin 5, ((x₁ : ℝ) - α j * (y₁ : ℝ) + (α j) ^ 2)| ≤ 25 := by
  rw [diazInhomSolutions_def, Finset.mem_filter, Finset.mem_product,
    diazInhom_prod_eq_diazQuadResultant hprod_eq]
  change (x₁ ∈ Finset.Icc (-4) 4 ∧ y₁ ∈ Finset.Icc (-4) 4) ∧ |diazQuadResultant x₁ y₁| ≤ 25 ↔ _
  have hcast :
      (|diazQuadResultant x₁ y₁| ≤ 25) ↔ (|(diazQuadResultant x₁ y₁ : ℝ)| ≤ 25) := by
    let m : ℤ := diazQuadResultant x₁ y₁
    have h1 : -25 ≤ m ∧ m ≤ 25 ↔ -25 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 25 := by
      constructor
      · rintro ⟨a, b⟩
        exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
      · rintro ⟨a, b⟩
        exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    change |m| ≤ 25 ↔ |diazQuadResultant (x₁ : ℝ) (y₁ : ℝ)| ≤ 25
    have hmap : diazQuadResultant (x₁ : ℝ) (y₁ : ℝ) = (m : ℝ) := by
      simpa [m] using (map_diazQuadResultant (Int.castRingHom ℝ) x₁ y₁).symm
    rw [hmap, abs_le, abs_le]
    exact h1
  rw [hcast, and_assoc]

/-- There are $27$ integer solutions $(x_1, y_1) \in [-4, 4]^2$ to the inhomogeneous quintic
inequality. -/
theorem diazInhomSolutions_card : diazInhomSolutions.card = 27 := by decide

/-- Finite set of integer pairs $(x_2, y_2) \in [-2, 2]^2$ solving the homogeneous quintic Thue
inequality $|F(x_2, y_2)| \le 25 / (\sqrt{2})^5$. -/
def diazHomSolutions : Finset (ℤ × ℤ) :=
  (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
    (fun p ↦ (diazHomForm p.1 p.2) ^ 2 * 32 ≤ 625)

/-- Definitional unfolding of `diazHomSolutions`. -/
theorem diazHomSolutions_def :
    diazHomSolutions =
      (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
        (fun p ↦ (diazHomForm p.1 p.2) ^ 2 * 32 ≤ 625) := by
  rfl

/-- Membership in `diazHomSolutions` characterized via the real-root product of `diazPoly`. -/
theorem mem_diazHomSolutions_iff {α : Fin 5 → ℝ}
    (hprod_eq : diazPoly.map (Int.castRingHom ℝ) = ∏ j : Fin 5, (X - C (α j)))
    (x₂ y₂ : ℤ) :
    (x₂, y₂) ∈ diazHomSolutions ↔
      x₂ ∈ Finset.Icc (-2) 2 ∧ y₂ ∈ Finset.Icc (-2) 2 ∧
        |∏ j : Fin 5, ((x₂ : ℝ) - α j * (y₂ : ℝ))| ≤ 25 / (Real.sqrt 2) ^ 5 := by
  rw [diazHomSolutions_def, Finset.mem_filter, Finset.mem_product, diazHom_ineq_iff hprod_eq,
    and_assoc]

/-- There are $11$ integer solutions $(x_2, y_2) \in [-2, 2]^2$ to the homogeneous quintic Thue
inequality. -/
theorem diazHomSolutions_card : diazHomSolutions.card = 11 := by decide

private def diazResultantPred (p : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  let z : QuadraticAlgebra ℤ (-2) 0 := diazQuadResultant ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩
  decide (z.re ^ 2 + 2 * z.im ^ 2 ≤ 625)

/-- Finite set of coordinate tuples $((x_1, y_1), (x_2, y_2))$ with $(x_1, y_1) \in [-4, 4]^2$ and
$(x_2, y_2) \in [-2, 2]^2$ solving the relative resultant inequality
$|\mathrm{Res}_M(f, X^2 - (y_1 + i\sqrt{2} y_2) X + (x_1 + i\sqrt{2} x_2))| \le 25$. -/
def diazResultantSolutions : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (diazInhomSolutions ×ˢ diazHomSolutions).filter (fun p ↦ diazResultantPred p)

/-- Definitional unfolding of `diazResultantSolutions`. -/
theorem diazResultantSolutions_def :
    diazResultantSolutions =
      (diazInhomSolutions ×ˢ diazHomSolutions).filter
        (fun p ↦
          let z : QuadraticAlgebra ℤ (-2) 0 := diazQuadResultant ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩
          decide (z.re ^ 2 + 2 * z.im ^ 2 ≤ 625)) := by
  rfl

/-- `diazResultantSolutions` captures every solution of $|\mathrm{Res}_M(f, X^2 - Y X + X)| \le 25$
in the full coordinate box $x_1, y_1 \in [-4, 4]$, $x_2, y_2 \in [-2, 2]$ (without pre-filtering
the candidate pairs, thanks to the real-and-imaginary-part reduction). -/
theorem mem_diazResultantSolutions_iff (x₁ y₁ x₂ y₂ : ℤ) :
    ((x₁, y₁), (x₂, y₂)) ∈ diazResultantSolutions ↔
      x₁ ∈ Finset.Icc (-4) 4 ∧ y₁ ∈ Finset.Icc (-4) 4 ∧
      x₂ ∈ Finset.Icc (-2) 2 ∧ y₂ ∈ Finset.Icc (-2) 2 ∧
      ‖imagQuadEmbed 2 (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)
          ((diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).resultant
            (X ^ 2 - C (mkIntMod4Eq12 y₁ y₂) * X + C (mkIntMod4Eq12 x₁ x₂))))‖ ≤ 25 := by
  obtain ⟨α, -, -, -, -, hprod_eq⟩ := diazPoly_has_five_real_roots
  rw [diazResultantSolutions_def, Finset.mem_filter, Finset.mem_product,
    mem_diazInhomSolutions_iff hprod_eq, mem_diazHomSolutions_iff hprod_eq]
  have hpred : decide
      (let z : QuadraticAlgebra ℤ (-2) 0 := diazQuadResultant ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
       z.re ^ 2 + 2 * z.im ^ 2 ≤ 625) = true ↔
      ‖imagQuadEmbed 2 (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)
          ((diazPoly.map (algebraMap ℤ (𝓞 (ImagQuadField 2)))).resultant
            (X ^ 2 - C (mkIntMod4Eq12 y₁ y₂) * X + C (mkIntMod4Eq12 x₁ x₂))))‖ ≤ 25 := by
    rw [diazResultant_norm_le_25_iff]
    simp
  rw [hpred]
  constructor
  · rintro ⟨⟨⟨hx₁, hy₁, _⟩, ⟨hx₂, hy₂, _⟩⟩, hres⟩
    exact ⟨hx₁, hy₁, hx₂, hy₂, hres⟩
  · rintro ⟨hx₁, hy₁, hx₂, hy₂, hres⟩
    obtain ⟨h1, h2⟩ := diazExample_resultant_implies_inhom_and_hom hprod_eq hres
    exact ⟨⟨⟨hx₁, hy₁, h1⟩, ⟨hx₂, hy₂, h2⟩⟩, hres⟩

/-- Exact count of small solutions: there are $39$ coordinate tuples
$((x_1, y_1), (x_2, y_2)) \in [-4, 4]^2 \times [-2, 2]^2$ satisfying
$|\mathrm{Res}_M(f, t^2 - (y_1 + i\sqrt{2} y_2) t + (x_1 + i\sqrt{2} x_2))| \le 25$. -/
theorem diazResultantSolutions_card : diazResultantSolutions.card = 39 := by
  let homNeg : Finset (ℤ × ℤ) := diazHomSolutions.filter (fun q ↦ q.1 ≤ 0)
  let homPos : Finset (ℤ × ℤ) := diazHomSolutions.filter (fun q ↦ ¬ q.1 ≤ 0)
  have hsplit_hom : diazHomSolutions = homNeg ∪ homPos :=
    (Finset.filter_union_filter_not_eq (fun q : ℤ × ℤ ↦ q.1 ≤ 0) diazHomSolutions).symm
  have hdisj_hom : Disjoint homNeg homPos :=
    Finset.disjoint_filter_filter_not diazHomSolutions diazHomSolutions (fun q : ℤ × ℤ ↦ q.1 ≤ 0)
  have hpart : diazResultantSolutions =
      ((diazInhomSolutions ×ˢ homNeg).filter (fun p ↦ diazResultantPred p)) ∪
        ((diazInhomSolutions ×ˢ homPos).filter (fun p ↦ diazResultantPred p)) := by
    rw [diazResultantSolutions, hsplit_hom, Finset.product_union, Finset.filter_union]
  have hdisj : Disjoint
      ((diazInhomSolutions ×ˢ homNeg).filter (fun p ↦ diazResultantPred p))
      ((diazInhomSolutions ×ˢ homPos).filter (fun p ↦ diazResultantPred p)) := by
    refine Finset.disjoint_filter_filter ?_
    exact Finset.disjoint_product.mpr (Or.inr hdisj_hom)
  have hcard1 : ((diazInhomSolutions ×ˢ homNeg).filter (fun p ↦ diazResultantPred p)).card = 34 :=
    by decide
  have hcard2 : ((diazInhomSolutions ×ˢ homPos).filter (fun p ↦ diazResultantPred p)).card = 5 :=
    by decide
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]

end DiazExample

end Papers.arxiv_2102_09942
