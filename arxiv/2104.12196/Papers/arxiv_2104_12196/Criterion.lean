module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.NumberTheory.SiegelShidlovsky.Defs

/-!
# Lindemann's Theorem and the Rational-Function Transcendence Criterion

This module formalizes the first two foundational ingredients of Kolbergization in Labib Haddad's
`arXiv:2104.12196` (`main.tex`, lines 176–192):

1. **Lindemann's theorem for $x = t e^{-t}$**: transcendence of $t e^{-t}$ when $t$ is nonzero and
   algebraic over $\mathbb{Q}$, its contrapositive for $t$ when $x = t e^{-t}$ is nonzero and
   algebraic over $\mathbb{Q}$, and the real Lambert $W$ inversion $-W_0(-x)$.
2. **Algebraic closure and rational-power bridges**: invariance of algebraicity and transcendence
   under passing between $\mathbb{Q}$ and `algebraicClosure ℚ ℂ` / `algebraicClosure ℚ ℝ`, and
   algebraicity of rational powers $x^r$ ($r \in \mathbb{Q}$) of nonzero algebraic numbers.
3. **Rational function evaluation and Haddad's exceptional set**: `RatFunc.eval` via
   `RatFunc.liftAlgHom` at any transcendental point, and the exceptional set
   `monomialExceptionalSet` of integers $n \in \mathbb{Z}$ for which $X^n g$ is constant.
4. **The transcendence criterion and Erratum 1 counterexamples**: the algebraic degree-coprimality
   lemma over arbitrary fields (`eq_one_and_mem_monomialExceptionalSet_of_zpow_mul_pow_eq_C`), the
   repaired transcendence criteria for $t^r g(t)$ and $e^{r t} g(t)$ over
   $\overline{\mathbb{Q}} = \mathrm{algebraicClosure}\ \mathbb{Q}\ \mathbb{C}$ (and over
   $\mathbb{R}$ for $t > 0$), together with compiling counterexamples for the two discrepancies
   at `main.tex` line 186.

## Main declarations

* `Papers.arxiv_2104_12196.complex_transcendental_mul_exp_neg_of_isAlgebraic`,
  `Papers.arxiv_2104_12196.complex_transcendental_of_mul_exp_neg_isAlgebraic`,
  `Papers.arxiv_2104_12196.real_transcendental_mul_exp_neg_of_isAlgebraic`,
  `Papers.arxiv_2104_12196.real_transcendental_of_mul_exp_neg_isAlgebraic`,
  `Papers.arxiv_2104_12196.real_transcendental_neg_lambertW_neg`: Lindemann's theorem for
  $x = t e^{-t}$ and its inversion via `Real.lambertW`.
* `Papers.arxiv_2104_12196.complex_isAlgebraic_algebraicClosure_iff`,
  `Papers.arxiv_2104_12196.complex_transcendental_algebraicClosure_iff`,
  `Papers.arxiv_2104_12196.real_isAlgebraic_algebraicClosure_iff`,
  `Papers.arxiv_2104_12196.real_transcendental_algebraicClosure_iff`,
  `Papers.arxiv_2104_12196.complex_cpow_ratCast_ne_zero`,
  `Papers.arxiv_2104_12196.complex_cpow_ratCast_pow_den`,
  `Papers.arxiv_2104_12196.complex_isAlgebraic_cpow_of_isAlgebraic`,
  `Papers.arxiv_2104_12196.real_isAlgebraic_rpow_of_isAlgebraic`: algebraicity transfers for
  `algebraicClosure ℚ ℂ` / `algebraicClosure ℚ ℝ` and rational powers.
* `Papers.arxiv_2104_12196.ratFunc_evalAlgHom`,
  `Papers.arxiv_2104_12196.ratFunc_evalAlgHom_apply`,
  `Papers.arxiv_2104_12196.ratFunc_aeval_denom_ne_zero_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_add_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_sub_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_mul_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_div_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_pow_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_zpow_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_sum_of_transcendental`,
  `Papers.arxiv_2104_12196.ratFunc_eval_ne_zero_of_transcendental`: evaluation of rational
  functions via `RatFunc.eval` and algebra homomorphism properties at transcendental points.
* `Papers.arxiv_2104_12196.monomialExceptionalSet`,
  `Papers.arxiv_2104_12196.monomialExceptionalSet_def`,
  `Papers.arxiv_2104_12196.mem_monomialExceptionalSet_iff`,
  `Papers.arxiv_2104_12196.monomialExceptionalSet_zero`,
  `Papers.arxiv_2104_12196.mem_monomialExceptionalSet_iff_eq_C_mul_zpow`,
  `Papers.arxiv_2104_12196.subsingleton_monomialExceptionalSet`,
  `Papers.arxiv_2104_12196.not_mem_monomialExceptionalSet_of_pos_of_eval_zero_denom_ne_zero`:
  Haddad's exceptional set $E(g) = \{n \in \mathbb{Z} \mid \exists c,\, X^n g = C(c)\}$.
* `Papers.arxiv_2104_12196.eq_one_and_mem_monomialExceptionalSet_of_zpow_mul_pow_eq_C`,
  `Papers.arxiv_2104_12196.complex_transcendental_cpow_mul_eval`,
  `Papers.arxiv_2104_12196.complex_transcendental_exp_mul_eval_of_mul_exp_neg`,
  `Papers.arxiv_2104_12196.real_transcendental_rpow_mul_eval`,
  `Papers.arxiv_2104_12196.not_transcendental_cpow_mul_eval_ratCast_counterexample`,
  `Papers.arxiv_2104_12196.not_transcendental_cpow_mul_eval_zero_ratFunc_counterexample`:
  repaired transcendence criteria and Erratum 1 counterexamples.

## Source correspondence

* `main.tex`, Section *Le théorème de Lindemann* (lines 176–179):
  `complex_transcendental_mul_exp_neg_of_isAlgebraic`,
  `complex_transcendental_of_mul_exp_neg_isAlgebraic`,
  `real_transcendental_mul_exp_neg_of_isAlgebraic`,
  `real_transcendental_of_mul_exp_neg_isAlgebraic`,
  `real_transcendental_neg_lambertW_neg`.
* `main.tex`, Section *Le critère de transcendance* (lines 182–191):
  `monomialExceptionalSet`,
  `eq_one_and_mem_monomialExceptionalSet_of_zpow_mul_pow_eq_C`,
  `complex_transcendental_cpow_mul_eval`,
  `complex_transcendental_exp_mul_eval_of_mul_exp_neg`,
  `real_transcendental_rpow_mul_eval`.

## Formalization Notes

1. `main.tex` line 186 (`arXiv:2104.12196`): the criterion concludes that $t^r g(r)$ is
   transcendental and omits the hypothesis $g \ne 0$. Both discrepancies are refuted by compiling
   counterexamples (`not_transcendental_cpow_mul_eval_ratCast_counterexample` with
   $g = X + 1$, $r = 0$, $t = e$, and
   `not_transcendental_cpow_mul_eval_zero_ratFunc_counterexample` with $g = 0$, $r = 1/2$,
   $t = e$), and repaired with $g \ne 0$ and $t^r g(t)$ in
   `complex_transcendental_cpow_mul_eval`, `complex_transcendental_exp_mul_eval_of_mul_exp_neg`,
   and `real_transcendental_rpow_mul_eval`.
-/

namespace Papers.arxiv_2104_12196

@[expose] public section

noncomputable section

open scoped RatFunc Polynomial

section Lindemann

/-- **Lindemann's theorem for $x = t e^{-t}$**: for every nonzero complex number $t$ algebraic
over $\mathbb{Q}$, $t \exp(-t)$ is transcendental over $\mathbb{Q}$. -/
theorem complex_transcendental_mul_exp_neg_of_isAlgebraic {t : ℂ} (ht0 : t ≠ 0)
    (ht : IsAlgebraic ℚ t) :
    Transcendental ℚ (t * Complex.exp (-t)) := by
  intro hx
  have hexp_eq : Complex.exp (-t) = (t * Complex.exp (-t)) * t⁻¹ := by
    rw [mul_comm t, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
  have hexp_alg : IsAlgebraic ℚ (Complex.exp (-t)) := hexp_eq ▸ hx.mul ht.inv
  exact Complex.transcendental_rat_exp_of_isAlgebraic (neg_ne_zero.mpr ht0) ht.neg hexp_alg

/-- **Converse Lindemann criterion for $x = t e^{-t}$**: if $t \exp(-t)$ is nonzero and algebraic
over $\mathbb{Q}$, then $t$ is transcendental over $\mathbb{Q}$. -/
theorem complex_transcendental_of_mul_exp_neg_isAlgebraic {t : ℂ}
    (hx0 : t * Complex.exp (-t) ≠ 0) (hx : IsAlgebraic ℚ (t * Complex.exp (-t))) :
    Transcendental ℚ t :=
  fun ht ↦ complex_transcendental_mul_exp_neg_of_isAlgebraic (left_ne_zero_of_mul hx0) ht hx

/-- **Real Lindemann theorem for $x = t e^{-t}$**: for every nonzero real number $t$ algebraic
over $\mathbb{Q}$, $t \exp(-t)$ is transcendental over $\mathbb{Q}$. -/
theorem real_transcendental_mul_exp_neg_of_isAlgebraic {t : ℝ} (ht0 : t ≠ 0)
    (ht : IsAlgebraic ℚ t) :
    Transcendental ℚ (t * Real.exp (-t)) := by
  intro hx
  have hexp_eq : Real.exp (-t) = (t * Real.exp (-t)) * t⁻¹ := by
    rw [mul_comm t, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
  have hexp_alg : IsAlgebraic ℚ (Real.exp (-t)) := hexp_eq ▸ hx.mul ht.inv
  exact Real.transcendental_rat_exp_of_isAlgebraic (neg_ne_zero.mpr ht0) ht.neg hexp_alg

/-- **Real converse Lindemann criterion for $x = t e^{-t}$**: if $t \exp(-t)$ is nonzero and
algebraic over $\mathbb{Q}$, then $t$ is transcendental over $\mathbb{Q}$. -/
theorem real_transcendental_of_mul_exp_neg_isAlgebraic {t : ℝ} (hx0 : t * Real.exp (-t) ≠ 0)
    (hx : IsAlgebraic ℚ (t * Real.exp (-t))) : Transcendental ℚ t :=
  fun ht ↦ real_transcendental_mul_exp_neg_of_isAlgebraic (left_ne_zero_of_mul hx0) ht hx

/-- **Transcendence of the Lambert $W$ inversion $-W_0(-x)$**: for every nonzero algebraic real
number $x \le e^{-1}$, $-W_0(-x)$ solves $t e^{-t} = x$ and is therefore transcendental over
$\mathbb{Q}$. -/
theorem real_transcendental_neg_lambertW_neg {x : ℝ} (hx0 : x ≠ 0) (hx_bound : x ≤ Real.exp (-1))
    (hx : IsAlgebraic ℚ x) : Transcendental ℚ (-Real.lambertW (-x)) := by
  have hmul : Real.lambertW (-x) * Real.exp (Real.lambertW (-x)) = -x :=
    Real.lambertW_mul_exp (neg_le_neg hx_bound)
  have hrel : (-Real.lambertW (-x)) * Real.exp (-(-Real.lambertW (-x))) = x := by
    rw [neg_neg, neg_mul, hmul, neg_neg]
  exact real_transcendental_of_mul_exp_neg_isAlgebraic (hrel.symm ▸ hx0) (hrel.symm ▸ hx)

end Lindemann

section AlgebraicBridges

/-- Integer powers of algebraic elements over any base field `K` remain algebraic over `K`. -/
theorem isAlgebraic_zpow {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : IsAlgebraic K x) (n : ℤ) : IsAlgebraic K (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hx.pow m
  · simpa using (hx.pow m).inv

/-- A complex number is algebraic over `algebraicClosure ℚ ℂ` if and only if it is algebraic over
$\mathbb{Q}$. -/
theorem complex_isAlgebraic_algebraicClosure_iff {z : ℂ} :
    IsAlgebraic (algebraicClosure ℚ ℂ) z ↔ IsAlgebraic ℚ z :=
  (Algebra.IsAlgebraic.isAlgebraic_iff ℚ (algebraicClosure ℚ ℂ)).symm

/-- A complex number is transcendental over `algebraicClosure ℚ ℂ` if and only if it is
transcendental over $\mathbb{Q}$. -/
theorem complex_transcendental_algebraicClosure_iff {z : ℂ} :
    Transcendental (algebraicClosure ℚ ℂ) z ↔ Transcendental ℚ z :=
  (Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ ℂ)).symm

/-- For every nonzero $x \in \mathbb{C}$ and $r \in \mathbb{Q}$, $x^r \ne 0$. -/
theorem complex_cpow_ratCast_ne_zero {x : ℂ} (hx0 : x ≠ 0) (r : ℚ) : x ^ (r : ℂ) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl hx0)

/-- Denominator-clearing power identity for rational complex powers: $(x^r)^{\mathrm{den}(r)} =
x^{\mathrm{num}(r)}$ for any nonzero $x \in \mathbb{C}$ and $r \in \mathbb{Q}$. -/
theorem complex_cpow_ratCast_pow_den {x : ℂ} (hx0 : x ≠ 0) (r : ℚ) :
    (x ^ (r : ℂ)) ^ r.den = x ^ r.num := by
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.exp_nat_mul]
  have hq : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by exact_mod_cast r.den_mul_eq_num
  have hmul : (r.den : ℂ) * (Complex.log x * (r : ℂ)) = (r.num : ℂ) * Complex.log x := by
    rw [mul_left_comm, hq, mul_comm]
  rw [hmul, Complex.exp_int_mul, Complex.exp_log hx0]

/-- Rational powers of nonzero algebraic complex numbers are algebraic over $\mathbb{Q}$. -/
theorem complex_isAlgebraic_cpow_of_isAlgebraic {x : ℂ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x)
    (r : ℚ) : IsAlgebraic ℚ (x ^ (r : ℂ)) := by
  refine IsAlgebraic.of_pow r.den_pos ?_
  rw [complex_cpow_ratCast_pow_den hx0 r]
  exact isAlgebraic_zpow hx r.num

/-- A real number is algebraic over `algebraicClosure ℚ ℝ` if and only if it is algebraic over
$\mathbb{Q}$. -/
theorem real_isAlgebraic_algebraicClosure_iff {x : ℝ} :
    IsAlgebraic (algebraicClosure ℚ ℝ) x ↔ IsAlgebraic ℚ x :=
  (Algebra.IsAlgebraic.isAlgebraic_iff ℚ (algebraicClosure ℚ ℝ)).symm

/-- A real number is transcendental over `algebraicClosure ℚ ℝ` if and only if it is
transcendental over $\mathbb{Q}$. -/
theorem real_transcendental_algebraicClosure_iff {x : ℝ} :
    Transcendental (algebraicClosure ℚ ℝ) x ↔ Transcendental ℚ x :=
  (Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ ℝ)).symm

/-- Rational powers of positive algebraic real numbers are algebraic over $\mathbb{Q}$. -/
theorem real_isAlgebraic_rpow_of_isAlgebraic {x : ℝ} (hx0 : 0 < x) (hx : IsAlgebraic ℚ x)
    (r : ℚ) : IsAlgebraic ℚ (x ^ (r : ℝ)) := by
  refine IsAlgebraic.of_pow r.den_pos ?_
  have hpow : (x ^ (r : ℝ)) ^ r.den = x ^ r.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    have hq : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
      rw [mul_comm]
      exact_mod_cast r.den_mul_eq_num
    rw [hq, Real.rpow_intCast]
  rw [hpow]
  exact isAlgebraic_zpow hx r.num

end AlgebraicBridges

section RatFuncEval

open Polynomial

universe u

private lemma ratFunc_eval_eq_aeval_div {K L : Type u} [Field K] [Field L] [Algebra K L]
    (g : K⟮X⟯) (z : L) :
    RatFunc.eval (algebraMap K L) z g = Polynomial.aeval z g.num / Polynomial.aeval z g.denom := by
  simp only [RatFunc.eval, Polynomial.aeval_def]

/-- Evaluation at a transcendental element `z : L` over `K` as a `K`-algebra homomorphism
`K⟮X⟯ →ₐ[K] L`. -/
def ratFunc_evalAlgHom {K L : Type*} [Field K] [Field L] [Algebra K L] {z : L}
    (hz : Transcendental K z) : K⟮X⟯ →ₐ[K] L :=
  RatFunc.liftAlgHom (Polynomial.aeval z)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp hz))

/-- Applying `ratFunc_evalAlgHom hz` agrees with `RatFunc.eval (algebraMap K L) z`. -/
theorem ratFunc_evalAlgHom_apply {K L : Type u} [Field K] [Field L] [Algebra K L] {z : L}
    (hz : Transcendental K z) (g : K⟮X⟯) :
    ratFunc_evalAlgHom hz g = RatFunc.eval (algebraMap K L) z g := by
  rw [ratFunc_evalAlgHom, RatFunc.liftAlgHom_apply, ratFunc_eval_eq_aeval_div]

/-- At a transcendental point `z : L` over `K`, the denominator of any rational function
`g : K⟮X⟯` evaluates to a nonzero value. -/
theorem ratFunc_aeval_denom_ne_zero_of_transcendental {K L : Type*} [Field K] [Field L]
    [Algebra K L] {z : L} (hz : Transcendental K z) (g : K⟮X⟯) :
    Polynomial.aeval z g.denom ≠ 0 :=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr (RatFunc.denom_ne_zero g)

/-- Negation commutes unconditionally with `RatFunc.eval (algebraMap K L) z`. -/
theorem ratFunc_eval_neg {K L : Type u} [Field K] [Field L] [Algebra K L] (g : K⟮X⟯) (z : L) :
    RatFunc.eval (algebraMap K L) z (-g) = -RatFunc.eval (algebraMap K L) z g := by
  have hd : (-g).denom = g.denom := by
    have hd1 : g.denom ∣ (-g).denom := by
      have h : g.denom ∣ (-g.num) * (-g).denom := by
        rw [← RatFunc.num_denom_neg g]
        exact dvd_mul_left _ _
      exact (g.isCoprime_num_denom.symm.neg_right).dvd_of_dvd_mul_left h
    have hd2 : (-g).denom ∣ g.denom := by
      have h : (-g).denom ∣ (-g).num * g.denom := by
        rw [RatFunc.num_denom_neg g]
        exact dvd_mul_left _ _
      exact (-g).isCoprime_num_denom.symm.dvd_of_dvd_mul_left h
    exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (-g))
      (RatFunc.monic_denom g) (associated_of_dvd_dvd hd2 hd1)
  have hn : (-g).num = -g.num := by
    have h := RatFunc.num_denom_neg g
    rw [hd] at h
    exact mul_right_cancel₀ (RatFunc.denom_ne_zero g) h
  rw [ratFunc_eval_eq_aeval_div, ratFunc_eval_eq_aeval_div, hn, hd, map_neg, neg_div]

/-- Addition commutes with `RatFunc.eval (algebraMap K L) z` at a transcendental point. -/
theorem ratFunc_eval_add_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) (g₁ g₂ : K⟮X⟯) :
    RatFunc.eval (algebraMap K L) z (g₁ + g₂) =
      RatFunc.eval (algebraMap K L) z g₁ + RatFunc.eval (algebraMap K L) z g₂ := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_add]

/-- Subtraction commutes with `RatFunc.eval (algebraMap K L) z` at a transcendental point. -/
theorem ratFunc_eval_sub_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) (g₁ g₂ : K⟮X⟯) :
    RatFunc.eval (algebraMap K L) z (g₁ - g₂) =
      RatFunc.eval (algebraMap K L) z g₁ - RatFunc.eval (algebraMap K L) z g₂ := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_sub]

/-- Multiplication commutes with `RatFunc.eval (algebraMap K L) z` at a transcendental point. -/
theorem ratFunc_eval_mul_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) (g₁ g₂ : K⟮X⟯) :
    RatFunc.eval (algebraMap K L) z (g₁ * g₂) =
      RatFunc.eval (algebraMap K L) z g₁ * RatFunc.eval (algebraMap K L) z g₂ := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_mul]

/-- Division commutes with `RatFunc.eval (algebraMap K L) z` at a transcendental point. -/
theorem ratFunc_eval_div_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) (g₁ g₂ : K⟮X⟯) :
    RatFunc.eval (algebraMap K L) z (g₁ / g₂) =
      RatFunc.eval (algebraMap K L) z g₁ / RatFunc.eval (algebraMap K L) z g₂ := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_div₀]

/-- Natural-number powers commute with `RatFunc.eval (algebraMap K L) z` at a transcendental
point. -/
theorem ratFunc_eval_pow_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) (g : K⟮X⟯) (n : ℕ) :
    RatFunc.eval (algebraMap K L) z (g ^ n) = RatFunc.eval (algebraMap K L) z g ^ n := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_pow]

/-- Integer powers commute with `RatFunc.eval (algebraMap K L) z` at a transcendental point. -/
theorem ratFunc_eval_zpow_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) (g : K⟮X⟯) (n : ℤ) :
    RatFunc.eval (algebraMap K L) z (g ^ n) = RatFunc.eval (algebraMap K L) z g ^ n := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_zpow₀]

/-- Finite sums commute with `RatFunc.eval (algebraMap K L) z` at a transcendental point. -/
theorem ratFunc_eval_sum_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) {ι : Type*} (s : Finset ι) (f : ι → K⟮X⟯) :
    RatFunc.eval (algebraMap K L) z (∑ i ∈ s, f i) =
      ∑ i ∈ s, RatFunc.eval (algebraMap K L) z (f i) := by
  simp only [← ratFunc_evalAlgHom_apply hz, map_sum]

/-- A nonzero rational function `g : K⟮X⟯` evaluates to a nonzero value at any transcendental
point `z : L` over `K`. -/
theorem ratFunc_eval_ne_zero_of_transcendental {K L : Type u} [Field K] [Field L] [Algebra K L]
    {z : L} (hz : Transcendental K z) {g : K⟮X⟯} (hg : g ≠ 0) :
    RatFunc.eval (algebraMap K L) z g ≠ 0 := by
  rw [← ratFunc_evalAlgHom_apply hz]
  exact (map_ne_zero (ratFunc_evalAlgHom hz)).mpr hg

/-- Haddad's exceptional set $E(g) \subseteq \mathbb{Z}$ for a rational function `g : K⟮X⟯`: the
integers $n \in \mathbb{Z}$ for which $X^n g$ is a constant rational function `RatFunc.C c`. -/
def monomialExceptionalSet {K : Type*} [Field K] (g : K⟮X⟯) : Set ℤ :=
  {n : ℤ | ∃ c : K, (RatFunc.X : K⟮X⟯) ^ n * g = RatFunc.C c}

/-- Definitional unfolding of `monomialExceptionalSet`. -/
theorem monomialExceptionalSet_def {K : Type*} [Field K] (g : K⟮X⟯) :
    monomialExceptionalSet g = {n : ℤ | ∃ c : K, (RatFunc.X : K⟮X⟯) ^ n * g = RatFunc.C c} :=
  rfl

@[simp, grind =]
theorem mem_monomialExceptionalSet_iff {K : Type*} [Field K] {g : K⟮X⟯} {n : ℤ} :
    n ∈ monomialExceptionalSet g ↔ ∃ c : K, (RatFunc.X : K⟮X⟯) ^ n * g = RatFunc.C c :=
  Iff.rfl

@[simp]
theorem monomialExceptionalSet_zero {K : Type*} [Field K] :
    monomialExceptionalSet (0 : K⟮X⟯) = Set.univ := by
  ext n
  simp only [mem_monomialExceptionalSet_iff, mul_zero, Set.mem_univ, iff_true]
  exact ⟨0, by simp⟩

/-- Characterization of `monomialExceptionalSet` in monomial form: $n \in E(g)$ if and only if
$g = C(c) X^{-n}$ for some $c \in K$. -/
theorem mem_monomialExceptionalSet_iff_eq_C_mul_zpow {K : Type*} [Field K] {g : K⟮X⟯}
    {n : ℤ} :
    n ∈ monomialExceptionalSet g ↔ ∃ c : K, g = RatFunc.C c * (RatFunc.X : K⟮X⟯) ^ (-n) := by
  rw [mem_monomialExceptionalSet_iff]
  refine exists_congr fun c ↦ ?_
  have hXn : (RatFunc.X : K⟮X⟯) ^ n ≠ 0 := zpow_ne_zero n RatFunc.X_ne_zero
  constructor
  · intro h
    calc g = ((RatFunc.X : K⟮X⟯) ^ n)⁻¹ * ((RatFunc.X : K⟮X⟯) ^ n * g) := by
          rw [← mul_assoc, inv_mul_cancel₀ hXn, one_mul]
      _ = RatFunc.C c * (RatFunc.X : K⟮X⟯) ^ (-n) := by
          rw [h, zpow_neg, mul_comm]
  · intro h
    calc (RatFunc.X : K⟮X⟯) ^ n * g
        = RatFunc.C c * ((RatFunc.X : K⟮X⟯) ^ n * (RatFunc.X : K⟮X⟯) ^ (-n)) := by
            rw [h]; ring
      _ = RatFunc.C c := by
            rw [← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one]

private lemma zpow_X_eq_C_imp_eq_zero {K : Type*} [Field K] {k : ℤ} {a : K}
    (h : (RatFunc.X : K⟮X⟯) ^ k = RatFunc.C a) : k = 0 := by
  have hnat : ∀ (m : ℕ) (b : K), (RatFunc.X : K⟮X⟯) ^ m = RatFunc.C b → m = 0 := by
    intro m b hm
    rw [← RatFunc.algebraMap_X, ← map_pow, ← RatFunc.algebraMap_C] at hm
    have hp : (Polynomial.X : K[X]) ^ m = Polynomial.C b := RatFunc.algebraMap_injective K hm
    have hdeg := congr_arg Polynomial.natDegree hp
    simpa using hdeg
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simp [hnat m a (by simpa using h)]
  · have hne : (RatFunc.X : K⟮X⟯) ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    have ha : a ≠ 0 := by
      intro ha0
      apply hne
      rw [h, ha0, map_zero]
    have hinv : (RatFunc.X : K⟮X⟯) ^ m = RatFunc.C a⁻¹ := by
      have h1 : ((RatFunc.X : K⟮X⟯) ^ (-(m : ℤ)))⁻¹ = (RatFunc.C a)⁻¹ := congrArg (·⁻¹) h
      simpa [zpow_neg, map_inv₀] using h1
    simp [hnat m a⁻¹ hinv]

/-- For any nonzero rational function `g : K⟮X⟯`, its exceptional set `monomialExceptionalSet g`
has at most one element. -/
theorem subsingleton_monomialExceptionalSet {K : Type*} [Field K] {g : K⟮X⟯} (hg : g ≠ 0) :
    (monomialExceptionalSet g).Subsingleton := by
  intro m hm n hn
  rw [mem_monomialExceptionalSet_iff] at hm hn
  obtain ⟨c₁, hc₁⟩ := hm
  obtain ⟨c₂, hc₂⟩ := hn
  have hXn : (RatFunc.X : K⟮X⟯) ^ n ≠ 0 := zpow_ne_zero n RatFunc.X_ne_zero
  have hc₂0 : c₂ ≠ 0 := by
    intro h0
    apply mul_ne_zero hXn hg
    rw [hc₂, h0, map_zero]
  have hpow : (RatFunc.X : K⟮X⟯) ^ (m - n) = RatFunc.C (c₁ / c₂) := by
    have hmul : (RatFunc.X : K⟮X⟯) ^ (m - n) * RatFunc.C c₂ = RatFunc.C c₁ := by
      calc (RatFunc.X : K⟮X⟯) ^ (m - n) * RatFunc.C c₂
          = (RatFunc.X : K⟮X⟯) ^ (m - n) * ((RatFunc.X : K⟮X⟯) ^ n * g) := by rw [hc₂]
        _ = ((RatFunc.X : K⟮X⟯) ^ (m - n) * (RatFunc.X : K⟮X⟯) ^ n) * g := by rw [mul_assoc]
        _ = (RatFunc.X : K⟮X⟯) ^ m * g := by
              rw [← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel]
        _ = RatFunc.C c₁ := hc₁
    have hCc₂ : (RatFunc.C c₂ : K⟮X⟯) ≠ 0 := by simpa using RatFunc.C_injective.ne hc₂0
    rw [map_div₀]
    exact eq_div_of_mul_eq hCc₂ hmul
  exact sub_eq_zero.mp (zpow_X_eq_C_imp_eq_zero hpow)

/-- If `g : K⟮X⟯` is nonzero and `g.denom` does not vanish at `0`, then no positive integer lies
in `monomialExceptionalSet g`. -/
theorem not_mem_monomialExceptionalSet_of_pos_of_eval_zero_denom_ne_zero {K : Type*} [Field K]
    {g : K⟮X⟯} (hg : g ≠ 0) (hd0 : g.denom.eval 0 ≠ 0) {n : ℤ} (hn : 0 < n) :
    n ∉ monomialExceptionalSet g := by
  intro hmem
  rw [mem_monomialExceptionalSet_iff] at hmem
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn.le⟩
  have hm0 : 0 < m := by exact_mod_cast hn
  have hc0 : c ≠ 0 := by
    intro h0
    apply mul_ne_zero (zpow_ne_zero (m : ℤ) RatFunc.X_ne_zero) hg
    rw [hc, h0, map_zero]
  have hdiv : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * g.num) /
      algebraMap K[X] K⟮X⟯ g.denom = algebraMap K[X] K⟮X⟯ (Polynomial.C c) := by
    calc algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * g.num) / algebraMap K[X] K⟮X⟯ g.denom
        = (RatFunc.X : K⟮X⟯) ^ (m : ℤ) *
            (algebraMap K[X] K⟮X⟯ g.num / algebraMap K[X] K⟮X⟯ g.denom) := by
            rw [map_mul, map_pow, RatFunc.algebraMap_X, zpow_natCast, mul_div_assoc']
      _ = (RatFunc.X : K⟮X⟯) ^ (m : ℤ) * g := by rw [RatFunc.num_div_denom]
      _ = RatFunc.C c := hc
      _ = algebraMap K[X] K⟮X⟯ (Polynomial.C c) := by rw [RatFunc.algebraMap_C]
  have hd_alg : algebraMap K[X] K⟮X⟯ g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have heq_alg : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * g.num) =
      algebraMap K[X] K⟮X⟯ (Polynomial.C c * g.denom) := by
    simpa only [map_mul] using (div_eq_iff hd_alg).mp hdiv
  have heq : Polynomial.X ^ m * g.num = Polynomial.C c * g.denom :=
    RatFunc.algebraMap_injective K heq_alg
  have heval := congr_arg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hm0.ne',
    zero_mul, Polynomial.eval_C] at heval
  exact hd0 ((mul_eq_zero.mp heval.symm).resolve_left hc0)

end RatFuncEval

section Criterion

open Polynomial

private lemma monic_eq_X_pow_of_dvd_X_pow {K : Type*} [Field K] :
    ∀ (d : ℕ) {P : K[X]} {N : ℕ}, P.natDegree = d → P.Monic → P ∣ Polynomial.X ^ N →
      P = Polynomial.X ^ P.natDegree := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P N hdeg hP hdvd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · rw [hdeg, pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero hP hdeg
    · have hX_dvd : Polynomial.X ∣ P := by
        by_contra hndvd
        have hcop : IsCoprime P (Polynomial.X ^ N) :=
          (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hndvd).symm.pow_right
        have hunit : IsUnit P := hcop.isUnit_of_dvd' dvd_rfl hdvd
        have hdeg0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
        omega
      obtain ⟨P₁, rfl⟩ := hX_dvd
      have hP₁_monic : P₁.Monic := Polynomial.monic_X.of_mul_monic_left hP
      have hP₁_ne : P₁ ≠ 0 := hP₁_monic.ne_zero
      have hP₁_deg : P₁.natDegree + 1 = d := by
        rw [← hdeg, Polynomial.natDegree_X_mul hP₁_ne]
      have hP₁_dvd : P₁ ∣ Polynomial.X ^ N := (dvd_mul_left P₁ Polynomial.X).trans hdvd
      have hP₁_eq : P₁ = Polynomial.X ^ P₁.natDegree :=
        ih P₁.natDegree (by omega) rfl hP₁_monic hP₁_dvd
      rw [Polynomial.natDegree_X_mul hP₁_ne]
      conv_lhs => rw [hP₁_eq]
      rw [pow_succ']

/-- **Algebraic key lemma for Haddad's transcendence criterion**: over any field `K`, if a
nonzero rational function `g : K⟮X⟯`, integers `p : ℤ`, `q : ℕ` with `0 < q` and
`Nat.Coprime p.natAbs q`, and a constant `a : K` satisfy `X ^ p * g ^ q = C a`, then `q = 1`
and `p ∈ monomialExceptionalSet g`. -/
theorem eq_one_and_mem_monomialExceptionalSet_of_zpow_mul_pow_eq_C {K : Type*} [Field K]
    {g : K⟮X⟯} (hg : g ≠ 0) {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    {a : K} (h : (RatFunc.X : K⟮X⟯) ^ p * g ^ q = RatFunc.C a) :
    q = 1 ∧ p ∈ monomialExceptionalSet g := by
  have ha0 : a ≠ 0 := by
    intro h0
    apply mul_ne_zero (zpow_ne_zero p RatFunc.X_ne_zero) (pow_ne_zero q hg)
    rw [h, h0, map_zero]
  set u : K[X] := g.num
  set v : K[X] := g.denom
  have hu0 : u ≠ 0 := RatFunc.num_ne_zero hg
  have hv_monic : v.Monic := RatFunc.monic_denom g
  have hv0 : v ≠ 0 := RatFunc.denom_ne_zero g
  have hcop_uv : IsCoprime u v := g.isCoprime_num_denom
  have hcop_pow : IsCoprime (u ^ q) (v ^ q) := hcop_uv.pow
  set c : K := u.leadingCoeff
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu0
  set u₀ : K[X] := Polynomial.C c⁻¹ * u
  have hu₀_monic : u₀.Monic := by
    simpa [u₀, c, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hu0
  have hu_eq : u = Polynomial.C c * u₀ := by
    dsimp [u₀]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1, one_mul]
  have hq_eq_one : q = 1 := by
    have hq_dvd : q ∣ p.natAbs := by
      rcases Int.eq_nat_or_neg p with ⟨m, hp_eq | hp_eq⟩
      · have hpm : p.natAbs = m := by rw [hp_eq, Int.natAbs_natCast]
        have hrat : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * u ^ q) /
            algebraMap K[X] K⟮X⟯ (v ^ q) = algebraMap K[X] K⟮X⟯ (Polynomial.C a) := by
          calc algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * u ^ q) / algebraMap K[X] K⟮X⟯ (v ^ q)
              = (RatFunc.X : K⟮X⟯) ^ p *
                  (algebraMap K[X] K⟮X⟯ u / algebraMap K[X] K⟮X⟯ v) ^ q := by
                  simp only [hp_eq, zpow_natCast, div_pow, map_mul, map_pow, RatFunc.algebraMap_X,
                    mul_div_assoc']
            _ = (RatFunc.X : K⟮X⟯) ^ p * g ^ q := by rw [RatFunc.num_div_denom]
            _ = RatFunc.C a := h
            _ = algebraMap K[X] K⟮X⟯ (Polynomial.C a) := by rw [RatFunc.algebraMap_C]
        have hpoly : Polynomial.X ^ m * u ^ q = Polynomial.C a * v ^ q := by
          apply RatFunc.algebraMap_injective K
          simpa only [map_mul] using
            (div_eq_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero q hv0))).mp hrat
        have hvq_dvd_Xm : v ^ q ∣ Polynomial.X ^ m := by
          have hvq_dvd_mul : v ^ q ∣ Polynomial.X ^ m * u ^ q := by
            rw [hpoly]
            exact dvd_mul_left _ _
          exact hcop_pow.symm.dvd_of_dvd_mul_right hvq_dvd_mul
        set dv : ℕ := v.natDegree
        have hv_eq : v = Polynomial.X ^ dv :=
          monic_eq_X_pow_of_dvd_X_pow dv rfl hv_monic
            ((dvd_pow_self v hq.ne').trans hvq_dvd_Xm)
        have hu₀_dvd : u₀ ∣ Polynomial.X ^ (dv * q) := by
          have hu₀_dvd_u : u₀ ∣ u := ⟨Polynomial.C c, by rw [hu_eq, mul_comm]⟩
          have huq_dvd_Ca : u ^ q ∣ Polynomial.C a * v ^ q :=
            ⟨Polynomial.X ^ m, by rw [← hpoly, mul_comm]⟩
          have hCa_dvd : Polynomial.C a * v ^ q ∣ Polynomial.X ^ (dv * q) := by
            refine ⟨Polynomial.C a⁻¹, ?_⟩
            calc Polynomial.X ^ (dv * q)
                = v ^ q := by rw [hv_eq, ← pow_mul]
              _ = (Polynomial.C a * Polynomial.C a⁻¹) * v ^ q := by
                  rw [← Polynomial.C_mul, mul_inv_cancel₀ ha0, Polynomial.C_1, one_mul]
              _ = Polynomial.C a * v ^ q * Polynomial.C a⁻¹ := by ring
          exact hu₀_dvd_u.trans ((dvd_pow_self u hq.ne').trans (huq_dvd_Ca.trans hCa_dvd))
        set du : ℕ := u₀.natDegree
        have hu₀_eq : u₀ = Polynomial.X ^ du :=
          monic_eq_X_pow_of_dvd_X_pow du rfl hu₀_monic hu₀_dvd
        have hmon : Polynomial.C (c ^ q) * Polynomial.X ^ (m + du * q) =
            Polynomial.C a * Polynomial.X ^ (dv * q) := by
          calc Polynomial.C (c ^ q) * Polynomial.X ^ (m + du * q)
              = Polynomial.X ^ m * (Polynomial.C c * u₀) ^ q := by
                  rw [hu₀_eq, mul_pow, ← Polynomial.C_pow, ← pow_mul, pow_add]
                  ring
            _ = Polynomial.X ^ m * u ^ q := by rw [← hu_eq]
            _ = Polynomial.C a * v ^ q := hpoly
            _ = Polynomial.C a * Polynomial.X ^ (dv * q) := by rw [hv_eq, ← pow_mul]
        have hdeg := congr_arg Polynomial.natDegree hmon
        rw [Polynomial.natDegree_C_mul_X_pow _ _ (pow_ne_zero q hc0),
          Polynomial.natDegree_C_mul_X_pow _ _ ha0] at hdeg
        rw [hpm]
        exact (Nat.dvd_add_left (dvd_mul_left q du)).mp (hdeg ▸ dvd_mul_left q dv)
      · have hpm : p.natAbs = m := by rw [hp_eq, Int.natAbs_neg, Int.natAbs_natCast]
        have hmul_X : g ^ q = RatFunc.C a * (RatFunc.X : K⟮X⟯) ^ m := by
          calc g ^ q
              = (RatFunc.X : K⟮X⟯) ^ (m : ℤ) * ((RatFunc.X : K⟮X⟯) ^ (-(m : ℤ)) * g ^ q) := by
                  rw [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero,
                    one_mul]
            _ = (RatFunc.X : K⟮X⟯) ^ (m : ℤ) * RatFunc.C a := by rw [← hp_eq, h]
            _ = RatFunc.C a * (RatFunc.X : K⟮X⟯) ^ m := by rw [mul_comm, zpow_natCast]
        have hrat : algebraMap K[X] K⟮X⟯ (u ^ q) / algebraMap K[X] K⟮X⟯ (v ^ q) =
            algebraMap K[X] K⟮X⟯ (Polynomial.C a * Polynomial.X ^ m) := by
          calc algebraMap K[X] K⟮X⟯ (u ^ q) / algebraMap K[X] K⟮X⟯ (v ^ q)
              = (algebraMap K[X] K⟮X⟯ u / algebraMap K[X] K⟮X⟯ v) ^ q := by
                  rw [div_pow, map_pow, map_pow]
            _ = g ^ q := by rw [RatFunc.num_div_denom]
            _ = RatFunc.C a * (RatFunc.X : K⟮X⟯) ^ m := hmul_X
            _ = algebraMap K[X] K⟮X⟯ (Polynomial.C a * Polynomial.X ^ m) := by
                  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        have hpoly : u ^ q = Polynomial.C a * Polynomial.X ^ m * v ^ q := by
          apply RatFunc.algebraMap_injective K
          rw [map_mul]
          exact (div_eq_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero q hv0))).mp hrat
        have hv_unit : IsUnit v := by
          have hvq_dvd : v ^ q ∣ u ^ q :=
            ⟨Polynomial.C a * Polynomial.X ^ m, by rw [hpoly, mul_comm]⟩
          have hvq_unit : IsUnit (v ^ q) := hcop_pow.isUnit_of_dvd' hvq_dvd dvd_rfl
          exact isUnit_of_dvd_unit (dvd_pow_self v hq.ne') hvq_unit
        have hv_one : v = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero hv_monic
            (Polynomial.natDegree_eq_zero_of_isUnit hv_unit)
        have hpoly1 : u ^ q = Polynomial.C a * Polynomial.X ^ m := by
          simpa [hv_one] using hpoly
        have hu₀_dvd : u₀ ∣ Polynomial.X ^ m := by
          have hu₀_dvd_u : u₀ ∣ u := ⟨Polynomial.C c, by rw [hu_eq, mul_comm]⟩
          have hCa_dvd : Polynomial.C a * Polynomial.X ^ m ∣ Polynomial.X ^ m := by
            refine ⟨Polynomial.C a⁻¹, ?_⟩
            calc Polynomial.X ^ m
                = (Polynomial.C a * Polynomial.C a⁻¹) * Polynomial.X ^ m := by
                    rw [← Polynomial.C_mul, mul_inv_cancel₀ ha0, Polynomial.C_1, one_mul]
              _ = Polynomial.C a * Polynomial.X ^ m * Polynomial.C a⁻¹ := by ring
          exact hu₀_dvd_u.trans ((dvd_pow_self u hq.ne').trans (hpoly1 ▸ hCa_dvd))
        set du : ℕ := u₀.natDegree
        have hu₀_eq : u₀ = Polynomial.X ^ du :=
          monic_eq_X_pow_of_dvd_X_pow du rfl hu₀_monic hu₀_dvd
        have hmon : Polynomial.C (c ^ q) * Polynomial.X ^ (du * q) =
            Polynomial.C a * Polynomial.X ^ m := by
          calc Polynomial.C (c ^ q) * Polynomial.X ^ (du * q)
              = (Polynomial.C c * u₀) ^ q := by
                  rw [hu₀_eq, mul_pow, ← Polynomial.C_pow, ← pow_mul]
            _ = u ^ q := by rw [← hu_eq]
            _ = Polynomial.C a * Polynomial.X ^ m := hpoly1
        have hdeg := congr_arg Polynomial.natDegree hmon
        rw [Polynomial.natDegree_C_mul_X_pow _ _ (pow_ne_zero q hc0),
          Polynomial.natDegree_C_mul_X_pow _ _ ha0] at hdeg
        rw [hpm, ← hdeg]
        exact dvd_mul_left q du
    exact Nat.eq_one_of_dvd_coprimes hcop hq_dvd dvd_rfl
  subst hq_eq_one
  refine ⟨rfl, ?_⟩
  rw [mem_monomialExceptionalSet_iff]
  exact ⟨a, by simpa using h⟩

private lemma transcendental_zpow_mul_eval_pow {L : Type*} [Field L] [Algebra ℚ L]
    {g : (algebraicClosure ℚ L)⟮X⟯} (hg : g ≠ 0) {r : ℚ}
    (hr : ∀ n ∈ monomialExceptionalSet g, r ≠ (n : ℚ)) {t : L} (ht : Transcendental ℚ t) :
    Transcendental ℚ
      (t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ L) L) t g ^ r.den) := by
  intro halg
  have ht_ac : Transcendental (algebraicClosure ℚ L) t := ht.algebraicClosure
  have hmem_ac : t ^ r.num *
      RatFunc.eval (algebraMap (algebraicClosure ℚ L) L) t g ^ r.den ∈ algebraicClosure ℚ L :=
    mem_algebraicClosure_iff.mpr halg
  let a : algebraicClosure ℚ L :=
    ⟨t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ L) L) t g ^ r.den, hmem_ac⟩
  let φ := ratFunc_evalAlgHom (K := algebraicClosure ℚ L) (L := L) ht_ac
  have hφ : φ ((RatFunc.X : (algebraicClosure ℚ L)⟮X⟯) ^ r.num * g ^ r.den) = φ (RatFunc.C a) := by
    rw [map_mul, map_zpow₀, map_pow, ratFunc_evalAlgHom_apply, ratFunc_evalAlgHom_apply,
      ratFunc_evalAlgHom_apply, RatFunc.eval_X, RatFunc.eval_C]
    rfl
  have hrat : (RatFunc.X : (algebraicClosure ℚ L)⟮X⟯) ^ r.num * g ^ r.den = RatFunc.C a :=
    φ.toRingHom.injective hφ
  obtain ⟨hden, hmem⟩ :=
    eq_one_and_mem_monomialExceptionalSet_of_zpow_mul_pow_eq_C hg r.den_pos r.reduced hrat
  have hr_eq : r = (r.num : ℚ) := by
    conv_lhs => rw [← r.num_div_den, hden, Nat.cast_one, div_one]
  exact hr r.num hmem hr_eq

/-- **Haddad's rational-function transcendence criterion (complex power form)**: if
$g \in \overline{\mathbb{Q}}(X)$ is nonzero, $r \in \mathbb{Q} \setminus E(g)$ avoids Haddad's
exceptional set, and $t \in \mathbb{C}$ is transcendental over $\mathbb{Q}$, then
$t^r g(t)$ is transcendental over $\mathbb{Q}$. -/
theorem complex_transcendental_cpow_mul_eval {g : (algebraicClosure ℚ ℂ)⟮X⟯} (hg : g ≠ 0)
    {r : ℚ} (hr : ∀ n ∈ monomialExceptionalSet g, r ≠ (n : ℚ)) {t : ℂ}
    (ht : Transcendental ℚ t) :
    Transcendental ℚ (t ^ (r : ℂ) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g) := by
  intro halg
  have hpow_eq : (t ^ (r : ℂ) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g) ^ r.den =
      t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g ^ r.den := by
    rw [mul_pow, complex_cpow_ratCast_pow_den ht.ne_zero r]
  exact transcendental_zpow_mul_eval_pow hg hr ht (hpow_eq ▸ halg.pow r.den)

/-- **Haddad's rational-function transcendence criterion (exponential substitution form)**: if
$g \in \overline{\mathbb{Q}}(X)$ is nonzero, $r \in \mathbb{Q} \setminus E(g)$ avoids Haddad's
exceptional set, and $x = t e^{-t} \in \mathbb{C}$ is nonzero and algebraic over $\mathbb{Q}$,
then $\exp(r t) g(t)$ is transcendental over $\mathbb{Q}$. -/
theorem complex_transcendental_exp_mul_eval_of_mul_exp_neg {g : (algebraicClosure ℚ ℂ)⟮X⟯}
    (hg : g ≠ 0) {r : ℚ} (hr : ∀ n ∈ monomialExceptionalSet g, r ≠ (n : ℚ)) {t : ℂ}
    (hx0 : t * Complex.exp (-t) ≠ 0) (hx : IsAlgebraic ℚ (t * Complex.exp (-t))) :
    Transcendental ℚ
      (Complex.exp ((r : ℂ) * t) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g) := by
  intro halg
  set x : ℂ := t * Complex.exp (-t)
  have ht : Transcendental ℚ t := complex_transcendental_of_mul_exp_neg_isAlgebraic hx0 hx
  have hexp_t : Complex.exp t = t * x⁻¹ := by
    have hmul : x * Complex.exp t = t := by
      dsimp [x]
      rw [mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero t), mul_one]
    calc Complex.exp t
        = (x⁻¹ * x) * Complex.exp t := by rw [inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ * (x * Complex.exp t) := by rw [mul_assoc]
      _ = t * x⁻¹ := by rw [hmul, mul_comm]
  have hexp_pow : (Complex.exp ((r : ℂ) * t)) ^ r.den = t ^ r.num * (x ^ r.num)⁻¹ := by
    rw [← Complex.exp_nat_mul]
    have hq : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by exact_mod_cast r.den_mul_eq_num
    rw [← mul_assoc, hq, Complex.exp_int_mul, hexp_t, mul_zpow, inv_zpow]
  have hrel :
      x ^ r.num *
        (Complex.exp ((r : ℂ) * t) *
          RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g) ^ r.den =
      t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g ^ r.den := by
    rw [mul_pow, hexp_pow]
    have hxn0 : x ^ r.num ≠ 0 := zpow_ne_zero r.num hx0
    calc x ^ r.num * (t ^ r.num * (x ^ r.num)⁻¹ *
            RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g ^ r.den)
        = (x ^ r.num * (x ^ r.num)⁻¹) *
            (t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g ^ r.den) := by ring
      _ = t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g ^ r.den := by
            rw [mul_inv_cancel₀ hxn0, one_mul]
  have halg_lhs : IsAlgebraic ℚ (x ^ r.num *
      (Complex.exp ((r : ℂ) * t) *
        RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g) ^ r.den) :=
    (isAlgebraic_zpow hx r.num).mul (halg.pow r.den)
  exact transcendental_zpow_mul_eval_pow hg hr ht (hrel ▸ halg_lhs)

/-- **Haddad's rational-function transcendence criterion (positive real power form)**: if
$g \in (\overline{\mathbb{Q}} \cap \mathbb{R})(X)$ is nonzero, $r \in \mathbb{Q} \setminus E(g)$
avoids Haddad's exceptional set, and $t > 0$ is a positive real number transcendental over
$\mathbb{Q}$, then $t^r g(t)$ is transcendental over $\mathbb{Q}$. -/
theorem real_transcendental_rpow_mul_eval {g : (algebraicClosure ℚ ℝ)⟮X⟯} (hg : g ≠ 0)
    {r : ℚ} (hr : ∀ n ∈ monomialExceptionalSet g, r ≠ (n : ℚ)) {t : ℝ} (ht0 : 0 < t)
    (ht : Transcendental ℚ t) :
    Transcendental ℚ (t ^ (r : ℝ) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℝ) ℝ) t g) := by
  intro halg
  have hpow_rpow : (t ^ (r : ℝ)) ^ r.den = t ^ r.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    have hq : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
      rw [mul_comm]
      exact_mod_cast r.den_mul_eq_num
    rw [hq, Real.rpow_intCast]
  have hpow_eq : (t ^ (r : ℝ) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℝ) ℝ) t g) ^ r.den =
      t ^ r.num * RatFunc.eval (algebraMap (algebraicClosure ℚ ℝ) ℝ) t g ^ r.den := by
    rw [mul_pow, hpow_rpow]
  exact transcendental_zpow_mul_eval_pow hg hr ht (hpow_eq ▸ halg.pow r.den)

/-- Erratum 1 counterexample (`main.tex` line 186): the literal printed expression $t^r g(r)$
fails to be transcendental even when $g \ne 0$ and $r \notin E(g)$, because $g(r)$ is algebraic
for $r \in \mathbb{Q}$. Concretely, $g = X + 1 \ne 0$ has $E(g) = \emptyset$, $r = 0$, and
$t = \exp(1)$ is transcendental, yet $t^0 g(0) = 1$ is algebraic over $\mathbb{Q}$. -/
theorem not_transcendental_cpow_mul_eval_ratCast_counterexample :
    ∃ (g : (algebraicClosure ℚ ℂ)⟮X⟯) (r : ℚ) (t : ℂ),
      g ≠ 0 ∧ monomialExceptionalSet g = ∅ ∧
        (∀ n ∈ monomialExceptionalSet g, r ≠ (n : ℚ)) ∧ Transcendental ℚ t ∧
        ¬Transcendental ℚ
          (t ^ (r : ℂ) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) (r : ℂ) g) := by
  let K := algebraicClosure ℚ ℂ
  let g : K⟮X⟯ := RatFunc.X + 1
  have hg_alg : g = algebraMap K[X] K⟮X⟯ (Polynomial.X + 1) := by
    simp [g]
  have hg0 : g ≠ 0 := by
    rw [hg_alg]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1)
  have hE : monomialExceptionalSet g = ∅ := by
    ext n
    simp only [mem_monomialExceptionalSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro h0
      apply mul_ne_zero (zpow_ne_zero n RatFunc.X_ne_zero) hg0
      rw [hc, h0, map_zero]
    rcases Int.eq_nat_or_neg n with ⟨m, hn_eq | hn_eq⟩
    · have heq_alg : algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m * (Polynomial.X + 1)) =
          algebraMap K[X] K⟮X⟯ (Polynomial.C c) := by
        rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← hg_alg, ← zpow_natCast,
          ← hn_eq]
        exact hc
      have hpoly : Polynomial.X ^ m * (Polynomial.X + 1) = Polynomial.C c :=
        RatFunc.algebraMap_injective K heq_alg
      have hdeg := congr_arg Polynomial.natDegree hpoly
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_mul m (Polynomial.X_add_C_ne_zero 1),
        Polynomial.natDegree_X_add_C, Polynomial.natDegree_C] at hdeg
      omega
    · have hm0 : 0 < m := by
        by_contra hm
        have hm' : m = 0 := by omega
        subst hm'
        have heq_alg : algebraMap K[X] K⟮X⟯ (Polynomial.X + 1) =
            algebraMap K[X] K⟮X⟯ (Polynomial.C c) := by
          rw [RatFunc.algebraMap_C, ← hg_alg]
          simpa [hn_eq] using hc
        have hpoly : Polynomial.X + 1 = Polynomial.C c := RatFunc.algebraMap_injective K heq_alg
        have hdeg := congr_arg Polynomial.natDegree hpoly
        rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C, Polynomial.natDegree_C] at hdeg
        omega
      have heq_rat : g = RatFunc.C c * (RatFunc.X : K⟮X⟯) ^ m := by
        calc g = (RatFunc.X : K⟮X⟯) ^ (m : ℤ) * ((RatFunc.X : K⟮X⟯) ^ n * g) := by
                rw [← mul_assoc, hn_eq, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero,
                  one_mul]
          _ = RatFunc.C c * (RatFunc.X : K⟮X⟯) ^ m := by rw [hc, mul_comm, zpow_natCast]
      have heq_alg : algebraMap K[X] K⟮X⟯ (Polynomial.X + 1) =
          algebraMap K[X] K⟮X⟯ (Polynomial.C c * Polynomial.X ^ m) := by
        rw [← hg_alg, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        exact heq_rat
      have hpoly : Polynomial.X + 1 = Polynomial.C c * Polynomial.X ^ m :=
        RatFunc.algebraMap_injective K heq_alg
      have hev := congr_arg (Polynomial.eval 0) hpoly
      simp [hm0.ne'] at hev
  refine ⟨g, 0, Complex.exp 1, hg0, hE, fun n hn ↦ by simp [hE] at hn,
    Complex.transcendental_rat_exp_one, ?_⟩
  have hval : Complex.exp 1 ^ ((0 : ℚ) : ℂ) *
      RatFunc.eval (algebraMap K ℂ) ((0 : ℚ) : ℂ) g = 1 := by
    rw [Rat.cast_zero, Complex.cpow_zero, one_mul, hg_alg, RatFunc.eval_algebraMap]
    simp
  rw [hval]
  exact not_not.mpr isAlgebraic_one

/-- Erratum 1 counterexample (`main.tex` line 186): the criterion requires $g \ne 0$, since for
$g = 0$ we have $E(0) = \mathbb{Z}$, $r = 1/2$ avoids $\mathbb{Z}$, and $t = \exp(1)$ is
transcendental, yet $t^{1/2} g(t) = 0$ is algebraic over $\mathbb{Q}$. -/
theorem not_transcendental_cpow_mul_eval_zero_ratFunc_counterexample :
    ∃ (g : (algebraicClosure ℚ ℂ)⟮X⟯) (r : ℚ) (t : ℂ),
      (∀ n ∈ monomialExceptionalSet g, r ≠ (n : ℚ)) ∧ Transcendental ℚ t ∧
        ¬Transcendental ℚ
          (t ^ (r : ℂ) * RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g) := by
  refine ⟨0, 1 / 2, Complex.exp 1, fun n _ h ↦ ?_, Complex.transcendental_rat_exp_one, ?_⟩
  · have h2 : (1 : ℚ) = ((2 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    have hZ : (1 : ℤ) = 2 * n := Int.cast_injective h2
    omega
  · simp only [RatFunc.eval_zero, mul_zero, Transcendental, not_not]
    exact isAlgebraic_zero

end Criterion

end

end

end Papers.arxiv_2104_12196
