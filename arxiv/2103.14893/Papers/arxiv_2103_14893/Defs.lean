module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Biswas, Sayantan Maity, Abhijit
   Banerjee, "On transcendental meromorphic solutions of certain types of differential
   equations", arXiv:2103.14893, https://arxiv.org/abs/2103.14893. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Clunie
public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Definitions for Biswas--Maity--Banerjee (`arXiv:2103.14893`)

Core definitions and algebraic preliminaries for the differential equation
`f ^ n + a * f ^ (n - 2) * f' + P_d(z, f) = ∑ i, p_i(z) * exp (α_i(z))` studied in
Tania Biswas, Sayantan Maity, and Abhijit Banerjee, *"On transcendental meromorphic solutions of
certain types of differential equations"*, `arXiv:2103.14893` (2021).

## Main declarations

* `Papers.arxiv_2103_14893.expRatSum`: finite exponential-rational sum `∑ i, p_i(z) exp(α_i(z))`.
* `Papers.arxiv_2103_14893.lhsTerm`: the left-hand side `f^n + a f^(n-2) f' + P_d(z, f)`.
* `Papers.arxiv_2103_14893.leadingDiffPoly`: differential polynomial representing
  `f^n + a f^(n-2) f'`.
* `Papers.arxiv_2103_14893.satisfiesEq21`: codiscrete solution predicate for Equation (2.1).
* `Papers.arxiv_2103_14893.HasFinitePoles`: meromorphic function on `ℂ` with finitely many poles.
* `Papers.arxiv_2103_14893.HasNonConstDistinctExps`: standing RHS assumptions on `(p, α)`.
* `Papers.arxiv_2103_14893.HasRationalDerivRatio`: `α' / β' ∈ ℚ` relation on polynomials.
* `Papers.arxiv_2103_14893.ratFuncDeriv_add_mul_poly_deriv_ne_zero`: `q' + q P' ≠ 0` when `q ≠ 0`
  is rational and `P` is a non-constant polynomial.

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Eq. `(1.1)`: `ValueDistribution.evalRatDiffPoly` (`PaperLib`).
  - Eq. `(2.1)`: `expRatSum`, `lhsTerm`, `satisfiesEq21`, `HasFinitePoles`,
    `HasNonConstDistinctExps`.
  - Section 2: `HasRationalDerivRatio`, `ratFuncDeriv_add_mul_poly_deriv_ne_zero`.

## Formalization notes

See `README.md ## Formalization Notes`. None in these core definitions.
-/

public noncomputable section

open Filter MeromorphicOn Polynomial ValueDistribution

namespace Papers.arxiv_2103_14893

/-- Finite sum of rational-polynomial exponential terms
`∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z)`. -/
def expRatSum {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X]) (z : ℂ) : ℂ :=
  ∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z)

/-- Definitional unfolding of `expRatSum`. -/
theorem expRatSum_def {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X]) (z : ℂ) :
    expRatSum p α z = ∑ i : Fin k, evalRatFunc (p i) z * Complex.exp ((α i).eval z) := by
  rfl

/-- Evaluation of the zero-index exponential-rational sum. -/
@[simp]
theorem expRatSum_zero (p : Fin 0 → RatFunc ℂ) (α : Fin 0 → ℂ[X]) (z : ℂ) :
    expRatSum p α z = 0 := by
  simp [expRatSum_def]

/-- Left-hand side `f(z) ^ n + a * f(z) ^ (n - 2) * f'(z) + P_d(z, f)` of Eq. (2.1). -/
def lhsTerm (a : ℂ) (P : MvPolynomial ℕ (RatFunc ℂ)) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z ^ n + a * f z ^ (n - 2) * deriv f z + evalRatDiffPoly P f z

/-- Definitional unfolding of `lhsTerm`. -/
theorem lhsTerm_def (a : ℂ) (P : MvPolynomial ℕ (RatFunc ℂ)) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    lhsTerm a P n f z = f z ^ n + a * f z ^ (n - 2) * deriv f z + evalRatDiffPoly P f z := by
  rfl

/-- When `a = 0`, `lhsTerm` simplifies to `f z ^ n + evalRatDiffPoly P f z`. -/
@[simp]
theorem lhsTerm_zero_a (P : MvPolynomial ℕ (RatFunc ℂ)) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    lhsTerm 0 P n f z = f z ^ n + evalRatDiffPoly P f z := by
  simp [lhsTerm_def]

/-- Differential polynomial representing the leading term `f ^ n + a * f ^ (n - 2) * f'`. -/
def leadingDiffPoly (a : ℂ) (n : ℕ) : MvPolynomial ℕ (RatFunc ℂ) :=
  MvPolynomial.X 0 ^ n + MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) *
    MvPolynomial.X 1

/-- Definitional unfolding of `leadingDiffPoly`. -/
theorem leadingDiffPoly_def (a : ℂ) (n : ℕ) :
    leadingDiffPoly a n =
      MvPolynomial.X 0 ^ n + MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) *
        MvPolynomial.X 1 := by
  rfl

/-- Evaluating `leadingDiffPoly a n` on `f` agrees codiscretely with
`f z ^ n + a * f z ^ (n - 2) * deriv f z`. -/
theorem evalRatDiffPoly_leadingDiffPoly_eventuallyEq (a : ℂ) (n : ℕ) (f : ℂ → ℂ) :
    evalRatDiffPoly (leadingDiffPoly a n) f =ᶠ[codiscrete ℂ]
      fun z ↦ f z ^ n + a * f z ^ (n - 2) * deriv f z := by
  have hpow : ∀ m : ℕ, evalRatDiffPoly ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ m) f
      =ᶠ[codiscrete ℂ] fun z ↦ f z ^ m := by
    intro m
    induction m with
    | zero =>
      filter_upwards with z
      simp
    | succ m ih =>
      rw [pow_succ]
      filter_upwards [evalRatDiffPoly_mul_eventuallyEq _ (MvPolynomial.X 0) f, ih] with z h1 h2
      rw [h1, h2, evalRatDiffPoly_X, iteratedDeriv_zero, pow_succ]
  rw [leadingDiffPoly_def]
  filter_upwards [evalRatDiffPoly_add_eventuallyEq (MvPolynomial.X 0 ^ n)
      (MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2) * MvPolynomial.X 1) f,
    evalRatDiffPoly_mul_eventuallyEq
      (MvPolynomial.C (RatFunc.C a) * MvPolynomial.X 0 ^ (n - 2)) (MvPolynomial.X 1) f,
    hpow n, hpow (n - 2)] with z hadd hmul hn hn2
  rw [hadd, hn, hmul, evalRatDiffPoly_smul, hn2, evalRatDiffPoly_X, iteratedDeriv_one]

/-- `f` solves Equation (2.1) when `f ^ n + a * f ^ (n - 2) * f' + P[f]` agrees codiscretely on
`ℂ` with `∑ i, p_i * exp ∘ α_i`. -/
def satisfiesEq21 (a : ℂ) (P : MvPolynomial ℕ (RatFunc ℂ)) {k : ℕ} (p : Fin k → RatFunc ℂ)
    (α : Fin k → ℂ[X]) (n : ℕ) (f : ℂ → ℂ) : Prop :=
  lhsTerm a P n f =ᶠ[codiscrete ℂ] expRatSum p α

/-- Definitional characterization of `satisfiesEq21`. -/
theorem satisfiesEq21_iff (a : ℂ) (P : MvPolynomial ℕ (RatFunc ℂ)) {k : ℕ} (p : Fin k → RatFunc ℂ)
    (α : Fin k → ℂ[X]) (n : ℕ) (f : ℂ → ℂ) :
    satisfiesEq21 a P p α n f ↔
      (fun z ↦ f z ^ n + a * f z ^ (n - 2) * deriv f z + evalRatDiffPoly P f z)
        =ᶠ[codiscrete ℂ] expRatSum p α := by
  exact Iff.rfl

/-- `f : ℂ → ℂ` is meromorphic on `ℂ` with at most finitely many poles. -/
def HasFinitePoles (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ {z : ℂ | 0 < poleMultiplicity f z}.Finite

/-- Definitional characterization of `HasFinitePoles`. -/
theorem hasFinitePoles_iff (f : ℂ → ℂ) :
    HasFinitePoles f ↔ Meromorphic f ∧ {z : ℂ | 0 < poleMultiplicity f z}.Finite :=
  Iff.rfl

/-- A function satisfying `HasFinitePoles` is meromorphic. -/
theorem HasFinitePoles.meromorphic {f : ℂ → ℂ} (hf : HasFinitePoles f) : Meromorphic f :=
  hf.1

/-- A function satisfying `HasFinitePoles` has finitely many poles. -/
theorem HasFinitePoles.finite_poles {f : ℂ → ℂ} (hf : HasFinitePoles f) :
    {z : ℂ | 0 < poleMultiplicity f z}.Finite :=
  hf.2

/-- Every entire function has `HasFinitePoles`. -/
theorem hasFinitePoles_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    HasFinitePoles f := by
  refine ⟨fun z ↦ (hf.analyticAt z).meromorphicAt, ?_⟩
  have heq : {z : ℂ | 0 < poleMultiplicity f z} = ∅ := by
    ext z
    simp [poleMultiplicity_eq_zero_of_analyticAt (hf.analyticAt z)]
  rw [heq]
  exact Set.finite_empty

/-- Standing RHS assumptions of Equation (2.1): each `p_i` is a nonzero rational function, each
`α_i` is a non-constant polynomial, and distinct indices satisfy `deg (α_i - α_j) ≥ 1`. -/
def HasNonConstDistinctExps {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X]) : Prop :=
  (∀ i : Fin k, p i ≠ 0) ∧
    (∀ i : Fin k, 1 ≤ (α i).natDegree) ∧
    (∀ i j : Fin k, i ≠ j → 1 ≤ (α i - α j).natDegree)

/-- Definitional characterization of `HasNonConstDistinctExps`. -/
theorem hasNonConstDistinctExps_iff {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X]) :
    HasNonConstDistinctExps p α ↔
      (∀ i : Fin k, p i ≠ 0) ∧
      (∀ i : Fin k, 1 ≤ (α i).natDegree) ∧
      (∀ i j : Fin k, i ≠ j → 1 ≤ (α i - α j).natDegree) :=
  Iff.rfl

/-- Two polynomials `α, β : ℂ[X]` have rational derivative ratio `α' / β' ∈ ℚ`. -/
def HasRationalDerivRatio (α β : ℂ[X]) : Prop :=
  ∃ r : ℚ, α.derivative = Polynomial.C (r : ℂ) * β.derivative

/-- Definitional characterization of `HasRationalDerivRatio`. -/
theorem hasRationalDerivRatio_iff (α β : ℂ[X]) :
    HasRationalDerivRatio α β ↔ ∃ r : ℚ, α.derivative = Polynomial.C (r : ℂ) * β.derivative :=
  Iff.rfl

/-- Reflexivity of `HasRationalDerivRatio`. -/
theorem hasRationalDerivRatio_refl (α : ℂ[X]) : HasRationalDerivRatio α α :=
  ⟨1, by simp⟩

/-- If `c₁ • P' = α'` and `c₂ • P' = β'` with nonzero natural multipliers `c₁, c₂`, then
`HasRationalDerivRatio α β`. -/
theorem hasRationalDerivRatio_of_nat_mul_eq {α β P : ℂ[X]} {c₁ c₂ : ℕ} (hc₂ : c₂ ≠ 0)
    (h₁ : (c₁ : ℂ) • P.derivative = α.derivative)
    (h₂ : (c₂ : ℂ) • P.derivative = β.derivative) :
    HasRationalDerivRatio α β := by
  refine ⟨(c₁ : ℚ) / (c₂ : ℚ), ?_⟩
  have hc₂_c : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂
  ext k
  have h1k := congr_arg (fun q : ℂ[X] ↦ q.coeff k) h₁
  have h2k := congr_arg (fun q : ℂ[X] ↦ q.coeff k) h₂
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at h1k h2k
  simp only [Polynomial.coeff_C_mul, Rat.cast_div, Rat.cast_natCast, ← h1k, ← h2k]
  field_simp [hc₂_c]

/-- If `q : RatFunc ℂ` is nonzero and `P : ℂ[X]` is non-constant (`1 ≤ P.natDegree`), then
`ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) P.derivative ≠ 0`. -/
theorem ratFuncDeriv_add_mul_poly_deriv_ne_zero {q : RatFunc ℂ} (hq : q ≠ 0) {P : ℂ[X]}
    (hP : 1 ≤ P.natDegree) :
    ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) P.derivative ≠ 0 := by
  intro h0
  set u := q.num
  set v := q.denom
  have hu : u ≠ 0 := RatFunc.num_ne_zero hq
  have hv : v ≠ 0 := RatFunc.denom_ne_zero q
  have hP'_ne : P.derivative ≠ 0 := fun hd ↦ by
    have hdeg := Polynomial.derivative_eq_zero.mp hd
    omega
  have hden_ne : algebraMap ℂ[X] (RatFunc ℂ) (v ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hv)
  have hnum_eq : u.derivative * v - u * v.derivative + u * v * P.derivative = 0 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_zero]
    have hfrac : ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) P.derivative =
        algebraMap ℂ[X] (RatFunc ℂ) (u.derivative * v - u * v.derivative + u * v * P.derivative) /
          algebraMap ℂ[X] (RatFunc ℂ) (v ^ 2) := by
      rw [ratFuncDeriv_def]
      conv_lhs => rhs; lhs; rw [← RatFunc.num_div_denom q]
      simp only [u, v, map_add, map_sub, map_mul, map_pow]
      have hv_a : algebraMap ℂ[X] (RatFunc ℂ) q.denom ≠ 0 := RatFunc.algebraMap_ne_zero hv
      field_simp [hv_a]
    rw [h0] at hfrac
    exact (div_eq_zero_iff.mp hfrac.symm).resolve_right hden_ne
  have huv_ne : u * v ≠ 0 := mul_ne_zero hu hv
  have hL1 : (u.derivative * v).degree < u.degree + v.degree := by
    rw [Polynomial.degree_mul]
    exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hv)
      (Polynomial.degree_derivative_lt hu)
  have hL2 : (u * v.derivative).degree < u.degree + v.degree := by
    rw [Polynomial.degree_mul]
    exact WithBot.add_lt_add_left (Polynomial.degree_ne_bot.mpr hu)
      (Polynomial.degree_derivative_lt hv)
  have hL : (u.derivative * v - u * v.derivative).degree < u.degree + v.degree :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt hL1 hL2)
  have hP'_nn : (0 : WithBot ℕ) ≤ P.derivative.degree := by
    rw [Polynomial.degree_eq_natDegree hP'_ne]
    exact Nat.cast_nonneg _
  have hR : u.degree + v.degree ≤ (u * v * P.derivative).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_mul]
    exact le_add_of_nonneg_right hP'_nn
  have heq_neg : u.derivative * v - u * v.derivative = -(u * v * P.derivative) :=
    eq_neg_of_add_eq_zero_left hnum_eq
  have hdeg_eq : (u.derivative * v - u * v.derivative).degree = (u * v * P.derivative).degree := by
    rw [heq_neg, Polynomial.degree_neg]
  exact (hL.trans_le hR).ne hdeg_eq

end Papers.arxiv_2103_14893
