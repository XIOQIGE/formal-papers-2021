module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo José Martinelli Biglia Andrade, "A
   general formula to solve quintic equation", arXiv:2110.08730 (v1),
   https://arxiv.org/abs/2110.08730. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
public import Papers.arxiv_2110_08730.MartinelliResolvent

/-!
# Algebraic Derivation of Martinelli's Polynomial and Quintic Splitting

This module formalizes the step-by-step algebraic elimination in Section 3 of `arXiv:2110.08730v1`
and establishes both directions of Martinelli's resolvent correspondence:

1. **Forward direction (`eval_martinelliExpandedPoly_eq_zero_of_factorization`)**: over any
   commutative ring `R`, whenever a depressed quintic splits as
   $X^5 + C X^3 + D X^2 + E X + F = (X^2 - k X + n)(X^3 + k X^2 + l X + m)$, the parameter $k$
   is unconditionally a root of Martinelli's degree-10 resolvent polynomial.
2. **Pairwise-sum resolvent factorization (`martinelliExpandedPoly_eq_prod_pair_sums`)**: over any
   commutative ring `R`, if $X^5 + C X^3 + D X^2 + E X + F = \prod_{i=0}^4 (X - r_i)$ with
   $\sum_{i=0}^4 r_i = 0$, then Martinelli's resolvent polynomial equals
   $\prod_{0 \le i < j \le 4} (X - (r_i + r_j))$.
3. **Converse splitting direction (`depressedQuintic_splits_from_martinelli_root`)**: over any
   field `K`, any root $k$ of Martinelli's resolvent satisfying $5 k^3 + C k - D \neq 0$ yields
   explicit rational expressions for $(n, l, m)$ splitting $X^5 + C X^3 + D X^2 + E X + F$ into a
   monic quadratic and a monic cubic solvable by radicals.

## Main declarations

* `Papers.arxiv_2110_08730.quadratic_test_eval_sum_roots`: evaluation of $X^2 + 3 X + 2$ at the
  sum $-3$ of its roots $-1$ and $-2$.
* `Papers.arxiv_2110_08730.auxiliary_quadratic_identity`: the auxiliary quadratic relation
  $a k^2 + b k + c = (-k^2 + n + k - C) n$.
* `Papers.arxiv_2110_08730.martinelli_eq4_field`: rational relation
  $n = (k^4 + C k^2 + D k + E) / (3 k^2 - n + C)$.
* `Papers.arxiv_2110_08730.martinelli_eq6_field`: rational relation
  $n^2 = (n k^3 + C n k - F + D n) / (2 k)$.
* `Papers.arxiv_2110_08730.martinelli_eq7_field`: rational relation
  $n = (2(k^5 + C k^3 + D k^2 + E k) - F) / (5 k^3 + C k - D)$.
* `Papers.arxiv_2110_08730.eval_martinelliExpandedPoly_eq_zero_of_factorization`: forward
  resolvent root theorem over any commutative ring `R`.
* `Papers.arxiv_2110_08730.martinelliExpandedPoly_eq_prod_pair_sums`: universal 10-root
  pairwise-sum product identity over any commutative ring `R`.
* `Papers.arxiv_2110_08730.depressedQuintic_splits_from_martinelli_root`: converse
  quadratic-cubic splitting theorem over any field `K`.

## Source correspondence

* `General_formula_to_solve_quintic_equation.tex`, Section 3, Equations (3)–(8) (lines 131–194)
  and Section 4, Equation (9) (lines 195–202) of `arXiv:2110.08730v1`.

## Formalization Notes

* Equations (4)–(7) divide by $3 k^2 - n + C$, $n$, $k$, and $5 k^3 + C k - D$ respectively; in
  the converse splitting theorem (`depressedQuintic_splits_from_martinelli_root`), we state
  explicitly the non-degeneracy hypothesis $5 k^3 + C k - D \neq 0$ (and $n \neq 0$ for
  $m = F / n$).
-/

namespace Papers.arxiv_2110_08730

open Polynomial

public section

section QuadraticIllustration

/-- Equation (3) illustration: the quadratic polynomial $X^2 + 3 X + 2$ factors as
$(X + 1)(X + 2)$ over any commutative ring `R`, and evaluating it at the sum $(-1) + (-2) = -3$
of its roots yields $2$. -/
theorem quadratic_test_eval_sum_roots {R : Type*} [CommRing R] :
    (X ^ 2 + C 3 * X + C 2 : R[X]) = (X + C 1) * (X + C 2) ∧
      (X ^ 2 + C 3 * X + C 2 : R[X]).eval ((-1 : R) + (-2 : R)) = 2 := by
  refine ⟨?_, ?_⟩
  · have hz : (X ^ 2 + C 3 * X + C 2 : ℤ[X]) = (X + C 1) * (X + C 2) := by
      apply Polynomial.funext
      intro x
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
      ring
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hz
    simpa [map_ofNat] using hmap
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring

end QuadraticIllustration

section StepByStepElimination

/-- Auxiliary quadratic identity (Section 3, lines 139–149): with $a = C_2 - C$, $b = D_2 - D$,
and $c = E_2 - E$ from Tables 1 and 2, we have
$a k^2 + b k + c = (-k^2 + n + k - C) n$. -/
theorem auxiliary_quadratic_identity {R : Type*} [CommRing R] {c d e k l m n : R}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (he : n * l - k * m = e) :
    ((k + n - k ^ 2) - c) * k ^ 2 + ((-k ^ 2 + k * n + m) - d) * k + ((k * n - k * m) - e) =
      (-k ^ 2 + n + k - c) * n := by
  subst hc hd he
  ring

/-- Cleared form of Equation (4) (line 154) over any commutative ring `R`:
$n (3 k^2 - n + C) = k^4 + C k^2 + D k + E$. -/
theorem martinelli_eq4_cleared {R : Type*} [CommRing R] {c d e k l m n : R}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (he : n * l - k * m = e) :
    n * (3 * k ^ 2 - n + c) = k ^ 4 + c * k ^ 2 + d * k + e := by
  subst hc hd he
  ring

/-- Equation (4) (line 154) over a field `K` when $3 k^2 - n + C \neq 0$:
$n = \frac{k^4 + C k^2 + D k + E}{3 k^2 - n + C}$. -/
theorem martinelli_eq4_field {K : Type*} [Field K] {c d e k l m n : K}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (he : n * l - k * m = e)
    (hden : 3 * k ^ 2 - n + c ≠ 0) :
    n = (k ^ 4 + c * k ^ 2 + d * k + e) / (3 * k ^ 2 - n + c) := by
  rw [eq_div_iff hden]
  exact martinelli_eq4_cleared hc hd he

/-- Equation (5) (line 160) over a field `K` when $n \neq 0$:
$n k - (k^2 - n + C) k + F / n = D$. -/
theorem martinelli_eq5_field {K : Type*} [Field K] {c d f k l m n : K}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (hf : m * n = f) (hn : n ≠ 0) :
    n * k - (k ^ 2 - n + c) * k + f / n = d := by
  subst hc hd hf
  rw [mul_div_cancel_right₀ _ hn]
  ring

/-- Cleared form of Equation (6) (line 164) over any commutative ring `R`:
$2 k n^2 = n k^3 + C n k - F + D n$. -/
theorem martinelli_eq6_cleared {R : Type*} [CommRing R] {c d f k l m n : R}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (hf : m * n = f) :
    2 * k * n ^ 2 = n * k ^ 3 + c * n * k - f + d * n := by
  subst hc hd hf
  ring

/-- Equation (6) (line 164) over a field `K` when $2 k \neq 0$:
$n^2 = \frac{n k^3 + C n k - F + D n}{2 k}$. -/
theorem martinelli_eq6_field {K : Type*} [Field K] {c d f k l m n : K}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (hf : m * n = f)
    (hk : 2 * k ≠ 0) :
    n ^ 2 = (n * k ^ 3 + c * n * k - f + d * n) / (2 * k) := by
  rw [eq_div_iff hk, mul_comm (n ^ 2)]
  exact martinelli_eq6_cleared hc hd hf

/-- Cleared form of Equation (7) (line 179) over any commutative ring `R`:
$(5 k^3 + C k - D) n = 2(k^5 + C k^3 + D k^2 + E k) - F$. -/
theorem martinelli_eq7_cleared {R : Type*} [CommRing R] {c d e f k l m n : R}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (he : n * l - k * m = e)
    (hf : m * n = f) :
    (5 * k ^ 3 + c * k - d) * n = 2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f := by
  subst hc hd he hf
  ring

/-- Equation (7) (line 179) over a field `K` when $5 k^3 + C k - D \neq 0$:
$n = \frac{2(k^5 + C k^3 + D k^2 + E k) - F}{5 k^3 + C k - D}$. -/
theorem martinelli_eq7_field {K : Type*} [Field K] {c d e f k l m n : K}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (he : n * l - k * m = e)
    (hf : m * n = f) (hden : 5 * k ^ 3 + c * k - d ≠ 0) :
    n = (2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) / (5 * k ^ 3 + c * k - d) := by
  rw [eq_div_iff hden, mul_comm]
  exact martinelli_eq7_cleared hc hd he hf

/-- Equation (8) elimination (lines 184–194): eliminating $n$ between Equations (4) and (7)
shows unconditionally over any commutative ring `R` that $k$ is a root of
`martinelliFactoredPoly C D E F`. -/
theorem martinelli_eq8_elimination {R : Type*} [CommRing R] {c d e f k l m n : R}
    (hc : l + n - k ^ 2 = c) (hd : n * k - l * k + m = d) (he : n * l - k * m = e)
    (hf : m * n = f) :
    (martinelliFactoredPoly c d e f).eval k = 0 := by
  rw [eval_martinelliFactoredPoly]
  subst hc hd he hf
  ring

end StepByStepElimination

section ForwardAndPairwiseSums

private lemma eval₂Hom_X₅ {S : Type*} [CommSemiring S] (f : ℤ →+* S) (g : Fin 5 → S) (i : Fin 5) :
    MvPolynomial.eval₂Hom f g (@MvPolynomial.X ℤ (Fin 5) _ i) = g i :=
  MvPolynomial.eval₂_X _ _ _

private lemma eval₂Hom_X₄ {S : Type*} [CommSemiring S] (f : ℤ →+* S) (g : Fin 4 → S) (i : Fin 4) :
    MvPolynomial.eval₂Hom f g (@MvPolynomial.X ℤ (Fin 4) _ i) = g i :=
  MvPolynomial.eval₂_X _ _ _

/-- **Forward Factorization Theorem**: over any commutative ring `R`, if a depressed quintic
splits as $(X^2 - k X + n)(X^3 + k X^2 + l X + m)$, then $k$ is unconditionally a root of
Martinelli's degree-10 resolvent polynomial. -/
theorem eval_martinelliExpandedPoly_eq_zero_of_factorization {R : Type*} [CommRing R]
    {c d e f k l m n : R}
    (hsplit : depressedQuintic c d e f = quadraticFactor k n * cubicFactor k l m) :
    (martinelliExpandedPoly c d e f).eval k = 0 := by
  rw [← martinelliFactoredPoly_eq_martinelliExpandedPoly]
  obtain ⟨hc, hd, he, hf⟩ := depressedQuintic_eq_quadraticFactor_mul_cubicFactor_iff.mp hsplit
  exact martinelli_eq8_elimination hc hd he hf

/-- If a depressed quintic splits into five linear factors $(X - r_0)\cdots(X - r_4)$ with
$r_0 + r_1 + r_2 + r_3 + r_4 = 0$, then $r_0 + r_1$ is a root of Martinelli's degree-10
resolvent polynomial over any commutative ring `R`. -/
theorem eval_martinelliExpandedPoly_add_eq_zero_of_five_roots {R : Type*} [CommRing R]
    {c d e f r₀ r₁ r₂ r₃ r₄ : R} (hsum : r₀ + r₁ + r₂ + r₃ + r₄ = 0)
    (hroots : depressedQuintic c d e f =
      (X - C r₀) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) :
    (martinelliExpandedPoly c d e f).eval (r₀ + r₁) = 0 := by
  have hneg : -(r₂ + r₃ + r₄) = r₀ + r₁ := by
    linear_combination -hsum
  have hprod_id :
      (X - C r₀) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
        quadraticFactor (r₀ + r₁) (r₀ * r₁) *
          cubicFactor (-(r₂ + r₃ + r₄)) (r₂ * r₃ + r₂ * r₄ + r₃ * r₄) (-r₂ * r₃ * r₄) := by
    rw [quadraticFactor_def, cubicFactor_def]
    simp only [map_neg, map_add, map_mul]
    ring
  have hsplit : depressedQuintic c d e f =
      quadraticFactor (r₀ + r₁) (r₀ * r₁) *
        cubicFactor (r₀ + r₁) (r₂ * r₃ + r₂ * r₄ + r₃ * r₄) (-r₂ * r₃ * r₄) := by
    rw [hroots, hprod_id, hneg]
  exact eval_martinelliExpandedPoly_eq_zero_of_factorization hsplit

/-- For any five roots $r : \mathrm{Fin}\ 5 \to R$ summing to $0$ of a depressed quintic over a
commutative ring `R`, every pairwise sum $r_i + r_j$ ($i \neq j$) is a root of Martinelli's
degree-10 resolvent polynomial. -/
theorem eval_martinelliExpandedPoly_pair_sum_eq_zero {R : Type*} [CommRing R]
    {c d e f : R} {r : Fin 5 → R} (hsum : ∑ i : Fin 5, r i = 0)
    (hroots : depressedQuintic c d e f = ∏ i : Fin 5, (X - C (r i)))
    {i j : Fin 5} (hij : i ≠ j) :
    (martinelliExpandedPoly c d e f).eval (r i + r j) = 0 := by
  have hsum5 : r 0 + r 1 + r 2 + r 3 + r 4 = 0 := by
    simpa only [Fin.sum_univ_five, add_assoc] using hsum
  have hprod5 : depressedQuintic c d e f =
      (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) := by
    simpa only [Fin.prod_univ_five, mul_assoc] using hroots
  have h_apply : ∀ a b u v w : R, a + b + u + v + w = 0 →
      depressedQuintic c d e f = (X - C a) * (X - C b) * (X - C u) * (X - C v) * (X - C w) →
      (martinelliExpandedPoly c d e f).eval (a + b) = 0 :=
    fun _ _ _ _ _ hs hp ↦ eval_martinelliExpandedPoly_add_eq_zero_of_five_roots hs hp
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · exact h_apply (r 0) (r 1) (r 2) (r 3) (r 4) (by linear_combination hsum5) hprod5
  · exact h_apply (r 0) (r 2) (r 1) (r 3) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 0) (r 3) (r 1) (r 2) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 0) (r 4) (r 1) (r 2) (r 3) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 1) (r 0) (r 2) (r 3) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 1) (r 2) (r 0) (r 3) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 1) (r 3) (r 0) (r 2) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 1) (r 4) (r 0) (r 2) (r 3) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 2) (r 0) (r 1) (r 3) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 2) (r 1) (r 0) (r 3) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 2) (r 3) (r 0) (r 1) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 2) (r 4) (r 0) (r 1) (r 3) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 3) (r 0) (r 1) (r 2) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 3) (r 1) (r 0) (r 2) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 3) (r 2) (r 0) (r 1) (r 4) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 3) (r 4) (r 0) (r 1) (r 2) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 4) (r 0) (r 1) (r 2) (r 3) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 4) (r 1) (r 0) (r 2) (r 3) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 4) (r 2) (r 0) (r 1) (r 3) (by linear_combination hsum5) (by rw [hprod5]; ring)
  · exact h_apply (r 4) (r 3) (r 0) (r 1) (r 2) (by linear_combination hsum5) (by rw [hprod5]; ring)

/-- The canonical 10-element index set of unordered pairs $(i, j)$ with $i < j$ in `Fin 5`. -/
def quinticPairIndexSet : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 < p.2

/-- Membership characterization for `quinticPairIndexSet`. -/
@[simp]
theorem mem_quinticPairIndexSet (p : Fin 5 × Fin 5) :
    p ∈ quinticPairIndexSet ↔ p.1 < p.2 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

/-- **Universal Pairwise-Sum Resolvent Factorization**: over any commutative ring `R`, if
$X^5 + C X^3 + D X^2 + E X + F = \prod_{i=0}^4 (X - r_i)$ with $\sum_{i=0}^4 r_i = 0$, then
Martinelli's degree-10 resolvent polynomial factors completely into the 10 pairwise-sum linear
factors $\prod_{0 \le i < j \le 4} (X - (r_i + r_j))$. -/
theorem martinelliExpandedPoly_eq_prod_pair_sums {R : Type*} [CommRing R]
    {c d e f : R} {r : Fin 5 → R} (hsum : ∑ i : Fin 5, r i = 0)
    (hroots : depressedQuintic c d e f = ∏ i : Fin 5, (X - C (r i))) :
    martinelliExpandedPoly c d e f =
      ∏ p ∈ quinticPairIndexSet, (X - C (r p.1 + r p.2)) := by
  let U := MvPolynomial (Fin 4) ℤ
  let u : Fin 5 → U := fun i ↦ match i with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 1
    | 2 => MvPolynomial.X 2
    | 3 => MvPolynomial.X 3
    | 4 => -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3)
  let uc : U :=
    u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 0 * u 4 +
      u 1 * u 2 + u 1 * u 3 + u 1 * u 4 + u 2 * u 3 + u 2 * u 4 + u 3 * u 4
  let ud : U :=
    -(u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 1 * u 4 + u 0 * u 2 * u 3 +
      u 0 * u 2 * u 4 + u 0 * u 3 * u 4 + u 1 * u 2 * u 3 + u 1 * u 2 * u 4 +
      u 1 * u 3 * u 4 + u 2 * u 3 * u 4)
  let ue : U :=
    u 0 * u 1 * u 2 * u 3 + u 0 * u 1 * u 2 * u 4 + u 0 * u 1 * u 3 * u 4 +
      u 0 * u 2 * u 3 * u 4 + u 1 * u 2 * u 3 * u 4
  let uf : U := -(u 0 * u 1 * u 2 * u 3 * u 4)
  have husum : ∑ i : Fin 5, u i = 0 := by
    simp only [Fin.sum_univ_five, u]
    ring
  have huroots : depressedQuintic uc ud ue uf = ∏ i : Fin 5, (X - C (u i)) := by
    apply Polynomial.funext
    intro x
    simp only [Fin.prod_univ_five, eval_depressedQuintic, eval_mul, eval_sub, eval_X, eval_C,
      uc, ud, ue, uf, u]
    ring
  let K := FractionRing U
  let ι : U →+* K := algebraMap U K
  have hι_inj : Function.Injective ι := IsFractionRing.injective U K
  let Pu : K[X] := (martinelliExpandedPoly uc ud ue uf).map ι
  let Qu : K[X] := ∏ p ∈ quinticPairIndexSet, (X - C (ι (u p.1 + u p.2)))
  have hPu_monic : Pu.Monic := (monic_martinelliExpandedPoly uc ud ue uf).map ι
  have hQu_monic : Qu.Monic := monic_prod_of_monic _ _ fun p _ ↦ monic_X_sub_C _
  have hcard : quinticPairIndexSet.card = 10 := by decide
  have hQu_deg : Qu.natDegree = 10 := by
    rw [natDegree_prod_of_monic _ _ fun p _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have hPu_deg : Pu.natDegree = 10 := by
    rw [(monic_martinelliExpandedPoly uc ud ue uf).natDegree_map,
      natDegree_martinelliExpandedPoly]
  have hdiv : Qu ∣ Pu := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      apply isCoprime_X_sub_C_of_isUnit_sub
      apply IsUnit.mk0
      rw [sub_ne_zero]
      intro heq
      have hu_eq : u p.1 + u p.2 = u q.1 + u q.2 := hι_inj heq
      have heval := congrArg (MvPolynomial.eval (![1, 2, 4, 8] : Fin 4 → ℤ)) hu_eq
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      have hu_val : ∀ k : Fin 5,
          MvPolynomial.eval (![1, 2, 4, 8] : Fin 4 → ℤ) (u k) =
            (![1, 2, 4, 8, -15] : Fin 5 → ℤ) k := by
        intro k
        rcases k with ⟨_ | _ | _ | _ | _ | k, hk⟩
        · simp [u]
        · simp [u]
        · simp [u]
        · simp [u]
        · simp [u]
        · omega
      rw [MvPolynomial.eval_add, hu_val p.1, hu_val p.2, MvPolynomial.eval_add, hu_val q.1,
        hu_val q.2] at heval
      have hne_val : ∀ p₁ q₁ : Fin 5 × Fin 5, p₁.1 < p₁.2 → q₁.1 < q₁.2 → p₁ ≠ q₁ →
          (![1, 2, 4, 8, -15] : Fin 5 → ℤ) p₁.1 + (![1, 2, 4, 8, -15] : Fin 5 → ℤ) p₁.2 ≠
            (![1, 2, 4, 8, -15] : Fin 5 → ℤ) q₁.1 + (![1, 2, 4, 8, -15] : Fin 5 → ℤ) q₁.2 := by
        decide
      exact hne_val p q hp' hq' hpq heval
    · intro p hp
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      rw [dvd_iff_isRoot, IsRoot, eval_map, Polynomial.eval₂_hom,
        eval_martinelliExpandedPoly_pair_sum_eq_zero husum huroots (ne_of_lt hp'), map_zero]
  have heqK : (martinelliExpandedPoly uc ud ue uf).map ι =
      ∏ p ∈ quinticPairIndexSet, (X - C (ι (u p.1 + u p.2))) :=
    eq_of_monic_of_dvd_of_natDegree_le hQu_monic hPu_monic hdiv
      (by change Pu.natDegree ≤ Qu.natDegree; omega)
  have heqU_map : (martinelliExpandedPoly uc ud ue uf).map ι =
      (∏ p ∈ quinticPairIndexSet, (X - C (u p.1 + u p.2))).map ι := by
    rw [heqK, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have heqU : martinelliExpandedPoly uc ud ue uf =
      ∏ p ∈ quinticPairIndexSet, (X - C (u p.1 + u p.2)) :=
    Polynomial.map_injective ι hι_inj heqU_map
  let φ : U →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![r 0, r 1, r 2, r 3]
  have hr4 : r 4 = -(r 0 + r 1 + r 2 + r 3) := by
    have hsum5 : r 0 + r 1 + r 2 + r 3 + r 4 = 0 := by
      simpa only [Fin.sum_univ_five] using hsum
    calc r 4 = (r 0 + r 1 + r 2 + r 3 + r 4) - (r 0 + r 1 + r 2 + r 3) := by ring
      _ = 0 - (r 0 + r 1 + r 2 + r 3) := by rw [hsum5]
      _ = -(r 0 + r 1 + r 2 + r 3) := by ring
  have hφ_u : ∀ i : Fin 5, φ (u i) = r i := by
    intro i
    rcases i with ⟨_ | _ | _ | _ | _ | i, hi⟩
    · exact eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 0
    · exact eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 1
    · exact eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 2
    · exact eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 3
    · change φ (-(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3)) = r 4
      rw [map_neg, map_add, map_add, map_add,
        eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 0,
        eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 1,
        eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 2,
        eval₂Hom_X₄ (Int.castRingHom R) ![r 0, r 1, r 2, r 3] 3]
      exact hr4.symm
    · omega
  have hprod_map : (∏ i : Fin 5, (X - C (u i))).map φ = ∏ i : Fin 5, (X - C (r i)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hφ_u]
  have hc_map : φ uc = c := by
    have h3U : (depressedQuintic uc ud ue uf).coeff 3 = uc := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have h3R : (depressedQuintic c d e f).coeff 3 = c := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have hmapU := congrArg φ (congrArg (fun p : U[X] ↦ p.coeff 3) huroots)
    have hcoeff_prod : ((∏ i : Fin 5, (X - C (u i))).map φ).coeff 3 =
        φ ((∏ i : Fin 5, (X - C (u i))).coeff 3) := coeff_map _ _
    rw [hprod_map, ← hroots, h3R] at hcoeff_prod
    rw [h3U] at hmapU
    exact hmapU.trans hcoeff_prod.symm
  have hd_map : φ ud = d := by
    have h2U : (depressedQuintic uc ud ue uf).coeff 2 = ud := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have h2R : (depressedQuintic c d e f).coeff 2 = d := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have hmapU := congrArg φ (congrArg (fun p : U[X] ↦ p.coeff 2) huroots)
    have hcoeff_prod : ((∏ i : Fin 5, (X - C (u i))).map φ).coeff 2 =
        φ ((∏ i : Fin 5, (X - C (u i))).coeff 2) := coeff_map _ _
    rw [hprod_map, ← hroots, h2R] at hcoeff_prod
    rw [h2U] at hmapU
    exact hmapU.trans hcoeff_prod.symm
  have he_map : φ ue = e := by
    have h1U : (depressedQuintic uc ud ue uf).coeff 1 = ue := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have h1R : (depressedQuintic c d e f).coeff 1 = e := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have hmapU := congrArg φ (congrArg (fun p : U[X] ↦ p.coeff 1) huroots)
    have hcoeff_prod : ((∏ i : Fin 5, (X - C (u i))).map φ).coeff 1 =
        φ ((∏ i : Fin 5, (X - C (u i))).coeff 1) := coeff_map _ _
    rw [hprod_map, ← hroots, h1R] at hcoeff_prod
    rw [h1U] at hmapU
    exact hmapU.trans hcoeff_prod.symm
  have hf_map : φ uf = f := by
    have h0U : (depressedQuintic uc ud ue uf).coeff 0 = uf := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have h0R : (depressedQuintic c d e f).coeff 0 = f := by
      simp only [depressedQuintic_def, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C]
      norm_num
    have hmapU := congrArg φ (congrArg (fun p : U[X] ↦ p.coeff 0) huroots)
    have hcoeff_prod : ((∏ i : Fin 5, (X - C (u i))).map φ).coeff 0 =
        φ ((∏ i : Fin 5, (X - C (u i))).coeff 0) := coeff_map _ _
    rw [hprod_map, ← hroots, h0R] at hcoeff_prod
    rw [h0U] at hmapU
    exact hmapU.trans hcoeff_prod.symm
  have hmap_final := congrArg (Polynomial.map φ) heqU
  rw [map_martinelliExpandedPoly, hc_map, hd_map, he_map, hf_map, Polynomial.map_prod]
    at hmap_final
  refine hmap_final.trans (Finset.prod_congr rfl fun p _ ↦ ?_)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [map_add, hφ_u, hφ_u]

end ForwardAndPairwiseSums

section ConverseSplitting

/-- **Converse Splitting Theorem (unit denominator)**: over any commutative ring `R`, if $k$ is a
root of `martinelliExpandedPoly c d e f` and $5 k^3 + c k - d$ is a unit `u`, then setting
$n = (2(k^5 + c k^3 + d k^2 + e k) - f) u^{-1}$, $l = c - n + k^2$, and $m = d - n k + l k$
splits `depressedQuintic c d e f` into `quadraticFactor k n * cubicFactor k l m`. -/
theorem depressedQuintic_splits_from_martinelli_root_unit {R : Type*} [CommRing R]
    {c d e f k : R} (hk : (martinelliExpandedPoly c d e f).eval k = 0)
    (u : Rˣ) (hu : (u : R) = 5 * k ^ 3 + c * k - d) :
    let n : R := (2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) * (u⁻¹ : Rˣ)
    let l : R := c - n + k ^ 2
    let m : R := d - n * k + l * k
    depressedQuintic c d e f = quadraticFactor k n * cubicFactor k l m := by
  intro n l m
  rw [depressedQuintic_eq_quadraticFactor_mul_cubicFactor_iff]
  have hfact : (martinelliFactoredPoly c d e f).eval k = 0 := by
    rw [martinelliFactoredPoly_eq_martinelliExpandedPoly]
    exact hk
  rw [eval_martinelliFactoredPoly] at hfact
  have hn_mul : (5 * k ^ 3 + c * k - d) * n =
      2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f := by
    dsimp [n]
    rw [← hu, mul_comm (u : R), mul_assoc, Units.inv_mul, mul_one]
  have hstep : (5 * k ^ 3 + c * k - d) ^ 2 * (n * l - k * m - e) =
      ((2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) *
          (13 * k ^ 5 + 6 * c * k ^ 3 - 5 * d * k ^ 2 + (-2 * e + c ^ 2) * k + f - d * c) -
        (k ^ 4 + c * k ^ 2 + d * k + e) * (5 * k ^ 3 + c * k - d) ^ 2) +
      ((2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) - (5 * k ^ 3 + c * k - d) * n) *
        ((5 * k ^ 3 + c * k - d) * n -
          (13 * k ^ 5 + 6 * c * k ^ 3 - 5 * d * k ^ 2 + (-2 * e + c ^ 2) * k + f - d * c)) := by
    dsimp [m, l]
    ring
  rw [hfact, hn_mul, sub_self, zero_mul, add_zero] at hstep
  have hzero_e : (u : R) ^ 2 * (n * l - k * m - e) = 0 := by
    rw [hu]
    exact hstep
  have hmul0 := congrArg (fun x : R ↦ (u⁻¹ : Rˣ) * ((u⁻¹ : Rˣ) * x)) hzero_e
  simp only [mul_zero] at hmul0
  have hcancel : (u⁻¹ : Rˣ) * ((u⁻¹ : Rˣ) * ((u : R) ^ 2 * (n * l - k * m - e))) =
      n * l - k * m - e := by
    calc (u⁻¹ : Rˣ) * ((u⁻¹ : Rˣ) * ((u : R) ^ 2 * (n * l - k * m - e)))
      _ = ((u⁻¹ : Rˣ) * (u : R)) * (((u⁻¹ : Rˣ) * (u : R)) * (n * l - k * m - e)) := by ring
      _ = n * l - k * m - e := by simp
  rw [hcancel] at hmul0
  refine ⟨by dsimp [l]; ring, by dsimp [m]; ring, sub_eq_zero.mp hmul0, ?_⟩
  have hquad_rel : n * (3 * k ^ 2 + c - n) - (k ^ 4 + c * k ^ 2 + d * k + e) = 0 := by
    have hdiff : n * (3 * k ^ 2 + c - n) - (k ^ 4 + c * k ^ 2 + d * k + e) =
        n * l - k * m - e := by
      dsimp [m, l]
      ring
    exact hdiff.trans hmul0
  have hmn_id : m * n - f =
      2 * k * (n * (3 * k ^ 2 + c - n) - (k ^ 4 + c * k ^ 2 + d * k + e)) -
        ((5 * k ^ 3 + c * k - d) * n - (2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f)) := by
    dsimp [m, l]
    ring
  rw [hquad_rel, hn_mul, sub_self, mul_zero, sub_self] at hmn_id
  exact sub_eq_zero.mp hmn_id

/-- **Converse Quintic-Splitting Theorem**: over any field `K`, if $k$ is a root of Martinelli's
degree-10 resolvent polynomial and $5 k^3 + C k - D \neq 0$, then setting
$$n = \frac{2(k^5 + C k^3 + D k^2 + E k) - F}{5 k^3 + C k - D}, \qquad
  l = C - n + k^2, \qquad
  m = D - n k + l k,$$
splits the depressed quintic $X^5 + C X^3 + D X^2 + E X + F$ into the quadratic factor
$X^2 - k X + n$ and the cubic factor $X^3 + k X^2 + l X + m$. Moreover, when $n \neq 0$,
$m = F / n$. -/
theorem depressedQuintic_splits_from_martinelli_root {K : Type*} [Field K]
    {c d e f k : K} (hk : (martinelliExpandedPoly c d e f).eval k = 0)
    (hden : 5 * k ^ 3 + c * k - d ≠ 0) :
    let n : K := (2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) / (5 * k ^ 3 + c * k - d)
    let l : K := c - n + k ^ 2
    let m : K := d - n * k + l * k
    depressedQuintic c d e f = quadraticFactor k n * cubicFactor k l m ∧
      (n ≠ 0 → m = f / n) := by
  intro n l m
  let u : Kˣ := Units.mk0 (5 * k ^ 3 + c * k - d) hden
  have hsplit : depressedQuintic c d e f = quadraticFactor k n * cubicFactor k l m := by
    simpa only [n, l, m, u, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv] using
      depressedQuintic_splits_from_martinelli_root_unit hk u rfl
  refine ⟨hsplit, ?_⟩
  intro hn
  have hcoeffs := depressedQuintic_eq_quadraticFactor_mul_cubicFactor_iff.mp hsplit
  exact eq_div_of_mul_eq hn hcoeffs.2.2.2

/-- **Quintic Root Reduction Equivalence**: over any field `K`, given a root $k$ of Martinelli's
degree-10 resolvent with $5 k^3 + C k - D \neq 0$, the roots of $X^5 + C X^3 + D X^2 + E X + F$
in `K` are precisely the union of the roots of the quadratic $X^2 - k X + n$ and the cubic
$X^3 + k X^2 + l X + m$. -/
theorem root_depressedQuintic_iff_of_martinelli_root {K : Type*} [Field K]
    {c d e f k x : K} (hk : (martinelliExpandedPoly c d e f).eval k = 0)
    (hden : 5 * k ^ 3 + c * k - d ≠ 0) :
    let n : K := (2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) / (5 * k ^ 3 + c * k - d)
    let l : K := c - n + k ^ 2
    let m : K := d - n * k + l * k
    (depressedQuintic c d e f).eval x = 0 ↔
      x ^ 2 - k * x + n = 0 ∨ x ^ 3 + k * x ^ 2 + l * x + m = 0 := by
  intro n l m
  have hsplit := (depressedQuintic_splits_from_martinelli_root hk hden).1
  rw [hsplit, eval_mul, eval_quadraticFactor, eval_cubicFactor, mul_eq_zero]

end ConverseSplitting

end

end Papers.arxiv_2110_08730
