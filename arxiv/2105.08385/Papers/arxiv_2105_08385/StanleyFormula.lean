module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Peter Lindqvist, "Two Formulas for Plane Partitions",
arXiv:2105.08385 (v1), https://arxiv.org/abs/2105.08385.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Combinatorics.PlanePartition.BipartiteMajor
public import PaperLib.Combinatorics.PlanePartition.StanleyTrace
public import PaperLib.Combinatorics.PlanePartition.Trace
public import Papers.arxiv_2105_08385.EulerIdentities

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort

/-!
# Stanley's Trace Generating Formula and Numerator Positivity for Plane Partitions

This module formalizes equation ``, Section 2 preliminaries, and Section 3 of
Peter Lindqvist, *"Two Formulas for Plane Partitions"*, `arXiv:2105.08385v1`
(`main.tex`, lines 73–86 and 100–183), inside
`namespace Papers.arxiv_2105_08385`:

1. **Stanley numerator polynomials $g_n(X)$**:
   Defines $g_n(X) \in \mathbb{Z}[X]$ (`stanleyNumerator`) and its universal commutative ring
   specialization (`stanleyNumeratorR`) by Lindqvist's Section 3 Gaussian--Cayley recurrence
   $$g_n(X) = \sum_{k=1}^{n} \binom{n}{k}_X ((n - k + 1))\cdots((n - 1)) g_{n - k}(X) X^{n - k},$$
   with $g_0(X) = 1$, evaluates $g_1(X) = 1$, $g_2(X) = 1 + X^2$, and
   $g_3(X) = 1 + X^2 + 2 X^3 + X^4 + X^6$, and identifies $g_n(X)$ with the Garsia--Gessel
   bipartite permutation polynomial `Equiv.Perm.biMajorPoly n`, establishing nonnegativity of all
   coefficients, $g_n(0) = 1$, $g_n(1) = n!$, $g_n \ne 0$, and $\deg g_n = n(n - 1)$ for $n \ge 1$.
2. **Lindqvist's Euler-shift derivation of ``**:
   Defines the $m$-th factor $(1 - a x^{m + 1})^{-(m + 1)}$ (`stanleyProdFactor`) and infinite
   product `stanleyProdSeries`, proves the $a \mapsto x a$ shift identity via Euler's reciprocal
   bivariate series (`stanleyProdSeries_eq_eulerInvSeries_mul_rescale`), derives the coefficient
   recurrence (`coeff_stanleyProdSeries_rec`) and auxiliary $b_n(X)$ recurrence
   (`stanleyAuxSeries_mul_sub_X_pow`), and concludes the closed form
   $[a^n]\,\prod_{m \ge 1}(1 - a x^m)^{-m} = g_n(x) x^n / (((1))\cdots((n)))^2$ together with its
   `HasProd`, `tprod`, and `1 + tsum` topological identities.
3. **Combinatorial trace enumeration and Section 2 benchmarks**:
   Identifies `stanleyProdSeries` with `PlanePartition.traceGeneratingSeries` and
   `PowerSeries.coeff n (stanleyProdSeries R)` with `Combinatorics.weakBipartiteSeries R n`,
   verifies the $a^2$-coefficient expansion $x^2 + 2 x^3 + 6 x^4 + 10 x^5 + \cdots$, and matches
   the coefficient $c_{4, 2} = 6$ with $|\{\pi \mid |\pi| = 4 \wedge \mathrm{tr}(\pi) = 2\}| = 6$.

## Main declarations

- `Papers.arxiv_2105_08385.stanleyNumerator`,
  `Papers.arxiv_2105_08385.stanleyNumerator_zero`,
  `Papers.arxiv_2105_08385.stanleyNumerator_of_pos`,
  `Papers.arxiv_2105_08385.stanleyNumeratorR`,
  `Papers.arxiv_2105_08385.stanleyNumeratorR_zero`,
  `Papers.arxiv_2105_08385.stanleyNumeratorR_of_pos`,
  `Papers.arxiv_2105_08385.stanleyNumerator_one`,
  `Papers.arxiv_2105_08385.stanleyNumerator_two`,
  `Papers.arxiv_2105_08385.stanleyNumerator_three`,
  `Papers.arxiv_2105_08385.stanleyNumerator_eq_biMajorPoly`,
  `Papers.arxiv_2105_08385.coeff_stanleyNumerator_nonneg`,
  `Papers.arxiv_2105_08385.coeff_zero_stanleyNumerator`,
  `Papers.arxiv_2105_08385.eval_one_stanleyNumerator`,
  `Papers.arxiv_2105_08385.natDegree_stanleyNumerator`,
  `Papers.arxiv_2105_08385.stanleyNumerator_ne_zero`,
  `Papers.arxiv_2105_08385.exists_zero_coeff_stanleyNumerator_two`,
  `Papers.arxiv_2105_08385.coeff_one_stanleyNumerator_summand_two_two_neg`,
  `Papers.arxiv_2105_08385.sum_cayleyPoly_three_ne_cayleyPolyProd`.
- `Papers.arxiv_2105_08385.stanleyProdFactor`,
  `Papers.arxiv_2105_08385.stanleyProdFactor_eq_stanleyFactor`,
  `Papers.arxiv_2105_08385.stanleyProdSeries`,
  `Papers.arxiv_2105_08385.stanleyProdSeries_eq_traceGeneratingSeries`,
  `Papers.arxiv_2105_08385.stanleyProdSeries_eq_eulerInvSeries_mul_rescale`,
  `Papers.arxiv_2105_08385.coeff_stanleyProdSeries_rec`,
  `Papers.arxiv_2105_08385.stanleyAuxSeries`,
  `Papers.arxiv_2105_08385.stanleyAuxSeries_mul_sub_X_pow`,
  `Papers.arxiv_2105_08385.stanleyAuxSeries_rec`,
  `Papers.arxiv_2105_08385.cayleySeriesProd_sq_mul_coeff_stanleyProdSeries`,
  `Papers.arxiv_2105_08385.coeff_stanleyProdSeries_eq`,
  `Papers.arxiv_2105_08385.hasProd_stanleyProdFactor`,
  `Papers.arxiv_2105_08385.tprod_stanleyProdFactor`,
  `Papers.arxiv_2105_08385.tprod_stanleyProdFactor_eq_one_add_tsum`,
  `Papers.arxiv_2105_08385.sum_cayleySeriesFactor_three_ne_cayleySeriesProd`,
  `Papers.arxiv_2105_08385.printed_stanley_third_factor_fails_coeff_one_one`.
- `Papers.arxiv_2105_08385.tprod_stanleyProdFactor_eq_traceGeneratingSeries`,
  `Papers.arxiv_2105_08385.coeff_traceGeneratingSeries_eq_weakBipartiteSeries`,
  `Papers.arxiv_2105_08385.coeff_two_stanleyProdSeries_expansion`,
  `Papers.arxiv_2105_08385.natCard_volume_four`,
  `Papers.arxiv_2105_08385.natCard_volume_four_trace_two_eq_coeff`.

## Source correspondence

Source file: `main.tex` (`arXiv:2105.08385v1`):
- Section 1, ``, initial terms, and boxed formula (`main.tex:73-80, 101`):
  `Papers.arxiv_2105_08385.hasProd_stanleyProdFactor`,
  `Papers.arxiv_2105_08385.tprod_stanleyProdFactor`,
  `Papers.arxiv_2105_08385.tprod_stanleyProdFactor_eq_one_add_tsum`,
  `Papers.arxiv_2105_08385.printed_stanley_third_factor_fails_coeff_one_one`,
  `Papers.arxiv_2105_08385.stanleyNumerator_one`,
  `Papers.arxiv_2105_08385.stanleyNumerator_two`,
  `Papers.arxiv_2105_08385.stanleyNumerator_three`.
- Section 2, plane partition trace preliminaries and $n = 4, \mathrm{tr} = 2$ example
  (`main.tex:106-138`): `Papers.arxiv_2105_08385.stanleyProdFactor_eq_stanleyFactor`,
  `Papers.arxiv_2105_08385.stanleyProdSeries_eq_traceGeneratingSeries`,
  `Papers.arxiv_2105_08385.tprod_stanleyProdFactor_eq_traceGeneratingSeries`,
  `Papers.arxiv_2105_08385.coeff_traceGeneratingSeries_eq_weakBipartiteSeries`,
  `Papers.arxiv_2105_08385.coeff_two_stanleyProdSeries_expansion`,
  `Papers.arxiv_2105_08385.natCard_volume_four`,
  `Papers.arxiv_2105_08385.natCard_volume_four_trace_two_eq_coeff` (with imported
  `PlanePartition.natCard_volume_four` and `PlanePartition.natCard_volume_four_trace_two`).
- Section 3, proof of `` (`main.tex:140-183`):
  `Papers.arxiv_2105_08385.stanleyProdSeries_eq_eulerInvSeries_mul_rescale`,
  `Papers.arxiv_2105_08385.coeff_stanleyProdSeries_rec`,
  `Papers.arxiv_2105_08385.stanleyAuxSeries`,
  `Papers.arxiv_2105_08385.stanleyAuxSeries_mul_sub_X_pow`,
  `Papers.arxiv_2105_08385.stanleyAuxSeries_rec`,
  `Papers.arxiv_2105_08385.cayleySeriesProd_sq_mul_coeff_stanleyProdSeries`,
  `Papers.arxiv_2105_08385.coeff_stanleyProdSeries_eq`,
  `Papers.arxiv_2105_08385.sum_cayleySeriesFactor_three_ne_cayleySeriesProd`,
  `Papers.arxiv_2105_08385.stanleyNumerator`,
  `Papers.arxiv_2105_08385.stanleyNumerator_of_pos`,
  `Papers.arxiv_2105_08385.stanleyNumerator_eq_biMajorPoly`,
  `Papers.arxiv_2105_08385.coeff_stanleyNumerator_nonneg`,
  `Papers.arxiv_2105_08385.coeff_zero_stanleyNumerator`,
  `Papers.arxiv_2105_08385.eval_one_stanleyNumerator`,
  `Papers.arxiv_2105_08385.natDegree_stanleyNumerator`,
  `Papers.arxiv_2105_08385.stanleyNumerator_ne_zero`,
  `Papers.arxiv_2105_08385.exists_zero_coeff_stanleyNumerator_two`,
  `Papers.arxiv_2105_08385.coeff_one_stanleyNumerator_summand_two_two_neg`,
  `Papers.arxiv_2105_08385.sum_cayleyPoly_three_ne_cayleyPolyProd`.

## Formalization notes

- On `main.tex:75`, the third factor of Stanley's product is printed with exponent omission on $x$
  as $\frac{1}{(1 - a x)^3}$ in place of $\frac{1}{(1 - a x^3)^3}$ (whereas `main.tex:101, 134, 143`
  write $\prod_{n=1}^{\infty} (1 - a x^n)^{-n}$);
  `Papers.arxiv_2105_08385.printed_stanley_third_factor_fails_coeff_one_one` proves that
  replacing the third factor by $(1 - a x)^{-3}$ yields $[x^1][a^1] = 4 \ne 1$, and
  `Papers.arxiv_2105_08385.stanleyProdFactor` uses `eulerInvFactor R m ^ (m + 1)`.
- On `main.tex:168-170`, the ellipsis in the denominator of the displayed $b_n x^{-n}$ expansion is
  printed with $+$ signs ($\syl{1}\syl{2}\syl{3} + \cdots + \syl{k}$) in place of multiplication
  $\syl{1}\syl{2}\cdots\syl{k}$;
  `Papers.arxiv_2105_08385.sum_cayleyPoly_three_ne_cayleyPolyProd` and
  `Papers.arxiv_2105_08385.sum_cayleySeriesFactor_three_ne_cayleySeriesProd` record the
  counterexample at $k = 3$, and `Papers.arxiv_2105_08385.stanleyAuxSeries_mul_sub_X_pow` uses
  the multiplicative Cayley product.
- On `main.tex:76, 182`, $g_n(x)$ is described as having "positive integer coefficients" (meaning
  nonnegative integer coefficients with $g_n \ne 0$, as already visible in $g_2(x) = 1 + x^2$ on
  `main.tex:79`); moreover, in the recurrence on `main.tex:180`, the Cayley factors
  $\syl{m} = 1 - x^m$ have negative sign on $-x^m$
  (`Papers.arxiv_2105_08385.coeff_one_stanleyNumerator_summand_two_two_neg`), so coefficient
  nonnegativity does not follow from termwise positivity of that recurrence alone.
  `Papers.arxiv_2105_08385.stanleyNumerator_eq_biMajorPoly` proves
  $g_n = \mathrm{biMajorPoly}(n)$, establishing
  `Papers.arxiv_2105_08385.coeff_stanleyNumerator_nonneg` and
  `Papers.arxiv_2105_08385.stanleyNumerator_ne_zero`, while
  `Papers.arxiv_2105_08385.exists_zero_coeff_stanleyNumerator_two` records $[X^1] g_2(X) = 0$.
-/

public section

namespace Papers.arxiv_2105_08385
open scoped Finset Polynomial PowerSeries

/-! ### Stanley numerator polynomials $g_n(X)$ -/

section StanleyNumerator
open QAnalogue

/-- **Stanley's trace numerator polynomial** $g_n(X) \in \mathbb{Z}[X]$, defined recursively by
$g_0(X) = 1$ and, for $n \ge 1$,
$g_n(X) = \sum_{k=1}^n \binom{n}{k}_X ((n - k + 1))\cdots((n - 1)) g_{n - k}(X) X^{n - k}$. -/
noncomputable def stanleyNumerator : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
      polyQBinom ℤ (n + 1) k.1 * cayleyIntervalProd ℤ (n + 1 - k.1 + 1) (n + 1) *
        stanleyNumerator (n + 1 - k.1) * Polynomial.X ^ (n + 1 - k.1)
decreasing_by
  have hk := (Finset.mem_Icc.mp k.2).1
  omega

/-- Base value $g_0(X) = 1$. -/
@[simp, grind =] theorem stanleyNumerator_zero : stanleyNumerator 0 = 1 := by
  rw [stanleyNumerator]

/-- Explicit Gaussian--Cayley recurrence for `stanleyNumerator` when $1 \le n$. -/
theorem stanleyNumerator_of_pos {n : ℕ} (hn : 1 ≤ n) :
    stanleyNumerator n =
      ∑ k ∈ Finset.Icc 1 n,
        polyQBinom ℤ n k * cayleyIntervalProd ℤ (n - k + 1) n *
          stanleyNumerator (n - k) * Polynomial.X ^ (n - k) := by
  rcases n with _ | m
  · omega
  · conv_lhs => rw [stanleyNumerator]
    exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun k ↦
      polyQBinom ℤ (m + 1) k * cayleyIntervalProd ℤ (m + 1 - k + 1) (m + 1) *
        stanleyNumerator (m + 1 - k) * Polynomial.X ^ (m + 1 - k)

/-- Universal commutative-ring specialization $g_n(X) \in R[X]$ obtained by mapping
`stanleyNumerator n` along `Int.castRingHom R`. -/
noncomputable def stanleyNumeratorR (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (stanleyNumerator n).map (Int.castRingHom R)

/-- Explicit `Polynomial.map` formula for `stanleyNumeratorR`. -/
theorem stanleyNumeratorR_def (R : Type*) [CommRing R] (n : ℕ) :
    stanleyNumeratorR R n = (stanleyNumerator n).map (Int.castRingHom R) := by rfl

@[simp, grind =] theorem stanleyNumeratorR_int (n : ℕ) :
    stanleyNumeratorR ℤ n = stanleyNumerator n := by
  simp [stanleyNumeratorR_def]

@[simp, grind =] theorem stanleyNumeratorR_zero (R : Type*) [CommRing R] :
    stanleyNumeratorR R 0 = 1 := by
  simp [stanleyNumeratorR_def]

private lemma map_cayleyPoly_int (R : Type*) [CommRing R] (m : ℕ) :
    (cayleyPoly ℤ m).map (Int.castRingHom R) = cayleyPoly R m := by
  simp [cayleyPoly_def]

private lemma map_cayleyIntervalProd_int (R : Type*) [CommRing R] (a b : ℕ) :
    (cayleyIntervalProd ℤ a b).map (Int.castRingHom R) = cayleyIntervalProd R a b := by
  rw [cayleyIntervalProd_def, cayleyIntervalProd_def, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ map_cayleyPoly_int R j

/-- Gaussian--Cayley recurrence for `stanleyNumeratorR R n` over any commutative ring $R$
when $1 \le n$. -/
theorem stanleyNumeratorR_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    stanleyNumeratorR R n =
      ∑ k ∈ Finset.Icc 1 n,
        polyQBinom R n k * cayleyIntervalProd R (n - k + 1) n *
          stanleyNumeratorR R (n - k) * Polynomial.X ^ (n - k) := by
  rw [stanleyNumeratorR_def, stanleyNumerator_of_pos hn, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_polyQBinom,
    map_cayleyIntervalProd_int, stanleyNumeratorR_def]

private lemma sum_Icc_one_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 1, f k = f 1 := by simp

private lemma sum_Icc_one_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [h]; simp

private lemma sum_Icc_one_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  have h : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma polyQBinom_self_eq_one (R : Type*) [CommRing R] (n : ℕ) :
    polyQBinom R n n = 1 := by
  rw [polyQBinom_def, qBinom_self]

private lemma polyQBinom_two_one (R : Type*) [CommRing R] :
    polyQBinom R 2 1 = 1 + Polynomial.X := by
  rw [polyQBinom_succ_succ, polyQBinom_self_eq_one, polyQBinom_zero_right]
  ring

private lemma polyQBinom_three_one (R : Type*) [CommRing R] :
    polyQBinom R 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [polyQBinom_succ_succ, polyQBinom_two_one, polyQBinom_zero_right]
  ring

private lemma polyQBinom_three_two (R : Type*) [CommRing R] :
    polyQBinom R 3 2 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [polyQBinom_succ_succ, polyQBinom_self_eq_one, polyQBinom_two_one]
  ring

/-- Small-$n$ evaluation $g_1(X) = 1$. -/
@[simp, grind =] theorem stanleyNumerator_one : stanleyNumerator 1 = 1 := by
  rw [stanleyNumerator_of_pos le_rfl, sum_Icc_one_one, polyQBinom_self_eq_one]
  simp

/-- Small-$n$ evaluation $g_2(X) = 1 + X^2$. -/
theorem stanleyNumerator_two : stanleyNumerator 2 = 1 + Polynomial.X ^ 2 := by
  rw [stanleyNumerator_of_pos (by decide : 1 ≤ 2), sum_Icc_one_two]
  have h22 : cayleyIntervalProd ℤ 2 2 = 1 := cayleyIntervalProd_of_ge ℤ le_rfl
  have h12 : cayleyIntervalProd ℤ 1 2 = 1 - Polynomial.X := by
    rw [cayleyIntervalProd_def, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
      cayleyPoly_def, pow_one]
  simp only [Nat.reduceSub, Nat.reduceAdd, polyQBinom_two_one, polyQBinom_self_eq_one,
    stanleyNumerator_one, stanleyNumerator_zero, h22, h12]
  ring

/-- Small-$n$ evaluation $g_3(X) = 1 + X^2 + 2 X^3 + X^4 + X^6$. -/
theorem stanleyNumerator_three :
    stanleyNumerator 3 =
      1 + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [stanleyNumerator_of_pos (by decide : 1 ≤ 3), sum_Icc_one_three]
  have h33 : cayleyIntervalProd ℤ 3 3 = 1 := cayleyIntervalProd_of_ge ℤ le_rfl
  have h23 : cayleyIntervalProd ℤ 2 3 = 1 - Polynomial.X ^ 2 := by
    rw [cayleyIntervalProd_def, show Finset.Ico 2 3 = {2} by decide, Finset.prod_singleton,
      cayleyPoly_def]
  have h13 : cayleyIntervalProd ℤ 1 3 = (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) := by
    rw [cayleyIntervalProd_def, show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.prod_pair (by decide), cayleyPoly_def, cayleyPoly_def, pow_one]
  simp only [Nat.reduceSub, Nat.reduceAdd, polyQBinom_three_one, polyQBinom_three_two,
    polyQBinom_self_eq_one, stanleyNumerator_two, stanleyNumerator_one, stanleyNumerator_zero,
    h33, h23, h13]
  ring

/-- The linear coefficient $[X^1]\,g_2(X)$ vanishes, showing that $g_n(X)$ can have zero internal
coefficients even though $g_n(X)$ is nonzero with nonnegative integer coefficients. -/
theorem exists_zero_coeff_stanleyNumerator_two : (stanleyNumerator 2).coeff 1 = 0 := by
  rw [stanleyNumerator_two]
  simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]

/-- At $n = 2, k = 2$, the individual recurrence summand
$\binom{2}{2}_X ((1)) g_0(X) X^0$ equals $1 - X$ and has negative linear coefficient $-1 < 0$. -/
theorem coeff_one_stanleyNumerator_summand_two_two_neg :
    (polyQBinom ℤ 2 2 * cayleyIntervalProd ℤ 1 2 * stanleyNumerator 0 *
      Polynomial.X ^ 0).coeff 1 < 0 := by
  have h12 : cayleyIntervalProd ℤ 1 2 = 1 - Polynomial.X := by
    rw [cayleyIntervalProd_def, show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton,
      cayleyPoly_def, pow_one]
  rw [polyQBinom_self_eq_one, h12, stanleyNumerator_zero]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- The additive sum $((1)) + ((2)) + ((3))$ in $\mathbb{Z}[X]$ has constant term $3$ and therefore
disagrees with the multiplicative Cayley product `cayleyPolyProd ℤ 3`. -/
theorem sum_cayleyPoly_three_ne_cayleyPolyProd :
    (∑ j ∈ Finset.Icc 1 3, cayleyPoly ℤ j) ≠ cayleyPolyProd ℤ 3 := fun h ↦ by
  have heval := congrArg (Polynomial.eval (0 : ℤ)) h
  rw [sum_Icc_one_three, cayleyPolyProd_succ, cayleyPolyProd_succ, cayleyPolyProd_succ,
    cayleyPolyProd_zero] at heval
  norm_num [cayleyPoly_def] at heval

end StanleyNumerator

/-! ### Section 3 Euler-shift derivation and closed form of `` -/

section StanleyDerivation

variable (R : Type*) [CommRing R]

/-- The $m$-th factor $(1 - a x^{m + 1})^{-(m + 1)} \in (R\llbracket X \rrbracket)\llbracket X
\rrbracket$ of Stanley's bivariate infinite product (`eulerInvFactor R m ^ (m + 1)`). -/
noncomputable def stanleyProdFactor (m : ℕ) : (R⟦X⟧)⟦X⟧ :=
  eulerInvFactor R m ^ (m + 1)

/-- Explicit formula for `stanleyProdFactor`. -/
theorem stanleyProdFactor_def (m : ℕ) :
    stanleyProdFactor R m = eulerInvFactor R m ^ (m + 1) := by rfl

/-- `stanleyProdFactor R m` coincides identically with `PlanePartition.stanleyFactor R m`. -/
theorem stanleyProdFactor_eq_stanleyFactor (m : ℕ) :
    stanleyProdFactor R m = PlanePartition.stanleyFactor R m := by
  rw [stanleyProdFactor_def, eulerInvFactor_def, PlanePartition.stanleyFactor_def]

@[simp] theorem constantCoeff_stanleyProdFactor (m : ℕ) :
    PowerSeries.constantCoeff (stanleyProdFactor R m) = 1 := by
  rw [stanleyProdFactor_def, map_pow, constantCoeff_eulerInvFactor, one_pow]

/-- Every positive-$a$-degree coefficient of `stanleyProdFactor R m` is divisible by $x^{m + 1}$. -/
theorem dvd_coeff_stanleyProdFactor (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (stanleyProdFactor R m) :=
  dvd_coeff_pow_of_dvd_coeff (fun _ h ↦ dvd_coeff_eulerInvFactor R m h) (m + 1) hj

/-- Rescaling $a \mapsto x a$ multiplies `stanleyProdFactor R m` by `eulerInvFactor R (m + 1)` to
give `stanleyProdFactor R (m + 1)`. -/
theorem eulerInvFactor_succ_mul_rescale_stanleyProdFactor (m : ℕ) :
    eulerInvFactor R (m + 1) *
        PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdFactor R m) =
      stanleyProdFactor R (m + 1) := by
  rw [stanleyProdFactor_def, stanleyProdFactor_def, map_pow, rescale_X_eulerInvFactor, ← pow_succ']

/-- **Stanley's bivariate infinite-product series**
$\prod_{m=0}^{\infty} (1 - a x^{m + 1})^{-(m + 1)} \in (R\llbracket X \rrbracket)\llbracket X
\rrbracket$, defined algebraically via `bivariateInfProd`. -/
noncomputable def stanleyProdSeries : (R⟦X⟧)⟦X⟧ :=
  bivariateInfProd (stanleyProdFactor R)

/-- Explicit `bivariateInfProd` formula for `stanleyProdSeries`. -/
theorem stanleyProdSeries_def :
    stanleyProdSeries R = bivariateInfProd (stanleyProdFactor R) := by rfl

@[simp] theorem constantCoeff_stanleyProdSeries :
    PowerSeries.constantCoeff (stanleyProdSeries R) = 1 :=
  constantCoeff_bivariateInfProd (constantCoeff_stanleyProdFactor R)

@[simp] theorem coeff_zero_stanleyProdSeries :
    PowerSeries.coeff 0 (stanleyProdSeries R) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_stanleyProdSeries]

/-- **Bridge between Stanley's infinite product and plane-partition traces**: over any commutative
ring $R$, `stanleyProdSeries R` equals `PlanePartition.traceGeneratingSeries R`. -/
theorem stanleyProdSeries_eq_traceGeneratingSeries :
    stanleyProdSeries R = PlanePartition.traceGeneratingSeries R := by
  ext j i
  rw [stanleyProdSeries_def,
    coeff_coeff_bivariateInfProd_eq_prod_of_subset (constantCoeff_stanleyProdFactor R)
      (fun m _ hj ↦ dvd_coeff_stanleyProdFactor R m hj) (le_rfl : Finset.range i ⊆ Finset.range i),
    PlanePartition.coeff_coeff_traceGeneratingSeries_eq_prod R (le_rfl : i ≤ i)]
  simp_rw [stanleyProdFactor_eq_stanleyFactor]

/-- **Euler-shift factorization of `stanleyProdSeries`**: over any commutative ring $R$, rescaling
$a \mapsto x a$ and factoring out Euler's reciprocal bivariate series yields
$S(x, a) = E(x, a) \cdot S(x, x a)$. -/
theorem stanleyProdSeries_eq_eulerInvSeries_mul_rescale :
    stanleyProdSeries R =
      eulerInvSeries R * PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdSeries R) := by
  have hsf0 := constantCoeff_stanleyProdFactor R
  have hsfd := fun m (j : ℕ) (hj : 1 ≤ j) ↦ dvd_coeff_stanleyProdFactor R m hj
  have hef0 := constantCoeff_eulerInvFactor R
  have hefd := fun m (j : ℕ) (hj : 1 ≤ j) ↦ dvd_coeff_eulerInvFactor R m hj
  have he_succ0 : ∀ m, PowerSeries.constantCoeff (eulerInvFactor R (m + 1)) = 1 :=
    fun m ↦ hef0 (m + 1)
  have he_succd : ∀ m j, 1 ≤ j →
      (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (eulerInvFactor R (m + 1)) :=
    fun m j hj ↦ (pow_dvd_pow _ (Nat.le_succ (m + 1))).trans (hefd (m + 1) j hj)
  have hrsf0 : ∀ m, PowerSeries.constantCoeff
      (PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdFactor R m)) = 1 := fun m ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hsf0]
  have hrsfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣
      PowerSeries.coeff j (PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdFactor R m)) :=
    fun m j hj ↦ by
      rw [PowerSeries.coeff_rescale]
      exact dvd_mul_of_dvd_right (hsfd m j hj) _
  calc
    stanleyProdSeries R
      = stanleyProdFactor R 0 * bivariateInfProd (fun m ↦ stanleyProdFactor R (m + 1)) := by
          rw [stanleyProdSeries_def]
          exact bivariateInfProd_eq_zero_mul_succ hsf0 hsfd
    _ = eulerInvFactor R 0 * bivariateInfProd (fun m ↦ eulerInvFactor R (m + 1) *
          PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdFactor R m)) := by
          rw [stanleyProdFactor_def, zero_add, pow_one]
          simp_rw [eulerInvFactor_succ_mul_rescale_stanleyProdFactor R]
    _ = (eulerInvFactor R 0 * bivariateInfProd (fun m ↦ eulerInvFactor R (m + 1))) *
          bivariateInfProd (fun m ↦
            PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdFactor R m)) := by
          rw [bivariateInfProd_mul he_succ0 he_succd hrsf0 hrsfd, mul_assoc]
    _ = eulerInvSeries R * PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (stanleyProdSeries R) := by
          rw [← bivariateInfProd_eq_zero_mul_succ hef0 hefd, bivariateInfProd_eulerInvFactor R,
            bivariateInfProd_rescale_X hsf0 hsfd, ← stanleyProdSeries_def]

/-- **Coefficient recursion for `stanleyProdSeries`**: over any commutative ring $R$ and for
$1 \le n$, comparing $a^n$-coefficients in $S(x, a) = E(x, a) S(x, x a)$ gives
$c_n = c_n X^n + \sum_{k=1}^n \frac{X^k}{((1))\cdots((k))} c_{n - k} X^{n - k}$. -/
theorem coeff_stanleyProdSeries_rec {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (stanleyProdSeries R) =
      PowerSeries.coeff n (stanleyProdSeries R) * (PowerSeries.X : R⟦X⟧) ^ n +
        ∑ k ∈ Finset.Icc 1 n,
          (PowerSeries.X : R⟦X⟧) ^ k * invCayleySeriesProd R k *
            (PowerSeries.coeff (n - k) (stanleyProdSeries R) *
              (PowerSeries.X : R⟦X⟧) ^ (n - k)) := by
  have hc := congrArg (PowerSeries.coeff n) (stanleyProdSeries_eq_eulerInvSeries_mul_rescale R)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hc
  conv_lhs => rw [hc]
  congr 1
  · simp [PowerSeries.coeff_rescale, mul_comm]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [coeff_eulerInvSeries, PowerSeries.coeff_rescale]
    ring

/-- **Cleared-denominator auxiliary series** $b_n(X) = (((1))\cdots((n)))^2 c_n(X) \in
R\llbracket X \rrbracket$ over any commutative ring $R$. -/
noncomputable def stanleyAuxSeries (n : ℕ) : R⟦X⟧ :=
  cayleySeriesProd R n ^ 2 * PowerSeries.coeff n (stanleyProdSeries R)

/-- Explicit formula for `stanleyAuxSeries`. -/
theorem stanleyAuxSeries_def (n : ℕ) :
    stanleyAuxSeries R n =
      cayleySeriesProd R n ^ 2 * PowerSeries.coeff n (stanleyProdSeries R) := by rfl

@[simp] theorem stanleyAuxSeries_zero : stanleyAuxSeries R 0 = 1 := by
  simp [stanleyAuxSeries_def]

private lemma cayleySeriesProd_sq_mul_factor (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    cayleySeriesProd R (n - 1) ^ 2 * cayleySeriesFactor R n =
      cayleySeriesProd R k * cayleySeriesProd R (n - k) ^ 2 *
        ((QAnalogue.polyQBinom R n k * cayleyIntervalProd R (n - k + 1) n).toPowerSeries) := by
  have hp := congrArg Polynomial.toPowerSeries (cayleyPolyProd_sq_mul_cayleyPoly R hk1 hkn)
  simpa only [Polynomial.coe_mul, Polynomial.coe_pow, ← cayleySeriesProd_eq_toPowerSeries R,
    ← cayleySeriesFactor_eq_toPowerSeries R] using hp

/-- **Cleared-denominator Gaussian--Cayley relation before unit cancellation**: over any commutative
ring $R$ and for $1 \le n$, clearing denominators in `coeff_stanleyProdSeries_rec` yields the
$(1 - X^n)$-multiplied Gaussian--Cayley identity for $b_n = (((1))\cdots((n)))^2 c_n$. -/
theorem stanleyAuxSeries_mul_sub_X_pow {n : ℕ} (hn : 1 ≤ n) :
    stanleyAuxSeries R n * (1 - (PowerSeries.X : R⟦X⟧) ^ n) =
      (1 - (PowerSeries.X : R⟦X⟧) ^ n) *
        ((∑ k ∈ Finset.Icc 1 n,
            (QAnalogue.polyQBinom R n k *
                cayleyIntervalProd R (n - k + 1) n).toPowerSeries *
              stanleyAuxSeries R (n - k)) *
          (PowerSeries.X : R⟦X⟧) ^ n) := by
  rcases n with _ | m
  · omega
  · have hrec := coeff_stanleyProdSeries_rec R (n := m + 1) (Nat.succ_pos m)
    have hmove : PowerSeries.coeff (m + 1) (stanleyProdSeries R) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (PowerSeries.X : R⟦X⟧) ^ k * invCayleySeriesProd R k *
            (PowerSeries.coeff (m + 1 - k) (stanleyProdSeries R) *
              (PowerSeries.X : R⟦X⟧) ^ (m + 1 - k)) := by
      linear_combination hrec
    have hmul := congrArg
      (fun s ↦ (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
        (cayleySeriesProd R m ^ 2 * cayleySeriesFactor R (m + 1)) * s) hmove
    have hlhs : (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
        (cayleySeriesProd R m ^ 2 * cayleySeriesFactor R (m + 1)) *
        (PowerSeries.coeff (m + 1) (stanleyProdSeries R) *
          (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) =
        stanleyAuxSeries R (m + 1) * (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) := by
      rw [stanleyAuxSeries_def, cayleySeriesProd_succ, cayleySeriesFactor_def]
      ring
    rw [hlhs, mul_assoc, Finset.mul_sum] at hmul
    rw [Finset.sum_mul]
    refine hmul.trans (congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_))
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hcf := cayleySeriesProd_sq_mul_factor R (m + 1) k hk1 hkn
    rw [Nat.add_sub_cancel] at hcf
    have hinv := cayleySeriesProd_mul_invCayleySeriesProd R k
    have hpow : (PowerSeries.X : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ (m + 1 - k) =
        (PowerSeries.X : R⟦X⟧) ^ (m + 1) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hcf, stanleyAuxSeries_def]
    linear_combination
      cayleySeriesProd R (m + 1 - k) ^ 2 *
        (QAnalogue.polyQBinom R (m + 1) k *
          cayleyIntervalProd R (m + 1 - k + 1) (m + 1)).toPowerSeries *
        PowerSeries.coeff (m + 1 - k) (stanleyProdSeries R) *
        ((PowerSeries.X : R⟦X⟧) ^ k * (PowerSeries.X : R⟦X⟧) ^ (m + 1 - k)) * hinv +
      (QAnalogue.polyQBinom R (m + 1) k *
        cayleyIntervalProd R (m + 1 - k + 1) (m + 1)).toPowerSeries *
        (cayleySeriesProd R (m + 1 - k) ^ 2 *
          PowerSeries.coeff (m + 1 - k) (stanleyProdSeries R)) * hpow

/-- **Gaussian--Cayley recurrence for `stanleyAuxSeries`**: over any commutative ring $R$ and for
$1 \le n$, cancelling the unit $1 - X^n$ in `stanleyAuxSeries_mul_sub_X_pow` gives
$b_n = \bigl(\sum_{k=1}^n \binom{n}{k}_X ((n - k + 1))\cdots((n - 1)) b_{n - k}\bigr) X^n$. -/
theorem stanleyAuxSeries_rec {n : ℕ} (hn : 1 ≤ n) :
    stanleyAuxSeries R n =
      (∑ k ∈ Finset.Icc 1 n,
          (QAnalogue.polyQBinom R n k *
              cayleyIntervalProd R (n - k + 1) n).toPowerSeries *
            stanleyAuxSeries R (n - k)) *
        (PowerSeries.X : R⟦X⟧) ^ n := by
  rcases n with _ | m
  · omega
  · have h := stanleyAuxSeries_mul_sub_X_pow R (n := m + 1) (Nat.succ_pos m)
    have hu := PowerSeries.invOfUnit_mul (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 (by simp)
    set S : R⟦X⟧ :=
      (∑ k ∈ Finset.Icc 1 (m + 1),
          (QAnalogue.polyQBinom R (m + 1) k *
              cayleyIntervalProd R (m + 1 - k + 1) (m + 1)).toPowerSeries *
            stanleyAuxSeries R (m + 1 - k)) *
        (PowerSeries.X : R⟦X⟧) ^ (m + 1)
    linear_combination
      PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 * h +
        (S - stanleyAuxSeries R (m + 1)) * hu

/-- **Denominator-cleared closed form for `stanleyProdSeries`**: over any commutative ring $R$ and
for every $n \in \mathbb{N}$, $(((1))\cdots((n)))^2 c_n(X) = g_n(X) X^n$ in
$R\llbracket X \rrbracket$. -/
theorem cayleySeriesProd_sq_mul_coeff_stanleyProdSeries (n : ℕ) :
    cayleySeriesProd R n ^ 2 * PowerSeries.coeff n (stanleyProdSeries R) =
      (stanleyNumeratorR R n).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n := by
  rw [← stanleyAuxSeries_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · rw [stanleyAuxSeries_rec R (Nat.succ_pos m), stanleyNumeratorR_of_pos R (Nat.succ_pos m)]
      congr 1
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [ih (m + 1 - k) (by omega)]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, mul_assoc]

/-- **Rational closed form of the $a^n$-coefficient of `stanleyProdSeries`**: over any commutative
ring $R$ and for every $n \in \mathbb{N}$,
$[a^n]\,\mathrm{stanleyProdSeries}(R) = g_n(X) X^n (((1))\cdots((n)))^{-2}$. -/
theorem coeff_stanleyProdSeries_eq (n : ℕ) :
    PowerSeries.coeff n (stanleyProdSeries R) =
      (stanleyNumeratorR R n).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n *
        invCayleySeriesProd R n ^ 2 := by
  have h1 := cayleySeriesProd_sq_mul_coeff_stanleyProdSeries R n
  have h2 : cayleySeriesProd R n ^ 2 * invCayleySeriesProd R n ^ 2 = 1 := by
    rw [← mul_pow, cayleySeriesProd_mul_invCayleySeriesProd, one_pow]
  linear_combination
    invCayleySeriesProd R n ^ 2 * h1 - PowerSeries.coeff n (stanleyProdSeries R) * h2

end StanleyDerivation

section StanleyCounterexamples

private lemma coeff_one_mul_series {A : Type*} [Semiring A] (f g : A⟦X⟧) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Power-series counterpart of `sum_cayleyPoly_three_ne_cayleyPolyProd`: the additive sum
$\sum_{j=1}^3 (1 - X^j)$ in $\mathbb{Z}\llbracket X \rrbracket$ disagrees with
`cayleySeriesProd ℤ 3`. -/
theorem sum_cayleySeriesFactor_three_ne_cayleySeriesProd :
    (∑ j ∈ Finset.Icc 1 3, cayleySeriesFactor ℤ j) ≠ cayleySeriesProd ℤ 3 := fun h ↦ by
  have hc := congrArg PowerSeries.constantCoeff h
  have h13 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [h13, map_sum, constantCoeff_cayleySeriesProd] at hc
  norm_num [cayleySeriesFactor_def] at hc

/-- Counterexample showing that replacing the third factor $(1 - a x^3)^{-3}$ of Stanley's bivariate
product by $(1 - a x)^{-3}$ gives $[x^1][a^1] = 4$, disagreeing with
`[x^1][a^1] (stanleyProdSeries ℤ) = 1`. -/
theorem printed_stanley_third_factor_fails_coeff_one_one :
    PowerSeries.coeff 1
        (PowerSeries.coeff 1
          (eulerInvFactor ℤ 0 * eulerInvFactor ℤ 1 ^ 2 * eulerInvFactor ℤ 0 ^ 3)) ≠
      PowerSeries.coeff 1 (PowerSeries.coeff 1 (stanleyProdSeries ℤ)) := fun h ↦ by
  have hlhs : PowerSeries.coeff 1
      (eulerInvFactor ℤ 0 * eulerInvFactor ℤ 1 ^ 2 * eulerInvFactor ℤ 0 ^ 3) =
      4 * (PowerSeries.X : ℤ⟦X⟧) + 2 * (PowerSeries.X : ℤ⟦X⟧) ^ 2 := by
    rw [show eulerInvFactor ℤ 0 * eulerInvFactor ℤ 1 ^ 2 * eulerInvFactor ℤ 0 ^ 3 =
        (eulerInvFactor ℤ 0 * eulerInvFactor ℤ 0) *
          (eulerInvFactor ℤ 0 * eulerInvFactor ℤ 0) *
          (eulerInvFactor ℤ 1 * eulerInvFactor ℤ 1) by ring]
    simp only [coeff_one_mul_series, map_mul, constantCoeff_eulerInvFactor,
      coeff_eulerInvFactor, Nat.reduceAdd, mul_one, one_mul]
    ring
  have hrhs : PowerSeries.coeff 1 (stanleyProdSeries ℤ) =
      (PowerSeries.X : ℤ⟦X⟧) * invCayleySeriesProd ℤ 1 ^ 2 := by
    rw [coeff_stanleyProdSeries_eq ℤ 1, stanleyNumeratorR_int, stanleyNumerator_one,
      Polynomial.coe_one, one_mul, pow_one]
  rw [hlhs, hrhs] at h
  have hl1 : PowerSeries.coeff 1
      (4 * (PowerSeries.X : ℤ⟦X⟧) + 2 * (PowerSeries.X : ℤ⟦X⟧) ^ 2) = 4 := by
    have hsplit : (4 : ℤ⟦X⟧) * PowerSeries.X + 2 * PowerSeries.X ^ 2 =
        PowerSeries.X + PowerSeries.X + PowerSeries.X + PowerSeries.X +
          PowerSeries.X ^ 2 * 2 := by ring
    simp [hsplit, PowerSeries.coeff_X]
  have hr1 : PowerSeries.coeff 1
      ((PowerSeries.X : ℤ⟦X⟧) * invCayleySeriesProd ℤ 1 ^ 2) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_pow, constantCoeff_invCayleySeriesProd, one_pow]
  omega

end StanleyCounterexamples

section StanleyTopology
open scoped PowerSeries.WithPiTopology

variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- **Stanley's bivariate infinite-product formula (`HasProd` form)**: over any topological
commutative ring $R$, $\prod_{m=0}^{\infty} (1 - a x^{m + 1})^{-(m + 1)}$ converges in
`PowerSeries.WithPiTopology` to `stanleyProdSeries R`. -/
theorem hasProd_stanleyProdFactor :
    HasProd (stanleyProdFactor R) (stanleyProdSeries R) :=
  hasProd_bivariateInfProd (constantCoeff_stanleyProdFactor R)
    (fun m _ hj ↦ dvd_coeff_stanleyProdFactor R m hj)

/-- **Stanley's bivariate infinite-product formula (`tprod` form)**: over any Hausdorff topological
commutative ring $R$,
$\prod'_{m : \mathbb{N}} \mathrm{stanleyProdFactor}(R, m) = \mathrm{stanleyProdSeries}(R)$. -/
theorem tprod_stanleyProdFactor [T2Space R] :
    (∏' m : ℕ, stanleyProdFactor R m) = stanleyProdSeries R :=
  (hasProd_stanleyProdFactor R).tprod_eq

private lemma hasSum_stanleyProdSeries_succ :
    HasSum
      (fun n : ℕ ↦
        PowerSeries.C
            ((stanleyNumeratorR R (n + 1)).toPowerSeries *
              (PowerSeries.X : R⟦X⟧) ^ (n + 1) * invCayleySeriesProd R (n + 1) ^ 2) *
          (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1))
      (stanleyProdSeries R - 1) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d; refine tendsto_nhds_of_eventually_eq ?_
  rcases d with _ | k
  · exact Filter.Eventually.of_forall fun _ ↦ by
      simp [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · refine Filter.eventually_atTop.mpr ⟨{k}, fun s hs ↦ ?_⟩
    rw [map_sum, Finset.sum_eq_single k, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl,
      ← coeff_stanleyProdSeries_eq R (k + 1), map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero k), sub_zero]
    · intro n _ hnk
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ hnk (Nat.succ.inj h).symm)]
    · exact fun hnot ↦ absurd (hs (Finset.mem_singleton_self k)) hnot

/-- **Stanley's bivariate infinite-product expansion (`1 + tsum` form)**: over any Hausdorff
topological commutative ring $R$,
$$\prod_{m=0}^{\infty} (1 - a x^{m + 1})^{-(m + 1)} =
  1 + \sum_{n=0}^{\infty} \frac{g_{n+1}(x) x^{n+1}}{(((1))\cdots((n+1)))^2} a^{n+1}.$$ -/
theorem tprod_stanleyProdFactor_eq_one_add_tsum [T2Space R] :
    (∏' m : ℕ, stanleyProdFactor R m) =
      1 + ∑' n : ℕ,
        PowerSeries.C
            ((stanleyNumeratorR R (n + 1)).toPowerSeries *
              (PowerSeries.X : R⟦X⟧) ^ (n + 1) * invCayleySeriesProd R (n + 1) ^ 2) *
          (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1) := by
  rw [tprod_stanleyProdFactor R, (hasSum_stanleyProdSeries_succ R).tsum_eq]
  ring

end StanleyTopology

/-! ### Combinatorial trace enumeration, bipartite bridge, and positivity of $g_n(X)$ -/

section CombinatorialBridge
open PlanePartition

private lemma multiset_sum_map_toMultiset_weight (M : (ℕ+ × ℕ) →₀ ℕ) :
    (M.toMultiset.map fun q : ℕ+ × ℕ ↦ (q.1 : ℕ) + q.2).sum =
      M.sum fun q c ↦ c * ((q.1 : ℕ) + q.2) := by
  rw [Finsupp.toMultiset_apply, Finsupp.sum]
  change Multiset.sum (Multiset.mapAddMonoidHom
    (fun q : ℕ+ × ℕ ↦ (q.1 : ℕ) + q.2) (∑ q ∈ M.support, M q • {q})) = _
  rw [map_sum, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul]

private noncomputable def finsuppCardEquivWeakBipartite (n m : ℕ) :
    {M : (ℕ+ × ℕ) →₀ ℕ // (M.sum fun _ c ↦ c) = n ∧ (M.sum fun q c ↦ c * ((q.1 : ℕ) + q.2)) = m} ≃
      {p : Fin n → ℕ × ℕ //
        Combinatorics.IsWeakBipartiteTuple n p ∧ Combinatorics.bipartiteWeight p = m} where
  toFun M :=
    let s : Multiset ((ℕ ×ₗ ℕ)ᵒᵈ) :=
      M.1.toMultiset.map fun q ↦ OrderDual.toDual (toLex ((q.1 : ℕ), q.2))
    let l : List ((ℕ ×ₗ ℕ)ᵒᵈ) := s.sort (· ≤ ·)
    have hlen : l.length = n := by
      dsimp only [l, s]
      rw [Multiset.length_sort, Multiset.card_map, Finsupp.card_toMultiset]
      exact M.2.1
    let p : Fin n → ℕ × ℕ := fun i ↦ ofLex (OrderDual.ofDual (l[i.1]'(i.2.trans_eq hlen.symm)))
    have hmem_l : ∀ i : Fin n, l[i.1]'(i.2.trans_eq hlen.symm) ∈ s := fun i ↦ by
      rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
    have hp1 : ∀ i : Fin n, 1 ≤ (p i).1 := fun i ↦ by
      obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp (hmem_l i)
      dsimp only [p]; rw [← hq]; exact q.1.pos
    have hp_anti : Antitone (toLex ∘ p) := fun i j hij ↦
      (List.sortedLE_iff_pairwise.mpr (s.pairwise_sort (· ≤ ·))).getElem_le_getElem_of_le
        (hi := i.2.trans_eq hlen.symm) (hj := j.2.trans_eq hlen.symm) hij
    have hwt : Combinatorics.bipartiteWeight p = m := by
      rw [Combinatorics.bipartiteWeight_def]
      let w : (ℕ ×ₗ ℕ)ᵒᵈ → ℕ := fun x ↦ (ofLex (OrderDual.ofDual x)).1 +
        (ofLex (OrderDual.ofDual x)).2
      have hsum_fn : (∑ i : Fin n, ((p i).1 + (p i).2)) = (l.map w).sum := by
        rw [← List.ofFn_getElem_eq_map l w, List.sum_ofFn]
        exact Fintype.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv _ _ fun _ ↦ rfl
      rw [hsum_fn, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
      exact (multiset_sum_map_toMultiset_weight M.1).trans M.2.2
    ⟨p, Combinatorics.isWeakBipartiteTuple_iff n p |>.mpr ⟨hp1, hp_anti⟩, hwt⟩
  invFun p :=
    have hp1 : ∀ i : Fin n, 1 ≤ (p.1 i).1 :=
      ((Combinatorics.isWeakBipartiteTuple_iff n p.1).mp p.2.1).1
    let l : List (ℕ+ × ℕ) := List.ofFn fun i : Fin n ↦ (⟨(p.1 i).1, hp1 i⟩, (p.1 i).2)
    let M : (ℕ+ × ℕ) →₀ ℕ := Multiset.toFinsupp (l : Multiset (ℕ+ × ℕ))
    have hcard : (M.sum fun _ c ↦ c) = n := by
      have h1 : M.toMultiset.card = M.sum fun _ c ↦ c := Finsupp.card_toMultiset M
      rw [← h1, Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
    have hwt : (M.sum fun q c ↦ c * ((q.1 : ℕ) + q.2)) = m := by
      rw [← multiset_sum_map_toMultiset_weight M, Multiset.toFinsupp_toMultiset, Multiset.map_coe,
        Multiset.sum_coe, ← List.ofFn_comp', List.sum_ofFn]
      exact p.2.2
    ⟨M, hcard, hwt⟩
  left_inv M := by
    refine Subtype.ext (Multiset.toFinsupp_eq_iff.mpr ?_)
    set s : Multiset ((ℕ ×ₗ ℕ)ᵒᵈ) :=
      M.1.toMultiset.map fun q ↦ OrderDual.toDual (toLex ((q.1 : ℕ), q.2))
    set l : List ((ℕ ×ₗ ℕ)ᵒᵈ) := s.sort (· ≤ ·)
    have hlen : l.length = n := by
      dsimp only [l, s]
      rw [Multiset.length_sort, Multiset.card_map, Finsupp.card_toMultiset]
      exact M.2.1
    let g : (ℕ ×ₗ ℕ)ᵒᵈ → ℕ+ × ℕ := fun x ↦
      (⟨max 1 (ofLex (OrderDual.ofDual x)).1, Nat.le_max_left 1 _⟩,
       (ofLex (OrderDual.ofDual x)).2)
    have hfn : (List.ofFn fun i : Fin n ↦
        ((⟨(ofLex (OrderDual.ofDual (l[i.1]'(i.2.trans_eq hlen.symm)))).1, by
            have hm : l[i.1]'(i.2.trans_eq hlen.symm) ∈ s := by
              rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
            obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp hm
            rw [← hq]; exact q.1.pos⟩,
          (ofLex (OrderDual.ofDual (l[i.1]'(i.2.trans_eq hlen.symm)))).2) : ℕ+ × ℕ)) =
        l.map g := by
      rw [← List.ofFn_getElem_eq_map l g, List.ofFn_congr hlen.symm]
      refine congrArg List.ofFn (funext fun i ↦ Prod.ext (PNat.eq ?_) rfl)
      dsimp only [g]
      have hij : (Fin.cast hlen i).1 < l.length := (Fin.cast hlen i).2.trans_eq hlen.symm
      have hm : l[(Fin.cast hlen i).1]'hij ∈ s := by
        rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
      obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp hm
      have h1 : 1 ≤ (ofLex (OrderDual.ofDual (l[(Fin.cast hlen i).1]'hij))).1 := by
        rw [← hq]; exact q.1.pos
      exact (max_eq_right h1).symm
    let f_inv : Fin n → ℕ+ × ℕ := fun i ↦
      (⟨(ofLex (OrderDual.ofDual (l[i.1]'(i.2.trans_eq hlen.symm)))).1, by
          have hm : l[i.1]'(i.2.trans_eq hlen.symm) ∈ s := by
            rw [← Multiset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
          obtain ⟨q, _, hq⟩ := Multiset.mem_map.mp hm
          rw [← hq]; exact q.1.pos⟩,
       (ofLex (OrderDual.ofDual (l[i.1]'(i.2.trans_eq hlen.symm)))).2)
    change ((List.ofFn f_inv : List (ℕ+ × ℕ)) : Multiset (ℕ+ × ℕ)) = M.1.toMultiset
    rw [hfn, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    have hgid : (g ∘ fun q : ℕ+ × ℕ ↦ OrderDual.toDual (toLex ((q.1 : ℕ), q.2))) = id := by
      ext q : 1; exact Prod.ext (PNat.eq (max_eq_right q.1.pos)) rfl
    rw [hgid, Multiset.map_id]
  right_inv p := by
    refine Subtype.ext (funext fun i ↦ ?_)
    obtain ⟨hp1, hp_anti⟩ := (Combinatorics.isWeakBipartiteTuple_iff n p.1).mp p.2.1
    set l0 : List (ℕ+ × ℕ) := List.ofFn fun j : Fin n ↦ (⟨(p.1 j).1, hp1 j⟩, (p.1 j).2)
    set lTarget : List ((ℕ ×ₗ ℕ)ᵒᵈ) := List.ofFn fun j : Fin n ↦ OrderDual.toDual (toLex (p.1 j))
    have hmap : ((l0 : Multiset (ℕ+ × ℕ)).map fun q ↦ OrderDual.toDual (toLex ((q.1 : ℕ), q.2))) =
        (lTarget : Multiset ((ℕ ×ₗ ℕ)ᵒᵈ)) := by
      rw [Multiset.map_coe]; congr 1
      dsimp only [l0, lTarget]; rw [← List.ofFn_comp']
      exact congrArg List.ofFn (funext fun _ ↦ rfl)
    have hsorted : lTarget.SortedLE := List.sortedLE_iff_getElem_le_getElem_of_le.mpr
      fun a b ha hb hab ↦ by
        dsimp only [lTarget] at ha hb ⊢
        rw [List.length_ofFn] at ha hb
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact hp_anti (Fin.mk_le_mk.mpr hab)
    have hsort_eq : ((Multiset.toFinsupp (l0 : Multiset (ℕ+ × ℕ))).toMultiset.map
        fun q ↦ OrderDual.toDual (toLex ((q.1 : ℕ), q.2))).sort (· ≤ ·) = lTarget := by
      rw [Multiset.toFinsupp_toMultiset, hmap, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ hsorted.pairwise
    dsimp only
    have hget : ∀ (w : List ((ℕ ×ₗ ℕ)ᵒᵈ)) (hw : w = lTarget) (hi : i.1 < w.length),
        ofLex (OrderDual.ofDual (w[i.1]'hi)) = p.1 i := by
      intro w hw hi; subst hw; simp [lTarget]
    exact hget _ hsort_eq _

/-- **Bender--Knuth bridge from plane-partition traces to weak bipartite tuples**: for every
commutative ring $R$ and trace $n \in \mathbb{N}$, the $a^n$-coefficient of
`PlanePartition.traceGeneratingSeries R` equals `Combinatorics.weakBipartiteSeries R n`. -/
theorem coeff_traceGeneratingSeries_eq_weakBipartiteSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (traceGeneratingSeries R) = Combinatorics.weakBipartiteSeries R n := by
  ext m
  rw [coeff_coeff_traceGeneratingSeries, Combinatorics.coeff_weakBipartiteSeries]
  congr 1
  have heqv1 : {π : PlanePartition // π.volume = m ∧ π.trace = n} ≃
      {M : (ℕ+ × ℕ) →₀ ℕ //
        (M.sum fun _ c ↦ c) = n ∧ (M.sum fun q c ↦ c * ((q.1 : ℕ) + q.2)) = m} :=
    { toFun := fun π ↦ ⟨benderKnuthEquiv π.1,
        (trace_eq_sum_benderKnuthEquiv π.1).symm.trans π.2.2,
        (volume_eq_sum_benderKnuthEquiv π.1).symm.trans π.2.1⟩
      invFun := fun M ↦ ⟨benderKnuthEquiv.symm M.1, by
        have hv := volume_eq_sum_benderKnuthEquiv (benderKnuthEquiv.symm M.1)
        rw [benderKnuthEquiv.apply_symm_apply] at hv; exact hv.trans M.2.2, by
        have ht := trace_eq_sum_benderKnuthEquiv (benderKnuthEquiv.symm M.1)
        rw [benderKnuthEquiv.apply_symm_apply] at ht; exact ht.trans M.2.1⟩
      left_inv := fun π ↦ Subtype.ext (benderKnuthEquiv.symm_apply_apply π.1)
      right_inv := fun M ↦ Subtype.ext (benderKnuthEquiv.apply_symm_apply M.1) }
  exact Nat.card_congr (heqv1.trans (finsuppCardEquivWeakBipartite n m))

open scoped PowerSeries.WithPiTopology in
/-- **Topological infinite-product trace identity**: over any Hausdorff topological commutative ring
$R$, $\prod_{m=0}^{\infty} (1 - a x^{m + 1})^{-(m + 1)}$ equals
`PlanePartition.traceGeneratingSeries R`. -/
theorem tprod_stanleyProdFactor_eq_traceGeneratingSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' m : ℕ, stanleyProdFactor R m) = traceGeneratingSeries R := by
  rw [tprod_stanleyProdFactor R, stanleyProdSeries_eq_traceGeneratingSeries]

private lemma coeff_invCayleySeriesProd_two_sq :
    PowerSeries.coeff 0 (invCayleySeriesProd ℤ 2 ^ 2) = 1 ∧
      PowerSeries.coeff 1 (invCayleySeriesProd ℤ 2 ^ 2) = 2 ∧
      PowerSeries.coeff 2 (invCayleySeriesProd ℤ 2 ^ 2) = 5 ∧
      PowerSeries.coeff 3 (invCayleySeriesProd ℤ 2 ^ 2) = 8 := by
  set u := invCayleySeriesProd ℤ 2 ^ 2
  have hmul : u - (PowerSeries.X : ℤ⟦X⟧) ^ 1 * u - (PowerSeries.X : ℤ⟦X⟧) ^ 1 * u -
      (PowerSeries.X : ℤ⟦X⟧) ^ 2 * u +
      ((PowerSeries.X : ℤ⟦X⟧) ^ 3 * u + (PowerSeries.X : ℤ⟦X⟧) ^ 3 * u +
        (PowerSeries.X : ℤ⟦X⟧) ^ 3 * u + (PowerSeries.X : ℤ⟦X⟧) ^ 3 * u) -
      (PowerSeries.X : ℤ⟦X⟧) ^ 4 * u -
      ((PowerSeries.X : ℤ⟦X⟧) ^ 5 * u + (PowerSeries.X : ℤ⟦X⟧) ^ 5 * u) +
      (PowerSeries.X : ℤ⟦X⟧) ^ 6 * u = 1 := by
    have hunit : cayleySeriesProd ℤ 2 ^ 2 * u = 1 := by
      dsimp only [u]
      rw [← mul_pow, cayleySeriesProd_mul_invCayleySeriesProd, one_pow]
    rw [cayleySeriesProd_succ, cayleySeriesProd_succ, cayleySeriesProd_zero,
      cayleySeriesFactor_def, cayleySeriesFactor_def] at hunit
    linear_combination hunit
  have hc0 : PowerSeries.coeff 0 u = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [u]
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  have hc2 := congrArg (PowerSeries.coeff 2) hmul
  have hc3 := congrArg (PowerSeries.coeff 3) hmul
  simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
    at hc1 hc2 hc3
  norm_num [hc0] at hc1 hc2 hc3
  exact ⟨hc0, by omega, by omega, by omega⟩

/-- **Initial expansion of the $a^2$-coefficient of `stanleyProdSeries ℤ`** up to $x^5$:
$$[a^2]\,\prod_{m=1}^{\infty} (1 - a x^m)^{-m} = x^2 + 2 x^3 + 6 x^4 + 10 x^5 + \cdots.$$ -/
theorem coeff_two_stanleyProdSeries_expansion :
    PowerSeries.coeff 0 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) = 0 ∧
      PowerSeries.coeff 1 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) = 0 ∧
      PowerSeries.coeff 2 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) = 1 ∧
      PowerSeries.coeff 3 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) = 2 ∧
      PowerSeries.coeff 4 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) = 6 ∧
      PowerSeries.coeff 5 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) = 10 := by
  obtain ⟨h0, h1, h2, h3⟩ := coeff_invCayleySeriesProd_two_sq
  have hformula : PowerSeries.coeff 2 (stanleyProdSeries ℤ) =
      (PowerSeries.X : ℤ⟦X⟧) ^ 2 * invCayleySeriesProd ℤ 2 ^ 2 +
        (PowerSeries.X : ℤ⟦X⟧) ^ 4 * invCayleySeriesProd ℤ 2 ^ 2 := by
    rw [coeff_stanleyProdSeries_eq, stanleyNumeratorR_int, stanleyNumerator_two,
      Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    ring
  rw [hformula]
  simp only [map_add, PowerSeries.coeff_X_pow_mul']
  norm_num [h0, h1, h2, h3]

/-- There are $pp(4) = 13$ plane partitions of volume $4$. -/
theorem natCard_volume_four : Nat.card {π : PlanePartition // π.volume = 4} = 13 :=
  PlanePartition.natCard_volume_four

/-- **Trace-$2$, volume-$4$ plane-partition count and coefficient match**: the number of plane
partitions of volume $4$ and main-diagonal trace $2$ equals $6$ and coincides with
$[x^4][a^2]\,\mathrm{stanleyProdSeries}(\mathbb{Z})$. -/
theorem natCard_volume_four_trace_two_eq_coeff :
    (Nat.card {π : PlanePartition // π.volume = 4 ∧ π.trace = 2} : ℤ) =
      PowerSeries.coeff 4 (PowerSeries.coeff 2 (stanleyProdSeries ℤ)) ∧
    Nat.card {π : PlanePartition // π.volume = 4 ∧ π.trace = 2} = 6 := by
  refine ⟨?_, natCard_volume_four_trace_two⟩
  rw [stanleyProdSeries_eq_traceGeneratingSeries, coeff_coeff_traceGeneratingSeries]

end CombinatorialBridge

/-- **Combinatorial identification of `stanleyNumerator`**: for every $n \in \mathbb{N}$, the
recursively defined polynomial $g_n(X)$ (`stanleyNumerator n`) equals the Garsia--Gessel joint
$(\mathrm{maj}, \mathrm{imaj})$ polynomial `Equiv.Perm.biMajorPoly n`. -/
theorem stanleyNumerator_eq_biMajorPoly (n : ℕ) :
    stanleyNumerator n = Equiv.Perm.biMajorPoly n := by
  have h1 := cayleySeriesProd_sq_mul_coeff_stanleyProdSeries ℤ n
  rw [stanleyNumeratorR_int, stanleyProdSeries_eq_traceGeneratingSeries,
    coeff_traceGeneratingSeries_eq_weakBipartiteSeries] at h1
  have h2 := Combinatorics.mul_weakBipartiteSeries ℤ n
  have hprod : (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ j)) =
      cayleySeriesProd ℤ n := by
    rw [cayleySeriesProd_def]
    exact Finset.prod_congr rfl fun j _ ↦ (cayleySeriesFactor_def ℤ j).symm
  have hmap : (Equiv.Perm.biMajorPoly n).map (Int.castRingHom ℤ) = Equiv.Perm.biMajorPoly n := by
    simp
  rw [hprod, hmap] at h2
  have heq : (PowerSeries.X : ℤ⟦X⟧) ^ n * (stanleyNumerator n).toPowerSeries =
      (PowerSeries.X : ℤ⟦X⟧) ^ n * (Equiv.Perm.biMajorPoly n).toPowerSeries := by
    linear_combination -h1 + h2
  exact Polynomial.coe_inj.mp (PowerSeries.X_pow_mul_cancel heq)

/-- **Coefficient nonnegativity of $g_n(X)$**: for all $n, d \in \mathbb{N}$, the degree-$d$
coefficient of `stanleyNumerator n` is a nonnegative integer. -/
theorem coeff_stanleyNumerator_nonneg (n d : ℕ) :
    0 ≤ (stanleyNumerator n).coeff d := by
  rw [stanleyNumerator_eq_biMajorPoly]
  exact Equiv.Perm.coeff_biMajorPoly_nonneg n d

/-- The constant coefficient $[X^0]\,g_n(X)$ equals $1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_zero_stanleyNumerator (n : ℕ) :
    (stanleyNumerator n).coeff 0 = 1 := by
  rw [stanleyNumerator_eq_biMajorPoly, Equiv.Perm.coeff_zero_biMajorPoly]

/-- Evaluating $g_n(X)$ at $X = 1$ yields $n!$. -/
@[simp, grind =] theorem eval_one_stanleyNumerator (n : ℕ) :
    (stanleyNumerator n).eval 1 = (n.factorial : ℤ) := by
  rw [stanleyNumerator_eq_biMajorPoly, Equiv.Perm.eval_one_biMajorPoly]

/-- For every $n \ge 1$, $g_n(X)$ has exact degree $n(n - 1)$. -/
theorem natDegree_stanleyNumerator {n : ℕ} (hn : 1 ≤ n) :
    (stanleyNumerator n).natDegree = n * (n - 1) := by
  rw [stanleyNumerator_eq_biMajorPoly, Equiv.Perm.natDegree_biMajorPoly hn]

/-- Every Stanley numerator polynomial $g_n(X)$ is nonzero. -/
theorem stanleyNumerator_ne_zero (n : ℕ) : stanleyNumerator n ≠ 0 := by
  rw [stanleyNumerator_eq_biMajorPoly]
  exact Equiv.Perm.biMajorPoly_ne_zero n

end Papers.arxiv_2105_08385

end
