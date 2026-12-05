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

public import Papers.arxiv_2105_08385.EulerIdentities

import Mathlib.Data.Finset.Sort

/-!
# Companion Bivariate Plane-Partition Product and Numerator Polynomials

This module formalizes the second main identity, its Section 4 derivation, the initial Remark
expansions up to degree $5$, the combinatorial interpretation and coefficient positivity of the
numerator polynomials, and the exponent-discrepancy counterexample at $n = 2$ from Peter Lindqvist,
*"Two Formulas for Plane Partitions"*, `arXiv:2105.08385v1`
(`main.tex`, lines 89–92, 103, and 184–218), inside
`namespace Papers.arxiv_2105_08385`:

1. **Companion numerator polynomials**:
   The numerator polynomials $h_n(X) \in \mathbb{Z}[X]$ (`companionNumerator`) and their
   base-changed counterparts $h_n(X) \in R[X]$ (`companionNumeratorR`), defined by $h_0(X) = 1$
   and, for $n \ge 1$,
   $$h_n(X) = \sum_{k=1}^{n} \binom{n}{k}_X ((n - k + 1))\cdots((n - 1))\,
     h_{n-k}(X)\, X^{n - k + k(k - 1)/2}.$$
2. **Section 4 derivation and the second main formula**:
   The bivariate product $G(x, a) = \prod_{m=0}^{\infty} (1 + a x^{m+1})^{m+1}$
   (`companionFactor`, `companionProdSeries`), its shift equation
   $G(x, a) = \bigl(\prod_{m=0}^{\infty} (1 + a x^{m+1})\bigr) G(x, x a)$
   (`companionProdSeries_eq_eulerAddSeries_mul_rescale`), the induced coefficient recurrence for
   $d_n = [a^n] G(x, a)$ (`coeff_companionProdSeries_rec`), the cleared auxiliary recurrence for
   $e_n = ((1))\cdots((n)) d_n$ (`cayleySeriesFactor_mul_companionAuxSeries`), the rational form
   $d_n = \frac{h_n(x) x^n}{(((1))\cdots((n)))^2}$
   (`cayleySeriesProd_sq_mul_coeff_companionProdSeries`, `coeff_companionProdSeries_eq`), and
   topological infinite-product convergence (`hasProd_companionFactor`, `tprod_companionFactor`,
   `tprod_companionFactor_eq_one_add_tsum`).
3. **Initial expansions and strict-bipartite positivity**:
   Explicit polynomial evaluations of $h_1, \dots, h_5$ matching the Remark on `main.tex:214-218`
   (`companionNumerator_one` through `companionNumerator_five`), identification of $[a^n] G(x, a)$
   with the strict-bipartite generating series
   (`coeff_companionProdSeries_eq_strictBipartiteSeries`), and equality of $h_n(X)$ with the joint
   $(\mathrm{maj}, \mathrm{iamaj})$ permutation polynomial `Equiv.Perm.majAscentPoly n`
   (`companionNumerator_eq_majAscentPoly`), yielding coefficient nonnegativity
   (`coeff_companionNumerator_nonneg`) and $h_n(1) = n!$ (`eval_one_companionNumerator`).
4. **Statement discrepancy notes and counterexamples**:
   - The verbatim recurrence printed on `main.tex:209` (`printedCompanionNumerator`) omits the
     factor $X^{n-k}$ in the monomial exponent and evaluates at $n = 2$ to $1 + 2 X - X^2$,
     disagreeing with both $h_2(X) = 2 X$ and $[a^2] G(x, a)$ (`printedCompanionNumerator_two`,
     `printedCompanionNumerator_two_ne`, `printedCompanionNumerator_fails_coeff_two`).
   - Replacing $e_{n-k}$ by $d_{n-k}$ on `main.tex:205-206` fails at $n = 2$
     (`printed_companionAux_rhs_two_ne`), and replacing $(1 - x^3)^2$ by $(1 - x^3)^3$ in the
     unboxed display on `main.tex:90` fails at $n = 3$ (`printed_companion_denom_three_ne`).

## Main declarations

- `Papers.arxiv_2105_08385.companionNumerator`,
  `Papers.arxiv_2105_08385.companionNumerator_zero`,
  `Papers.arxiv_2105_08385.companionNumerator_of_pos`,
  `Papers.arxiv_2105_08385.companionNumeratorR`,
  `Papers.arxiv_2105_08385.companionNumeratorR_zero`,
  `Papers.arxiv_2105_08385.companionNumeratorR_of_pos`.
- `Papers.arxiv_2105_08385.companionFactor`,
  `Papers.arxiv_2105_08385.companionProdSeries`,
  `Papers.arxiv_2105_08385.companionProdSeries_eq_eulerAddSeries_mul_rescale`,
  `Papers.arxiv_2105_08385.coeff_companionProdSeries_rec`,
  `Papers.arxiv_2105_08385.companionAuxSeries`,
  `Papers.arxiv_2105_08385.cayleySeriesFactor_mul_companionAuxSeries`,
  `Papers.arxiv_2105_08385.cayleySeriesProd_sq_mul_coeff_companionProdSeries`,
  `Papers.arxiv_2105_08385.coeff_companionProdSeries_eq`,
  `Papers.arxiv_2105_08385.hasProd_companionFactor`,
  `Papers.arxiv_2105_08385.tprod_companionFactor`,
  `Papers.arxiv_2105_08385.tprod_companionFactor_eq_one_add_tsum`,
  `Papers.arxiv_2105_08385.coeff_companionProdSeries_eq_strictBipartiteSeries`.
- `Papers.arxiv_2105_08385.companionNumerator_one`,
  `Papers.arxiv_2105_08385.companionNumerator_two`,
  `Papers.arxiv_2105_08385.companionNumerator_three`,
  `Papers.arxiv_2105_08385.companionNumerator_four`,
  `Papers.arxiv_2105_08385.companionNumerator_five`,
  `Papers.arxiv_2105_08385.companionNumerator_eq_majAscentPoly`,
  `Papers.arxiv_2105_08385.coeff_companionNumerator_nonneg`,
  `Papers.arxiv_2105_08385.eval_one_companionNumerator`.
- `Papers.arxiv_2105_08385.printedCompanionNumerator`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_zero`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_of_pos`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_two`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_two_ne`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_fails_coeff_two`,
  `Papers.arxiv_2105_08385.printed_companionAux_rhs_two_ne`,
  `Papers.arxiv_2105_08385.printed_companion_denom_three_ne`.

## Source correspondence

Source file: `main.tex` (`arXiv:2105.08385v1`):
- Section 1, `` (`main.tex:89-92, 103`):
  `Papers.arxiv_2105_08385.companionFactor`,
  `Papers.arxiv_2105_08385.companionProdSeries`,
  `Papers.arxiv_2105_08385.coeff_companionProdSeries_eq`,
  `Papers.arxiv_2105_08385.hasProd_companionFactor`,
  `Papers.arxiv_2105_08385.tprod_companionFactor`,
  `Papers.arxiv_2105_08385.tprod_companionFactor_eq_one_add_tsum`,
  `Papers.arxiv_2105_08385.printed_companion_denom_three_ne`.
- Section 4, shift equation and recursion (`main.tex:184-210`):
  `Papers.arxiv_2105_08385.companionNumerator`,
  `Papers.arxiv_2105_08385.companionNumerator_of_pos`,
  `Papers.arxiv_2105_08385.companionNumeratorR`,
  `Papers.arxiv_2105_08385.companionNumeratorR_of_pos`,
  `Papers.arxiv_2105_08385.companionProdSeries_eq_eulerAddSeries_mul_rescale`,
  `Papers.arxiv_2105_08385.coeff_companionProdSeries_rec`,
  `Papers.arxiv_2105_08385.companionAuxSeries`,
  `Papers.arxiv_2105_08385.cayleySeriesFactor_mul_companionAuxSeries`,
  `Papers.arxiv_2105_08385.printed_companionAux_rhs_two_ne`,
  `Papers.arxiv_2105_08385.cayleySeriesProd_sq_mul_coeff_companionProdSeries`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_two`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_two_ne`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_fails_coeff_two`.
- Section 4, Remark (`main.tex:214-218`) and combinatorial interpretation (`main.tex:42, 92`):
  `Papers.arxiv_2105_08385.companionNumerator_one`,
  `Papers.arxiv_2105_08385.companionNumerator_two`,
  `Papers.arxiv_2105_08385.companionNumerator_three`,
  `Papers.arxiv_2105_08385.companionNumerator_four`,
  `Papers.arxiv_2105_08385.companionNumerator_five`,
  `Papers.arxiv_2105_08385.coeff_companionProdSeries_eq_strictBipartiteSeries`,
  `Papers.arxiv_2105_08385.companionNumerator_eq_majAscentPoly`,
  `Papers.arxiv_2105_08385.coeff_companionNumerator_nonneg`,
  `Papers.arxiv_2105_08385.eval_one_companionNumerator`.

## Formalization notes

- On `main.tex:90`, the unboxed display for `` prints $(1 - x^3)^3$ in the denominator
  in place of $(1 - x^3)^2$, reconciled by the boxed formula on `main.tex:103` and the explicit
  expansions on `main.tex:216-218`;
  `Papers.arxiv_2105_08385.printed_companion_denom_three_ne` disproves the cubed third factor at
  $n = 3$, and `Papers.arxiv_2105_08385.tprod_companionFactor_eq_one_add_tsum` uses
  `invCayleySeriesProd R (n + 1) ^ 2`.
- On `main.tex:205-206`, after multiplying by $(1 - x)(1 - x^2)\cdots(1 - x^n)$ and setting
  $e_n = (1 - x)\cdots(1 - x^n) d_n$, the intermediate display prints $d_{n-1}, d_{n-2}, d_{n-3}$
  where $e_{n-1}, e_{n-2}, e_{n-3}$ belong once
  $\frac{(1 - x)\cdots(1 - x^n)}{(1 - x)\cdots(1 - x^k)} = (1 - x)\cdots(1 - x^{n-k})\binom{n}{k}_x$
  is substituted; `Papers.arxiv_2105_08385.printed_companionAux_rhs_two_ne` disproves the
  printed $d_{n-k}$ right-hand side at $n = 2$, and
  `Papers.arxiv_2105_08385.cayleySeriesFactor_mul_companionAuxSeries` proves the cleared identity
  in terms of `companionAuxSeries R (n - k)`.
- On `main.tex:209`, multiplying $(1 - x^n) e_n$ by $(1 - x)\cdots(1 - x^{n-1})$ introduces a
  second factor $x^{n-k}$ from $(((1))\cdots((n-k)))^2 d_{n-k} = h_{n-k}(x) x^{n-k}$ alongside the
  shift factor $x^{n-k}$ from $a \mapsto a x$, so dividing by $x^n$ yields the exponent
  $x^{n - k + k(k - 1)/2}$ (`Papers.arxiv_2105_08385.companionNumerator_of_pos`) rather than the
  printed $x^{k(k - 1)/2}$. At $n = 2$, the printed recurrence evaluates to $1 + 2 X - X^2$ instead
  of $h_2(X) = 2 X$ (`Papers.arxiv_2105_08385.printedCompanionNumerator_two`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_two_ne`,
  `Papers.arxiv_2105_08385.printedCompanionNumerator_fails_coeff_two`).
-/

public section

namespace Papers.arxiv_2105_08385
open scoped Finset Polynomial PowerSeries

/-! ### Section 4 numerator polynomials $h_n(X)$ -/

section CompanionNumerator
open QAnalogue

private lemma map_cayleyPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    (cayleyPoly R m).map f = cayleyPoly S m := by
  rw [cayleyPoly_def, cayleyPoly_def, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X]

private lemma map_cayleyIntervalProd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : ℕ) :
    (cayleyIntervalProd R a b).map f = cayleyIntervalProd S a b := by
  rw [cayleyIntervalProd_def, cayleyIntervalProd_def]
  change Polynomial.mapRingHom f (∏ j ∈ Finset.Ico a b, cayleyPoly R j) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ map_cayleyPoly f j

/-- The companion numerator polynomial $h_n(X) \in \mathbb{Z}[X]$ in the rational expansion
$\prod_{m=1}^{\infty} (1 + a X^m)^m = 1 + \sum_{n=1}^{\infty}
\frac{h_n(X) X^n}{(((1))\cdots((n)))^2} a^n$, defined recursively by $h_0(X) = 1$ and, for
$n \ge 1$,
$h_n(X) = \sum_{k=1}^{n} \binom{n}{k}_X ((n - k + 1))\cdots((n - 1)) h_{n-k}(X)
X^{n - k + k(k - 1)/2}$. -/
noncomputable def companionNumerator : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
      polyQBinom ℤ (n + 1) k.1 * cayleyIntervalProd ℤ (n + 1 - k.1 + 1) (n + 1) *
        companionNumerator (n + 1 - k.1) *
        Polynomial.X ^ (n + 1 - k.1 + k.1 * (k.1 - 1) / 2)
termination_by n => n
decreasing_by
  have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  omega

@[simp] theorem companionNumerator_zero : companionNumerator 0 = 1 := by
  rw [companionNumerator]

/-- Recurrence formula for `companionNumerator` for $n \ge 1$. -/
theorem companionNumerator_of_pos {n : ℕ} (hn : 1 ≤ n) :
    companionNumerator n =
      ∑ k ∈ Finset.Icc 1 n,
        polyQBinom ℤ n k * cayleyIntervalProd ℤ (n - k + 1) n *
          companionNumerator (n - k) * Polynomial.X ^ (n - k + k * (k - 1) / 2) := by
  rcases n with _ | m
  · omega
  · rw [companionNumerator]
    exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun k ↦
      polyQBinom ℤ (m + 1) k * cayleyIntervalProd ℤ (m + 1 - k + 1) (m + 1) *
        companionNumerator (m + 1 - k) * Polynomial.X ^ (m + 1 - k + k * (k - 1) / 2)

/-- Base-changed companion numerator polynomial $h_n(X) \in R[X]$ over any commutative ring $R$. -/
noncomputable def companionNumeratorR (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (companionNumerator n).map (Int.castRingHom R)

/-- Explicit `Polynomial.map` formula for `companionNumeratorR`. -/
theorem companionNumeratorR_def (R : Type*) [CommRing R] (n : ℕ) :
    companionNumeratorR R n = (companionNumerator n).map (Int.castRingHom R) := by rfl

@[simp] theorem companionNumeratorR_zero (R : Type*) [CommRing R] :
    companionNumeratorR R 0 = 1 := by
  rw [companionNumeratorR_def, companionNumerator_zero, Polynomial.map_one]

@[simp] theorem companionNumeratorR_int (n : ℕ) :
    companionNumeratorR ℤ n = companionNumerator n := by
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext fun _ ↦ rfl
  rw [companionNumeratorR_def, hid, Polynomial.map_id]

/-- Recurrence formula for `companionNumeratorR` over any commutative ring $R$ for
$n \ge 1$. -/
theorem companionNumeratorR_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    companionNumeratorR R n =
      ∑ k ∈ Finset.Icc 1 n,
        polyQBinom R n k * cayleyIntervalProd R (n - k + 1) n *
          companionNumeratorR R (n - k) * Polynomial.X ^ (n - k + k * (k - 1) / 2) := by
  rw [companionNumeratorR_def, companionNumerator_of_pos hn, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, map_polyQBinom, map_cayleyIntervalProd, companionNumeratorR_def,
    Polynomial.map_pow, Polynomial.map_X]

end CompanionNumerator

/-! ### Section 4 derivation and the second main formula (``) -/

section CompanionDerivation
variable (R : Type*) [CommRing R]

/-- The $m$-th factor $(1 + a x^{m+1})^{m+1} \in (R\llbracket X \rrbracket)\llbracket X \rrbracket$
of the companion bivariate infinite product $\prod_{n=1}^{\infty} (1 + a x^n)^n$. -/
noncomputable def companionFactor (m : ℕ) : (R⟦X⟧)⟦X⟧ :=
  eulerAddFactor R m ^ (m + 1)

/-- Explicit power formula for `companionFactor`. -/
theorem companionFactor_def (m : ℕ) :
    companionFactor R m = eulerAddFactor R m ^ (m + 1) := by rfl

@[simp] theorem constantCoeff_companionFactor (m : ℕ) :
    PowerSeries.constantCoeff (companionFactor R m) = 1 := by
  simp [companionFactor_def]

/-- Every positive-$a$-degree coefficient of `companionFactor R m` is divisible by $x^{m+1}$. -/
theorem dvd_coeff_companionFactor (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (companionFactor R m) :=
  dvd_coeff_pow_of_dvd_coeff (fun _ h ↦ dvd_coeff_eulerAddFactor R m h) (m + 1) hj

/-- **Algebraic companion bivariate product series**
$G(x, a) = \prod_{m=0}^{\infty} (1 + a x^{m+1})^{m+1} \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
noncomputable def companionProdSeries : (R⟦X⟧)⟦X⟧ :=
  bivariateInfProd (companionFactor R)

/-- Explicit `bivariateInfProd` formula for `companionProdSeries`. -/
theorem companionProdSeries_def :
    companionProdSeries R = bivariateInfProd (companionFactor R) := by rfl

@[simp] theorem constantCoeff_companionProdSeries :
    PowerSeries.constantCoeff (companionProdSeries R) = 1 :=
  constantCoeff_bivariateInfProd (constantCoeff_companionFactor R)

private lemma companionFactor_succ_eq (m : ℕ) :
    companionFactor R (m + 1) =
      eulerAddFactor R (m + 1) *
        PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (companionFactor R m) := by
  rw [companionFactor_def, companionFactor_def, map_pow, rescale_X_eulerAddFactor, pow_succ']

/-- **Euler-shift functional equation for `companionProdSeries`**: over any commutative ring $R$,
$G(x, a) = \bigl(\prod_{m=0}^{\infty} (1 + a x^{m+1})\bigr) G(x, x a)$. -/
theorem companionProdSeries_eq_eulerAddSeries_mul_rescale :
    companionProdSeries R =
      eulerAddSeries R * PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (companionProdSeries R) := by
  have hc0 := constantCoeff_companionFactor R
  have hcd := fun m (j : ℕ) (hj : 1 ≤ j) ↦ dvd_coeff_companionFactor R m hj
  have he0 := constantCoeff_eulerAddFactor R
  have hed := fun m (j : ℕ) (hj : 1 ≤ j) ↦ dvd_coeff_eulerAddFactor R m hj
  have hed_succ : ∀ m j, 1 ≤ j →
      (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (eulerAddFactor R (m + 1)) :=
    fun m j hj ↦ (pow_dvd_pow _ (Nat.le_succ (m + 1))).trans (hed (m + 1) j hj)
  have hr0 : ∀ m,
      PowerSeries.constantCoeff
        (PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (companionFactor R m)) = 1 := fun m ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
  have hrd : ∀ m j, 1 ≤ j →
      (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣
        PowerSeries.coeff j (PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (companionFactor R m)) :=
    fun m j hj ↦ by
      rw [PowerSeries.coeff_rescale]
      exact dvd_mul_of_dvd_right (hcd m j hj) _
  conv_lhs => rw [companionProdSeries_def, bivariateInfProd_eq_zero_mul_succ hc0 hcd]
  simp_rw [companionFactor_succ_eq R]
  rw [bivariateInfProd_mul (fun m ↦ he0 (m + 1)) hed_succ hr0 hrd,
    bivariateInfProd_rescale_X hc0 hcd, ← companionProdSeries_def, companionFactor_def, pow_one,
    ← mul_assoc, ← bivariateInfProd_eq_zero_mul_succ he0 hed, bivariateInfProd_eulerAddFactor]

/-- **Coefficient recursion for $d_n = [a^n] G(x, a)$**: over any commutative ring $R$ and for
$1 \le n$,
$d_n = d_n x^n + \sum_{k=1}^{n} \frac{x^{k(k+1)/2}}{((1))\cdots((k))} d_{n-k} x^{n-k}$. -/
theorem coeff_companionProdSeries_rec {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (companionProdSeries R) =
      PowerSeries.coeff n (companionProdSeries R) * (PowerSeries.X : R⟦X⟧) ^ n +
        ∑ k ∈ Finset.Icc 1 n,
          (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) * invCayleySeriesProd R k *
            (PowerSeries.coeff (n - k) (companionProdSeries R) *
              (PowerSeries.X : R⟦X⟧) ^ (n - k)) := by
  rcases n with _ | m
  · omega
  · have h := congrArg (PowerSeries.coeff (m + 1))
      (companionProdSeries_eq_eulerAddSeries_mul_rescale R)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have hrange : Finset.range (m + 1 + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)] at h
    conv_lhs => rw [h]
    congr 1
    · rw [coeff_eulerAddSeries, Nat.zero_mul, Nat.zero_div, pow_zero, invCayleySeriesProd_zero,
        mul_one, one_mul, Nat.sub_zero, PowerSeries.coeff_rescale, mul_comm]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_eulerAddSeries, PowerSeries.coeff_rescale,
        mul_comm ((PowerSeries.X : R⟦X⟧) ^ (m + 1 - k))]

/-- Auxiliary series $e_n = ((1))\cdots((n)) d_n \in R\llbracket X \rrbracket$ over any commutative
ring $R$. -/
noncomputable def companionAuxSeries (n : ℕ) : R⟦X⟧ :=
  cayleySeriesProd R n * PowerSeries.coeff n (companionProdSeries R)

/-- Explicit formula for `companionAuxSeries`. -/
theorem companionAuxSeries_def (n : ℕ) :
    companionAuxSeries R n = cayleySeriesProd R n * PowerSeries.coeff n (companionProdSeries R) :=
  by rfl

@[simp] theorem companionAuxSeries_zero : companionAuxSeries R 0 = 1 := by
  rw [companionAuxSeries_def, cayleySeriesProd_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_companionProdSeries]

private lemma cayleyPolyProd_eq_mul_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    cayleyPolyProd R n =
      cayleyPolyProd R (n - k) * QAnalogue.polyQBinom R n k * cayleyPolyProd R k := by
  have hsplit := cayleyPolyProd_mul_cayleyIntervalProd R (Nat.sub_le n k)
  have hgauss := polyQBinom_mul_cayleyPolyProd R hk
  have hshift :
      (∏ j ∈ Finset.Icc 1 k, cayleyPoly R (n - k + j)) =
        cayleyIntervalProd R (n - k + 1) (n + 1) := by
    rw [cayleyIntervalProd_def]
    refine Finset.prod_bij (fun j _ ↦ n - k + j) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
    · intro _ _ _ _ h; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨m - (n - k), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [← hsplit, ← hshift, ← hgauss, mul_assoc]

private lemma cayleySeriesProd_mul_invCayleySeriesProd_of_le {n k : ℕ} (hk : k ≤ n) :
    cayleySeriesProd R n * invCayleySeriesProd R k =
      cayleySeriesProd R (n - k) * (QAnalogue.polyQBinom R n k).toPowerSeries := by
  have hpoly := congrArg Polynomial.toPowerSeries (cayleyPolyProd_eq_mul_polyQBinom R hk)
  rw [Polynomial.coe_mul, Polynomial.coe_mul, ← cayleySeriesProd_eq_toPowerSeries,
    ← cayleySeriesProd_eq_toPowerSeries, ← cayleySeriesProd_eq_toPowerSeries] at hpoly
  rw [hpoly, mul_assoc, cayleySeriesProd_mul_invCayleySeriesProd, mul_one]

/-- **Cleared auxiliary recursion for $e_n$**: over any commutative ring $R$ and for $1 \le n$,
$(1 - X^n) e_n = \sum_{k=1}^{n} X^{n-k} e_{n-k} X^{k(k+1)/2} \binom{n}{k}_X$. -/
theorem cayleySeriesFactor_mul_companionAuxSeries {n : ℕ} (hn : 1 ≤ n) :
    cayleySeriesFactor R n * companionAuxSeries R n =
      ∑ k ∈ Finset.Icc 1 n,
        (PowerSeries.X : R⟦X⟧) ^ (n - k) * companionAuxSeries R (n - k) *
          (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) *
          (QAnalogue.polyQBinom R n k).toPowerSeries := by
  have hrec := coeff_companionProdSeries_rec R hn
  have hsub :
      cayleySeriesFactor R n * PowerSeries.coeff n (companionProdSeries R) =
        ∑ k ∈ Finset.Icc 1 n,
          (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) * invCayleySeriesProd R k *
            (PowerSeries.coeff (n - k) (companionProdSeries R) *
              (PowerSeries.X : R⟦X⟧) ^ (n - k)) := by
    rw [cayleySeriesFactor_def]
    linear_combination hrec
  calc
    cayleySeriesFactor R n * companionAuxSeries R n
      = cayleySeriesProd R n *
          (cayleySeriesFactor R n * PowerSeries.coeff n (companionProdSeries R)) := by
          rw [companionAuxSeries_def]; ring
    _ = ∑ k ∈ Finset.Icc 1 n,
          cayleySeriesProd R n *
            ((PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) * invCayleySeriesProd R k *
              (PowerSeries.coeff (n - k) (companionProdSeries R) *
                (PowerSeries.X : R⟦X⟧) ^ (n - k))) := by
          rw [hsub, Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc 1 n,
          (PowerSeries.X : R⟦X⟧) ^ (n - k) * companionAuxSeries R (n - k) *
            (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) *
            (QAnalogue.polyQBinom R n k).toPowerSeries := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
          have hcancel := cayleySeriesProd_mul_invCayleySeriesProd_of_le R hkn
          rw [companionAuxSeries_def]
          linear_combination
            (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) *
              PowerSeries.coeff (n - k) (companionProdSeries R) *
              (PowerSeries.X : R⟦X⟧) ^ (n - k) * hcancel

private lemma mul_succ_div_two_eq {k : ℕ} (hk : 1 ≤ k) :
    k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | r
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [show (r + 1) * (r + 1 + 1) = (r + 1) * r + 2 * (r + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- **Denominator-cleared companion coefficient formula**: over any commutative ring $R$ and for
every $n \in \mathbb{N}$, $(((1))\cdots((n)))^2 [a^n] G(x, a) = h_n(x) x^n$. -/
theorem cayleySeriesProd_sq_mul_coeff_companionProdSeries (n : ℕ) :
    cayleySeriesProd R n ^ 2 * PowerSeries.coeff n (companionProdSeries R) =
      (companionNumeratorR R n).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
      have haux :
          cayleySeriesProd R (m + 1) ^ 2 * PowerSeries.coeff (m + 1) (companionProdSeries R) =
            cayleySeriesProd R m *
              (cayleySeriesFactor R (m + 1) * companionAuxSeries R (m + 1)) := by
        rw [companionAuxSeries_def, cayleySeriesProd_succ]; ring
      rw [haux, cayleySeriesFactor_mul_companionAuxSeries R hn1, Finset.mul_sum,
        companionNumeratorR_of_pos R hn1]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hlt : m + 1 - k < m + 1 := by omega
      have hsplit := congrArg Polynomial.toPowerSeries
        (cayleyPolyProd_mul_cayleyIntervalProd R (by omega : m + 1 - k ≤ m))
      rw [Polynomial.coe_mul, ← cayleySeriesProd_eq_toPowerSeries,
        ← cayleySeriesProd_eq_toPowerSeries] at hsplit
      have hexp :
          (m + 1 - k) + (m + 1 - k) + k * (k + 1) / 2 =
            (m + 1 - k + k * (k - 1) / 2) + (m + 1) := by
        rw [mul_succ_div_two_eq hk1]; omega
      calc
        cayleySeriesProd R m *
            ((PowerSeries.X : R⟦X⟧) ^ (m + 1 - k) * companionAuxSeries R (m + 1 - k) *
              (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) *
              (QAnalogue.polyQBinom R (m + 1) k).toPowerSeries)
          = (QAnalogue.polyQBinom R (m + 1) k).toPowerSeries *
              (cayleyIntervalProd R (m + 1 - k + 1) (m + 1)).toPowerSeries *
              (cayleySeriesProd R (m + 1 - k) ^ 2 *
                PowerSeries.coeff (m + 1 - k) (companionProdSeries R)) *
              (PowerSeries.X : R⟦X⟧) ^ (m + 1 - k) *
              (PowerSeries.X : R⟦X⟧) ^ (k * (k + 1) / 2) := by
              rw [← hsplit, companionAuxSeries_def]; ring
        _ = (QAnalogue.polyQBinom R (m + 1) k).toPowerSeries *
              (cayleyIntervalProd R (m + 1 - k + 1) (m + 1)).toPowerSeries *
              (companionNumeratorR R (m + 1 - k)).toPowerSeries *
              ((PowerSeries.X : R⟦X⟧) ^ ((m + 1 - k) + (m + 1 - k) + k * (k + 1) / 2)) := by
              rw [ih (m + 1 - k) hlt, pow_add, pow_add]; ring
        _ = Polynomial.coeToPowerSeries.ringHom
              (QAnalogue.polyQBinom R (m + 1) k *
                cayleyIntervalProd R (m + 1 - k + 1) (m + 1) *
                companionNumeratorR R (m + 1 - k) *
                Polynomial.X ^ (m + 1 - k + k * (k - 1) / 2)) *
              (PowerSeries.X : R⟦X⟧) ^ (m + 1) := by
              rw [hexp, pow_add]
              simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
                Polynomial.coe_pow, Polynomial.coe_X]
              ring

/-- **Rational formula for $[a^n] G(x, a)$**:
$[a^n] \prod_{m=0}^{\infty} (1 + a x^{m+1})^{m+1} =
h_n(x) x^n (((1))\cdots((n)))^{-2}$ over any commutative ring $R$. -/
theorem coeff_companionProdSeries_eq (n : ℕ) :
    PowerSeries.coeff n (companionProdSeries R) =
      (companionNumeratorR R n).toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n *
        invCayleySeriesProd R n ^ 2 := by
  have h1 := cayleySeriesProd_sq_mul_coeff_companionProdSeries R n
  have h2 : cayleySeriesProd R n ^ 2 * invCayleySeriesProd R n ^ 2 = 1 := by
    rw [← mul_pow, cayleySeriesProd_mul_invCayleySeriesProd, one_pow]
  linear_combination invCayleySeriesProd R n ^ 2 * h1 -
    PowerSeries.coeff n (companionProdSeries R) * h2

end CompanionDerivation

section CompanionTopology
open scoped PowerSeries.WithPiTopology
variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- **Companion bivariate infinite-product formula (`HasProd` form)**: over any topological
commutative ring $R$, $\prod_{m=0}^{\infty} (1 + a x^{m+1})^{m+1}$ converges in
`PowerSeries.WithPiTopology` to `companionProdSeries R`. -/
theorem hasProd_companionFactor : HasProd (companionFactor R) (companionProdSeries R) :=
  hasProd_bivariateInfProd (constantCoeff_companionFactor R)
    (fun m _ hj ↦ dvd_coeff_companionFactor R m hj)

/-- **Companion bivariate infinite-product formula (`tprod` form)**: over any Hausdorff topological
commutative ring $R$,
$\prod'_{m : \mathbb{N}} \mathrm{companionFactor}(R, m) = \mathrm{companionProdSeries}(R)$. -/
theorem tprod_companionFactor [T2Space R] :
    (∏' m : ℕ, companionFactor R m) = companionProdSeries R :=
  (hasProd_companionFactor R).tprod_eq

private lemma eq_one_add_tsum_C_coeff_succ_bivariate [T2Space R] (f : (R⟦X⟧)⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 1) :
    f = 1 + ∑' n : ℕ, PowerSeries.C (PowerSeries.coeff (n + 1) f) *
      (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1) := by
  have hsum : HasSum
      (fun n : ℕ ↦ PowerSeries.C (PowerSeries.coeff (n + 1) f) *
        (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1)) (f - 1) := by
    rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d; refine tendsto_nhds_of_eventually_eq ?_
    rcases d with _ | k
    · exact Filter.Eventually.of_forall fun _ ↦ by
        simp [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · refine Filter.eventually_atTop.mpr ⟨{k}, fun s hs ↦ ?_⟩
      rw [map_sum, Finset.sum_eq_single k, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl,
        map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero]
      · intro n _ hnk
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ hnk (Nat.succ.inj h).symm)]
      · exact fun hnot ↦ absurd (hs (Finset.mem_singleton_self k)) hnot
  rw [hsum.tsum_eq]; ring

/-- **Companion bivariate infinite-product expansion (`1 + tsum` form)**: over any Hausdorff
topological commutative ring $R$,
$$\prod_{m=0}^{\infty} (1 + a x^{m+1})^{m+1} =
  1 + \sum_{n=0}^{\infty}
    \frac{h_{n+1}(x) x^{n+1}}{(((1))\cdots((n+1)))^2}\, a^{n+1}.$$ -/
theorem tprod_companionFactor_eq_one_add_tsum [T2Space R] :
    (∏' m : ℕ, companionFactor R m) =
      1 + ∑' n : ℕ,
        PowerSeries.C
          ((companionNumeratorR R (n + 1)).toPowerSeries *
            (PowerSeries.X : R⟦X⟧) ^ (n + 1) * invCayleySeriesProd R (n + 1) ^ 2) *
          (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1) := by
  rw [tprod_companionFactor R]
  simpa only [coeff_companionProdSeries_eq] using
    eq_one_add_tsum_C_coeff_succ_bivariate R (companionProdSeries R)
      (constantCoeff_companionProdSeries R)

end CompanionTopology

/-! ### Connection with strict bipartite tuples -/

section StrictBipartiteBridge

private def pairWeight (z : (ℕ ×ₗ ℕ)ᵒᵈ) : ℕ :=
  (ofLex (OrderDual.ofDual z)).1 + (ofLex (OrderDual.ofDual z)).2

private def boxToDual (N : ℕ) (u : Σ m : Fin N, Fin (m.1 + 1)) : (ℕ ×ₗ ℕ)ᵒᵈ :=
  OrderDual.toDual (toLex (u.1.1 + 1 - u.2.1, u.2.1))

private lemma boxToDual_injective (N : ℕ) : Function.Injective (boxToDual N) := fun u₁ u₂ h ↦ by
  have hp : (u₁.1.1 + 1 - u₁.2.1, u₁.2.1) = (u₂.1.1 + 1 - u₂.2.1, u₂.2.1) :=
    ofLex.injective (OrderDual.ofDual.injective h)
  have hk : u₁.2.1 = u₂.2.1 := congrArg Prod.snd hp
  have hm : u₁.1 = u₂.1 := Fin.ext (by
    have h1 := congrArg Prod.fst hp
    have := u₁.2.isLt; have := u₂.2.isLt
    dsimp only at h1 hk; omega)
  rcases u₁ with ⟨m₁, k₁⟩; rcases u₂ with ⟨m₂, k₂⟩
  dsimp only at hm hk; subst hm
  exact congrArg (Sigma.mk m₁) (Fin.ext hk)

private def boxFinset (N : ℕ) : Finset (ℕ ×ₗ ℕ)ᵒᵈ :=
  Finset.univ.image (boxToDual N)

private lemma mem_boxFinset_iff {N : ℕ} {z : (ℕ ×ₗ ℕ)ᵒᵈ} :
    z ∈ boxFinset N ↔ 1 ≤ (ofLex (OrderDual.ofDual z)).1 ∧ pairWeight z ≤ N := by
  rw [boxFinset, Finset.mem_image]
  refine ⟨fun ⟨u, _, hu⟩ ↦ ?_, fun ⟨h1, hsum⟩ ↦ ?_⟩
  · subst hu
    have hk := u.2.isLt; have hm := u.1.isLt
    have hfst : (ofLex (OrderDual.ofDual (boxToDual N u))).1 = u.1.1 + 1 - u.2.1 := rfl
    have hsnd : (ofLex (OrderDual.ofDual (boxToDual N u))).2 = u.2.1 := rfl
    rw [pairWeight, hfst, hsnd]
    omega
  · set a := (ofLex (OrderDual.ofDual z)).1
    set b := (ofLex (OrderDual.ofDual z)).2
    have hsum' : a + b ≤ N := hsum
    refine ⟨⟨⟨a + b - 1, by omega⟩, ⟨b, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
    apply OrderDual.ofDual.injective; apply ofLex.injective
    change (a + b - 1 + 1 - b, b) = (a, b)
    exact Prod.ext (by omega) rfl

private lemma prod_companionFactor_eq_prod_boxFinset (R : Type*) [CommRing R] (N : ℕ) :
    (∏ m ∈ Finset.range N, companionFactor R m) =
      ∏ z ∈ boxFinset N,
        (1 + PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ pairWeight z) * PowerSeries.X) := by
  rw [boxFinset, Finset.prod_image fun _ _ _ _ h ↦ boxToDual_injective N h]
  have hpair (u : Σ m : Fin N, Fin (m.1 + 1)) :
      pairWeight (boxToDual N u) = u.1.1 + 1 := by
    have hk := u.2.isLt
    change (u.1.1 + 1 - u.2.1) + u.2.1 = u.1.1 + 1
    omega
  simp_rw [hpair, ← eulerAddFactor_def]
  rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  dsimp only
  rw [companionFactor_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma prod_one_add_C_X_pow_mul_X {α : Type*} (R : Type*) [CommRing R]
    (s : Finset α) (w : α → ℕ) :
    (∏ z ∈ s, (1 + PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ w z) * PowerSeries.X)) =
      ∑ t ∈ s.powerset,
        PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ (∑ z ∈ t, w z)) *
          (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ t.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj, add_mul,
      one_mul]
    congr 1
    rw [Finset.mul_sum, Finset.sum_image (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hat : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
      rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat, pow_add, map_mul, pow_succ']
      ring
    · have ha1 : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
      have ha2 : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
      have hcard := congrArg (fun x : Finset α ↦ x.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using hcard

private lemma coeff_coeff_prod_one_add_C_X_pow_mul_X {α : Type*} (R : Type*)
    [CommRing R] (s : Finset α) (w : α → ℕ) (n i : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff n
        (∏ z ∈ s, (1 + PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ w z) * PowerSeries.X))) =
      ((s.powerset.filter fun t ↦ t.card = n ∧ (∑ z ∈ t, w z) = i).card : R) := by
  classical
  rw [prod_one_add_C_X_pow_mul_X, map_sum, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases hcard : t.card = n
  · rw [ite_eq_left hcard.symm, PowerSeries.coeff_X_pow]
    by_cases hsum : (∑ z ∈ t, w z) = i
    · simp [hcard, hsum]
    · have hne : i ≠ ∑ z ∈ t, w z := Ne.symm hsum
      simp [hcard, hsum, hne]
  · have hne : n ≠ t.card := Ne.symm hcard
    simp [hcard, hne]

private def boxSubsetEquivStrictBipartite (n i : ℕ) :
    {t : Finset (ℕ ×ₗ ℕ)ᵒᵈ //
        t ∈ (boxFinset i).powerset.filter fun t ↦ t.card = n ∧ (∑ z ∈ t, pairWeight z) = i} ≃
      {p : Fin n → ℕ × ℕ //
        Combinatorics.IsStrictBipartiteTuple n p ∧ Combinatorics.bipartiteWeight p = i} where
  toFun t :=
    let ht_mem := Finset.mem_filter.mp t.2
    let ht_sub := Finset.mem_powerset.mp ht_mem.1
    let ht_card := ht_mem.2.1
    ⟨fun r ↦ ofLex (OrderDual.ofDual (t.1.orderEmbOfFin ht_card r)), by
      refine ⟨⟨fun r ↦ (mem_boxFinset_iff.mp (ht_sub (t.1.orderEmbOfFin_mem ht_card r))).1,
        fun r₁ r₂ hr ↦ OrderDual.ofDual_lt_ofDual.mpr ((t.1.orderEmbOfFin ht_card).strictMono hr)⟩,
        ?_⟩
      rw [Combinatorics.bipartiteWeight_def]
      calc
        (∑ r : Fin n, pairWeight (t.1.orderEmbOfFin ht_card r))
          = ∑ z ∈ Finset.univ.image (t.1.orderEmbOfFin ht_card), pairWeight z :=
              (Finset.sum_image fun _ _ _ _ h ↦ (t.1.orderEmbOfFin ht_card).injective h).symm
        _ = ∑ z ∈ t.1, pairWeight z := by rw [Finset.image_orderEmbOfFin_univ]
        _ = i := ht_mem.2.2⟩
  invFun p :=
    let f : Fin n → (ℕ ×ₗ ℕ)ᵒᵈ := fun r ↦ OrderDual.toDual (toLex (p.1 r))
    have hf : StrictMono f := fun r₁ r₂ hr ↦ OrderDual.toDual_lt_toDual.mpr (p.2.1.2 hr)
    ⟨Finset.univ.image f, by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun z hz ↦ ?_,
        (Finset.card_image_of_injective _ hf.injective).trans (by simp),
        (Finset.sum_image fun _ _ _ _ h ↦ hf.injective h).trans ?_⟩
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        refine mem_boxFinset_iff.mpr ⟨p.2.1.1 r, ?_⟩
        change (p.1 r).1 + (p.1 r).2 ≤ i
        exact (Finset.single_le_sum (f := fun j : Fin n ↦ (p.1 j).1 + (p.1 j).2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans_eq p.2.2
      · rw [← p.2.2, Combinatorics.bipartiteWeight_def]; rfl⟩
  left_inv t :=
    Subtype.ext (t.1.image_orderEmbOfFin_univ (Finset.mem_filter.mp t.2).2.1)
  right_inv p := by
    apply Subtype.ext; ext r : 1
    let f : Fin n → (ℕ ×ₗ ℕ)ᵒᵈ := fun j ↦ OrderDual.toDual (toLex (p.1 j))
    have hf : StrictMono f := fun r₁ r₂ hr ↦ OrderDual.toDual_lt_toDual.mpr (p.2.1.2 hr)
    have hcard : (Finset.univ.image f).card = n :=
      (Finset.card_image_of_injective _ hf.injective).trans (by simp)
    have huniq := (Finset.orderEmbOfFin_unique hcard
      (fun j ↦ Finset.mem_image_of_mem f (Finset.mem_univ j)) hf).symm
    exact congrArg (ofLex ∘ OrderDual.ofDual) (congrFun huniq r)

/-- **Combinatorial generating-series identity for `companionProdSeries`**: for every commutative
ring $R$ and $n \in \mathbb{N}$, $[a^n] \prod_{m=0}^{\infty} (1 + a x^{m+1})^{m+1}$ equals the
strict-bipartite generating series `Combinatorics.strictBipartiteSeries R n`. -/
theorem coeff_companionProdSeries_eq_strictBipartiteSeries (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (companionProdSeries R) = Combinatorics.strictBipartiteSeries R n := by
  ext i
  rw [companionProdSeries_def,
    coeff_coeff_bivariateInfProd_eq_prod_of_subset (constantCoeff_companionFactor R)
      (fun m _ hj ↦ dvd_coeff_companionFactor R m hj) subset_rfl n,
    prod_companionFactor_eq_prod_boxFinset, coeff_coeff_prod_one_add_C_X_pow_mul_X,
    Combinatorics.coeff_strictBipartiteSeries,
    Nat.card_congr (boxSubsetEquivStrictBipartite n i).symm, Nat.card_eq_fintype_card,
    Fintype.card_coe]

end StrictBipartiteBridge

/-! ### Initial expansions, strict-bipartite positivity, and discrepancy counterexamples -/

section RemarkAndPositivity
open QAnalogue

private lemma poly_eq_of_toPowerSeries_mul_X_pow_eq {R : Type*} [CommRing R] {P Q : R[X]} {n : ℕ}
    (h : P.toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n =
      Q.toPowerSeries * (PowerSeries.X : R⟦X⟧) ^ n) : P = Q := by
  ext d; have hd := congrArg (PowerSeries.coeff (d + n)) h
  rw [mul_comm P.toPowerSeries, mul_comm Q.toPowerSeries, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_X_pow_mul, Polynomial.coeff_coe, Polynomial.coeff_coe] at hd
  exact hd
/-- Degree-$1$ companion numerator polynomial $h_1(X) = 1$. -/
@[simp] theorem companionNumerator_one : companionNumerator 1 = 1 := by
  rw [companionNumerator_of_pos (by decide : 1 ≤ 1)]; simp [polyQBinom_succ_succ]
/-- Degree-$2$ companion numerator polynomial $h_2(X) = 2 X$. -/
theorem companionNumerator_two : companionNumerator 2 = 2 * Polynomial.X := by
  rw [companionNumerator_of_pos (by decide : 1 ≤ 2),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, companionNumerator_one,
    companionNumerator_zero, polyQBinom_succ_succ, polyQBinom_zero_right, polyQBinom_zero_left_succ,
    cayleyIntervalProd_def, Finset.Ico_self, Finset.prod_empty,
    show Finset.Ico 1 2 = {1} by rfl, Finset.prod_singleton, cayleyPoly_def]
  ring

/-- Degree-$3$ companion numerator polynomial $h_3(X) = X^2 (1 + 4 X + X^2)$. -/
theorem companionNumerator_three :
    companionNumerator 3 = Polynomial.X ^ 2 * (1 + 4 * Polynomial.X + Polynomial.X ^ 2) := by
  rw [companionNumerator_of_pos (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, companionNumerator_two,
    companionNumerator_one, companionNumerator_zero, polyQBinom_succ_succ, polyQBinom_zero_right,
    polyQBinom_zero_left_succ, cayleyIntervalProd_def, Finset.Ico_self, Finset.prod_empty,
    show Finset.Ico 2 3 = {2} by rfl, show Finset.Ico 1 3 = {1, 2} by rfl,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
    cayleyPoly_def]
  ring

/-- Degree-$4$ companion numerator polynomial
$h_4(X) = X^4 (3 + 4 X + 10 X^2 + 4 X^3 + 3 X^4)$. -/
theorem companionNumerator_four :
    companionNumerator 4 =
      Polynomial.X ^ 4 *
        (3 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
          3 * Polynomial.X ^ 4) := by
  rw [companionNumerator_of_pos (by decide : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, companionNumerator_three,
    companionNumerator_two, companionNumerator_one, companionNumerator_zero, polyQBinom_succ_succ,
    polyQBinom_zero_right, polyQBinom_zero_left_succ, cayleyIntervalProd_def, Finset.Ico_self,
    Finset.prod_empty, show Finset.Ico 3 4 = {3} by rfl, show Finset.Ico 2 4 = {2, 3} by rfl,
    show Finset.Ico 1 4 = {1, 2, 3} by rfl,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    cayleyPoly_def]
  ring

/-- Degree-$5$ companion numerator polynomial
$h_5(X) = X^6 (3 + 8 X + 15 X^2 + 20 X^3 + 28 X^4 + 20 X^5 + 15 X^6 + 8 X^7 + 3 X^8)$. -/
theorem companionNumerator_five :
    companionNumerator 5 =
      Polynomial.X ^ 6 *
        (3 + 8 * Polynomial.X + 15 * Polynomial.X ^ 2 + 20 * Polynomial.X ^ 3 +
          28 * Polynomial.X ^ 4 + 20 * Polynomial.X ^ 5 + 15 * Polynomial.X ^ 6 +
          8 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8) := by
  rw [companionNumerator_of_pos (by decide : 1 ≤ 5),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 5), Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, companionNumerator_four,
    companionNumerator_three, companionNumerator_two, companionNumerator_one,
    companionNumerator_zero, polyQBinom_succ_succ, polyQBinom_zero_right, polyQBinom_zero_left_succ,
    cayleyIntervalProd_def, Finset.Ico_self, Finset.prod_empty,
    show Finset.Ico 4 5 = {4} by rfl, show Finset.Ico 3 5 = {3, 4} by rfl,
    show Finset.Ico 2 5 = {2, 3, 4} by rfl, show Finset.Ico 1 5 = {1, 2, 3, 4} by rfl,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.prod_singleton,
    cayleyPoly_def]
  ring

/-- **Combinatorial identification of $h_n(X)$**: for every $n \in \mathbb{N}$,
`companionNumerator n` equals the joint $(\mathrm{maj}, \mathrm{iamaj})$ permutation polynomial
`Equiv.Perm.majAscentPoly n`. -/
theorem companionNumerator_eq_majAscentPoly (n : ℕ) :
    companionNumerator n = Equiv.Perm.majAscentPoly n := by
  apply poly_eq_of_toPowerSeries_mul_X_pow_eq (n := n)
  have h1 := cayleySeriesProd_sq_mul_coeff_companionProdSeries ℤ n
  rw [companionNumeratorR_int, coeff_companionProdSeries_eq_strictBipartiteSeries] at h1
  have h2 := Combinatorics.mul_strictBipartiteSeries ℤ n
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext fun _ ↦ rfl
  rw [hid, Polynomial.map_id] at h2
  have hcay : cayleySeriesProd ℤ n =
      ∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ j) := by
    rw [cayleySeriesProd_def]
    exact Finset.prod_congr rfl fun j _ ↦ cayleySeriesFactor_def ℤ j
  rw [hcay] at h1
  exact h1.symm.trans h2

/-- Every coefficient of $h_n(X) \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_companionNumerator_nonneg (n d : ℕ) :
    0 ≤ (companionNumerator n).coeff d := by
  rw [companionNumerator_eq_majAscentPoly]
  exact Equiv.Perm.coeff_majAscentPoly_nonneg n d

/-- Evaluating $h_n(X)$ at $X = 1$ yields $n!$. -/
theorem eval_one_companionNumerator (n : ℕ) :
    (companionNumerator n).eval 1 = (n.factorial : ℤ) := by
  rw [companionNumerator_eq_majAscentPoly]
  exact Equiv.Perm.eval_one_majAscentPoly n

end RemarkAndPositivity

section PrintedRecurrenceDiscrepancy
open QAnalogue

/-- Polynomial sequence $\tilde{h}_n(X) \in \mathbb{Z}[X]$ defined recursively with monomial
exponent $X^{k(k-1)/2}$ in place of $X^{n - k + k(k-1)/2}$, with $\tilde{h}_0(X) = 1$. -/
noncomputable def printedCompanionNumerator : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
      polyQBinom ℤ (n + 1) k.1 * cayleyIntervalProd ℤ (n + 1 - k.1 + 1) (n + 1) *
        printedCompanionNumerator (n + 1 - k.1) *
        Polynomial.X ^ (k.1 * (k.1 - 1) / 2)
termination_by n => n
decreasing_by
  have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
  omega

@[simp] theorem printedCompanionNumerator_zero : printedCompanionNumerator 0 = 1 := by
  rw [printedCompanionNumerator]

/-- Explicit recurrence formula for `printedCompanionNumerator` for $1 \le n$, with monomial
exponent $X^{k(k-1)/2}$. -/
theorem printedCompanionNumerator_of_pos {n : ℕ} (hn : 1 ≤ n) :
    printedCompanionNumerator n =
      ∑ k ∈ Finset.Icc 1 n,
        polyQBinom ℤ n k * cayleyIntervalProd ℤ (n - k + 1) n *
          printedCompanionNumerator (n - k) * Polynomial.X ^ (k * (k - 1) / 2) := by
  rcases n with _ | m
  · omega
  · rw [printedCompanionNumerator]
    exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun k ↦
      polyQBinom ℤ (m + 1) k * cayleyIntervalProd ℤ (m + 1 - k + 1) (m + 1) *
        printedCompanionNumerator (m + 1 - k) * Polynomial.X ^ (k * (k - 1) / 2)

private lemma printedCompanionNumerator_one : printedCompanionNumerator 1 = 1 := by
  rw [printedCompanionNumerator_of_pos (by decide : 1 ≤ 1)]
  simp [polyQBinom_succ_succ]

/-- At $n = 2$, `printedCompanionNumerator 2` evaluates to $1 + 2 X - X^2$. -/
theorem printedCompanionNumerator_two :
    printedCompanionNumerator 2 = 1 + 2 * Polynomial.X - Polynomial.X ^ 2 := by
  rw [printedCompanionNumerator_of_pos (by decide : 1 ≤ 2),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,
    printedCompanionNumerator_one, printedCompanionNumerator_zero, polyQBinom_succ_succ,
    polyQBinom_zero_right, polyQBinom_zero_left_succ, cayleyIntervalProd_def, Finset.Ico_self,
    Finset.prod_empty, show Finset.Ico 1 2 = {1} by rfl, Finset.prod_singleton, cayleyPoly_def]
  ring

/-- Counterexample at $n = 2$: `printedCompanionNumerator 2` disagrees with the companion numerator
`companionNumerator 2 = 2 * X`. -/
theorem printedCompanionNumerator_two_ne :
    printedCompanionNumerator 2 ≠ companionNumerator 2 := fun h ↦ by
  have heval := congrArg (Polynomial.eval (0 : ℤ)) h
  rw [printedCompanionNumerator_two, companionNumerator_two] at heval
  norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X] at heval

/-- Counterexample at $n = 2$: multiplying `printedCompanionNumerator 2` by $X^2$ does not match
the cleared $a^2$-coefficient $(((1))((2)))^2 [a^2] G(x, a)$ of `companionProdSeries ℤ`. -/
theorem printedCompanionNumerator_fails_coeff_two :
    (printedCompanionNumerator 2).toPowerSeries * (PowerSeries.X : ℤ⟦X⟧) ^ 2 ≠
      cayleySeriesProd ℤ 2 ^ 2 *
        PowerSeries.coeff 2 (companionProdSeries ℤ) := fun h ↦ by
  rw [cayleySeriesProd_sq_mul_coeff_companionProdSeries ℤ 2, companionNumeratorR_int] at h
  exact printedCompanionNumerator_two_ne (poly_eq_of_toPowerSeries_mul_X_pow_eq h)

end PrintedRecurrenceDiscrepancy

section CompanionDiscrepancies

/-- Counterexample at $n = 2$ showing that replacing `companionAuxSeries ℤ (2 - k)` by
`coeff (2 - k) (companionProdSeries ℤ)` on the right-hand side of
`cayleySeriesFactor_mul_companionAuxSeries` produces a distinct power series in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem printed_companionAux_rhs_two_ne :
    cayleySeriesFactor ℤ 2 * companionAuxSeries ℤ 2 ≠
      ∑ k ∈ Finset.Icc 1 2,
        (PowerSeries.X : ℤ⟦X⟧) ^ (2 - k) *
          PowerSeries.coeff (2 - k) (companionProdSeries ℤ) *
          (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) *
          (QAnalogue.polyQBinom ℤ 2 k).toPowerSeries := fun h ↦ by
  have hmul := congrArg (fun s ↦ cayleySeriesProd ℤ 1 ^ 2 * s) h
  have hc1 : cayleySeriesProd ℤ 1 = 1 - (PowerSeries.X : ℤ⟦X⟧) := by
    rw [cayleySeriesProd_succ, cayleySeriesProd_zero, one_mul, cayleySeriesFactor_def, pow_one]
  have hlhs : cayleySeriesProd ℤ 1 ^ 2 * (cayleySeriesFactor ℤ 2 * companionAuxSeries ℤ 2) =
      (1 - (PowerSeries.X : ℤ⟦X⟧)) *
        ((PowerSeries.X : ℤ⟦X⟧) ^ 3 + (PowerSeries.X : ℤ⟦X⟧) ^ 3) := by
    have hstep : cayleySeriesProd ℤ 1 ^ 2 * (cayleySeriesFactor ℤ 2 * companionAuxSeries ℤ 2) =
        cayleySeriesProd ℤ 1 *
          (cayleySeriesProd ℤ 2 ^ 2 * PowerSeries.coeff 2 (companionProdSeries ℤ)) := by
      rw [companionAuxSeries_def, cayleySeriesProd_succ ℤ 1]; ring
    rw [hstep, cayleySeriesProd_sq_mul_coeff_companionProdSeries ℤ 2, companionNumeratorR_int,
      companionNumerator_two, show (2 : ℤ[X]) = 1 + 1 by norm_num, Polynomial.coe_mul,
      Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, hc1]
    ring
  have hqb21 : (QAnalogue.polyQBinom ℤ 2 1).toPowerSeries = 1 + (PowerSeries.X : ℤ⟦X⟧) := by
    have hp : QAnalogue.polyQBinom ℤ 2 1 = 1 + Polynomial.X := by
      simp only [QAnalogue.polyQBinom_succ_succ, QAnalogue.polyQBinom_zero_right,
        QAnalogue.polyQBinom_zero_left_succ]
      ring
    rw [hp, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  have hqb22 : (QAnalogue.polyQBinom ℤ 2 2).toPowerSeries = 1 := by
    have hp : QAnalogue.polyQBinom ℤ 2 2 = 1 := by
      rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self]
    rw [hp, Polynomial.coe_one]
  have hrhs : cayleySeriesProd ℤ 1 ^ 2 *
      (∑ k ∈ Finset.Icc 1 2,
        (PowerSeries.X : ℤ⟦X⟧) ^ (2 - k) *
          PowerSeries.coeff (2 - k) (companionProdSeries ℤ) *
          (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2) *
          (QAnalogue.polyQBinom ℤ 2 k).toPowerSeries) =
      (PowerSeries.X : ℤ⟦X⟧) ^ 3 * (1 + (PowerSeries.X : ℤ⟦X⟧)) +
        (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ 2 * (PowerSeries.X : ℤ⟦X⟧) ^ 3 := by
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      mul_add]
    simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, hqb21, hqb22]
    have hd1 : cayleySeriesProd ℤ 1 ^ 2 * PowerSeries.coeff 1 (companionProdSeries ℤ) =
        (PowerSeries.X : ℤ⟦X⟧) := by
      rw [cayleySeriesProd_sq_mul_coeff_companionProdSeries ℤ 1, companionNumeratorR_int,
        companionNumerator_one, Polynomial.coe_one, one_mul, pow_one]
    have hd0 : PowerSeries.coeff 0 (companionProdSeries ℤ) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_companionProdSeries]
    congr 1
    · linear_combination (PowerSeries.X : ℤ⟦X⟧) ^ 2 * (1 + (PowerSeries.X : ℤ⟦X⟧)) * hd1
    · rw [hd0, hc1]; ring
  rw [hlhs, hrhs] at hmul
  have hdiff : (PowerSeries.X : ℤ⟦X⟧) ^ 4 + (PowerSeries.X : ℤ⟦X⟧) ^ 5 = 0 := by
    linear_combination -hmul
  have hc4 := congrArg (PowerSeries.coeff 4) hdiff
  rw [map_add, PowerSeries.coeff_X_pow, ite_eq_left rfl, PowerSeries.coeff_X_pow,
    ite_eq_right (by decide), map_zero] at hc4
  norm_num at hc4

/-- Counterexample showing that replacing $(1 - X^3)^2$ by $(1 - X^3)^3$ in the cleared
$a^3$-denominator of `companionProdSeries ℤ` disagrees with
`(companionNumerator 3).toPowerSeries * X ^ 3`. -/
theorem printed_companion_denom_three_ne :
    (cayleySeriesFactor ℤ 1 ^ 2 * cayleySeriesFactor ℤ 2 ^ 2 * cayleySeriesFactor ℤ 3 ^ 3) *
        PowerSeries.coeff 3 (companionProdSeries ℤ) ≠
      (companionNumerator 3).toPowerSeries * (PowerSeries.X : ℤ⟦X⟧) ^ 3 :=
  fun h ↦ by
  set F : ℤ⟦X⟧ := (companionNumerator 3).toPowerSeries * (PowerSeries.X : ℤ⟦X⟧) ^ 3
  have hprod : cayleySeriesProd ℤ 3 =
      cayleySeriesFactor ℤ 1 * cayleySeriesFactor ℤ 2 * cayleySeriesFactor ℤ 3 := by
    rw [cayleySeriesProd_succ, cayleySeriesProd_succ, cayleySeriesProd_succ,
      cayleySeriesProd_zero, one_mul]
  have hlhs : (cayleySeriesFactor ℤ 1 ^ 2 * cayleySeriesFactor ℤ 2 ^ 2 *
      cayleySeriesFactor ℤ 3 ^ 3) * PowerSeries.coeff 3 (companionProdSeries ℤ) =
      cayleySeriesFactor ℤ 3 * F := by
    have hsq := cayleySeriesProd_sq_mul_coeff_companionProdSeries ℤ 3
    rw [companionNumeratorR_int] at hsq
    dsimp only [F]; rw [← hsq, hprod]; ring
  rw [hlhs, cayleySeriesFactor_def] at h
  have hzero : (PowerSeries.X : ℤ⟦X⟧) ^ 3 * F = 0 := by linear_combination -h
  have hexp : (PowerSeries.X : ℤ⟦X⟧) ^ 3 * F =
      (PowerSeries.X : ℤ⟦X⟧) ^ 8 +
        (PowerSeries.X : ℤ⟦X⟧) ^ 9 * (4 + PowerSeries.X) := by
    dsimp only [F]
    rw [companionNumerator_three, show (4 : ℤ[X]) = 1 + 1 + 1 + 1 by norm_num]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_one,
      Polynomial.coe_X]
    ring
  rw [hexp] at hzero
  have hc8 := congrArg (PowerSeries.coeff 8) hzero
  rw [map_add, PowerSeries.coeff_X_pow, ite_eq_left rfl, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by decide), map_zero] at hc8
  norm_num at hc8

end CompanionDiscrepancies
end Papers.arxiv_2105_08385
end
