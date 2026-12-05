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

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.PlanePartition.BipartiteMajor
public import PaperLib.Combinatorics.PlanePartition.Trace
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Cayley Denominators, Partition Products, and Euler's Bivariate $q$-Series Identities

This module formalizes Section 1 and Euler's dual bivariate $q$-series identity from Section 4 of
Peter Lindqvist, *"Two Formulas for Plane Partitions"*, `arXiv:2105.08385v1`
(`main.tex`), inside `namespace Papers.arxiv_2105_08385`:

1. **Cayley polynomial and power-series factors**:
   Cayley's factor $((m)) = 1 - X^m$ (`cayleyPoly`, `cayleySeriesFactor`), cumulative products
   $((1))\cdots((m))$ (`cayleyPolyProd`, `cayleySeriesProd`), formal inverses
   (`invCayleySeriesProd`), interval products (`cayleyIntervalProd`), the denominator-clearing
   Gaussian $q$-binomial identity `cayleyPolyProd_sq_mul_cayleyPoly`, and
   $\lim_{x \to 1} \binom{n}{k}_x = \binom{n}{k}$ (`tendsto_eval_polyQBinom_one`).
2. **Univariate partition and plane-partition generating products**:
   Euler's partition product
   $\prod_{m=1}^{\infty} (1 - X^m)^{-1} = 1 + \sum_{n=1}^{\infty} p(n) X^n$
   (`hasProd_invOfUnit_partitionSeries`, `tprod_invOfUnit_eq_one_add_tsum_partition`), the
   $p(5) = 7$ benchmark (`Nat.Partition.card_partition_five`, `image_sort_parts_five`,
   `coeff_five_partitionSeries`), and MacMahon's plane-partition product
   (`hasProd_invOfUnit_generatingSeries`, `tprod_invOfUnit_eq_one_add_tsum_planePartition`,
   `coeff_generatingSeries_initial`, `printed_macMahon_third_factor_fails_coeff_one`).
3. **Bivariate infinite-product stability and Euler's $q$-series identities**:
   Finite-cutoff stability, `HasProd`/`tprod` convergence in `PowerSeries.WithPiTopology`,
   compatibility with `PowerSeries.rescale X`, pointwise multiplication, and index shifting for
   `bivariateInfProd` in `(R⟦X⟧)⟦X⟧`, applied to Euler's reciprocal bivariate $q$-series identity
   (`bivariateInfProd_eulerInvFactor`, `hasProd_eulerInvFactor`, `eulerInvSeries_eq_one_add_tsum`)
   and additive bivariate $q$-series identity (`bivariateInfProd_eulerAddFactor`,
   `hasProd_eulerAddFactor`, `eulerAddSeries_eq_one_add_tsum`).

## Main declarations

- `Papers.arxiv_2105_08385.cayleyPoly`, `Papers.arxiv_2105_08385.cayleyPolyProd`,
  `Papers.arxiv_2105_08385.cayleyIntervalProd`,
  `Papers.arxiv_2105_08385.polyQBinom_mul_cayleyPolyProd`,
  `Papers.arxiv_2105_08385.cayleyPolyProd_sq_mul_cayleyPoly`,
  `Papers.arxiv_2105_08385.coeff_polyQBinom_nonneg`,
  `Papers.arxiv_2105_08385.pos_coeff_polyQBinom_of_le`,
  `Papers.arxiv_2105_08385.tendsto_eval_polyQBinom_one`,
  `Papers.arxiv_2105_08385.not_dvd_printed_gaussian_num_three_two`.
- `Papers.arxiv_2105_08385.cayleySeriesFactor`, `Papers.arxiv_2105_08385.cayleySeriesProd`,
  `Papers.arxiv_2105_08385.invCayleySeriesProd`,
  `Papers.arxiv_2105_08385.cayleySeriesFactor_succ_mul_invCayleySeriesProd_succ`.
- `Papers.arxiv_2105_08385.hasProd_invOfUnit_partitionSeries`,
  `Papers.arxiv_2105_08385.tprod_invOfUnit_eq_one_add_tsum_partition`,
  `Papers.arxiv_2105_08385.card_partition_five`,
  `Papers.arxiv_2105_08385.image_sort_parts_five`,
  `Papers.arxiv_2105_08385.coeff_five_partitionSeries`.
- `Papers.arxiv_2105_08385.hasProd_invOfUnit_generatingSeries`,
  `Papers.arxiv_2105_08385.tprod_invOfUnit_eq_one_add_tsum_planePartition`,
  `Papers.arxiv_2105_08385.coeff_generatingSeries_initial`,
  `Papers.arxiv_2105_08385.printed_macMahon_third_factor_fails_coeff_one`.
- `Papers.arxiv_2105_08385.bivariateInfProd`,
  `Papers.arxiv_2105_08385.coeff_coeff_prod_eq_of_subset`,
  `Papers.arxiv_2105_08385.hasProd_bivariateInfProd`,
  `Papers.arxiv_2105_08385.tprod_bivariateInfProd`,
  `Papers.arxiv_2105_08385.bivariateInfProd_rescale_X`,
  `Papers.arxiv_2105_08385.bivariateInfProd_mul`,
  `Papers.arxiv_2105_08385.bivariateInfProd_eq_zero_mul_succ`.
- `Papers.arxiv_2105_08385.eulerInvFactor`, `Papers.arxiv_2105_08385.eulerInvSeries`,
  `Papers.arxiv_2105_08385.one_sub_C_X_mul_X_mul_eulerInvSeries`,
  `Papers.arxiv_2105_08385.bivariateInfProd_eulerInvFactor`,
  `Papers.arxiv_2105_08385.hasProd_eulerInvFactor`,
  `Papers.arxiv_2105_08385.tprod_eulerInvFactor`,
  `Papers.arxiv_2105_08385.eulerInvSeries_eq_one_add_tsum`,
  `Papers.arxiv_2105_08385.eulerAddFactor`, `Papers.arxiv_2105_08385.eulerAddSeries`,
  `Papers.arxiv_2105_08385.eulerAddSeries_eq_one_add_C_X_mul_X_mul_rescale`,
  `Papers.arxiv_2105_08385.bivariateInfProd_eulerAddFactor`,
  `Papers.arxiv_2105_08385.hasProd_eulerAddFactor`,
  `Papers.arxiv_2105_08385.tprod_eulerAddFactor`,
  `Papers.arxiv_2105_08385.eulerAddSeries_eq_one_add_tsum`.

## Source correspondence

Source file: `main.tex` (`arXiv:2105.08385v1`):
- Section 1, Eq. (1) (`main.tex:47-50`) and $p(5) = 7$ (`main.tex:51-54`):
  `Papers.arxiv_2105_08385.hasProd_invOfUnit_partitionSeries`,
  `Papers.arxiv_2105_08385.tprod_invOfUnit_eq_one_add_tsum_partition`,
  `Papers.arxiv_2105_08385.card_partition_five`,
  `Papers.arxiv_2105_08385.image_sort_parts_five`,
  `Papers.arxiv_2105_08385.coeff_five_partitionSeries` (with imported
  `Nat.Partition.card_partition_five` and `Nat.Partition.sort_parts_five`).
- Section 1, `` (`main.tex:56-58`): `Papers.arxiv_2105_08385.eulerInvFactor`,
  `Papers.arxiv_2105_08385.eulerInvSeries`,
  `Papers.arxiv_2105_08385.one_sub_C_X_mul_X_mul_eulerInvSeries`,
  `Papers.arxiv_2105_08385.bivariateInfProd_eulerInvFactor`,
  `Papers.arxiv_2105_08385.hasProd_eulerInvFactor`,
  `Papers.arxiv_2105_08385.tprod_eulerInvFactor`,
  `Papers.arxiv_2105_08385.eulerInvSeries_eq_one_add_tsum`.
- Section 1, Eq. (3) and initial expansion (`main.tex:62-66`):
  `Papers.arxiv_2105_08385.hasProd_invOfUnit_generatingSeries`,
  `Papers.arxiv_2105_08385.tprod_invOfUnit_eq_one_add_tsum_planePartition`,
  `Papers.arxiv_2105_08385.coeff_generatingSeries_initial`,
  `Papers.arxiv_2105_08385.printed_macMahon_third_factor_fails_coeff_one`.
- Section 1, Gaussian polynomials (`main.tex:84-85`) and Cayley's notation (`main.tex:96-100`):
  `Papers.arxiv_2105_08385.cayleyPoly`, `Papers.arxiv_2105_08385.cayleyPolyProd`,
  `Papers.arxiv_2105_08385.cayleyIntervalProd`,
  `Papers.arxiv_2105_08385.polyQBinom_mul_cayleyPolyProd`,
  `Papers.arxiv_2105_08385.cayleyPolyProd_sq_mul_cayleyPoly`,
  `Papers.arxiv_2105_08385.coeff_polyQBinom_nonneg`,
  `Papers.arxiv_2105_08385.pos_coeff_polyQBinom_of_le`,
  `Papers.arxiv_2105_08385.tendsto_eval_polyQBinom_one`,
  `Papers.arxiv_2105_08385.not_dvd_printed_gaussian_num_three_two`,
  `Papers.arxiv_2105_08385.cayleySeriesFactor`, `Papers.arxiv_2105_08385.cayleySeriesProd`,
  `Papers.arxiv_2105_08385.invCayleySeriesProd`.
- Section 4, Euler's additive bivariate $q$-series identity (`main.tex:194-196`):
  `Papers.arxiv_2105_08385.eulerAddFactor`, `Papers.arxiv_2105_08385.eulerAddSeries`,
  `Papers.arxiv_2105_08385.eulerAddSeries_eq_one_add_C_X_mul_X_mul_rescale`,
  `Papers.arxiv_2105_08385.bivariateInfProd_eulerAddFactor`,
  `Papers.arxiv_2105_08385.hasProd_eulerAddFactor`,
  `Papers.arxiv_2105_08385.tprod_eulerAddFactor`,
  `Papers.arxiv_2105_08385.eulerAddSeries_eq_one_add_tsum`.

## Formalization notes

- On `main.tex:63`, the third factor of MacMahon's product is printed with exponent omission on
  $x$ as $\frac{1}{(1-x)^3}$ in place of $\frac{1}{(1-x^3)^3}$;
  `Papers.arxiv_2105_08385.printed_macMahon_third_factor_fails_coeff_one` proves that replacing
  the third factor by $(1 - X)^{-3}$ yields
  $[X^1] = 4 \ne 1 = [X^1]\,\mathrm{generatingSeries}(\mathbb{Z})$,
  and `Papers.arxiv_2105_08385.hasProd_invOfUnit_generatingSeries` uses
  `((1 - X ^ (m + 1))⁻¹) ^ (m + 1)`.
- On `main.tex:84`, the Gaussian polynomial numerator is printed with outer exponents
  $(1-x)^{n-k+1}(1-x)^{n-k+2}\cdots(1-x^n)$ on the first factors in place of inner exponents
  $(1-x^{n-k+1})(1-x^{n-k+2})\cdots(1-x^n)$;
  `Papers.arxiv_2105_08385.polyQBinom_mul_cayleyPolyProd` proves the inner-exponent product
  identity, and `Papers.arxiv_2105_08385.not_dvd_printed_gaussian_num_three_two` records
  non-divisibility of $(1 - X)^2 (1 - X^3)$ by $(1 - X)(1 - X^2)$ in $\mathbb{Z}[X]$.
-/

public section

namespace Papers.arxiv_2105_08385
open scoped Finset Polynomial PowerSeries

/-! ### Cayley polynomial factors and Gaussian $q$-binomial identities -/

section CayleyPoly
open QAnalogue
section CayleyRing
variable (R : Type*) [CommRing R]

/-- Cayley's polynomial factor $((m)) = 1 - X^m \in R[X]$. -/
noncomputable def cayleyPoly (m : ℕ) : R[X] := 1 - Polynomial.X ^ m
/-- Explicit formula for `cayleyPoly`. -/
theorem cayleyPoly_def (m : ℕ) : cayleyPoly R m = 1 - Polynomial.X ^ m := by rfl
@[simp] theorem cayleyPoly_zero : cayleyPoly R 0 = 0 := by simp [cayleyPoly_def]

/-- Cumulative product $((1))((2))\cdots((m)) = \prod_{j=1}^m (1 - X^j) \in R[X]$. -/
noncomputable def cayleyPolyProd (m : ℕ) : R[X] := ∏ j ∈ Finset.Icc 1 m, cayleyPoly R j
/-- Explicit product formula for `cayleyPolyProd`. -/
theorem cayleyPolyProd_def (m : ℕ) :
    cayleyPolyProd R m = ∏ j ∈ Finset.Icc 1 m, cayleyPoly R j := by rfl
@[simp] theorem cayleyPolyProd_zero : cayleyPolyProd R 0 = 1 := by simp [cayleyPolyProd_def]
/-- Step recurrence $((1))\cdots((m + 1)) = ((1))\cdots((m)) \cdot ((m + 1))$. -/
theorem cayleyPolyProd_succ (m : ℕ) :
    cayleyPolyProd R (m + 1) = cayleyPolyProd R m * cayleyPoly R (m + 1) := by
  rw [cayleyPolyProd_def, cayleyPolyProd_def, Finset.prod_Icc_succ_top (Nat.succ_pos m)]

/-- Half-open interval product $\prod_{j \in [a, b)} ((j)) \in R[X]$ of Cayley factors. -/
noncomputable def cayleyIntervalProd (a b : ℕ) : R[X] := ∏ j ∈ Finset.Ico a b, cayleyPoly R j
/-- Explicit product formula for `cayleyIntervalProd`. -/
theorem cayleyIntervalProd_def (a b : ℕ) :
    cayleyIntervalProd R a b = ∏ j ∈ Finset.Ico a b, cayleyPoly R j := by rfl
@[simp] theorem cayleyIntervalProd_of_ge {a b : ℕ} (h : b ≤ a) :
    cayleyIntervalProd R a b = 1 := by
  rw [cayleyIntervalProd_def, Finset.Ico_eq_empty_of_le h, Finset.prod_empty]

private lemma Icc_eq_Ico_succ (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- Splitting `cayleyPolyProd R n` at $k \le n$ into `cayleyPolyProd R k` times
`cayleyIntervalProd R (k + 1) (n + 1)`. -/
theorem cayleyPolyProd_mul_cayleyIntervalProd {k n : ℕ} (hkn : k ≤ n) :
    cayleyPolyProd R k * cayleyIntervalProd R (k + 1) (n + 1) = cayleyPolyProd R n := by
  rw [cayleyPolyProd_def, cayleyPolyProd_def, cayleyIntervalProd_def, Icc_eq_Ico_succ 1 k,
    Icc_eq_Ico_succ 1 n, Finset.prod_Ico_consecutive _ (Nat.le_add_left 1 k)
      (Nat.add_le_add_right hkn 1)]

/-- Cleared-denominator Gaussian polynomial identity in Cayley's notation: for $k \le n$,
$\binom{n}{k}_X ((1))\cdots((k)) = \prod_{j=1}^k ((n - k + j))$. -/
theorem polyQBinom_mul_cayleyPolyProd {n k : ℕ} (hk : k ≤ n) :
    polyQBinom R n k * cayleyPolyProd R k = ∏ j ∈ Finset.Icc 1 k, cayleyPoly R (n - k + j) :=
  polyQBinom_mul_prod_one_sub_X_pow R hk

private lemma prod_Icc_cayleyPoly_shift_eq_cayleyIntervalProd {n k : ℕ} (hk : k ≤ n) :
    (∏ j ∈ Finset.Icc 1 k, cayleyPoly R (n - k + j)) =
      cayleyIntervalProd R (n - k + 1) (n + 1) := by
  rw [cayleyIntervalProd_def, Icc_eq_Ico_succ 1 k]
  refine Finset.prod_bij (fun j _ ↦ n - k + j) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro _ _ _ _ h; omega
  · intro m hm; rw [Finset.mem_Ico] at hm
    exact ⟨m - (n - k), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Denominator-clearing Cayley--Gaussian identity for $1 \le k \le n$:
$(((1))\cdots((n - 1)))^2 ((n)) =
((1))\cdots((k)) \cdot (((1))\cdots((n - k)))^2 \cdot \binom{n}{k}_X \cdot
((n - k + 1))\cdots((n - 1))$. -/
theorem cayleyPolyProd_sq_mul_cayleyPoly {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    cayleyPolyProd R (n - 1) ^ 2 * cayleyPoly R n =
      cayleyPolyProd R k * cayleyPolyProd R (n - k) ^ 2 *
        (polyQBinom R n k * cayleyIntervalProd R (n - k + 1) n) := by
  rcases n with _ | m; · omega
  rw [Nat.add_sub_cancel]
  have h1 : cayleyPolyProd R (m + 1 - k) * cayleyIntervalProd R (m + 1 - k + 1) (m + 1 + 1) =
      cayleyPolyProd R m * cayleyPoly R (m + 1) := by
    rw [cayleyPolyProd_mul_cayleyIntervalProd R (Nat.sub_le (m + 1) k), cayleyPolyProd_succ]
  have h2 : cayleyPolyProd R (m + 1 - k) * cayleyIntervalProd R (m + 1 - k + 1) (m + 1) =
      cayleyPolyProd R m := cayleyPolyProd_mul_cayleyIntervalProd R (by omega)
  have h3 : polyQBinom R (m + 1) k * cayleyPolyProd R k =
      cayleyIntervalProd R (m + 1 - k + 1) (m + 1 + 1) :=
    (polyQBinom_mul_cayleyPolyProd R hkn).trans
      (prod_Icc_cayleyPoly_shift_eq_cayleyIntervalProd R hkn)
  linear_combination
    -(cayleyPolyProd R m * cayleyPoly R (m + 1)) * h2 -
      cayleyPolyProd R (m + 1 - k) * cayleyIntervalProd R (m + 1 - k + 1) (m + 1) * h1 -
      cayleyPolyProd R (m + 1 - k) ^ 2 * cayleyIntervalProd R (m + 1 - k + 1) (m + 1) * h3
end CayleyRing

/-- Every coefficient of the Gaussian polynomial $\binom{n}{k}_X \in \mathbb{Z}[X]$ is
nonnegative. -/
theorem coeff_polyQBinom_nonneg (n k d : ℕ) : 0 ≤ (polyQBinom ℤ n k).coeff d :=
  QAnalogue.coeff_polyQBinom_nonneg n k d

/-- Every coefficient of degree $d \le k (n - k)$ of the Gaussian polynomial
$\binom{n}{k}_X \in \mathbb{Z}[X]$ ($k \le n$) is strictly positive. -/
theorem pos_coeff_polyQBinom_of_le {n k d : ℕ} (hk : k ≤ n) (hd : d ≤ k * (n - k)) :
    0 < (polyQBinom ℤ n k).coeff d :=
  QAnalogue.pos_coeff_polyQBinom_of_le hk hd

/-- As $x \to 1$ in $\mathbb{R}$, $\binom{n}{k}_x \to \binom{n}{k}$. -/
theorem tendsto_eval_polyQBinom_one (n k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (polyQBinom ℝ n k).eval x) (nhds 1) (nhds (n.choose k : ℝ)) := by
  simpa only [eval_one_polyQBinom] using (polyQBinom ℝ n k).continuous.tendsto 1

/-- Counterexample at $n = 3, k = 2$ showing that $(1 - X)^2 (1 - X^3)$ is not divisible in
$\mathbb{Z}[X]$ by the Gaussian denominator $(1 - X)(1 - X^2)$. -/
theorem not_dvd_printed_gaussian_num_three_two :
    ¬ ((1 - (Polynomial.X : ℤ[X])) * (1 - Polynomial.X ^ 2) ∣
      (1 - Polynomial.X) ^ 2 * (1 - Polynomial.X ^ 3)) := by
  rintro ⟨q, hq⟩
  have heval := congrArg (Polynomial.eval (-1 : ℤ)) hq
  norm_num [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X] at heval
end CayleyPoly

/-! ### Power-series Cayley denominators and their formal inverses -/

section CayleySeries
variable (R : Type*) [CommRing R]

/-- Power-series Cayley factor $((m)) = 1 - X^m \in R\llbracket X \rrbracket$. -/
noncomputable def cayleySeriesFactor (m : ℕ) : R⟦X⟧ := 1 - (PowerSeries.X : R⟦X⟧) ^ m
/-- Explicit formula for `cayleySeriesFactor`. -/
theorem cayleySeriesFactor_def (m : ℕ) :
    cayleySeriesFactor R m = 1 - (PowerSeries.X : R⟦X⟧) ^ m := by rfl
@[simp] theorem cayleySeriesFactor_zero : cayleySeriesFactor R 0 = 0 := by
  simp [cayleySeriesFactor_def]
/-- `cayleySeriesFactor R m` is the image of `cayleyPoly R m` in $R\llbracket X \rrbracket$. -/
theorem cayleySeriesFactor_eq_toPowerSeries (m : ℕ) :
    cayleySeriesFactor R m = (cayleyPoly R m).toPowerSeries := by
  simp [cayleySeriesFactor_def, cayleyPoly_def]
@[simp] theorem constantCoeff_cayleySeriesFactor_succ (m : ℕ) :
    PowerSeries.constantCoeff (cayleySeriesFactor R (m + 1)) = 1 := by
  simp [cayleySeriesFactor_def]

/-- Cumulative power-series Cayley denominator $((1))\cdots((m)) = \prod_{j=1}^m (1 - X^j) \in
R\llbracket X \rrbracket$. -/
noncomputable def cayleySeriesProd (m : ℕ) : R⟦X⟧ :=
  ∏ j ∈ Finset.Icc 1 m, cayleySeriesFactor R j
/-- Explicit product formula for `cayleySeriesProd`. -/
theorem cayleySeriesProd_def (m : ℕ) :
    cayleySeriesProd R m = ∏ j ∈ Finset.Icc 1 m, cayleySeriesFactor R j := by rfl
@[simp] theorem cayleySeriesProd_zero : cayleySeriesProd R 0 = 1 := by simp [cayleySeriesProd_def]
/-- Step recurrence multiplying `cayleySeriesProd R m` by `cayleySeriesFactor R (m + 1)`. -/
theorem cayleySeriesProd_succ (m : ℕ) :
    cayleySeriesProd R (m + 1) = cayleySeriesProd R m * cayleySeriesFactor R (m + 1) := by
  rw [cayleySeriesProd_def, cayleySeriesProd_def, Finset.prod_Icc_succ_top (Nat.succ_pos m)]
/-- `cayleySeriesProd R m` agrees with `(cayleyPolyProd R m).toPowerSeries`. -/
theorem cayleySeriesProd_eq_toPowerSeries (m : ℕ) :
    cayleySeriesProd R m = (cayleyPolyProd R m).toPowerSeries := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cayleySeriesProd_succ, cayleyPolyProd_succ, Polynomial.coe_mul, ih,
      cayleySeriesFactor_eq_toPowerSeries]
@[simp] theorem constantCoeff_cayleySeriesProd (m : ℕ) :
    PowerSeries.constantCoeff (cayleySeriesProd R m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cayleySeriesProd_succ, map_mul, ih, constantCoeff_cayleySeriesFactor_succ, mul_one]
/-- Every cumulative Cayley product `cayleySeriesProd R m` is a unit in
$R\llbracket X \rrbracket$. -/
theorem isUnit_cayleySeriesProd (m : ℕ) : IsUnit (cayleySeriesProd R m) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [constantCoeff_cayleySeriesProd]; exact isUnit_one)

/-- Formal inverse $(((1))\cdots((m)))^{-1} \in R\llbracket X \rrbracket$ of
`cayleySeriesProd R m`. -/
noncomputable def invCayleySeriesProd (m : ℕ) : R⟦X⟧ :=
  PowerSeries.invOfUnit (cayleySeriesProd R m) 1
/-- Explicit `invOfUnit` formula for `invCayleySeriesProd`. -/
theorem invCayleySeriesProd_def (m : ℕ) :
    invCayleySeriesProd R m = PowerSeries.invOfUnit (cayleySeriesProd R m) 1 := by rfl
@[simp] theorem cayleySeriesProd_mul_invCayleySeriesProd (m : ℕ) :
    cayleySeriesProd R m * invCayleySeriesProd R m = 1 :=
  PowerSeries.mul_invOfUnit (cayleySeriesProd R m) 1 (by simp)
@[simp] theorem invCayleySeriesProd_mul_cayleySeriesProd (m : ℕ) :
    invCayleySeriesProd R m * cayleySeriesProd R m = 1 :=
  PowerSeries.invOfUnit_mul (cayleySeriesProd R m) 1 (by simp)
@[simp] theorem invCayleySeriesProd_zero : invCayleySeriesProd R 0 = 1 := by
  simpa using cayleySeriesProd_mul_invCayleySeriesProd R 0
@[simp] theorem constantCoeff_invCayleySeriesProd (m : ℕ) :
    PowerSeries.constantCoeff (invCayleySeriesProd R m) = 1 := by simp [invCayleySeriesProd_def]

/-- Multiplying `invCayleySeriesProd R (m + 1)` by $1 - X^{m + 1}$ cancels the top Cayley factor and
yields `invCayleySeriesProd R m`. -/
theorem cayleySeriesFactor_succ_mul_invCayleySeriesProd_succ (m : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) * invCayleySeriesProd R (m + 1) =
      invCayleySeriesProd R m := by
  have h1 := invCayleySeriesProd_mul_cayleySeriesProd R m
  have h2 := cayleySeriesProd_mul_invCayleySeriesProd R (m + 1)
  rw [cayleySeriesProd_succ, cayleySeriesFactor_def] at h2
  linear_combination invCayleySeriesProd R m * h2 -
    (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) * invCayleySeriesProd R (m + 1) * h1
end CayleySeries

section MonomialDecomposition
open scoped PowerSeries.WithPiTopology
private lemma hasSum_C_coeff_succ_mul_X_pow {A : Type*} [CommRing A] [TopologicalSpace A]
    (f : A⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    HasSum
      (fun n : ℕ ↦ PowerSeries.C (PowerSeries.coeff (n + 1) f) * (PowerSeries.X : A⟦X⟧) ^ (n + 1))
      (f - 1) := by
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

private lemma eq_one_add_tsum_C_coeff_succ {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] (f : A⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    f = 1 + ∑' n : ℕ,
      PowerSeries.C (PowerSeries.coeff (n + 1) f) * (PowerSeries.X : A⟦X⟧) ^ (n + 1) := by
  rw [(hasSum_C_coeff_succ_mul_X_pow f hf).tsum_eq]; ring

private lemma eq_one_add_tsum_smul_X_pow_succ {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] (f : A⟦X⟧) (hf : PowerSeries.constantCoeff f = 1) :
    f = 1 + ∑' n : ℕ, PowerSeries.coeff (n + 1) f • (PowerSeries.X : A⟦X⟧) ^ (n + 1) := by
  simpa only [PowerSeries.smul_eq_C_mul] using eq_one_add_tsum_C_coeff_succ f hf
end MonomialDecomposition

/-! ### Section 1 univariate generating formulas and benchmarks -/

section PartitionProduct
open Nat.Partition
open scoped PowerSeries.WithPiTopology

private lemma coeff_prod_invOfUnit_partitionSeries_eventually_eq (R : Type*) [CommRing R] (n : ℕ) :
    ∀ᶠ s in Filter.atTop,
      PowerSeries.coeff n
        (∏ m ∈ s, PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) =
        PowerSeries.coeff n (partitionSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hgeom (m : ℕ) :
      (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * j)) =
        PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 := by
    have h1 : (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * j)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) = 1 := by
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    have h2 := PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 (by simp)
    linear_combination PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1 * h1 -
      (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * j)) * h2
  have hp := hasProd_partitionSeries R; simp_rw [hgeom] at hp
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
  simpa using hp n

/-- **Euler's partition product (`HasProd` form)**: over any topological commutative ring $R$, the
infinite product $\prod_{m=0}^{\infty} (1 - X^{m+1})^{-1}$ converges in
`PowerSeries.WithPiTopology` to `Nat.Partition.partitionSeries R`. -/
theorem hasProd_invOfUnit_partitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1)
      (partitionSeries R) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun n ↦
    tendsto_nhds_of_eventually_eq (coeff_prod_invOfUnit_partitionSeries_eventually_eq R n)

/-- **Euler's partition generating formula (`tprod` / `tsum` form)**: over any Hausdorff topological
commutative ring $R$,
$\prod_{m=0}^{\infty} (1 - X^{m+1})^{-1} = 1 + \sum_{n=0}^{\infty} p(n + 1) X^{n + 1}$. -/
theorem tprod_invOfUnit_eq_one_add_tsum_partition (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∏' m : ℕ, PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) =
      1 + ∑' n : ℕ, (Fintype.card (Nat.Partition (n + 1)) : R) •
        (PowerSeries.X : R⟦X⟧) ^ (n + 1) := by
  rw [(hasProd_invOfUnit_partitionSeries R).tprod_eq]
  simpa only [coeff_partitionSeries] using
    eq_one_add_tsum_smul_X_pow_succ (partitionSeries R) (constantCoeff_partitionSeries R)

private def partitionOfList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n :=
  ⟨l, fun ha ↦ hl _ (Multiset.mem_coe.mp ha), (Multiset.sum_coe l).trans hs⟩
private lemma sort_coe_of_pairwise_ge {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-- There are $p(5) = 7$ integer partitions of $5$. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 :=
  Nat.Partition.card_partition_five

/-- Exhaustive enumeration of the $p(5) = 7$ integer partitions of $5$ sorted in weakly decreasing
order: $5$, $4 + 1$, $3 + 2$, $3 + 1 + 1$, $2 + 2 + 1$, $2 + 1 + 1 + 1$, and
$1 + 1 + 1 + 1 + 1$. -/
theorem image_sort_parts_five :
    (Finset.univ : Finset (Nat.Partition 5)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ sort_parts_five μ, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨partitionOfList 5 _ (by decide) rfl, sort_coe_of_pairwise_ge (by decide)⟩

/-- Over any semiring $R$, the degree-$5$ coefficient of Euler's partition generating series
`partitionSeries R` equals $p(5) = 7$. -/
theorem coeff_five_partitionSeries (R : Type*) [Semiring R] :
    PowerSeries.coeff 5 (partitionSeries R) = 7 := by
  rw [coeff_partitionSeries, card_partition_five, Nat.cast_ofNat]
end PartitionProduct

section MacMahonProduct
open PlanePartition
open scoped PowerSeries.WithPiTopology

private lemma expand_invOneSubPow_eq_invOfUnit_pow (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
        ((PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) =
      (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) ^ (m + 1) := by
  set D : R⟦X⟧ := (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) ^ (m + 1)
  have h1 : D * PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
      ((PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    rw [show D = PowerSeries.expand (m + 1) (Nat.succ_ne_zero m) ((1 - PowerSeries.X) ^ (m + 1)) by
      rw [map_pow, map_sub, map_one, PowerSeries.expand_X],
      ← map_mul, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      (PowerSeries.invOneSubPow R (m + 1)).inv_val, map_one]
  have h2 :
      (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) ^ (m + 1) * D = 1 := by
    dsimp only [D]; rw [← mul_pow, PowerSeries.invOfUnit_mul _ 1 (by simp), one_pow]
  linear_combination
    (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) ^ (m + 1) * h1 -
      PowerSeries.expand (m + 1) (Nat.succ_ne_zero m)
        ((PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) * h2

/-- **MacMahon's plane-partition product (`HasProd` form)**: over any topological commutative ring
$R$, $\prod_{m=0}^{\infty} ((1 - X^{m+1})^{-1})^{m+1}$ converges in `PowerSeries.WithPiTopology` to
`PlanePartition.generatingSeries R`. -/
theorem hasProd_invOfUnit_generatingSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦ (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) ^ (m + 1))
      (generatingSeries R) := by
  simpa only [expand_invOneSubPow_eq_invOfUnit_pow R] using hasProd_macMahon_generatingSeries R

/-- **MacMahon's plane-partition generating formula (`tprod` / `tsum` form)**: over any Hausdorff
topological commutative ring $R$,
$\prod_{m=0}^{\infty} ((1 - X^{m+1})^{-1})^{m+1} =
1 + \sum_{n=0}^{\infty} |\mathrm{PP}_{n+1}| X^{n+1}$. -/
theorem tprod_invOfUnit_eq_one_add_tsum_planePartition (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' m : ℕ, (PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) 1) ^ (m + 1)) =
      1 + ∑' n : ℕ, (Nat.card {π : PlanePartition // π.volume = n + 1} : R) •
        (PowerSeries.X : R⟦X⟧) ^ (n + 1) := by
  have hconst : PowerSeries.constantCoeff (generatingSeries R) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_generatingSeries,
      natCard_volume_zero, Nat.cast_one]
  rw [(hasProd_invOfUnit_generatingSeries R).tprod_eq]
  simpa only [coeff_generatingSeries] using
    eq_one_add_tsum_smul_X_pow_succ (generatingSeries R) hconst

/-- Initial expansion of MacMahon's plane-partition generating series up to degree $5$:
$1 + X + 3 X^2 + 6 X^3 + 13 X^4 + 24 X^5 + \cdots$. -/
theorem coeff_generatingSeries_initial :
    PowerSeries.coeff 0 (generatingSeries ℤ) = 1 ∧
      PowerSeries.coeff 1 (generatingSeries ℤ) = 1 ∧
      PowerSeries.coeff 2 (generatingSeries ℤ) = 3 ∧
      PowerSeries.coeff 3 (generatingSeries ℤ) = 6 ∧
      PowerSeries.coeff 4 (generatingSeries ℤ) = 13 ∧
      PowerSeries.coeff 5 (generatingSeries ℤ) = 24 := by
  simp [natCard_volume_zero, natCard_volume_one, natCard_volume_two, natCard_volume_three,
    natCard_volume_four, natCard_volume_five]

/-- Counterexample showing that replacing the third factor $(1 - X^3)^{-3}$ of MacMahon's product by
$(1 - X)^{-3}$ gives a degree-$1$ coefficient equal to $4$, disagreeing with
`coeff 1 (generatingSeries ℤ) = 1`. -/
theorem printed_macMahon_third_factor_fails_coeff_one :
    PowerSeries.coeff 1
        (PowerSeries.invOfUnit (1 - (PowerSeries.X : ℤ⟦X⟧)) 1 *
          (PowerSeries.invOfUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) 1) ^ 2 *
          (PowerSeries.invOfUnit (1 - (PowerSeries.X : ℤ⟦X⟧)) 1) ^ 3) ≠
      PowerSeries.coeff 1 (generatingSeries ℤ) := fun h ↦ by
  set u₁ : ℤ⟦X⟧ := PowerSeries.invOfUnit (1 - (PowerSeries.X : ℤ⟦X⟧)) 1
  set u₂ : ℤ⟦X⟧ := PowerSeries.invOfUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) 1
  set P : ℤ⟦X⟧ := u₁ * u₂ ^ 2 * u₁ ^ 3
  have hu₁ : (1 - (PowerSeries.X : ℤ⟦X⟧)) * u₁ = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hu₂ : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * u₂ = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hprod : (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ 4 *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) ^ 2 * P = 1 := by
    have hring : (1 - (PowerSeries.X : ℤ⟦X⟧)) ^ 4 *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) ^ 2 * P =
        ((1 - (PowerSeries.X : ℤ⟦X⟧)) * u₁) ^ 4 *
          ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * u₂) ^ 2 := by dsimp only [P]; ring
    rw [hring, hu₁, hu₂]; norm_num
  set Q : ℤ⟦X⟧ := 4 + 4 * PowerSeries.X - 10 * PowerSeries.X ^ 2 +
    4 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6
  have hmod : P - (PowerSeries.X * P + PowerSeries.X * P +
      PowerSeries.X * P + PowerSeries.X * P) + PowerSeries.X ^ 2 * (Q * P) = 1 := by
    dsimp only [Q]; linear_combination hprod
  have hc0 : PowerSeries.coeff 0 P = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [P, u₁, u₂]
  have hc1 := congrArg (PowerSeries.coeff 1) hmod
  rw [map_add, map_sub, map_add, map_add, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide), PowerSeries.coeff_one,
    ite_eq_right (by decide), hc0] at hc1
  have hg1 : PowerSeries.coeff 1 (generatingSeries ℤ) = 1 := coeff_generatingSeries_initial.2.1
  change PowerSeries.coeff 1 P = _ at h
  omega
end MacMahonProduct

/-! ### Reusable bivariate infinite-product infrastructure in `(R⟦X⟧)⟦X⟧` -/

section BivariateInfProd
variable {R : Type*} [CommRing R]

private lemma coeff_coeff_mul_of_X_pow_dvd (F g : (R⟦X⟧)⟦X⟧) {d i : ℕ}
    (hg0 : PowerSeries.constantCoeff g = 1)
    (hgd : ∀ j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ d ∣ PowerSeries.coeff j g) (hi : i < d) (j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (F * g)) =
      PowerSeries.coeff i (PowerSeries.coeff j F) := by
  have hmem : (j, 0) ∈ Finset.antidiagonal j := Finset.mem_antidiagonal.mpr (add_zero j)
  rw [PowerSeries.coeff_mul, map_sum, ← Finset.add_sum_erase _ _ hmem]
  have h0 : PowerSeries.coeff i (PowerSeries.coeff (j, 0).1 F * PowerSeries.coeff (j, 0).2 g) =
      PowerSeries.coeff i (PowerSeries.coeff j F) := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]
  have hrest : ∑ ab ∈ (Finset.antidiagonal j).erase (j, 0),
      PowerSeries.coeff i (PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 g) = 0 :=
    Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ by
      have hne := Finset.ne_of_mem_erase hab
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
      rcases b with _ | b
      · obtain rfl : a = j := by omega
        exact absurd rfl hne
      · exact PowerSeries.X_pow_dvd_iff.mp
          (dvd_mul_of_dvd_right (hgd (b + 1) (Nat.succ_pos b)) _) i hi
  rw [h0, hrest, add_zero]
private lemma coeff_coeff_mul_prod_of_X_pow_dvd {ι : Type*} (F : (R⟦X⟧)⟦X⟧) (f : ι → (R⟦X⟧)⟦X⟧)
    (t : Finset ι) (e : ι → ℕ) {i : ℕ} (hf0 : ∀ m ∈ t, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m ∈ t, ∀ j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ e m ∣ PowerSeries.coeff j (f m))
    (hi : ∀ m ∈ t, i < e m) (j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (F * ∏ m ∈ t, f m)) =
      PowerSeries.coeff i (PowerSeries.coeff j F) := by
  classical
  induction t using Finset.induction generalizing F with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc,
      ih (F * f a) (fun m hm ↦ hf0 m (Finset.mem_insert_of_mem hm))
        (fun m hm ↦ hfd m (Finset.mem_insert_of_mem hm))
        (fun m hm ↦ hi m (Finset.mem_insert_of_mem hm)),
      coeff_coeff_mul_of_X_pow_dvd F (f a) (hf0 a (Finset.mem_insert_self a t))
        (hfd a (Finset.mem_insert_self a t)) (hi a (Finset.mem_insert_self a t))]

/-- **Finite-cutoff coefficient stability for bivariate products**: if every factor $f(m)$ has
constant $a^0$-coefficient $1$ and every $a^j$-coefficient ($j \ge 1$) is divisible by $x^{m+1}$,
then for $i \le N$ and $\mathrm{range}(N) \subseteq s$, $[x^i a^j] \prod_{m \in s} f(m) =
[x^i a^j] \prod_{m < N} f(m)$. -/
theorem coeff_coeff_prod_eq_of_subset {f : ℕ → (R⟦X⟧)⟦X⟧}
    (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m))
    {N i : ℕ} {s : Finset ℕ} (hiN : i ≤ N) (hs : Finset.range N ⊆ s) (j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (∏ m ∈ s, f m)) =
      PowerSeries.coeff i (PowerSeries.coeff j (∏ m ∈ Finset.range N, f m)) := by
  rw [← Finset.prod_sdiff hs, mul_comm]
  refine coeff_coeff_mul_prod_of_X_pow_dvd _ f (s \ Finset.range N) (fun m ↦ m + 1)
    (fun m _ ↦ hf0 m) (fun m _ ↦ hfd m) (fun m hm ↦ ?_) j
  have hnot : m ∉ Finset.range N := (Finset.mem_sdiff.mp hm).2
  rw [Finset.mem_range] at hnot; omega

/-- Divisibility of positive-$a$-degree coefficients by $x^d$ is preserved under multiplication. -/
theorem dvd_coeff_mul_of_dvd_coeff {F G : (R⟦X⟧)⟦X⟧} {d : ℕ}
    (hF : ∀ j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ d ∣ PowerSeries.coeff j F)
    (hG : ∀ j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ d ∣ PowerSeries.coeff j G)
    {j : ℕ} (hj : 1 ≤ j) :
    (PowerSeries.X : R⟦X⟧) ^ d ∣ PowerSeries.coeff j (F * G) := by
  rw [PowerSeries.coeff_mul]; refine Finset.dvd_sum fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rcases Nat.eq_zero_or_pos ab.1 with ha0 | hapos
  · exact dvd_mul_of_dvd_right (hG ab.2 (by omega)) _
  · exact dvd_mul_of_dvd_left (hF ab.1 hapos) _

/-- Divisibility of positive-$a$-degree coefficients by $x^d$ is preserved under powers $F^k$. -/
theorem dvd_coeff_pow_of_dvd_coeff {F : (R⟦X⟧)⟦X⟧} {d : ℕ}
    (hF : ∀ j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ d ∣ PowerSeries.coeff j F)
    (k : ℕ) {j : ℕ} (hj : 1 ≤ j) : (PowerSeries.X : R⟦X⟧) ^ d ∣ PowerSeries.coeff j (F ^ k) := by
  induction k generalizing j with
  | zero => rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]; exact dvd_zero _
  | succ k ih => rw [pow_succ]; exact dvd_coeff_mul_of_dvd_coeff (fun m hm ↦ ih hm) hF hj

/-- **Algebraic bivariate infinite product** $\prod_{m=0}^{\infty} f(m) \in (R\llbracket X
\rrbracket)\llbracket X \rrbracket$, defined via $[x^i a^j] \prod_{m < i} f(m)$. -/
noncomputable def bivariateInfProd (f : ℕ → (R⟦X⟧)⟦X⟧) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
    PowerSeries.coeff i (PowerSeries.coeff j (∏ m ∈ Finset.range i, f m))
/-- Explicit finite-cutoff formula for `bivariateInfProd`. -/
theorem bivariateInfProd_def (f : ℕ → (R⟦X⟧)⟦X⟧) : bivariateInfProd f =
    PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
      PowerSeries.coeff i (PowerSeries.coeff j (∏ m ∈ Finset.range i, f m)) := by rfl
/-- Evaluating $[x^i a^j]$ on `bivariateInfProd f` agrees with any finite product over $s \supseteq
\mathrm{range}(i)$. -/
theorem coeff_coeff_bivariateInfProd_eq_prod_of_subset {f : ℕ → (R⟦X⟧)⟦X⟧}
    (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m))
    {i : ℕ} {s : Finset ℕ} (hs : Finset.range i ⊆ s) (j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (bivariateInfProd f)) =
      PowerSeries.coeff i (PowerSeries.coeff j (∏ m ∈ s, f m)) := by
  rw [bivariateInfProd_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    coeff_coeff_prod_eq_of_subset hf0 hfd le_rfl hs]
/-- If every factor $f(m)$ has constant $a^0$-coefficient $1$, so does `bivariateInfProd f`. -/
theorem constantCoeff_bivariateInfProd {f : ℕ → (R⟦X⟧)⟦X⟧}
    (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1) :
    PowerSeries.constantCoeff (bivariateInfProd f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bivariateInfProd_def, PowerSeries.coeff_mk]
  ext i; rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  simp [hf0]
/-- Rescaling the outer indeterminate $a \mapsto x a$ commutes with `bivariateInfProd`. -/
theorem bivariateInfProd_rescale_X {f : ℕ → (R⟦X⟧)⟦X⟧}
    (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m)) :
    bivariateInfProd (fun m ↦ PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (f m)) =
      PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (bivariateInfProd f) := by
  ext j i
  rw [bivariateInfProd_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← map_prod,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hji
  · exact (coeff_coeff_bivariateInfProd_eq_prod_of_subset hf0 hfd
      (Finset.range_mono (Nat.sub_le i j)) j).symm
  · rfl
/-- `bivariateInfProd` commutes with pointwise multiplication of bivariate factor families. -/
theorem bivariateInfProd_mul {f g : ℕ → (R⟦X⟧)⟦X⟧}
    (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m))
    (hg0 : ∀ m, PowerSeries.constantCoeff (g m) = 1)
    (hgd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (g m)) :
    bivariateInfProd (fun m ↦ f m * g m) = bivariateInfProd f * bivariateInfProd g := by
  ext j i
  rw [bivariateInfProd_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Finset.prod_mul_distrib, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun cd hcd ↦ ?_
  have hcd_eq := Finset.mem_antidiagonal.mp hcd
  rw [← coeff_coeff_bivariateInfProd_eq_prod_of_subset hf0 hfd (Finset.range_mono (by omega)),
    ← coeff_coeff_bivariateInfProd_eq_prod_of_subset hg0 hgd (Finset.range_mono (by omega))]
/-- Splitting off the $m = 0$ factor: `bivariateInfProd f = f 0 * bivariateInfProd (f ∘ succ)`. -/
theorem bivariateInfProd_eq_zero_mul_succ {f : ℕ → (R⟦X⟧)⟦X⟧}
    (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m)) :
    bivariateInfProd f = f 0 * bivariateInfProd (fun m ↦ f (m + 1)) := by
  have hfd_succ : ∀ m j, 1 ≤ j →
      (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f (m + 1)) := fun m j hj ↦
    (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (Nat.le_succ (m + 1))).trans (hfd (m + 1) j hj)
  ext j i
  rw [coeff_coeff_bivariateInfProd_eq_prod_of_subset hf0 hfd
      (Finset.range_mono (Nat.le_succ i)) j, Finset.prod_range_succ', mul_comm _ (f 0),
    PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun cd hcd ↦ ?_
  have hcd_eq := Finset.mem_antidiagonal.mp hcd
  rw [← coeff_coeff_bivariateInfProd_eq_prod_of_subset (fun m ↦ hf0 (m + 1)) hfd_succ
    (Finset.range_mono (by omega))]
private lemma eq_of_constantCoeff_eq_and_one_sub_X_pow_mul_coeff_succ {F G : (R⟦X⟧)⟦X⟧}
    (c : ℕ → R⟦X⟧) (hF0 : PowerSeries.constantCoeff F = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : ∀ n, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff (n + 1) F =
      c n * PowerSeries.coeff n F)
    (hG : ∀ n, (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff (n + 1) G =
      c n * PowerSeries.coeff n G) : F = G := PowerSeries.ext fun n ↦ by
  induction n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, hG0]
  | succ n ih =>
    have hmul : (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff (n + 1) F =
        (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff (n + 1) G := by
      rw [hF n, hG n, ih]
    have hu := PowerSeries.invOfUnit_mul (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) 1 (by simp)
    linear_combination PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) 1 * hmul +
      (PowerSeries.coeff (n + 1) G - PowerSeries.coeff (n + 1) F) * hu
end BivariateInfProd

section BivariateInfProdTopology
open scoped PowerSeries.WithPiTopology
/-- **Topological convergence of `bivariateInfProd` (`HasProd` form)**: over any topological
commutative ring $R$, if every factor $f(m)$ has constant $a^0$-coefficient $1$ and $x^{m+1}$
divides $[a^j] f(m)$ for all $j \ge 1$, then $f$ converges as an infinite product to
`bivariateInfProd f` in `PowerSeries.WithPiTopology` on $(R\llbracket X \rrbracket)\llbracket X
\rrbracket$. -/
theorem hasProd_bivariateInfProd {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → (R⟦X⟧)⟦X⟧} (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m)) :
    HasProd f (bivariateInfProd f) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro j; rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro i
  refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨Finset.range i, fun s hs ↦ ?_⟩)
  exact (coeff_coeff_bivariateInfProd_eq_prod_of_subset hf0 hfd hs j).symm
/-- **`tprod` evaluation of `bivariateInfProd`**: over any Hausdorff topological commutative ring
$R$, if every factor $f(m)$ has constant $a^0$-coefficient $1$ and $x^{m+1}$ divides $[a^j] f(m)$
for all $j \ge 1$, then $\prod'_{m : \mathbb{N}} f(m) = \mathrm{bivariateInfProd}(f)$. -/
theorem tprod_bivariateInfProd {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ℕ → (R⟦X⟧)⟦X⟧} (hf0 : ∀ m, PowerSeries.constantCoeff (f m) = 1)
    (hfd : ∀ m j, 1 ≤ j → (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (f m)) :
    (∏' m : ℕ, f m) = bivariateInfProd f := (hasProd_bivariateInfProd hf0 hfd).tprod_eq
end BivariateInfProdTopology

/-! ### Euler's reciprocal and additive bivariate $q$-series identities -/

section RescaleHelpers
private lemma rescale_C_apply {A : Type*} [CommSemiring A] (a c : A) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c :=
  PowerSeries.ext fun n ↦ by rcases n with _ | n <;> simp
private lemma rescale_X_apply {A : Type*} [CommSemiring A] (a : A) :
    PowerSeries.rescale a (PowerSeries.X : A⟦X⟧) = PowerSeries.C a * PowerSeries.X :=
  PowerSeries.ext fun n ↦ by rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]
@[simp] private lemma constantCoeff_rescale {A : Type*} [CommSemiring A] (a : A) (f : A⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
private lemma coeff_invOfUnit_one_sub_C_mul_X {A : Type*} [CommRing A] (r : A) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X) 1) =
      r ^ j := by
  let g : A⟦X⟧ := PowerSeries.mk fun n ↦ r ^ n
  have hg : (1 - PowerSeries.C r * PowerSeries.X) * g = 1 := PowerSeries.ext fun n ↦ by
    rcases n with _ | n
    · simp [g]
    · rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ',
        sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
  have hu := PowerSeries.invOfUnit_mul (1 - PowerSeries.C r * PowerSeries.X) 1 (by simp)
  have heq : PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X) 1 = g := by
    linear_combination -PowerSeries.invOfUnit (1 - PowerSeries.C r * PowerSeries.X) 1 * hg + g * hu
  rw [heq, PowerSeries.coeff_mk]
end RescaleHelpers

section EulerReciprocal
variable (R : Type*) [CommRing R]
/-- The $m$-th factor $(1 - a x^{m+1})^{-1} \in (R\llbracket X \rrbracket)\llbracket X \rrbracket$
of Euler's reciprocal bivariate infinite product. -/
noncomputable def eulerInvFactor (m : ℕ) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.invOfUnit (1 - PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ (m + 1)) * PowerSeries.X) 1
/-- Explicit `invOfUnit` formula for `eulerInvFactor`. -/
theorem eulerInvFactor_def (m : ℕ) : eulerInvFactor R m =
    PowerSeries.invOfUnit
      (1 - PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ (m + 1)) * PowerSeries.X) 1 := by rfl
@[simp] theorem constantCoeff_eulerInvFactor (m : ℕ) :
    PowerSeries.constantCoeff (eulerInvFactor R m) = 1 := by simp [eulerInvFactor_def]
@[simp] theorem coeff_eulerInvFactor (m j : ℕ) :
    PowerSeries.coeff j (eulerInvFactor R m) = (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * j) := by
  rw [eulerInvFactor_def, coeff_invOfUnit_one_sub_C_mul_X, ← pow_mul]
/-- Every positive-$a$-degree coefficient of `eulerInvFactor R m` is divisible by $x^{m+1}$. -/
theorem dvd_coeff_eulerInvFactor (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (eulerInvFactor R m) := by
  rw [coeff_eulerInvFactor]; exact pow_dvd_pow _ (Nat.le_mul_of_pos_right (m + 1) hj)
/-- Rescaling $a \mapsto x a$ shifts `eulerInvFactor R m` to `eulerInvFactor R (m + 1)`. -/
theorem rescale_X_eulerInvFactor (m : ℕ) :
    PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (eulerInvFactor R m) = eulerInvFactor R (m + 1) :=
  PowerSeries.ext fun j ↦ by
    rw [PowerSeries.coeff_rescale, coeff_eulerInvFactor, coeff_eulerInvFactor, ← pow_add]
    congr 1; ring
/-- **Euler's reciprocal bivariate series**
$1 + \sum_{n=1}^{\infty} \frac{x^n}{((1))\cdots((n))} a^n \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
noncomputable def eulerInvSeries : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.X : R⟦X⟧) ^ n * invCayleySeriesProd R n
/-- Explicit power-series formula for `eulerInvSeries`. -/
theorem eulerInvSeries_def : eulerInvSeries R =
    PowerSeries.mk fun n ↦ (PowerSeries.X : R⟦X⟧) ^ n * invCayleySeriesProd R n := by rfl
@[simp] theorem coeff_eulerInvSeries (n : ℕ) : PowerSeries.coeff n (eulerInvSeries R) =
    (PowerSeries.X : R⟦X⟧) ^ n * invCayleySeriesProd R n := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_eulerInvSeries :
    PowerSeries.constantCoeff (eulerInvSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerInvSeries, pow_zero,
    invCayleySeriesProd_zero, mul_one]
/-- **Euler shift equation for `eulerInvSeries`**: $(1 - a x) E(x, a) = E(x, x a)$. -/
theorem one_sub_C_X_mul_X_mul_eulerInvSeries :
    (1 - PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) * eulerInvSeries R =
      PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (eulerInvSeries R) :=
  PowerSeries.ext fun n ↦ by
    rcases n with _ | n
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, coeff_eulerInvSeries,
        coeff_eulerInvSeries, ← cayleySeriesFactor_succ_mul_invCayleySeriesProd_succ R n,
        pow_succ']; ring
/-- **Euler's reciprocal bivariate $q$-series identity (algebraic `bivariateInfProd` form)**: over
any commutative ring $R$, $\prod_{m=0}^{\infty} (1 - a x^{m+1})^{-1} =
1 + \sum_{n=1}^{\infty} \frac{x^n}{((1))\cdots((n))} a^n$. -/
theorem bivariateInfProd_eulerInvFactor :
    bivariateInfProd (eulerInvFactor R) = eulerInvSeries R := by
  have hf0 := constantCoeff_eulerInvFactor R
  have hfd := fun m (j : ℕ) (hj : 1 ≤ j) ↦ dvd_coeff_eulerInvFactor R m hj
  have hshift : (1 - PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) *
      bivariateInfProd (eulerInvFactor R) =
      PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (bivariateInfProd (eulerInvFactor R)) := by
    have hsplit := bivariateInfProd_eq_zero_mul_succ hf0 hfd
    simp_rw [← rescale_X_eulerInvFactor R] at hsplit
    rw [bivariateInfProd_rescale_X hf0 hfd] at hsplit; conv_lhs => rw [hsplit]
    rw [← mul_assoc, eulerInvFactor_def, pow_one, PowerSeries.mul_invOfUnit _ 1 (by simp), one_mul]
  have hstep (H : (R⟦X⟧)⟦X⟧) (hH : (1 - PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) * H =
      PowerSeries.rescale (PowerSeries.X : R⟦X⟧) H) (n : ℕ) :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff (n + 1) H =
        PowerSeries.X * PowerSeries.coeff n H := by
    have hc := congrArg (PowerSeries.coeff (n + 1)) hH
    rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale] at hc; linear_combination hc
  exact eq_of_constantCoeff_eq_and_one_sub_X_pow_mul_coeff_succ (fun _ ↦ PowerSeries.X)
    (constantCoeff_bivariateInfProd hf0) (constantCoeff_eulerInvSeries R)
    (hstep _ hshift) (hstep _ (one_sub_C_X_mul_X_mul_eulerInvSeries R))
end EulerReciprocal

section EulerReciprocalTopology
open scoped PowerSeries.WithPiTopology
variable (R : Type*) [CommRing R] [TopologicalSpace R]
/-- **Euler's reciprocal bivariate $q$-series identity (`HasProd` form)**: over any topological
commutative ring $R$, the infinite product $\prod_{m=0}^{\infty} (1 - a x^{m+1})^{-1}$ converges in
`PowerSeries.WithPiTopology` to `eulerInvSeries R`. -/
theorem hasProd_eulerInvFactor : HasProd (eulerInvFactor R) (eulerInvSeries R) := by
  rw [← bivariateInfProd_eulerInvFactor R]
  exact hasProd_bivariateInfProd (constantCoeff_eulerInvFactor R)
    (fun m _ hj ↦ dvd_coeff_eulerInvFactor R m hj)
/-- **Euler's reciprocal bivariate $q$-series identity (`tprod` form)**: over any Hausdorff
topological commutative ring $R$,
$\prod'_{m : \mathbb{N}} \mathrm{eulerInvFactor}(R, m) = \mathrm{eulerInvSeries}(R)$. -/
theorem tprod_eulerInvFactor [T2Space R] :
    (∏' m : ℕ, eulerInvFactor R m) = eulerInvSeries R := (hasProd_eulerInvFactor R).tprod_eq
/-- **Euler's reciprocal bivariate $q$-series identity (`1 + tsum` form)**: over any Hausdorff
topological commutative ring $R$,
$\prod_{m=0}^{\infty} (1 - a x^{m+1})^{-1} =
1 + \sum_{n=0}^{\infty} \frac{x^{n+1}}{((1))\cdots((n+1))} a^{n+1}$. -/
theorem eulerInvSeries_eq_one_add_tsum [T2Space R] :
    (∏' m : ℕ, eulerInvFactor R m) = 1 + ∑' n : ℕ,
      PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ (n + 1) * invCayleySeriesProd R (n + 1)) *
        (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1) := by
  rw [tprod_eulerInvFactor R]
  simpa only [coeff_eulerInvSeries] using
    eq_one_add_tsum_C_coeff_succ (eulerInvSeries R) (constantCoeff_eulerInvSeries R)
end EulerReciprocalTopology

section EulerAdditive
variable (R : Type*) [CommRing R]
/-- The $m$-th factor $1 + a x^{m+1} \in (R\llbracket X \rrbracket)\llbracket X \rrbracket$ of
Euler's additive bivariate infinite product. -/
noncomputable def eulerAddFactor (m : ℕ) : (R⟦X⟧)⟦X⟧ :=
  1 + PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ (m + 1)) * PowerSeries.X
/-- Explicit formula for `eulerAddFactor`. -/
theorem eulerAddFactor_def (m : ℕ) : eulerAddFactor R m =
    1 + PowerSeries.C ((PowerSeries.X : R⟦X⟧) ^ (m + 1)) * PowerSeries.X := by rfl
@[simp] theorem constantCoeff_eulerAddFactor (m : ℕ) :
    PowerSeries.constantCoeff (eulerAddFactor R m) = 1 := by simp [eulerAddFactor_def]
/-- Every positive-$a$-degree coefficient of `eulerAddFactor R m` is divisible by $x^{m+1}$. -/
theorem dvd_coeff_eulerAddFactor (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (PowerSeries.X : R⟦X⟧) ^ (m + 1) ∣ PowerSeries.coeff j (eulerAddFactor R m) := by
  rw [eulerAddFactor_def, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; split_ifs <;> simp
/-- Rescaling $a \mapsto x a$ shifts `eulerAddFactor R m` to `eulerAddFactor R (m + 1)`. -/
theorem rescale_X_eulerAddFactor (m : ℕ) :
    PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (eulerAddFactor R m) = eulerAddFactor R (m + 1) := by
  rw [eulerAddFactor_def, eulerAddFactor_def, map_add, map_one, map_mul, rescale_C_apply,
    rescale_X_apply, ← mul_assoc, ← map_mul, ← pow_succ]

/-- **Euler's additive bivariate series**
$1 + \sum_{n=1}^{\infty} \frac{x^{n(n+1)/2}}{((1))\cdots((n))} a^n \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
noncomputable def eulerAddSeries : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.X : R⟦X⟧) ^ (n * (n + 1) / 2) * invCayleySeriesProd R n
/-- Explicit power-series formula for `eulerAddSeries`. -/
theorem eulerAddSeries_def : eulerAddSeries R = PowerSeries.mk fun n ↦
    (PowerSeries.X : R⟦X⟧) ^ (n * (n + 1) / 2) * invCayleySeriesProd R n := by rfl
@[simp] theorem coeff_eulerAddSeries (n : ℕ) : PowerSeries.coeff n (eulerAddSeries R) =
    (PowerSeries.X : R⟦X⟧) ^ (n * (n + 1) / 2) * invCayleySeriesProd R n := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_eulerAddSeries :
    PowerSeries.constantCoeff (eulerAddSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerAddSeries, Nat.zero_mul,
    Nat.zero_div, pow_zero, invCayleySeriesProd_zero, mul_one]
private lemma succ_mul_succ_div_two (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
/-- **Euler shift equation for `eulerAddSeries`**: $A(x, a) = (1 + a x) A(x, x a)$. -/
theorem eulerAddSeries_eq_one_add_C_X_mul_X_mul_rescale :
    eulerAddSeries R = (1 + PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) *
      PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (eulerAddSeries R) :=
  PowerSeries.ext fun n ↦ by
    rcases n with _ | n
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · rw [add_mul, map_add, one_mul, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
        coeff_eulerAddSeries, coeff_eulerAddSeries, succ_mul_succ_div_two, pow_add,
        ← cayleySeriesFactor_succ_mul_invCayleySeriesProd_succ R n, pow_succ']; ring
/-- **Euler's additive bivariate $q$-series identity (algebraic `bivariateInfProd` form)**: over
any commutative ring $R$, $\prod_{m=0}^{\infty} (1 + a x^{m+1}) =
1 + \sum_{n=1}^{\infty} \frac{x^{n(n+1)/2}}{((1))\cdots((n))} a^n$. -/
theorem bivariateInfProd_eulerAddFactor :
    bivariateInfProd (eulerAddFactor R) = eulerAddSeries R := by
  have hf0 := constantCoeff_eulerAddFactor R
  have hfd := fun m (j : ℕ) (hj : 1 ≤ j) ↦ dvd_coeff_eulerAddFactor R m hj
  have hshift : bivariateInfProd (eulerAddFactor R) =
      (1 + PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) *
        PowerSeries.rescale (PowerSeries.X : R⟦X⟧) (bivariateInfProd (eulerAddFactor R)) := by
    have hsplit := bivariateInfProd_eq_zero_mul_succ hf0 hfd
    simp_rw [← rescale_X_eulerAddFactor R] at hsplit
    rw [bivariateInfProd_rescale_X hf0 hfd, eulerAddFactor_def, pow_one] at hsplit; exact hsplit
  have hstep (H : (R⟦X⟧)⟦X⟧) (hH : H = (1 + PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) *
      PowerSeries.rescale (PowerSeries.X : R⟦X⟧) H) (n : ℕ) :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff (n + 1) H =
        (PowerSeries.X : R⟦X⟧) ^ (n + 1) * PowerSeries.coeff n H := by
    have hc := congrArg (PowerSeries.coeff (n + 1)) hH
    rw [add_mul, map_add, one_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      ← mul_assoc, ← pow_succ'] at hc; linear_combination hc
  exact eq_of_constantCoeff_eq_and_one_sub_X_pow_mul_coeff_succ
    (fun n ↦ (PowerSeries.X : R⟦X⟧) ^ (n + 1))
    (constantCoeff_bivariateInfProd hf0) (constantCoeff_eulerAddSeries R)
    (hstep _ hshift) (hstep _ (eulerAddSeries_eq_one_add_C_X_mul_X_mul_rescale R))
end EulerAdditive

section EulerAdditiveTopology
open scoped PowerSeries.WithPiTopology
variable (R : Type*) [CommRing R] [TopologicalSpace R]
/-- **Euler's additive bivariate $q$-series identity (`HasProd` form)**: over any topological
commutative ring $R$, the infinite product $\prod_{m=0}^{\infty} (1 + a x^{m+1})$ converges in
`PowerSeries.WithPiTopology` to `eulerAddSeries R`. -/
theorem hasProd_eulerAddFactor : HasProd (eulerAddFactor R) (eulerAddSeries R) := by
  rw [← bivariateInfProd_eulerAddFactor R]
  exact hasProd_bivariateInfProd (constantCoeff_eulerAddFactor R)
    (fun m _ hj ↦ dvd_coeff_eulerAddFactor R m hj)
/-- **Euler's additive bivariate $q$-series identity (`tprod` form)**: over any Hausdorff
topological commutative ring $R$,
$\prod'_{m : \mathbb{N}} \mathrm{eulerAddFactor}(R, m) = \mathrm{eulerAddSeries}(R)$. -/
theorem tprod_eulerAddFactor [T2Space R] :
    (∏' m : ℕ, eulerAddFactor R m) = eulerAddSeries R := (hasProd_eulerAddFactor R).tprod_eq
/-- **Euler's additive bivariate $q$-series identity (`1 + tsum` form)**: over any Hausdorff
topological commutative ring $R$,
$\prod_{m=0}^{\infty} (1 + a x^{m+1}) =
1 + \sum_{n=0}^{\infty} \frac{x^{(n+1)(n+2)/2}}{((1))\cdots((n+1))} a^{n+1}$. -/
theorem eulerAddSeries_eq_one_add_tsum [T2Space R] :
    (∏' m : ℕ, eulerAddFactor R m) = 1 + ∑' n : ℕ, PowerSeries.C
      ((PowerSeries.X : R⟦X⟧) ^ ((n + 1) * (n + 2) / 2) * invCayleySeriesProd R (n + 1)) *
      (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (n + 1) := by
  rw [tprod_eulerAddFactor R]
  simpa only [coeff_eulerAddSeries] using
    eq_one_add_tsum_C_coeff_succ (eulerAddSeries R) (constantCoeff_eulerAddSeries R)
end EulerAdditiveTopology
end Papers.arxiv_2105_08385
end
