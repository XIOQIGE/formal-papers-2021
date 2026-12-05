module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Wang, "Some estimates of the
   generalized beukers integral with techniques of partial fraction decomposition",
   arXiv:2101.11396, https://arxiv.org/abs/2101.11396. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2101_11396.IntegralSeries
public import Papers.arxiv_2101_11396.PartialFractions

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Real.Irrational

/-!
# General $n$-Variable Generalized Beukers Integral Representation and Denominator Bounds

This module formalizes Section 3 and the Section 4 polynomial-combination corollary of Xiaowei
Wang, *Some Estimates of the Generalized Beukers Integral with Techniques of Partial Fraction
Decomposition* (`arXiv:2101.11396v1`), proved under standard Lean axioms:

1. **Sorted multiset pole-multiplicity representation**: `sortedPoleCount`, `sortedPoles`, and
   `sortedMults` grouping an arbitrary exponent tuple $a : \mathrm{Fin}\,n \to \mathbb{N}$ into
   strictly increasing poles $c_1 < \dots < c_r$ with positive multiplicities
   $b_1 + \dots + b_r = n$.
2. **Theorem 2 (`\label{Beu2}`)**: explicit evaluation of $I_m(a_1, \dots, a_n)$ for all
   $n \ge 2$ and $m \in \mathbb{N}$ in the single-pole case $r = 1$
   (`genBeukersIntegral_eq_of_one`), the multi-pole case $r \ge 2$
   (`genBeukersIntegral_eq_of_two_le`), and the combined theorem (`genBeukersIntegral_eq`).
3. **Example 3**: all four $n = 3$ specializations (`genBeukersIntegral3_all_eq`,
   `genBeukersIntegral3_strictMono`, `genBeukersIntegral3_two_one`,
   `genBeukersIntegral3_one_two`).
4. **Theorem 5 (counterexample and sharp joint-coprimality representation)**:
   `theorem5_individual_gcd_counterexample` refuting individual coprimality $(p_i, q) = 1$ at
   $n = 2, m = 0, a = (2, 2)$ using the irrationality of $\pi^2$, and
   `genBeukersIntegral_rational_zeta_representation` establishing the jointly coprime
   representation $I_m(a_1, \dots, a_n) = (p_0 + \sum_{k=0}^{b_+ - 2} p_k \zeta(m + 2 + k)) / q$
   together with the sharp denominator divisibility bounds for $r = 1$ and $r > 1$.
5. **Section 4 polynomial combination corollary**: `integral_log_cube_poly_pair`, expressing
   $-\int_{(0,1)^2} \frac{\log^3(x y)\, P(x) Q(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y$ for any
   $P, Q \in \mathbb{Z}[X]$ as $\alpha \zeta(5) + \beta$ with $\alpha, \beta \in \mathbb{Q}$.

## Main declarations

* `Papers.«arxiv-2101.11396».sortedPoleCount`,
  `Papers.«arxiv-2101.11396».sortedPoles`,
  `Papers.«arxiv-2101.11396».sortedMults`,
  `Papers.«arxiv-2101.11396».strictMono_sortedPoles`,
  `Papers.«arxiv-2101.11396».one_le_sortedMults`,
  `Papers.«arxiv-2101.11396».sum_sortedMults_eq`,
  `Papers.«arxiv-2101.11396».one_le_sortedPoleCount`,
  `Papers.«arxiv-2101.11396».sortedPoleCount_le`,
  `Papers.«arxiv-2101.11396».sortedPoleCount_eq_one_iff`,
  `Papers.«arxiv-2101.11396».prod_inv_add_eq_sortedPoles`.
* `Papers.«arxiv-2101.11396».genBeukersIntegral_eq_of_one`,
  `Papers.«arxiv-2101.11396».genBeukersIntegral_eq_of_two_le`,
  `Papers.«arxiv-2101.11396».genBeukersIntegral_eq`.
* `Papers.«arxiv-2101.11396».genBeukersIntegral3_all_eq`,
  `Papers.«arxiv-2101.11396».genBeukersIntegral3_strictMono`,
  `Papers.«arxiv-2101.11396».genBeukersIntegral3_two_one`,
  `Papers.«arxiv-2101.11396».genBeukersIntegral3_one_two`.
* `Papers.«arxiv-2101.11396».theorem5_individual_gcd_counterexample`,
  `Papers.«arxiv-2101.11396».genBeukersIntegral_rational_zeta_representation`.
* `Papers.«arxiv-2101.11396».integral_log_cube_poly_pair`.

## Source correspondence

* `Generalized_Beukers_Integral.tex`, Section 3 (lines 286–664)
  and Section 4 (lines 675–680):
  - Multiset notation (line 287): `sortedPoleCount`, `sortedPoles`, `sortedMults` and lemmas.
  - Theorem 2 (`\label{Beu2}`, lines 289–411): `genBeukersIntegral_eq_of_one`,
    `genBeukersIntegral_eq_of_two_le`, `genBeukersIntegral_eq`.
  - Example 3 (lines 415–447): `genBeukersIntegral3_all_eq`, `genBeukersIntegral3_strictMono`,
    `genBeukersIntegral3_two_one`, `genBeukersIntegral3_one_two`.
  - Theorem 5 (lines 490–664): `theorem5_individual_gcd_counterexample`,
    `genBeukersIntegral_rational_zeta_representation`.
  - Section 4 polynomial combination (lines 675–679): `integral_log_cube_poly_pair`.

## Formalization notes

* In Theorem 5 of `arXiv:2101.11396v1` (lines 493–495), the rational-zeta expansion is written
  with upper zeta index $m + b_+$ paired with coefficient $p_n$ (a typographical slip for
  $p_{b_+}$) and individual coprimality $(p_i, q) = 1$ for all $i$. Individual coprimality fails
  even for $n = 2, m = 0, a = (2, 2)$, where $I_0(2, 2) = -5/4 + \pi^2/6 = (-5 + 4\zeta(2))/4$
  has $\gcd(-5, 4, 4) = 1$ while $\gcd(4, 4) = 4 \ne 1$, and by irrationality of $\pi^2$ no
  representation with $\gcd(p_1, q) = \gcd(p_2, q) = 1$ exists
  (`theorem5_individual_gcd_counterexample`). The sharp statement holds under joint coprimality
  $\gcd(p_0, p_1, \dots, p_{b_+ - 1}, q) = 1$ (`genBeukersIntegral_rational_zeta_representation`).
-/

@[expose] public section

namespace Papers.arxiv_2101_11396

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff Nat Topology

/-! ### 1. Sorted Multiset Pole-Multiplicity Representation -/

/-- Number of distinct exponent values $r$ in the tuple $a : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def sortedPoleCount {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  (Finset.univ.image a).card

/-- Definitional unfolding of `sortedPoleCount`. -/
theorem sortedPoleCount_def {n : ℕ} (a : Fin n → ℕ) :
    sortedPoleCount a = (Finset.univ.image a).card := rfl

/-- Strictly increasing enumeration $c_1 < \dots < c_r$ of the distinct values of $a$. -/
def sortedPoles {n : ℕ} (a : Fin n → ℕ) : Fin (sortedPoleCount a) → ℕ :=
  fun i ↦ (Finset.univ.image a).orderEmbOfFin rfl i

/-- Definitional unfolding of `sortedPoles`. -/
theorem sortedPoles_def {n : ℕ} (a : Fin n → ℕ) (i : Fin (sortedPoleCount a)) :
    sortedPoles a i = (Finset.univ.image a).orderEmbOfFin rfl i := rfl

/-- Multiplicity $b_i = \#\{k \in \mathrm{Fin}\,n : a_k = c_i\}$ of the $i$-th sorted pole. -/
def sortedMults {n : ℕ} (a : Fin n → ℕ) : Fin (sortedPoleCount a) → ℕ :=
  fun i ↦ (Finset.univ.filter fun k : Fin n ↦ a k = sortedPoles a i).card

/-- Definitional unfolding of `sortedMults`. -/
theorem sortedMults_def {n : ℕ} (a : Fin n → ℕ) (i : Fin (sortedPoleCount a)) :
    sortedMults a i = (Finset.univ.filter fun k : Fin n ↦ a k = sortedPoles a i).card := rfl

/-- The sorted poles $c_1 < \dots < c_r$ are strictly increasing. -/
theorem strictMono_sortedPoles {n : ℕ} (a : Fin n → ℕ) : StrictMono (sortedPoles a) :=
  ((Finset.univ.image a).orderEmbOfFin rfl).strictMono

private lemma sortedPoles_mem_image {n : ℕ} (a : Fin n → ℕ) (i : Fin (sortedPoleCount a)) :
    sortedPoles a i ∈ Finset.univ.image a :=
  (Finset.univ.image a).orderEmbOfFin_mem rfl i

/-- Every distinct pole $c_i$ occurs with positive multiplicity $b_i \ge 1$. -/
theorem one_le_sortedMults {n : ℕ} (a : Fin n → ℕ) (i : Fin (sortedPoleCount a)) :
    1 ≤ sortedMults a i := by
  rw [sortedMults_def, Finset.one_le_card]
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (sortedPoles_mem_image a i)
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩

/-- The multiplicities of all distinct poles sum to the ambient dimension $n$. -/
theorem sum_sortedMults_eq {n : ℕ} (a : Fin n → ℕ) :
    ∑ i : Fin (sortedPoleCount a), sortedMults a i = n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ.image a) (f := a) fun k _ ↦ Finset.mem_image_of_mem a (Finset.mem_univ k)
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  conv_rhs => rw [hfib]
  refine Finset.sum_bij (fun i _ ↦ sortedPoles a i) (fun i _ ↦ sortedPoles_mem_image a i)
    (fun _ _ _ _ h ↦ (strictMono_sortedPoles a).injective h)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  have hc' : c ∈ (Finset.univ.image a : Set ℕ) := hc
  rw [← (Finset.univ.image a).range_orderEmbOfFin rfl, Set.mem_range] at hc'
  rcases hc' with ⟨i, rfl⟩
  exact ⟨i, Finset.mem_univ i, rfl⟩

/-- For $n \ge 1$, there is at least one distinct pole ($r \ge 1$). -/
theorem one_le_sortedPoleCount {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    1 ≤ sortedPoleCount a := by
  rw [sortedPoleCount_def, Finset.one_le_card]
  exact ⟨a ⟨0, hn⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩

/-- The number of distinct poles never exceeds the number of coordinates $n$. -/
theorem sortedPoleCount_le {n : ℕ} (a : Fin n → ℕ) : sortedPoleCount a ≤ n := by
  rw [sortedPoleCount_def]
  exact Finset.card_image_le.trans (by simp)

/-- For $n \ge 1$, $r = 1$ holds if and only if all coordinates $a_k$ are equal. -/
theorem sortedPoleCount_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    sortedPoleCount a = 1 ↔ ∀ k₁ k₂ : Fin n, a k₁ = a k₂ := by
  rw [sortedPoleCount_def, Finset.card_eq_one]
  refine ⟨?_, fun h ↦ ⟨a ⟨0, hn⟩, ?_⟩⟩
  · rintro ⟨c, hc⟩ k₁ k₂
    have h1 : a k₁ ∈ ({c} : Finset ℕ) := hc ▸ Finset.mem_image_of_mem a (Finset.mem_univ k₁)
    have h2 : a k₂ ∈ ({c} : Finset ℕ) := hc ▸ Finset.mem_image_of_mem a (Finset.mem_univ k₂)
    rw [Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ h k ⟨0, hn⟩, fun hx ↦ ⟨⟨0, hn⟩, hx.symm⟩⟩

private lemma eq_sortedPoles_zero_of_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (hr : sortedPoleCount a = 1) (k : Fin n) :
    a k = sortedPoles a ⟨0, by omega⟩ := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (sortedPoles_mem_image a ⟨0, by omega⟩)
  rw [← hk₀]
  exact (sortedPoleCount_eq_one_iff hn a).mp hr k k₀

/-- Grouping the reciprocal product $\prod_{k=1}^n \frac{1}{1 + a_k + x}$ by distinct poles
$c_i$ with multiplicities $b_i$. -/
theorem prod_inv_add_eq_sortedPoles {n : ℕ} (a : Fin n → ℕ) (x : ℝ) :
    (∏ k : Fin n, (1 : ℝ) / (1 + (a k : ℝ) + x)) =
      ∏ i : Fin (sortedPoleCount a),
        (1 : ℝ) / ((sortedPoles a i : ℝ) + (1 + x)) ^ sortedMults a i := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := Finset.univ.image a)
    (fun k _ ↦ Finset.mem_image_of_mem a (Finset.mem_univ k))]
  symm
  refine Finset.prod_bij (fun i _ ↦ sortedPoles a i) (fun i _ ↦ sortedPoles_mem_image a i)
    (fun _ _ _ _ h ↦ (strictMono_sortedPoles a).injective h)
    (fun c hc ↦ ?_) (fun i _ ↦ ?_)
  · have hc' : c ∈ (Finset.univ.image a : Set ℕ) := hc
    rw [← (Finset.univ.image a).range_orderEmbOfFin rfl, Set.mem_range] at hc'
    rcases hc' with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · have hcongr :
        (∏ k ∈ Finset.univ.filter fun k : Fin n ↦ a k = sortedPoles a i,
          (1 : ℝ) / (1 + (a k : ℝ) + x)) =
        ∏ _k ∈ Finset.univ.filter fun k : Fin n ↦ a k = sortedPoles a i,
          (1 : ℝ) / ((sortedPoles a i : ℝ) + (1 + x)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
      ring_nf
    rw [hcongr, Finset.prod_const, sortedMults_def, one_div_pow]

/-! ### 2. Theorem 2: General $n$-Variable Generalized Beukers Integral Representation -/

/-- Case $r = 1$ of Theorem 2 (`\label{Beu2}`): when all exponents $a_1 = \dots = a_n = c_1$,
$I_m(a_1, \dots, a_n) = \binom{m + n - 1}{m} \zeta(n + m, c_1 + 1)$. -/
theorem genBeukersIntegral_eq_of_one {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {a : Fin n → ℕ}
    (hr : sortedPoleCount a = 1) :
    genBeukersIntegral m a =
      ((m + n - 1).choose m : ℝ) *
        realHurwitzZeta (n + m) ((sortedPoles a ⟨0, by omega⟩ : ℝ) + 1) := by
  let c₀ : ℕ := sortedPoles a ⟨0, by omega⟩
  have ha_eq : ∀ i : Fin n, a i = c₀ := eq_sortedPoles_zero_of_one (by omega) hr
  have hseries := hasSum_genBeukersIntegral_iteratedDeriv hn m a
  have hterm (k : ℕ) :
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          iteratedDeriv m (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t)) 0 =
        ((m + n - 1).choose m : ℝ) * (1 / ((k : ℝ) + ((c₀ : ℝ) + 1)) ^ (n + m)) := by
    have hfn : (fun t : ℝ ↦ ∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t)) =
        fun t : ℝ ↦ 1 / (((k : ℝ) + ((c₀ : ℝ) + 1)) + t) ^ ((n - 1) + 1) := by
      ext t
      have hconst : (∏ i : Fin n, 1 / (1 + (a i : ℝ) + (k : ℝ) + t)) =
          ∏ _i : Fin n, 1 / (((k : ℝ) + ((c₀ : ℝ) + 1)) + t) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [ha_eq i]; ring_nf
      rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
      congr 2; omega
    rw [hfn, iteratedDeriv_one_div_add_pow m (n - 1) (c := (k : ℝ) + ((c₀ : ℝ) + 1)) (t := 0)
      (by positivity), add_zero, show m + (n - 1) + 1 = n + m by omega,
      show m + (n - 1) = m + n - 1 by omega]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    calc
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + n - 1).choose m : ℝ) /
            ((k : ℝ) + ((c₀ : ℝ) + 1)) ^ (n + m))
        = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m.factorial : ℝ) / (m.factorial : ℝ))) *
            (((m + n - 1).choose m : ℝ) * (1 / ((k : ℝ) + ((c₀ : ℝ) + 1)) ^ (n + m))) := by
          ring
      _ = ((m + n - 1).choose m : ℝ) * (1 / ((k : ℝ) + ((c₀ : ℝ) + 1)) ^ (n + m)) := by
          rw [hsign, div_self hfac_ne, one_mul, one_mul]
  have hz := (hasSum_realHurwitzZeta (s := n + m) (by omega)
    (by positivity : (0 : ℝ) < (c₀ : ℝ) + 1)).mul_left ((m + n - 1).choose m : ℝ)
  exact hseries.unique (hz.congr_fun hterm)

/-- Case $r \ge 2$ of Theorem 2 (`\label{Beu2}`): inhomogeneous partial fraction evaluation of
$I_m(a_1, \dots, a_n)$ in terms of generalized harmonic differences and Hurwitz zeta values. -/
theorem genBeukersIntegral_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ) {a : Fin n → ℕ}
    (hr : 2 ≤ sortedPoleCount a) :
    let r := sortedPoleCount a
    let c := sortedPoles a
    let b := sortedMults a
    let last : Fin r := ⟨r - 1, by omega⟩
    genBeukersIntegral m a =
      (∑ i ∈ Finset.Iio last, (inhomPfdCoeffRat c b i 1 : ℝ) *
        (Harmonic.genHarmonic (c last) ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic (c i) ((m + 1 : ℕ) : ℝ))) +
      ∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
        ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
          realHurwitzZeta (j + m) ((c i : ℝ) + 1) := by
  dsimp only
  set r : ℕ := sortedPoleCount a
  set c : Fin r → ℕ := sortedPoles a
  set b : Fin r → ℕ := sortedMults a
  let last : Fin r := ⟨r - 1, by omega⟩
  have hc : StrictMono c := strictMono_sortedPoles a
  have hb : ∀ i : Fin r, 1 ≤ b i := one_le_sortedMults a
  have hres_sum : (∑ i : Fin r, (inhomPfdCoeffRat c b i 1 : ℝ)) = 0 := by
    exact_mod_cast sum_inhomPfdCoeffRat_one_eq_zero hr hc.injective hb
  let T1 : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.Iio last, (inhomPfdCoeffRat c b i 1 : ℝ) *
      (1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (m + 1) -
        1 / ((c last : ℝ) + 1 + (k : ℝ)) ^ (m + 1))
  let T2 : ℕ → ℝ := fun k ↦
    ∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
      ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
        (1 / ((k : ℝ) + ((c i : ℝ) + 1)) ^ (j + m))
  have hterm (k : ℕ) :
      ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
          iteratedDeriv m (fun t : ℝ ↦ ∏ l : Fin n, 1 / (1 + (a l : ℝ) + (k : ℝ) + t)) 0 =
        T1 k + T2 k := by
    have hpfd :
        (fun t : ℝ ↦ ∏ l : Fin n, 1 / (1 + (a l : ℝ) + (k : ℝ) + t)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ ↦ ∑ i : Fin r, ∑ j ∈ Finset.Icc 1 (b i),
            (inhomPfdCoeffRat c b i j : ℝ) / (((c i : ℝ) + 1 + (k : ℝ)) + t) ^ j := by
      filter_upwards [isOpen_Ioi.mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with t (ht : -1 < t)
      have hgrp := prod_inv_add_eq_sortedPoles a ((k : ℝ) + t)
      have hshift :
          (∏ l : Fin n, 1 / (1 + (a l : ℝ) + (k : ℝ) + t)) =
            ∏ l : Fin n, 1 / (1 + (a l : ℝ) + ((k : ℝ) + t)) :=
        Finset.prod_congr rfl fun l _ ↦ by ring_nf
      rw [hshift, hgrp]
      have hx_avoid : ∀ i : Fin r, 1 + ((k : ℝ) + t) ≠ -(c i : ℝ) := by
        intro i h
        have hpos : 0 < (c i : ℝ) + (1 + ((k : ℝ) + t)) := by
          linarith [Nat.cast_nonneg (α := ℝ) (c i), Nat.cast_nonneg (α := ℝ) k]
        linarith
      rw [inhom_pfd_real_eq (by omega : 1 ≤ r) hc.injective hb hx_avoid]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring_nf
    rw [hpfd.iteratedDeriv_eq]
    have hcd : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 (b i),
            (inhomPfdCoeffRat c b i j : ℝ) / (((c i : ℝ) + 1 + (k : ℝ)) + t) ^ j) 0 := by
      intro i _
      refine ContDiffAt.sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact contDiffAt_const.div
        ((contDiffAt_const.add contDiffAt_id).pow j) (pow_ne_zero j (by positivity))
    rw [iteratedDeriv_fun_sum hcd]
    have hinner (i : Fin r) :
        iteratedDeriv m
            (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 (b i),
              (inhomPfdCoeffRat c b i j : ℝ) / (((c i : ℝ) + 1 + (k : ℝ)) + t) ^ j) 0 =
          ∑ j ∈ Finset.Icc 1 (b i),
            (inhomPfdCoeffRat c b i j : ℝ) *
              ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + j - 1).choose m : ℝ) /
                ((c i : ℝ) + 1 + (k : ℝ)) ^ (j + m)) := by
      have hcdj : ∀ j ∈ Finset.Icc 1 (b i),
          ContDiffAt ℝ (m : WithTop ℕ∞)
            (fun t : ℝ ↦ (inhomPfdCoeffRat c b i j : ℝ) / (((c i : ℝ) + 1 + (k : ℝ)) + t) ^ j) 0 :=
        fun j _ ↦ contDiffAt_const.div ((contDiffAt_const.add contDiffAt_id).pow j)
          (pow_ne_zero j (by positivity))
      rw [iteratedDeriv_fun_sum hcdj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hmul_eq :
          (fun t : ℝ ↦ (inhomPfdCoeffRat c b i j : ℝ) / (((c i : ℝ) + 1 + (k : ℝ)) + t) ^ j) =
          fun t : ℝ ↦ (inhomPfdCoeffRat c b i j : ℝ) *
            (1 / (((c i : ℝ) + 1 + (k : ℝ)) + t) ^ ((j - 1) + 1)) := by
        ext t; rw [show (j - 1) + 1 = j by omega, mul_one_div]
      rw [hmul_eq, iteratedDeriv_const_mul_field]
      congr 1
      rw [iteratedDeriv_one_div_add_pow m (j - 1)
        (c := (c i : ℝ) + 1 + (k : ℝ)) (t := 0) (by positivity), add_zero,
        show m + (j - 1) + 1 = j + m by omega, show m + (j - 1) = m + j - 1 by omega]
    simp_rw [hinner, Finset.mul_sum]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hcancel : ((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((-1 : ℝ) ^ m * (m.factorial : ℝ)) = 1 := by
      rw [div_mul_eq_mul_div, ← mul_assoc, hsign, one_mul, div_self hfac_ne]
    have hsplit_i (i : Fin r) :
        (∑ j ∈ Finset.Icc 1 (b i),
          ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
            ((inhomPfdCoeffRat c b i j : ℝ) *
              ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + j - 1).choose m : ℝ) /
                ((c i : ℝ) + 1 + (k : ℝ)) ^ (j + m)))) =
          (inhomPfdCoeffRat c b i 1 : ℝ) * (1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (m + 1)) +
          ∑ j ∈ Finset.Icc 2 (b i),
            ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
              (1 / ((k : ℝ) + ((c i : ℝ) + 1)) ^ (j + m)) := by
      have hIcc : Finset.Icc 1 (b i) = insert 1 (Finset.Icc 2 (b i)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; have hbi := hb i; omega
      rw [hIcc, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (b i))]
      congr 1
      · rw [show (m + 1 - 1).choose m = 1 by simp, Nat.add_comm 1 m, Nat.cast_one]
        calc
          ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
              ((inhomPfdCoeffRat c b i 1 : ℝ) *
                ((-1 : ℝ) ^ m * (m.factorial : ℝ) * 1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (m + 1)))
            = (((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((-1 : ℝ) ^ m * (m.factorial : ℝ))) *
                ((inhomPfdCoeffRat c b i 1 : ℝ) * (1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (m + 1))) := by
              ring
          _ = _ := by rw [hcancel, one_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (k : ℝ) + ((c i : ℝ) + 1) = (c i : ℝ) + 1 + (k : ℝ) by ring]
        calc
          ((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
              ((inhomPfdCoeffRat c b i j : ℝ) *
                ((-1 : ℝ) ^ m * (m.factorial : ℝ) * ((m + j - 1).choose m : ℝ) /
                  ((c i : ℝ) + 1 + (k : ℝ)) ^ (j + m)))
            = (((-1 : ℝ) ^ m / (m.factorial : ℝ)) * ((-1 : ℝ) ^ m * (m.factorial : ℝ))) *
                (((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
                  (1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (j + m))) := by ring
          _ = _ := by rw [hcancel, one_mul]
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    change _ + T2 k = T1 k + T2 k
    congr 1
    have hsub0 :
        (∑ i : Fin r, (inhomPfdCoeffRat c b i 1 : ℝ) *
          (1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (m + 1))) =
        ∑ i : Fin r, (inhomPfdCoeffRat c b i 1 : ℝ) *
          (1 / ((c i : ℝ) + 1 + (k : ℝ)) ^ (m + 1) -
            1 / ((c last : ℝ) + 1 + (k : ℝ)) ^ (m + 1)) := by
      have hzero : (∑ i : Fin r, (inhomPfdCoeffRat c b i 1 : ℝ) *
          (1 / ((c last : ℝ) + 1 + (k : ℝ)) ^ (m + 1))) = 0 := by
        rw [← Finset.sum_mul, hres_sum, zero_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    rw [hsub0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    simp only [sub_self, mul_zero, zero_add]
    have herase_eq : (Finset.univ : Finset (Fin r)).erase last = Finset.Iio last := by
      ext ⟨iv, hiv⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio, ne_eq,
        Fin.ext_iff, Fin.lt_def, last]
      omega
    rw [herase_eq]
  have hs1 : HasSum T1
      (∑ i ∈ Finset.Iio last, (inhomPfdCoeffRat c b i 1 : ℝ) *
        (Harmonic.genHarmonic (c last) ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic (c i) ((m + 1 : ℕ) : ℝ))) := by
    refine hasSum_sum fun i hi ↦ ?_
    have hil : i < last := Finset.mem_Iio.mp hi
    exact (hasSum_one_div_add_pow_sub (s := m + 1) (by omega)
      (hc.monotone hil.le)).mul_left (inhomPfdCoeffRat c b i 1 : ℝ)
  have hs2 : HasSum T2
      (∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
        ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
          realHurwitzZeta (j + m) ((c i : ℝ) + 1)) := by
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    exact (hasSum_realHurwitzZeta (s := j + m) (by omega)
      (by positivity : (0 : ℝ) < (c i : ℝ) + 1)).mul_left
      (((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ))
  exact (hasSum_genBeukersIntegral_iteratedDeriv hn m a).unique
    ((hs1.add hs2).congr_fun hterm)

/-- Theorem 2 (`\label{Beu2}`): closed-form evaluation of the $n$-variable generalized Beukers
integral $I_m(a_1, \dots, a_n)$ for all $n \ge 2$ and $m \in \mathbb{N}$. -/
theorem genBeukersIntegral_eq {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (a : Fin n → ℕ) :
    let r := sortedPoleCount a
    let c := sortedPoles a
    let b := sortedMults a
    genBeukersIntegral m a =
      if hr : r = 1 then
        ((m + n - 1).choose m : ℝ) *
          realHurwitzZeta (n + m) ((c ⟨0, by omega⟩ : ℝ) + 1)
      else
        let last : Fin r := ⟨r - 1, Nat.sub_lt (one_le_sortedPoleCount (by omega) a) zero_lt_one⟩
        (∑ i ∈ Finset.Iio last, (inhomPfdCoeffRat c b i 1 : ℝ) *
          (Harmonic.genHarmonic (c last) ((m + 1 : ℕ) : ℝ) -
            Harmonic.genHarmonic (c i) ((m + 1 : ℕ) : ℝ))) +
        ∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
          ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
            realHurwitzZeta (j + m) ((c i : ℝ) + 1) := by
  dsimp only
  split_ifs with hr
  · exact genBeukersIntegral_eq_of_one hn m hr
  · have hr1 : 1 ≤ sortedPoleCount a := one_le_sortedPoleCount (by omega) a
    have hr2 : 2 ≤ sortedPoleCount a := by omega
    have h2 := genBeukersIntegral_eq_of_two_le hn m hr2
    dsimp only at h2
    exact h2

/-! ### 3. Example 3: Three-Variable Specializations ($n = 3$) -/

private lemma strictMono_eq_of_image_eq {r : ℕ} {f g : Fin r → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard_lt (h : Fin r → ℕ) (hh : StrictMono h) (x : ℕ) (i : Fin r) (hhi : h i = x) :
      (Finset.univ.filter fun j : Fin r ↦ h j < x).card = i.1 := by
    have heq : (Finset.univ.filter fun j : Fin r ↦ h j < x) = Finset.Iio i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, ← hhi,
        hh.lt_iff_lt]
    rw [heq, Fin.card_Iio]
  have hcard_eq (x : ℕ) :
      (Finset.univ.filter fun j : Fin r ↦ f j < x).card =
        (Finset.univ.filter fun k : Fin r ↦ g k < x).card := by
    let idx (j : Fin r) : Fin r := Classical.choose (Finset.mem_image.mp
      (him ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)))
    have hidx (j : Fin r) : g (idx j) = f j := (Classical.choose_spec (Finset.mem_image.mp
      (him ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)))).2
    refine Finset.card_bij (fun j _ ↦ idx j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hidx j]; exact hj
    · intro j₁ _ j₂ _ h
      exact hf.injective ((hidx j₁).symm.trans ((congr_arg g h).trans (hidx j₂)))
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        (him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ k))
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ hk⟩, ?_⟩
      exact hg.injective ((hidx j).trans hj)
  ext i
  have h1 := hcard_lt f hf (f i) i rfl
  have h2 := hcard_lt g hg (g i) i rfl
  rw [hcard_eq (f i)] at h1
  rcases lt_trichotomy (f i) (g i) with hlt | heq | hgt
  · have hsub : (Finset.univ.filter fun k : Fin r ↦ g k < f i) ⊂
        (Finset.univ.filter fun k : Fin r ↦ g k < g i) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq' ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp
          (him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
        have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin r ↦ g k < g i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀.symm ▸ hlt⟩
        rw [← heq'] at hk₀_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀_mem; omega
    have hlt_card := Finset.card_lt_card hsub; omega
  · exact heq
  · have hsub : (Finset.univ.filter fun k : Fin r ↦ g k < g i) ⊂
        (Finset.univ.filter fun k : Fin r ↦ g k < f i) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq' ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · have hi_mem : i ∈ Finset.univ.filter fun k : Fin r ↦ g k < f i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        rw [← heq'] at hi_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem; omega
    have hlt_card := Finset.card_lt_card hsub; have hi_lt : i.1 < r := i.isLt; omega

/-- Example 3, Case 1: $a_1 = a_2 = a_3 = a$ yields
$I_m(a, a, a) = \binom{m + 2}{m} \zeta(m + 3, a + 1) =
\frac{(m + 1)(m + 2)}{2}(\zeta(m + 3) - H_{m + 3}(a))$. -/
theorem genBeukersIntegral3_all_eq (m a : ℕ) :
    genBeukersIntegral m ![a, a, a] =
      ((m + 2).choose m : ℝ) * realHurwitzZeta (m + 3) ((a : ℝ) + 1) ∧
    genBeukersIntegral m ![a, a, a] =
      (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2) *
        (realHurwitzZeta (m + 3) 1 - Harmonic.genHarmonic a ((m + 3 : ℕ) : ℝ)) := by
  have hr : sortedPoleCount ![a, a, a] = 1 := by
    rw [sortedPoleCount_eq_one_iff (by decide : 1 ≤ 3)]
    intro k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;> rfl
  have hc0 : sortedPoles ![a, a, a] ⟨0, by omega⟩ = a := by
    have h0 := eq_sortedPoles_zero_of_one (by decide : 1 ≤ 3) hr 0
    simpa using h0.symm
  have hmain : genBeukersIntegral m ![a, a, a] =
      ((m + 2).choose m : ℝ) * realHurwitzZeta (m + 3) ((a : ℝ) + 1) := by
    rw [genBeukersIntegral_eq_of_one (by decide : 2 ≤ 3) m hr, hc0,
      show m + 3 - 1 = m + 2 by omega, Nat.add_comm 3 m]
  refine ⟨hmain, hmain.trans ?_⟩
  rw [realHurwitzZeta_nat_add_one (by omega : 2 ≤ m + 3) a,
    realHurwitzZeta_one (by omega : 2 ≤ m + 3)]
  congr 1
  have hch : (m + 2).choose m = (m + 2) * (m + 1) / 2 := by
    rw [← Nat.choose_symm (by omega : m ≤ m + 2), show m + 2 - m = 2 by omega,
      Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
  have heven : Even ((m + 2) * (m + 1)) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
  have hcast : (((m + 2) * (m + 1) / 2 : ℕ) : ℝ) = (((m : ℝ) + 1) * ((m : ℝ) + 2)) / 2 := by
    rw [Nat.cast_div heven.two_dvd (by norm_num)]; push_cast; ring
  rw [hch, hcast]

/-- Example 3, Case 2: $a_1 < a_2 < a_3$ yields
$I_m(a_1, a_2, a_3) = \frac{H_{m+1}(a_3) - H_{m+1}(a_1)}{(a_2 - a_1)(a_3 - a_1)} +
\frac{H_{m+1}(a_3) - H_{m+1}(a_2)}{(a_1 - a_2)(a_3 - a_2)}$. -/
theorem genBeukersIntegral3_strictMono (m : ℕ) {a₁ a₂ a₃ : ℕ} (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    genBeukersIntegral m ![a₁, a₂, a₃] =
      (1 / (((a₂ : ℝ) - (a₁ : ℝ)) * ((a₃ : ℝ) - (a₁ : ℝ)))) *
        (Harmonic.genHarmonic a₃ ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic a₁ ((m + 1 : ℕ) : ℝ)) +
      (1 / (((a₁ : ℝ) - (a₂ : ℝ)) * ((a₃ : ℝ) - (a₂ : ℝ)))) *
        (Harmonic.genHarmonic a₃ ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic a₂ ((m + 1 : ℕ) : ℝ)) := by
  let a : Fin 3 → ℕ := ![a₁, a₂, a₃]
  have ha_sm : StrictMono a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> simp [a] <;> omega
  have hr : sortedPoleCount a = 3 := by
    rw [sortedPoleCount_def, Finset.card_image_of_injective _ ha_sm.injective,
      Finset.card_univ, Fintype.card_fin]
  have hc_eq : sortedPoles a =
      fun i : Fin (sortedPoleCount a) ↦ a ⟨i.1, by omega⟩ := by
    refine strictMono_eq_of_image_eq (strictMono_sortedPoles a)
      (fun i j hij ↦ ha_sm hij) ?_
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hi ▸ sortedPoles_mem_image a i)
      exact ⟨⟨k.1, by omega⟩, hk⟩
    · have hx : x ∈ (Finset.univ.image a : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, hk⟩)
      rw [← (Finset.univ.image a).range_orderEmbOfFin rfl, Set.mem_range] at hx
      rcases hx with ⟨i, hi⟩; exact ⟨i, hi⟩
  have hb_eq : ∀ i : Fin (sortedPoleCount a), sortedMults a i = 1 := by
    intro i
    rw [sortedMults_def, hc_eq]
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ a k = a ⟨i.1, by omega⟩) =
        {⟨i.1, by omega⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk ↦ ha_sm.injective hk, fun hk ↦ hk ▸ rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hr2 : 2 ≤ sortedPoleCount a := by omega
  rw [genBeukersIntegral_eq_of_two_le (by decide : 2 ≤ 3) m hr2]
  have hIcc_empty : ∀ i : Fin (sortedPoleCount a), Finset.Icc 2 (sortedMults a i) = ∅ := by
    intro i; rw [hb_eq i]; decide
  simp only [hIcc_empty, Finset.sum_empty, Finset.sum_const_zero, add_zero]
  let i0 : Fin (sortedPoleCount a) := ⟨0, by omega⟩
  let i1 : Fin (sortedPoleCount a) := ⟨1, by omega⟩
  let i2 : Fin (sortedPoleCount a) := ⟨2, by omega⟩
  have hIio : Finset.Iio (⟨sortedPoleCount a - 1, by omega⟩ : Fin (sortedPoleCount a)) =
      {i0, i1} := by
    ext ⟨iv, hiv⟩
    simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.lt_def, i0, i1]
    omega
  rw [hIio, Finset.sum_pair
    (by intro h; have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega)]
  have hc0 : sortedPoles a i0 = a₁ := by simp [hc_eq, i0, a]
  have hc1 : sortedPoles a i1 = a₂ := by simp [hc_eq, i1, a]
  have hc2 : sortedPoles a i2 = a₃ := by simp [hc_eq, i2, a]
  have h01_coeff :
      (inhomPfdCoeffRat (sortedPoles a) (sortedMults a) i0 1 : ℝ) =
        1 / (((a₂ : ℝ) - (a₁ : ℝ)) * ((a₃ : ℝ) - (a₁ : ℝ))) := by
    have hrat : inhomPfdCoeffRat (sortedPoles a) (sortedMults a) i0 1 =
        1 / (((a₂ : ℚ) - (a₁ : ℚ)) * ((a₃ : ℚ) - (a₁ : ℚ))) := by
      rw [inhomPfdCoeffRat_of_le _ _ _ le_rfl (by rw [hb_eq])]
      simp_rw [hb_eq]
      rw [Nat.sub_self, pow_zero, one_mul, Finset.piAntidiag_zero, Finset.sum_singleton]
      have herase0 : (Finset.univ.erase i0) = {i1, i2} := by
        ext ⟨kv, hkv⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton, ne_eq, Fin.ext_iff, i0, i1, i2]
        omega
      rw [herase0, Finset.prod_pair
        (by intro h; have := congr_arg Fin.val h; dsimp [i1, i2] at this; omega)]
      simp only [Pi.zero_apply, add_zero, Nat.choose_zero_right, Nat.cast_one, hc0, hc1, hc2,
        pow_one, one_div_mul_one_div]
    exact_mod_cast hrat
  have h11_coeff :
      (inhomPfdCoeffRat (sortedPoles a) (sortedMults a) i1 1 : ℝ) =
        1 / (((a₁ : ℝ) - (a₂ : ℝ)) * ((a₃ : ℝ) - (a₂ : ℝ))) := by
    have hrat : inhomPfdCoeffRat (sortedPoles a) (sortedMults a) i1 1 =
        1 / (((a₁ : ℚ) - (a₂ : ℚ)) * ((a₃ : ℚ) - (a₂ : ℚ))) := by
      rw [inhomPfdCoeffRat_of_le _ _ _ le_rfl (by rw [hb_eq])]
      simp_rw [hb_eq]
      rw [Nat.sub_self, pow_zero, one_mul, Finset.piAntidiag_zero, Finset.sum_singleton]
      have herase1 : (Finset.univ.erase i1) = {i0, i2} := by
        ext ⟨kv, hkv⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton, ne_eq, Fin.ext_iff, i0, i1, i2]
        omega
      rw [herase1, Finset.prod_pair
        (by intro h; have := congr_arg Fin.val h; dsimp [i0, i2] at this; omega)]
      simp only [Pi.zero_apply, add_zero, Nat.choose_zero_right, Nat.cast_one, hc0, hc1, hc2,
        pow_one, one_div_mul_one_div]
    exact_mod_cast hrat
  have hlast : (⟨sortedPoleCount a - 1, by omega⟩ : Fin (sortedPoleCount a)) = i2 := by
    ext; dsimp [i2]; omega
  rw [h01_coeff, h11_coeff, hlast, hc0, hc1, hc2]

private lemma genBeukersIntegral3_of_two_poles (m : ℕ) (a : Fin 3 → ℕ)
    {c₁ c₂ : ℕ} (h12 : c₁ < c₂) {b₁ b₂ : ℕ}
    (him : Finset.univ.image a = ({c₁, c₂} : Finset ℕ))
    (hf0 : (Finset.univ.filter fun k : Fin 3 ↦ a k = c₁).card = b₁)
    (hf1 : (Finset.univ.filter fun k : Fin 3 ↦ a k = c₂).card = b₂) :
    genBeukersIntegral m a =
      (inhomPfdCoeffRat ![c₁, c₂] ![b₁, b₂] 0 1 : ℝ) *
        (Harmonic.genHarmonic c₂ ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic c₁ ((m + 1 : ℕ) : ℝ)) +
      ∑ i : Fin 2, ∑ j ∈ Finset.Icc 2 ((![b₁, b₂] : Fin 2 → ℕ) i),
        ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat ![c₁, c₂] ![b₁, b₂] i j : ℝ) *
          realHurwitzZeta (j + m) (((![c₁, c₂] : Fin 2 → ℕ) i : ℝ) + 1) := by
  have hr : sortedPoleCount a = 2 := by
    rw [sortedPoleCount_def, him, Finset.card_pair h12.ne]
  have hc_sm2 : StrictMono (![c₁, c₂] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; simp [h12]
  have hc_eq : sortedPoles a =
      fun i : Fin (sortedPoleCount a) ↦ (![c₁, c₂] : Fin 2 → ℕ) ⟨i.1, by omega⟩ := by
    refine strictMono_eq_of_image_eq (strictMono_sortedPoles a)
      (fun i j hij ↦ hc_sm2 hij) ?_
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · have hmem := sortedPoles_mem_image a i
      rw [him, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change c₁ = x; exact h0.symm.trans hi
      · refine ⟨⟨1, by omega⟩, ?_⟩
        change c₂ = x; exact h1.symm.trans hi
    · rintro ⟨i, rfl⟩
      have hx : (![c₁, c₂] : Fin 2 → ℕ) ⟨i.1, by omega⟩ ∈ (Finset.univ.image a : Set ℕ) := by
        rw [him]
        have hi' : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hi' with h0 | h1
        · have hi0 : (⟨i.1, by omega⟩ : Fin 2) = 0 := Fin.ext h0; rw [hi0]; simp
        · have hi1 : (⟨i.1, by omega⟩ : Fin 2) = 1 := Fin.ext h1; rw [hi1]; simp
      rw [← (Finset.univ.image a).range_orderEmbOfFin rfl, Set.mem_range] at hx
      rcases hx with ⟨j, hj⟩
      exact ⟨j, hj⟩
  have hb_eq : sortedMults a =
      fun i : Fin (sortedPoleCount a) ↦ (![b₁, b₂] : Fin 2 → ℕ) ⟨i.1, by omega⟩ := by
    ext i
    have hi' : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi' with h0 | h1
    · have hci : sortedPoles a i = c₁ := by
        rw [hc_eq]; dsimp only
        have hi0 : (⟨i.1, by omega⟩ : Fin 2) = 0 := Fin.ext h0; rw [hi0]; rfl
      have hbi : (![b₁, b₂] : Fin 2 → ℕ) ⟨i.1, by omega⟩ = b₁ := by
        have hi0 : (⟨i.1, by omega⟩ : Fin 2) = 0 := Fin.ext h0; rw [hi0]; rfl
      simp only [sortedMults_def, hci, hbi]; exact hf0
    · have hci : sortedPoles a i = c₂ := by
        rw [hc_eq]; dsimp only
        have hi1 : (⟨i.1, by omega⟩ : Fin 2) = 1 := Fin.ext h1; rw [hi1]; rfl
      have hbi : (![b₁, b₂] : Fin 2 → ℕ) ⟨i.1, by omega⟩ = b₂ := by
        have hi1 : (⟨i.1, by omega⟩ : Fin 2) = 1 := Fin.ext h1; rw [hi1]; rfl
      simp only [sortedMults_def, hci, hbi]; exact hf1
  have hr2 : 2 ≤ sortedPoleCount a := by omega
  rw [genBeukersIntegral_eq_of_two_le (by decide : 2 ≤ 3) m hr2]
  have hcoeff_eq : ∀ (i : Fin (sortedPoleCount a)) (j : ℕ),
      inhomPfdCoeffRat (sortedPoles a) (sortedMults a) i j =
        inhomPfdCoeffRat ![c₁, c₂] ![b₁, b₂] ⟨i.1, by omega⟩ j := by
    intro i j
    simp only [inhomPfdCoeffRat_def, hc_eq, hb_eq]
    split_ifs with h1
    · rfl
    · congr 1
      let to2 (l : Fin (sortedPoleCount a)) : Fin 2 := ⟨l.1, by omega⟩
      let from2 (t : Fin 2) : Fin (sortedPoleCount a) := ⟨t.1, by omega⟩
      have herase_mem (l : Fin (sortedPoleCount a)) :
          to2 l ∈ Finset.univ.erase (to2 i) ↔ l ∈ Finset.univ.erase i := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, to2]
      have herase_sum : ∀ (f₀ : Fin (sortedPoleCount a) → ℕ) (g₀ : Fin 2 → ℕ),
          (∀ l, f₀ l = g₀ (to2 l)) →
          (∑ l ∈ Finset.univ.erase i, f₀ l) = ∑ t ∈ Finset.univ.erase (to2 i), g₀ t :=
        fun f₀ g₀ hfg ↦ Finset.sum_bij (fun l _ ↦ to2 l) (fun l hl ↦ (herase_mem l).mpr hl)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun t ht ↦ ⟨from2 t, (herase_mem (from2 t)).mp ht, by ext; rfl⟩)
          (fun l _ ↦ hfg l)
      refine Finset.sum_bij (M := ℚ)
        (fun (f : Fin (sortedPoleCount a) → ℕ) _ ↦ fun t : Fin 2 ↦ f (from2 t))
        (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_) (fun g hg ↦ ?_) (fun f _ ↦ ?_)
      · rw [Finset.mem_piAntidiag] at hf ⊢
        refine ⟨(herase_sum _ _ fun _ ↦ rfl).symm.trans hf.1, fun t ht ↦ ?_⟩
        exact (herase_mem (from2 t)).mpr (hf.2 (from2 t) ht)
      · ext l; exact congr_fun h (to2 l)
      · rw [Finset.mem_piAntidiag] at hg
        refine ⟨fun l ↦ g (to2 l),
          Finset.mem_piAntidiag.mpr ⟨(herase_sum _ _ fun _ ↦ rfl).trans hg.1, fun l hl ↦ ?_⟩, ?_⟩
        · exact (herase_mem l).mp (hg.2 (to2 l) hl)
        · ext t; rfl
      · refine Finset.prod_bij (fun l _ ↦ to2 l) (fun l hl ↦ (herase_mem l).mpr hl)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun t ht ↦ ⟨from2 t, (herase_mem (from2 t)).mp ht, by ext; rfl⟩)
          (fun l _ ↦ rfl)
  have hIio : Finset.Iio (⟨sortedPoleCount a - 1, by omega⟩ : Fin (sortedPoleCount a)) =
      {⟨0, by omega⟩} := by
    ext ⟨iv, hiv⟩; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]; omega
  have hlast : (⟨sortedPoleCount a - 1, by omega⟩ : Fin (sortedPoleCount a)) = ⟨1, by omega⟩ := by
    ext; dsimp only; omega
  have hc0 : sortedPoles a ⟨0, by omega⟩ = c₁ := by rw [hc_eq]; rfl
  have hc1 : sortedPoles a ⟨1, by omega⟩ = c₂ := by rw [hc_eq]; rfl
  rw [hIio, Finset.sum_singleton, hcoeff_eq ⟨0, by omega⟩ 1, hlast, hc0, hc1]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin 2))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun t _ ↦ ⟨⟨t.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
  simp_rw [hcoeff_eq, hb_eq, hc_eq]

/-- Example 3, Case 3: $c_1 = a_1 = a_2 < a_3 = c_2$ yields
$I_m(c_1, c_1, c_2) = \mu_{11}(H_{m+1}(c_2) - H_{m+1}(c_1)) +
(m + 1)\mu_{12}\zeta(m + 2, c_1 + 1)$. -/
theorem genBeukersIntegral3_two_one (m : ℕ) {c₁ c₂ : ℕ} (h12 : c₁ < c₂) :
    genBeukersIntegral m ![c₁, c₁, c₂] =
      (inhomPfdCoeffRat ![c₁, c₂] ![2, 1] 0 1 : ℝ) *
        (Harmonic.genHarmonic c₂ ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic c₁ ((m + 1 : ℕ) : ℝ)) +
      ((m : ℝ) + 1) * (inhomPfdCoeffRat ![c₁, c₂] ![2, 1] 0 2 : ℝ) *
        realHurwitzZeta (m + 2) ((c₁ : ℝ) + 1) := by
  have him : Finset.univ.image (![c₁, c₁, c₂] : Fin 3 → ℕ) = ({c₁, c₂} : Finset ℕ) := by
    ext x; simp [Fin.exists_fin_succ]; tauto
  have hf0 : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₁, c₂] : Fin 3 → ℕ) k = c₁).card = 2 := by
    have hs : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₁, c₂] : Fin 3 → ℕ) k = c₁) = {0, 1} := by
      ext k; fin_cases k <;> simp [h12.ne']
    rw [hs, Finset.card_pair (by decide)]
  have hf1 : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₁, c₂] : Fin 3 → ℕ) k = c₂).card = 1 := by
    have hs : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₁, c₂] : Fin 3 → ℕ) k = c₂) = {2} := by
      ext k; fin_cases k <;> simp [h12.ne]
    rw [hs, Finset.card_singleton]
  rw [genBeukersIntegral3_of_two_poles m ![c₁, c₁, c₂] h12 him hf0 hf1, Fin.sum_univ_two]
  have hIcc2 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 2 1 = (∅ : Finset ℕ) := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hIcc2, hIcc1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have hch : ((m + 2 - 1).choose m : ℝ) = (m : ℝ) + 1 := by
    have h1 : m + 2 - 1 = m + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]; push_cast; ring
  rw [hch]
  ring_nf

/-- Example 3, Case 4: $c_1 = a_1 < a_2 = a_3 = c_2$ yields
$I_m(c_1, c_2, c_2) = \mu_{11}(H_{m+1}(c_2) - H_{m+1}(c_1)) +
(m + 1)\mu_{22}\zeta(m + 2, c_2 + 1)$. -/
theorem genBeukersIntegral3_one_two (m : ℕ) {c₁ c₂ : ℕ} (h12 : c₁ < c₂) :
    genBeukersIntegral m ![c₁, c₂, c₂] =
      (inhomPfdCoeffRat ![c₁, c₂] ![1, 2] 0 1 : ℝ) *
        (Harmonic.genHarmonic c₂ ((m + 1 : ℕ) : ℝ) -
          Harmonic.genHarmonic c₁ ((m + 1 : ℕ) : ℝ)) +
      ((m : ℝ) + 1) * (inhomPfdCoeffRat ![c₁, c₂] ![1, 2] 1 2 : ℝ) *
        realHurwitzZeta (m + 2) ((c₂ : ℝ) + 1) := by
  have him : Finset.univ.image (![c₁, c₂, c₂] : Fin 3 → ℕ) = ({c₁, c₂} : Finset ℕ) := by
    ext x; simp [Fin.exists_fin_succ]; tauto
  have hf0 : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₂, c₂] : Fin 3 → ℕ) k = c₁).card = 1 := by
    have hs : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₂, c₂] : Fin 3 → ℕ) k = c₁) = {0} := by
      ext k; fin_cases k <;> simp [h12.ne']
    rw [hs, Finset.card_singleton]
  have hf1 : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₂, c₂] : Fin 3 → ℕ) k = c₂).card = 2 := by
    have hs : (Finset.univ.filter fun k : Fin 3 ↦ (![c₁, c₂, c₂] : Fin 3 → ℕ) k = c₂) = {1, 2} := by
      ext k; fin_cases k <;> simp [h12.ne]
    rw [hs, Finset.card_pair (by decide)]
  rw [genBeukersIntegral3_of_two_poles m ![c₁, c₂, c₂] h12 him hf0 hf1, Fin.sum_univ_two]
  have hIcc2 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  have hIcc1 : Finset.Icc 2 1 = (∅ : Finset ℕ) := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hIcc2, hIcc1, Finset.sum_singleton, Finset.sum_empty, zero_add]
  have hch : ((m + 2 - 1).choose m : ℝ) = (m : ℝ) + 1 := by
    have h1 : m + 2 - 1 = m + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]; push_cast; ring
  rw [hch]
  ring_nf

/-! ### 4. Theorem 5: Individual-Coprimality Counterexample & Sharp Joint-Coprimality Bound -/

private noncomputable def cartwrightI (n : ℕ) (θ : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n * Real.cos (x * θ)

private lemma cartwrightI_zero (θ : ℝ) : cartwrightI 0 θ * θ = 2 * Real.sin θ := by
  rw [mul_comm, cartwrightI]; simp [intervalIntegral.mul_integral_comp_mul_right, two_mul]

private lemma cartwright_recursion' (n : ℕ) (θ : ℝ) :
    cartwrightI (n + 1) θ * θ ^ 2 = -(2 * 2 * ((n + 1) * (0 ^ n * Real.cos θ))) +
      2 * (n + 1) * (2 * n + 1) * cartwrightI n θ -
        4 * (n + 1) * n * cartwrightI (n - 1) θ := by
  rw [cartwrightI]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := -(2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := Real.sin (x * θ)
  let v₁' (x : ℝ) : ℝ := Real.cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * f x ^ n
  let u₂' (x : ℝ) : ℝ := f x ^ n - 2 * n * x ^ 2 * f x ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := Real.cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -Real.sin (x * θ) * θ
  have hu₁_one : u₁ 1 = 0 := by simp [u₁, f]
  have hu₁_neg_one : u₁ (-1) = 0 := by simp [u₁, f]
  have ht : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * Real.cos θ) := by
    simp [u₂, v₂, f, ← two_mul]
  have hf (x : ℝ) : HasDerivAt f (-2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_sub 1 using 1; simp
  have hu₁ (x : ℝ) : HasDerivAt u₁ (u₁' x) x := by
    convert (hf x).pow _ using 1; simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]; ring
  have hv₁ (x : ℝ) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x : ℝ) : HasDerivAt u₂ (u₂' x) x := by
    convert (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1; simp only [u₂']; ring
  have hv₂ (x : ℝ) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ x in (-1 : ℝ)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu₁ x) (fun x _ ↦ hv₁ x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    hu₁_one, hu₁_neg_one, zero_mul, zero_mul, sub_zero, zero_sub,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ x in (-1 : ℝ)..1, u₂ x * v₂' x = _ using 1
  · rw [← intervalIntegral.integral_const_mul]; congr 1 with x; dsimp [u₁', v₁, u₂, v₂']; ring
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu₂ x) (fun x _ ↦ hv₂ x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    mul_sub, ht, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have hu₂_eq (x : ℝ) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with | zero => simp [u₂'] | succ n => ring!
  simp_rw [hu₂_eq, sub_mul, mul_assoc _ _ (v₂ _)]
  rw [mul_mul_mul_comm, intervalIntegral.integral_sub, mul_sub, add_sub_assoc]
  · congr 1; simp_rw [intervalIntegral.integral_const_mul]; ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma cartwright_recursion (n : ℕ) (θ : ℝ) :
    cartwrightI (n + 2) θ * θ ^ 2 = 2 * (n + 2) * (2 * n + 3) * cartwrightI (n + 1) θ -
      4 * (n + 2) * (n + 1) * cartwrightI n θ := by
  rw [cartwright_recursion' (n + 1)]; push_cast; ring

private lemma cartwrightI_one (θ : ℝ) :
    cartwrightI 1 θ * θ ^ 3 = 4 * Real.sin θ - 4 * θ * Real.cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, cartwright_recursion' 0, sub_mul, add_mul,
    mul_assoc _ (cartwrightI 0 θ), cartwrightI_zero]; ring

private noncomputable def cartSinPoly : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • cartSinPoly (n + 1) + monomial 2 (-4) * cartSinPoly n

private noncomputable def cartCosPoly : ℕ → ℤ[X]
  | 0 => 0
  | 1 => monomial 1 (-4)
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • cartCosPoly (n + 1) + monomial 2 (-4) * cartCosPoly n

private lemma cartSinPoly_eval_half_pi (n : ℕ) :
    cartwrightI n (Real.pi / 2) * (Real.pi / 2) ^ (2 * n + 1) =
      (n.factorial : ℝ) * (cartSinPoly n).eval₂ (Int.castRingHom ℝ) (Real.pi / 2) := by
  suffices h : ∀ θ : ℝ, ∀ k : ℕ,
      cartwrightI k θ * θ ^ (2 * k + 1) =
        (k.factorial : ℝ) * ((cartSinPoly k).eval₂ (Int.castRingHom ℝ) θ * Real.sin θ +
          (cartCosPoly k).eval₂ (Int.castRingHom ℝ) θ * Real.cos θ) by
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two] using h (Real.pi / 2) n
  intro θ k
  induction k using Nat.twoStepInduction with
  | zero => simp [cartSinPoly, cartCosPoly, cartwrightI_zero]
  | one => simp [cartwrightI_one, cartSinPoly, cartCosPoly, sub_eq_add_neg]
  | more k ih1 ih2 =>
    calc
      cartwrightI (k + 2) θ * θ ^ (2 * (k + 2) + 1)
        = cartwrightI (k + 2) θ * θ ^ 2 * θ ^ (2 * k + 3) := by ring
      _ = 2 * (k + 2) * (2 * k + 3) * (cartwrightI (k + 1) θ * θ ^ (2 * (k + 1) + 1)) -
            4 * (k + 2) * (k + 1) * θ ^ 2 * (cartwrightI k θ * θ ^ (2 * k + 1)) := by
          rw [cartwright_recursion]; ring
      _ = _ := by
          simp [ih1, ih2, cartSinPoly, cartCosPoly, Nat.factorial_succ]; ring

private lemma exists_even_poly_cartSinPoly (n : ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ n / 2 ∧
      ∀ θ : ℝ, (cartSinPoly n).eval₂ (Int.castRingHom ℝ) θ =
        P.eval₂ (Int.castRingHom ℝ) (θ ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨C 2, by simp, fun _ ↦ by simp [cartSinPoly]⟩
  | one => exact ⟨C 4, by simp, fun _ ↦ by simp [cartSinPoly]⟩
  | more k ih1 ih2 =>
    rcases ih1 with ⟨P1, hdeg1, hev1⟩
    rcases ih2 with ⟨P2, hdeg2, hev2⟩
    refine ⟨((2 : ℤ) * (2 * k + 3)) • P2 + C (-4) * X * P1, ?_, fun θ ↦ ?_⟩
    · have hd1 : (k + 1) / 2 ≤ (k + 2) / 2 := Nat.div_le_div_right (by omega)
      have hd2 : 1 + k / 2 ≤ (k + 2) / 2 := by
        rw [Nat.add_div_right k (by decide : 0 < 2)]; omega
      refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
      · exact Nat.cast_le.mpr (hdeg2.trans hd1)
      · refine natDegree_mul_le.trans ?_
        have hcx : (C (-4 : ℤ) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
        exact Nat.cast_le.mpr ((Nat.add_le_add hcx hdeg1).trans hd2)
    · simp [cartSinPoly, hev1, hev2]

private lemma irrational_pi_sq : Irrational (Real.pi ^ 2) := by
  have hq : Irrational ((Real.pi / 2) ^ 2) := by
    by_contra hrat
    rw [Irrational, not_not, Set.mem_range] at hrat
    rcases hrat with ⟨q, hq_eq⟩
    let a : ℤ := q.num
    let b : ℕ := q.den
    have hb_pos : 0 < b := q.pos
    have hq_div : ((Real.pi / 2) ^ 2) = (a : ℝ) / (b : ℝ) := by
      rw [← hq_eq]; exact_mod_cast (Rat.num_div_den q).symm
    have ha_pos : (0 : ℝ) < a := by
      have : 0 < (a : ℝ) / (b : ℝ) := hq_div ▸ sq_pos_of_pos Real.pi_div_two_pos
      rwa [lt_div_iff₀ (by positivity), zero_mul] at this
    have hI_pos (n : ℕ) : 0 < cartwrightI n (Real.pi / 2) := by
      refine intervalIntegral.integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
      intro x hx
      refine mul_nonneg (pow_nonneg ?_ _) ?_
      · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]; exact ⟨hx.1.le, hx.2⟩
      · refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
          nlinarith [hx.1, hx.2, Real.pi_pos]
    have hI_le (n : ℕ) : cartwrightI n (Real.pi / 2) ≤ 2 := by
      rw [← Real.norm_of_nonneg (hI_pos n).le]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
        (show (1 : ℝ) * _ ≤ _ by norm_num)
      intro x hx
      simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, Set.mem_Ioc] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have : |1 - x ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      bound [Real.abs_cos_le_one]
    have hlim : Tendsto (fun n : ℕ ↦ Real.pi * ((a : ℝ) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).const_mul Real.pi
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        (Real.pi / 2) * cartwrightI n (Real.pi / 2) * ((a : ℝ) ^ n / (n.factorial : ℝ)) < 1 := by
      filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
      have hnonneg : 0 ≤ (a : ℝ) ^ n / (n.factorial : ℝ) := by positivity
      have hmul : (Real.pi / 2) * cartwrightI n (Real.pi / 2) ≤ Real.pi := by
        nlinarith [hI_le n, Real.pi_pos]
      exact (mul_le_mul_of_nonneg_right hmul hnonneg).trans_lt hn
    obtain ⟨n, hn_lt⟩ := hev_lt.exists
    obtain ⟨P, hdeg, hev⟩ := exists_even_poly_cartSinPoly n
    have hdeg_le : P.natDegree ≤ n := hdeg.trans (Nat.div_le_self n 2)
    let z : ℤ := ∑ i ∈ P.support, P.coeff i * a ^ i * (b : ℤ) ^ (n - i)
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hz_eq : P.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ n = (z : ℝ) := by
      conv_lhs => rw [← P.sum_monomial_eq]
      rw [eval₂_sum, Polynomial.sum, Finset.sum_mul, Int.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ n := (le_natDegree_of_mem_supp i hi).trans hdeg_le
      simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hpow : (b : ℝ) ^ n = (b : ℝ) ^ i * (b : ℝ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hik]
      rw [hpow]; field_simp [hb_ne]
    have hbridge :
        (z : ℝ) =
          (Real.pi / 2) * cartwrightI n (Real.pi / 2) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := by
      have hsin := cartSinPoly_eval_half_pi n
      rw [hev, hq_div] at hsin
      have hpow_pi :
          (Real.pi / 2) ^ (2 * n + 1) * (b : ℝ) ^ n = (Real.pi / 2) * (a : ℝ) ^ n := by
        calc
          (Real.pi / 2) ^ (2 * n + 1) * (b : ℝ) ^ n
            = (Real.pi / 2) * (((Real.pi / 2) ^ 2) ^ n * (b : ℝ) ^ n) := by
              rw [pow_succ', pow_mul]; ring
          _ = (Real.pi / 2) * (((a : ℝ) / (b : ℝ)) ^ n * (b : ℝ) ^ n) := by rw [hq_div]
          _ = (Real.pi / 2) * (a : ℝ) ^ n := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hb_ne)]
      rw [← hz_eq]
      calc
        P.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ n
          = ((n.factorial : ℝ) * P.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / (b : ℝ))) *
              (b : ℝ) ^ n / (n.factorial : ℝ) := by field_simp [hfac_ne]
        _ = (cartwrightI n (Real.pi / 2) * (Real.pi / 2) ^ (2 * n + 1)) *
              (b : ℝ) ^ n / (n.factorial : ℝ) := by rw [← hsin]
        _ = (Real.pi / 2) * cartwrightI n (Real.pi / 2) * ((a : ℝ) ^ n / (n.factorial : ℝ)) := by
            rw [mul_assoc (cartwrightI _ _), hpow_pi]; ring
    have hz_pos : (0 : ℝ) < (z : ℝ) := by
      rw [hbridge]; exact mul_pos (mul_pos Real.pi_div_two_pos (hI_pos n)) (by positivity)
    have hz_lt : (z : ℝ) < 1 := hbridge ▸ hn_lt
    norm_cast at hz_pos hz_lt
    omega
  have hpi : Real.pi ^ 2 = ((Real.pi / 2) ^ 2) * 4 := by ring
  rw [hpi]
  exact_mod_cast hq.mul_natCast (by decide : (4 : ℕ) ≠ 0)

/-- Counterexample to the individual-coprimality condition $(p_i, q) = 1$ in Theorem 5:
for $n = 2, m = 0, a = (2, 2)$, $I_0(2, 2) = -5/4 + \pi^2/6$, and by irrationality of $\pi^2$
there do not exist $p_1, p_2 \in \mathbb{Z}$ and $q > 0$ with $\gcd(|p_1|, q) = \gcd(|p_2|, q) = 1$
and $I_0(2, 2) = (p_1 + p_2 \zeta(2)) / q$. -/
theorem theorem5_individual_gcd_counterexample :
    genBeukersIntegral 0 ![2, 2] = -5 / 4 + Real.pi ^ 2 / 6 ∧
    ¬ ∃ (p₁ p₂ : ℤ) (q : ℕ), 0 < q ∧
      Nat.gcd p₁.natAbs q = 1 ∧ Nat.gcd p₂.natAbs q = 1 ∧
      genBeukersIntegral 0 ![2, 2] =
        ((p₁ : ℝ) + (p₂ : ℝ) * realHurwitzZeta 2 1) / (q : ℝ) := by
  have hz2 : realHurwitzZeta 2 1 = Real.pi ^ 2 / 6 := by
    rw [realHurwitzZeta_one (by decide : 2 ≤ 2)]; push_cast; exact Harmonic.riemannZeta_two_re
  have hval : genBeukersIntegral 0 ![2, 2] = -5 / 4 + Real.pi ^ 2 / 6 := by
    rw [← beukersIntegral2_eq_genBeukersIntegral, beukersIntegral2_diag 0 2]
    simp only [Nat.cast_zero, zero_add]
    rw [realHurwitzZeta_nat_add_one (by decide : 2 ≤ 2) 2]; push_cast
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [Harmonic.riemannZeta_two_re, h2, Harmonic.genHarmonic_natCast]
    have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 2, (1 : ℝ) / (k : ℝ) ^ (2 : ℕ)) = 5 / 4 := by
      have hIcc : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_pair (by decide)]; norm_num
    rw [hsum]; ring
  refine ⟨hval, ?_⟩
  rintro ⟨p₁, p₂, q, hq_pos, _, hg2, heq⟩
  rw [hval, hz2] at heq
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hlin : Real.pi ^ 2 * (2 * (q : ℝ) - 2 * (p₂ : ℝ)) = 15 * (q : ℝ) + 12 * (p₁ : ℝ) := by
    have hmul : 12 * ((q : ℝ) * (-5 / 4 + Real.pi ^ 2 / 6)) =
        12 * (q : ℝ) * (((p₁ : ℝ) + (p₂ : ℝ) * (Real.pi ^ 2 / 6)) / (q : ℝ)) := by
      simpa [mul_assoc] using congr_arg (fun x : ℝ ↦ 12 * (q : ℝ) * x) heq
    rw [mul_assoc (12 : ℝ), mul_div_cancel₀ _ hq_ne] at hmul; linarith
  have hp2_eq : p₂ = (q : ℤ) := by
    by_contra hne
    have hden_int : 2 * (q : ℤ) - 2 * p₂ ≠ 0 := by omega
    have hden_real : 2 * (q : ℝ) - 2 * (p₂ : ℝ) ≠ 0 := by exact_mod_cast hden_int
    let r0 : ℚ := (15 * (q : ℤ) + 12 * p₁ : ℚ) / (2 * (q : ℤ) - 2 * p₂ : ℚ)
    have hpi_rat : (r0 : ℝ) = Real.pi ^ 2 := by
      dsimp only [r0]; push_cast; rw [div_eq_iff hden_real]; exact hlin.symm
    exact irrational_pi_sq ⟨r0, hpi_rat⟩
  subst hp2_eq
  rw [Int.natAbs_natCast, Nat.gcd_self] at hg2
  subst hg2
  norm_num at hlin
  have h15 : (15 + 12 * p₁ : ℤ) = 0 := by exact_mod_cast hlin.symm
  omega

private lemma rat_den_dvd_of_dvd {x : ℚ} {D : ℕ} (hd : x.den ∣ D) :
    ∃ z : ℤ, (x : ℝ) * (D : ℝ) = (z : ℝ) := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨x.num * (k : ℤ), ?_⟩
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hq : x * (D : ℚ) = ((x.num * (k : ℤ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, hk]
    rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hden_ne]; push_cast; ring
  exact_mod_cast hq

private lemma rat_int_mul_den_dvd (z : ℤ) (x : ℚ) : ((z : ℚ) * x).den ∣ x.den := by
  refine Int.ofNat_dvd.mp (rat_den_dvd_of_mul_eq_int (z := z * x.num) ?_)
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  nth_rw 2 [← Rat.num_div_den x]
  push_cast; rw [mul_left_comm, mul_div_cancel₀ _ hden_ne]

private lemma rat_mul_den_dvd_mul (x y : ℚ) : (x * y).den ∣ x.den * y.den := by
  refine Int.ofNat_dvd.mp (rat_den_dvd_of_mul_eq_int (z := x.num * y.num) ?_)
  have hx_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hy_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  nth_rw 2 [← Rat.num_div_den x]
  nth_rw 2 [← Rat.num_div_den y]
  push_cast
  calc
    (x.den : ℚ) * (y.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ)))
      = ((x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ))) *
          ((y.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ))) := by ring
    _ = (x.num : ℚ) * (y.num : ℚ) := by rw [mul_div_cancel₀ _ hx_ne, mul_div_cancel₀ _ hy_ne]

private lemma rat_sum_den_dvd_lcm {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i).den ∣ s.lcm fun i ↦ (f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.lcm_insert]
    exact (rat_den_add_dvd_lcm _ _).trans
      (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (ih.trans (Nat.dvd_lcm_right _ _)))

private lemma exists_coprime_rational_zeta_of_den_dvd {kMax m : ℕ} {val : ℝ}
    {α₀ : ℚ} {α : Fin kMax → ℚ} {D : ℕ} (hD_pos : 0 < D)
    (hval : val = (α₀ : ℝ) + ∑ k : Fin kMax, (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1)
    (hd0 : α₀.den ∣ D) (hdk : ∀ k : Fin kMax, (α k).den ∣ D) :
    ∃ (p₀ : ℤ) (p : Fin kMax → ℤ) (q : ℕ), 0 < q ∧
      Nat.gcd (Nat.gcd p₀.natAbs (Finset.univ.gcd fun k ↦ (p k).natAbs)) q = 1 ∧
      val = ((p₀ : ℝ) + ∑ k : Fin kMax, (p k : ℝ) * realHurwitzZeta (m + 2 + k) 1) / (q : ℝ) ∧
      q ∣ D := by
  obtain ⟨z₀, hz₀⟩ := rat_den_dvd_of_dvd hd0
  choose z hz using fun k : Fin kMax ↦ rat_den_dvd_of_dvd (hdk k)
  let g : ℕ := Nat.gcd (Nat.gcd z₀.natAbs (Finset.univ.gcd fun k ↦ (z k).natAbs)) D
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_D hD_pos
  have hg_dvd_z0 : (g : ℤ) ∣ z₀ :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hg_dvd_zk : ∀ k : Fin kMax, (g : ℤ) ∣ z k := fun k ↦
    Int.natCast_dvd.mpr (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)).trans
      (Finset.gcd_dvd (Finset.mem_univ k)))
  let p₀ : ℤ := z₀ / (g : ℤ)
  let p : Fin kMax → ℤ := fun k ↦ z k / (g : ℤ)
  let q : ℕ := D / g
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hD_pos hg_dvd_D) hg_pos
  have hq_dvd : q ∣ D := Nat.div_dvd_of_dvd hg_dvd_D
  have hD_eq : D = g * q := (Nat.mul_div_cancel' hg_dvd_D).symm
  have hz0_eq : z₀ = (g : ℤ) * p₀ := (Int.mul_ediv_cancel' hg_dvd_z0).symm
  have hzk_eq : ∀ k : Fin kMax, z k = (g : ℤ) * p k := fun k ↦
    (Int.mul_ediv_cancel' (hg_dvd_zk k)).symm
  refine ⟨p₀, p, q, hq_pos, ?_, ?_, hq_dvd⟩
  · let G : ℕ := Nat.gcd (Nat.gcd p₀.natAbs (Finset.univ.gcd fun k ↦ (p k).natAbs)) q
    have hG_dvd_p0 : g * G ∣ z₀.natAbs := by
      have h1 : G ∣ p₀.natAbs := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      rw [hz0_eq, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_dvd_mul_left g h1
    have hG_dvd_pk : g * G ∣ Finset.univ.gcd fun k ↦ (z k).natAbs := by
      refine Finset.dvd_gcd fun k _ ↦ ?_
      have h1 : G ∣ (p k).natAbs :=
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)).trans
          (Finset.gcd_dvd (Finset.mem_univ k))
      rw [hzk_eq k, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_dvd_mul_left g h1
    have hG_dvd_D : g * G ∣ D := by
      rw [hD_eq]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)
    have hG_dvd_one : G ∣ 1 := by
      rw [← Nat.mul_dvd_mul_iff_left hg_pos, mul_one]
      exact Nat.dvd_gcd (Nat.dvd_gcd hG_dvd_p0 hG_dvd_pk) hG_dvd_D
    exact Nat.dvd_one.mp hG_dvd_one
  · have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [hval, eq_div_iff hq_ne]
    calc
      ((α₀ : ℝ) + ∑ k : Fin kMax, (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1) * (q : ℝ)
        = (((α₀ : ℝ) + ∑ k : Fin kMax, (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1) * (D : ℝ)) /
            (g : ℝ) := by
          rw [hD_eq, Nat.cast_mul, mul_div_assoc, mul_div_cancel_left₀ _ hg_ne]
      _ = ((z₀ : ℝ) + ∑ k : Fin kMax, (z k : ℝ) * realHurwitzZeta (m + 2 + k) 1) / (g : ℝ) := by
          congr 1; rw [add_mul, hz₀, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_right_comm, hz k]
      _ = ((g : ℝ) * ((p₀ : ℝ) + ∑ k : Fin kMax, (p k : ℝ) * realHurwitzZeta (m + 2 + k) 1)) /
            (g : ℝ) := by
          congr 1; simp_rw [hz0_eq, hzk_eq, Int.cast_mul, mul_assoc, ← Finset.mul_sum, ← mul_add]
          rfl
      _ = (p₀ : ℝ) + ∑ k : Fin kMax, (p k : ℝ) * realHurwitzZeta (m + 2 + k) 1 :=
          mul_div_cancel_left₀ _ hg_ne

/-- Theorem 5 (repaired sharp version): for all $n \ge 2$ and $m \in \mathbb{N}$,
$I_m(a_1, \dots, a_n)$ admits a jointly coprime representation
$(p_0 + \sum_{k=0}^{b_+ - 2} p_k \zeta(m + 2 + k)) / q$ whose denominator $q$ divides
$\mathrm{lcm}(1, \dots, c_1)^{n + m}$ when $r = 1$, and divides
$(b_+ - 1)! \, \mathrm{lcm}(1, \dots, c_r)^{m + b_+} \prod_{1 \le s < t \le r} (c_t - c_s)^{n - 1}$
when $r > 1$. -/
theorem genBeukersIntegral_rational_zeta_representation {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (a : Fin n → ℕ) :
    let r := sortedPoleCount a
    let c := sortedPoles a
    let b := sortedMults a
    let bMax := Finset.univ.sup b
    ∃ (p₀ : ℤ) (p : Fin (bMax - 1) → ℤ) (q : ℕ), 0 < q ∧
      Nat.gcd (Nat.gcd p₀.natAbs (Finset.univ.gcd fun k ↦ (p k).natAbs)) q = 1 ∧
      genBeukersIntegral m a =
        ((p₀ : ℝ) + ∑ k : Fin (bMax - 1), (p k : ℝ) * realHurwitzZeta (m + 2 + k) 1) / (q : ℝ) ∧
      (∀ (hr : r = 1), q ∣ (Nat.lcmUpto (c ⟨0, by omega⟩)) ^ (n + m)) ∧
      (∀ (hr : 1 < r),
        q ∣ (bMax - 1).factorial * (Nat.lcmUpto (c ⟨r - 1, by omega⟩)) ^ (m + bMax) *
          ∏ s : Fin r, ∏ t ∈ Finset.univ.filter (s < ·), (c t - c s) ^ (n - 1)) := by
  dsimp only
  set r : ℕ := sortedPoleCount a with hr_def
  set c : Fin r → ℕ := sortedPoles a
  set b : Fin r → ℕ := sortedMults a
  set bMax : ℕ := Finset.univ.sup b
  have hr1 : 1 ≤ r := one_le_sortedPoleCount (by omega) a
  by_cases hr_eq : r = 1
  · have hb_sum := sum_sortedMults_eq a
    have hb0 : b ⟨0, by omega⟩ = n := by
      have huniv : (Finset.univ : Finset (Fin r)) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_univ, true_iff, Finset.mem_singleton, Fin.ext_iff]; omega
      change ∑ i : Fin r, b i = n at hb_sum
      rw [huniv, Finset.sum_singleton] at hb_sum; exact hb_sum
    have hbMax_eq : bMax = n := by
      apply le_antisymm
      · exact Finset.sup_le fun i _ ↦ by
          have hi : i = ⟨0, by omega⟩ := by ext; simp; omega
          rw [hi, hb0]
      · rw [← hb0]; exact Finset.le_sup (Finset.mem_univ _)
    let c₀ : ℕ := c ⟨0, by omega⟩
    let k₀ : Fin (bMax - 1) := ⟨n - 2, by omega⟩
    let α₀ : ℚ := -(((m + n - 1).choose m : ℚ) * genHarmonicRat (n + m) c₀)
    let α : Fin (bMax - 1) → ℚ := fun k ↦
      if k = k₀ then ((m + n - 1).choose m : ℚ) else 0
    have hval : genBeukersIntegral m a =
        (α₀ : ℝ) + ∑ k : Fin (bMax - 1), (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1 := by
      rw [genBeukersIntegral_eq_of_one hn m hr_eq,
        realHurwitzZeta_nat_add_one (by omega : 2 ≤ n + m) c₀]
      have hsum :
          (∑ k : Fin (bMax - 1), (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1) =
            ((m + n - 1).choose m : ℝ) * realHurwitzZeta (n + m) 1 := by
        have hterm : ∀ k : Fin (bMax - 1),
            (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1 =
              if k = k₀ then ((m + n - 1).choose m : ℝ) * realHurwitzZeta (n + m) 1 else 0 := by
          intro k; dsimp only [α]; split_ifs with hk
          · subst hk; have hexp : m + 2 + k₀.1 = n + m := by dsimp [k₀]; omega
            rw [hexp]; simp only [Rat.cast_natCast]
          · simp
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp
      rw [hsum, realHurwitzZeta_one (by omega : 2 ≤ n + m)]
      simp only [α₀, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, cast_real_genHarmonicRat]
      ring
    let D : ℕ := (Nat.lcmUpto c₀) ^ (n + m)
    have hD_pos : 0 < D := pow_pos (Nat.lcmUpto_pos c₀) _
    have hd0 : α₀.den ∣ D := by
      rw [Rat.neg_den]
      exact (rat_int_mul_den_dvd ((m + n - 1).choose m : ℤ) _).trans
        (genHarmonicRat_den_dvd (n + m) c₀)
    have hdk : ∀ k : Fin (bMax - 1), (α k).den ∣ D := by
      intro k; dsimp only [α]; split_ifs <;> simp
    obtain ⟨p₀, p, q, hq_pos, hgcd, hrep, hqdvd⟩ :=
      exists_coprime_rational_zeta_of_den_dvd hD_pos hval hd0 hdk
    refine ⟨p₀, p, q, hq_pos, hgcd, hrep, fun _ ↦ hqdvd, fun hr_gt ↦ ?_⟩
    rw [← hr_def] at hr_gt; omega
  · have hr2 : 2 ≤ r := by omega
    have hc : StrictMono c := strictMono_sortedPoles a
    have hb : ∀ i : Fin r, 1 ≤ b i := one_le_sortedMults a
    have hbMax_pos : 1 ≤ bMax := (hb ⟨0, by omega⟩).trans (Finset.le_sup (Finset.mem_univ _))
    let last : Fin r := ⟨r - 1, by omega⟩
    let α₀ : ℚ :=
      (∑ i ∈ Finset.Iio last, inhomPfdCoeffRat c b i 1 *
        (genHarmonicRat (m + 1) (c last) - genHarmonicRat (m + 1) (c i))) -
      ∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
        ((m + j - 1).choose m : ℚ) * inhomPfdCoeffRat c b i j * genHarmonicRat (j + m) (c i)
    let α : Fin (bMax - 1) → ℚ := fun k ↦
      ∑ i : Fin r, if k.1 + 2 ≤ b i then
        ((m + (k.1 + 2) - 1).choose m : ℚ) * inhomPfdCoeffRat c b i (k.1 + 2)
      else 0
    have hval : genBeukersIntegral m a =
        (α₀ : ℝ) + ∑ k : Fin (bMax - 1), (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1 := by
      rw [genBeukersIntegral_eq_of_two_le hn m hr2]
      have hhz (i : Fin r) (j : ℕ) (hj : j ∈ Finset.Icc 2 (b i)) :
          realHurwitzZeta (j + m) ((c i : ℝ) + 1) =
            realHurwitzZeta (j + m) 1 - (genHarmonicRat (j + m) (c i) : ℝ) := by
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [realHurwitzZeta_nat_add_one (by omega : 2 ≤ j + m) (c i),
          realHurwitzZeta_one (by omega : 2 ≤ j + m), cast_real_genHarmonicRat]
      have hrew_j :
          (∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
            ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
              realHurwitzZeta (j + m) ((c i : ℝ) + 1)) =
          (∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
            ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
              realHurwitzZeta (j + m) 1) -
          (∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
            ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
              (genHarmonicRat (j + m) (c i) : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hhz i j hj, mul_sub]
      rw [hrew_j]
      have hzeta_sum :
          (∑ i : Fin r, ∑ j ∈ Finset.Icc 2 (b i),
            ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
              realHurwitzZeta (j + m) 1) =
          ∑ k : Fin (bMax - 1), (α k : ℝ) * realHurwitzZeta (m + 2 + k) 1 := by
        have hinner_k (i : Fin r) :
            (∑ j ∈ Finset.Icc 2 (b i),
              ((m + j - 1).choose m : ℝ) * (inhomPfdCoeffRat c b i j : ℝ) *
                realHurwitzZeta (j + m) 1) =
            ∑ k : Fin (bMax - 1),
              (if k.1 + 2 ≤ b i then
                ((m + (k.1 + 2) - 1).choose m : ℝ) *
                  (inhomPfdCoeffRat c b i (k.1 + 2) : ℝ) *
                  realHurwitzZeta (m + 2 + k) 1
              else 0) := by
          have hbi_le : b i ≤ bMax := Finset.le_sup (Finset.mem_univ i)
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j hj ↦ (⟨j - 2, by
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩; omega⟩ : Fin (bMax - 1)))
            (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
          · rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · rcases Finset.mem_Icc.mp hj₁ with ⟨h1, _⟩
            rcases Finset.mem_Icc.mp hj₂ with ⟨h2, _⟩
            have hv := congr_arg Fin.val h; dsimp only at hv; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨k.1 + 2, Finset.mem_Icc.mpr ⟨by omega, hk⟩, ?_⟩; ext; simp
          · rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
            have hsub : j - 2 + 2 = j := Nat.sub_add_cancel hj1
            have hexp : m + 2 + (j - 2) = j + m := by omega
            simp [hsub, hexp]
        simp_rw [hinner_k]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [α, Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hzeta_sum]
      simp only [α₀, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
        cast_real_genHarmonicRat]
      ring
    let D_coeff : ℕ := (bMax - 1).factorial *
      ∏ s : Fin r, ∏ t ∈ Finset.univ.filter (s < ·), (c t - c s) ^ (n - 1)
    let D_harm : ℕ := (Nat.lcmUpto (c last)) ^ (m + bMax)
    let D : ℕ := D_coeff * D_harm
    have hD_coeff_pos : 0 < D_coeff := Nat.mul_pos (Nat.factorial_pos _)
      (Finset.prod_pos fun s _ ↦ Finset.prod_pos fun t ht ↦
        pow_pos (Nat.sub_pos_of_lt (hc (Finset.mem_filter.mp ht).2)) _)
    have hD_pos : 0 < D := Nat.mul_pos hD_coeff_pos (pow_pos (Nat.lcmUpto_pos _) _)
    have hcoeff_dvd : ∀ (i : Fin r) {j : ℕ}, 1 ≤ j → j ≤ b i →
        (inhomPfdCoeffRat c b i j).den ∣ D_coeff := fun i {j} hj1 hj2 ↦
      inhomPfdCoeffRat_den_dvd_global hc hb (sum_sortedMults_eq a)
        (fun l ↦ Finset.le_sup (Finset.mem_univ l)) i hj1 hj2
    have hd0 : α₀.den ∣ D := by
      dsimp only [α₀]; rw [sub_eq_add_neg]
      refine (rat_den_add_dvd_lcm _ _).trans (Nat.lcm_dvd ?_ ?_)
      · refine (rat_sum_den_dvd_lcm _ _).trans (Finset.lcm_dvd fun i hi ↦ ?_)
        have hil : i < last := Finset.mem_Iio.mp hi
        have hc_le : c i ≤ c last := hc.monotone hil.le
        have h1 : (inhomPfdCoeffRat c b i 1).den ∣ D_coeff := hcoeff_dvd i le_rfl (hb i)
        have h2 : (genHarmonicRat (m + 1) (c last) - genHarmonicRat (m + 1) (c i)).den ∣
            D_harm :=
          (genHarmonicRat_sub_den_dvd (m := m + 1) hc_le).trans (pow_dvd_pow _ (by omega))
        exact (rat_mul_den_dvd_mul _ _).trans (Nat.mul_dvd_mul h1 h2)
      · rw [Rat.neg_den]
        refine (rat_sum_den_dvd_lcm _ _).trans (Finset.lcm_dvd fun i _ ↦ ?_)
        refine (rat_sum_den_dvd_lcm _ _).trans (Finset.lcm_dvd fun j hj ↦ ?_)
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        have hbi_le : b i ≤ bMax := Finset.le_sup (Finset.mem_univ i)
        have hil : i ≤ last := by rw [Fin.le_def]; dsimp [last]; have := i.isLt; omega
        have hc_le : c i ≤ c last := hc.monotone hil
        have h1 : (((m + j - 1).choose m : ℚ) * inhomPfdCoeffRat c b i j).den ∣ D_coeff :=
          (rat_int_mul_den_dvd ((m + j - 1).choose m : ℤ) _).trans (hcoeff_dvd i (by omega) hj2)
        have h2 : (genHarmonicRat (j + m) (c i)).den ∣ D_harm :=
          (genHarmonicRat_den_dvd (j + m) (c i)).trans
            ((pow_dvd_pow_of_dvd (Nat.lcmUpto_dvd_lcmUpto hc_le) _).trans
              (pow_dvd_pow _ (by omega)))
        exact (rat_mul_den_dvd_mul _ _).trans (Nat.mul_dvd_mul h1 h2)
    have hdk : ∀ k : Fin (bMax - 1), (α k).den ∣ D := by
      intro k; refine (rat_sum_den_dvd_lcm _ _).trans (Finset.lcm_dvd fun i _ ↦ ?_)
      split_ifs with hk
      · exact ((rat_int_mul_den_dvd ((m + (k.1 + 2) - 1).choose m : ℤ) _).trans
          (hcoeff_dvd i (by omega) hk)).trans (dvd_mul_right _ _)
      · simp
    obtain ⟨p₀, p, q, hq_pos, hgcd, hrep, hqdvd⟩ :=
      exists_coprime_rational_zeta_of_den_dvd hD_pos hval hd0 hdk
    refine ⟨p₀, p, q, hq_pos, hgcd, hrep, fun hr1' ↦ by rw [← hr_def] at hr1'; omega, fun _ ↦ ?_⟩
    have hD_rew : D = (bMax - 1).factorial *
        (Nat.lcmUpto (c ⟨r - 1, by omega⟩)) ^ (m + bMax) *
        ∏ s : Fin r, ∏ t ∈ Finset.univ.filter (s < ·), (c t - c s) ^ (n - 1) := by
      dsimp only [D, D_coeff, D_harm, last]; ring
    rwa [← hD_rew]

/-! ### 5. Section 4 Polynomial Combination Corollary -/

/-- Section 4 polynomial combination corollary (lines 675–678): for any integer polynomials
$P, Q \in \mathbb{Z}[X]$, there exist rational numbers $\alpha, \beta \in \mathbb{Q}$ such that
$-\int_{(0,1)^2} \frac{\log^3(x y)\, P(x) Q(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y =
\alpha \zeta(5) + \beta$. -/
theorem integral_log_cube_poly_pair (P Q : Polynomial ℤ) :
    ∃ α β : ℚ,
      -∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
        (Real.log (p.1 * p.2)) ^ 3 *
          ((P.map (Int.castRingHom ℝ)).eval p.1) *
          ((Q.map (Int.castRingHom ℝ)).eval p.2) / (1 - p.1 * p.2) =
        (α : ℝ) * realHurwitzZeta 5 1 + (β : ℝ) := by
  let α : ℚ :=
    ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
      if i = j then 24 * (P.coeff i : ℚ) * (Q.coeff j : ℚ) else 0
  let β : ℚ :=
    ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
      (P.coeff i : ℚ) * (Q.coeff j : ℚ) *
        (if i = j then -24 * genHarmonicRat 5 i
        else if i < j then 6 * (genHarmonicRat 4 j - genHarmonicRat 4 i) / ((j : ℚ) - (i : ℚ))
        else 6 * (genHarmonicRat 4 i - genHarmonicRat 4 j) / ((i : ℚ) - (j : ℚ)))
  refine ⟨α, β, ?_⟩
  let s : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
  let term : ℕ → ℕ → ℝ × ℝ → ℝ := fun i j p ↦
    ((P.coeff i : ℝ) * (Q.coeff j : ℝ)) *
      ((Real.log (p.1 * p.2)) ^ 3 * p.1 ^ i * p.2 ^ j / (1 - p.1 * p.2))
  have hpoint :
      (∫ p in s,
        (Real.log (p.1 * p.2)) ^ 3 *
          ((P.map (Int.castRingHom ℝ)).eval p.1) *
          ((Q.map (Int.castRingHom ℝ)).eval p.2) / (1 - p.1 * p.2)) =
      ∫ p in s,
        ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
          term i j p := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ ?_
    have hP : (P.map (Int.castRingHom ℝ)).eval p.1 =
        ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * p.1 ^ i := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]; simp
    have hQ : (Q.map (Int.castRingHom ℝ)).eval p.2 =
        ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℝ) * p.2 ^ j := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]; simp
    rw [hP, hQ]
    calc
      (Real.log (p.1 * p.2)) ^ 3 *
          (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * p.1 ^ i) *
          (∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℝ) * p.2 ^ j) /
          (1 - p.1 * p.2)
        = ((∑ i ∈ Finset.range (P.natDegree + 1),
            (Real.log (p.1 * p.2)) ^ 3 * ((P.coeff i : ℝ) * p.1 ^ i)) *
          (∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℝ) * p.2 ^ j)) /
            (1 - p.1 * p.2) := by
          congr 1; congr 1; rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
            term i j p := by
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [term]; ring
  rw [hpoint, integral_finsetSum (Finset.range (P.natDegree + 1)) fun i _ ↦
    integrable_finsetSum (Finset.range (Q.natDegree + 1)) fun j _ ↦
      (integrableOn_beukersIntegral2 3 i j).const_mul _]
  have hinner_int (i : ℕ) :
      -(∫ p in s, ∑ j ∈ Finset.range (Q.natDegree + 1), term i j p) =
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          -(((P.coeff i : ℝ) * (Q.coeff j : ℝ)) * (-6 * beukersIntegral2 3 i j)) := by
    rw [integral_finsetSum (Finset.range (Q.natDegree + 1)) fun j _ ↦
      (integrableOn_beukersIntegral2 3 i j).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hint_eq :
        (∫ p in s, (Real.log (p.1 * p.2)) ^ 3 * p.1 ^ i * p.2 ^ j / (1 - p.1 * p.2)) =
          -6 * beukersIntegral2 3 i j := by
      have hcongr :
          (∫ p in s, (Real.log (p.1 * p.2)) ^ 3 * p.1 ^ i * p.2 ^ j / (1 - p.1 * p.2)) =
            ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
              p.1 ^ i * p.2 ^ j * (Real.log (p.1 * p.2)) ^ 3 / (1 - p.1 * p.2) :=
        setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by ring
      rw [hcongr, beukersIntegral2_def, ← mul_assoc]
      have hnum : (-6 : ℝ) * ((-1 : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ)) = 1 := by
        simp only [Nat.factorial, Nat.succ_eq_add_one]; norm_num
      rw [hnum, one_mul]
      exact hcongr.symm
    change ∫ p in s, ((P.coeff i : ℝ) * (Q.coeff j : ℝ)) *
      ((Real.log (p.1 * p.2)) ^ 3 * p.1 ^ i * p.2 ^ j / (1 - p.1 * p.2)) = _
    rw [integral_const_mul, hint_eq]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ ↦ hinner_int i]
  have hpair (i j : ℕ) :
      -(((P.coeff i : ℝ) * (Q.coeff j : ℝ)) * (-6 * beukersIntegral2 3 i j)) =
        ((if i = j then 24 * (P.coeff i : ℝ) * (Q.coeff j : ℝ) else 0) * realHurwitzZeta 5 1) +
        ((P.coeff i : ℝ) * (Q.coeff j : ℝ) *
          (if i = j then -24 * (genHarmonicRat 5 i : ℝ)
          else if i < j then
            6 * ((genHarmonicRat 4 j : ℝ) - (genHarmonicRat 4 i : ℝ)) / ((j : ℝ) - (i : ℝ))
          else
            6 * ((genHarmonicRat 4 i : ℝ) - (genHarmonicRat 4 j : ℝ)) / ((i : ℝ) - (j : ℝ)))) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := hij.ne
      simp only [hne, ↓reduceIte, hij, zero_mul, zero_add]
      rw [beukersIntegral2_of_lt 3 hij, cast_real_genHarmonicRat, cast_real_genHarmonicRat]
      ring
    · simp only [↓reduceIte]
      rw [beukersIntegral2_diag 3 i, realHurwitzZeta_nat_add_one (by decide : 2 ≤ 5) i,
        realHurwitzZeta_one (by decide : 2 ≤ 5), cast_real_genHarmonicRat]
      ring
    · have hne : i ≠ j := hji.ne'
      have hnotlt : ¬(i < j) := not_lt.mpr hji.le
      simp only [hne, ↓reduceIte, hnotlt, zero_mul, zero_add]
      rw [beukersIntegral2_comm 3 i j, beukersIntegral2_of_lt 3 hji,
        cast_real_genHarmonicRat, cast_real_genHarmonicRat]
      ring
  simp_rw [hpair, Finset.sum_add_distrib]
  simp only [α, β, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_neg,
    Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_zero,
    Rat.cast_ofNat, Finset.sum_mul]

end Papers.arxiv_2101_11396
