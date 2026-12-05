module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, Yuan Zhang, "Weighted
   Sylvester sums on the Frobenius set", arXiv:2105.08274, https://arxiv.org/abs/2105.08274.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_08274.Defs
public import PaperLib.NumberTheory.NumericalSemigroup.HilbertSeries
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.NumberTheory.NumericalSemigroup.Apery
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gap Generating Polynomial, Derivative Expansions, and Brown–Shiue Identity

This module formalizes the representation-count generating polynomial $f(x)$, the bridge to
canonical numerical-semigroup gap polynomials and gap power sums (including Sylvester's 1884
formula for $S_0^{(1)}(a, b)$), the Stirling-number derivative formulas for $S_m^{(\lambda)}(a, b)$
($m \ge 1$, with specializations for $m = 1, \dots, 5$), and Lemma 1 (the Brown–Shiue rational
identity $f(x) = g(x) / h(x)$) together with Section 2–3 derivative identities from Komatsu and
Zhang (`arXiv:2105.08274v1`, lines 87, 123–164, and 211–245).

## Main declarations

- `repCount`, `sylvesterGapPoly`, `brownShiueNumPoly`, `brownShiueDenPoly`: representation count
  $r(n)$, gap generating polynomial $f(X)$, and Brown–Shiue polynomials $g(X), h(X)$ (with
  definitional lemmas `brownShiueNumPoly_def`, `brownShiueDenPoly_def`)
- `sylvesterGapPoly_eq_gapPolynomial`, `sylvesterSum_one_eq_gapPowerSum`, `sylvesterSum_zero_one`:
  bridges to `AddSubmonoid.gapPolynomial` and `AddSubmonoid.gapPowerSum` and Sylvester's formula
  $S_0^{(1)}(a, b) = (a - 1)(b - 1)/2$
- `sylvesterSum_eq_sum_stirlingSecond_mul_derivative`, `sylvesterSum_one_eq_deriv`,
  `sylvesterSum_two_eq_deriv`, `sylvesterSum_three_eq_deriv`, `sylvesterSum_four_eq_deriv`,
  `sylvesterSum_five_eq_deriv`: derivative expressions for $S_m^{(\lambda)}(a, b)$
- `brownShiue_poly_identity`, `eval_sylvesterGapPoly_eq_div`, `cleared_sylvesterGapPoly_eq`:
  Brown–Shiue polynomial, evaluated rational, and cleared-denominator identities (``)
- `eval_brownShiueNumPoly_eq_sum`, `eval_derivative_brownShiueDenPoly`,
  `eval_iterate_two_derivative_of_mul_eq`: evaluated Brown–Shiue sum form for $g(\lambda)$,
  derivative formula for $h'(\lambda)$, and second-derivative quotient rule for $f''(x)$

## Source correspondence

- `main.tex`, Section 1 (line 87), Section 2 (lines 123–164), and
  Section 3 (lines 211–245):
  - Sylvester 1884 formula for $S_0^{(1)}(a, b)$ (line 87): `sylvesterSum_zero_one` (via
    `sylvesterGapPoly_eq_gapPolynomial` and `sylvesterSum_one_eq_gapPowerSum`)
  - Definition of $f(x)$ and $r(n)$ (lines 125–132): `repCount`, `sylvesterGapPoly`,
    `repCount_le_one_of_lt_mul`, `sylvesterSum_one_eq_deriv`
  - `Lemma \ref{lem-bs}` (lines 135–144): `brownShiueNumPoly`, `brownShiueDenPoly`,
    `brownShiueNumPoly_def`, `brownShiueDenPoly_def`, `brownShiue_poly_identity`,
    `eval_sylvesterGapPoly_eq_div`, `eval_brownShiueNumPoly_eq_sum`
  - Evaluated $h(\lambda)$, $h'(\lambda)$, and $g(\lambda)$ (lines 148, 151–154, 157):
    `eval_brownShiueDenPoly`, `eval_derivative_brownShiueDenPoly`, `eval_brownShiueNumPoly`,
    `cleared_sylvesterGapPoly_eq`
  - Second-derivative quotient rule (line 212): `eval_iterate_two_derivative_of_mul_eq`
  - Higher-power derivative expressions (lines 221, 242–244):
    `sylvesterSum_eq_sum_stirlingSecond_mul_derivative`, `sylvesterSum_two_eq_deriv`,
    `sylvesterSum_three_eq_deriv`, `sylvesterSum_four_eq_deriv`, `sylvesterSum_five_eq_deriv`

## Formalization Notes

- `main.tex` line 212 (`arXiv:2105.08274v1`): the second term in the
  display for $f''(x)$ prints $2 g'(x) h'(x) + h(x)''(x)$ instead of
  $2 g'(x) h'(x) + g(x) h''(x)$. `eval_iterate_two_derivative_of_mul_eq` formalizes the corrected
  quotient rule for $f''(x)$.
-/

@[expose] public section

namespace Papers.arxiv_2105_08274

open Finset Polynomial

section GapPolynomial

/-- The number $r(n)$ of representations of $n$ in the form $s a + t b$ with
$s, t \in \mathbb{N}$. -/
def repCount (a b n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 * a + p.2 * b = n).card

/-- Definitional formula for `repCount`. -/
theorem repCount_def (a b n : ℕ) :
    repCount a b n =
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 * a + p.2 * b = n).card :=
  rfl

/-- For positive $a, b$, `repCount a b n = 0` holds if and only if $n \in \mathrm{NR}(a, b)$. -/
theorem repCount_eq_zero_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    repCount a b n = 0 ↔ n ∈ nonrepresentableSet a b := by
  rw [repCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    mem_nonrepresentableSet_iff_not_exists]
  constructor
  · intro h ⟨x, y, hxy⟩
    have hx : x < n + 1 := by nlinarith
    have hy : y < n + 1 := by nlinarith
    have hmem : (x, y) ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩
    exact h hmem hxy
  · intro hn p _ hp
    exact hn ⟨p.1, p.2, hp⟩

/-- For coprime positive integers $a, b$ and $0 \le n < a b$, $n$ has at most one representation
$n = s a + t b$ with $s, t \in \mathbb{N}$. -/
theorem repCount_le_one_of_lt_mul {a b : ℕ} (hcop : a.Coprime b) (ha : 0 < a)
    {n : ℕ} (hn : n < a * b) :
    repCount a b n ≤ 1 := by
  rw [repCount_def, Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  rw [Finset.mem_filter] at hp₁ hp₂
  rcases p₁ with ⟨s₁, t₁⟩
  rcases p₂ with ⟨s₂, t₂⟩
  dsimp at hp₁ hp₂
  have hs₁ : s₁ < b := by nlinarith
  have hs₂ : s₂ < b := by nlinarith
  have ht₁ : t₁ < a := by nlinarith
  have ht₂ : t₂ < a := by nlinarith
  have ht_eq : t₁ = t₂ := by
    rcases le_total t₁ t₂ with hle | hle
    · have hmul : (t₂ - t₁) * b = (s₁ - s₂) * a := by
        zify [hle]
        have hsle : s₂ ≤ s₁ := by nlinarith
        zify [hsle]
        linarith [hp₁.2, hp₂.2]
      have hdvd : a ∣ (t₂ - t₁) * b := ⟨s₁ - s₂, by rw [hmul, mul_comm]⟩
      have hdvd_t : a ∣ t₂ - t₁ := hcop.dvd_of_dvd_mul_right hdvd
      obtain ⟨k, hk⟩ := hdvd_t
      have hlt_a : a * k < a := by omega
      have hk0 : k = 0 := by nlinarith
      simp only [hk0, mul_zero] at hk
      omega
    · have hmul : (t₁ - t₂) * b = (s₂ - s₁) * a := by
        zify [hle]
        have hsle : s₁ ≤ s₂ := by nlinarith
        zify [hsle]
        linarith [hp₁.2, hp₂.2]
      have hdvd : a ∣ (t₁ - t₂) * b := ⟨s₂ - s₁, by rw [hmul, mul_comm]⟩
      have hdvd_t : a ∣ t₁ - t₂ := hcop.dvd_of_dvd_mul_right hdvd
      obtain ⟨k, hk⟩ := hdvd_t
      have hlt_a : a * k < a := by omega
      have hk0 : k = 0 := by nlinarith
      simp only [hk0, mul_zero] at hk
      omega
  have hs_eq : s₁ = s₂ := by nlinarith [hp₁.2, hp₂.2]
  exact Prod.ext hs_eq ht_eq

/-- For coprime $a, b > 1$ and $a b - a - b < n < a b$, $r(n) = 1$. -/
theorem repCount_eq_one_of_gt_frobenius {a b : ℕ} (hcop : a.Coprime b) (ha : 1 < a) (hb : 1 < b)
    {n : ℕ} (hgt : a * b - a - b < n) (hlt : n < a * b) :
    repCount a b n = 1 := by
  have hle := repCount_le_one_of_lt_mul hcop (by omega) hlt
  have hne0 : repCount a b n ≠ 0 := fun h0 ↦
    notMem_nonrepresentableSet_of_gt_frobenius hcop ha hb hgt
      ((repCount_eq_zero_iff (by omega) (by omega) n).mp h0)
  omega

/-- The gap generating polynomial
$$f(X) := \sum_{n=0}^{a b - a - b} \bigl(1 - r(n)\bigr) X^n \in R[X].$$ -/
noncomputable def sylvesterGapPoly (a b : ℕ) (R : Type*) [Ring R] : R[X] :=
  ∑ n ∈ Finset.range (a * b - a - b + 1),
    Polynomial.C ((1 : R) - (repCount a b n : R)) * Polynomial.X ^ n

/-- Definitional formula for `sylvesterGapPoly`. -/
theorem sylvesterGapPoly_def (a b : ℕ) (R : Type*) [Ring R] :
    sylvesterGapPoly a b R =
      ∑ n ∈ Finset.range (a * b - a - b + 1),
        Polynomial.C ((1 : R) - (repCount a b n : R)) * Polynomial.X ^ n := rfl

/-- Over any ring $R$, `sylvesterGapPoly a b R` equals $\sum_{n \in \mathrm{NR}(a, b)} X^n$ for all
coprime positive integers $a, b$. -/
theorem sylvesterGapPoly_eq_sum_nonrepresentable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (R : Type*) [Ring R] :
    sylvesterGapPoly a b R = ∑ n ∈ nonrepresentableFinset hcop, (Polynomial.X : R[X]) ^ n := by
  classical
  rcases eq_or_ne a 1 with rfl | ha1
  · have hr0 : repCount 1 b 0 = 1 := by
      unfold repCount
      rw [Finset.card_eq_one]
      refine ⟨(0, 0), ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, zero_add, Nat.lt_one_iff,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, _⟩; exact ⟨hx, hy⟩
      · rintro ⟨rfl, rfl⟩; simp
    simp [sylvesterGapPoly_def, hr0]
  rcases eq_or_ne b 1 with rfl | hb1
  · have hr0 : repCount a 1 0 = 1 := by
      unfold repCount
      rw [Finset.card_eq_one]
      refine ⟨(0, 0), ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, zero_add, Nat.lt_one_iff,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, _⟩; exact ⟨hx, hy⟩
      · rintro ⟨rfl, rfl⟩; simp
    simp [sylvesterGapPoly_def, hr0]
  have ha' : 1 < a := by omega
  have hb' : 1 < b := by omega
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hfab : a * b - a - b < a * b := by omega
  rw [sylvesterGapPoly_def]
  have hsub : nonrepresentableFinset hcop ⊆ Finset.range (a * b - a - b + 1) := by
    intro n hn
    rw [mem_nonrepresentableFinset_iff] at hn
    rw [Finset.mem_range]
    by_contra hgt
    exact notMem_nonrepresentableSet_of_gt_frobenius hcop ha' hb' (by omega) hn
  symm
  calc
    (∑ n ∈ nonrepresentableFinset hcop, (Polynomial.X : R[X]) ^ n)
        = ∑ n ∈ nonrepresentableFinset hcop,
            Polynomial.C ((1 : R) - (repCount a b n : R)) * (Polynomial.X : R[X]) ^ n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [mem_nonrepresentableFinset_iff] at hn
          have hr0 : repCount a b n = 0 := (repCount_eq_zero_iff ha hb n).mpr hn
          simp [hr0]
    _ = ∑ n ∈ Finset.range (a * b - a - b + 1),
          Polynomial.C ((1 : R) - (repCount a b n : R)) * (Polynomial.X : R[X]) ^ n := by
          refine Finset.sum_subset hsub fun n hn hnot ↦ ?_
          rw [Finset.mem_range] at hn
          rw [mem_nonrepresentableFinset_iff] at hnot
          have hr_le : repCount a b n ≤ 1 := repCount_le_one_of_lt_mul hcop ha (by omega)
          have hr_ne : repCount a b n ≠ 0 := fun h0 ↦ hnot ((repCount_eq_zero_iff ha hb n).mp h0)
          have hr1 : repCount a b n = 1 := by omega
          simp [hr1]

/-- For coprime positive integers $a, b$, `sylvesterGapPoly a b R` coincides with the canonical
numerical-semigroup gap polynomial of $\langle a, b \rangle$. -/
theorem sylvesterGapPoly_eq_gapPolynomial {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (R : Type*) [Ring R] :
    sylvesterGapPoly a b R = (AddSubmonoid.closure ({a, b} : Set ℕ)).gapPolynomial R := by
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  rw [sylvesterGapPoly_eq_sum_nonrepresentable ha hb hcop R,
    AddSubmonoid.gapPolynomial_of_isNumericalSemigroup R hS]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp [mem_nonrepresentableFinset_iff, nonrepresentableSet_def]

/-- At $\lambda = 1$, the weighted Sylvester sum `sylvesterSum hcop (1 : R) m` equals the cast of
the canonical numerical-semigroup $m$-th gap power sum of $\langle a, b \rangle$. -/
theorem sylvesterSum_one_eq_gapPowerSum {a b : ℕ} (hcop : a.Coprime b)
    (R : Type*) [Semiring R] (m : ℕ) :
    sylvesterSum hcop (1 : R) m =
      ((AddSubmonoid.closure ({a, b} : Set ℕ)).gapPowerSum m : R) := by
  have hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  rw [sylvesterSum_def, AddSubmonoid.gapPowerSum_eq_sum hS m, Nat.cast_sum]
  refine Finset.sum_congr ?_ fun n _ ↦ by simp
  ext n
  simp [mem_nonrepresentableFinset_iff, nonrepresentableSet_def]

/-- Sylvester's formula for the number of nonrepresentable integers:
$S_0^{(1)}(a, b) = (a - 1)(b - 1) / 2$ for coprime positive integers $a, b$. -/
theorem sylvesterSum_zero_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (R : Type*) [Semiring R] :
    sylvesterSum hcop (1 : R) 0 = (((a - 1) * (b - 1) / 2 : ℕ) : R) := by
  rw [sylvesterSum_one_eq_gapPowerSum hcop R 0,
    AddSubmonoid.gapPowerSum_zero_closure_pair ha hb hcop]

/-- Evaluating the $k$-th iterated derivative of `sylvesterGapPoly a b R` at $\lambda$ yields
$\sum_{n \in \mathrm{NR}(a, b)} n^{\underline{k}} \lambda^{n - k}$. -/
theorem eval_iterate_derivative_sylvesterGapPoly {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) (k : ℕ) :
    ((Polynomial.derivative^[k]) (sylvesterGapPoly a b R)).eval lam =
      ∑ n ∈ nonrepresentableFinset hcop, (n.descFactorial k : R) * lam ^ (n - k) := by
  rw [sylvesterGapPoly_eq_sum_nonrepresentable ha hb hcop R]
  have hiter :
      (Polynomial.derivative^[k])
          (∑ n ∈ nonrepresentableFinset hcop, (Polynomial.X : R[X]) ^ n) =
        ∑ n ∈ nonrepresentableFinset hcop,
          (Polynomial.derivative^[k]) ((Polynomial.X : R[X]) ^ n) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
  rw [hiter, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- Higher-power derivative formula for weighted Sylvester sums: for every $m \ge 1$,
$$S_m^{(\lambda)}(a, b)
  = \sum_{k=1}^m \genfrac{\{}{\}}{0pt}{}{m}{k} \lambda^{k-1} f^{(k)}(\lambda).$$ -/
theorem sylvesterSum_eq_sum_stirlingSecond_mul_derivative {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) {m : ℕ} (hm : 0 < m) :
    sylvesterSum hcop lam m =
      ∑ k ∈ Finset.Ico 1 (m + 1),
        (Nat.stirlingSecond m k : R) * lam ^ (k - 1) *
          ((Polynomial.derivative^[k]) (sylvesterGapPoly a b R)).eval lam := by
  simp_rw [eval_iterate_derivative_sylvesterGapPoly ha hb hcop lam, Finset.mul_sum]
  rw [Finset.sum_comm, sylvesterSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mem_nonrepresentableFinset_iff] at hn
  have hnpos : 1 ≤ n := pos_of_mem_nonrepresentableSet hn
  have hstirl :
      (n : R) ^ m =
        ∑ k ∈ Finset.Ico 1 (m + 1), (Nat.stirlingSecond m k : R) * (n.descFactorial k : R) := by
    have hnat :
        n ^ m = ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond m k * Nat.descFactorial n k :=
      Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m
    have hcast :
        (n : R) ^ m =
          ∑ k ∈ Finset.range (m + 1), (Nat.stirlingSecond m k : R) * (n.descFactorial k : R) := by
      have h1 := congr_arg (Nat.cast (R := R)) hnat
      push_cast at h1
      exact h1
    rw [hcast, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp [Nat.stirlingSecond_succ_zero]
  rw [hstirl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  by_cases hkn : k ≤ n
  · have hexp : k - 1 + (n - k) = n - 1 := by omega
    calc
      lam ^ (n - 1) * ((Nat.stirlingSecond m k : R) * (n.descFactorial k : R))
          = (Nat.stirlingSecond m k : R) * (lam ^ (k - 1) * lam ^ (n - k)) *
              (n.descFactorial k : R) := by
            rw [← pow_add, hexp]; ring
      _ = (Nat.stirlingSecond m k : R) * lam ^ (k - 1) *
            ((n.descFactorial k : R) * lam ^ (n - k)) := by ring
  · have hlt : n < k := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp

/-- First-derivative identity $S_1^{(\lambda)}(a, b) = f'(\lambda)$. -/
theorem sylvesterSum_one_eq_deriv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) :
    sylvesterSum hcop lam 1 = (sylvesterGapPoly a b R).derivative.eval lam := by
  rw [sylvesterSum_eq_sum_stirlingSecond_mul_derivative ha hb hcop lam (by decide)]
  simp [Nat.stirlingSecond_self]

/-- Second-derivative identity $S_2^{(\lambda)}(a, b) = \lambda f''(\lambda) + f'(\lambda)$. -/
theorem sylvesterSum_two_eq_deriv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) :
    sylvesterSum hcop lam 2 =
      lam * ((Polynomial.derivative^[2]) (sylvesterGapPoly a b R)).eval lam +
        (sylvesterGapPoly a b R).derivative.eval lam := by
  rw [sylvesterSum_eq_sum_stirlingSecond_mul_derivative ha hb hcop lam (by decide)]
  rw [Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide), Finset.Ico_self,
    Finset.sum_empty]
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  simp only [zero_add, Function.iterate_one, hs21, hs22, Nat.cast_one, one_mul]
  ring

/-- Third-derivative identity
$S_3^{(\lambda)}(a, b) = \lambda^2 f'''(\lambda) + 3 \lambda f''(\lambda) + f'(\lambda)$. -/
theorem sylvesterSum_three_eq_deriv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) :
    sylvesterSum hcop lam 3 =
      lam ^ 2 * ((Polynomial.derivative^[3]) (sylvesterGapPoly a b R)).eval lam +
        3 * lam * ((Polynomial.derivative^[2]) (sylvesterGapPoly a b R)).eval lam +
        (sylvesterGapPoly a b R).derivative.eval lam := by
  rw [sylvesterSum_eq_sum_stirlingSecond_mul_derivative ha hb hcop lam (by decide)]
  rw [Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.sum_Ico_succ_top (by decide), Finset.Ico_self, Finset.sum_empty]
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hs33 : Nat.stirlingSecond 3 3 = 1 := by decide
  simp only [zero_add, Function.iterate_one, hs31, hs32, hs33, Nat.cast_one, Nat.cast_ofNat,
    one_mul]
  ring

/-- Fourth-derivative identity
$S_4^{(\lambda)}(a, b) = \lambda^3 f^{(4)}(\lambda) + 6 \lambda^2 f'''(\lambda) +
7 \lambda f''(\lambda) + f'(\lambda)$. -/
theorem sylvesterSum_four_eq_deriv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) :
    sylvesterSum hcop lam 4 =
      lam ^ 3 * ((Polynomial.derivative^[4]) (sylvesterGapPoly a b R)).eval lam +
        6 * lam ^ 2 * ((Polynomial.derivative^[3]) (sylvesterGapPoly a b R)).eval lam +
        7 * lam * ((Polynomial.derivative^[2]) (sylvesterGapPoly a b R)).eval lam +
        (sylvesterGapPoly a b R).derivative.eval lam := by
  rw [sylvesterSum_eq_sum_stirlingSecond_mul_derivative ha hb hcop lam (by decide)]
  rw [Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.Ico_self, Finset.sum_empty]
  have hs41 : Nat.stirlingSecond 4 1 = 1 := by decide
  have hs42 : Nat.stirlingSecond 4 2 = 7 := by decide
  have hs43 : Nat.stirlingSecond 4 3 = 6 := by decide
  have hs44 : Nat.stirlingSecond 4 4 = 1 := by decide
  simp only [zero_add, Function.iterate_one, hs41, hs42, hs43, hs44, Nat.cast_one, Nat.cast_ofNat,
    one_mul]
  ring

/-- Fifth-derivative identity
$S_5^{(\lambda)}(a, b) = \lambda^4 f^{(5)}(\lambda) + 10 \lambda^3 f^{(4)}(\lambda) +
25 \lambda^2 f'''(\lambda) + 15 \lambda f''(\lambda) + f'(\lambda)$. -/
theorem sylvesterSum_five_eq_deriv {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {R : Type*} [CommRing R] (lam : R) :
    sylvesterSum hcop lam 5 =
      lam ^ 4 * ((Polynomial.derivative^[5]) (sylvesterGapPoly a b R)).eval lam +
        10 * lam ^ 3 * ((Polynomial.derivative^[4]) (sylvesterGapPoly a b R)).eval lam +
        25 * lam ^ 2 * ((Polynomial.derivative^[3]) (sylvesterGapPoly a b R)).eval lam +
        15 * lam * ((Polynomial.derivative^[2]) (sylvesterGapPoly a b R)).eval lam +
        (sylvesterGapPoly a b R).derivative.eval lam := by
  rw [sylvesterSum_eq_sum_stirlingSecond_mul_derivative ha hb hcop lam (by decide)]
  rw [Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
    Finset.sum_Ico_succ_top (by decide), Finset.Ico_self, Finset.sum_empty]
  have hs51 : Nat.stirlingSecond 5 1 = 1 := by decide
  have hs52 : Nat.stirlingSecond 5 2 = 15 := by decide
  have hs53 : Nat.stirlingSecond 5 3 = 25 := by decide
  have hs54 : Nat.stirlingSecond 5 4 = 10 := by decide
  have hs55 : Nat.stirlingSecond 5 5 = 1 := by decide
  simp only [zero_add, Function.iterate_one, hs51, hs52, hs53, hs54, hs55, Nat.cast_one,
    Nat.cast_ofNat, one_mul]
  ring

end GapPolynomial

section BrownShiueLemma

/-- The Brown–Shiue numerator polynomial
$$g(X) := \sum_{k=1}^{b-1} \frac{X^{a k} - X^k}{X - 1} =
\sum_{k=1}^{b-1} \sum_{j=0}^{(a - 1) k - 1} X^{k + j} \in R[X]$$
(defined for $a \ge 1$ as the exact polynomial quotient). -/
noncomputable def brownShiueNumPoly (a b : ℕ) (R : Type*) [Semiring R] : R[X] :=
  ∑ k ∈ Finset.Ico 1 b, ∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : R[X]) ^ (k + j)

/-- The Brown–Shiue denominator polynomial $h(X) := \sum_{k=0}^{b-1} X^k \in R[X]$. -/
noncomputable def brownShiueDenPoly (b : ℕ) (R : Type*) [Semiring R] : R[X] :=
  ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k

/-- Definitional formula for `brownShiueNumPoly`. -/
theorem brownShiueNumPoly_def (a b : ℕ) (R : Type*) [Semiring R] :
    brownShiueNumPoly a b R =
      ∑ k ∈ Finset.Ico 1 b, ∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : R[X]) ^ (k + j) :=
  rfl

/-- Definitional formula for `brownShiueDenPoly`. -/
theorem brownShiueDenPoly_def (b : ℕ) (R : Type*) [Semiring R] :
    brownShiueDenPoly b R = ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k :=
  rfl

/-- Polynomial product identity $(X - 1) h(X) = X^b - 1$ in $R[X]$. -/
theorem X_sub_one_mul_brownShiueDenPoly (b : ℕ) (R : Type*) [Ring R] :
    (Polynomial.X - 1) * brownShiueDenPoly b R = (Polynomial.X : R[X]) ^ b - 1 := by
  unfold brownShiueDenPoly
  rw [sub_mul, one_mul, Finset.mul_sum]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ']
    calc
      (∑ x ∈ Finset.range b, Polynomial.X * (Polynomial.X : R[X]) ^ x) +
          Polynomial.X * Polynomial.X ^ b -
          ((∑ x ∈ Finset.range b, Polynomial.X ^ x) + Polynomial.X ^ b)
          = ((∑ x ∈ Finset.range b, Polynomial.X * (Polynomial.X : R[X]) ^ x) -
              ∑ x ∈ Finset.range b, Polynomial.X ^ x) +
            (Polynomial.X * Polynomial.X ^ b - Polynomial.X ^ b) := by abel
      _ = (Polynomial.X ^ b - 1) + (Polynomial.X * Polynomial.X ^ b - Polynomial.X ^ b) := by
            rw [ih]
      _ = Polynomial.X * Polynomial.X ^ b - 1 := by abel

/-- Polynomial product identity
$$(X - 1) g(X) = \sum_{k=0}^{b-1} X^{a k} - \sum_{k=0}^{b-1} X^k$$
in $R[X]$ for $a \ge 1$. -/
theorem X_sub_one_mul_brownShiueNumPoly {a : ℕ} (ha : 0 < a) (b : ℕ) (R : Type*) [Ring R] :
    (Polynomial.X - 1) * brownShiueNumPoly a b R =
      (∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ (a * k)) -
        ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [brownShiueNumPoly]
  have hb : 0 < b := Nat.pos_of_ne_zero hb0
  unfold brownShiueNumPoly
  have hterm :
      (Polynomial.X - 1) *
          ∑ k ∈ Finset.Ico 1 b, ∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : R[X]) ^ (k + j) =
        ∑ k ∈ Finset.Ico 1 b, ((Polynomial.X : R[X]) ^ (a * k) - (Polynomial.X : R[X]) ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgeom :
        (Polynomial.X - 1) * ∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : R[X]) ^ j =
          (Polynomial.X : R[X]) ^ ((a - 1) * k) - 1 := by
      simpa [brownShiueDenPoly] using X_sub_one_mul_brownShiueDenPoly ((a - 1) * k) R
    have hshift :
        ∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : R[X]) ^ (k + j) =
          (Polynomial.X : R[X]) ^ k *
            ∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : R[X]) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ pow_add _ k j
    have hcomm : (Polynomial.X - 1) * (Polynomial.X : R[X]) ^ k =
        (Polynomial.X : R[X]) ^ k * (Polynomial.X - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ', ← pow_succ]
    have hexp : k + (a - 1) * k = a * k := by
      calc
        k + (a - 1) * k = (1 + (a - 1)) * k := by ring
        _ = a * k := by rw [Nat.add_sub_of_le ha]
    rw [hshift, ← mul_assoc, hcomm, mul_assoc, hgeom, mul_sub, mul_one, ← pow_add, hexp]
  rw [hterm, Finset.sum_sub_distrib]
  have hsplit1 :
      ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ (a * k) =
        1 + ∑ k ∈ Finset.Ico 1 b, (Polynomial.X : R[X]) ^ (a * k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb]
    simp
  have hsplit2 :
      ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k =
        1 + ∑ k ∈ Finset.Ico 1 b, (Polynomial.X : R[X]) ^ k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb]
    simp
  rw [hsplit1, hsplit2, add_sub_add_left_eq_sub]

/-- Polynomial identity $(X^a - 1)(X - 1)^2 g(X) = (X^{ab} - 1)(X - 1) - (X^a - 1)(X^b - 1)$
in $R[X]$ for $a \ge 1$. -/
theorem mul_brownShiueNumPoly {a : ℕ} (ha : 0 < a) (b : ℕ) (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) ^ 2 * brownShiueNumPoly a b R =
      ((Polynomial.X : R[X]) ^ (a * b) - 1) * (Polynomial.X - 1) -
        ((Polynomial.X : R[X]) ^ a - 1) * ((Polynomial.X : R[X]) ^ b - 1) := by
  have h1 := X_sub_one_mul_brownShiueNumPoly ha b R
  have ha_pow :
      ((Polynomial.X : R[X]) ^ a - 1) * ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ (a * k) =
        (Polynomial.X : R[X]) ^ (a * b) - 1 := by
    have h := X_sub_one_mul_brownShiueDenPoly b R
    have hcomp := congr_arg (Polynomial.comp · ((Polynomial.X : R[X]) ^ a)) h
    simpa [brownShiueDenPoly, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.sum_comp,
      Polynomial.X_pow_comp, ← pow_mul, mul_comm] using hcomp
  have hb_pow :
      (Polynomial.X - 1) * ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k =
        (Polynomial.X : R[X]) ^ b - 1 :=
    X_sub_one_mul_brownShiueDenPoly b R
  calc
    ((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) ^ 2 * brownShiueNumPoly a b R
        = ((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) *
            ((Polynomial.X - 1) * brownShiueNumPoly a b R) := by ring
    _ = ((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) *
          ((∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ (a * k)) -
            ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k) := by rw [h1]
    _ = (((Polynomial.X : R[X]) ^ a - 1) * ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ (a * k)) *
          (Polynomial.X - 1) -
          ((Polynomial.X : R[X]) ^ a - 1) *
            ((Polynomial.X - 1) * ∑ k ∈ Finset.range b, (Polynomial.X : R[X]) ^ k) := by ring
    _ = ((Polynomial.X : R[X]) ^ (a * b) - 1) * (Polynomial.X - 1) -
          ((Polynomial.X : R[X]) ^ a - 1) * ((Polynomial.X : R[X]) ^ b - 1) := by
          rw [ha_pow, hb_pow]

/-- Brown–Shiue polynomial identity (`Lemma \ref{lem-bs}`): for coprime positive integers $a, b$
and any commutative ring $R$,
$$f(X) h(X) = g(X) \quad \text{in } R[X].$$ -/
theorem brownShiue_poly_identity {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (R : Type*) [CommRing R] :
    sylvesterGapPoly a b R * brownShiueDenPoly b R = brownShiueNumPoly a b R := by
  have hreg : IsRegular ((Polynomial.X : R[X]) - 1) :=
    (Polynomial.monic_X_sub_C (1 : R)).isRegular
  apply hreg.left
  dsimp only
  rw [← mul_assoc, mul_comm (Polynomial.X - 1) (sylvesterGapPoly a b R), mul_assoc,
    X_sub_one_mul_brownShiueDenPoly, X_sub_one_mul_brownShiueNumPoly ha b R]
  have hnr_symm : nonrepresentableFinset hcop = nonrepresentableFinset hcop.symm := by
    ext n
    simp only [mem_nonrepresentableFinset_iff, mem_nonrepresentableSet_iff_not_exists]
    exact ⟨fun h ⟨x, y, hxy⟩ ↦ h ⟨y, x, by linarith⟩, fun h ⟨x, y, hxy⟩ ↦ h ⟨y, x, by linarith⟩⟩
  rw [sylvesterGapPoly_eq_sum_nonrepresentable ha hb hcop R, hnr_symm,
    nonrepresentableFinset_eq_biUnion hb hcop.symm, Finset.sum_biUnion]
  swap
  · intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_image] at hn₁ hn₂
    rcases hn₁ with ⟨k₁, _, rfl⟩
    rcases hn₂ with ⟨k₂, _, heq⟩
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hmod := congr_arg (· % b) heq
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
    exact hne hmod.symm
  have hfib :
      (∑ r ∈ Finset.range b,
        ∑ x ∈ (Finset.range (rodsethQuot b a r)).image (fun k ↦ b * k + r),
          (Polynomial.X : R[X]) ^ x) * ((Polynomial.X : R[X]) ^ b - 1) =
      ∑ r ∈ Finset.range b,
        ((Polynomial.X : R[X]) ^ (a * rodsethRes b a r) - (Polynomial.X : R[X]) ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [Finset.sum_image]
    swap
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel heq)
    have htele :
        (∑ k ∈ Finset.range (rodsethQuot b a r), (Polynomial.X : R[X]) ^ (b * k + r)) *
            ((Polynomial.X : R[X]) ^ b - 1) =
          (Polynomial.X : R[X]) ^ (b * rodsethQuot b a r + r) - (Polynomial.X : R[X]) ^ r := by
      induction (rodsethQuot b a r) with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        have hexp : b * m + r + b = b * (m + 1) + r := by ring
        calc
          ((Polynomial.X : R[X]) ^ (b * m + r) - (Polynomial.X : R[X]) ^ r) +
              (Polynomial.X : R[X]) ^ (b * m + r) * ((Polynomial.X : R[X]) ^ b - 1)
              = (Polynomial.X : R[X]) ^ (b * m + r + b) - (Polynomial.X : R[X]) ^ r := by
                  rw [pow_add]; ring
          _ = (Polynomial.X : R[X]) ^ (b * (m + 1) + r) - (Polynomial.X : R[X]) ^ r := by
                rw [hexp]
    rw [htele, a_mul_rodsethQuot_add hb hcop.symm hr]
  rw [hfib, Finset.sum_sub_distrib]
  congr 1
  have himg_eq : (Finset.range b).image (rodsethRes b a) = Finset.range b := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
      exact Finset.mem_range.mpr (rodsethRes_lt hb a r)
    · rw [Finset.card_image_of_injOn (rodsethRes_injOn hb hcop.symm)]
  conv_rhs => rw [← himg_eq]
  rw [Finset.sum_image (rodsethRes_injOn hb hcop.symm)]

/-- Evaluated Brown–Shiue denominator identity (`Lemma \ref{lem-bs}`, line 148):
$h(\lambda) = (\lambda^b - 1) / (\lambda - 1)$ for $\lambda \ne 1$. -/
theorem eval_brownShiueDenPoly {K : Type*} [Field K] (b : ℕ) {lam : K} (hlam : lam ≠ 1) :
    (brownShiueDenPoly b K).eval lam = (lam ^ b - 1) / (lam - 1) := by
  have h := congr_arg (Polynomial.eval lam) (X_sub_one_mul_brownShiueDenPoly b K)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_X_pow] at h
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hlam) (by linear_combination h)

/-- Evaluated Brown–Shiue numerator identity (line 157):
$$g(\lambda) = \frac{(\lambda^{a b} - 1)(\lambda - 1) - (\lambda^a - 1)(\lambda^b - 1)}
{(\lambda^a - 1)(\lambda - 1)^2}$$
for $a \ge 1$, $\lambda \ne 1$, and $\lambda^a \ne 1$. -/
theorem eval_brownShiueNumPoly {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) (b : ℕ)
    {lam : K} (hlam : lam ≠ 1) (hlama : lam ^ a ≠ 1) :
    (brownShiueNumPoly a b K).eval lam =
      ((lam ^ (a * b) - 1) * (lam - 1) - (lam ^ a - 1) * (lam ^ b - 1)) /
        ((lam ^ a - 1) * (lam - 1) ^ 2) := by
  have h := congr_arg (Polynomial.eval lam) (mul_brownShiueNumPoly ha b K)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h
  have hden : (lam ^ a - 1) * (lam - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hlama) (pow_ne_zero 2 (sub_ne_zero.mpr hlam))
  exact eq_div_of_mul_eq hden (by linear_combination h)

/-- Brown–Shiue rational identity (`Lemma \ref{lem-bs}`, line 137):
$f(\lambda) = g(\lambda) / h(\lambda)$ for $\lambda \ne 1$ and $\lambda^b \ne 1$. -/
theorem eval_sylvesterGapPoly_eq_div {K : Type*} [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) {lam : K} (hlam : lam ≠ 1) (hlamb : lam ^ b ≠ 1) :
    (sylvesterGapPoly a b K).eval lam =
      (brownShiueNumPoly a b K).eval lam / (brownShiueDenPoly b K).eval lam := by
  have h := congr_arg (Polynomial.eval lam) (brownShiue_poly_identity ha hb hcop K)
  rw [Polynomial.eval_mul] at h
  have hh_ne : (brownShiueDenPoly b K).eval lam ≠ 0 := by
    rw [eval_brownShiueDenPoly b hlam]
    exact div_ne_zero (sub_ne_zero.mpr hlamb) (sub_ne_zero.mpr hlam)
  exact eq_div_of_mul_eq hh_ne h

/-- Cleared-denominator polynomial identity connecting $f(X)$ directly to $(X - 1)$, $(X^a - 1)$,
$(X^b - 1)$, and $(X^{a b} - 1)$:
$$(X - 1)^2 (X^a - 1)(X^b - 1) f(X) =
(X^{a b} - 1)(X - 1)^2 - (X^a - 1)(X^b - 1)(X - 1).$$ -/
theorem cleared_sylvesterGapPoly_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (R : Type*) [CommRing R] :
    (Polynomial.X - 1) ^ 2 * ((Polynomial.X : R[X]) ^ a - 1) * ((Polynomial.X : R[X]) ^ b - 1) *
        sylvesterGapPoly a b R =
      ((Polynomial.X : R[X]) ^ (a * b) - 1) * (Polynomial.X - 1) ^ 2 -
        ((Polynomial.X : R[X]) ^ a - 1) * ((Polynomial.X : R[X]) ^ b - 1) * (Polynomial.X - 1) := by
  have h1 := brownShiue_poly_identity ha hb hcop R
  have h2 := X_sub_one_mul_brownShiueDenPoly b R
  have h3 := mul_brownShiueNumPoly ha b R
  calc
    (Polynomial.X - 1) ^ 2 * ((Polynomial.X : R[X]) ^ a - 1) *
        ((Polynomial.X : R[X]) ^ b - 1) * sylvesterGapPoly a b R
        = ((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) ^ 2 *
            (sylvesterGapPoly a b R * ((Polynomial.X - 1) * brownShiueDenPoly b R)) := by
          rw [h2]; ring
    _ = ((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) ^ 2 *
          ((Polynomial.X - 1) * (sylvesterGapPoly a b R * brownShiueDenPoly b R)) := by ring
    _ = (Polynomial.X - 1) *
          (((Polynomial.X : R[X]) ^ a - 1) * (Polynomial.X - 1) ^ 2 * brownShiueNumPoly a b R) := by
          rw [h1]; ring
    _ = ((Polynomial.X : R[X]) ^ (a * b) - 1) * (Polynomial.X - 1) ^ 2 -
          ((Polynomial.X : R[X]) ^ a - 1) * ((Polynomial.X : R[X]) ^ b - 1) *
            (Polynomial.X - 1) := by
          rw [h3]; ring

/-- Evaluated sum form of the Brown–Shiue numerator polynomial:
$$g(\lambda) = \sum_{k=1}^{b-1} \frac{\lambda^{a k} - \lambda^k}{\lambda - 1}$$
for $a \ge 1$ and $\lambda \ne 1$. -/
theorem eval_brownShiueNumPoly_eq_sum {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) (b : ℕ)
    {lam : K} (hlam : lam ≠ 1) :
    (brownShiueNumPoly a b K).eval lam =
      ∑ k ∈ Finset.Ico 1 b, (lam ^ (a * k) - lam ^ k) / (lam - 1) := by
  rw [brownShiueNumPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hden := eval_brownShiueDenPoly ((a - 1) * k) hlam
  rw [brownShiueDenPoly_def, Polynomial.eval_finsetSum] at hden
  have hexp : k + (a - 1) * k = a * k := by
    calc
      k + (a - 1) * k = (1 + (a - 1)) * k := by ring
      _ = a * k := by rw [Nat.add_sub_of_le ha]
  have hsum :
      (∑ j ∈ Finset.range ((a - 1) * k), (Polynomial.X : K[X]) ^ (k + j)).eval lam =
        lam ^ k * ∑ j ∈ Finset.range ((a - 1) * k), lam ^ j := by
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_X_pow, pow_add]
  have hden' :
      ∑ j ∈ Finset.range ((a - 1) * k), lam ^ j = (lam ^ ((a - 1) * k) - 1) / (lam - 1) := by
    simpa [Polynomial.eval_X_pow] using hden
  rw [hsum, hden', mul_div_assoc', mul_sub, mul_one, ← pow_add, hexp]

/-- Evaluated derivative of the Brown–Shiue denominator polynomial:
$$h'(\lambda) = \frac{b \lambda^{b-1}}{\lambda - 1} - \frac{\lambda^b - 1}{(\lambda - 1)^2}$$
for $\lambda \ne 1$. -/
theorem eval_derivative_brownShiueDenPoly {K : Type*} [Field K] (b : ℕ)
    {lam : K} (hlam : lam ≠ 1) :
    (brownShiueDenPoly b K).derivative.eval lam =
      (b : K) * lam ^ (b - 1) / (lam - 1) - (lam ^ b - 1) / (lam - 1) ^ 2 := by
  have hdiff := congr_arg Polynomial.derivative (X_sub_one_mul_brownShiueDenPoly b K)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_one, sub_zero, one_mul, Polynomial.derivative_X_pow] at hdiff
  have hev := congr_arg (Polynomial.eval lam) hdiff
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X_pow] at hev
  rw [eval_brownShiueDenPoly b hlam] at hev
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  field_simp [hne] at hev ⊢
  linear_combination hev

/-- Second-derivative quotient rule for polynomials satisfying $F H = G$ at a point $x$ with
$H(x) \ne 0$:
$$F''(x) = \frac{G''(x)}{H(x)} - \frac{2 G'(x) H'(x) + G(x) H''(x)}{H(x)^2}
+ \frac{2 G(x) H'(x)^2}{H(x)^3}.$$ -/
theorem eval_iterate_two_derivative_of_mul_eq {K : Type*} [Field K] {F G H : Polynomial K}
    (hFGH : F * H = G) {x : K} (hx : H.eval x ≠ 0) :
    ((Polynomial.derivative^[2]) F).eval x =
      ((Polynomial.derivative^[2]) G).eval x / H.eval x -
        (2 * G.derivative.eval x * H.derivative.eval x +
          G.eval x * ((Polynomial.derivative^[2]) H).eval x) / (H.eval x) ^ 2 +
        2 * G.eval x * (H.derivative.eval x) ^ 2 / (H.eval x) ^ 3 := by
  have h0 : F.eval x * H.eval x = G.eval x := by
    have h := congr_arg (Polynomial.eval x) hFGH
    simpa [Polynomial.eval_mul] using h
  have hd1 : F.derivative * H + F * H.derivative = G.derivative := by
    have h := congr_arg Polynomial.derivative hFGH
    simpa [Polynomial.derivative_mul] using h
  have h1 : F.derivative.eval x * H.eval x + F.eval x * H.derivative.eval x =
      G.derivative.eval x := by
    have h := congr_arg (Polynomial.eval x) hd1
    simpa [Polynomial.eval_add, Polynomial.eval_mul] using h
  have hd2 : F.derivative.derivative * H + F.derivative * H.derivative +
      (F.derivative * H.derivative + F * H.derivative.derivative) = G.derivative.derivative := by
    have h := congr_arg Polynomial.derivative hd1
    simpa [Polynomial.derivative_add, Polynomial.derivative_mul] using h
  have h2 : ((Polynomial.derivative^[2]) F).eval x * H.eval x +
      2 * F.derivative.eval x * H.derivative.eval x +
      F.eval x * ((Polynomial.derivative^[2]) H).eval x =
      ((Polynomial.derivative^[2]) G).eval x := by
    have h := congr_arg (Polynomial.eval x) hd2
    simp only [Polynomial.eval_add, Polynomial.eval_mul] at h
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    linear_combination h
  field_simp [hx]
  linear_combination
    (H.eval x) ^ 2 * h2 - 2 * H.eval x * H.derivative.eval x * h1 -
      (H.eval x * ((Polynomial.derivative^[2]) H).eval x - 2 * (H.derivative.eval x) ^ 2) * h0

end BrownShiueLemma

end Papers.arxiv_2105_08274
