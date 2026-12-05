module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maila Brucal-Hallare, Eva G. Goedhart,
Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson, "Solving Quadratic and Cubic Diophantine
Equations using 2-adic Valuation Trees", arXiv:2105.03352 (v1), https://arxiv.org/abs/2105.03352.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.PolynomialValuationTree
public import Papers.arxiv_2105_03352.Defs

import Mathlib.Tactic.Positivity

/-!
# Cubic Diophantine Equations $x^3 + D = 2^c y$ via $2$-adic Valuation Trees

Complete formalization of Section 4 (``, Propositions 4.1 and 4.2) and Theorem 1.2
(``) from Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley, Vaishavi
Sharma, and Bianca Thompson, *Solving Quadratic and Cubic Diophantine Equations using 2-adic
Valuation Trees* (`arXiv:2105.03352v1`).

For a fixed positive integer $D \in \mathbb{Z}^+$, this module classifies when the $2$-adic
valuation tree of $x \mapsto x^3 + D$ is infinite or finite, computes the exact terminal $2$-adic
valuations across dyadic congruence classes when $D \neq 2^{3k}(2j + 1)$, and characterizes the
solvable exponents $c$ and solution families $(x, y, c)$ for $x^3 + D = 2^c y$ with $y$ odd.

## Main declarations

- **Infinite cubic valuation trees (Proposition 4.1)**:
  - `Papers.arxiv_2105_03352.exists_pos_padicValInt_cube_add_odd`: elementary dyadic Hensel
    lifting showing that for every $j, r \in \mathbb{N}$ there exists $x > 0$ with
    $x^3 + (2j + 1) > 0$ and $\nu_2(x^3 + (2j + 1)) = r$.
  - `Papers.arxiv_2105_03352.infinite_cubicValuationTree_of_eq_two_pow_three_mul_odd`:
    infinitude of the $2$-adic valuation tree of $x^3 + 2^{3k}(2j + 1)$ for all
    $k, j \in \mathbb{N}$.
- **Finite cubic valuation trees and branch valuations (Proposition 4.2)**:
  - `Papers.arxiv_2105_03352.cube_add_ne_zero_of_not_isInfiniteCubicParam`: non-vanishing of
    $x^3 + D$ over $\mathbb{Z}$ when $D > 0$ is not of the form $2^{3k}(2j + 1)$.
  - `Papers.arxiv_2105_03352.padicValInt_cube_add_two_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_four_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add`: exact $2$-adic
    valuation formulas for $D = 2(2j + 1)$, $D = 2^2(2j + 1)$, $D = 2^{3k + i}(2j + 1)$, and
    $D = 2^{3k + i}$ ($k > 0$, $i \in \{1, 2\}$).
  - `Papers.arxiv_2105_03352.finite_cubicValuationTree_of_not_isInfiniteCubicParam`,
    `Papers.arxiv_2105_03352.infinite_cubicValuationTree_iff_isInfiniteCubicParam`: finiteness of
    the $2$-adic valuation tree outside $2^{3k}(2j + 1)$ and the complete characterization for
    $D > 0$.
- **Main cubic Diophantine classification (Theorem 1.2)**:
  - `Papers.arxiv_2105_03352.cubicMain_part_a_finite`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_finite_int`: finiteness of solvable exponents
    $c \in \mathbb{N}$ and $c \in \mathbb{Z}$ when $D \neq 2^{3k}(2j + 1)$.
  - `Papers.arxiv_2105_03352.cubicMain_part_a_i_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_ii_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_pow_iff`: explicit iff characterizations of
    integer solutions $(x, y, c)$ in the three finite-tree regimes.
  - `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_two_pow_three_mul_odd_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_b`,
    `Papers.arxiv_2105_03352.cubicMain_part_b_pos`,
    `Papers.arxiv_2105_03352.cubicMain_part_b_ne_zero`: exact solvable-exponent criterion and
    cofinite solvability (in integers, in positive integers $x, y > 0$, and in nontrivial integers
    $x \ne 0$) when $D = 2^{3k}(2j + 1)$.
- **Appendix examples (Table 3)**:
  - `Papers.arxiv_2105_03352.table_deg3_sample_solutions`: verification of all 20 sample rows
    of $(x, y, c)$ for $x^3 + D = 2^c y$.
- **Statement discrepancy witnesses**:
  - `Papers.arxiv_2105_03352.cubicFiniteCases_missing_odd_factor_witness`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_i_swapped_parity_counterexample`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_bound_counterexample`.

## Source correspondence

- Section 1 (`arXiv:2105.03352v1`), Theorem 1.2 (``):
  - Part (a) finiteness: `Papers.arxiv_2105_03352.cubicMain_part_a_finite`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_finite_int`.
  - Part (a)(i): `Papers.arxiv_2105_03352.cubicMain_part_a_i_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_i_swapped_parity_counterexample`.
  - Part (a)(ii): `Papers.arxiv_2105_03352.cubicMain_part_a_ii_iff`.
  - Part (a)(iii): `Papers.arxiv_2105_03352.cubicMain_part_a_iii_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_pow_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_a_iii_bound_counterexample`.
  - Part (b): `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_two_pow_three_mul_odd_iff`,
    `Papers.arxiv_2105_03352.cubicMain_part_b`,
    `Papers.arxiv_2105_03352.cubicMain_part_b_pos`,
    `Papers.arxiv_2105_03352.cubicMain_part_b_ne_zero`.
- Section 4 (`arXiv:2105.03352v1`, ``):
  - Proposition 4.1 (``):
    `Papers.arxiv_2105_03352.exists_pos_padicValInt_cube_add_odd`,
    `Papers.arxiv_2105_03352.infinite_cubicValuationTree_of_eq_two_pow_three_mul_odd`.
  - Proposition 4.2 (``):
    `Papers.arxiv_2105_03352.cube_add_ne_zero_of_not_isInfiniteCubicParam`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_four_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add_mul_odd`,
    `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add`,
    `Papers.arxiv_2105_03352.cubicFiniteCases_missing_odd_factor_witness`,
    `Papers.arxiv_2105_03352.finite_cubicValuationTree_of_not_isInfiniteCubicParam`,
    `Papers.arxiv_2105_03352.infinite_cubicValuationTree_iff_isInfiniteCubicParam`.
- Appendix (`arXiv:2105.03352v1`), Table 3 (``):
  - `Papers.arxiv_2105_03352.table_deg3_sample_solutions`.

## Formalization Notes

Three minor statement discrepancies in `arXiv:2105.03352v1` are recorded with explicit
counterexample witnesses and repaired statements:

1. **Swapped parity in Theorem 1.2(a)(i)**: For $D = 2(2j + 1)$, Theorem 1.2(a)(i) writes "$c = 0$
   or $1$ and $x$ is even or odd, respectively", reversing the parities proved in Proposition 4.2(1)
   ($\nu_2(x^3 + D) = 1$ when $x$ is even and $\nu_2(x^3 + D) = 0$ when $x$ is odd). Witnessed at
   $D = 2$ by `Papers.arxiv_2105_03352.cubicMain_part_a_i_swapped_parity_counterexample` and
   repaired in `Papers.arxiv_2105_03352.cubicMain_part_a_i_iff`.
2. **Upper bound $k + 1$ vs. $k + i$ in Theorem 1.2(a)(iii)**: For $D = 2^{3k + i}$ with $k \ge 1$
   and $i \in \{1, 2\}$, Theorem 1.2(a)(iii) states the branch bound as $\ell < k + i$ with terminal
   congruence $x \equiv 0 \pmod{2^{k + i}}$, whereas for $i = 2$ the valuation tree terminates one
   level earlier at $\ell < k + 1$ and $x \equiv 0 \pmod{2^{k + 1}}$, matching Proposition 4.2(3).
   Witnessed at $k = 1, i = 2$ ($D = 32$, $\ell = 2$, $x = 4$) by
   `Papers.arxiv_2105_03352.cubicMain_part_a_iii_bound_counterexample` and repaired in
   `Papers.arxiv_2105_03352.cubicMain_part_a_iii_iff` and
   `Papers.arxiv_2105_03352.cubicMain_part_a_iii_pow_iff`.
3. **Omitted odd factor $(2j + 1)$ in case (iii)/(3) of the exhaustion**: In Theorem 1.2(a) and
   Proposition 4.2, positive integers $D \notin \{2^{3k}(2j + 1) : k, j \ge 0\}$ with
   $\nu_2(D) \ge 4$ have the general form $D = 2^{3k + i}(2j + 1)$ ($k \ge 1$, $i \in \{1, 2\}$,
   $j \ge 0$), whereas items (a)(iii) and (3) write only pure powers $D = 2^{3k + i}$ ($j = 0$).
   Witnessed at $D = 48 = 2^4 \cdot 3$ by
   `Papers.arxiv_2105_03352.cubicFiniteCases_missing_odd_factor_witness`; both the general form
   $D = 2^{3k + i}(2j + 1)$ and its pure-power specialization $j = 0$ are formalized in
   `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add_mul_odd`,
   `Papers.arxiv_2105_03352.padicValInt_cube_add_two_pow_three_mul_add`,
   `Papers.arxiv_2105_03352.cubicMain_part_a_iii_iff`, and
   `Papers.arxiv_2105_03352.cubicMain_part_a_iii_pow_iff`.
-/

public section

namespace Papers.arxiv_2105_03352

/-! ### Private arithmetic and valuation helpers -/

private lemma padicValInt_two_of_eq_two_pow_mul_odd {a m : ℤ} {c : ℕ} (hm : Odd m)
    (ha : a = (2 : ℤ) ^ c * m) : a ≠ 0 ∧ padicValInt 2 a = c := by
  have hndvd : ¬ ((2 : ℤ) ∣ m) := by
    rcases hm with ⟨t, rfl⟩
    omega
  have hsol : IsCubicTwoPowSol a 0 m c :=
    isCubicTwoPowSol_iff.mpr ⟨hndvd, by simpa using ha⟩
  have h := isCubicTwoPowSol_iff_padicValInt.mp hsol
  rw [zero_pow (by decide), zero_add] at h
  exact ⟨h.1, h.2.1⟩

private lemma isCubicTwoPowSol_of_padicValInt_eq {D x y : ℤ} {c : ℕ}
    (hne : x ^ 3 + D ≠ 0) (hval : padicValInt 2 (x ^ 3 + D) = c)
    (heq : (2 : ℤ) ^ c * y = x ^ 3 + D) : IsCubicTwoPowSol D x y c :=
  isCubicTwoPowSol_iff_padicValInt.mpr
    ⟨hne, hval, by rw [← heq, Int.mul_ediv_cancel_left _ (pow_ne_zero c (by decide))]⟩

private lemma int_dyadic_exhaustion (k : ℕ) (x : ℤ) :
    (∃ ℓ : ℕ, ℓ < k + 1 ∧ x ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ (ℓ + 1)]) ∨
      x ≡ 0 [ZMOD (2 : ℤ) ^ (k + 1)] := by
  induction k with
  | zero =>
    rcases Int.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine Or.inr ?_
      rw [Int.modEq_zero_iff_dvd]
      exact ⟨t, by ring⟩
    · refine Or.inl ⟨0, by omega, ?_⟩
      rw [Int.modEq_iff_dvd]
      exact ⟨-t, by ring⟩
  | succ k ih =>
    rcases ih with ⟨ℓ, hℓ, hmod⟩ | hmod0
    · exact Or.inl ⟨ℓ, by omega, hmod⟩
    · obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp hmod0
      rcases Int.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · refine Or.inr ?_
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨u, by rw [ht, pow_succ]; ring⟩
      · refine Or.inl ⟨k + 1, by omega, ?_⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨-u, by rw [ht, pow_succ]; ring⟩

private lemma cube_add_two_pow_three_mul_add_mul_odd_of_modEq {k i j ℓ : ℕ}
    (hi : i = 1 ∨ i = 2) (hℓ : ℓ ≤ k) {x : ℤ}
    (hx : x ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ (ℓ + 1)]) :
    x ^ 3 + (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1) ≠ 0 ∧
      padicValInt 2 (x ^ 3 + (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1)) = 3 * ℓ := by
  obtain ⟨t, ht⟩ := hx.symm.dvd
  have hx_eq : x = (2 : ℤ) ^ ℓ * (2 * t + 1) := by
    rw [pow_succ] at ht
    linear_combination ht
  set d : ℕ := 3 * k + i - (3 * ℓ + 1)
  have hexp : 3 * k + i = 3 * ℓ + (d + 1) := by omega
  have hfact : x ^ 3 + (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1) =
      (2 : ℤ) ^ (3 * ℓ) *
        (2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t + (2 : ℤ) ^ d * (2 * (j : ℤ) + 1)) + 1) := by
    rw [hx_eq, hexp, pow_add, pow_succ]
    have hc : ((2 : ℤ) ^ ℓ) ^ 3 = (2 : ℤ) ^ (3 * ℓ) := by rw [← pow_mul, mul_comm]
    linear_combination (2 * t + 1) ^ 3 * hc
  exact padicValInt_two_of_eq_two_pow_mul_odd ⟨_, rfl⟩ hfact

private lemma cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero {k i j : ℕ}
    (hi : i = 1 ∨ i = 2) {x : ℤ} (hx : x ≡ 0 [ZMOD (2 : ℤ) ^ (k + 1)]) :
    x ^ 3 + (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1) ≠ 0 ∧
      padicValInt 2 (x ^ 3 + (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1)) = 3 * k + i := by
  obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp hx
  have hx3 : x ^ 3 = (2 : ℤ) ^ (3 * k + 3) * t ^ 3 := by
    rw [ht, mul_pow, ← pow_mul]
    ring
  rcases hi with rfl | rfl
  · have hfact : x ^ 3 + (2 : ℤ) ^ (3 * k + 1) * (2 * (j : ℤ) + 1) =
        (2 : ℤ) ^ (3 * k + 1) * (2 * (2 * t ^ 3 + (j : ℤ)) + 1) := by
      have hp : (2 : ℤ) ^ (3 * k + 3) = (2 : ℤ) ^ (3 * k + 1) * 4 := by
        rw [show 3 * k + 3 = (3 * k + 1) + 2 by omega, pow_add]
        norm_num
      rw [hx3, hp]
      ring
    exact padicValInt_two_of_eq_two_pow_mul_odd ⟨_, rfl⟩ hfact
  · have hfact : x ^ 3 + (2 : ℤ) ^ (3 * k + 2) * (2 * (j : ℤ) + 1) =
        (2 : ℤ) ^ (3 * k + 2) * (2 * (t ^ 3 + (j : ℤ)) + 1) := by
      have hp : (2 : ℤ) ^ (3 * k + 3) = (2 : ℤ) ^ (3 * k + 2) * 2 := by
        rw [show 3 * k + 3 = (3 * k + 2) + 1 by omega, pow_succ]
      rw [hx3, hp]
      ring
    exact padicValInt_two_of_eq_two_pow_mul_odd ⟨_, rfl⟩ hfact

/-! ### Infinite $2$-adic valuation trees for $D = 2^{3k}(2j + 1)$ -/

private lemma cubic_hensel_step_odd (x : ℤ) (r : ℕ) (hx : Odd x) (hr : 1 ≤ r) :
    Odd (3 * x ^ 2 + 3 * x * (2 : ℤ) ^ r + ((2 : ℤ) ^ r) ^ 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨t, rfl⟩ := hx
  refine ⟨6 * t ^ 2 + 6 * t + 1 + 3 * (2 * t + 1) * (2 : ℤ) ^ n + 2 * ((2 : ℤ) ^ n) ^ 2, ?_⟩
  rw [pow_succ]
  ring

private lemma exists_pos_odd_two_pow_dvd_cube_add_odd (j : ℕ) :
    ∀ r : ℕ, 1 ≤ r → ∃ x : ℤ, 0 < x ∧ Odd x ∧ (2 : ℤ) ^ r ∣ x ^ 3 + (2 * (j : ℤ) + 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨1, by norm_num, ⟨0, by norm_num⟩, ⟨(j : ℤ) + 1, by ring⟩⟩
  | succ r hr ih =>
    rcases ih with ⟨x, hx_pos, hx_odd, q, hq⟩
    let δ : ℤ := 3 * x ^ 2 + 3 * x * (2 : ℤ) ^ r + ((2 : ℤ) ^ r) ^ 2
    have hδ_odd : Odd δ := cubic_hensel_step_odd x r hx_odd hr
    rcases Int.even_or_odd q with ⟨u, rfl⟩ | ⟨u, hu⟩
    · refine ⟨x, hx_pos, hx_odd, u, ?_⟩
      rw [hq, pow_succ]
      ring
    · obtain ⟨v, hv⟩ := hδ_odd
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
      obtain ⟨t, ht⟩ := hx_odd
      refine ⟨x + (2 : ℤ) ^ (n + 1), by positivity, ⟨t + (2 : ℤ) ^ n, ?_⟩, u + v + 1, ?_⟩
      · rw [ht, pow_succ]
        ring
      · calc
          (x + (2 : ℤ) ^ (n + 1)) ^ 3 + (2 * (j : ℤ) + 1)
              = (x ^ 3 + (2 * (j : ℤ) + 1)) + (2 : ℤ) ^ (n + 1) * δ := by ring
          _ = (2 : ℤ) ^ (n + 1) * (q + δ) := by rw [hq]; ring
          _ = (2 : ℤ) ^ (n + 1 + 1) * (u + v + 1) := by
              rw [hu, hv, pow_succ]
              ring

/-- Elementary dyadic Hensel lifting for $x^3 + (2j + 1)$: for every $j, r \in \mathbb{N}$, there
exists a positive integer $x > 0$ with $x^3 + (2j + 1) > 0$ and $\nu_2(x^3 + (2j + 1)) = r$. -/
theorem exists_pos_padicValInt_cube_add_odd (j r : ℕ) :
    ∃ x : ℤ, 0 < x ∧ 0 < x ^ 3 + (2 * (j : ℤ) + 1) ∧
      padicValInt 2 (x ^ 3 + (2 * (j : ℤ) + 1)) = r := by
  rcases r with _ | r
  · refine ⟨2, by norm_num, by positivity, ?_⟩
    exact (padicValInt_two_of_eq_two_pow_mul_odd ⟨(j : ℤ) + 4, rfl⟩ (by ring)).2
  · obtain ⟨x, hx_pos, hx_odd, q, hq⟩ :=
      exists_pos_odd_two_pow_dvd_cube_add_odd j (r + 1) (by omega)
    let δ : ℤ := 3 * x ^ 2 + 3 * x * (2 : ℤ) ^ (r + 1) + ((2 : ℤ) ^ (r + 1)) ^ 2
    have hδ_odd : Odd δ := cubic_hensel_step_odd x (r + 1) hx_odd (by omega)
    rcases Int.even_or_odd q with ⟨u, rfl⟩ | hq_odd
    · obtain ⟨v, hv⟩ := hδ_odd
      refine ⟨x + (2 : ℤ) ^ (r + 1), by positivity, by positivity, ?_⟩
      have hshift : (x + (2 : ℤ) ^ (r + 1)) ^ 3 + (2 * (j : ℤ) + 1) =
          (2 : ℤ) ^ (r + 1) * (2 * (u + v) + 1) := by
        calc
          (x + (2 : ℤ) ^ (r + 1)) ^ 3 + (2 * (j : ℤ) + 1)
              = (x ^ 3 + (2 * (j : ℤ) + 1)) + (2 : ℤ) ^ (r + 1) * δ := by ring
          _ = (2 : ℤ) ^ (r + 1) * ((u + u) + δ) := by rw [hq]; ring
          _ = (2 : ℤ) ^ (r + 1) * (2 * (u + v) + 1) := by rw [hv]; ring
      exact (padicValInt_two_of_eq_two_pow_mul_odd ⟨u + v, rfl⟩ hshift).2
    · exact ⟨x, hx_pos, by positivity, (padicValInt_two_of_eq_two_pow_mul_odd hq_odd hq).2⟩

/-- For all $k, j \in \mathbb{N}$, the $2$-adic valuation tree of
$x \mapsto x^3 + 2^{3k}(2j + 1)$ is infinite. -/
theorem infinite_cubicValuationTree_of_eq_two_pow_three_mul_odd (k j : ℕ) :
    (Padic.totalIntTreeVertices
      (fun x : ℤ ↦ x ^ 3 + (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) 2).Infinite := by
  let Q : Polynomial ℤ :=
    Polynomial.X ^ 3 + Polynomial.C ((2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1))
  have heval : (fun x : ℤ ↦ x ^ 3 + (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) =
      fun x : ℤ ↦ Q.eval x := by
    ext x
    simp [Q]
  rw [heval, Polynomial.infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd]
  intro N
  obtain ⟨x₀, _, _, hdvd⟩ := exists_pos_odd_two_pow_dvd_cube_add_odd j (N + 1) (by omega)
  refine ⟨(2 : ℤ) ^ k * x₀, ?_⟩
  simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hmul : ((2 : ℤ) ^ k * x₀) ^ 3 + (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1) =
      (2 : ℤ) ^ (3 * k) * (x₀ ^ 3 + (2 * (j : ℤ) + 1)) := by
    rw [mul_pow, ← pow_mul]
    ring
  rw [hmul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 (Nat.le_succ N)) hdvd) _

/-! ### Finite $2$-adic valuation trees and exact branch valuations -/

/-- For any positive integer $D > 0$ outside the family $2^{3k}(2j + 1)$, the polynomial $x^3 + D$
has no integer roots. -/
theorem cube_add_ne_zero_of_not_isInfiniteCubicParam {D : ℤ} (hD : 0 < D)
    (hnot : ¬ IsInfiniteCubicParam D) (x : ℤ) : x ^ 3 + D ≠ 0 := by
  obtain ⟨k, i, j, hi, rfl⟩ := (not_isInfiniteCubicParam_iff hD).mp hnot
  rcases int_dyadic_exhaustion k x with ⟨ℓ, hℓ, hmod⟩ | hmod0
  · exact (cube_add_two_pow_three_mul_add_mul_odd_of_modEq hi (by omega) hmod).1
  · exact (cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero hi hmod0).1

/-- For $D = 2(2j + 1)$ ($j \in \mathbb{N}$), $\nu_2(x^3 + D) = 1$ when $x \equiv 0 \pmod{2}$ and
$\nu_2(x^3 + D) = 0$ when $x \equiv 1 \pmod{2}$. -/
theorem padicValInt_cube_add_two_mul_odd (j : ℕ) (x : ℤ) :
    let D : ℤ := 2 * (2 * (j : ℤ) + 1)
    (x ≡ 0 [ZMOD 2] → padicValInt 2 (x ^ 3 + D) = 1) ∧
      (x ≡ 1 [ZMOD 2] → padicValInt 2 (x ^ 3 + D) = 0) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa using (cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := 0) (i := 1) (j := j)
      (Or.inl rfl) (by simpa using hx)).2
  · simpa using (cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := 0) (i := 1) (j := j) (ℓ := 0)
      (Or.inl rfl) le_rfl (by simpa using hx)).2

/-- For $D = 2^2(2j + 1)$ ($j \in \mathbb{N}$), $\nu_2(x^3 + D) = 2$ when $x \equiv 0 \pmod{2}$ and
$\nu_2(x^3 + D) = 0$ when $x \equiv 1 \pmod{2}$. -/
theorem padicValInt_cube_add_four_mul_odd (j : ℕ) (x : ℤ) :
    let D : ℤ := (2 : ℤ) ^ 2 * (2 * (j : ℤ) + 1)
    (x ≡ 0 [ZMOD 2] → padicValInt 2 (x ^ 3 + D) = 2) ∧
      (x ≡ 1 [ZMOD 2] → padicValInt 2 (x ^ 3 + D) = 0) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa using (cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := 0) (i := 2) (j := j)
      (Or.inr rfl) (by simpa using hx)).2
  · simpa using (cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := 0) (i := 2) (j := j) (ℓ := 0)
      (Or.inr rfl) le_rfl (by simpa using hx)).2

/-- Exact $2$-adic valuation of $x^3 + D$ across all dyadic congruence classes for
$D = 2^{3k + i}(2j + 1)$ with $k > 0$, $i \in \{1, 2\}$, and $j \in \mathbb{N}$:
$\nu_2(x^3 + D) = 0$ when $x$ is odd, $\nu_2(x^3 + D) = 3\ell$ when
$x \equiv 2^\ell \pmod{2^{\ell + 1}}$ for $1 \le \ell \le k$, and $\nu_2(x^3 + D) = 3k + i$ when
$x \equiv 0 \pmod{2^{k + 1}}$. -/
theorem padicValInt_cube_add_two_pow_three_mul_add_mul_odd {k i : ℕ} (hk : 0 < k)
    (hi : i = 1 ∨ i = 2) (j : ℕ) (x : ℤ) :
    let D : ℤ := (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1)
    (Odd x → padicValInt 2 (x ^ 3 + D) = 0) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
        x ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ (ℓ + 1)] →
          padicValInt 2 (x ^ 3 + D) = 3 * ℓ) ∧
      (x ≡ 0 [ZMOD (2 : ℤ) ^ (k + 1)] → padicValInt 2 (x ^ 3 + D) = 3 * k + i) := by
  intro D
  refine ⟨?_, fun ℓ _ hℓ hx ↦ ?_, fun hx ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    set m : ℕ := 3 * k + i - 1
    have hexp : 3 * k + i = m + 1 :=
      (Nat.sub_add_cancel
        (Nat.one_le_of_lt (Nat.add_pos_left (Nat.mul_pos (by decide) hk) i))).symm
    have hfact : (2 * t + 1) ^ 3 + D =
        (2 : ℤ) ^ 0 *
          (2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t +
            (2 : ℤ) ^ m * (2 * (j : ℤ) + 1)) + 1) := by
      dsimp only [D]
      rw [hexp, pow_succ]
      ring
    exact (padicValInt_two_of_eq_two_pow_mul_odd ⟨_, rfl⟩ hfact).2
  · exact (cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := k) (j := j) hi hℓ hx).2
  · exact (cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := k) (j := j) hi hx).2

/-- Pure-power specialization of `padicValInt_cube_add_two_pow_three_mul_add_mul_odd` at $j = 0$
for $D = 2^{3k + i}$ with $k > 0$ and $i \in \{1, 2\}$. -/
theorem padicValInt_cube_add_two_pow_three_mul_add {k i : ℕ} (hk : 0 < k)
    (hi : i = 1 ∨ i = 2) (x : ℤ) :
    let D : ℤ := (2 : ℤ) ^ (3 * k + i)
    (Odd x → padicValInt 2 (x ^ 3 + D) = 0) ∧
      (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
        x ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ (ℓ + 1)] →
          padicValInt 2 (x ^ 3 + D) = 3 * ℓ) ∧
      (x ≡ 0 [ZMOD (2 : ℤ) ^ (k + 1)] → padicValInt 2 (x ^ 3 + D) = 3 * k + i) := by
  simpa using padicValInt_cube_add_two_pow_three_mul_add_mul_odd hk hi 0 x

/-- Witness at $D = 48 = 2^4 \cdot 3$ that a positive integer outside
$\{2^{3k}(2j + 1) : k, j \ge 0\}$ need not have the form $2(2j + 1)$, $2^2(2j + 1)$, or a pure power
$2^{3k + i}$ when the odd factor $2j + 1$ is omitted from $2^{3k + i}(2j + 1)$. -/
theorem cubicFiniteCases_missing_odd_factor_witness :
    (0 : ℤ) < 48 ∧
      (∀ k j : ℕ, (48 : ℤ) ≠ (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) ∧
      (∀ j : ℕ, (48 : ℤ) ≠ 2 * (2 * (j : ℤ) + 1)) ∧
      (∀ j : ℕ, (48 : ℤ) ≠ (2 : ℤ) ^ 2 * (2 * (j : ℤ) + 1)) ∧
      (∀ k i : ℕ, (48 : ℤ) ≠ (2 : ℤ) ^ (3 * k + i)) := by
  refine ⟨by norm_num, ?_, fun j ↦ by omega, fun j ↦ by norm_num; omega, fun k i ↦ ?_⟩
  · have hnot : ¬ IsInfiniteCubicParam 48 :=
      (not_isInfiniteCubicParam_iff (by norm_num)).mpr ⟨1, 1, 1, Or.inl rfl, by norm_num⟩
    intro k j h48
    exact hnot (isInfiniteCubicParam_iff.mpr ⟨k, j, h48⟩)
  · set n : ℕ := 3 * k + i
    by_cases hn : n < 6
    · rcases n with _ | _ | _ | _ | _ | _ | n
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · omega
    · have hle : (64 : ℤ) ≤ (2 : ℤ) ^ n := by
        calc
          (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
          _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      omega

/-- For any positive integer $D > 0$ with $D \neq 2^{3k}(2j + 1)$ for all $k, j \in \mathbb{N}$,
the $2$-adic valuation tree of $x \mapsto x^3 + D$ is finite. -/
theorem finite_cubicValuationTree_of_not_isInfiniteCubicParam {D : ℤ} (hD : 0 < D)
    (hD_ne : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) :
    (Padic.totalIntTreeVertices (fun x ↦ x ^ 3 + D) 2).Finite := by
  have hnot : ¬ IsInfiniteCubicParam D := by
    rw [isInfiniteCubicParam_iff]
    push Not
    exact hD_ne
  obtain ⟨k, i, j, hi, rfl⟩ := (not_isInfiniteCubicParam_iff hD).mp hnot
  set D₀ : ℤ := (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1)
  let Q : Polynomial ℤ := Polynomial.X ^ 3 + Polynomial.C D₀
  have heval : (fun x : ℤ ↦ x ^ 3 + D₀) = fun x : ℤ ↦ Q.eval x := by
    ext x
    simp [Q]
  rw [heval, ← Set.not_infinite,
    Polynomial.infinite_totalIntTreeVertices_iff_forall_exists_pow_dvd]
  push Not
  refine ⟨3 * k + i + 1, fun x hdvd ↦ ?_⟩
  simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hdvd
  have hbound : x ^ 3 + D₀ ≠ 0 ∧ padicValInt 2 (x ^ 3 + D₀) ≤ 3 * k + i := by
    rcases int_dyadic_exhaustion k x with ⟨ℓ, hℓ, hmod⟩ | hmod0
    · obtain ⟨hne, hval⟩ :=
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := k) (j := j) hi (by omega) hmod
      exact ⟨hne, by dsimp only [D₀]; omega⟩
    · obtain ⟨hne, hval⟩ :=
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := k) (j := j) hi hmod0
      exact ⟨hne, by dsimp only [D₀]; omega⟩
  have hle : 3 * k + i + 1 ≤ padicValInt 2 (x ^ 3 + D₀) :=
    ((padicValInt_dvd_iff (p := 2) (3 * k + i + 1) (x ^ 3 + D₀)).mp hdvd).resolve_left hbound.1
  omega

/-- For $D > 0$, the $2$-adic valuation tree of $x \mapsto x^3 + D$ is infinite if and only if
$D = 2^{3k}(2j + 1)$ for some $k, j \in \mathbb{N}$. -/
theorem infinite_cubicValuationTree_iff_isInfiniteCubicParam {D : ℤ} (hD : 0 < D) :
    (Padic.totalIntTreeVertices (fun x ↦ x ^ 3 + D) 2).Infinite ↔ IsInfiniteCubicParam D := by
  refine ⟨fun hinf ↦ ?_, ?_⟩
  · by_contra hnot
    rw [isInfiniteCubicParam_iff] at hnot
    push Not at hnot
    exact hinf (finite_cubicValuationTree_of_not_isInfiniteCubicParam hD hnot)
  · rw [isInfiniteCubicParam_iff]
    rintro ⟨k, j, rfl⟩
    exact infinite_cubicValuationTree_of_eq_two_pow_three_mul_odd k j

/-! ### Main cubic Diophantine classification -/

/-- For any positive integer $D > 0$ with $D \neq 2^{3k}(2j + 1)$ for all $k, j \in \mathbb{N}$,
there are only finitely many natural exponents $c \in \mathbb{N}$ for which $x^3 + D = 2^c y$ has
an integer solution with $y$ odd. -/
theorem cubicMain_part_a_finite {D : ℤ} (hD : 0 < D)
    (hD_ne : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) :
    {c : ℕ | ∃ x y : ℤ, IsCubicTwoPowSol D x y c}.Finite := by
  have hnot : ¬ IsInfiniteCubicParam D := by
    rw [isInfiniteCubicParam_iff]
    push Not
    exact hD_ne
  obtain ⟨k, i, j, hi, rfl⟩ := (not_isInfiniteCubicParam_iff hD).mp hnot
  refine (Set.finite_lt_nat (3 * k + i + 1)).subset ?_
  rintro c ⟨x, y, hsol⟩
  have hc : padicValInt 2 (x ^ 3 + (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1)) = c :=
    (isCubicTwoPowSol_iff_padicValInt.mp hsol).2.1
  rcases int_dyadic_exhaustion k x with ⟨ℓ, hℓ, hmod⟩ | hmod0
  · have hval :=
      (cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := k) (j := j) hi (by omega) hmod).2
    change c < 3 * k + i + 1
    omega
  · have hval :=
      (cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := k) (j := j) hi hmod0).2
    change c < 3 * k + i + 1
    omega

/-- Integer-exponent counterpart of `cubicMain_part_a_finite`: for $D > 0$ with
$D \neq 2^{3k}(2j + 1)$ for all $k, j \in \mathbb{N}$, there are only finitely many integers
$c \in \mathbb{Z}$ for which $x^3 + D = 2^c y$ in $\mathbb{Q}$ has an integer solution $(x, y)$
with $y$ odd. -/
theorem cubicMain_part_a_finite_int {D : ℤ} (hD : 0 < D)
    (hD_ne : ∀ k j : ℕ, D ≠ (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) :
    {c : ℤ | ∃ x y : ℤ, IsIntCubicTwoPowSol D x y c}.Finite := by
  refine ((cubicMain_part_a_finite hD hD_ne).image Nat.cast).subset ?_
  rintro c ⟨x, y, hsol⟩
  obtain ⟨n, rfl, hsol_nat⟩ := isIntCubicTwoPowSol_iff_nat.mp hsol
  exact ⟨n, ⟨x, y, hsol_nat⟩, rfl⟩

/-- Counterexample at $D = 2$ ($j = 0$) witnessing the swapped parity in the $D = 2(2j + 1)$ case:
$(x, y, c) = (1, 3, 0)$ solves $x^3 + 2 = 2^c y$ with $x$ odd, $(x, y, c) = (2, 5, 1)$ solves it
with $x$ even, and no solution exists with $c = 0$ and $x$ even or with $c = 1$ and $x$ odd. -/
theorem cubicMain_part_a_i_swapped_parity_counterexample :
    (0 : ℤ) < 2 ∧ 2 = 2 * (2 * (0 : ℤ) + 1) ∧
      0 < (1 : ℤ) ∧ 0 < (3 : ℤ) ∧ IsCubicTwoPowSol 2 1 3 0 ∧ ¬ Even (1 : ℤ) ∧
      0 < (2 : ℤ) ∧ 0 < (5 : ℤ) ∧ IsCubicTwoPowSol 2 2 5 1 ∧ ¬ Odd (2 : ℤ) ∧
      (∀ x y : ℤ, ¬ (Even x ∧ IsCubicTwoPowSol 2 x y 0)) ∧
      (∀ x y : ℤ, ¬ (Odd x ∧ IsCubicTwoPowSol 2 x y 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isCubicTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩, ?_,
    by norm_num, by norm_num,
    isCubicTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    omega
  · rintro ⟨k, hk⟩
    omega
  · rintro x y ⟨⟨k, rfl⟩, hsol⟩
    rcases isCubicTwoPowSol_iff.mp hsol with ⟨hy, heq⟩
    exact hy ⟨4 * k ^ 3 + 1, by linarith [show (k + k) ^ 3 + 2 = 2 * (4 * k ^ 3 + 1) by ring]⟩
  · rintro x y ⟨⟨k, rfl⟩, hsol⟩
    rcases isCubicTwoPowSol_iff.mp hsol with ⟨_, heq⟩
    have hodd : (2 * k + 1) ^ 3 + 2 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k + 1) + 1 := by ring
    norm_num at heq
    omega

/-- Complete characterization of integer solutions to $x^3 + D = 2^c y$ with $y$ odd when
$D = 2(2j + 1)$ ($j \in \mathbb{N}$): either $c = 0$, $x$ is odd, and $y = x^3 + D$, or $c = 1$,
$x$ is even, and $2y = x^3 + D$. -/
theorem cubicMain_part_a_i_iff (j : ℕ) {x y : ℤ} {c : ℕ} :
    let D : ℤ := 2 * (2 * (j : ℤ) + 1)
    IsCubicTwoPowSol D x y c ↔
      (c = 0 ∧ Odd x ∧ y = x ^ 3 + D) ∨ (c = 1 ∧ Even x ∧ 2 * y = x ^ 3 + D) := by
  intro D
  have hD_eq : D = (2 : ℤ) ^ (3 * 0 + 1) * (2 * (j : ℤ) + 1) := by ring
  constructor
  · intro hsol
    have heq := (isCubicTwoPowSol_iff.mp hsol).2
    have hc := (isCubicTwoPowSol_iff_padicValInt.mp hsol).2.1
    rcases Int.even_or_odd x with ⟨t, rfl⟩ | hx_odd
    · have hmod : t + t ≡ 0 [ZMOD 2] := by
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨t, by ring⟩
      have hval : padicValInt 2 ((t + t) ^ 3 + D) = 1 :=
        (padicValInt_cube_add_two_mul_odd j (t + t)).1 hmod
      have hc1 : c = 1 := hc.symm.trans hval
      subst hc1
      exact Or.inr ⟨rfl, ⟨t, rfl⟩, by linarith⟩
    · obtain ⟨t, ht⟩ := hx_odd
      have hmod : x ≡ 1 [ZMOD 2] := by
        rw [ht, Int.modEq_iff_dvd]
        exact ⟨-t, by ring⟩
      have hval : padicValInt 2 (x ^ 3 + D) = 0 :=
        (padicValInt_cube_add_two_mul_odd j x).2 hmod
      have hc0 : c = 0 := hc.symm.trans hval
      subst hc0
      exact Or.inl ⟨rfl, ⟨t, ht⟩, by linarith⟩
  · rintro (⟨rfl, ⟨t, rfl⟩, rfl⟩ | ⟨rfl, ⟨t, rfl⟩, hy_eq⟩)
    · have hmod : 2 * t + 1 ≡ (2 : ℤ) ^ 0 [ZMOD (2 : ℤ) ^ (0 + 1)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-t, by ring⟩
      obtain ⟨hne, hval⟩ := hD_eq ▸
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := 0) (j := j) (Or.inl rfl) le_rfl hmod
      exact isCubicTwoPowSol_of_padicValInt_eq hne hval (by ring)
    · have hmod : t + t ≡ 0 [ZMOD (2 : ℤ) ^ (0 + 1)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨t, by ring⟩
      obtain ⟨hne, hval⟩ := hD_eq ▸
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := 0) (j := j) (Or.inl rfl) hmod
      exact isCubicTwoPowSol_of_padicValInt_eq hne hval (by simpa using hy_eq)

/-- Complete characterization of integer solutions to $x^3 + D = 2^c y$ with $y$ odd when
$D = 2^2(2j + 1)$ ($j \in \mathbb{N}$): either $c = 0$, $x$ is odd, and $y = x^3 + D$, or $c = 2$,
$x$ is even, and $4y = x^3 + D$. -/
theorem cubicMain_part_a_ii_iff (j : ℕ) {x y : ℤ} {c : ℕ} :
    let D : ℤ := (2 : ℤ) ^ 2 * (2 * (j : ℤ) + 1)
    IsCubicTwoPowSol D x y c ↔
      (c = 0 ∧ Odd x ∧ y = x ^ 3 + D) ∨ (c = 2 ∧ Even x ∧ 4 * y = x ^ 3 + D) := by
  intro D
  have hD_eq : D = (2 : ℤ) ^ (3 * 0 + 2) * (2 * (j : ℤ) + 1) := by ring
  constructor
  · intro hsol
    have heq := (isCubicTwoPowSol_iff.mp hsol).2
    have hc := (isCubicTwoPowSol_iff_padicValInt.mp hsol).2.1
    rcases Int.even_or_odd x with ⟨t, rfl⟩ | hx_odd
    · have hmod : t + t ≡ 0 [ZMOD 2] := by
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨t, by ring⟩
      have hval : padicValInt 2 ((t + t) ^ 3 + D) = 2 :=
        (padicValInt_cube_add_four_mul_odd j (t + t)).1 hmod
      have hc2 : c = 2 := hc.symm.trans hval
      subst hc2
      exact Or.inr ⟨rfl, ⟨t, rfl⟩, by linarith⟩
    · obtain ⟨t, ht⟩ := hx_odd
      have hmod : x ≡ 1 [ZMOD 2] := by
        rw [ht, Int.modEq_iff_dvd]
        exact ⟨-t, by ring⟩
      have hval : padicValInt 2 (x ^ 3 + D) = 0 :=
        (padicValInt_cube_add_four_mul_odd j x).2 hmod
      have hc0 : c = 0 := hc.symm.trans hval
      subst hc0
      exact Or.inl ⟨rfl, ⟨t, ht⟩, by linarith⟩
  · rintro (⟨rfl, ⟨t, rfl⟩, rfl⟩ | ⟨rfl, ⟨t, rfl⟩, hy_eq⟩)
    · have hmod : 2 * t + 1 ≡ (2 : ℤ) ^ 0 [ZMOD (2 : ℤ) ^ (0 + 1)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-t, by ring⟩
      obtain ⟨hne, hval⟩ := hD_eq ▸
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := 0) (j := j) (Or.inr rfl) le_rfl hmod
      exact isCubicTwoPowSol_of_padicValInt_eq hne hval (by ring)
    · have hmod : t + t ≡ 0 [ZMOD (2 : ℤ) ^ (0 + 1)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact ⟨t, by ring⟩
      obtain ⟨hne, hval⟩ := hD_eq ▸
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := 0) (j := j) (Or.inr rfl) hmod
      exact isCubicTwoPowSol_of_padicValInt_eq hne hval (by simpa using hy_eq)

/-- Counterexample at $k = 1$, $i = 2$, $D = 32 = 2^{3 \cdot 1 + 2}$, $\ell = 2 < 1 + 2$, and
$x = 4 \equiv 2^2 \pmod{2^3}$ witnessing that the branch bound is $\ell < k + 1$ rather than
$\ell < k + i$: $4^3 + 32 = 96 = 2^5 \cdot 3$ yields $c = 5$ rather than $3\ell = 6$, and
$x^3 + 32 = 2^6 y$ has no integer solution with $y$ odd. -/
theorem cubicMain_part_a_iii_bound_counterexample :
    (32 : ℤ) = (2 : ℤ) ^ (3 * 1 + 2) ∧ 2 < 1 + 2 ∧
      (4 : ℤ) ≡ (2 : ℤ) ^ 2 [ZMOD (2 : ℤ) ^ (2 + 1)] ∧ 0 < (4 : ℤ) ∧
      IsCubicTwoPowSol 32 4 3 5 ∧
      (∀ x y : ℤ, ¬ IsCubicTwoPowSol 32 x y (3 * 2)) := by
  refine ⟨by norm_num, by omega, rfl, by norm_num,
    isCubicTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩, fun x y hsol ↦ ?_⟩
  have hc := (isCubicTwoPowSol_iff_padicValInt.mp hsol).2.1
  have h32 : (32 : ℤ) = (2 : ℤ) ^ (3 * 1 + 2) * (2 * (0 : ℤ) + 1) := by norm_num
  rcases int_dyadic_exhaustion 1 x with ⟨ℓ, hℓ, hmod⟩ | hmod0
  · have hval := h32 ▸ (cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := 1) (j := 0)
      (Or.inr rfl) (by omega) hmod).2
    omega
  · have hval := h32 ▸ (cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := 1) (j := 0)
      (Or.inr rfl) hmod0).2
    omega

/-- Complete characterization of integer solutions to $x^3 + D = 2^c y$ with $y$ odd for
$D = 2^{3k + i}(2j + 1)$ ($k > 0$, $i \in \{1, 2\}$, $j \in \mathbb{N}$): $(x, y, c)$ is a
solution if and only if $2^c y = x^3 + D$ and either $x \equiv 2^\ell \pmod{2^{\ell + 1}}$ with
$c = 3\ell$ for some $\ell < k + 1$, or $x \equiv 0 \pmod{2^{k + 1}}$ with $c = 3k + i$. -/
theorem cubicMain_part_a_iii_iff {k i : ℕ} (hk : 0 < k) (hi : i = 1 ∨ i = 2) (j : ℕ)
    {x y : ℤ} {c : ℕ} :
    let D : ℤ := (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1)
    IsCubicTwoPowSol D x y c ↔
      ((∃ ℓ : ℕ, ℓ < k + 1 ∧ x ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ (ℓ + 1)] ∧ c = 3 * ℓ) ∨
        (x ≡ 0 [ZMOD (2 : ℤ) ^ (k + 1)] ∧ c = 3 * k + i)) ∧
      (2 : ℤ) ^ c * y = x ^ 3 + D := by
  intro D
  have hprop := padicValInt_cube_add_two_pow_three_mul_add_mul_odd hk hi j x
  constructor
  · intro hsol
    have heq := (isCubicTwoPowSol_iff.mp hsol).2.symm
    have hc := (isCubicTwoPowSol_iff_padicValInt.mp hsol).2.1
    refine ⟨?_, heq⟩
    rcases int_dyadic_exhaustion k x with ⟨ℓ, hℓ, hmod⟩ | hmod0
    · rcases ℓ with _ | ℓ
      · obtain ⟨t, ht⟩ := hmod.symm.dvd
        norm_num at ht
        have hodd : Odd x := ⟨t, by omega⟩
        exact Or.inl ⟨0, hℓ, hmod, hc.symm.trans (hprop.1 hodd)⟩
      · exact Or.inl ⟨ℓ + 1, hℓ, hmod,
          hc.symm.trans (hprop.2.1 (ℓ + 1) (by omega) (by omega) hmod)⟩
    · exact Or.inr ⟨hmod0, hc.symm.trans (hprop.2.2 hmod0)⟩
  · rintro ⟨(⟨ℓ, hℓ, hmod, rfl⟩ | ⟨hmod0, rfl⟩), hy_eq⟩
    · obtain ⟨hne, hval⟩ :=
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq (k := k) (j := j) hi (by omega) hmod
      exact isCubicTwoPowSol_of_padicValInt_eq hne hval hy_eq
    · obtain ⟨hne, hval⟩ :=
        cube_add_two_pow_three_mul_add_mul_odd_of_modEq_zero (k := k) (j := j) hi hmod0
      exact isCubicTwoPowSol_of_padicValInt_eq hne hval hy_eq

/-- Pure-power corollary of `cubicMain_part_a_iii_iff` at $j = 0$ characterizing integer solutions
to $x^3 + 2^{3k + i} = 2^c y$ with $y$ odd for $k > 0$ and $i \in \{1, 2\}$. -/
theorem cubicMain_part_a_iii_pow_iff {k i : ℕ} (hk : 0 < k) (hi : i = 1 ∨ i = 2)
    {x y : ℤ} {c : ℕ} :
    let D : ℤ := (2 : ℤ) ^ (3 * k + i)
    IsCubicTwoPowSol D x y c ↔
      ((∃ ℓ : ℕ, ℓ < k + 1 ∧ x ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ (ℓ + 1)] ∧ c = 3 * ℓ) ∨
        (x ≡ 0 [ZMOD (2 : ℤ) ^ (k + 1)] ∧ c = 3 * k + i)) ∧
      (2 : ℤ) ^ c * y = x ^ 3 + D := by
  simpa using cubicMain_part_a_iii_iff hk hi 0 (x := x) (y := y) (c := c)

/-- Exact characterization of solvable exponents $c \in \mathbb{N}$ for
$x^3 + 2^{3k}(2j + 1) = 2^c y$ with $y$ odd ($k, j \in \mathbb{N}$): an integer solution exists if
and only if either $c = 3\ell$ for some $\ell < k$ or $c \ge 3k$. -/
theorem exists_isCubicTwoPowSol_two_pow_three_mul_odd_iff (k j c : ℕ) :
    (∃ x y : ℤ, IsCubicTwoPowSol ((2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) x y c) ↔
      (∃ ℓ < k, c = 3 * ℓ) ∨ 3 * k ≤ c := by
  set D : ℤ := (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)
  constructor
  · rintro ⟨x, y, hsol⟩
    by_cases hge : 3 * k ≤ c
    · exact Or.inr hge
    · have hk_pos : 0 < k := by omega
      have hsub : k - 1 + 1 = k := by omega
      rcases int_dyadic_exhaustion (k - 1) x with ⟨ℓ, hℓ, hmod⟩ | hmod0
      · have hℓ_lt : ℓ < k := by omega
        obtain ⟨t, ht⟩ := hmod.symm.dvd
        have hx_eq : x = (2 : ℤ) ^ ℓ * (2 * t + 1) := by
          rw [pow_succ] at ht
          linear_combination ht
        set d : ℕ := 3 * k - 3 * ℓ - 1
        have hexp : 3 * k = 3 * ℓ + (d + 1) := by omega
        have hfact : x ^ 3 + D =
            (2 : ℤ) ^ (3 * ℓ) *
              (2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t + (2 : ℤ) ^ d * (2 * (j : ℤ) + 1)) + 1) := by
          dsimp only [D]
          rw [hx_eq, hexp, pow_add, pow_succ]
          have hc3 : ((2 : ℤ) ^ ℓ) ^ 3 = (2 : ℤ) ^ (3 * ℓ) := by rw [← pow_mul, mul_comm]
          linear_combination (2 * t + 1) ^ 3 * hc3
        have hval := (padicValInt_two_of_eq_two_pow_mul_odd ⟨_, rfl⟩ hfact).2
        have hc_eq := (isCubicTwoPowSol_iff_padicValInt.mp hsol).2.1
        exact Or.inl ⟨ℓ, hℓ_lt, hc_eq.symm.trans hval⟩
      · rw [hsub] at hmod0
        obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp hmod0
        rcases isCubicTwoPowSol_iff.mp hsol with ⟨hy_odd, heq⟩
        set d : ℕ := 3 * k - c - 1
        have hexp : 3 * k = c + (d + 1) := by omega
        have hdiv : (2 : ℤ) ^ c * y =
            (2 : ℤ) ^ c * (2 * ((2 : ℤ) ^ d * (t ^ 3 + (2 * (j : ℤ) + 1)))) := by
          calc
            (2 : ℤ) ^ c * y = x ^ 3 + D := heq.symm
            _ = ((2 : ℤ) ^ k * t) ^ 3 + (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1) := by rw [ht]
            _ = (2 : ℤ) ^ (3 * k) * (t ^ 3 + (2 * (j : ℤ) + 1)) := by
                rw [mul_pow, ← pow_mul]
                ring
            _ = (2 : ℤ) ^ c * (2 * ((2 : ℤ) ^ d * (t ^ 3 + (2 * (j : ℤ) + 1)))) := by
                rw [hexp, pow_add, pow_succ]
                ring
        have hy_even : y = 2 * ((2 : ℤ) ^ d * (t ^ 3 + (2 * (j : ℤ) + 1))) :=
          mul_left_cancel₀ (pow_ne_zero c (by decide)) hdiv
        exact False.elim (hy_odd ⟨_, hy_even⟩)
  · rintro (⟨ℓ, hℓ, rfl⟩ | hge)
    · set d : ℕ := 3 * k - 3 * ℓ - 1
      have hexp : 3 * k = 3 * ℓ + (d + 1) := by omega
      let y : ℤ := 2 * ((2 : ℤ) ^ d * (2 * (j : ℤ) + 1)) + 1
      refine ⟨(2 : ℤ) ^ ℓ, y, isCubicTwoPowSol_iff.mpr ⟨by dsimp only [y]; omega, ?_⟩⟩
      dsimp only [D, y]
      have hc3 : ((2 : ℤ) ^ ℓ) ^ 3 = (2 : ℤ) ^ (3 * ℓ) := by rw [← pow_mul, mul_comm]
      rw [hc3, hexp, pow_add, pow_succ]
      ring
    · set r : ℕ := c - 3 * k
      have hc_eq : c = 3 * k + r := by omega
      obtain ⟨x₀, _, hx₀_pos, hx₀_val⟩ := exists_pos_padicValInt_cube_add_odd j r
      let y₀ : ℤ := (x₀ ^ 3 + (2 * (j : ℤ) + 1)) / (2 : ℤ) ^ r
      rcases isCubicTwoPowSol_iff.mp
          ((isCubicTwoPowSol_iff_padicValInt (y := y₀)).mpr ⟨hx₀_pos.ne', hx₀_val, rfl⟩) with
        ⟨hy_odd, hy_eq⟩
      refine ⟨(2 : ℤ) ^ k * x₀, y₀, isCubicTwoPowSol_iff.mpr ⟨hy_odd, ?_⟩⟩
      dsimp only [D]
      calc
        ((2 : ℤ) ^ k * x₀) ^ 3 + (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)
            = (2 : ℤ) ^ (3 * k) * (x₀ ^ 3 + (2 * (j : ℤ) + 1)) := by
              rw [mul_pow, ← pow_mul]
              ring
        _ = (2 : ℤ) ^ (3 * k) * ((2 : ℤ) ^ r * y₀) := by rw [hy_eq]
        _ = (2 : ℤ) ^ c * y₀ := by rw [hc_eq, pow_add, mul_assoc]

/-- For all $k, j \in \mathbb{N}$ and $D = 2^{3k}(2j + 1)$, the equation $x^3 + D = 2^c y$ with $y$
odd has integer solutions $(x, y)$ for all natural exponents $c \in \mathbb{N}$ outside a finite
set. -/
theorem cubicMain_part_b (k j : ℕ) :
    let D : ℤ := (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)
    {c : ℕ | ¬ ∃ x y : ℤ, IsCubicTwoPowSol D x y c}.Finite := by
  refine (Set.finite_lt_nat (3 * k)).subset ?_
  intro c hc
  change c < 3 * k
  by_contra hge
  exact hc ((exists_isCubicTwoPowSol_two_pow_three_mul_odd_iff k j c).mpr
    (Or.inr (not_lt.mp hge)))

/-- Positive-integer strengthening of `cubicMain_part_b`: for all $k, j \in \mathbb{N}$ and
$D = 2^{3k}(2j + 1)$, the equation $x^3 + D = 2^c y$ with $y$ odd has positive integer solutions
$x > 0$, $y > 0$ for all natural exponents $c \in \mathbb{N}$ outside a finite set. -/
theorem cubicMain_part_b_pos (k j : ℕ) :
    let D : ℤ := (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)
    {c : ℕ | ¬ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsCubicTwoPowSol D x y c}.Finite := by
  intro D
  have hD : 0 < D := by positivity
  refine (cubicMain_part_b k j).subset ?_
  intro c hc hsol
  exact hc ((exists_isCubicTwoPowSol_iff_exists_pos hD c).mp hsol)

/-- Nontrivial-solution counterpart of `cubicMain_part_b`: for all $k, j \in \mathbb{N}$ and
$D = 2^{3k}(2j + 1)$, the equation $x^3 + D = 2^c y$ with $y$ odd has nontrivial integer
solutions $(x, y)$ with $x \ne 0$ for all natural exponents $c \in \mathbb{N}$ outside a finite
set. -/
theorem cubicMain_part_b_ne_zero (k j : ℕ) :
    let D : ℤ := (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)
    {c : ℕ | ¬ ∃ x y : ℤ, x ≠ 0 ∧ IsCubicTwoPowSol D x y c}.Finite := by
  intro D
  have hD : 0 < D := by positivity
  refine (cubicMain_part_b k j).subset ?_
  intro c hc hsol
  exact hc ((exists_isCubicTwoPowSol_iff_exists_ne_zero hD c).mp hsol)

/-- Verification of the twenty tabulated sample solution rows $(x, y, c)$ to $x^3 + D = 2^c y$
with $y$ odd for even $D \in \{2, 4, \dots, 46\}$ with $8 \nmid D$ or $D \in \{16, 32\}$. -/
theorem table_deg3_sample_solutions :
    (IsCubicTwoPowSol 2 1 3 0 ∧ IsCubicTwoPowSol 2 2 5 1) ∧
      (IsCubicTwoPowSol 4 1 5 0 ∧ IsCubicTwoPowSol 4 2 3 2) ∧
      (IsCubicTwoPowSol 6 1 7 0 ∧ IsCubicTwoPowSol 6 2 7 1) ∧
      (IsCubicTwoPowSol 10 1 11 0 ∧ IsCubicTwoPowSol 10 2 9 1) ∧
      (IsCubicTwoPowSol 12 1 13 0 ∧ IsCubicTwoPowSol 12 2 5 2) ∧
      (IsCubicTwoPowSol 14 1 15 0 ∧ IsCubicTwoPowSol 14 2 11 1) ∧
      (IsCubicTwoPowSol 16 1 17 0 ∧ IsCubicTwoPowSol 16 2 3 3 ∧ IsCubicTwoPowSol 16 4 5 4) ∧
      (IsCubicTwoPowSol 18 1 19 0 ∧ IsCubicTwoPowSol 18 2 13 1) ∧
      (IsCubicTwoPowSol 20 1 21 0 ∧ IsCubicTwoPowSol 20 2 7 2) ∧
      (IsCubicTwoPowSol 22 1 23 0 ∧ IsCubicTwoPowSol 22 2 15 1) ∧
      (IsCubicTwoPowSol 26 1 27 0 ∧ IsCubicTwoPowSol 26 2 17 1) ∧
      (IsCubicTwoPowSol 28 1 29 0 ∧ IsCubicTwoPowSol 28 2 9 2) ∧
      (IsCubicTwoPowSol 30 1 31 0 ∧ IsCubicTwoPowSol 30 2 19 1) ∧
      (IsCubicTwoPowSol 32 1 33 0 ∧ IsCubicTwoPowSol 32 2 5 3 ∧ IsCubicTwoPowSol 32 4 3 5) ∧
      (IsCubicTwoPowSol 34 1 35 0 ∧ IsCubicTwoPowSol 34 2 21 1) ∧
      (IsCubicTwoPowSol 36 1 37 0 ∧ IsCubicTwoPowSol 36 2 11 2) ∧
      (IsCubicTwoPowSol 38 1 39 0 ∧ IsCubicTwoPowSol 38 2 23 1) ∧
      (IsCubicTwoPowSol 42 1 43 0 ∧ IsCubicTwoPowSol 42 2 25 1) ∧
      (IsCubicTwoPowSol 44 1 45 0 ∧ IsCubicTwoPowSol 44 2 13 2) ∧
      (IsCubicTwoPowSol 46 1 47 0 ∧ IsCubicTwoPowSol 46 2 27 1) := by
  repeat' constructor
  all_goals exact isCubicTwoPowSol_iff.mpr ⟨by decide, by norm_num⟩

end Papers.arxiv_2105_03352

end
