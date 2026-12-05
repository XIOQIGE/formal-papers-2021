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
# Worked $2$-adic Valuation-Tree Examples for $x^2 + D = 2^c y$ and $x^3 + 1 = 2^c y$

Complete solution classifications, $2$-adic valuation formulas, tree-finiteness witnesses, and
parity analyses for the concrete quadratic and cubic Diophantine equations $x^2 + 1 = 2^c y$,
$x^2 + 3 = 2^c y$, $x^2 + 4 = 2^c y$, and $x^3 + 1 = 2^c y$ from Section 5 (``)
of Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson,
*Solving Quadratic and Cubic Diophantine Equations using 2-adic Valuation Trees*
(`arXiv:2105.03352v1`).

## Main declarations

- **Quadratic example $x^2 + 1 = 2^c y$**:
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_one`: $\nu_2(n^2 + 1) = 0$ for even $n$ and
    $\nu_2(n^2 + 1) = 1$ for odd $n$.
  - `Papers.arxiv_2105_03352.finite_quadValuationTree_one`: finiteness of the $2$-adic valuation
    tree of $x \mapsto x^2 + 1$.
  - `Papers.arxiv_2105_03352.not_exists_sq_add_one_eq_two_pow_mul`: $x^2 + 1 = 2^c y$ has no
    integer solutions $(x, y)$ whenever $c \notin \{0, 1\}$.
  - `Papers.arxiv_2105_03352.odd_of_sq_add_one_c_zero_even`,
    `Papers.arxiv_2105_03352.sq_add_one_c_one_odd_not_even_counterexample`,
    `Papers.arxiv_2105_03352.odd_of_sq_add_one_c_one_odd`: parity of $y$ at $c = 0$ and $c = 1$,
    together with a concrete counterexample to the stated evenness of $y$ at $c = 1$.
  - `Papers.arxiv_2105_03352.isQuadTwoPowSol_one_iff`: complete classification of solutions
    $(x, y, c)$ with $2 \nmid y$ to $x^2 + 1 = 2^c y$.
- **Quadratic example $x^2 + 3 = 2^c y$**:
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_three`: $\nu_2(n^2 + 3) = 0$ for even $n$ and
    $\nu_2(n^2 + 3) = 2$ for odd $n$.
  - `Papers.arxiv_2105_03352.finite_quadValuationTree_three`: finiteness of the $2$-adic valuation
    tree of $x \mapsto x^2 + 3$.
  - `Papers.arxiv_2105_03352.not_exists_isQuadTwoPowSol_three_of_ne`: $x^2 + 3 = 2^c y$ with
    $2 \nmid y$ has no integer solutions whenever $c \notin \{0, 2\}$.
  - `Papers.arxiv_2105_03352.odd_of_sq_add_three_c_zero_even`,
    `Papers.arxiv_2105_03352.sq_add_three_c_two_odd_not_even_counterexample`,
    `Papers.arxiv_2105_03352.odd_of_sq_add_three_c_two_odd`: parity of $y$ at $c = 0$ and $c = 2$,
    together with concrete counterexamples to the stated evenness of $y$ at $c = 2$.
  - `Papers.arxiv_2105_03352.isQuadTwoPowSol_three_iff`: complete classification of solutions
    $(x, y, c)$ with $2 \nmid y$ to $x^2 + 3 = 2^c y$.
- **Quadratic example $x^2 + 4 = 2^c y$**:
  - `Papers.arxiv_2105_03352.padicValInt_sq_add_four`: $\nu_2(n^2 + 4) = 0$ for odd $n$,
    $\nu_2(n^2 + 4) = 2$ for $n \equiv 0 \pmod{4}$, and $\nu_2(n^2 + 4) = 3$ for
    $n \equiv 2 \pmod{4}$.
  - `Papers.arxiv_2105_03352.finite_quadValuationTree_four`: finiteness of the $2$-adic valuation
    tree of $x \mapsto x^2 + 4$.
  - `Papers.arxiv_2105_03352.not_exists_isQuadTwoPowSol_four_of_ne`: $x^2 + 4 = 2^c y$ with
    $2 \nmid y$ has no integer solutions whenever $c \notin \{0, 2, 3\}$.
  - `Papers.arxiv_2105_03352.isQuadTwoPowSol_four_iff`: complete classification of solutions
    $(x, y, c)$ with $2 \nmid y$ to $x^2 + 4 = 2^c y$.
- **Cubic example $x^3 + 1 = 2^c y$**:
  - `Papers.arxiv_2105_03352.padicValInt_cube_add_one_eq`: $n^3 + 1 \ne 0$ and
    $\nu_2(n^3 + 1) = c$ whenever $n \equiv 2^c - 1 \pmod{2^{c + 1}}$.
  - `Papers.arxiv_2105_03352.infinite_cubicValuationTree_one`: infinitude of the $2$-adic
    valuation tree of $x \mapsto x^3 + 1$.
  - `Papers.arxiv_2105_03352.isCubicTwoPowSol_one_iff`: complete congruence characterization of
    solutions $(x, y, c)$ with $2 \nmid y$ to $x^3 + 1 = 2^c y$.
  - `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_one`: existence of positive integer
    solutions $(x, y)$ with $x \equiv 2^c - 1 \pmod{2^{c + 1}}$ and $2 \nmid y$ to
    $x^3 + 1 = 2^c y$ for every $c \in \mathbb{N}$.

## Source correspondence

- Section 5 (``, `arXiv:2105.03352v1`):
  - First theorem of Section 5 ($x^2 + 1 = 2^c y$, ``):
    `Papers.arxiv_2105_03352.padicValInt_sq_add_one`,
    `Papers.arxiv_2105_03352.finite_quadValuationTree_one`,
    `Papers.arxiv_2105_03352.not_exists_sq_add_one_eq_two_pow_mul`,
    `Papers.arxiv_2105_03352.odd_of_sq_add_one_c_zero_even`,
    `Papers.arxiv_2105_03352.sq_add_one_c_one_odd_not_even_counterexample`,
    `Papers.arxiv_2105_03352.odd_of_sq_add_one_c_one_odd`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_one_iff`.
  - Second theorem of Section 5 ($x^2 + 3 = 2^c y$, ``, ``,
    ``): `Papers.arxiv_2105_03352.padicValInt_sq_add_three`,
    `Papers.arxiv_2105_03352.finite_quadValuationTree_three`,
    `Papers.arxiv_2105_03352.not_exists_isQuadTwoPowSol_three_of_ne`,
    `Papers.arxiv_2105_03352.odd_of_sq_add_three_c_zero_even`,
    `Papers.arxiv_2105_03352.sq_add_three_c_two_odd_not_even_counterexample`,
    `Papers.arxiv_2105_03352.odd_of_sq_add_three_c_two_odd`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_three_iff`.
  - Third theorem of Section 5 ($x^2 + 4 = 2^c y$, ``, ``,
    ``, ``):
    `Papers.arxiv_2105_03352.padicValInt_sq_add_four`,
    `Papers.arxiv_2105_03352.finite_quadValuationTree_four`,
    `Papers.arxiv_2105_03352.not_exists_isQuadTwoPowSol_four_of_ne`,
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_four_iff`.
  - Fourth theorem of Section 5 ($x^3 + 1 = 2^c y$, ``,
    ``): `Papers.arxiv_2105_03352.padicValInt_cube_add_one_eq`,
    `Papers.arxiv_2105_03352.infinite_cubicValuationTree_one`,
    `Papers.arxiv_2105_03352.isCubicTwoPowSol_one_iff`,
    `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_one`.

## Formalization Notes

- **Parity typo `"y is even whenever x is odd"` in the first two theorems of Section 5
  (`arXiv:2105.03352v1`, ``)**:
  - In the first theorem of Section 5 (for $x^2 + 1 = 2^c y$), the statement reads *"If $c = 1$,
    $y$ is even whenever $x$ is odd"*. For every odd integer $x = 2k + 1$, one has
    $x^2 + 1 = 2(2k^2 + 2k + 1)$, so $y = 2(k^2 + k) + 1$ is odd rather than even (matching the
    subsequent paragraph's requirement $2 \nmid y$). The positive integer solution
    $(x, y, c) = (1, 1, 1)$ is recorded in
    `Papers.arxiv_2105_03352.sq_add_one_c_one_odd_not_even_counterexample`, and the repaired
    parity implication is proved in `Papers.arxiv_2105_03352.odd_of_sq_add_one_c_one_odd`.
  - In the second theorem of Section 5 (for $x^2 + 3 = 2^c y$), the statement similarly reads
    *"If $c = 2$, $y$ is even whenever $x$ is odd"*. For every odd integer $x = 2k + 1$, one has
    $x^2 + 3 = 4(k^2 + k + 1)$, so $y = k(k + 1) + 1$ is odd rather than even (matching the proof's
    explicit condition that $y$ is odd). The positive integer solutions $(x, y, c) = (1, 1, 2)$ and
    $(3, 3, 2)$ are recorded in
    `Papers.arxiv_2105_03352.sq_add_three_c_two_odd_not_even_counterexample`, and the repaired
    parity implication is proved in `Papers.arxiv_2105_03352.odd_of_sq_add_three_c_two_odd`.
-/

public section

namespace Papers.arxiv_2105_03352

/-! ### Private arithmetic helpers -/

private lemma not_two_dvd_of_odd {y : ℤ} (hy : Odd y) : ¬ ((2 : ℤ) ∣ y) := by
  rcases hy with ⟨k, rfl⟩
  omega

private lemma ne_zero_and_padicValInt_eq_of_odd_mul {a y : ℤ} {c : ℕ}
    (hy : ¬ ((2 : ℤ) ∣ y)) (heq : a = (2 : ℤ) ^ c * y) :
    a ≠ 0 ∧ padicValInt 2 a = c := by
  have hsol : IsQuadTwoPowSol a 0 y c := isQuadTwoPowSol_iff.mpr ⟨hy, by linarith⟩
  have h := isQuadTwoPowSol_iff_padicValInt.mp hsol
  have h0 : (0 : ℤ) ^ 2 + a = a := by ring
  rw [h0] at h
  exact ⟨h.1, h.2.1⟩

private lemma odd_sq_add_self_add_one (k : ℤ) : Odd (k ^ 2 + k + 1) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩
  · exact ⟨2 * m ^ 2 + 3 * m + 1, by ring⟩

private lemma odd_sq_sub_self_add_one (k : ℤ) : Odd (k ^ 2 - k + 1) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

private lemma odd_or_modEq_zero_or_modEq_two_four (x : ℤ) :
    Odd x ∨ x ≡ 0 [ZMOD 4] ∨ x ≡ 2 [ZMOD 4] := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | hx
  · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr (Or.inl (Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩))
    · exact Or.inr (Or.inr (Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩))
  · exact Or.inl hx

private lemma two_pow_dvd_of_mul_odd (c : ℕ) {a b : ℤ} (hb : ¬ ((2 : ℤ) ∣ b)) :
    (2 : ℤ) ^ c ∣ a * b → (2 : ℤ) ^ c ∣ a := by
  induction c generalizing a with
  | zero =>
    intro _
    exact one_dvd a
  | succ c ih =>
    rintro ⟨q, hq⟩
    have ha_even : Even a := by
      by_contra ha_not_even
      obtain ⟨u, rfl⟩ := Int.not_even_iff_odd.mp ha_not_even
      have hb_not_even : ¬ Even b := fun ⟨v, hv⟩ ↦ hb ⟨v, by omega⟩
      obtain ⟨v, rfl⟩ := Int.not_even_iff_odd.mp hb_not_even
      have hmul : (2 * u + 1) * (2 * v + 1) = 2 * (2 * u * v + u + v) + 1 := by ring
      have hrhs : (2 : ℤ) ^ (c + 1) * q = 2 * ((2 : ℤ) ^ c * q) := by rw [pow_succ]; ring
      omega
    rcases ha_even with ⟨a', rfl⟩
    have hq' : a' * b = (2 : ℤ) ^ c * q := by
      have hrhs : (2 : ℤ) ^ (c + 1) * q = 2 * ((2 : ℤ) ^ c * q) := by rw [pow_succ]; ring
      linarith
    rcases ih ⟨q, hq'⟩ with ⟨r, hr⟩
    exact ⟨r, by rw [hr, pow_succ]; ring⟩

/-! ### Quadratic example $x^2 + 1 = 2^c y$ -/

/-- For every integer $n$, the $2$-adic valuation of $n^2 + 1$ equals $0$ when $n$ is even and $1$
when $n$ is odd. -/
theorem padicValInt_sq_add_one (n : ℤ) :
    (Even n → padicValInt 2 (n ^ 2 + 1) = 0) ∧ (Odd n → padicValInt 2 (n ^ 2 + 1) = 1) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · subst hk
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := 4 * k ^ 2 + 1) (c := 0)
      (by omega) (by ring)).2
  · subst hk
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := 2 * (k ^ 2 + k) + 1) (c := 1)
      (by omega) (by ring)).2

/-- The $2$-adic valuation tree of the quadratic polynomial $x \mapsto x^2 + 1$ has finitely many
vertices. -/
theorem finite_quadValuationTree_one :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 1) 2).Finite :=
  Polynomial.finite_totalIntTreeVertices_X_sq_add_one

/-- For every natural exponent $c \notin \{0, 1\}$, the Diophantine equation $x^2 + 1 = 2^c y$ has
no integer solutions $(x, y)$. -/
theorem not_exists_sq_add_one_eq_two_pow_mul {c : ℕ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ ∃ x y : ℤ, x ^ 2 + 1 = (2 : ℤ) ^ c * y := by
  rintro ⟨x, y, heq⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ c by omega)
  have hrhs : (2 : ℤ) ^ (2 + m) * y = 4 * ((2 : ℤ) ^ m * y) := by rw [pow_add]; ring
  rw [hrhs] at heq
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hlhs : (k + k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    omega
  · have hlhs : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
    omega

/-- Whenever $x$ is an even integer and $x^2 + 1 = 2^0 y$, the integer $y$ is odd. -/
theorem odd_of_sq_add_one_c_zero_even {x y : ℤ} (hx : Even x)
    (heq : x ^ 2 + 1 = (2 : ℤ) ^ 0 * y) : Odd y := by
  rcases hx with ⟨k, rfl⟩
  exact ⟨2 * k ^ 2, by linarith [show (k + k) ^ 2 = 4 * k ^ 2 by ring,
    show (2 : ℤ) ^ 0 * y = y by ring]⟩

/-- Concrete positive-integer counterexample $(x, y, c) = (1, 1, 1)$ showing that an odd solution
$x$ to $x^2 + 1 = 2^1 y$ satisfies `IsQuadTwoPowSol 1 1 1 1` with $y = 1$ odd rather than even. -/
theorem sq_add_one_c_one_odd_not_even_counterexample :
    0 < (1 : ℤ) ∧ (1 : ℤ) ^ 2 + 1 = (2 : ℤ) ^ 1 * (1 : ℤ) ∧
      IsQuadTwoPowSol 1 1 1 1 ∧ Odd (1 : ℤ) ∧ ¬ Even (1 : ℤ) :=
  ⟨by norm_num, by norm_num, isQuadTwoPowSol_iff.mpr ⟨by omega, by norm_num⟩,
    ⟨0, by norm_num⟩, by decide⟩

/-- Whenever $x$ is an odd integer and $x^2 + 1 = 2^1 y$, the integer $y$ is odd. -/
theorem odd_of_sq_add_one_c_one_odd {x y : ℤ} (hx : Odd x)
    (heq : x ^ 2 + 1 = (2 : ℤ) ^ 1 * y) : Odd y := by
  rcases hx with ⟨k, rfl⟩
  exact ⟨k ^ 2 + k, by linarith [show (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 by ring,
    show (2 : ℤ) ^ 1 * y = 2 * y by ring]⟩

/-- Complete classification of integer solutions $(x, y)$ with $y$ odd to $x^2 + 1 = 2^c y$: either
$c = 0$, $x$ is even, and $y = x^2 + 1$, or $c = 1$, $x$ is odd, and $2 y = x^2 + 1$ (equivalently
$y = (x^2 + 1) / 2$). -/
theorem isQuadTwoPowSol_one_iff {x y : ℤ} {c : ℕ} :
    IsQuadTwoPowSol 1 x y c ↔
      (c = 0 ∧ Even x ∧ y = x ^ 2 + 1) ∨
        (c = 1 ∧ Odd x ∧ 2 * y = x ^ 2 + 1 ∧ y = (x ^ 2 + 1) / 2) := by
  constructor
  · intro h
    obtain ⟨_, hval, hy_div⟩ := isQuadTwoPowSol_iff_padicValInt.mp h
    obtain ⟨_, heq⟩ := isQuadTwoPowSol_iff.mp h
    rcases Int.even_or_odd x with hx | hx
    · have hc : c = 0 := hval.symm.trans ((padicValInt_sq_add_one x).1 hx)
      subst hc
      exact Or.inl ⟨rfl, hx, by linarith [show (2 : ℤ) ^ 0 * y = y by ring]⟩
    · have hc : c = 1 := hval.symm.trans ((padicValInt_sq_add_one x).2 hx)
      subst hc
      exact Or.inr ⟨rfl, hx, by linarith [show (2 : ℤ) ^ 1 * y = 2 * y by ring],
        by rwa [pow_one] at hy_div⟩
  · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx, hmul, _⟩)
    · have heq : x ^ 2 + 1 = (2 : ℤ) ^ 0 * (x ^ 2 + 1) := by ring
      exact isQuadTwoPowSol_iff.mpr
        ⟨not_two_dvd_of_odd (odd_of_sq_add_one_c_zero_even hx heq), heq⟩
    · have heq : x ^ 2 + 1 = (2 : ℤ) ^ 1 * y := by linarith [show (2 : ℤ) ^ 1 * y = 2 * y by ring]
      exact isQuadTwoPowSol_iff.mpr
        ⟨not_two_dvd_of_odd (odd_of_sq_add_one_c_one_odd hx heq), heq⟩

/-! ### Quadratic example $x^2 + 3 = 2^c y$ -/

/-- For every integer $n$, the $2$-adic valuation of $n^2 + 3$ equals $0$ when $n$ is even and $2$
when $n$ is odd. -/
theorem padicValInt_sq_add_three (n : ℤ) :
    (Even n → padicValInt 2 (n ^ 2 + 3) = 0) ∧ (Odd n → padicValInt 2 (n ^ 2 + 3) = 2) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · subst hk
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := 4 * k ^ 2 + 3) (c := 0)
      (by omega) (by ring)).2
  · subst hk
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := k ^ 2 + k + 1) (c := 2)
      (not_two_dvd_of_odd (odd_sq_add_self_add_one k)) (by ring)).2

/-- The $2$-adic valuation tree of the quadratic polynomial $x \mapsto x^2 + 3$ has finitely many
vertices. -/
theorem finite_quadValuationTree_three :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 3) 2).Finite := by
  rw [Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty (by decide)]
  refine ⟨1, Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_⟩
  obtain ⟨_, hnt⟩ := Padic.mem_nonterminalIntVertices_iff.mp ha
  apply hnt
  rw [Padic.isIntTerminalClass_iff]
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨0, fun x hx ↦ ⟨by positivity, ?_⟩⟩
    obtain ⟨t, ht⟩ := hx.dvd
    norm_num at ht
    exact (padicValInt_sq_add_three x).1 ⟨k - t, by linarith⟩
  · refine ⟨2, fun x hx ↦ ⟨by positivity, ?_⟩⟩
    obtain ⟨t, ht⟩ := hx.dvd
    norm_num at ht
    exact (padicValInt_sq_add_three x).2 ⟨k - t, by linarith⟩

/-- For every natural exponent $c \notin \{0, 2\}$, the Diophantine equation $x^2 + 3 = 2^c y$ has
no integer solutions $(x, y)$ with $y$ odd. -/
theorem not_exists_isQuadTwoPowSol_three_of_ne {c : ℕ} (hc0 : c ≠ 0) (hc2 : c ≠ 2) :
    ¬ ∃ x y : ℤ, IsQuadTwoPowSol 3 x y c := by
  rw [exists_isQuadTwoPowSol_iff_padicValInt (by norm_num) c]
  rintro ⟨x, hx_val⟩
  rcases Int.even_or_odd x with hx | hx
  · exact hc0 (hx_val.symm.trans ((padicValInt_sq_add_three x).1 hx))
  · exact hc2 (hx_val.symm.trans ((padicValInt_sq_add_three x).2 hx))

/-- Whenever $x$ is an even integer and $x^2 + 3 = 2^0 y$, the integer $y$ is odd. -/
theorem odd_of_sq_add_three_c_zero_even {x y : ℤ} (hx : Even x)
    (heq : x ^ 2 + 3 = (2 : ℤ) ^ 0 * y) : Odd y := by
  rcases hx with ⟨k, rfl⟩
  exact ⟨2 * k ^ 2 + 1, by linarith [show (k + k) ^ 2 = 4 * k ^ 2 by ring,
    show (2 : ℤ) ^ 0 * y = y by ring]⟩

/-- Concrete positive-integer counterexamples $(x, y, c) = (1, 1, 2)$ and $(3, 3, 2)$ showing that
odd solutions $x$ to $x^2 + 3 = 2^2 y$ yield odd rather than even values of $y$. -/
theorem sq_add_three_c_two_odd_not_even_counterexample :
    0 < (1 : ℤ) ∧ (1 : ℤ) ^ 2 + 3 = (2 : ℤ) ^ 2 * (1 : ℤ) ∧
      IsQuadTwoPowSol 3 1 1 2 ∧ Odd (1 : ℤ) ∧ ¬ Even (1 : ℤ) ∧
      (3 : ℤ) ^ 2 + 3 = (2 : ℤ) ^ 2 * (3 : ℤ) ∧
      IsQuadTwoPowSol 3 3 3 2 ∧ Odd (3 : ℤ) ∧ ¬ Even (3 : ℤ) :=
  ⟨by norm_num, by norm_num, isQuadTwoPowSol_iff.mpr ⟨by omega, by norm_num⟩,
    ⟨0, by norm_num⟩, by decide, by norm_num,
    isQuadTwoPowSol_iff.mpr ⟨by omega, by norm_num⟩, ⟨1, by norm_num⟩, by decide⟩

/-- Whenever $x$ is an odd integer and $x^2 + 3 = 2^2 y$, the integer $y$ is odd. -/
theorem odd_of_sq_add_three_c_two_odd {x y : ℤ} (hx : Odd x)
    (heq : x ^ 2 + 3 = (2 : ℤ) ^ 2 * y) : Odd y := by
  rcases hx with ⟨k, rfl⟩
  have hy_eq : y = k ^ 2 + k + 1 := by
    linarith [show (2 * k + 1) ^ 2 + 3 = 4 * (k ^ 2 + k + 1) by ring,
      show (2 : ℤ) ^ 2 * y = 4 * y by ring]
  rw [hy_eq]
  exact odd_sq_add_self_add_one k

/-- Complete classification of integer solutions $(x, y)$ with $y$ odd to $x^2 + 3 = 2^c y$: either
$c = 0$, $x$ is even, and $y = x^2 + 3$, or $c = 2$, $x$ is odd, and $4 y = x^2 + 3$ (equivalently
$y = (x^2 + 3) / 4$). -/
theorem isQuadTwoPowSol_three_iff {x y : ℤ} {c : ℕ} :
    IsQuadTwoPowSol 3 x y c ↔
      (c = 0 ∧ Even x ∧ y = x ^ 2 + 3) ∨
        (c = 2 ∧ Odd x ∧ 4 * y = x ^ 2 + 3 ∧ y = (x ^ 2 + 3) / 4) := by
  constructor
  · intro h
    obtain ⟨_, hval, hy_div⟩ := isQuadTwoPowSol_iff_padicValInt.mp h
    obtain ⟨_, heq⟩ := isQuadTwoPowSol_iff.mp h
    rcases Int.even_or_odd x with hx | hx
    · have hc : c = 0 := hval.symm.trans ((padicValInt_sq_add_three x).1 hx)
      subst hc
      exact Or.inl ⟨rfl, hx, by linarith [show (2 : ℤ) ^ 0 * y = y by ring]⟩
    · have hc : c = 2 := hval.symm.trans ((padicValInt_sq_add_three x).2 hx)
      subst hc
      have h4 : ((2 : ℤ) ^ 2 : ℤ) = 4 := by norm_num
      exact Or.inr ⟨rfl, hx, by linarith [show (2 : ℤ) ^ 2 * y = 4 * y by ring],
        by rwa [h4] at hy_div⟩
  · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx, hmul, _⟩)
    · have heq : x ^ 2 + 3 = (2 : ℤ) ^ 0 * (x ^ 2 + 3) := by ring
      exact isQuadTwoPowSol_iff.mpr
        ⟨not_two_dvd_of_odd (odd_of_sq_add_three_c_zero_even hx heq), heq⟩
    · have heq : x ^ 2 + 3 = (2 : ℤ) ^ 2 * y := by linarith [show (2 : ℤ) ^ 2 * y = 4 * y by ring]
      exact isQuadTwoPowSol_iff.mpr
        ⟨not_two_dvd_of_odd (odd_of_sq_add_three_c_two_odd hx heq), heq⟩

/-! ### Quadratic example $x^2 + 4 = 2^c y$ -/

/-- For every integer $n$, the $2$-adic valuation of $n^2 + 4$ equals $0$ when $n$ is odd, $2$ when
$n \equiv 0 \pmod{4}$, and $3$ when $n \equiv 2 \pmod{4}$. -/
theorem padicValInt_sq_add_four (n : ℤ) :
    (Odd n → padicValInt 2 (n ^ 2 + 4) = 0) ∧
      (n ≡ 0 [ZMOD 4] → padicValInt 2 (n ^ 2 + 4) = 2) ∧
      (n ≡ 2 [ZMOD 4] → padicValInt 2 (n ^ 2 + 4) = 3) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h0 ↦ ?_, fun h2 ↦ ?_⟩
  · subst hk
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := 4 * (k ^ 2 + k + 1) + 1) (c := 0)
      (by omega) (by ring)).2
  · obtain ⟨k, hk⟩ := h0.symm.dvd
    have hn : n = 4 * k := by linarith
    subst hn
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := 4 * k ^ 2 + 1) (c := 2)
      (by omega) (by ring)).2
  · obtain ⟨k, hk⟩ := h2.symm.dvd
    have hn : n = 4 * k + 2 := by linarith
    subst hn
    exact (ne_zero_and_padicValInt_eq_of_odd_mul (y := 2 * (k ^ 2 + k) + 1) (c := 3)
      (by omega) (by ring)).2

/-- The $2$-adic valuation tree of the quadratic polynomial $x \mapsto x^2 + 4$ has finitely many
vertices. -/
theorem finite_quadValuationTree_four :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 2 + 4) 2).Finite := by
  rw [Padic.finite_totalIntTreeVertices_iff_exists_nonterminal_eq_empty (by decide)]
  refine ⟨2, Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_⟩
  obtain ⟨_, hnt⟩ := Padic.mem_nonterminalIntVertices_iff.mp ha
  apply hnt
  rw [Padic.isIntTerminalClass_iff]
  have hp4 : (((2 : ℕ) : ℤ) ^ 2) = 4 := by norm_num
  rw [hp4]
  rcases odd_or_modEq_zero_or_modEq_two_four a with ⟨k, rfl⟩ | ha0 | ha2
  · refine ⟨0, fun x hx ↦ ⟨by positivity, ?_⟩⟩
    obtain ⟨t, ht⟩ := hx.dvd
    exact (padicValInt_sq_add_four x).1 ⟨k - 2 * t, by linarith⟩
  · exact ⟨2, fun x hx ↦ ⟨by positivity, (padicValInt_sq_add_four x).2.1 (hx.trans ha0)⟩⟩
  · exact ⟨3, fun x hx ↦ ⟨by positivity, (padicValInt_sq_add_four x).2.2 (hx.trans ha2)⟩⟩

/-- For every natural exponent $c \notin \{0, 2, 3\}$, the Diophantine equation $x^2 + 4 = 2^c y$
has no integer solutions $(x, y)$ with $y$ odd. -/
theorem not_exists_isQuadTwoPowSol_four_of_ne {c : ℕ} (hc0 : c ≠ 0) (hc2 : c ≠ 2)
    (hc3 : c ≠ 3) : ¬ ∃ x y : ℤ, IsQuadTwoPowSol 4 x y c := by
  rw [exists_isQuadTwoPowSol_iff_padicValInt (by norm_num) c]
  rintro ⟨x, hx_val⟩
  rcases odd_or_modEq_zero_or_modEq_two_four x with hx | hx0 | hx2
  · exact hc0 (hx_val.symm.trans ((padicValInt_sq_add_four x).1 hx))
  · exact hc2 (hx_val.symm.trans ((padicValInt_sq_add_four x).2.1 hx0))
  · exact hc3 (hx_val.symm.trans ((padicValInt_sq_add_four x).2.2 hx2))

/-- Complete classification of integer solutions $(x, y)$ with $y$ odd to $x^2 + 4 = 2^c y$: either
$c = 0$ with $x$ odd and $y = x^2 + 4$, or $c = 2$ with $x \equiv 0 \pmod{4}$ and
$4 y = x^2 + 4$, or $c = 3$ with $x \equiv 2 \pmod{4}$ and $8 y = x^2 + 4$. -/
theorem isQuadTwoPowSol_four_iff {x y : ℤ} {c : ℕ} :
    IsQuadTwoPowSol 4 x y c ↔
      (c = 0 ∧ Odd x ∧ y = x ^ 2 + 4) ∨
        (c = 2 ∧ x ≡ 0 [ZMOD 4] ∧ 4 * y = x ^ 2 + 4 ∧ y = (x ^ 2 + 4) / 4) ∨
        (c = 3 ∧ x ≡ 2 [ZMOD 4] ∧ 8 * y = x ^ 2 + 4 ∧ y = (x ^ 2 + 4) / 8) := by
  constructor
  · intro h
    obtain ⟨_, hval, hy_div⟩ := isQuadTwoPowSol_iff_padicValInt.mp h
    obtain ⟨_, heq⟩ := isQuadTwoPowSol_iff.mp h
    rcases odd_or_modEq_zero_or_modEq_two_four x with hx | hx0 | hx2
    · have hc : c = 0 := hval.symm.trans ((padicValInt_sq_add_four x).1 hx)
      subst hc
      exact Or.inl ⟨rfl, hx, by linarith [show (2 : ℤ) ^ 0 * y = y by ring]⟩
    · have hc : c = 2 := hval.symm.trans ((padicValInt_sq_add_four x).2.1 hx0)
      subst hc
      have h4 : ((2 : ℤ) ^ 2 : ℤ) = 4 := by norm_num
      exact Or.inr (Or.inl ⟨rfl, hx0, by linarith [show (2 : ℤ) ^ 2 * y = 4 * y by ring],
        by rwa [h4] at hy_div⟩)
    · have hc : c = 3 := hval.symm.trans ((padicValInt_sq_add_four x).2.2 hx2)
      subst hc
      have h8 : ((2 : ℤ) ^ 3 : ℤ) = 8 := by norm_num
      exact Or.inr (Or.inr ⟨rfl, hx2, by linarith [show (2 : ℤ) ^ 3 * y = 8 * y by ring],
        by rwa [h8] at hy_div⟩)
  · rintro (⟨rfl, hx, rfl⟩ | ⟨rfl, hx0, _, rfl⟩ | ⟨rfl, hx2, _, rfl⟩)
    · exact isQuadTwoPowSol_iff_padicValInt.mpr
        ⟨by positivity, (padicValInt_sq_add_four x).1 hx, by rw [pow_zero, Int.ediv_one]⟩
    · have h4 : ((2 : ℤ) ^ 2 : ℤ) = 4 := by norm_num
      exact isQuadTwoPowSol_iff_padicValInt.mpr
        ⟨by positivity, (padicValInt_sq_add_four x).2.1 hx0, by rw [h4]⟩
    · have h8 : ((2 : ℤ) ^ 3 : ℤ) = 8 := by norm_num
      exact isQuadTwoPowSol_iff_padicValInt.mpr
        ⟨by positivity, (padicValInt_sq_add_four x).2.2 hx2, by rw [h8]⟩

/-! ### Cubic example $x^3 + 1 = 2^c y$ -/

/-- For every natural exponent $c$ and every integer $n \equiv 2^c - 1 \pmod{2^{c + 1}}$, the cubic
value $n^3 + 1$ is nonzero and satisfies $\nu_2(n^3 + 1) = c$. -/
theorem padicValInt_cube_add_one_eq (c : ℕ) {n : ℤ}
    (hn : n ≡ (2 : ℤ) ^ c - 1 [ZMOD (2 : ℤ) ^ (c + 1)]) :
    n ^ 3 + 1 ≠ 0 ∧ padicValInt 2 (n ^ 3 + 1) = c := by
  obtain ⟨t, ht⟩ := hn.symm.dvd
  let m : ℤ := 2 * t + 1
  have hn_eq : n = (2 : ℤ) ^ c * m - 1 := by
    have hn0 : n = (2 : ℤ) ^ c - 1 + (2 : ℤ) ^ (c + 1) * t := by linarith
    rw [hn0, pow_succ]
    dsimp only [m]
    ring
  let q : ℤ := ((2 : ℤ) ^ c * m) ^ 2 - 3 * ((2 : ℤ) ^ c * m) + 3
  have hm_odd : Odd m := ⟨t, rfl⟩
  have hq_odd : Odd q := by
    rcases c with _ | c
    · have hq0 : q = 4 * t ^ 2 - 2 * t + 1 := by dsimp only [q, m]; ring
      rw [hq0]
      exact ⟨2 * t ^ 2 - t, by ring⟩
    · refine ⟨2 * ((2 : ℤ) ^ c) ^ 2 * m ^ 2 - 3 * (2 : ℤ) ^ c * m + 1, ?_⟩
      dsimp only [q]
      rw [pow_succ]
      ring
  exact ne_zero_and_padicValInt_eq_of_odd_mul (y := m * q) (c := c)
    (not_two_dvd_of_odd (hm_odd.mul hq_odd))
    (by rw [hn_eq]; dsimp only [q]; ring)

/-- The $2$-adic valuation tree of the cubic polynomial $x \mapsto x^3 + 1$ has infinitely many
vertices. -/
theorem infinite_cubicValuationTree_one :
    (Padic.totalIntTreeVertices (fun x : ℤ ↦ x ^ 3 + 1) 2).Infinite :=
  Polynomial.infinite_totalIntTreeVertices_X_cube_add_one

/-- Complete congruence characterization of integer solutions $(x, y)$ with $y$ odd to
$x^3 + 1 = 2^c y$: a pair $(x, y)$ solves the equation if and only if
$x \equiv 2^c - 1 \pmod{2^{c + 1}}$ and $2^c y = x^3 + 1$ (equivalently $y = (x^3 + 1) / 2^c$). -/
theorem isCubicTwoPowSol_one_iff {x y : ℤ} {c : ℕ} :
    IsCubicTwoPowSol 1 x y c ↔
      x ≡ (2 : ℤ) ^ c - 1 [ZMOD (2 : ℤ) ^ (c + 1)] ∧
        (2 : ℤ) ^ c * y = x ^ 3 + 1 ∧ y = (x ^ 3 + 1) / (2 : ℤ) ^ c := by
  constructor
  · intro h
    obtain ⟨hy_ndvd, heq⟩ := isCubicTwoPowSol_iff.mp h
    obtain ⟨_, _, hy_div⟩ := isCubicTwoPowSol_iff_padicValInt.mp h
    have hfac : (x + 1) * (x ^ 2 - x + 1) = (2 : ℤ) ^ c * y := by linarith
    have hodd_quad : ¬ ((2 : ℤ) ∣ x ^ 2 - x + 1) :=
      not_two_dvd_of_odd (odd_sq_sub_self_add_one x)
    obtain ⟨m, hm⟩ := two_pow_dvd_of_mul_odd c hodd_quad ⟨y, hfac⟩
    have hy_mul : y = m * (x ^ 2 - x + 1) := by
      have hmul : (2 : ℤ) ^ c * (m * (x ^ 2 - x + 1)) = (2 : ℤ) ^ c * y := by
        calc
          (2 : ℤ) ^ c * (m * (x ^ 2 - x + 1)) = ((2 : ℤ) ^ c * m) * (x ^ 2 - x + 1) := by ring
          _ = (x + 1) * (x ^ 2 - x + 1) := by rw [← hm]
          _ = (2 : ℤ) ^ c * y := hfac
      exact (mul_left_cancel₀ (pow_ne_zero c (by decide)) hmul).symm
    have hm_odd : Odd m := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨k, rfl⟩
      exact hy_ndvd ⟨k * (x ^ 2 - x + 1), by rw [hy_mul]; ring⟩
    rcases hm_odd with ⟨t, rfl⟩
    refine ⟨Int.modEq_iff_dvd.mpr ⟨-t, ?_⟩, heq.symm, hy_div⟩
    have hx_eq : x = (2 : ℤ) ^ c * (2 * t + 1) - 1 := by linarith
    rw [hx_eq, pow_succ]
    ring
  · rintro ⟨hx, _, rfl⟩
    obtain ⟨hne, hval⟩ := padicValInt_cube_add_one_eq c hx
    exact isCubicTwoPowSol_iff_padicValInt.mpr ⟨hne, hval, rfl⟩

/-- For every natural exponent $c$, there exist strictly positive integers $x, y > 0$ with
$x \equiv 2^c - 1 \pmod{2^{c + 1}}$ solving $x^3 + 1 = 2^c y$ with $y$ odd. -/
theorem exists_isCubicTwoPowSol_one (c : ℕ) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      x ≡ (2 : ℤ) ^ c - 1 [ZMOD (2 : ℤ) ^ (c + 1)] ∧ IsCubicTwoPowSol 1 x y c := by
  let x : ℤ := 3 * (2 : ℤ) ^ c - 1
  have hpow_ge : (1 : ℤ) ≤ (2 : ℤ) ^ c := one_le_pow₀ (by norm_num)
  have hx_pos : 0 < x := by dsimp only [x]; linarith
  have hx_mod : x ≡ (2 : ℤ) ^ c - 1 [ZMOD (2 : ℤ) ^ (c + 1)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩
    dsimp only [x]
    rw [pow_succ]
    ring
  obtain ⟨hne, hval⟩ := padicValInt_cube_add_one_eq c hx_mod
  let y : ℤ := (x ^ 3 + 1) / (2 : ℤ) ^ c
  have hsol : IsCubicTwoPowSol 1 x y c :=
    isCubicTwoPowSol_iff_padicValInt.mpr ⟨hne, hval, rfl⟩
  have hlhs : 0 < x ^ 3 + 1 := by positivity
  have hpow_pos : 0 < (2 : ℤ) ^ c := by positivity
  rw [(isCubicTwoPowSol_iff.mp hsol).2] at hlhs
  exact ⟨x, y, hx_pos, pos_of_mul_pos_right hlhs hpow_pos.le, hx_mod, hsol⟩

end Papers.arxiv_2105_03352

end
