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

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Valuation Bridges for $x^2 + D = 2^c y$ and $x^3 + D = 2^c y$

Foundational predicates, $2$-adic valuation bridges, positive-integer lifting equivalences,
parameter-family decompositions, and the recursive solution sequence for $x^2 + 7 = 2^c y$ from
Maila Brucal-Hallare, Eva G. Goedhart, Ryan Max Riley, Vaishavi Sharma, and Bianca Thompson,
*Solving Quadratic and Cubic Diophantine Equations using 2-adic Valuation Trees*
(`arXiv:2105.03352v1`).

## Main declarations

- **Diophantine solution predicates**:
  - `Papers.arxiv_2105_03352.IsQuadTwoPowSol`, `Papers.arxiv_2105_03352.IsCubicTwoPowSol`:
    integer solutions $(x, y)$ with $2 \nmid y$ to $x^2 + D = 2^c y$ and $x^3 + D = 2^c y$ for
    $c \in \mathbb{N}$.
  - `Papers.arxiv_2105_03352.IsIntQuadTwoPowSol`,
    `Papers.arxiv_2105_03352.IsIntCubicTwoPowSol`: integer-exponent counterparts over
    $\mathbb{Q}$ for $c \in \mathbb{Z}$, together with nonnegativity and natural-exponent
    equivalence lemmas (`Papers.arxiv_2105_03352.nonneg_of_isIntQuadTwoPowSol`,
    `Papers.arxiv_2105_03352.nonneg_of_isIntCubicTwoPowSol`,
    `Papers.arxiv_2105_03352.isIntQuadTwoPowSol_iff_nat`,
    `Papers.arxiv_2105_03352.isIntCubicTwoPowSol_iff_nat`).
- **$2$-adic valuation bridges and solution lifting**:
  - `Papers.arxiv_2105_03352.isQuadTwoPowSol_iff_padicValInt`,
    `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_iff_padicValInt`,
    `Papers.arxiv_2105_03352.isCubicTwoPowSol_iff_padicValInt`,
    `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_iff_padicValInt`.
  - `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_of_modEq`,
    `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_of_modEq`,
    `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_iff_exists_pos`,
    `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_iff_exists_ne_zero`,
    `Papers.arxiv_2105_03352.infinite_pos_isQuadTwoPowSol_of_exists`,
    `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_iff_exists_pos`,
    `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_iff_exists_ne_zero`,
    `Papers.arxiv_2105_03352.infinite_pos_isCubicTwoPowSol_of_exists`.
- **Infinite-tree parameter families and positive-integer decompositions**:
  - `Papers.arxiv_2105_03352.IsInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.not_isInfiniteQuadParam_iff`.
  - `Papers.arxiv_2105_03352.IsInfiniteCubicParam`,
    `Papers.arxiv_2105_03352.not_isInfiniteCubicParam_iff`.
- **Recursive sequence for $x^2 + 7 = 2^c y$**:
  - `Papers.arxiv_2105_03352.quadSevenNextX`, `Papers.arxiv_2105_03352.quadSevenNextY`,
    `Papers.arxiv_2105_03352.quadSevenPair`, `Papers.arxiv_2105_03352.quadSevenX`,
    `Papers.arxiv_2105_03352.quadSevenY`, and invariants for $c \ge 3$
    (`Papers.arxiv_2105_03352.quadSevenX_sq_add_seven`,
    `Papers.arxiv_2105_03352.quadSevenX_pos`, `Papers.arxiv_2105_03352.quadSevenX_lt`,
    `Papers.arxiv_2105_03352.odd_quadSevenX`, `Papers.arxiv_2105_03352.quadSevenY_pos`).

## Source correspondence

- Section 1 (`arXiv:2105.03352v1`):
  - Quadratic family $x^2 + D = 2^c y$ (``):
    `Papers.arxiv_2105_03352.IsQuadTwoPowSol`, `Papers.arxiv_2105_03352.IsIntQuadTwoPowSol`,
    `Papers.arxiv_2105_03352.IsInfiniteQuadParam`,
    `Papers.arxiv_2105_03352.not_isInfiniteQuadParam_iff`.
  - Cubic family $x^3 + D = 2^c y$ (``):
    `Papers.arxiv_2105_03352.IsCubicTwoPowSol`, `Papers.arxiv_2105_03352.IsIntCubicTwoPowSol`,
    `Papers.arxiv_2105_03352.IsInfiniteCubicParam`,
    `Papers.arxiv_2105_03352.not_isInfiniteCubicParam_iff`.
  - $2$-adic valuation correspondence $\nu_2(x^d + D) = c$:
    `Papers.arxiv_2105_03352.isQuadTwoPowSol_iff_padicValInt`,
    `Papers.arxiv_2105_03352.exists_isQuadTwoPowSol_iff_padicValInt`,
    `Papers.arxiv_2105_03352.isCubicTwoPowSol_iff_padicValInt`,
    `Papers.arxiv_2105_03352.exists_isCubicTwoPowSol_iff_padicValInt`.
- Section 2 (`arXiv:2105.03352v1`):
  - Special case $x^2 + 7 = 2^c y$ (``) and recursive construction
    (``): `Papers.arxiv_2105_03352.quadSevenNextX`,
    `Papers.arxiv_2105_03352.quadSevenNextY`, `Papers.arxiv_2105_03352.quadSevenPair`,
    `Papers.arxiv_2105_03352.quadSevenX`, `Papers.arxiv_2105_03352.quadSevenY`,
    `Papers.arxiv_2105_03352.quadSevenX_sq_add_seven`,
    `Papers.arxiv_2105_03352.quadSevenX_pos`, `Papers.arxiv_2105_03352.quadSevenX_lt`,
    `Papers.arxiv_2105_03352.odd_quadSevenX`, `Papers.arxiv_2105_03352.quadSevenY_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03352

/-! ### Core Diophantine solution predicates -/

/-- Predicate that $(x, y)$ is an integer solution with $y$ odd to the quadratic Diophantine
equation $x^2 + D = 2^c y$ for a natural exponent $c$. -/
def IsQuadTwoPowSol (D x y : ℤ) (c : ℕ) : Prop :=
  ¬ ((2 : ℤ) ∣ y) ∧ x ^ 2 + D = (2 : ℤ) ^ c * y

theorem isQuadTwoPowSol_def (D x y : ℤ) (c : ℕ) :
    IsQuadTwoPowSol D x y c = (¬ ((2 : ℤ) ∣ y) ∧ x ^ 2 + D = (2 : ℤ) ^ c * y) := by
  rfl

@[simp, grind =]
theorem isQuadTwoPowSol_iff {D x y : ℤ} {c : ℕ} :
    IsQuadTwoPowSol D x y c ↔ ¬ ((2 : ℤ) ∣ y) ∧ x ^ 2 + D = (2 : ℤ) ^ c * y := by
  rfl

/-- Predicate that $(x, y)$ is an integer solution with $y$ odd to the cubic Diophantine
equation $x^3 + D = 2^c y$ for a natural exponent $c$. -/
def IsCubicTwoPowSol (D x y : ℤ) (c : ℕ) : Prop :=
  ¬ ((2 : ℤ) ∣ y) ∧ x ^ 3 + D = (2 : ℤ) ^ c * y

theorem isCubicTwoPowSol_def (D x y : ℤ) (c : ℕ) :
    IsCubicTwoPowSol D x y c = (¬ ((2 : ℤ) ∣ y) ∧ x ^ 3 + D = (2 : ℤ) ^ c * y) := by
  rfl

@[simp, grind =]
theorem isCubicTwoPowSol_iff {D x y : ℤ} {c : ℕ} :
    IsCubicTwoPowSol D x y c ↔ ¬ ((2 : ℤ) ∣ y) ∧ x ^ 3 + D = (2 : ℤ) ^ c * y := by
  rfl

/-- Predicate that $(x, y, c) \in \mathbb{Z}^3$ with $y$ odd satisfies $x^2 + D = 2^c y$ in
$\mathbb{Q}$. -/
def IsIntQuadTwoPowSol (D x y c : ℤ) : Prop :=
  ¬ ((2 : ℤ) ∣ y) ∧ (x : ℚ) ^ 2 + (D : ℚ) = (2 : ℚ) ^ c * (y : ℚ)

theorem isIntQuadTwoPowSol_def (D x y c : ℤ) :
    IsIntQuadTwoPowSol D x y c =
      (¬ ((2 : ℤ) ∣ y) ∧ (x : ℚ) ^ 2 + (D : ℚ) = (2 : ℚ) ^ c * (y : ℚ)) := by
  rfl

@[simp, grind =]
theorem isIntQuadTwoPowSol_iff {D x y c : ℤ} :
    IsIntQuadTwoPowSol D x y c ↔
      ¬ ((2 : ℤ) ∣ y) ∧ (x : ℚ) ^ 2 + (D : ℚ) = (2 : ℚ) ^ c * (y : ℚ) := by
  rfl

/-- Predicate that $(x, y, c) \in \mathbb{Z}^3$ with $y$ odd satisfies $x^3 + D = 2^c y$ in
$\mathbb{Q}$. -/
def IsIntCubicTwoPowSol (D x y c : ℤ) : Prop :=
  ¬ ((2 : ℤ) ∣ y) ∧ (x : ℚ) ^ 3 + (D : ℚ) = (2 : ℚ) ^ c * (y : ℚ)

theorem isIntCubicTwoPowSol_def (D x y c : ℤ) :
    IsIntCubicTwoPowSol D x y c =
      (¬ ((2 : ℤ) ∣ y) ∧ (x : ℚ) ^ 3 + (D : ℚ) = (2 : ℚ) ^ c * (y : ℚ)) := by
  rfl

@[simp, grind =]
theorem isIntCubicTwoPowSol_iff {D x y c : ℤ} :
    IsIntCubicTwoPowSol D x y c ↔
      ¬ ((2 : ℤ) ∣ y) ∧ (x : ℚ) ^ 3 + (D : ℚ) = (2 : ℚ) ^ c * (y : ℚ) := by
  rfl

private lemma nonneg_of_not_two_dvd_zpow_eq {a y c : ℤ} (hy : ¬ ((2 : ℤ) ∣ y))
    (heq : (a : ℚ) = (2 : ℚ) ^ c * (y : ℚ)) : 0 ≤ c := by
  by_contra hc
  have hneg : 0 ≤ -c - 1 := by omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hneg
  have hc_eq : c = -((k + 1 : ℕ) : ℤ) := by omega
  rw [hc_eq, zpow_neg, zpow_natCast] at heq
  have hpow_ne : ((2 : ℚ) ^ (k + 1)) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
  have hmul : (a : ℚ) * (2 : ℚ) ^ (k + 1) = (y : ℚ) := by
    calc
      (a : ℚ) * (2 : ℚ) ^ (k + 1) = ((2 : ℚ) ^ (k + 1))⁻¹ * (y : ℚ) * (2 : ℚ) ^ (k + 1) := by
        rw [heq]
      _ = (y : ℚ) * (((2 : ℚ) ^ (k + 1))⁻¹ * (2 : ℚ) ^ (k + 1)) := by ring
      _ = (y : ℚ) := by rw [inv_mul_cancel₀ hpow_ne, mul_one]
  have hint : a * (2 : ℤ) ^ (k + 1) = y := by exact_mod_cast hmul
  exact hy ⟨a * (2 : ℤ) ^ k, by rw [← hint]; ring⟩

private lemma not_two_dvd_zpow_eq_iff_nat {a y c : ℤ} :
    (¬ ((2 : ℤ) ∣ y) ∧ (a : ℚ) = (2 : ℚ) ^ c * (y : ℚ)) ↔
      ∃ n : ℕ, c = (n : ℤ) ∧ ¬ ((2 : ℤ) ∣ y) ∧ a = (2 : ℤ) ^ n * y := by
  constructor
  · rintro ⟨hy, heq⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_not_two_dvd_zpow_eq hy heq)
    rw [zpow_natCast] at heq
    exact ⟨n, rfl, hy, by exact_mod_cast heq⟩
  · rintro ⟨n, rfl, hy, heq⟩
    refine ⟨hy, ?_⟩
    rw [zpow_natCast]
    exact_mod_cast heq

/-- Any integer solution $(x, y, c)$ with $y$ odd to $x^2 + D = 2^c y$ in $\mathbb{Q}$ has
$0 \le c$. -/
theorem nonneg_of_isIntQuadTwoPowSol {D x y c : ℤ} (h : IsIntQuadTwoPowSol D x y c) : 0 ≤ c :=
  nonneg_of_not_two_dvd_zpow_eq h.1 (by exact_mod_cast h.2)

/-- Any integer solution $(x, y, c)$ with $y$ odd to $x^3 + D = 2^c y$ in $\mathbb{Q}$ has
$0 \le c$. -/
theorem nonneg_of_isIntCubicTwoPowSol {D x y c : ℤ} (h : IsIntCubicTwoPowSol D x y c) : 0 ≤ c :=
  nonneg_of_not_two_dvd_zpow_eq h.1 (by exact_mod_cast h.2)

/-- An integer-exponent solution $(x, y, c)$ to $x^2 + D = 2^c y$ with $y$ odd corresponds to a
nonnegative natural exponent $n$ with $c = n$. -/
theorem isIntQuadTwoPowSol_iff_nat {D x y c : ℤ} :
    IsIntQuadTwoPowSol D x y c ↔ ∃ n : ℕ, c = (n : ℤ) ∧ IsQuadTwoPowSol D x y n := by
  have hcast : ((x ^ 2 + D : ℤ) : ℚ) = (x : ℚ) ^ 2 + (D : ℚ) := by push_cast; rfl
  rw [isIntQuadTwoPowSol_iff, ← hcast, not_two_dvd_zpow_eq_iff_nat]
  simp only [isQuadTwoPowSol_iff]

/-- An integer-exponent solution $(x, y, c)$ to $x^3 + D = 2^c y$ with $y$ odd corresponds to a
nonnegative natural exponent $n$ with $c = n$. -/
theorem isIntCubicTwoPowSol_iff_nat {D x y c : ℤ} :
    IsIntCubicTwoPowSol D x y c ↔ ∃ n : ℕ, c = (n : ℤ) ∧ IsCubicTwoPowSol D x y n := by
  have hcast : ((x ^ 3 + D : ℤ) : ℚ) = (x : ℚ) ^ 3 + (D : ℚ) := by push_cast; rfl
  rw [isIntCubicTwoPowSol_iff, ← hcast, not_two_dvd_zpow_eq_iff_nat]
  simp only [isCubicTwoPowSol_iff]

/-! ### $2$-adic valuation bridge lemmas -/

private lemma not_two_dvd_and_eq_two_pow_mul_iff {a y : ℤ} {c : ℕ} :
    (¬ ((2 : ℤ) ∣ y) ∧ a = (2 : ℤ) ^ c * y) ↔
      a ≠ 0 ∧ padicValInt 2 a = c ∧ y = a / (2 : ℤ) ^ c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow_ne : (2 : ℤ) ^ c ≠ 0 := pow_ne_zero c (by decide)
  constructor
  · rintro ⟨hy, rfl⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy (dvd_zero 2)
    have ha0 : (2 : ℤ) ^ c * y ≠ 0 := mul_ne_zero hpow_ne hy0
    have hval_pow : padicValInt 2 ((2 : ℤ) ^ c) = c := by
      rw [show ((2 : ℤ) ^ c) = ((2 ^ c : ℕ) : ℤ) by norm_cast, padicValInt.of_nat,
        Nat.multiplicity_prime_pow]
    have hval_y : padicValInt 2 y = 0 := padicValInt.eq_zero_of_not_dvd hy
    refine ⟨ha0, ?_, (Int.mul_ediv_cancel_left y hpow_ne).symm⟩
    rw [padicValInt.mul hpow_ne hy0, hval_pow, hval_y, add_zero]
  · rintro ⟨ha0, hval, rfl⟩
    have hdvd : (2 : ℤ) ^ c ∣ a := by
      rw [← hval]
      exact padicValInt_dvd a
    have ha_eq : a = (2 : ℤ) ^ c * (a / (2 : ℤ) ^ c) := (Int.mul_ediv_cancel' hdvd).symm
    refine ⟨?_, ha_eq⟩
    rintro ⟨k, hk⟩
    have hdvd_succ : ((2 : ℕ) : ℤ) ^ (c + 1) ∣ a := ⟨k, by rw [ha_eq, hk]; ring⟩
    rcases (padicValInt_dvd_iff (p := 2) (c + 1) a).mp hdvd_succ with rfl | hle
    · exact ha0 rfl
    · omega

/-- Characterization of `IsQuadTwoPowSol D x y c` via the $2$-adic valuation of $x^2 + D$. -/
theorem isQuadTwoPowSol_iff_padicValInt {D x y : ℤ} {c : ℕ} :
    IsQuadTwoPowSol D x y c ↔
      x ^ 2 + D ≠ 0 ∧ padicValInt 2 (x ^ 2 + D) = c ∧ y = (x ^ 2 + D) / (2 : ℤ) ^ c :=
  not_two_dvd_and_eq_two_pow_mul_iff

/-- For $D > 0$, the equation $x^2 + D = 2^c y$ has an integer solution with $y$ odd if and only
if there exists $x \in \mathbb{Z}$ with $\nu_2(x^2 + D) = c$. -/
theorem exists_isQuadTwoPowSol_iff_padicValInt {D : ℤ} (hD : 0 < D) (c : ℕ) :
    (∃ x y : ℤ, IsQuadTwoPowSol D x y c) ↔ ∃ x : ℤ, padicValInt 2 (x ^ 2 + D) = c := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, (isQuadTwoPowSol_iff_padicValInt.mp h).2.1⟩
  · rintro ⟨x, hx⟩
    have hne : x ^ 2 + D ≠ 0 := by
      have hpos : 0 < x ^ 2 + D := by positivity
      exact hpos.ne'
    exact ⟨x, (x ^ 2 + D) / (2 : ℤ) ^ c, isQuadTwoPowSol_iff_padicValInt.mpr ⟨hne, hx, rfl⟩⟩

/-- Characterization of `IsCubicTwoPowSol D x y c` via the $2$-adic valuation of $x^3 + D$. -/
theorem isCubicTwoPowSol_iff_padicValInt {D x y : ℤ} {c : ℕ} :
    IsCubicTwoPowSol D x y c ↔
      x ^ 3 + D ≠ 0 ∧ padicValInt 2 (x ^ 3 + D) = c ∧ y = (x ^ 3 + D) / (2 : ℤ) ^ c :=
  not_two_dvd_and_eq_two_pow_mul_iff

/-- The equation $x^3 + D = 2^c y$ has an integer solution with $y$ odd if and only if there
exists $x \in \mathbb{Z}$ with $x^3 + D \ne 0$ and $\nu_2(x^3 + D) = c$. -/
theorem exists_isCubicTwoPowSol_iff_padicValInt (D : ℤ) (c : ℕ) :
    (∃ x y : ℤ, IsCubicTwoPowSol D x y c) ↔
      ∃ x : ℤ, x ^ 3 + D ≠ 0 ∧ padicValInt 2 (x ^ 3 + D) = c := by
  constructor
  · rintro ⟨x, y, h⟩
    have h' := isCubicTwoPowSol_iff_padicValInt.mp h
    exact ⟨x, h'.1, h'.2.1⟩
  · rintro ⟨x, hne, hx⟩
    exact ⟨x, (x ^ 3 + D) / (2 : ℤ) ^ c, isCubicTwoPowSol_iff_padicValInt.mpr ⟨hne, hx, rfl⟩⟩

/-! ### Positive-integer and nontrivial solution lifting equivalences -/

/-- Congruence invariance modulo $2^{c + 1}$ for solutions to $x^2 + D = 2^c y$ with $y$ odd. -/
theorem exists_isQuadTwoPowSol_of_modEq {D x₀ y₀ x : ℤ} {c : ℕ}
    (hsol : IsQuadTwoPowSol D x₀ y₀ c) (hx : x ≡ x₀ [ZMOD (2 : ℤ) ^ (c + 1)]) :
    ∃ y : ℤ, IsQuadTwoPowSol D x y c := by
  obtain ⟨t, ht⟩ := hx.symm.dvd
  have hx_eq : x = x₀ + (2 : ℤ) ^ (c + 1) * t := by linarith
  refine ⟨y₀ + 2 * (2 * x₀ * t + (2 : ℤ) ^ (c + 1) * t ^ 2), ?_, ?_⟩
  · intro hdvd
    apply hsol.1
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨m - (2 * x₀ * t + (2 : ℤ) ^ (c + 1) * t ^ 2), by linarith⟩
  · rw [hx_eq, pow_succ]
    linear_combination hsol.2

/-- Congruence invariance modulo $2^{c + 1}$ for solutions to $x^3 + D = 2^c y$ with $y$ odd. -/
theorem exists_isCubicTwoPowSol_of_modEq {D x₀ y₀ x : ℤ} {c : ℕ}
    (hsol : IsCubicTwoPowSol D x₀ y₀ c) (hx : x ≡ x₀ [ZMOD (2 : ℤ) ^ (c + 1)]) :
    ∃ y : ℤ, IsCubicTwoPowSol D x y c := by
  obtain ⟨t, ht⟩ := hx.symm.dvd
  have hx_eq : x = x₀ + (2 : ℤ) ^ (c + 1) * t := by linarith
  refine ⟨y₀ + 2 * (3 * x₀ ^ 2 * t + 6 * x₀ * (2 : ℤ) ^ c * t ^ 2 +
      4 * ((2 : ℤ) ^ c) ^ 2 * t ^ 3), ?_, ?_⟩
  · intro hdvd
    apply hsol.1
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨m - (3 * x₀ ^ 2 * t + 6 * x₀ * (2 : ℤ) ^ c * t ^ 2 +
      4 * ((2 : ℤ) ^ c) ^ 2 * t ^ 3), by linarith⟩
  · rw [hx_eq, pow_succ]
    linear_combination hsol.2

private lemma infinite_pos_modEq_shifts (x₀ : ℤ) (c : ℕ) :
    {x : ℤ | 0 < x ∧ x ≡ x₀ [ZMOD (2 : ℤ) ^ (c + 1)]}.Infinite := by
  let M : ℤ := (2 : ℤ) ^ (c + 1)
  have hM_pos : 0 < M := by positivity
  have hM_ge : 1 ≤ M := hM_pos
  let k₀ : ℕ := (-x₀).toNat + 1
  let f : ℕ → ℤ := fun k ↦ x₀ + ((k + k₀ : ℕ) : ℤ) * M
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hmul : ((a + k₀ : ℕ) : ℤ) * M = ((b + k₀ : ℕ) : ℤ) * M := by linarith
    have hcast : ((a + k₀ : ℕ) : ℤ) = ((b + k₀ : ℕ) : ℤ) := mul_right_cancel₀ hM_pos.ne' hmul
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  have hk₀ : -x₀ + 1 ≤ ((k + k₀ : ℕ) : ℤ) := by omega
  have h1 : ((k + k₀ : ℕ) : ℤ) * 1 ≤ ((k + k₀ : ℕ) : ℤ) * M :=
    mul_le_mul_of_nonneg_left hM_ge (by positivity)
  refine ⟨by dsimp only [f]; linarith, ?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-((k + k₀ : ℕ) : ℤ), by dsimp only [f]; ring⟩

/-- For $D > 0$, any integer solution to $x^2 + D = 2^c y$ with $y$ odd lifts modulo $2^{c + 1}$
to infinitely many positive integer solutions $(x, y)$ with $x > 0$ and $y > 0$. -/
theorem infinite_pos_isQuadTwoPowSol_of_exists {D : ℤ} (hD : 0 < D) (c : ℕ)
    (h : ∃ x y : ℤ, IsQuadTwoPowSol D x y c) :
    {x : ℤ | 0 < x ∧ ∃ y : ℤ, 0 < y ∧ IsQuadTwoPowSol D x y c}.Infinite := by
  obtain ⟨x₀, y₀, hsol⟩ := h
  refine (infinite_pos_modEq_shifts x₀ c).mono ?_
  rintro x ⟨hx_pos, hmod⟩
  obtain ⟨y, hsol_x⟩ := exists_isQuadTwoPowSol_of_modEq hsol hmod
  have hlhs : 0 < x ^ 2 + D := by positivity
  have hpow : 0 < (2 : ℤ) ^ c := by positivity
  rw [hsol_x.2] at hlhs
  exact ⟨hx_pos, y, pos_of_mul_pos_right hlhs hpow.le, hsol_x⟩

/-- For $D > 0$, the equation $x^2 + D = 2^c y$ with $y$ odd has an integer solution if and only
if it has a solution in positive integers $x > 0$, $y > 0$. -/
theorem exists_isQuadTwoPowSol_iff_exists_pos {D : ℤ} (hD : 0 < D) (c : ℕ) :
    (∃ x y : ℤ, IsQuadTwoPowSol D x y c) ↔
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsQuadTwoPowSol D x y c := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hsol⟩ := (infinite_pos_isQuadTwoPowSol_of_exists hD c h).nonempty
    exact ⟨x, y, hx, hy, hsol⟩
  · rintro ⟨x, y, _, _, hsol⟩
    exact ⟨x, y, hsol⟩

/-- For $D > 0$, the equation $x^2 + D = 2^c y$ with $y$ odd has an integer solution if and only
if it has a nontrivial integer solution with $x \ne 0$. -/
theorem exists_isQuadTwoPowSol_iff_exists_ne_zero {D : ℤ} (hD : 0 < D) (c : ℕ) :
    (∃ x y : ℤ, IsQuadTwoPowSol D x y c) ↔
      ∃ x y : ℤ, x ≠ 0 ∧ IsQuadTwoPowSol D x y c := by
  constructor
  · intro h
    obtain ⟨x, y, hx, _, hsol⟩ := (exists_isQuadTwoPowSol_iff_exists_pos hD c).mp h
    exact ⟨x, y, hx.ne', hsol⟩
  · rintro ⟨x, y, _, hsol⟩
    exact ⟨x, y, hsol⟩

/-- For $D > 0$, any integer solution to $x^3 + D = 2^c y$ with $y$ odd lifts modulo $2^{c + 1}$
to infinitely many positive integer solutions $(x, y)$ with $x > 0$ and $y > 0$. -/
theorem infinite_pos_isCubicTwoPowSol_of_exists {D : ℤ} (hD : 0 < D) (c : ℕ)
    (h : ∃ x y : ℤ, IsCubicTwoPowSol D x y c) :
    {x : ℤ | 0 < x ∧ ∃ y : ℤ, 0 < y ∧ IsCubicTwoPowSol D x y c}.Infinite := by
  obtain ⟨x₀, y₀, hsol⟩ := h
  refine (infinite_pos_modEq_shifts x₀ c).mono ?_
  rintro x ⟨hx_pos, hmod⟩
  obtain ⟨y, hsol_x⟩ := exists_isCubicTwoPowSol_of_modEq hsol hmod
  have hlhs : 0 < x ^ 3 + D := by positivity
  have hpow : 0 < (2 : ℤ) ^ c := by positivity
  rw [hsol_x.2] at hlhs
  exact ⟨hx_pos, y, pos_of_mul_pos_right hlhs hpow.le, hsol_x⟩

/-- For $D > 0$, the equation $x^3 + D = 2^c y$ with $y$ odd has an integer solution if and only
if it has a solution in positive integers $x > 0$, $y > 0$. -/
theorem exists_isCubicTwoPowSol_iff_exists_pos {D : ℤ} (hD : 0 < D) (c : ℕ) :
    (∃ x y : ℤ, IsCubicTwoPowSol D x y c) ↔
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ IsCubicTwoPowSol D x y c := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, hsol⟩ := (infinite_pos_isCubicTwoPowSol_of_exists hD c h).nonempty
    exact ⟨x, y, hx, hy, hsol⟩
  · rintro ⟨x, y, _, _, hsol⟩
    exact ⟨x, y, hsol⟩

/-- For $D > 0$, the equation $x^3 + D = 2^c y$ with $y$ odd has an integer solution if and only
if it has a nontrivial integer solution with $x \ne 0$. -/
theorem exists_isCubicTwoPowSol_iff_exists_ne_zero {D : ℤ} (hD : 0 < D) (c : ℕ) :
    (∃ x y : ℤ, IsCubicTwoPowSol D x y c) ↔
      ∃ x y : ℤ, x ≠ 0 ∧ IsCubicTwoPowSol D x y c := by
  constructor
  · intro h
    obtain ⟨x, y, hx, _, hsol⟩ := (exists_isCubicTwoPowSol_iff_exists_pos hD c).mp h
    exact ⟨x, y, hx.ne', hsol⟩
  · rintro ⟨x, y, _, hsol⟩
    exact ⟨x, y, hsol⟩

/-! ### Parameter-family predicates and exhaustive positive-integer decompositions -/

/-- Parameter predicate $D = 2^{2k}(8j + 7)$ ($k, j \in \mathbb{N}$) characterizing when the
$2$-adic valuation tree of $x^2 + D$ is infinite. -/
def IsInfiniteQuadParam (D : ℤ) : Prop :=
  ∃ k j : ℕ, D = (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)

theorem isInfiniteQuadParam_def (D : ℤ) :
    IsInfiniteQuadParam D = (∃ k j : ℕ, D = (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7)) := by
  rfl

@[simp, grind =]
theorem isInfiniteQuadParam_iff {D : ℤ} :
    IsInfiniteQuadParam D ↔ ∃ k j : ℕ, D = (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 7) := by
  rfl

/-- Parameter predicate $D = 2^{3k}(2j + 1)$ ($k, j \in \mathbb{N}$) characterizing when the
$2$-adic valuation tree of $x^3 + D$ is infinite. -/
def IsInfiniteCubicParam (D : ℤ) : Prop :=
  ∃ k j : ℕ, D = (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)

theorem isInfiniteCubicParam_def (D : ℤ) :
    IsInfiniteCubicParam D = (∃ k j : ℕ, D = (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1)) := by
  rfl

@[simp, grind =]
theorem isInfiniteCubicParam_iff {D : ℤ} :
    IsInfiniteCubicParam D ↔ ∃ k j : ℕ, D = (2 : ℤ) ^ (3 * k) * (2 * (j : ℤ) + 1) := by
  rfl

private lemma pos_two_adic_decomp {D : ℤ} (hD : 0 < D) :
    ∃ v : ℕ, ∃ m : ℤ, 0 < m ∧ ¬ ((2 : ℤ) ∣ m) ∧ padicValInt 2 D = v ∧
      D = (2 : ℤ) ^ v * m := by
  let v := padicValInt 2 D
  let m := D / (2 : ℤ) ^ v
  have hm_spec : ¬ ((2 : ℤ) ∣ m) ∧ D = (2 : ℤ) ^ v * m :=
    not_two_dvd_and_eq_two_pow_mul_iff.mpr ⟨hD.ne', rfl, rfl⟩
  have hpow : 0 < (2 : ℤ) ^ v := by positivity
  have hm_pos : 0 < m := pos_of_mul_pos_right (hm_spec.2 ▸ hD) hpow.le
  exact ⟨v, m, hm_pos, hm_spec.1, rfl, hm_spec.2⟩

private lemma eq_of_two_pow_mul_odd {v₁ v₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : ¬ ((2 : ℤ) ∣ m₁)) (hm₂ : ¬ ((2 : ℤ) ∣ m₂))
    (heq : (2 : ℤ) ^ v₁ * m₁ = (2 : ℤ) ^ v₂ * m₂) : v₁ = v₂ ∧ m₁ = m₂ := by
  have h₁ :=
    (not_two_dvd_and_eq_two_pow_mul_iff (a := (2 : ℤ) ^ v₁ * m₁) (y := m₁) (c := v₁)).mp
      ⟨hm₁, rfl⟩
  have h₂ :=
    (not_two_dvd_and_eq_two_pow_mul_iff (a := (2 : ℤ) ^ v₁ * m₁) (y := m₂) (c := v₂)).mp
      ⟨hm₂, heq⟩
  have hv : v₁ = v₂ := h₁.2.1.symm.trans h₂.2.1
  subst hv
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero v₁ (by decide)) heq⟩

/-- Exhaustive decomposition of positive integers $D > 0$ outside the infinite quadratic family
$2^{2k}(8j + 7)$ into $2^{2k + 1}(2j + 1)$, $2^{2k}(4j + 1)$, or $2^{2k}(8j + 3)$. -/
theorem not_isInfiniteQuadParam_iff {D : ℤ} (hD : 0 < D) :
    ¬ IsInfiniteQuadParam D ↔
      (∃ k j : ℕ, D = (2 : ℤ) ^ (2 * k + 1) * (2 * (j : ℤ) + 1)) ∨
      (∃ k j : ℕ, D = (2 : ℤ) ^ (2 * k) * (4 * (j : ℤ) + 1)) ∨
      (∃ k j : ℕ, D = (2 : ℤ) ^ (2 * k) * (8 * (j : ℤ) + 3)) := by
  constructor
  · intro hnot
    obtain ⟨v, m, hm_pos, hm_odd, -, rfl⟩ := pos_two_adic_decomp hD
    have hm_mod2 : m % 2 = 1 := by omega
    rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
    · have hmod8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
      rcases hmod8 with h1 | h3 | h5 | h7
      · refine Or.inr (Or.inl ⟨k, ((m - 1) / 4).toNat, ?_⟩)
        congr 1
        omega
      · refine Or.inr (Or.inr ⟨k, ((m - 3) / 8).toNat, ?_⟩)
        congr 1
        omega
      · refine Or.inr (Or.inl ⟨k, ((m - 1) / 4).toNat, ?_⟩)
        congr 1
        omega
      · exfalso
        refine hnot ⟨k, ((m - 7) / 8).toNat, ?_⟩
        congr 1
        omega
    · refine Or.inl ⟨k, ((m - 1) / 2).toNat, ?_⟩
      congr 1
      omega
  · rintro (⟨k, j, rfl⟩ | ⟨k, j, rfl⟩ | ⟨k, j, rfl⟩) ⟨k₀, j₀, h₀⟩
    · have h := eq_of_two_pow_mul_odd (by omega) (by omega) h₀
      omega
    · have h := eq_of_two_pow_mul_odd (by omega) (by omega) h₀
      omega
    · have h := eq_of_two_pow_mul_odd (by omega) (by omega) h₀
      omega

/-- Exhaustive decomposition of positive integers $D > 0$ outside the infinite cubic family
$2^{3k}(2j + 1)$ into $2^{3k + i}(2j + 1)$ with $i \in \{1, 2\}$. -/
theorem not_isInfiniteCubicParam_iff {D : ℤ} (hD : 0 < D) :
    ¬ IsInfiniteCubicParam D ↔
      ∃ k i j : ℕ, (i = 1 ∨ i = 2) ∧ D = (2 : ℤ) ^ (3 * k + i) * (2 * (j : ℤ) + 1) := by
  constructor
  · intro hnot
    obtain ⟨v, m, hm_pos, hm_odd, -, rfl⟩ := pos_two_adic_decomp hD
    set j : ℕ := ((m - 1) / 2).toNat
    set k : ℕ := v / 3
    have hm_eq : m = 2 * (j : ℤ) + 1 := by omega
    have hv_mod : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases hv_mod with h0 | h1 | h2
    · exfalso
      refine hnot ⟨k, j, ?_⟩
      have hv_eq : v = 3 * k := by omega
      rw [hv_eq, hm_eq]
    · refine ⟨k, 1, j, Or.inl rfl, ?_⟩
      have hv_eq : v = 3 * k + 1 := by omega
      rw [hv_eq, hm_eq]
    · refine ⟨k, 2, j, Or.inr rfl, ?_⟩
      have hv_eq : v = 3 * k + 2 := by omega
      rw [hv_eq, hm_eq]
  · rintro ⟨k, i, j, hi, rfl⟩ ⟨k₀, j₀, h₀⟩
    have h := eq_of_two_pow_mul_odd (by omega) (by omega) h₀
    omega

/-! ### Recursive sequence for $x^2 + 7 = 2^c y$ -/

/-- Recursive step producing the next $x$-coordinate for $x^2 + 7 = 2^c y$ from a prior pair
$(x, y)$: keeps $x$ if $y$ is even, and reflects to $2^{c - 2} - x$ if $y$ is odd. -/
def quadSevenNextX (c : ℕ) (x y : ℤ) : ℤ :=
  if Even y then x else (2 : ℤ) ^ (c - 2) - x

theorem quadSevenNextX_def (c : ℕ) (x y : ℤ) :
    quadSevenNextX c x y = if Even y then x else (2 : ℤ) ^ (c - 2) - x := by
  rfl

/-- Recursive step producing the next $y$-coordinate $\frac{x_c^2 + 7}{2^c}$ for
$x^2 + 7 = 2^c y$. -/
def quadSevenNextY (c : ℕ) (x y : ℤ) : ℤ :=
  ((quadSevenNextX c x y) ^ 2 + 7) / (2 : ℤ) ^ c

theorem quadSevenNextY_def (c : ℕ) (x y : ℤ) :
    quadSevenNextY c x y = ((quadSevenNextX c x y) ^ 2 + 7) / (2 : ℤ) ^ c := by
  rfl

/-- Recursive sequence of integer pairs $(x_c, y_c)$ satisfying $x_c^2 + 7 = 2^c y_c$ for $c \ge 3$
with $(x_3, y_3) = (1, 1)$ and $(1, \lfloor 8 / 2^c \rfloor)$ for $c \le 3$. -/
def quadSevenPair : ℕ → ℤ × ℤ
  | 0 => (1, (8 : ℤ) / (2 : ℤ) ^ 0)
  | 1 => (1, (8 : ℤ) / (2 : ℤ) ^ 1)
  | 2 => (1, (8 : ℤ) / (2 : ℤ) ^ 2)
  | 3 => (1, (8 : ℤ) / (2 : ℤ) ^ 3)
  | c + 4 =>
    let p := quadSevenPair (c + 3)
    (quadSevenNextX (c + 4) p.1 p.2, quadSevenNextY (c + 4) p.1 p.2)

/-- Closed-form initial values of `quadSevenPair c` for $c \le 3$. -/
theorem quadSevenPair_of_le_three {c : ℕ} (hc : c ≤ 3) :
    quadSevenPair c = (1, (8 : ℤ) / (2 : ℤ) ^ c) := by
  rcases c with _ | _ | _ | _ | c
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem quadSevenPair_three : quadSevenPair 3 = (1, 1) := by
  rfl

/-- Recursion equation for `quadSevenPair (c + 1)` when $3 \le c$. -/
theorem quadSevenPair_succ {c : ℕ} (hc : 3 ≤ c) :
    quadSevenPair (c + 1) =
      (quadSevenNextX (c + 1) (quadSevenPair c).1 (quadSevenPair c).2,
        quadSevenNextY (c + 1) (quadSevenPair c).1 (quadSevenPair c).2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rfl

/-- The $x$-coordinate $x_c$ of the recursive solution pair for $x^2 + 7 = 2^c y$. -/
def quadSevenX (c : ℕ) : ℤ :=
  (quadSevenPair c).1

theorem quadSevenX_def (c : ℕ) : quadSevenX c = (quadSevenPair c).1 := by
  rfl

/-- The $y$-coordinate $y_c$ of the recursive solution pair for $x^2 + 7 = 2^c y$. -/
def quadSevenY (c : ℕ) : ℤ :=
  (quadSevenPair c).2

theorem quadSevenY_def (c : ℕ) : quadSevenY c = (quadSevenPair c).2 := by
  rfl

@[simp, grind =]
theorem quadSevenX_three : quadSevenX 3 = 1 := by
  rfl

@[simp, grind =]
theorem quadSevenY_three : quadSevenY 3 = 1 := by
  rfl

@[simp, grind =]
theorem quadSevenX_succ {c : ℕ} (hc : 3 ≤ c) :
    quadSevenX (c + 1) = quadSevenNextX (c + 1) (quadSevenX c) (quadSevenY c) := by
  rw [quadSevenX_def, quadSevenPair_succ hc, ← quadSevenX_def, ← quadSevenY_def]

@[simp, grind =]
theorem quadSevenY_succ {c : ℕ} (hc : 3 ≤ c) :
    quadSevenY (c + 1) = quadSevenNextY (c + 1) (quadSevenX c) (quadSevenY c) := by
  rw [quadSevenY_def, quadSevenPair_succ hc, ← quadSevenX_def, ← quadSevenY_def]

private lemma quadSeven_invariants {c : ℕ} (hc : 3 ≤ c) :
    quadSevenX c ^ 2 + 7 = (2 : ℤ) ^ c * quadSevenY c ∧
      0 < quadSevenX c ∧
      quadSevenX c < (2 : ℤ) ^ (c - 2) ∧
      Odd (quadSevenX c) := by
  induction c, hc using Nat.le_induction with
  | base =>
    refine ⟨by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  | succ c hc ih =>
    rcases ih with ⟨hsq, hx_pos, hx_lt, hx_odd⟩
    rw [quadSevenX_succ hc, quadSevenY_succ hc, quadSevenNextY_def, ← quadSevenX_succ hc]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
    have hc_ge : 3 ≤ m + 3 := by omega
    rw [quadSevenX_succ hc_ge, quadSevenNextX_def]
    by_cases hy : Even (quadSevenY (m + 3))
    · simp only [hy, ↓reduceIte]
      obtain ⟨k, hk⟩ := hy
      have hdvd : (2 : ℤ) ^ (m + 3 + 1) ∣ quadSevenX (m + 3) ^ 2 + 7 := by
        refine ⟨k, ?_⟩
        rw [hsq, hk, pow_succ]
        ring
      have hlt_succ : quadSevenX (m + 3) < (2 : ℤ) ^ (m + 3 + 1 - 2) := by
        have hle : (2 : ℤ) ^ (m + 3 - 2) ≤ (2 : ℤ) ^ (m + 3 + 1 - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact lt_of_lt_of_le hx_lt hle
      exact ⟨(Int.mul_ediv_cancel' hdvd).symm, hx_pos, hlt_succ, hx_odd⟩
    · simp only [hy, ↓reduceIte]
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hy
      obtain ⟨n, hn⟩ := hx_odd
      have hsub : m + 3 + 1 - 2 = m + 2 := by omega
      have hsub_prev : m + 3 - 2 = m + 1 := by omega
      rw [hsub]
      have hdvd : (2 : ℤ) ^ (m + 3 + 1) ∣ ((2 : ℤ) ^ (m + 2) - quadSevenX (m + 3)) ^ 2 + 7 := by
        refine ⟨(2 : ℤ) ^ m + k - n, ?_⟩
        have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        have hp3 : (2 : ℤ) ^ (m + 3) = 8 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        have hp4 : (2 : ℤ) ^ (m + 3 + 1) = 16 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        calc
          ((2 : ℤ) ^ (m + 2) - quadSevenX (m + 3)) ^ 2 + 7
              = ((2 : ℤ) ^ (m + 2)) ^ 2 - 2 * (2 : ℤ) ^ (m + 2) * quadSevenX (m + 3) +
                  (quadSevenX (m + 3) ^ 2 + 7) := by ring
          _ = (4 * (2 : ℤ) ^ m) ^ 2 - 2 * (4 * (2 : ℤ) ^ m) * (2 * n + 1) +
                8 * (2 : ℤ) ^ m * (2 * k + 1) := by
              rw [hsq, hk, hp2, hp3]
              nth_rw 1 [hn]
          _ = (2 : ℤ) ^ (m + 3 + 1) * ((2 : ℤ) ^ m + k - n) := by
              rw [hp4]
              ring
      have hpos' : 0 < (2 : ℤ) ^ (m + 2) - quadSevenX (m + 3) := by
        rw [hsub_prev] at hx_lt
        have hle : (2 : ℤ) ^ (m + 1) ≤ (2 : ℤ) ^ (m + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hlt' : (2 : ℤ) ^ (m + 2) - quadSevenX (m + 3) < (2 : ℤ) ^ (m + 2) := by linarith
      have hodd' : Odd ((2 : ℤ) ^ (m + 2) - quadSevenX (m + 3)) := by
        refine ⟨2 * (2 : ℤ) ^ m - n - 1, ?_⟩
        have hp2 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; ring
        rw [hp2, hn]
        ring
      exact ⟨(Int.mul_ediv_cancel' hdvd).symm, hpos', hlt', hodd'⟩

/-- For every $c \ge 3$, the recursive pair $(x_c, y_c)$ satisfies $x_c^2 + 7 = 2^c y_c$. -/
theorem quadSevenX_sq_add_seven {c : ℕ} (hc : 3 ≤ c) :
    quadSevenX c ^ 2 + 7 = (2 : ℤ) ^ c * quadSevenY c :=
  (quadSeven_invariants hc).1

/-- For every $c \ge 3$, the recursive $x$-coordinate $x_c$ is strictly positive. -/
theorem quadSevenX_pos {c : ℕ} (hc : 3 ≤ c) : 0 < quadSevenX c :=
  (quadSeven_invariants hc).2.1

/-- For every $c \ge 3$, the recursive $x$-coordinate satisfies $x_c < 2^{c - 2}$. -/
theorem quadSevenX_lt {c : ℕ} (hc : 3 ≤ c) : quadSevenX c < (2 : ℤ) ^ (c - 2) :=
  (quadSeven_invariants hc).2.2.1

/-- For every $c \ge 3$, the recursive $x$-coordinate $x_c$ is odd. -/
theorem odd_quadSevenX {c : ℕ} (hc : 3 ≤ c) : Odd (quadSevenX c) :=
  (quadSeven_invariants hc).2.2.2

/-- For every $c \ge 3$, the recursive $y$-coordinate $y_c$ is strictly positive. -/
theorem quadSevenY_pos {c : ℕ} (hc : 3 ≤ c) : 0 < quadSevenY c := by
  have hsq := quadSevenX_sq_add_seven hc
  have hlhs : 0 < quadSevenX c ^ 2 + 7 := by positivity
  have hpow : 0 < (2 : ℤ) ^ c := by positivity
  rw [hsq] at hlhs
  exact pos_of_mul_pos_right hlhs hpow.le

end Papers.arxiv_2105_03352

end
