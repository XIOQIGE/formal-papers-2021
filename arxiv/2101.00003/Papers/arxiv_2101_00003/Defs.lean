module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Hermann Haeusler, "Yet another
   argument in favour of NP=CoNP", arXiv:2101.00003, https://arxiv.org/abs/2101.00003. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Shared Growth-Rate Definitions for `arXiv:2101.00003`

Shared super-polynomial growth predicates on `ℕ → ℕ` used both in the complexity-theoretic
proof-system formulations (Section 3, `For:First` and `For:NPneqCoNP`) and in the minimal
implicational natural-deduction proof-tree theory (Section 3, Definitions 1--3 and
Proposition 2, `prop:EquivSuperSuper`) of Edward Hermann Haeusler,
*Yet another argument in favour of NP=CoNP* (`arXiv:2101.00003`).

## Main definitions

* `Papers.«arxiv-2101.00003».IsEventuallySuperpoly`: eventual super-polynomial growth
  (`∀ p > 0, ∃ n₀, ∀ n > n₀, n ^ p < F n`), matching `Dez14-MainNPcoNP.tex:431`.
* `Papers.«arxiv-2101.00003».IsNotPolyBounded`: non-polynomial-boundedness (infinitely-often
  super-polynomial growth: `∀ p > 0, ∀ n₀, ∃ n > n₀, n ^ p < F n`).

## Main results

* `Papers.«arxiv-2101.00003».isEventuallySuperpoly_two_pow`: `2 ^ n` is eventually
  super-polynomial.
* `Papers.«arxiv-2101.00003».not_isNotPolyBounded_of_le_linear`: any function bounded above by
  `n + C` is not super-polynomial under either growth notion.
-/

public section

namespace Papers.arxiv_2101_00003

/-- A function `F : ℕ → ℕ` is **eventually super-polynomial** when for every positive exponent `p`,
there exists a threshold `n₀` beyond which `F n > n ^ p` (`Dez14-MainNPcoNP.tex:431`). -/
@[expose] def IsEventuallySuperpoly (F : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → n ^ p < F n

/-- A function `F : ℕ → ℕ` is **not polynomially bounded** (super-polynomial infinitely often)
when for every positive exponent `p` and every threshold `n₀`, there is some `n > n₀` with
`F n > n ^ p`. -/
@[expose] def IsNotPolyBounded (F : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ n₀ : ℕ, ∃ n : ℕ, n₀ < n ∧ n ^ p < F n

/-- Eventual super-polynomial growth implies non-polynomial boundedness. -/
theorem IsEventuallySuperpoly.isNotPolyBounded {F : ℕ → ℕ} (h : IsEventuallySuperpoly F) :
    IsNotPolyBounded F := by
  intro p hp n₀
  obtain ⟨m₀, hm₀⟩ := h p hp
  exact ⟨max m₀ n₀ + 1, by omega, hm₀ _ (by omega)⟩

/-- Any function bounded by `a * n + b` is not polynomially bounded from below (fails
`IsNotPolyBounded`). -/
theorem not_isNotPolyBounded_of_le_linear {F : ℕ → ℕ} {a b : ℕ} (hF : ∀ n, F n ≤ a * n + b) :
    ¬IsNotPolyBounded F := by
  intro h
  obtain ⟨n, hn, hlt⟩ := h 2 (by omega) (a + b + 1)
  have h1 : F n ≤ a * n + b := hF n
  have h2 : a * n + b < n * n := by
    have : a * n + b ≤ a * n + b * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right b (by omega)) _
    have : (a + b) * n < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    nlinarith
  have h3 : n ^ 2 = n * n := by ring
  omega

/-- Any function bounded by `a * n + b` is not eventually super-polynomial. -/
theorem not_isEventuallySuperpoly_of_le_linear {F : ℕ → ℕ} {a b : ℕ} (hF : ∀ n, F n ≤ a * n + b) :
    ¬IsEventuallySuperpoly F :=
  fun h => not_isNotPolyBounded_of_le_linear hF h.isNotPolyBounded

/-- Any function that vanishes past a threshold is not polynomially bounded from below. -/
theorem not_isNotPolyBounded_of_eventually_zero {F : ℕ → ℕ} {m₀ : ℕ}
    (hF : ∀ n, m₀ < n → F n = 0) : ¬IsNotPolyBounded F := by
  intro h
  obtain ⟨n, hn, hlt⟩ := h 1 (by omega) m₀
  rw [hF n hn] at hlt
  omega

/-- Auxiliary lower bound on descending factorials: `m ^ k ≤ n.descFactorial k` whenever
`m + k ≤ n + 1`. -/
private theorem pow_le_descFactorial : ∀ (n m k : ℕ), m + k ≤ n + 1 → m ^ k ≤ n.descFactorial k
  | _, _, 0, _ => by simp
  | n, m, k + 1, h => by
    rw [pow_succ', Nat.descFactorial_succ]
    have h1 : m ≤ n - k := by omega
    have h2 : m ^ k ≤ n.descFactorial k := pow_le_descFactorial n m k (by omega)
    exact Nat.mul_le_mul h1 h2

/-- The exponential function `fun n ↦ 2 ^ n` is eventually super-polynomial. -/
theorem isEventuallySuperpoly_two_pow : IsEventuallySuperpoly (fun n => 2 ^ n) := by
  intro p _hp
  refine ⟨max (2 * p) (2 ^ (p + 1) * (p + 1).factorial), fun n hn => ?_⟩
  have h2p : 2 * p ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn)
  have hB : 2 ^ (p + 1) * (p + 1).factorial < n :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hsub : n ≤ 2 * (n - p) := by omega
  have hpow : n ^ (p + 1) ≤ 2 ^ (p + 1) * (n - p) ^ (p + 1) := by
    calc
      n ^ (p + 1) ≤ (2 * (n - p)) ^ (p + 1) := Nat.pow_le_pow_left hsub _
      _ = 2 ^ (p + 1) * (n - p) ^ (p + 1) := Nat.mul_pow 2 (n - p) (p + 1)
  have hdesc : (n - p) ^ (p + 1) ≤ n.descFactorial (p + 1) :=
    pow_le_descFactorial n (n - p) (p + 1) (by omega)
  have hchoose : n.choose (p + 1) ≤ 2 ^ n := by
    have hsum := Nat.sum_range_choose n
    by_cases hle : p + 1 ≤ n
    · have hmem : p + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc
        n.choose (p + 1) ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ n := hsum
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  have hmul : n * n ^ p ≤ 2 ^ (p + 1) * (p + 1).factorial * 2 ^ n := by
    calc
      n * n ^ p = n ^ (p + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (p + 1) * (n - p) ^ (p + 1) := hpow
      _ ≤ 2 ^ (p + 1) * n.descFactorial (p + 1) := Nat.mul_le_mul_left _ hdesc
      _ = 2 ^ (p + 1) * ((p + 1).factorial * n.choose (p + 1)) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = 2 ^ (p + 1) * (p + 1).factorial * n.choose (p + 1) := by ring
      _ ≤ 2 ^ (p + 1) * (p + 1).factorial * 2 ^ n := Nat.mul_le_mul_left _ hchoose
  have hstrict : 2 ^ (p + 1) * (p + 1).factorial * 2 ^ n < n * 2 ^ n :=
    Nat.mul_lt_mul_of_pos_right hB (Nat.two_pow_pos n)
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hstrict)

/-- A function dominating `2 ^ n` past some threshold is eventually super-polynomial. -/
theorem isEventuallySuperpoly_of_two_pow_le {F : ℕ → ℕ} {m₀ : ℕ}
    (hF : ∀ n, m₀ ≤ n → 2 ^ n ≤ F n) : IsEventuallySuperpoly F := by
  intro p hp
  obtain ⟨n₀, hn₀⟩ := isEventuallySuperpoly_two_pow p hp
  exact ⟨max n₀ m₀, fun n hn =>
    lt_of_lt_of_le (hn₀ n (lt_of_le_of_lt (le_max_left _ _) hn))
      (hF n (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)))⟩

end Papers.arxiv_2101_00003
