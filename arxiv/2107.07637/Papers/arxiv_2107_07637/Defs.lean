module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Lakein, Anne Larsen, "A Proof of
   Merca's Conjectures on Sums of Odd Divisor Functions", arXiv:2107.07637,
   https://arxiv.org/abs/2107.07637. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Discrete

/-!
# Definitions, Odd Divisor Parity, and Convergence Bounds (`arxiv-2107.07637`)

Core definitions and foundational properties for Kaya Lakein and Anne Larsen,
*A Proof of Merca's Conjectures on Sums of Odd Divisor Functions* (`arXiv:2107.07637`):

1. The sum-of-odd-divisors function $\sigma_{\mathrm{odd}}(n)$ extended by $0$ to $n \le 0$,
   together with its parity characterization ($\sigma_{\mathrm{odd}}(n)$ is odd if and only if
   $n > 0$ is a square or twice a square).
2. Generalized $m$-gonal numbers $P_m(k) = \frac{(m - 2)k^2 - (m - 4)k}{2}$ via
   `Nat.genPolygonal`, with rational-form bridge and injectivity of $P_5$.
3. The three congruence predicates `HoldsCongruenceOne`, `HoldsCongruenceTwo`, and
   `HoldsCongruenceThree` corresponding to the three displayed families in the paper, together
   with finite-support truncation for $m \ge 3$ and series divergence for $m \in \{1, 2\}$.

## Main declarations

* `Papers.arxiv_2107_07637.sigOdd`, `Papers.arxiv_2107_07637.sigOdd_def`,
  `Papers.arxiv_2107_07637.sigOdd_of_nonpos`, `Papers.arxiv_2107_07637.sigOdd_natCast`,
  `Papers.arxiv_2107_07637.odd_sigOdd_iff`,
  `Papers.arxiv_2107_07637.sigOdd_natCast_modEq_two_sigma`:
  sum of odd divisors, its parity characterization, and parity congruence with $\sigma(n)$.
* `Papers.arxiv_2107_07637.ratCast_genPolygonal`,
  `Papers.arxiv_2107_07637.genPolygonal_five_injective`:
  rational-coefficient bridge for $P_m(k)$ and injectivity of $P_5$.
* `Papers.arxiv_2107_07637.HoldsCongruenceOne`,
  `Papers.arxiv_2107_07637.HoldsCongruenceTwo`,
  `Papers.arxiv_2107_07637.HoldsCongruenceThree`:
  the three congruence conditions over $n \in \mathbb{Z}^+$.
* `Papers.arxiv_2107_07637.summable_sigOdd_sub_genPolygonal`,
  `Papers.arxiv_2107_07637.tsum_sigOdd_sub_genPolygonal_eq_sum`,
  `Papers.arxiv_2107_07637.not_holdsCongruenceOne_one`,
  `Papers.arxiv_2107_07637.not_holdsCongruenceOne_two`:
  finite-support truncation for $m \ge 3$ and divergence exclusion of $m \in \{1, 2\}$.

## Source correspondence

* `main.tex` (`arXiv:2107.07637`):
  * Equation (1) (``): `Nat.genPolygonal` and `ratCast_genPolygonal`.
  * Unnumbered display for $\sigma_{\mathrm{odd}}(n)$ (line 140): `sigOdd`.
  * Parity agreement between $\sigma(n)$ and $\sigma_{\mathrm{odd}}(n)$ (lines 138–142):
    `sigOdd_natCast_modEq_two_sigma`.
  * Equations (2)–(4) (``, ``, ``):
    `HoldsCongruenceOne`, `HoldsCongruenceTwo`, `HoldsCongruenceThree`.
  * Parity claim on $\sigma_{\mathrm{odd}}(n)$ (line 190): `odd_sigOdd_iff`.
  * Divergence remark for $m \in \{1, 2\}$ (line 222): `not_holdsCongruenceOne_one`,
    `not_holdsCongruenceOne_two`.

## Formalization Notes

* In `main.tex` (line 143), $m$ is introduced as a "positive integer", whereas congruences (3)
  and (4) are modulo $m$; for $m = 1 \in \mathbb{Z}^+$, every congruence modulo $1$ holds
  trivially. `HoldsCongruenceTwo` and `HoldsCongruenceThree` are defined for all $m \in \mathbb{N}$
  so both the intended $m \ge 2$ classification and the $m = 1$ behavior are captured.
-/

@[expose] public section

namespace Papers.arxiv_2107_07637

open PaperLib

/-- The sum of positive odd divisors $\sigma_{\mathrm{odd}}(n)$ for $n > 0$, extended by $0$
for $n \le 0$. -/
def sigOdd (n : ℤ) : ℤ :=
  if 0 < n then ∑ d ∈ n.toNat.divisors with Odd d, (d : ℤ) else 0

/-- Defining formula for `sigOdd`. -/
theorem sigOdd_def (n : ℤ) :
    sigOdd n = if 0 < n then ∑ d ∈ n.toNat.divisors with Odd d, (d : ℤ) else 0 := rfl

/-- For every $n \le 0$, `sigOdd n = 0`. -/
@[simp, grind =]
theorem sigOdd_of_nonpos {n : ℤ} (hn : n ≤ 0) : sigOdd n = 0 := by
  rw [sigOdd_def, ite_eq_right_iff]
  intro hlt
  omega

/-- `sigOdd 0 = 0`. -/
theorem sigOdd_zero : sigOdd 0 = 0 := sigOdd_of_nonpos le_rfl

/-- For every negative integer $n < 0$, `sigOdd n = 0`. -/
@[simp, grind =]
theorem sigOdd_neg {n : ℤ} (hn : n < 0) : sigOdd n = 0 := sigOdd_of_nonpos hn.le

/-- Evaluation of `sigOdd` on a natural number cast `(n : ℤ)`. -/
theorem sigOdd_natCast (n : ℕ) :
    sigOdd (n : ℤ) = ∑ d ∈ n.divisors with Odd d, (d : ℤ) := by
  rw [sigOdd_def]
  cases n with
  | zero => simp
  | succ k =>
    have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.succ_pos k)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos)), Int.toNat_natCast]

/-- `sigOdd n` is always nonnegative. -/
theorem sigOdd_nonneg (n : ℤ) : 0 ≤ sigOdd n := by
  rw [sigOdd_def]
  split_ifs with h
  · exact Finset.sum_nonneg fun d _ ↦ Nat.cast_nonneg d
  · exact le_rfl

/-- `0 < sigOdd n` if and only if `0 < n`. -/
theorem sigOdd_pos_iff {n : ℤ} : 0 < sigOdd n ↔ 0 < n := by
  constructor
  · intro hpos
    by_contra hle
    rw [sigOdd_of_nonpos (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  · intro hn
    rw [sigOdd_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))]
    have hne : n.toNat ≠ 0 := by omega
    have hmem : 1 ∈ n.toNat.divisors.filter Odd := by
      simp [hne]
    exact Finset.sum_pos' (fun d _ ↦ Nat.cast_nonneg d) ⟨1, hmem, by norm_num⟩

/-- `sigOdd 1 = 1`. -/
@[simp, grind =]
theorem sigOdd_one : sigOdd 1 = 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, sigOdd_natCast]
  decide

/-- `sigOdd 2 = 1`. -/
@[simp, grind =]
theorem sigOdd_two : sigOdd 2 = 1 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, sigOdd_natCast]
  decide

/-- `sigOdd 3 = 4`. -/
@[simp, grind =]
theorem sigOdd_three : sigOdd 3 = 4 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, sigOdd_natCast]
  decide

/-- `sigOdd 4 = 1`. -/
@[simp, grind =]
theorem sigOdd_four : sigOdd 4 = 1 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, sigOdd_natCast]
  decide

/-- `sigOdd 5 = 6`. -/
@[simp, grind =]
theorem sigOdd_five : sigOdd 5 = 6 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, sigOdd_natCast]
  decide

/-- `sigOdd 6 = 4`. -/
@[simp, grind =]
theorem sigOdd_six : sigOdd 6 = 4 := by
  rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, sigOdd_natCast]
  decide

private lemma oddDivisors_two_mul (k : ℕ) :
    (2 * k).divisors.filter Odd = k.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or]
  constructor
  · rintro ⟨⟨hdvd, hk0⟩, hodd⟩
    exact ⟨⟨Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hodd) hdvd, hk0⟩, hodd⟩
  · rintro ⟨⟨hdvd, hk0⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hdvd 2, hk0⟩, hodd⟩

private lemma sum_mod_two_eq_card_mod_two (s : Finset ℕ) (hs : ∀ d ∈ s, Odd d) :
    (∑ d ∈ s, d) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha1 : a % 2 = 1 := Nat.odd_iff.mp (hs a (Finset.mem_insert_self a s))
    have ih' := ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

private lemma odd_card_divisors_iff_isSquare {m : ℕ} (hm : 0 < m) :
    Odd m.divisors.card ↔ IsSquare m := by
  have hm0 : m ≠ 0 := hm.ne'
  have hlt_gt :
      (m.divisors.filter fun d ↦ d * d < m).card =
        (m.divisors.filter fun d ↦ m < d * d).card := by
    refine Finset.card_bij (fun d _ ↦ m / d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, _⟩, hlt⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hm0⟩, ?_⟩
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
      have hq0 : 0 < m / d₂ := Nat.div_pos (Nat.le_of_dvd hm hd₂.1.1)
        (Nat.pos_of_dvd_of_pos hd₂.1.1 hm)
      rw [heq] at h1
      exact mul_right_cancel₀ hq0.ne' (h1.trans h2.symm)
    · intro e he
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      rcases he with ⟨⟨hevd, _⟩, hgt⟩
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hevd hm
      have hmul : e * (m / e) = m := Nat.mul_div_cancel' hevd
      refine ⟨m / e, ?_, Nat.div_div_self hevd hm0⟩
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hevd, hm0⟩, ?_⟩
      nlinarith
  have hsplit1 :
      m.divisors.card =
        (m.divisors.filter fun d ↦ d * d = m).card +
          (m.divisors.filter fun d ↦ d * d ≠ m).card :=
    (Finset.card_filter_add_card_filter_not (fun d ↦ d * d = m)).symm
  have hsplit2 :
      (m.divisors.filter fun d ↦ d * d ≠ m).card =
        (m.divisors.filter fun d ↦ d * d < m).card +
          (m.divisors.filter fun d ↦ m < d * d).card := by
    have heq :
        (m.divisors.filter fun d ↦ d * d ≠ m) =
          (m.divisors.filter fun d ↦ d * d < m) ∪ (m.divisors.filter fun d ↦ m < d * d) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hd, hne⟩
        rcases lt_trichotomy (d * d) m with hlt | heq | hgt
        · exact Or.inl ⟨hd, hlt⟩
        · exact False.elim (hne heq)
        · exact Or.inr ⟨hd, hgt⟩
      · rintro (⟨hd, hlt⟩ | ⟨hd, hgt⟩)
        · exact ⟨hd, by omega⟩
        · exact ⟨hd, by omega⟩
    rw [heq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro d _ h1 h2
    omega
  constructor
  · intro hodd
    have hne0 : (m.divisors.filter fun d ↦ d * d = m).card ≠ 0 := by
      intro h0
      rw [hsplit1, h0, hsplit2, hlt_gt] at hodd
      rcases hodd with ⟨k, hk⟩
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.2.symm⟩
  · rintro ⟨l, rfl⟩
    have heq_single : ((l * l).divisors.filter fun d ↦ d * d = l * l) = {l} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hm0, not_false_eq_true, and_true,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsq⟩
        nlinarith
      · rintro rfl
        exact ⟨⟨_, rfl⟩, rfl⟩
    rw [hsplit1, heq_single, Finset.card_singleton, hsplit2, hlt_gt]
    exact ⟨((l * l).divisors.filter fun d ↦ d * d < l * l).card, by omega⟩

private lemma odd_sum_oddDivisors_nat :
    ∀ m : ℕ, 0 < m →
      (Odd (∑ d ∈ m.divisors with Odd d, d) ↔
        ∃ l : ℕ, 0 < l ∧ (m = l ^ 2 ∨ m = 2 * l ^ 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hk2 : k + k = 2 * k := by ring
      rw [hk2] at hm ih ⊢
      have hk0 : 0 < k := by omega
      rw [oddDivisors_two_mul k, ih k (by omega) hk0]
      constructor
      · rintro ⟨l, hl0, hsq | h2sq⟩
        · exact ⟨l, hl0, Or.inr (by rw [hsq])⟩
        · exact ⟨2 * l, by omega, Or.inl (by rw [h2sq]; ring)⟩
      · rintro ⟨l, hl0, hsq | h2sq⟩
        · obtain ⟨r, rfl⟩ : Even l := by
            have hev : Even (l ^ 2) := ⟨k, by linarith⟩
            exact (Nat.even_pow.mp hev).1
          exact ⟨r, by omega, Or.inr (by nlinarith)⟩
        · exact ⟨l, hl0, Or.inl (by omega)⟩
    · have hfilter : m.divisors.filter Odd = m.divisors := by
        ext d
        simp only [Finset.mem_filter, and_iff_left_iff_imp, Nat.mem_divisors]
        intro hd
        exact hodd.of_dvd_nat hd.1
      rw [hfilter, Nat.odd_iff]
      have hmod := sum_mod_two_eq_card_mod_two m.divisors fun d hd ↦
        hodd.of_dvd_nat (Nat.mem_divisors.mp hd).1
      rw [hmod, ← Nat.odd_iff, odd_card_divisors_iff_isSquare hm]
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨l, by nlinarith, Or.inl (by ring)⟩
      · rintro ⟨l, hl0, hsq | h2sq⟩
        · exact ⟨l, by linarith⟩
        · exfalso
          have hev : Even m := ⟨l ^ 2, by linarith⟩
          exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- Parity characterization of $\sigma_{\mathrm{odd}}(n)$: `sigOdd n` is odd if and only if
$n > 0$ is either a square or twice a square. -/
theorem odd_sigOdd_iff (n : ℤ) :
    Odd (sigOdd n) ↔ 0 < n ∧ ∃ l : ℕ, 0 < l ∧ (n = (l : ℤ) ^ 2 ∨ n = 2 * (l : ℤ) ^ 2) := by
  by_cases hn : 0 < n
  · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hn.le
    subst hm_eq
    have hm : 0 < m := Int.natCast_pos.mp hn
    rw [sigOdd_natCast]
    have hcast :
        Odd (∑ d ∈ m.divisors with Odd d, (d : ℤ)) ↔
          Odd (∑ d ∈ m.divisors with Odd d, d) := by
      have heq : (∑ d ∈ m.divisors with Odd d, (d : ℤ)) =
          ((∑ d ∈ m.divisors with Odd d, d : ℕ) : ℤ) := by
        push_cast
        rfl
      rw [heq, Int.odd_natCast]
    rw [hcast, odd_sum_oddDivisors_nat m hm]
    simp only [hn, true_and]
    constructor
    · rintro ⟨l, hl0, hsq | h2sq⟩
      · exact ⟨l, hl0, Or.inl (by exact_mod_cast hsq)⟩
      · exact ⟨l, hl0, Or.inr (by exact_mod_cast h2sq)⟩
    · rintro ⟨l, hl0, hsq | h2sq⟩
      · exact ⟨l, hl0, Or.inl (by exact_mod_cast hsq)⟩
      · exact ⟨l, hl0, Or.inr (by exact_mod_cast h2sq)⟩
  · have hle : n ≤ 0 := not_lt.mp hn
    rw [sigOdd_of_nonpos hle]
    simp [hn]

/-- $\sigma_{\mathrm{odd}}(n)$ and the divisor function $\sigma(n) = \sum_{d \mid n} d$ have the
same parity for every $n \in \mathbb{N}$. -/
theorem sigOdd_natCast_modEq_two_sigma (n : ℕ) :
    sigOdd (n : ℤ) ≡ ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) [ZMOD 2] := by
  rw [sigOdd_natCast, ArithmeticFunction.sigma_one_apply]
  have hsplit : (∑ d ∈ n.divisors, (d : ℤ)) =
      (∑ d ∈ n.divisors with Odd d, (d : ℤ)) +
        (∑ d ∈ n.divisors with ¬ Odd d, (d : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not n.divisors Odd (fun d ↦ (d : ℤ))).symm
  have heven : 2 ∣ ∑ d ∈ n.divisors with ¬ Odd d, (d : ℤ) := by
    refine Finset.dvd_sum fun d hd ↦ ?_
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
    exact ⟨(k : ℤ), by push_cast [hk]; ring⟩
  push_cast
  rw [hsplit, Int.modEq_iff_dvd]
  simpa using heven.neg_left

/-- Rational-coefficient form of the generalized $m$-gonal number
$P_m(k) = \left(\frac{m}{2} - 1\right) k^2 - \left(\frac{m}{2} - 2\right) k$. -/
theorem ratCast_genPolygonal (m : ℕ) (k : ℤ) :
    ((Nat.genPolygonal m k : ℤ) : ℚ) =
      ((m : ℚ) / 2 - 1) * (k : ℚ) ^ 2 - ((m : ℚ) / 2 - 2) * (k : ℚ) := by
  have h2 : (2 : ℚ) * ((Nat.genPolygonal m k : ℤ) : ℚ) =
      ((m : ℚ) - 2) * (k : ℚ) ^ 2 - ((m : ℚ) - 4) * (k : ℚ) := by
    exact_mod_cast Nat.two_mul_genPolygonal m k
  linarith

/-- The generalized pentagonal map $k \mapsto P_5(k)$ is injective on $\mathbb{Z}$. -/
theorem genPolygonal_five_injective : Function.Injective (Nat.genPolygonal 5) := by
  intro x y hxy
  have hx := Nat.two_mul_genPolygonal 5 x
  have hy := Nat.two_mul_genPolygonal 5 y
  push_cast at hx hy
  have hdiff : (x - y) * (3 * (x + y) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · omega
  · omega

/-- The first congruence condition: for every $n \in \mathbb{Z}^+$, the series
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_m(k))$ converges and is congruent modulo
$2$ to $n$ if $n = P_m(j)$ for some $j \in \mathbb{Z}$ and to $0$ otherwise. -/
def HoldsCongruenceOne (m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ∧
      ((∃ j : ℤ, (n : ℤ) = Nat.genPolygonal m j) →
        (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ≡ (n : ℤ) [ZMOD 2]) ∧
      ((¬ ∃ j : ℤ, (n : ℤ) = Nat.genPolygonal m j) →
        (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ≡ 0 [ZMOD 2])

/-- Unfolding characterization of `HoldsCongruenceOne`. -/
@[simp, grind =]
theorem holdsCongruenceOne_iff (m : ℕ) :
    HoldsCongruenceOne m ↔
      ∀ n : ℕ, 0 < n →
        Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ∧
          ((∃ j : ℤ, (n : ℤ) = Nat.genPolygonal m j) →
            (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ≡ (n : ℤ) [ZMOD 2]) ∧
          ((¬ ∃ j : ℤ, (n : ℤ) = Nat.genPolygonal m j) →
            (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ≡ 0 [ZMOD 2]) :=
  Iff.rfl

/-- The second congruence condition: for every $n \in \mathbb{Z}^+$, the series
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_5(k))$ converges and is congruent modulo
$m$ to $n$ if $n = P_5(j)$ for some $j \in \mathbb{Z}$ and to $0$ otherwise. -/
def HoldsCongruenceTwo (m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ∧
      ((∃ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j) →
        (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡ (n : ℤ) [ZMOD (m : ℤ)]) ∧
      ((¬ ∃ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j) →
        (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡ 0 [ZMOD (m : ℤ)])

/-- Unfolding characterization of `HoldsCongruenceTwo`. -/
@[simp, grind =]
theorem holdsCongruenceTwo_iff (m : ℕ) :
    HoldsCongruenceTwo m ↔
      ∀ n : ℕ, 0 < n →
        Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ∧
          ((∃ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j) →
            (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡ (n : ℤ) [ZMOD (m : ℤ)]) ∧
          ((¬ ∃ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j) →
            (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡ 0 [ZMOD (m : ℤ)]) :=
  Iff.rfl

/-- The third congruence condition: for every $n \in \mathbb{Z}^+$, the alternating series
$\sum_{k=-\infty}^{\infty} (-1)^{P_3(-k)} \sigma_{\mathrm{odd}}(n - P_5(k))$ converges and is
congruent modulo $m$ to $(-1)^{P_3(-j)} n$ if $n = P_5(j)$ for some $j \in \mathbb{Z}$ and to $0$
otherwise. -/
def HoldsCongruenceThree (m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    Summable (fun k : ℤ ↦
      (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
        sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ∧
      (∀ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j →
        (∑' k : ℤ,
          (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
            sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡
          (Int.negOnePow (Nat.genPolygonal 3 (-j)) : ℤ) * (n : ℤ) [ZMOD (m : ℤ)]) ∧
      ((¬ ∃ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j) →
        (∑' k : ℤ,
          (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
            sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡ 0 [ZMOD (m : ℤ)])

/-- Unfolding characterization of `HoldsCongruenceThree`. -/
@[simp, grind =]
theorem holdsCongruenceThree_iff (m : ℕ) :
    HoldsCongruenceThree m ↔
      ∀ n : ℕ, 0 < n →
        Summable (fun k : ℤ ↦
          (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
            sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ∧
          (∀ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j →
            (∑' k : ℤ,
              (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
                sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡
              (Int.negOnePow (Nat.genPolygonal 3 (-j)) : ℤ) * (n : ℤ) [ZMOD (m : ℤ)]) ∧
          ((¬ ∃ j : ℤ, (n : ℤ) = Nat.genPolygonal 5 j) →
            (∑' k : ℤ,
              (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
                sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡ 0 [ZMOD (m : ℤ)]) :=
  Iff.rfl

/-- For $m \ge 3$ and $|k| > n + m$, we have $P_m(k) > n$. -/
theorem genPolygonal_gt_of_lt_neg_of_ge_three {m : ℕ} (hm : 3 ≤ m) (n : ℕ) {k : ℤ}
    (hk : k < -((n : ℤ) + (m : ℤ))) : (n : ℤ) < Nat.genPolygonal m k := by
  have h2 := Nat.two_mul_genPolygonal m k
  have hm3 : (0 : ℤ) ≤ (m : ℤ) - 3 := by omega
  have hfac : ((m : ℤ) - 2) * k ^ 2 - ((m : ℤ) - 4) * k =
      ((m : ℤ) - 3) * (k * (k - 1)) + k * (k + 1) := by ring
  have hk1 : 0 ≤ k * (k - 1) := by nlinarith
  have hmul : 0 ≤ ((m : ℤ) - 3) * (k * (k - 1)) := mul_nonneg hm3 hk1
  have hk2 : 2 * (n : ℤ) < k * (k + 1) := by nlinarith
  linarith

/-- For $m \ge 3$ and $k > n + m$, we have $P_m(k) > n$. -/
theorem genPolygonal_gt_of_gt_of_ge_three {m : ℕ} (hm : 3 ≤ m) (n : ℕ) {k : ℤ}
    (hk : (n : ℤ) + (m : ℤ) < k) : (n : ℤ) < Nat.genPolygonal m k := by
  have h2 := Nat.two_mul_genPolygonal m k
  have hm3 : (0 : ℤ) ≤ (m : ℤ) - 3 := by omega
  have hfac : ((m : ℤ) - 2) * k ^ 2 - ((m : ℤ) - 4) * k =
      ((m : ℤ) - 3) * (k * (k - 1)) + k * (k - 1) + 2 * k := by ring
  have hk1 : 0 ≤ k * (k - 1) := by nlinarith
  have hmul : 0 ≤ ((m : ℤ) - 3) * (k * (k - 1)) := mul_nonneg hm3 hk1
  linarith

private lemma sigOdd_sub_genPolygonal_eq_zero_of_notMem_Icc {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    {k : ℤ} (hk : k ∉ Finset.Icc (-((n : ℤ) + (m : ℤ))) ((n : ℤ) + (m : ℤ))) :
    sigOdd ((n : ℤ) - Nat.genPolygonal m k) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hgt : (n : ℤ) < Nat.genPolygonal m k := by
    rcases hk with hlt | hgt
    · exact genPolygonal_gt_of_lt_neg_of_ge_three hm n hlt
    · exact genPolygonal_gt_of_gt_of_ge_three hm n hgt
  exact sigOdd_of_nonpos (by omega)

/-- For $m \ge 3$, the series $\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_m(k))$ has
finite support and is therefore summable. -/
theorem summable_sigOdd_sub_genPolygonal {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal m k)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-((n : ℤ) + (m : ℤ))) ((n : ℤ) + (m : ℤ))) ?_
  intro k hk
  exact sigOdd_sub_genPolygonal_eq_zero_of_notMem_Icc hm n hk

/-- For $m \ge 3$, the bilateral sum $\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_m(k))$
reduces to the finite sum over $|k| \le n + m$. -/
theorem tsum_sigOdd_sub_genPolygonal_eq_sum {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + (m : ℤ))) ((n : ℤ) + (m : ℤ)),
        sigOdd ((n : ℤ) - Nat.genPolygonal m k) := by
  refine tsum_eq_sum ?_
  intro k hk
  exact sigOdd_sub_genPolygonal_eq_zero_of_notMem_Icc hm n hk

/-- The alternating series
$\sum_{k=-\infty}^{\infty} (-1)^{P_3(-k)} \sigma_{\mathrm{odd}}(n - P_5(k))$ has finite support and
is therefore summable. -/
theorem summable_signed_sigOdd_sub_genPolygonal_five (n : ℕ) :
    Summable (fun k : ℤ ↦
      (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
        sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-((n : ℤ) + 5)) ((n : ℤ) + 5)) ?_
  intro k hk
  have h5 : (3 : ℕ) ≤ 5 := by decide
  have hm5 : ((5 : ℕ) : ℤ) = 5 := rfl
  rw [← hm5] at hk
  rw [sigOdd_sub_genPolygonal_eq_zero_of_notMem_Icc h5 n hk, mul_zero]

/-- The bilateral alternating sum reduces to the finite sum over $|k| \le n + 5$. -/
theorem tsum_signed_sigOdd_sub_genPolygonal_five_eq_sum (n : ℕ) :
    (∑' k : ℤ,
      (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
        sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 5)) ((n : ℤ) + 5),
        (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
          sigOdd ((n : ℤ) - Nat.genPolygonal 5 k) := by
  refine tsum_eq_sum ?_
  intro k hk
  have h5 : (3 : ℕ) ≤ 5 := by decide
  have hm5 : ((5 : ℕ) : ℤ) = 5 := rfl
  rw [← hm5] at hk
  rw [sigOdd_sub_genPolygonal_eq_zero_of_notMem_Icc h5 n hk, mul_zero]

/-- For $m = 1$ and $n \ge 1$, the series
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_1(k))$ diverges. -/
theorem not_summable_sigOdd_sub_genPolygonal_one {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal 1 k)) := by
  intro hsum
  have hfin : {k : ℤ | sigOdd ((n : ℤ) - Nat.genPolygonal 1 k) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp
      (hsum.tendsto_cofinite_zero ((isOpen_discrete ({0} : Set ℤ)).mem_nhds (Set.mem_singleton 0)))
  have hsub : Set.Ici (5 : ℤ) ⊆ {k : ℤ | sigOdd ((n : ℤ) - Nat.genPolygonal 1 k) ≠ 0} := by
    intro k hk
    simp only [Set.mem_Ici] at hk
    have h2p := Nat.two_mul_genPolygonal 1 k
    push_cast at h2p
    have hpneg : Nat.genPolygonal 1 k < 0 := by nlinarith
    have hpos : 0 < sigOdd ((n : ℤ) - Nat.genPolygonal 1 k) :=
      sigOdd_pos_iff.mpr (by omega)
    exact hpos.ne'
  exact Set.Ici_infinite (5 : ℤ) (hfin.subset hsub)

/-- For $m = 2$ and $n \ge 1$, the series
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_2(k))$ diverges. -/
theorem not_summable_sigOdd_sub_genPolygonal_two {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal 2 k)) := by
  intro hsum
  have hfin : {k : ℤ | sigOdd ((n : ℤ) - Nat.genPolygonal 2 k) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp
      (hsum.tendsto_cofinite_zero ((isOpen_discrete ({0} : Set ℤ)).mem_nhds (Set.mem_singleton 0)))
  have hsub : Set.Iic (0 : ℤ) ⊆ {k : ℤ | sigOdd ((n : ℤ) - Nat.genPolygonal 2 k) ≠ 0} := by
    intro k hk
    simp only [Set.mem_Iic] at hk
    have h2p := Nat.two_mul_genPolygonal 2 k
    push_cast at h2p
    have hpos : 0 < sigOdd ((n : ℤ) - Nat.genPolygonal 2 k) :=
      sigOdd_pos_iff.mpr (by omega)
    exact hpos.ne'
  exact Set.Iic_infinite (0 : ℤ) (hfin.subset hsub)

/-- `HoldsCongruenceOne 1` fails because the defining series diverges. -/
theorem not_holdsCongruenceOne_one : ¬ HoldsCongruenceOne 1 := by
  intro h
  exact not_summable_sigOdd_sub_genPolygonal_one Nat.one_pos (h 1 Nat.one_pos).1

/-- `HoldsCongruenceOne 2` fails because the defining series diverges. -/
theorem not_holdsCongruenceOne_two : ¬ HoldsCongruenceOne 2 := by
  intro h
  exact not_summable_sigOdd_sub_genPolygonal_two Nat.one_pos (h 1 Nat.one_pos).1

end Papers.arxiv_2107_07637
