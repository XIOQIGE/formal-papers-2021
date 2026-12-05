module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie de Koninck, Nicolas Doyon, and
   William Verreault, "Repetitions of multinomial coefficients and a generalization of Singmaster's
   conjecture", arXiv:2107.09107 (v1), https://arxiv.org/abs/2107.09107 (Integers 21 (2021), A34).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_09107.Defs
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Asymptotic Upper Bound for Multinomial Multiplicities

This module formalizes the improved asymptotic upper bound
$$N_k(a) = O\!\left(\left(\frac{\log a}{\log\log a}\right)^{k - 1}\right)
  \qquad (a \to \infty,\ k \ge 2)$$
from de Koninck, Doyon, and Verreault, *Repetitions of multinomial coefficients and a
generalization of Singmaster's conjecture* (`arXiv:2107.09107v1`), proved unconditionally under
standard Lean axioms.

## Main declarations

- `exists_prime_short_interval_three_fifths`: unconditional existence of a prime in
  $(x, x + x^{3/5}]$ for all sufficiently large real $x$.
- `sortedMultinomialFinset`, `sortedMultinomialFinset_def`,
  `mem_sortedMultinomialFinset_of_one_lt`, `card_multinomialFinset_le_factorial_mul_sorted`:
  reduction from arbitrary $k$-tuples to nondecreasing $k$-tuples up to a factor of $k!$.
- `largeSumSortedFinset`, `smallSumSortedFinset`, `largeSumSortedFinset_def`,
  `smallSumSortedFinset_def`, `card_sortedMultinomialFinset_eq_add`: partition of monotone
  solutions at the threshold $\sum_i m_i = (\log a)^{7/6}$.
- `card_largeSumSortedFinset_eventually_le`: bound
  $\#A = O((\log a / \log\log a)^{k - 1})$ via the ratio lower bound
  $(m / m_j)^{m_j} \le \binom{m}{m_0, \ldots, m_{k-1}}$ and unique coordinate recovery.
- `multinomial_le_sum_pow_sub_last`, `card_smallSumSortedFinset_eventually_le`: bound
  $\#B = O((\log a / \log\log a)^{k - 1})$ via prime gaps in short intervals and prime
  divisibility of $a$.
- `isBigO_multinomialMultiplicity_log_div_log_log_pow`: the main asymptotic upper bound
  $N_k(a) = O((\log a / \log\log a)^{k - 1})$ for every $k \ge 2$.
-/

@[expose] public section

open Nat
open scoped BigOperators

namespace Papers.arxiv_2107_09107

/-! ### 1. Unconditional short-interval prime existence -/

/-- Unconditional short-interval prime existence: there exists $X_0 \ge 2$ such that for every
real $x \ge X_0$, the interval $(x, x + x^{3/5}]$ contains at least one prime. -/
theorem exists_prime_short_interval_three_fifths :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (3 / 5 : ℝ) :=
  Nat.exists_prime_gt_and_le_add_rpow (by norm_num) (by norm_num)

/-! ### 2. Monotone tuples and partition at $(\log a)^{7/6}$ -/

/-- The finset of monotone $k$-tuples $m : \mathrm{Fin}\, k \to \mathbb{N}$ whose multinomial
coefficient equals $a$. -/
def sortedMultinomialFinset (k a : ℕ) : Finset (Fin k → ℕ) :=
  (multinomialFinset k a).filter Monotone

/-- Unfolding identity for `sortedMultinomialFinset`. -/
theorem sortedMultinomialFinset_def (k a : ℕ) :
    sortedMultinomialFinset k a = (multinomialFinset k a).filter Monotone :=
  rfl

/-- Membership characterization for `sortedMultinomialFinset` when $1 < a$. -/
@[simp, grind =]
theorem mem_sortedMultinomialFinset_of_one_lt {k a : ℕ} (ha : 1 < a) {m : Fin k → ℕ} :
    m ∈ sortedMultinomialFinset k a ↔ Nat.multinomial Finset.univ m = a ∧ Monotone m := by
  simp [sortedMultinomialFinset, mem_multinomialFinset_of_one_lt ha]

/-- Every $k$-tuple with multinomial coefficient $a$ is obtained by permuting a monotone tuple in
`sortedMultinomialFinset k a`, yielding at most $k! \cdot \#\mathrm{sortedMultinomialFinset}(k, a)$
solutions. -/
theorem card_multinomialFinset_le_factorial_mul_sorted (k a : ℕ) :
    (multinomialFinset k a).card ≤ k.factorial * (sortedMultinomialFinset k a).card := by
  let S := sortedMultinomialFinset k a ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))
  have hsub : multinomialFinset k a ⊆ S.image (fun p ↦ p.1 ∘ p.2) := by
    intro m hm
    let σ := Tuple.sort m
    refine Finset.mem_image.mpr
      ⟨(m ∘ σ, σ.symm), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · rw [sortedMultinomialFinset_def, Finset.mem_filter]
      refine ⟨?_, Tuple.monotone_sort m⟩
      rw [multinomialFinset_def, Finset.mem_filter, Fintype.mem_piFinset] at hm ⊢
      exact ⟨fun i ↦ hm.1 (σ i), (multinomial_comp_equiv σ m).trans hm.2⟩
    · ext i
      simp
  calc
    (multinomialFinset k a).card ≤ (S.image (fun p ↦ p.1 ∘ p.2)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (sortedMultinomialFinset k a).card * Fintype.card (Equiv.Perm (Fin k)) := by
      simp [S, Finset.card_product]
    _ = k.factorial * (sortedMultinomialFinset k a).card := by
      rw [Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- Monotone $k$-tuples with multinomial coefficient $a$ and coordinate sum strictly greater than
$(\log a)^{7/6}$. -/
noncomputable def largeSumSortedFinset (k a : ℕ) : Finset (Fin k → ℕ) :=
  (sortedMultinomialFinset k a).filter
    (fun m ↦ (Real.log (a : ℝ)) ^ (7 / 6 : ℝ) < ((∑ i, m i : ℕ) : ℝ))

/-- Unfolding identity for `largeSumSortedFinset`. -/
theorem largeSumSortedFinset_def (k a : ℕ) :
    largeSumSortedFinset k a =
      (sortedMultinomialFinset k a).filter
        (fun m ↦ (Real.log (a : ℝ)) ^ (7 / 6 : ℝ) < ((∑ i, m i : ℕ) : ℝ)) :=
  rfl

/-- Monotone $k$-tuples with multinomial coefficient $a$ and coordinate sum at most
$(\log a)^{7/6}$. -/
noncomputable def smallSumSortedFinset (k a : ℕ) : Finset (Fin k → ℕ) :=
  (sortedMultinomialFinset k a).filter
    (fun m ↦ ((∑ i, m i : ℕ) : ℝ) ≤ (Real.log (a : ℝ)) ^ (7 / 6 : ℝ))

/-- Unfolding identity for `smallSumSortedFinset`. -/
theorem smallSumSortedFinset_def (k a : ℕ) :
    smallSumSortedFinset k a =
      (sortedMultinomialFinset k a).filter
        (fun m ↦ ((∑ i, m i : ℕ) : ℝ) ≤ (Real.log (a : ℝ)) ^ (7 / 6 : ℝ)) :=
  rfl

/-- Partition identity splitting `sortedMultinomialFinset k a` into `largeSumSortedFinset k a` and
`smallSumSortedFinset k a`. -/
theorem card_sortedMultinomialFinset_eq_add (k a : ℕ) :
    (sortedMultinomialFinset k a).card =
      (largeSumSortedFinset k a).card + (smallSumSortedFinset k a).card := by
  have hdisj : Disjoint (largeSumSortedFinset k a) (smallSumSortedFinset k a) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
  have hunion :
      largeSumSortedFinset k a ∪ smallSumSortedFinset k a = sortedMultinomialFinset k a := by
    ext m
    simp only [largeSumSortedFinset, smallSumSortedFinset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      rcases lt_or_ge ((Real.log (a : ℝ)) ^ (7 / 6 : ℝ)) ((∑ i, m i : ℕ) : ℝ) with hlt | hle
      · exact Or.inl ⟨hm, hlt⟩
      · exact Or.inr ⟨hm, hle⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-! ### 3. Asymptotic bound for large coordinate sums -/

private lemma nat_log_two_cast_le_div {a : ℕ} (ha : 2 ≤ a) :
    (Nat.log 2 a : ℝ) ≤ Real.log (a : ℝ) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow2 : ((2 ^ Nat.log 2 a : ℕ) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  have hlog_nat : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
    simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity) hpow2
  exact (le_div_iff₀ hlog2_pos).mpr hlog_nat

private lemma one_le_self_div_log_of_hundred_le {L : ℝ} (hL : 100 ≤ L) :
    1 ≤ L / Real.log L := by
  have hL_pos : 0 < L := by linarith
  have hL_gt_one : 1 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt_one
  rw [one_le_div hlogL_pos]
  have hsqrt : Real.log (L ^ (1 / 2 : ℝ)) ≤ L ^ (1 / 2 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ))]
  rw [Real.log_rpow hL_pos] at hsqrt
  have htwo_le : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
    calc
      (2 : ℝ) ≤ (100 : ℝ) ^ (1 / 2 : ℝ) := by
        have h100 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h100, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  calc
    Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith
    _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right htwo_le (Real.rpow_nonneg hL_pos.le _)
    _ = L := by
      rw [← Real.rpow_add hL_pos]
      norm_num

private lemma largeSum_coord_le {k a : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a)
    (hL_ge : Real.exp 1 ≤ Real.log (a : ℝ))
    (hL_pow : 1 ≤ Real.log 2 * (Real.log (a : ℝ)) ^ (1 / 12 : ℝ))
    {m : Fin k → ℕ} (hm : m ∈ largeSumSortedFinset k a) (i : Fin (k - 1)) :
    (m ⟨i.1, by omega⟩ : ℝ) ≤
      12 * (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) := by
  set L := Real.log (a : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
  have hlogL_ge : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL_ge
  have hlogL_pos : 0 < Real.log L := lt_of_lt_of_le zero_lt_one hlogL_ge
  let idx : Fin k := ⟨i.1, by omega⟩
  rcases Nat.eq_zero_or_pos (m idx) with hzero | hpos
  · rw [hzero, Nat.cast_zero]
    positivity
  · rw [largeSumSortedFinset_def, Finset.mem_filter,
      mem_sortedMultinomialFinset_of_one_lt (by omega : 1 < a)] at hm
    rcases hm with ⟨⟨hm_eq, hm_mono⟩, hsum_gt⟩
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    have hidx_ne : idx ≠ lastIdx := by
      intro h
      have := congrArg Fin.val h
      dsimp [idx, lastIdx] at this
      omega
    have hidx_le_last : m idx ≤ m lastIdx := hm_mono (Fin.mk_le_mk.mpr (by omega))
    have hidx_log2 : m idx ≤ Nat.log 2 a :=
      le_log_two_of_le_other_of_multinomial_le (by omega) hidx_ne hidx_le_last hm_eq.le
    have hx_pos : (0 : ℝ) < (m idx : ℝ) := by positivity
    have hx_le : (m idx : ℝ) ≤ L / Real.log 2 :=
      (Nat.cast_le.mpr hidx_log2).trans (nat_log_two_cast_le_div ha)
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    set S : ℝ := ((∑ l, m l : ℕ) : ℝ)
    have hS_pos : 0 < S := lt_trans (Real.rpow_pos_of_pos hL_pos _) hsum_gt
    have hpow_le : (S / (m idx : ℝ)) ^ m idx ≤ (a : ℝ) := by
      simpa [hm_eq, S] using div_pow_le_multinomial m idx hpos
    have hlog_pow : (m idx : ℝ) * Real.log (S / (m idx : ℝ)) ≤ L := by
      have h := Real.log_le_log (by positivity) hpow_le
      simpa [Real.log_pow, L] using h
    have hL_split : L ^ (7 / 6 : ℝ) = L * L ^ (1 / 6 : ℝ) := by
      conv_lhs => rw [show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
    have hL_sixth : L ^ (1 / 6 : ℝ) = L ^ (1 / 12 : ℝ) * L ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hratio_ge : L ^ (1 / 12 : ℝ) ≤ S / (m idx : ℝ) := by
      have h1 : L ^ (7 / 6 : ℝ) / (L / Real.log 2) ≤ S / (m idx : ℝ) :=
        div_le_div₀ hS_pos.le hsum_gt.le hx_pos hx_le
      have h2 : L ^ (7 / 6 : ℝ) / (L / Real.log 2) =
          (Real.log 2 * L ^ (1 / 12 : ℝ)) * L ^ (1 / 12 : ℝ) := by
        rw [hL_split, hL_sixth]
        field_simp [hL_pos.ne', hlog2_pos.ne']
      have h3 : 1 * L ^ (1 / 12 : ℝ) ≤ (Real.log 2 * L ^ (1 / 12 : ℝ)) * L ^ (1 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_right hL_pow (Real.rpow_nonneg hL_pos.le _)
      linarith
    have hlog_ratio : (1 / 12 : ℝ) * Real.log L ≤ Real.log (S / (m idx : ℝ)) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hL_pos _) hratio_ge
      simpa [Real.log_rpow hL_pos] using h
    have hmul_le : (m idx : ℝ) * ((1 / 12 : ℝ) * Real.log L) ≤ L :=
      (mul_le_mul_of_nonneg_left hlog_ratio hx_pos.le).trans hlog_pow
    have hdiv_le : (m idx : ℝ) ≤ L / ((1 / 12 : ℝ) * Real.log L) :=
      (le_div_iff₀ (by positivity)).mpr hmul_le
    linarith [show L / ((1 / 12 : ℝ) * Real.log L) = 12 * (L / Real.log L) by ring]

/-- For every fixed $k \ge 2$, the number of monotone $k$-tuples with multinomial coefficient $a$
and coordinate sum exceeding $(\log a)^{7/6}$ is $O((\log a / \log\log a)^{k - 1})$. -/
theorem card_largeSumSortedFinset_eventually_le {k : ℕ} (hk : 2 ≤ k) :
    (fun a : ℕ ↦ ((largeSumSortedFinset k a).card : ℝ)) =O[Filter.atTop]
      (fun a : ℕ ↦ (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) ^ (k - 1)) := by
  refine Asymptotics.IsBigO.of_bound ((13 : ℝ) ^ (k - 1)) ?_
  have htend_log : Filter.Tendsto (fun a : ℕ ↦ Real.log (a : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_rpow : Filter.Tendsto (fun a : ℕ ↦ (Real.log (a : ℝ)) ^ (1 / 12 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp htend_log
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
    htend_log.eventually_ge_atTop (max (Real.exp 1) 100),
    htend_rpow.eventually_ge_atTop (1 / Real.log 2)] with a ha hL_max hL_pow
  have hL_ge : Real.exp 1 ≤ Real.log (a : ℝ) := (le_max_left _ _).trans hL_max
  have hL_hundred : 100 ≤ Real.log (a : ℝ) := (le_max_right _ _).trans hL_max
  set L := Real.log (a : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge
  have hlogL_pos : 0 < Real.log L := by
    have : 1 ≤ Real.log L := by simpa using Real.log_le_log (Real.exp_pos 1) hL_ge
    linarith
  have hdiv_ge : 1 ≤ L / Real.log L := one_le_self_div_log_of_hundred_le hL_hundred
  have hdiv_nn : 0 ≤ L / Real.log L := div_nonneg hL_pos.le hlogL_pos.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hdiv_nn _)]
  have hL_pow' : 1 ≤ Real.log 2 * L ^ (1 / 12 : ℝ) :=
    (div_le_iff₀' hlog2_pos).mp hL_pow
  let B := ⌊12 * (L / Real.log L)⌋₊
  let T : Finset (Fin (k - 1) → ℕ) := Fintype.piFinset fun _ ↦ Finset.Iic B
  have hcard_le : (largeSumSortedFinset k a).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun m (i : Fin (k - 1)) ↦ m ⟨i.1, by omega⟩)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hm
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Iic]
      exact Nat.le_floor (largeSum_coord_le hk ha hL_ge hL_pow' hm i)
    · rw [Finset.mem_coe, largeSumSortedFinset_def, Finset.mem_filter,
        mem_sortedMultinomialFinset_of_one_lt (by omega : 1 < a)] at hm₁ hm₂
      let lastIdx : Fin k := ⟨k - 1, by omega⟩
      have hoff : ∀ j : Fin k, j ≠ lastIdx → m₁ j = m₂ j := by
        intro j hj
        have hjlt : j.1 < k - 1 := by
          have : j.1 ≠ k - 1 := fun h ↦ hj (Fin.ext h)
          omega
        exact congrFun heq ⟨j.1, hjlt⟩
      have hupd : Function.update m₁ lastIdx (m₂ lastIdx) = m₂ := by
        ext j
        by_cases hj : j = lastIdx
        · subst hj; simp
        · simp [Function.update_of_ne hj, hoff j hj]
      have h1 : m₁ lastIdx ∈
          {t : ℕ | Nat.multinomial Finset.univ (Function.update m₁ lastIdx t) = a} := by
        simpa [Function.update_eq_self] using hm₁.1.1
      have h2 : m₂ lastIdx ∈
          {t : ℕ | Nat.multinomial Finset.univ (Function.update m₁ lastIdx t) = a} := by
        simpa [hupd] using hm₂.1.1
      rw [← hupd, ← subsingleton_multinomial_update_eq (by omega : 1 < a) m₁ lastIdx h1 h2,
        Function.update_eq_self]
  have hTcard : T.card = (B + 1) ^ (k - 1) := by
    simp [T, Fintype.card_piFinset]
  have hB_le : (B : ℝ) + 1 ≤ 13 * (L / Real.log L) := by
    have hfl : (B : ℝ) ≤ 12 * (L / Real.log L) := Nat.floor_le (by positivity)
    linarith
  have hpow_le : ((B : ℝ) + 1) ^ (k - 1) ≤ (13 : ℝ) ^ (k - 1) * (L / Real.log L) ^ (k - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hB_le (k - 1)
  have hcast : ((largeSumSortedFinset k a).card : ℝ) ≤ ((B : ℝ) + 1) ^ (k - 1) := by
    exact_mod_cast hcard_le.trans_eq hTcard
  exact hcast.trans hpow_le

/-! ### 4. Asymptotic bound for small coordinate sums -/

private lemma choose_mul_factorial_le_pow (n r : ℕ) :
    n.choose r * r.factorial ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : n.choose (r + 1) * (r + 1).factorial =
        (n - r) * (n.choose r * r.factorial) := by
      calc
        n.choose (r + 1) * (r + 1).factorial
            = (n.choose (r + 1) * (r + 1)) * r.factorial := by
              rw [Nat.factorial_succ]; ring
        _ = (n.choose r * (n - r)) * r.factorial := by rw [Nat.choose_succ_right_eq]
        _ = (n - r) * (n.choose r * r.factorial) := by ring
    rw [hstep, _root_.pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n r) ih

/-- Upper bound $\binom{\sum_i m_i}{m_0, \ldots, m_{k-1}} \le (\sum_i m_i)^{\sum_i m_i - m_{k-1}}$
for every non-empty tuple $m : \mathrm{Fin}\, k \to \mathbb{N}$ ($k \ge 1$). -/
theorem multinomial_le_sum_pow_sub_last {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) :
    Nat.multinomial Finset.univ m ≤ (∑ i, m i) ^ ((∑ i, m i) - m ⟨k - 1, by omega⟩) := by
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  set s := ∑ i, m i
  have hlast_le : m lastIdx ≤ s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
  have hdvd : (m lastIdx).factorial ∣ ∏ i, (m i).factorial :=
    Finset.dvd_prod_of_mem (fun i ↦ (m i).factorial) (Finset.mem_univ lastIdx)
  have hfac := Nat.choose_mul_factorial_mul_factorial hlast_le
  have hmul_le : (m lastIdx).factorial * Nat.multinomial Finset.univ m ≤
      (m lastIdx).factorial * (s.choose (s - m lastIdx) * (s - m lastIdx).factorial) := by
    calc
      (m lastIdx).factorial * Nat.multinomial Finset.univ m
          ≤ (∏ i, (m i).factorial) * Nat.multinomial Finset.univ m :=
        Nat.mul_le_mul_right _ (Nat.le_of_dvd (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) hdvd)
      _ = s.factorial := Nat.multinomial_spec Finset.univ m
      _ = s.choose (m lastIdx) * (m lastIdx).factorial * (s - m lastIdx).factorial := hfac.symm
      _ = (m lastIdx).factorial * (s.choose (s - m lastIdx) * (s - m lastIdx).factorial) := by
        rw [Nat.choose_symm hlast_le]; ring
  exact (Nat.le_of_mul_le_mul_left hmul_le (Nat.factorial_pos _)).trans
    (choose_mul_factorial_le_pow s (s - m lastIdx))

private lemma smallSum_gap_bound {L Mlast Msum S : ℝ} (hL : (36 : ℝ) ^ 5 ≤ L)
    (hMlast_nn : 0 ≤ Mlast) (hMlast_le : Mlast ≤ Msum) (hMsum_le : Msum ≤ L ^ (7 / 6 : ℝ))
    (hS_eq : Msum = Mlast + S) (hL_le : L ≤ S * Real.log Msum) :
    (Mlast + 1) + (Mlast + 1) ^ (3 / 5 : ℝ) < Msum := by
  have hL_ge_one : 1 ≤ L := by linarith [show (1 : ℝ) ≤ 36 ^ 5 by norm_num]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hL_rpow_ge_one : 1 ≤ L ^ (7 / 6 : ℝ) := Real.one_le_rpow hL_ge_one (by norm_num)
  have hMsum_pos : 0 < Msum := by
    by_contra h
    push Not at h
    have hMsum_zero : Msum = 0 := le_antisymm h (le_trans hMlast_nn hMlast_le)
    rw [hMsum_zero, Real.log_zero, mul_zero] at hL_le
    linarith
  have hlogMsum_le : Real.log Msum ≤ (7 / 6 : ℝ) * Real.log L := by
    have h := Real.log_le_log hMsum_pos hMsum_le
    simpa [Real.log_rpow hL_pos] using h
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith [show (1 : ℝ) < 36 ^ 5 by norm_num])
  have hS_nn : 0 ≤ S := by linarith
  have hL_le' : L ≤ S * ((7 / 6 : ℝ) * Real.log L) :=
    hL_le.trans (mul_le_mul_of_nonneg_left hlogMsum_le hS_nn)
  have hS_ge_div : (6 / 7 : ℝ) * (L / Real.log L) ≤ S := by
    have hdiv : L / ((7 / 6 : ℝ) * Real.log L) ≤ S := (div_le_iff₀ (by positivity)).mpr hL_le'
    linarith [show L / ((7 / 6 : ℝ) * Real.log L) = (6 / 7 : ℝ) * (L / Real.log L) by ring]
  have hlogL_bound : Real.log L ≤ 10 * L ^ (1 / 10 : ℝ) := by
    have h1 : Real.log (L ^ (1 / 10 : ℝ)) ≤ L ^ (1 / 10 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 10 : ℝ))]
    rw [Real.log_rpow hL_pos] at h1
    linarith
  have hdiv_ge : (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) ≤ L / Real.log L := by
    rw [le_div_iff₀ hlogL_pos]
    calc
      (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) * Real.log L
          ≤ (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) * (10 * L ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogL_bound (by positivity)
      _ = L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by ring
      _ = L := by
        rw [← Real.rpow_add hL_pos]
        norm_num
  have hL_two_tenths : (36 : ℝ) ≤ L ^ (2 / 10 : ℝ) := by
    calc
      (36 : ℝ) = ((36 : ℝ) ^ 5) ^ (2 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ L ^ (2 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have hdiv_ge' : (36 / 10 : ℝ) * L ^ (7 / 10 : ℝ) ≤ L / Real.log L := by
    calc
      (36 / 10 : ℝ) * L ^ (7 / 10 : ℝ)
          = (1 / 10 : ℝ) * (36 * L ^ (7 / 10 : ℝ)) := by ring
      _ ≤ (1 / 10 : ℝ) * (L ^ (2 / 10 : ℝ) * L ^ (7 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hL_two_tenths (Real.rpow_nonneg hL_pos.le _)) (by norm_num)
      _ = (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hL_pos]
        norm_num
      _ ≤ L / Real.log L := hdiv_ge
  have hMlast1_le : Mlast + 1 ≤ 2 * L ^ (7 / 6 : ℝ) := by linarith
  have hMlast_rpow : (Mlast + 1) ^ (3 / 5 : ℝ) ≤ 2 * L ^ (7 / 10 : ℝ) := by
    calc
      (Mlast + 1) ^ (3 / 5 : ℝ) ≤ (2 * L ^ (7 / 6 : ℝ)) ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hMlast1_le (by norm_num)
      _ = (2 : ℝ) ^ (3 / 5 : ℝ) * (L ^ (7 / 6 : ℝ)) ^ (3 / 5 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _)
      _ = (2 : ℝ) ^ (3 / 5 : ℝ) * L ^ (7 / 10 : ℝ) := by
        rw [← Real.rpow_mul hL_pos.le]
        norm_num
      _ ≤ 2 * L ^ (7 / 10 : ℝ) := by
        have h2 : (2 : ℝ) ^ (3 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL_pos.le _)
  have hL_seven_tenths_ge_one : 1 ≤ L ^ (7 / 10 : ℝ) :=
    Real.one_le_rpow hL_ge_one (by norm_num)
  linarith

private lemma choose_le_choose_succ_of_two_mul_le {s k : ℕ} (hk : 2 * k + 1 ≤ s) :
    s.choose k ≤ s.choose (k + 1) := by
  have hmul : s.choose k * (k + 1) ≤ s.choose (k + 1) * (k + 1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

private lemma choose_lt_choose_succ_of_two_mul_lt {s k : ℕ} (hk : 2 * k + 1 < s) :
    s.choose k < s.choose (k + 1) := by
  have hpos : 0 < s.choose k := Nat.choose_pos (by omega)
  have hmul : s.choose k * (k + 1) < s.choose (k + 1) * (k + 1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_lt_choose_of_two_mul_le {s x y : ℕ} (hxy : x < y) (hy : 2 * y ≤ s) :
    s.choose x < s.choose y := by
  have hstep1 : s.choose x < s.choose (x + 1) :=
    choose_lt_choose_succ_of_two_mul_lt (by omega)
  have hstep2 : ∀ d : ℕ, 2 * (x + 1 + d) ≤ s → s.choose (x + 1) ≤ s.choose (x + 1 + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 : s.choose (x + 1 + d) ≤ s.choose (x + 1 + d + 1) :=
        choose_le_choose_succ_of_two_mul_le (by omega)
      simpa [Nat.add_assoc] using h1.trans h2
  have hle := hstep2 (y - (x + 1)) (by omega)
  rw [show x + 1 + (y - (x + 1)) = y by omega] at hle
  exact lt_of_lt_of_le hstep1 hle

private lemma choose_eq_imp_eq_of_two_mul_le {s x y : ℕ} (hx : 2 * x ≤ s) (hy : 2 * y ≤ s)
    (hch : s.choose x = s.choose y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hch (Nat.ne_of_lt (choose_lt_choose_of_two_mul_le hlt hy))
  · rfl
  · exact absurd hch.symm (Nat.ne_of_lt (choose_lt_choose_of_two_mul_le hgt hx))

private lemma smallSum_card_le_of_prime_le_sum {k a P Msum : ℕ} (hk : 2 ≤ k) (ha : 1 < a)
    (hsum_mem : ∀ m ∈ smallSumSortedFinset k a, ∑ i, m i ∈ Finset.Icc P Msum) :
    (smallSumSortedFinset k a).card ≤
      (Finset.Icc P Msum).card * (Nat.log 2 a + 1) ^ (k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp only [Nat.sub_self, pow_zero, mul_one]
    refine Finset.card_le_card_of_injOn (fun m ↦ ∑ i, m i)
      (fun m hm ↦ Finset.mem_coe.mpr (hsum_mem m (Finset.mem_coe.mp hm)))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    rw [Finset.mem_coe, smallSumSortedFinset_def, Finset.mem_filter,
      mem_sortedMultinomialFinset_of_one_lt ha] at hm₁ hm₂
    set s := ∑ i, m₁ i
    have hs1 : m₁ 0 + m₁ 1 = s := by dsimp [s]; rw [Fin.sum_univ_two]
    have hs2 : m₂ 0 + m₂ 1 = s := by
      have hsum2 : ∑ i, m₂ i = s := heq.symm
      rw [Fin.sum_univ_two] at hsum2
      exact hsum2
    have hch1 : s.choose (m₁ 0) = a := by
      have hspec := multinomial_univ_mul_prod_factorial m₁
      rw [hm₁.1.1, Fin.prod_univ_two] at hspec
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m₁ 0 ≤ s)
      rw [show s - m₁ 0 = m₁ 1 by omega, mul_assoc] at hfac
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (hfac.trans hspec.symm)
    have hch2 : s.choose (m₂ 0) = a := by
      have hspec := multinomial_univ_mul_prod_factorial m₂
      have hsum2 : ∑ i, m₂ i = s := heq.symm
      rw [hm₂.1.1, Fin.prod_univ_two, hsum2] at hspec
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m₂ 0 ≤ s)
      rw [show s - m₂ 0 = m₂ 1 by omega, mul_assoc] at hfac
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (hfac.trans hspec.symm)
    have hm1_le : m₁ 0 ≤ m₁ 1 := hm₁.1.2 (by decide)
    have hm2_le : m₂ 0 ≤ m₂ 1 := hm₂.1.2 (by decide)
    have h0 : m₁ 0 = m₂ 0 :=
      choose_eq_imp_eq_of_two_mul_le (by omega) (by omega) (hch1.trans hch2.symm)
    ext i
    fin_cases i
    · exact h0
    · change m₁ 1 = m₂ 1
      omega
  · let T := (Finset.Icc P Msum) ×ˢ
      (Fintype.piFinset fun _ : Fin (k - 2) ↦ Finset.Iic (Nat.log 2 a))
    have hTcard : T.card = (Finset.Icc P Msum).card * (Nat.log 2 a + 1) ^ (k - 2) := by
      simp [T, Finset.card_product, Fintype.card_piFinset]
    rw [← hTcard]
    refine Finset.card_le_card_of_injOn
      (fun m ↦ (∑ i, m i, fun i : Fin (k - 2) ↦ m ⟨i.1, by omega⟩))
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hm
      rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨hsum_mem m hm, fun i ↦ Finset.mem_Iic.mpr ?_⟩
      rw [smallSumSortedFinset_def, Finset.mem_filter,
        mem_sortedMultinomialFinset_of_one_lt ha] at hm
      let idx : Fin k := ⟨i.1, by omega⟩
      let lastIdx : Fin k := ⟨k - 1, by omega⟩
      have hne : idx ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp [idx, lastIdx] at this; omega
      exact @le_log_two_of_le_other_of_multinomial_le k a m idx lastIdx (by omega) hne
        (hm.1.2 (Fin.mk_le_mk.mpr (by omega))) hm.1.1.le
    · rw [Finset.mem_coe, smallSumSortedFinset_def, Finset.mem_filter,
        mem_sortedMultinomialFinset_of_one_lt ha] at hm₁ hm₂
      have hsum_eq : ∑ i, m₁ i = ∑ i, m₂ i := (Prod.mk.inj heq).1
      have hpref_eq : ∀ i : Fin (k - 2), m₁ ⟨i.1, by omega⟩ = m₂ ⟨i.1, by omega⟩ :=
        congrFun (Prod.mk.inj heq).2
      let j₁ : Fin k := ⟨k - 2, by omega⟩
      let j₂ : Fin k := ⟨k - 1, by omega⟩
      have hj12 : j₁ ≠ j₂ := by
        intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
      let R : Finset (Fin k) := Finset.univ \ {j₁, j₂}
      have hR_eq : ∀ j ∈ R, m₁ j = m₂ j := by
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hjlt : j.1 < k - 2 := by
          have hne1 : j.1 ≠ k - 2 := fun h ↦ hj.2.1 (Fin.ext h)
          have hne2 : j.1 ≠ k - 1 := fun h ↦ hj.2.2 (Fin.ext h)
          omega
        exact hpref_eq ⟨j.1, hjlt⟩
      have hsplit_sum : ∀ m : Fin k → ℕ, ∑ i, m i = (m j₁ + m j₂) + ∑ j ∈ R, m j := by
        intro m
        rw [← Finset.sum_sdiff (Finset.subset_univ ({j₁, j₂} : Finset (Fin k))),
          Finset.sum_pair hj12, add_comm]
      have hR_sum : ∑ j ∈ R, m₁ j = ∑ j ∈ R, m₂ j := Finset.sum_congr rfl hR_eq
      have hpair_sum : m₁ j₁ + m₁ j₂ = m₂ j₁ + m₂ j₂ := by
        linarith [hsplit_sum m₁, hsplit_sum m₂]
      have hsplit_prod : ∀ m : Fin k → ℕ,
          ∏ i, (m i).factorial =
            ((m j₁).factorial * (m j₂).factorial) * ∏ j ∈ R, (m j).factorial := by
        intro m
        rw [← Finset.prod_sdiff (Finset.subset_univ ({j₁, j₂} : Finset (Fin k))),
          Finset.prod_pair hj12, mul_comm]
      have hR_prod : ∏ j ∈ R, (m₁ j).factorial = ∏ j ∈ R, (m₂ j).factorial :=
        Finset.prod_congr rfl fun j hj ↦ by rw [hR_eq j hj]
      have hfac_eq : (m₁ j₁).factorial * (m₁ j₂).factorial =
          (m₂ j₁).factorial * (m₂ j₂).factorial := by
        have h1 := multinomial_univ_mul_prod_factorial m₁
        have h2 := multinomial_univ_mul_prod_factorial m₂
        rw [hm₁.1.1, hsplit_prod] at h1
        rw [hm₂.1.1, hsplit_prod, ← hR_prod, ← hsum_eq] at h2
        have hpos_R : 0 < a * ∏ j ∈ R, (m₁ j).factorial :=
          Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
        exact Nat.eq_of_mul_eq_mul_left hpos_R
          (by linarith [show a * (((m₁ j₁).factorial * (m₁ j₂).factorial) *
              ∏ j ∈ R, (m₁ j).factorial) = (a * ∏ j ∈ R, (m₁ j).factorial) *
              ((m₁ j₁).factorial * (m₁ j₂).factorial) by ring,
            show a * (((m₂ j₁).factorial * (m₂ j₂).factorial) *
              ∏ j ∈ R, (m₁ j).factorial) = (a * ∏ j ∈ R, (m₁ j).factorial) *
              ((m₂ j₁).factorial * (m₂ j₂).factorial) by ring])
      set s := m₁ j₁ + m₁ j₂
      have hch1 : s.choose (m₁ j₁) * s.factorial = s.choose (m₂ j₁) * s.factorial := by
        have f1 : s.choose (m₁ j₁) * ((m₁ j₁).factorial * (m₁ j₂).factorial) = s.factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial (by omega : m₁ j₁ ≤ s)
          rw [show s - m₁ j₁ = m₁ j₂ by omega, mul_assoc] at h
          exact h
        have f2 : s.choose (m₂ j₁) * ((m₂ j₁).factorial * (m₂ j₂).factorial) = s.factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial (by omega : m₂ j₁ ≤ s)
          rw [show s - m₂ j₁ = m₂ j₂ by omega, mul_assoc] at h
          exact h
        calc
          s.choose (m₁ j₁) * s.factorial
              = s.choose (m₁ j₁) *
                  (s.choose (m₂ j₁) * ((m₂ j₁).factorial * (m₂ j₂).factorial)) := by
                rw [f2]
          _ = s.choose (m₂ j₁) *
                (s.choose (m₁ j₁) * ((m₁ j₁).factorial * (m₁ j₂).factorial)) := by
                rw [hfac_eq]; ring
          _ = s.choose (m₂ j₁) * s.factorial := by rw [f1]
      have hch_eq : s.choose (m₁ j₁) = s.choose (m₂ j₁) :=
        Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos s) hch1
      have hm1_j12 : m₁ j₁ ≤ m₁ j₂ := hm₁.1.2 (Fin.mk_le_mk.mpr (by omega))
      have hm2_j12 : m₂ j₁ ≤ m₂ j₂ := hm₂.1.2 (Fin.mk_le_mk.mpr (by omega))
      have hj1_eq : m₁ j₁ = m₂ j₁ :=
        choose_eq_imp_eq_of_two_mul_le (by omega) (by omega) hch_eq
      ext j
      by_cases hj : j ∈ R
      · exact hR_eq j hj
      · simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_not] at hj
        rcases hj with rfl | rfl
        · exact hj1_eq
        · omega

/-- For every fixed $k \ge 2$, the number of monotone $k$-tuples with multinomial coefficient $a$
and coordinate sum at most $(\log a)^{7/6}$ is $O((\log a / \log\log a)^{k - 1})$. -/
theorem card_smallSumSortedFinset_eventually_le {k : ℕ} (hk : 2 ≤ k) :
    (fun a : ℕ ↦ ((smallSumSortedFinset k a).card : ℝ)) =O[Filter.atTop]
      (fun a : ℕ ↦ (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) ^ (k - 1)) := by
  rcases exists_prime_short_interval_three_fifths with ⟨X₀, hX₀_ge, hprime_int⟩
  let C_const : ℝ := ((k * ⌊X₀⌋₊ + 1 : ℕ) : ℝ) ^ k
  let C_asymp : ℝ := 2 * (2 / Real.log 2) ^ (k - 2) *
    ((10 * ((k - 1 : ℕ) : ℝ) / 3) ^ (k - 1) + 1)
  refine Asymptotics.IsBigO.of_bound (max C_const C_asymp) ?_
  have htend_log : Filter.Tendsto (fun a : ℕ ↦ Real.log (a : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
    htend_log.eventually_ge_atTop ((36 : ℝ) ^ 5)] with a ha hL_ge
  set L := Real.log (a : ℝ)
  have hL_gt_one : 1 < L := by linarith [show (1 : ℝ) < 36 ^ 5 by norm_num]
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt_one
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt_one
  have hdiv_ge : 1 ≤ L / Real.log L :=
    one_le_self_div_log_of_hundred_le (by linarith [show (100 : ℝ) ≤ 36 ^ 5 by norm_num])
  have hdiv_nn : 0 ≤ L / Real.log L := div_nonneg hL_pos.le hlogL_pos.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hdiv_nn _)]
  have hpow_ge_one : 1 ≤ (L / Real.log L) ^ (k - 1) :=
    one_le_pow₀ hdiv_ge
  rcases (smallSumSortedFinset k a).eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, Finset.card_empty, CharP.cast_eq_zero]
    positivity
  · rcases Finset.exists_max_image (smallSumSortedFinset k a) (fun m ↦ ∑ i, m i) hne with
      ⟨M, hM_mem, hM_max⟩
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    set Msum := ∑ i, M i
    set Mlast := M lastIdx
    have hM_prop := hM_mem
    rw [smallSumSortedFinset_def, Finset.mem_filter,
      mem_sortedMultinomialFinset_of_one_lt (by omega : 1 < a)] at hM_prop
    rcases hM_prop with ⟨⟨hM_eq, hM_mono⟩, hMsum_le⟩
    have hMsum_le_mul : Msum ≤ k * Mlast := by
      calc
        Msum ≤ ∑ _ : Fin k, Mlast := Finset.sum_le_sum fun i _ ↦
          hM_mono (Fin.mk_le_mk.mpr (by omega))
        _ = k * Mlast := by simp
    by_cases hMlast_small : (Mlast : ℝ) + 1 < X₀
    · have hMlast_le_fl : Mlast ≤ ⌊X₀⌋₊ :=
        Nat.le_floor (by linarith : (Mlast : ℝ) ≤ X₀)
      have hsub : smallSumSortedFinset k a ⊆
          Fintype.piFinset fun _ : Fin k ↦ Finset.Iic (k * ⌊X₀⌋₊) := by
        intro m hm
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Iic]
        have hm_mono : Monotone m := by
          rw [smallSumSortedFinset_def, Finset.mem_filter,
            mem_sortedMultinomialFinset_of_one_lt (by omega : 1 < a)] at hm
          exact hm.1.2
        have hmi_le_sum : m i ≤ ∑ j, m j :=
          (hm_mono (Fin.mk_le_mk.mpr (by omega))).trans
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx))
        exact hmi_le_sum.trans ((hM_max m hm).trans (hMsum_le_mul.trans
          (Nat.mul_le_mul_left k hMlast_le_fl)))
      have hcard_le : ((smallSumSortedFinset k a).card : ℝ) ≤ C_const := by
        have hc : (smallSumSortedFinset k a).card ≤ (k * ⌊X₀⌋₊ + 1) ^ k := by
          simpa [Fintype.card_piFinset] using Finset.card_le_card hsub
        dsimp [C_const]
        exact_mod_cast hc
      calc
        ((smallSumSortedFinset k a).card : ℝ) ≤ C_const * 1 := by linarith
        _ ≤ C_const * (L / Real.log L) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge_one (by positivity)
        _ ≤ max C_const C_asymp * (L / Real.log L) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hdiv_nn _)
    · push Not at hMlast_small
      set S := Msum - Mlast
      have hMlast_le_Msum : Mlast ≤ Msum :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
      have hS_eq : (Msum : ℝ) = (Mlast : ℝ) + (S : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hMlast_le_Msum).symm
      have ha_le_pow : (a : ℝ) ≤ (Msum : ℝ) ^ S := by
        have h := multinomial_le_sum_pow_sub_last (by omega : 1 ≤ k) M
        rw [hM_eq] at h
        exact_mod_cast h
      have hL_le_mul : L ≤ (S : ℝ) * Real.log (Msum : ℝ) := by
        have h := Real.log_le_log (by positivity) ha_le_pow
        simpa [Real.log_pow, L] using h
      have hgap : ((Mlast : ℝ) + 1) + ((Mlast : ℝ) + 1) ^ (3 / 5 : ℝ) < (Msum : ℝ) :=
        smallSum_gap_bound hL_ge (Nat.cast_nonneg _) (Nat.cast_le.mpr hMlast_le_Msum)
          hMsum_le hS_eq hL_le_mul
      rcases hprime_int ((Mlast : ℝ) + 1) hMlast_small with ⟨p₀, hp₀_prime, hp₀_gt, hp₀_le⟩
      have hp₀_lt_Msum : p₀ < Msum := by
        exact_mod_cast lt_of_le_of_lt hp₀_le hgap
      have hMlast_lt_p₀ : Mlast < p₀ := by
        have : (Mlast : ℝ) + 1 < (p₀ : ℝ) := hp₀_gt
        exact_mod_cast (by linarith : (Mlast : ℝ) < (p₀ : ℝ))
      let primesBelow := (Finset.Iio Msum).filter Nat.Prime
      have hprimes_ne : primesBelow.Nonempty :=
        ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hp₀_lt_Msum, hp₀_prime⟩⟩
      let P := primesBelow.max' hprimes_ne
      have hP_mem := Finset.max'_mem primesBelow hprimes_ne
      rw [Finset.mem_filter, Finset.mem_Iio] at hP_mem
      rcases hP_mem with ⟨hP_lt_Msum, hP_prime⟩
      have hp₀_le_P : p₀ ≤ P :=
        Finset.le_max' primesBelow p₀
          (Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hp₀_lt_Msum, hp₀_prime⟩)
      have hMlast_lt_P : Mlast < P := lt_of_lt_of_le hMlast_lt_p₀ hp₀_le_P
      have hP_dvd_a : P ∣ a := by
        have hspec := multinomial_univ_mul_prod_factorial M
        rw [hM_eq] at hspec
        have hdvd_Msum : P ∣ a * ∏ i, (M i).factorial :=
          hspec ▸ hP_prime.dvd_factorial.mpr hP_lt_Msum.le
        rcases hP_prime.dvd_mul.mp hdvd_Msum with hdvd_a | hdvd_prod
        · exact hdvd_a
        · exfalso
          have hnot_dvd : ∀ s : Finset (Fin k), ¬ (P ∣ ∏ i ∈ s, (M i).factorial) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.prod_empty, Nat.dvd_one]
              exact hP_prime.ne_one
            | @insert i s hi ih =>
              rw [Finset.prod_insert hi, hP_prime.dvd_mul]
              push Not
              have hMi_lt_P : M i < P :=
                lt_of_le_of_lt (hM_mono (Fin.mk_le_mk.mpr (by omega))) hMlast_lt_P
              exact ⟨fun hd ↦ absurd (hP_prime.dvd_factorial.mp hd) (not_le_of_gt hMi_lt_P), ih⟩
          exact hnot_dvd Finset.univ hdvd_prod
      have hsum_mem : ∀ m ∈ smallSumSortedFinset k a, ∑ i, m i ∈ Finset.Icc P Msum := by
        intro m hm
        rw [Finset.mem_Icc]
        refine ⟨?_, hM_max m hm⟩
        have hm_eq : Nat.multinomial Finset.univ m = a := by
          rw [smallSumSortedFinset_def, Finset.mem_filter,
            mem_sortedMultinomialFinset_of_one_lt (by omega : 1 < a)] at hm
          exact hm.1.1
        have hspec := multinomial_univ_mul_prod_factorial m
        rw [hm_eq] at hspec
        have hdvd_sum : P ∣ (∑ i, m i).factorial :=
          hspec ▸ dvd_mul_of_dvd_left hP_dvd_a _
        exact hP_prime.dvd_factorial.mp hdvd_sum
      have hX₀_le_P : X₀ ≤ (P : ℝ) := by
        have : (Mlast : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hMlast_lt_P
        linarith
      rcases hprime_int (P : ℝ) hX₀_le_P with ⟨Q, hQ_prime, hQ_gt, hQ_le⟩
      have hP_lt_Q : P < Q := by exact_mod_cast hQ_gt
      have hMsum_le_Q : Msum ≤ Q := by
        by_contra hlt
        push Not at hlt
        have hQ_le_P : Q ≤ P :=
          Finset.le_max' primesBelow Q (Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hlt, hQ_prime⟩)
        omega
      have hMsum_sub_P : ((Msum - P : ℕ) : ℝ) ≤ L ^ (7 / 10 : ℝ) := by
        have hsub_cast : ((Msum - P : ℕ) : ℝ) = (Msum : ℝ) - (P : ℝ) :=
          Nat.cast_sub hP_lt_Msum.le
        have hP_rpow : (P : ℝ) ^ (3 / 5 : ℝ) ≤ L ^ (7 / 10 : ℝ) := by
          calc
            (P : ℝ) ^ (3 / 5 : ℝ) ≤ (Msum : ℝ) ^ (3 / 5 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hP_lt_Msum.le) (by norm_num)
            _ ≤ (L ^ (7 / 6 : ℝ)) ^ (3 / 5 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hMsum_le (by norm_num)
            _ = L ^ (7 / 10 : ℝ) := by
              rw [← Real.rpow_mul hL_pos.le]
              norm_num
        have hMsum_le_Q_real : (Msum : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hMsum_le_Q
        linarith
      have hIcc_card : ((Finset.Icc P Msum).card : ℝ) ≤ 2 * L ^ (7 / 10 : ℝ) := by
        have hc : (Finset.Icc P Msum).card = Msum + 1 - P := Nat.card_Icc P Msum
        have hsub_eq : Msum + 1 - P = (Msum - P) + 1 := by omega
        have hc_real : ((Finset.Icc P Msum).card : ℝ) = ((Msum - P : ℕ) : ℝ) + 1 := by
          rw [hc, hsub_eq, Nat.cast_add, Nat.cast_one]
        have h1 : 1 ≤ L ^ (7 / 10 : ℝ) := Real.one_le_rpow hL_gt_one.le (by norm_num)
        linarith
      have hcard_base := smallSum_card_le_of_prime_le_sum hk (by omega : 1 < a) hsum_mem
      have hlog2_base : ((Nat.log 2 a + 1 : ℕ) : ℝ) ≤ 2 / Real.log 2 * L := by
        have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hlog2_le : Real.log (2 : ℝ) ≤ L := by
          have h0 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith [show (1 : ℝ) ≤ 36 ^ 5 by norm_num]
        have h1 : (Nat.log 2 a : ℝ) ≤ L / Real.log 2 := nat_log_two_cast_le_div ha
        have h2 : (1 : ℝ) ≤ L / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
        have heq : 2 / Real.log 2 * L = 2 * (L / Real.log 2) := by ring
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hcard_rpow : ((smallSumSortedFinset k a).card : ℝ) ≤
          2 * (2 / Real.log 2) ^ (k - 2) * (L ^ (7 / 10 : ℝ) * L ^ (k - 2)) := by
        have hcast : ((smallSumSortedFinset k a).card : ℝ) ≤
            ((Finset.Icc P Msum).card : ℝ) * ((Nat.log 2 a + 1 : ℕ) : ℝ) ^ (k - 2) := by
          exact_mod_cast hcard_base
        have hpow_log2 : ((Nat.log 2 a + 1 : ℕ) : ℝ) ^ (k - 2) ≤
            (2 / Real.log 2) ^ (k - 2) * L ^ (k - 2) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hlog2_base (k - 2)
        exact hcast.trans ((mul_le_mul hIcc_card hpow_log2 (by positivity) (by positivity)).trans_eq
          (by ring))
      have hL_compare : L ^ (7 / 10 : ℝ) * L ^ (k - 2) ≤
          ((10 * ((k - 1 : ℕ) : ℝ) / 3) ^ (k - 1) + 1) * (L / Real.log L) ^ (k - 1) := by
        set d : ℕ := k - 1
        have hd_pos : 0 < d := by omega
        have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        set c : ℝ := 3 / (10 * (d : ℝ))
        have hc_pos : 0 < c := by positivity
        have hlogL_le_c : Real.log L ≤ (1 / c) * L ^ c := by
          have h1 : c * Real.log L ≤ L ^ c := by
            have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos c)
            rw [Real.log_rpow hL_pos] at h0
            linarith
          calc
            Real.log L = (1 / c) * (c * Real.log L) := by field_simp [hc_pos.ne']
            _ ≤ (1 / c) * L ^ c := mul_le_mul_of_nonneg_left h1 (by positivity)
        have hlogL_pow : (Real.log L) ^ d ≤
            ((10 * (d : ℝ) / 3) ^ d + 1) * L ^ (3 / 10 : ℝ) := by
          have h1 : (Real.log L) ^ d ≤ ((1 / c) * L ^ c) ^ d :=
            pow_le_pow_left₀ hlogL_pos.le hlogL_le_c d
          have h2 : ((1 / c) * L ^ c) ^ d = (10 * (d : ℝ) / 3) ^ d * L ^ (3 / 10 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (L ^ c), ← Real.rpow_mul hL_pos.le]
            have hc1 : 1 / c = 10 * (d : ℝ) / 3 := by dsimp [c]; field_simp [hd_real_pos.ne']
            have hc2 : c * (d : ℝ) = 3 / 10 := by dsimp [c]; field_simp [hd_real_pos.ne']
            rw [hc1, hc2]
          have h3 : (10 * (d : ℝ) / 3) ^ d * L ^ (3 / 10 : ℝ) ≤
              ((10 * (d : ℝ) / 3) ^ d + 1) * L ^ (3 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le _)
          exact h1.trans (le_of_eq_of_le h2 h3)
        have hL_pow_split : L ^ d = L ^ (3 / 10 : ℝ) * (L ^ (7 / 10 : ℝ) * L ^ (k - 2)) := by
          have hd_eq : d = (k - 2) + 1 := by omega
          rw [hd_eq, _root_.pow_succ', ← mul_assoc, ← Real.rpow_add hL_pos]
          norm_num
        rw [div_pow L (Real.log L) d, mul_div_assoc', le_div_iff₀ (pow_pos hlogL_pos d)]
        calc
          L ^ (7 / 10 : ℝ) * L ^ (k - 2) * (Real.log L) ^ d
              ≤ L ^ (7 / 10 : ℝ) * L ^ (k - 2) *
                  (((10 * (d : ℝ) / 3) ^ d + 1) * L ^ (3 / 10 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogL_pow (by positivity)
          _ = ((10 * (d : ℝ) / 3) ^ d + 1) *
                (L ^ (3 / 10 : ℝ) * (L ^ (7 / 10 : ℝ) * L ^ (k - 2))) := by ring
          _ = ((10 * (d : ℝ) / 3) ^ d + 1) * L ^ d := by rw [← hL_pow_split]
      calc
        ((smallSumSortedFinset k a).card : ℝ)
            ≤ 2 * (2 / Real.log 2) ^ (k - 2) * (L ^ (7 / 10 : ℝ) * L ^ (k - 2)) := hcard_rpow
        _ ≤ 2 * (2 / Real.log 2) ^ (k - 2) *
              (((10 * ((k - 1 : ℕ) : ℝ) / 3) ^ (k - 1) + 1) * (L / Real.log L) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hL_compare (by positivity)
        _ = C_asymp * (L / Real.log L) ^ (k - 1) := by dsimp [C_asymp]; ring
        _ ≤ max C_const C_asymp * (L / Real.log L) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hdiv_nn _)

/-! ### 5. Main asymptotic upper bound $N_k(a) = O((\log a / \log\log a)^{k - 1})$ -/

/-- For every fixed integer $k \ge 2$, the $k$-term multinomial multiplicity function satisfies
$N_k(a) = O((\log a / \log\log a)^{k - 1})$ as $a \to \infty$. -/
theorem isBigO_multinomialMultiplicity_log_div_log_log_pow {k : ℕ} (hk : 2 ≤ k) :
    (fun a : ℕ ↦ (multinomialMultiplicity k a : ℝ)) =O[Filter.atTop]
      (fun a : ℕ ↦ (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) ^ (k - 1)) := by
  have hsum :
      (fun a : ℕ ↦
        (k.factorial : ℝ) * (((largeSumSortedFinset k a).card : ℝ) +
          ((smallSumSortedFinset k a).card : ℝ))) =O[Filter.atTop]
      (fun a : ℕ ↦ (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) ^ (k - 1)) :=
    ((card_largeSumSortedFinset_eventually_le hk).add
      (card_smallSumSortedFinset_eventually_le hk)).const_mul_left (k.factorial : ℝ)
  have hle_bigO :
      (fun a : ℕ ↦ (multinomialMultiplicity k a : ℝ)) =O[Filter.atTop]
      (fun a : ℕ ↦
        (k.factorial : ℝ) * (((largeSumSortedFinset k a).card : ℝ) +
          ((smallSumSortedFinset k a).card : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with a ha
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul,
      multinomialMultiplicity_eq_card_multinomialFinset (by omega : 1 < a)]
    have hle : (multinomialFinset k a).card ≤
        k.factorial * ((largeSumSortedFinset k a).card + (smallSumSortedFinset k a).card) := by
      rw [← card_sortedMultinomialFinset_eq_add]
      exact card_multinomialFinset_le_factorial_mul_sorted k a
    exact_mod_cast hle
  exact hle_bigO.trans hsum

end Papers.arxiv_2107_09107
