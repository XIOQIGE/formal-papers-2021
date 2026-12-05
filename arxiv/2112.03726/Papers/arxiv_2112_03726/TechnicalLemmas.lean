module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_03726.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.SumPrimePow

/-!
# Technical Prime-Power, Euler-Product, and Pruning Lemmas

This module proves four quantitative prime-power, divisor-product, and greedy pruning lemmas
under standard Lean axioms for `arXiv:2112.03726v2`.

## Main declarations

- **Common prime-power divisor reciprocal bound**:
  `Papers.arxiv_2112_03726.exp_one_lt_log_of_sixteen_le`,
  `Papers.arxiv_2112_03726.log_log_log_pos_of_sixteen_le`,
  `Papers.arxiv_2112_03726.exists_sum_primePow_inv_gcd_le_of_le_sixteen`,
  `Papers.arxiv_2112_03726.exists_sum_primePow_inv_gcd_le`,
  `Papers.arxiv_2112_03726.exists_sum_primePow_inv_gcd_nat_le_of_le_sixteen`,
  `Papers.arxiv_2112_03726.exists_sum_primePow_inv_gcd_nat_le`.
- **Prime-power reciprocal lower bound from $\omega(n)$ regularity**:
  `Papers.arxiv_2112_03726.eventually_sum_primePowersIn_inv_ge`.
- **Greedy pruning for local reciprocal sums and interval targeting**:
  `Papers.arxiv_2112_03726.eventually_exists_subset_recSumAt_ge`,
  `Papers.arxiv_2112_03726.eventually_exists_subset_recSum_mem_Ico_and_recSumAt_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 400–409: `exists_sum_primePow_inv_gcd_le` and variants.
- Lines 411–421 & 644–650: `eventually_sum_primePowersIn_inv_ge`.
- Lines 531–544: `eventually_exists_subset_recSumAt_ge`.
- Lines 545–561: `eventually_exists_subset_recSum_mem_Ico_and_recSumAt_ge`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ArithmeticFunction

namespace Papers.arxiv_2112_03726

/-! ### Part 1: Elementary Logarithmic, Geometric-Series, and Finset Helpers -/

section AuxiliaryBounds

/-- For every natural number $N \ge 16$, $e < \log N$. -/
theorem exp_one_lt_log_of_sixteen_le {N : ℕ} (hN : 16 ≤ N) :
    Real.exp 1 < Real.log (N : ℝ) := by
  have h16 : Real.exp 1 < Real.log (16 : ℝ) := by
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  exact h16.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- For every natural number $N \ge 16$, $0 < \log\log\log N$. -/
theorem log_log_log_pos_of_sixteen_le {N : ℕ} (hN : 16 ≤ N) :
    0 < Real.log (Real.log (Real.log (N : ℝ))) := by
  have h1 : 1 < Real.log (Real.log (N : ℝ)) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_of_sixteen_le hN)
  exact Real.log_pos h1

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion f, g x ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hsd := Finset.sum_sdiff_eq_sub (f := g)
      (Finset.subset_union_left (s₁ := f a) (s₂ := s.biUnion f))
    have hle : ∑ x ∈ (f a ∪ s.biUnion f) \ f a, g x ≤ ∑ x ∈ s.biUnion f, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
          (Finset.mem_sdiff.mp hx).2) fun x _ _ ↦ hg x
    linarith

private lemma sum_Icc_inv_mul_sub_one_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_).trans ?_
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg zero_le_one (by nlinarith)
  · clear hsub
    rcases lt_or_ge N 2 with hN | hN
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact zero_le_one
    · have htele : ∑ m ∈ Finset.Icc 2 N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
        induction N, hN using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast
          field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_Icc_inv_pow_eq {p r₀ m : ℕ} (hp : 2 ≤ p) (hr₀ : 1 ≤ r₀) (hm : r₀ ≤ m) :
    (∑ k ∈ Finset.Icc r₀ m, (1 / ((p ^ k : ℕ) : ℝ))) =
      1 / ((p : ℝ) ^ (r₀ - 1) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_pow, eq_sub_iff_add_eq]
    have hpow : (p : ℝ) ^ r₀ = (p : ℝ) ^ (r₀ - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hr₀]
    have h1 : (p : ℝ) ^ (r₀ - 1) ≠ 0 := pow_ne_zero _ hp_ne
    have h2 : (p : ℝ) ^ r₀ ≠ 0 := pow_ne_zero _ hp_ne
    field_simp; rw [hpow]; ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_pow, pow_succ]
    have hk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hp_ne
    have hk1_ne : (p : ℝ) ^ k * (p : ℝ) ≠ 0 := mul_ne_zero hk_ne hp_ne
    field_simp; ring

private lemma sum_Icc_inv_pow_le {p r₀ m : ℕ} (hp : 2 ≤ p) (hr₀ : 1 ≤ r₀) :
    (∑ k ∈ Finset.Icc r₀ m, (1 / ((p ^ k : ℕ) : ℝ))) ≤
      1 / ((p : ℝ) ^ (r₀ - 1) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rcases lt_or_ge m r₀ with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg zero_le_one (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
  · rw [sum_Icc_inv_pow_eq hp hr₀ hle]
    have hden : 0 ≤ (p : ℝ) ^ m * ((p : ℝ) - 1) :=
      mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
    linarith [div_nonneg zero_le_one hden]

private lemma sum_higher_primePowersLE_inv_le (N : ℕ) :
    ∑ q ∈ (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime), (1 / (q : ℝ)) ≤ 1 := by
  let f : ℕ → ℝ := fun n ↦ if IsPrimePow n ∧ ¬ n.Prime then 1 / (n : ℝ) else 0
  have hlhs : ∑ q ∈ (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime), (1 / (q : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, f n := by
    dsimp only [f]; rw [← Finset.sum_filter]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primePowersLE]
    exact ⟨fun ⟨⟨hqN, hpp⟩, hnp⟩ ↦ ⟨⟨hpp.one_lt.le, hqN⟩, hpp, hnp⟩,
      fun ⟨⟨_, hqN⟩, hpp, hnp⟩ ↦ ⟨⟨hqN, hpp⟩, hnp⟩⟩
  rw [hlhs, Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log
    (f := f) (fun _ hn ↦ ite_eq_right (by tauto)) N]
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans (sum_Icc_inv_mul_sub_one_le_one N)
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hlog1 : 1 ≤ p.log N := Nat.log_pos hp_prime.one_lt (Nat.mem_primesLE.mp hp).1
  have hIcc : Finset.Icc 1 (p.log N) = insert 1 (Finset.Icc 2 (p.log N)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), show f (p ^ 1) = 0 by simp [f, hp_prime], zero_add]
  calc ∑ k ∈ Finset.Icc 2 (p.log N), f (p ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (p.log N), (1 / ((p ^ k : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ by
          dsimp only [f]; split_ifs
          · exact le_rfl
          · positivity
    _ ≤ 1 / ((p : ℝ) ^ (2 - 1) * ((p : ℝ) - 1)) := sum_Icc_inv_pow_le hp_prime.two_le (by omega)
    _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by norm_num

end AuxiliaryBounds

/-! ### Part 2: Common Prime-Power Divisor Bound -/

section GcdPrimePowerSum

private lemma sum_primeFactors_inv_le_of_sixteen_le {C₀ : ℝ}
    (hmert : ∀ M : ℕ, 2 ≤ M →
      (∑ q ∈ Nat.primePowersLE M, (1 / (q : ℝ))) ≤ Real.log (Real.log (M : ℝ)) + C₀)
    {N m : ℕ} (hN : 16 ≤ N) (hm0 : 0 < m) (hmN : m ≤ N) :
    ∑ p ∈ m.primeFactors, (1 / (p : ℝ)) ≤
      C₀ + Real.log 2 + 2 + Real.log (Real.log (Real.log (N : ℝ))) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hN)
  have h2L : (2 : ℝ) < Real.log (N : ℝ) := by
    linarith [exp_one_lt_log_of_sixteen_le hN, Real.exp_one_gt_d9]
  let L : ℝ := Real.log (N : ℝ)
  let P₁ := m.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ L ^ 2)
  let P₂ := m.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ L ^ 2)
  rw [← Finset.filter_union_filter_not_eq (p := fun p : ℕ ↦ (p : ℝ) ≤ L ^ 2) m.primeFactors,
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  have hM2 : 2 ≤ ⌊L ^ 2⌋₊ := Nat.le_floor (by norm_num; nlinarith)
  have hP₁_sub : P₁ ⊆ Nat.primePowersLE ⌊L ^ 2⌋₊ := fun p hp ↦
    Nat.mem_primePowersLE.mpr ⟨Nat.le_floor (Finset.mem_filter.mp hp).2,
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).isPrimePow⟩
  have hsmall : ∑ p ∈ P₁, (1 / (p : ℝ)) ≤ C₀ + Real.log 2 + Real.log (Real.log L) := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hP₁_sub fun _ _ _ ↦ by positivity).trans
      (hmert ⌊L ^ 2⌋₊ hM2)
    have hfl_pos : (0 : ℝ) < (⌊L ^ 2⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊L ^ 2⌋₊)
    have hlog_fl : 0 < Real.log (⌊L ^ 2⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊L ^ 2⌋₊))
    have hlog2_pos : 0 < Real.log L := Real.log_pos (by linarith)
    have hll := Real.log_le_log hlog_fl (Real.log_le_log hfl_pos (Nat.floor_le (by positivity)))
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul two_ne_zero hlog2_pos.ne'] at hll; linarith
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    have hprod : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
      rw [← Finset.prod_const 2]
      exact Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    exact hprod.trans (Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hcard : (m.primeFactors.card : ℝ) ≤ 2 * L := by
    have hlp : (m.primeFactors.card : ℝ) * Real.log 2 ≤ L := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        (by exact_mod_cast hpow.trans hmN : (2 : ℝ) ^ m.primeFactors.card ≤ (N : ℝ))
    have hmul := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤
      Real.log 2) (Nat.cast_nonneg m.primeFactors.card)
    linarith
  have hlarge : ∑ p ∈ P₂, (1 / (p : ℝ)) ≤ 2 := by
    calc ∑ p ∈ P₂, (1 / (p : ℝ))
        ≤ ∑ _p ∈ P₂, (1 / L ^ 2) := Finset.sum_le_sum fun p hp ↦
            one_div_le_one_div_of_le (sq_pos_of_pos hlogN_pos)
              (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _ = (P₂.card : ℝ) / L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (m.primeFactors.card : ℝ) / L ^ 2 := by gcongr; exact Finset.filter_subset _ _
      _ ≤ (2 * L) / L ^ 2 := div_le_div_of_nonneg_right hcard (sq_nonneg _)
      _ = 2 / L := by field_simp [hlogN_pos.ne']
      _ ≤ 2 := div_le_self zero_le_two (by linarith)
  linarith

/-- Concrete common prime-power reciprocal sum bound for all $N \ge 16$ and
$n_1, n_2 \in \mathbb{Z}$ with $0 < |n_1 - n_2| \le N$:
$\sum_{q \mid (n_1, n_2),\, q \text{ prime power}} \frac{1}{q} \le C \log\log\log N$. -/
theorem exists_sum_primePow_inv_gcd_le_of_le_sixteen :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ n₁ n₂ : ℤ,
      0 < Int.natAbs (n₁ - n₂) → Int.natAbs (n₁ - n₂) ≤ N →
      ∑ q ∈ (Finset.Icc (1 : ℕ) N).filter
          (fun q : ℕ ↦ IsPrimePow q ∧ (q : ℤ) ∣ n₁ ∧ (q : ℤ) ∣ n₂),
        (1 / (q : ℝ)) ≤ C * Real.log (Real.log (Real.log (N : ℝ))) := by
  obtain ⟨C₀, hC₀, hmert⟩ := exists_sum_primePow_inv_le
  have hlll16 : 0 < Real.log (Real.log (Real.log (16 : ℝ))) := by
    simpa using log_log_log_pos_of_sixteen_le le_rfl
  let B : ℝ := C₀ + Real.log 2 + 3
  let C : ℝ := 1 + B / Real.log (Real.log (Real.log (16 : ℝ)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 < B := by positivity
  refine ⟨C, by positivity, fun N hN n₁ n₂ hm_pos hmN ↦ ?_⟩
  set m : ℕ := Int.natAbs (n₁ - n₂)
  let S : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter
    (fun q : ℕ ↦ IsPrimePow q ∧ (q : ℤ) ∣ n₁ ∧ (q : ℤ) ∣ n₂)
  have hS₁_sub : S.filter Nat.Prime ⊆ m.primeFactors := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqS, hq_prime⟩
    rcases (Finset.mem_filter.mp hqS).2 with ⟨_, hd1, hd2⟩
    exact Nat.mem_primeFactors.mpr ⟨hq_prime, Int.natCast_dvd.mp (dvd_sub hd1 hd2), by omega⟩
  have hS₂_sub : S.filter (fun q ↦ ¬ q.Prime) ⊆
      (Nat.primePowersLE N).filter (fun q ↦ ¬ q.Prime) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqS, hq_np⟩
    rcases Finset.mem_filter.mp hqS with ⟨hqI, hpp, _, _⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primePowersLE.mpr ⟨(Finset.mem_Icc.mp hqI).2, hpp⟩, hq_np⟩
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun _ _ _ ↦ by positivity).trans
    (sum_primeFactors_inv_le_of_sixteen_le hmert hN hm_pos hmN)
  have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun _ _ _ ↦ by positivity).trans
    (sum_higher_primePowersLE_inv_le N)
  have htot : ∑ q ∈ S, (1 / (q : ℝ)) ≤ B + Real.log (Real.log (Real.log (N : ℝ))) := by
    rw [← Finset.filter_union_filter_not_eq (p := Nat.Prime) S,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    dsimp only [B]; linarith
  have hll16_pos : 0 < Real.log (Real.log (16 : ℝ)) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_log_of_sixteen_le le_rfl)
    rw [Real.log_exp] at hlt; exact zero_lt_one.trans hlt
  have hlll_mono := Real.log_le_log hll16_pos (Real.log_le_log (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) (by exact_mod_cast hN : (16 : ℝ) ≤ (N : ℝ))))
  have hB_le : B ≤ (B / Real.log (Real.log (Real.log (16 : ℝ)))) *
      Real.log (Real.log (Real.log (N : ℝ))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlll16]
    exact mul_le_mul_of_nonneg_left hlll_mono hB.le
  calc ∑ q ∈ S, (1 / (q : ℝ))
      ≤ B + Real.log (Real.log (Real.log (N : ℝ))) := htot
    _ ≤ (B / Real.log (Real.log (Real.log (16 : ℝ)))) *
          Real.log (Real.log (Real.log (N : ℝ))) +
        Real.log (Real.log (Real.log (N : ℝ))) := add_le_add hB_le le_rfl
    _ = C * Real.log (Real.log (Real.log (N : ℝ))) := by dsimp only [C]; ring

/-- Eventual common prime-power reciprocal sum bound for $n_1, n_2 \in \mathbb{Z}$ with
$0 < |n_1 - n_2| \le N$: $\sum_{q \mid (n_1, n_2),\, q \text{ prime power}} \frac{1}{q} \le
C \log\log\log N$. -/
theorem exists_sum_primePow_inv_gcd_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ n₁ n₂ : ℤ,
      0 < Int.natAbs (n₁ - n₂) → Int.natAbs (n₁ - n₂) ≤ N →
      ∑ q ∈ (Finset.Icc (1 : ℕ) N).filter
          (fun q : ℕ ↦ IsPrimePow q ∧ (q : ℤ) ∣ n₁ ∧ (q : ℤ) ∣ n₂),
        (1 / (q : ℝ)) ≤ C * Real.log (Real.log (Real.log (N : ℝ))) :=
  let ⟨C, hC, h⟩ := exists_sum_primePow_inv_gcd_le_of_le_sixteen
  ⟨C, hC, (Filter.eventually_ge_atTop 16).mono fun N hN ↦ h N hN⟩

/-- Natural-number specialization of the common prime-power reciprocal sum bound for all
$N \ge 16$ and distinct $n_1, n_2 \in \mathbb{N}$ with $|n_1 - n_2| \le N$. -/
theorem exists_sum_primePow_inv_gcd_nat_le_of_le_sixteen :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ n₁ n₂ : ℕ,
      n₁ ≠ n₂ → Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ N →
      ∑ q ∈ (Finset.Icc 1 N).filter (fun q ↦ IsPrimePow q ∧ q ∣ n₁ ∧ q ∣ n₂),
        (1 / (q : ℝ)) ≤ C * Real.log (Real.log (Real.log (N : ℝ))) := by
  obtain ⟨C, hC, h⟩ := exists_sum_primePow_inv_gcd_le_of_le_sixteen
  refine ⟨C, hC, fun N hN n₁ n₂ hne hle ↦ ?_⟩
  have hpos : 0 < Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hfilt : (Finset.Icc (1 : ℕ) N).filter (fun q : ℕ ↦ IsPrimePow q ∧ q ∣ n₁ ∧ q ∣ n₂) =
      (Finset.Icc (1 : ℕ) N).filter
        (fun q : ℕ ↦ IsPrimePow q ∧ (q : ℤ) ∣ (n₁ : ℤ) ∧ (q : ℤ) ∣ (n₂ : ℤ)) := by
    ext q; simp only [Finset.mem_filter, Int.natCast_dvd_natCast]
  rw [hfilt]; exact h N hN (n₁ : ℤ) (n₂ : ℤ) hpos hle

/-- Eventual natural-number specialization of the common prime-power reciprocal sum bound for
distinct $n_1, n_2 \in \mathbb{N}$ with $|n_1 - n_2| \le N$. -/
theorem exists_sum_primePow_inv_gcd_nat_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ n₁ n₂ : ℕ,
      n₁ ≠ n₂ → Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ N →
      ∑ q ∈ (Finset.Icc 1 N).filter (fun q ↦ IsPrimePow q ∧ q ∣ n₁ ∧ q ∣ n₂),
        (1 / (q : ℝ)) ≤ C * Real.log (Real.log (Real.log (N : ℝ))) :=
  let ⟨C, hC, h⟩ := exists_sum_primePow_inv_gcd_nat_le_of_le_sixteen
  ⟨C, hC, (Filter.eventually_ge_atTop 16).mono fun N hN ↦ h N hN⟩

end GcdPrimePowerSum

/-! ### Part 3: Prime-Power Reciprocal Lower Bound from $\omega(n)$ Regularity -/

section PrimePowerLowerBound

private lemma factorial_mul_sum_powersetCard_prod_le (Q : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ q ∈ Q, 0 ≤ f q) (t : ℕ) :
    (t.factorial : ℝ) * ∑ S ∈ Q.powersetCard t, ∏ q ∈ S, f q ≤ (∑ q ∈ Q, f q) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let F : Finset ℕ → ℝ := fun T ↦ ∏ q ∈ T, f q
    have hF_nonneg : ∀ T ∈ Q.powersetCard t, 0 ≤ F T := fun T hT ↦
      Finset.prod_nonneg fun q hq ↦ hf q ((Finset.mem_powersetCard.mp hT).1 hq)
    have hstep : ((t + 1 : ℕ) : ℝ) * ∑ S ∈ Q.powersetCard (t + 1), F S =
        ∑ q ∈ Q, f q * ∑ S ∈ (Q.powersetCard (t + 1)).filter (q ∈ ·), F (S.erase q) := by
      rw [Finset.mul_sum]
      calc ∑ S ∈ Q.powersetCard (t + 1), ((t + 1 : ℕ) : ℝ) * F S
          = ∑ S ∈ Q.powersetCard (t + 1), ∑ q ∈ S, f q * F (S.erase q) := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [← (Finset.mem_powersetCard.mp hS).2]
            calc (S.card : ℝ) * F S = ∑ _q ∈ S, F S := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = ∑ q ∈ S, f q * F (S.erase q) :=
                  Finset.sum_congr rfl fun q hq ↦ (Finset.mul_prod_erase S f hq).symm
        _ = ∑ S ∈ Q.powersetCard (t + 1),
              ∑ q ∈ Q, if q ∈ S then f q * F (S.erase q) else 0 :=
            Finset.sum_congr rfl fun S hS ↦ by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
        _ = ∑ q ∈ Q, ∑ S ∈ Q.powersetCard (t + 1),
              if q ∈ S then f q * F (S.erase q) else 0 := Finset.sum_comm
        _ = ∑ q ∈ Q, f q * ∑ S ∈ (Q.powersetCard (t + 1)).filter (q ∈ ·), F (S.erase q) :=
            Finset.sum_congr rfl fun q _ ↦ by rw [Finset.mul_sum, Finset.sum_filter]
    have hfib : ∀ q ∈ Q,
        (∑ S ∈ (Q.powersetCard (t + 1)).filter (q ∈ ·), F (S.erase q)) ≤
          ∑ T ∈ Q.powersetCard t, F T := fun q _ ↦ by
      let Pq := (Q.powersetCard (t + 1)).filter (q ∈ ·)
      have hinj : Set.InjOn (fun S : Finset ℕ ↦ S.erase q) (Pq : Set (Finset ℕ)) :=
        fun S₁ h₁ S₂ h₂ heq ↦ by
          dsimp only at heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq]
      have hsub : Pq.image (fun S : Finset ℕ ↦ S.erase q) ⊆ Q.powersetCard t := fun T hT ↦ by
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        rcases Finset.mem_filter.mp hS with ⟨hSp, hqS⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨hSQ, hcard⟩
        refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset q S).trans hSQ, ?_⟩
        rw [Finset.card_erase_of_mem hqS, hcard, Nat.add_sub_cancel]
      calc ∑ S ∈ Pq, F (S.erase q)
          = ∑ T ∈ Pq.image (fun S : Finset ℕ ↦ S.erase q), F T := (Finset.sum_image hinj).symm
        _ ≤ ∑ T ∈ Q.powersetCard t, F T :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hT _ ↦ hF_nonneg T hT
    have hmul : ((t + 1 : ℕ) : ℝ) * ∑ S ∈ Q.powersetCard (t + 1), F S ≤
        (∑ q ∈ Q, f q) * ∑ T ∈ Q.powersetCard t, F T := by
      rw [hstep, Finset.sum_mul]
      exact Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hfib q hq) (hf q hq)
    calc ((t + 1).factorial : ℝ) * ∑ S ∈ Q.powersetCard (t + 1), F S
        = (t.factorial : ℝ) * (((t + 1 : ℕ) : ℝ) * ∑ S ∈ Q.powersetCard (t + 1), F S) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (t.factorial : ℝ) * ((∑ q ∈ Q, f q) * ∑ T ∈ Q.powersetCard t, F T) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ ≤ (∑ q ∈ Q, f q) * (∑ q ∈ Q, f q) ^ t := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ q ∈ Q, f q) ^ (t + 1) := (pow_succ' _ t).symm

private lemma pow_div_exp_le_factorial (t : ℕ) :
    ((t : ℝ) / Real.exp 1) ^ t ≤ (t.factorial : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [zero_add, Nat.cast_one, pow_one, Nat.factorial_one]
      exact div_le_one_of_le₀ (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos 1).le
    · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
      have hpow_le : (1 + 1 / (t : ℝ)) ^ t ≤ (Real.exp (1 / (t : ℝ))) ^ t :=
        pow_le_pow_left₀ (by positivity)
          (by simpa only [add_comm] using Real.add_one_le_exp (1 / (t : ℝ))) t
      rw [← Real.exp_nat_mul, mul_one_div_cancel ht_pos.ne'] at hpow_le
      have hratio : (((t + 1 : ℕ) : ℝ) / (t : ℝ)) ^ t ≤ Real.exp 1 := by
        rwa [show (((t + 1 : ℕ) : ℝ) / (t : ℝ)) = 1 + 1 / (t : ℝ) by
          rw [Nat.cast_add, Nat.cast_one]; field_simp [ht_pos.ne']]
      have ht1_le : ((t + 1 : ℕ) : ℝ) ^ t ≤ Real.exp 1 * (t : ℝ) ^ t := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (div_le_iff₀ (pow_pos ht_pos t)).mp (by simpa [div_pow] using hratio)
      have he_pow_pos : (0 : ℝ) < (Real.exp 1) ^ t := pow_pos (Real.exp_pos 1) t
      have hsucc : (((t + 1 : ℕ) : ℝ) / Real.exp 1) ^ (t + 1) ≤
          ((t + 1 : ℕ) : ℝ) * ((t : ℝ) / Real.exp 1) ^ t := by
        rw [div_pow, div_pow, pow_succ' _ t, pow_succ' (Real.exp 1) t, mul_div_assoc',
          div_le_div_iff₀ (mul_pos (Real.exp_pos 1) he_pow_pos) he_pow_pos]
        calc ((t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ^ t * (Real.exp 1) ^ t
            ≤ ((t + 1 : ℕ) : ℝ) * (Real.exp 1 * (t : ℝ) ^ t) * (Real.exp 1) ^ t := by gcongr
          _ = ((t + 1 : ℕ) : ℝ) * (t : ℝ) ^ t * (Real.exp 1 * (Real.exp 1) ^ t) := by ring
      calc (((t + 1 : ℕ) : ℝ) / Real.exp 1) ^ (t + 1)
          ≤ ((t + 1 : ℕ) : ℝ) * ((t : ℝ) / Real.exp 1) ^ t := hsucc
        _ ≤ ((t + 1 : ℕ) : ℝ) * (t.factorial : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((t + 1).factorial : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]

private lemma exp_mul_div_rpow_antitone {x t₀ t : ℝ} (hx0 : 0 < x) (hxt : x ≤ t₀) (ht : t₀ ≤ t) :
    (Real.exp 1 * x / t) ^ t ≤ (Real.exp 1 * x / t₀) ^ t₀ := by
  have ht0_pos : 0 < t₀ := hx0.trans_le hxt
  have ht_pos : 0 < t := ht0_pos.trans_le ht
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), Real.exp_le_exp,
    Real.log_div (mul_pos he_pos hx0).ne' ht_pos.ne', Real.log_mul he_pos.ne' hx0.ne', Real.log_exp,
    Real.log_div (mul_pos he_pos hx0).ne' ht0_pos.ne',
    Real.log_mul he_pos.ne' hx0.ne', Real.log_exp]
  have hlog_xt : Real.log x - Real.log t₀ ≤ 0 := by linarith [Real.log_le_log hx0 hxt]
  have hlog_tt : Real.log t₀ - Real.log t ≤ t₀ / t - 1 := by
    rw [← Real.log_div ht0_pos.ne' ht_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ht0_pos ht_pos)
  have h1 : (t - t₀) * (1 + (Real.log x - Real.log t₀)) ≤ t - t₀ := by nlinarith
  have h2 : t * (Real.log t₀ - Real.log t) ≤ t₀ - t := by
    have hmul := mul_le_mul_of_nonneg_left hlog_tt ht_pos.le
    have heq : t * (t₀ / t - 1) = t₀ - t := by field_simp [ht_pos.ne']
    linarith
  nlinarith

/-- Lower bound on $\sum_{q \in \mathcal{Q}_A} \frac{1}{q}$ when
$R(A) \ge (\log N)^{-\varepsilon/2}$ and every $n \in A$ has
$(1 - \varepsilon)\log\log N \le \omega(n) \le 2\log\log N$. -/
theorem eventually_sum_primePowersIn_inv_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      (Real.log (N : ℝ)) ^ (-ε / 2) ≤ (recSum A : ℝ) →
      (∀ n ∈ A, (1 - ε) * Real.log (Real.log (N : ℝ)) ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ)) →
      (∀ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
        2 * Real.log (Real.log (N : ℝ))) →
      (1 - 2 * ε) * Real.exp (-1) * Real.log (Real.log (N : ℝ)) ≤
        ∑ q ∈ primePowersIn A, (1 / (q : ℝ)) := by
  let L₀ : ℝ := max (2 / (1 - ε)) ((4 / ε) * Real.log (8 / ε) + 4)
  have hll_tend : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 16, hll_tend.eventually_ge_atTop L₀] with N hN hL₀
  intro A hrec hlo hhi
  set L : ℝ := Real.log (Real.log (N : ℝ))
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hN)
  have h1_sub_pos : 0 < 1 - ε := by linarith
  have h1_2ε_pos : 0 < 1 - 2 * ε := by linarith
  have hL_ge1 : 2 / (1 - ε) ≤ L := (le_max_left _ _).trans hL₀
  have hL_ge2 : (4 / ε) * Real.log (8 / ε) + 4 ≤ L := (le_max_right _ _).trans hL₀
  have hL_pos : 0 < L := lt_of_lt_of_le (div_pos two_pos h1_sub_pos) hL_ge1
  have ht₀_ge2 : 2 ≤ (1 - ε) * L := (div_le_iff₀' h1_sub_pos).mp hL_ge1
  have ht₀_pos : 0 < (1 - ε) * L := by linarith
  let S_inv : ℝ := ∑ q ∈ primePowersIn A, (1 / (q : ℝ))
  by_cases hcase : (1 - ε) * L ≤ S_inv
  · have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hc1 : (1 - 2 * ε) * Real.exp (-1) ≤ 1 - ε := by nlinarith
    exact (mul_le_mul_of_nonneg_right hc1 hL_pos.le).trans hcase
  · have hS_lt : S_inv < (1 - ε) * L := lt_of_not_ge hcase
    let I : Finset ℕ := Finset.Icc ⌈(1 - ε) * L⌉₊ ⌊2 * L⌋₊
    have hmaps : ∀ n ∈ A, ArithmeticFunction.cardDistinctFactors n ∈ I := fun n hn ↦
      Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hlo n hn), Nat.le_floor (hhi n hn)⟩
    have hpart : (recSum A : ℝ) = ∑ t ∈ I,
        ∑ n ∈ A.filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = t), (1 / (n : ℝ)) := by
      rw [cast_recSum]
      exact (Finset.sum_fiberwise_of_maps_to hmaps (fun n ↦ 1 / (n : ℝ))).symm
    have ht_bound : ∀ t ∈ I,
        (∑ n ∈ A.filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = t),
          (1 / (n : ℝ))) ≤ (S_inv ^ t) / (t.factorial : ℝ) := fun t ht ↦ by
      have ht1 : 1 ≤ t := (Nat.one_le_ceil_iff.mpr (by linarith)).trans (Finset.mem_Icc.mp ht).1
      let At := A.filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = t)
      let φ : ℕ → Finset ℕ := fun n ↦ (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q)
      have hφ_sub : ∀ n ∈ At, φ n ∈ (primePowersIn A).powersetCard t := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnA, hω⟩
        have hn0 : n ≠ 0 := fun h0 ↦ by subst h0; simp at hω; omega
        refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
        rw [card_filter_mem_exactDivSub_eq_omega hnA hn0, hω]
      have hφ_inj : Set.InjOn φ (At : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
        rcases Finset.mem_filter.mp hn₁ with ⟨hn₁A, hω₁⟩
        rcases Finset.mem_filter.mp hn₂ with ⟨hn₂A, hω₂⟩
        have h1 : n₁ ≠ 0 := fun h0 ↦ by subst h0; simp at hω₁; omega
        have h2 : n₂ ≠ 0 := fun h0 ↦ by subst h0; simp at hω₂; omega
        rw [← prod_filter_mem_exactDivSub_eq hn₁A h1, ← prod_filter_mem_exactDivSub_eq hn₂A h2]
        exact congrArg (Finset.prod · id) heq
      have hφ_prod : ∀ n ∈ At, (1 / (n : ℝ)) = ∏ q ∈ φ n, (1 / (q : ℝ)) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnA, hω⟩
        have hn0 : n ≠ 0 := fun h0 ↦ by subst h0; simp at hω; omega
        conv_lhs => rw [← prod_filter_mem_exactDivSub_eq hnA hn0]
        push_cast [one_div]; exact (Finset.prod_inv_distrib (f := fun q : ℕ ↦ (q : ℝ))).symm
      have hsum_At : ∑ n ∈ At, (1 / (n : ℝ)) ≤
          ∑ S ∈ (primePowersIn A).powersetCard t, ∏ q ∈ S, (1 / (q : ℝ)) := by
        calc ∑ n ∈ At, (1 / (n : ℝ))
            = ∑ n ∈ At, ∏ q ∈ φ n, (1 / (q : ℝ)) := Finset.sum_congr rfl hφ_prod
          _ = ∑ S ∈ At.image φ, ∏ q ∈ S, (1 / (q : ℝ)) :=
              (Finset.sum_image (f := fun S : Finset ℕ ↦ ∏ q ∈ S, (1 / (q : ℝ))) hφ_inj).symm
          _ ≤ ∑ S ∈ (primePowersIn A).powersetCard t, ∏ q ∈ S, (1 / (q : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_sub)
                fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
      have hfac_pos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
      exact (le_div_iff₀' hfac_pos).mpr ((mul_le_mul_of_nonneg_left hsum_At hfac_pos.le).trans
        (factorial_mul_sum_powersetCard_prod_le (primePowersIn A)
          (fun q : ℕ ↦ 1 / (q : ℝ)) (fun _ _ ↦ by positivity) t))
    have hS_pos : 0 < S_inv := by
      by_contra hle0
      have hS0 := le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hrec_le0 : (recSum A : ℝ) ≤ 0 := by
        rw [hpart]; refine Finset.sum_nonpos fun t ht ↦ ?_
        have ht1 : 1 ≤ t :=
          (Nat.one_le_ceil_iff.mpr (by linarith)).trans (Finset.mem_Icc.mp ht).1
        exact (ht_bound t ht).trans_eq (by rw [hS0, zero_pow (by omega), zero_div])
      linarith [Real.rpow_pos_of_pos hlogN_pos (-ε / 2)]
    have hterm_rpow : ∀ t ∈ I,
        (S_inv ^ t) / (t.factorial : ℝ) ≤
          (Real.exp 1 * S_inv / ((1 - ε) * L)) ^ ((1 - ε) * L) := fun t ht ↦ by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr
        ((Nat.one_le_ceil_iff.mpr (by linarith)).trans (Finset.mem_Icc.mp ht).1)
      have h1 : S_inv ^ t / (t.factorial : ℝ) ≤ (Real.exp 1 * S_inv / (t : ℝ)) ^ (t : ℝ) := by
        rw [Real.rpow_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos t))]
        calc S_inv ^ t = (Real.exp 1 * S_inv / (t : ℝ)) ^ t * ((t : ℝ) / Real.exp 1) ^ t := by
              rw [← mul_pow]; congr 1; field_simp [ht_pos.ne', (Real.exp_pos 1).ne']
          _ ≤ (Real.exp 1 * S_inv / (t : ℝ)) ^ t * (t.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left (pow_div_exp_le_factorial t) (by positivity)
      exact h1.trans (exp_mul_div_rpow_antitone hS_pos hS_lt.le
        (Nat.ceil_le.mp (Finset.mem_Icc.mp ht).1))
    have hI_card : (I.card : ℝ) ≤ 2 * L := (Nat.cast_le.mpr ((Finset.card_le_card
      (Finset.Icc_subset_Icc_left (Nat.one_le_ceil_iff.mpr (by linarith)))).trans
        (by simp))).trans (Nat.floor_le (by positivity))
    let B : ℝ := Real.exp 1 * S_inv / ((1 - ε) * L)
    have hB_pos : 0 < B := by positivity
    have hmain : (Real.log (N : ℝ)) ^ (-ε / 2) ≤ (2 * L) * B ^ ((1 - ε) * L) := by
      calc (Real.log (N : ℝ)) ^ (-ε / 2) ≤ (recSum A : ℝ) := hrec
        _ = ∑ t ∈ I, ∑ n ∈ A.filter (fun n ↦ ArithmeticFunction.cardDistinctFactors n = t),
              (1 / (n : ℝ)) := hpart
        _ ≤ ∑ _t ∈ I, B ^ ((1 - ε) * L) :=
            Finset.sum_le_sum fun t ht ↦ (ht_bound t ht).trans (hterm_rpow t ht)
        _ = (I.card : ℝ) * B ^ ((1 - ε) * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * L) * B ^ ((1 - ε) * L) :=
            mul_le_mul_of_nonneg_right hI_card (Real.rpow_nonneg hB_pos.le _)
    have hlhs_exp : (Real.log (N : ℝ)) ^ (-ε / 2) = Real.exp ((-ε / 2) * L) := by
      rw [Real.rpow_def_of_pos hlogN_pos]; congr 1; ring
    have hlog_main : (-ε / 2) * L ≤ Real.log (2 * L) + ((1 - ε) * L) * Real.log B := by
      have hlog := Real.log_le_log (Real.exp_pos _) (hlhs_exp ▸ hmain)
      rwa [Real.log_exp, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hB_pos _).ne',
        Real.log_rpow hB_pos] at hlog
    have hlog_2L : Real.log (2 * L) ≤ (ε / 2) * L := by
      rw [show 2 * L = (8 / ε) * ((ε / 4) * L) by field_simp [hε0.ne']; ring,
        Real.log_mul (by positivity) (by positivity)]
      have h1 : Real.log (8 / ε) ≤ (ε / 4) * L := by
        have := mul_le_mul_of_nonneg_left (by linarith : (4 / ε) * Real.log (8 / ε) ≤ L)
          (by positivity : 0 ≤ ε / 4)
        have heq : (ε / 4) * ((4 / ε) * Real.log (8 / ε)) = Real.log (8 / ε) := by
          field_simp [hε0.ne']
        linarith
      linarith [(Real.log_le_sub_one_of_pos (by positivity : 0 < (ε / 4) * L)).trans
        (by linarith : (ε / 4) * L - 1 ≤ (ε / 4) * L)]
    have hlog_B : -ε / (1 - ε) ≤ Real.log B := by
      have hdiv := (div_le_iff₀ ht₀_pos).mpr
        (by linarith : (-ε) * L ≤ Real.log B * ((1 - ε) * L))
      have heq : (-ε) * L / ((1 - ε) * L) = -ε / (1 - ε) := by
        field_simp [hL_pos.ne', h1_sub_pos.ne']
      linarith
    have hlog_ratio : Real.log ((1 - 2 * ε) / (1 - ε)) ≤ -ε / (1 - ε) := by
      have heq : (1 - 2 * ε) / (1 - ε) = 1 - ε / (1 - ε) := by
        field_simp [h1_sub_pos.ne']; ring
      rw [heq]
      exact (Real.log_le_sub_one_of_pos (by
        rw [← heq]; exact div_pos h1_2ε_pos h1_sub_pos)).trans_eq (by ring)
    have hB_ge : (1 - 2 * ε) / (1 - ε) ≤ B := by
      have hexp := Real.exp_le_exp.mpr (hlog_ratio.trans hlog_B)
      rwa [Real.exp_log (div_pos h1_2ε_pos h1_sub_pos), Real.exp_log hB_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_right hB_ge (mul_nonneg h1_sub_pos.le hL_pos.le)
    rw [show B * ((1 - ε) * L) = Real.exp 1 * S_inv by
        dsimp only [B]; field_simp [h1_sub_pos.ne', hL_pos.ne'],
      show (1 - 2 * ε) / (1 - ε) * ((1 - ε) * L) = (1 - 2 * ε) * L by
        field_simp [h1_sub_pos.ne']] at hmul
    have hexp_neg := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-1)).le
    have he1 : Real.exp (-1) * (Real.exp 1 * S_inv) = S_inv := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [he1] at hexp_neg; linarith

end PrimePowerLowerBound


/-! ### Part 4: Greedy Pruning Lemmas -/

section GreedyPruning

private lemma exists_subset_recSumAt_ge_aux {N : ℕ} (hN : 2 ≤ N)
    (hthr : (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) *
        (2 * ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ))) ≤
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 200))
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ B ⊆ A, (recSum A : ℝ) - 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum B : ℝ) ∧
      ∀ q ∈ primePowersIn B,
        2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt B q : ℝ) := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hind : ∀ (n : ℕ) (D : Finset ℕ), D.card = n → D ⊆ Finset.Icc 1 N →
      ∃ B ⊆ D, (∀ q ∈ primePowersIn B,
        2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt B q : ℝ)) ∧
        (recSum D : ℝ) - (recSum B : ℝ) ≤ (2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) *
          ∑ q ∈ primePowersIn D \ primePowersIn B, (1 / (q : ℝ)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hD_card hD_sub
      by_cases hgood : ∀ q ∈ primePowersIn D,
          2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt D q : ℝ)
      · exact ⟨D, Subset.rfl, hgood, by simp⟩
      · push Not at hgood; obtain ⟨q, hq_mem, hq_lt⟩ := hgood
        let D' := D \ exactDivSub D q
        have hq_pos : 0 < q := pos_of_mem_primePowersIn hq_mem
        obtain ⟨x, hx⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq_mem
        have hD'_ssub : D' ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,
          fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ exactDivSub_subset D q hx)).2 hx⟩
        obtain ⟨B, hBD', hB_good, hB_loss⟩ := ih D'.card (hD_card ▸ Finset.card_lt_card hD'_ssub)
          D' rfl (Finset.sdiff_subset.trans hD_sub)
        refine ⟨B, hBD'.trans Finset.sdiff_subset, hB_good, ?_⟩
        have hstep : (recSum D : ℝ) - (recSum D' : ℝ) ≤
            (2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) * (1 / (q : ℝ)) := by
          have hq_eq : (recSum D' : ℝ) = (recSum D : ℝ) - (recSumAt D q : ℝ) / (q : ℝ) := by
            have := congrArg (Rat.cast (K := ℝ)) (recSum_sdiff_exactDivSub (A := D) hq_pos.ne')
            simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using this
          rw [hq_eq, sub_sub_cancel, div_eq_mul_inv, show (1 / (q : ℝ)) = (q : ℝ)⁻¹ from one_div _]
          exact mul_le_mul_of_nonneg_right hq_lt.le (inv_nonneg.mpr (Nat.cast_nonneg q))
        have hq_not_B : q ∉ primePowersIn B := fun hqB ↦
          notMem_primePowersIn_sdiff_exactDivSub D q (primePowersIn_mono hBD' hqB)
        have hq_not_sdiff : q ∉ primePowersIn D' \ primePowersIn B := fun h ↦
          notMem_primePowersIn_sdiff_exactDivSub D q (Finset.mem_sdiff.mp h).1
        have hsub_pp : insert q (primePowersIn D' \ primePowersIn B) ⊆
            primePowersIn D \ primePowersIn B := fun r hr ↦ by
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact Finset.mem_sdiff.mpr ⟨hq_mem, hq_not_B⟩
          · exact Finset.mem_sdiff.mpr ⟨primePowersIn_mono Finset.sdiff_subset
              (Finset.mem_sdiff.mp hr').1, (Finset.mem_sdiff.mp hr').2⟩
        have hsum_pp : 1 / (q : ℝ) + ∑ r ∈ primePowersIn D' \ primePowersIn B, (1 / (r : ℝ)) ≤
            ∑ r ∈ primePowersIn D \ primePowersIn B, (1 / (r : ℝ)) := by
          rw [← Finset.sum_insert (f := fun r : ℕ ↦ 1 / (r : ℝ)) hq_not_sdiff]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pp fun _ _ _ ↦ by positivity
        have hc : 0 ≤ 2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum_pp hc]
  obtain ⟨B, hBA, hB_good, hB_loss⟩ := hind A.card A rfl hA
  refine ⟨B, hBA, ?_, hB_good⟩
  have hsum_le : ∑ q ∈ primePowersIn A \ primePowersIn B, (1 / (q : ℝ)) ≤
      ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans
      (primePowersIn_subset_primePowersLE fun n hn ↦ (Finset.mem_Icc.mp (hA hn)).2))
      fun _ _ _ ↦ by positivity
  have hloss : (recSum A : ℝ) - (recSum B : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) := by
    calc (recSum A : ℝ) - (recSum B : ℝ)
        ≤ (2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) *
            ∑ q ∈ primePowersIn A \ primePowersIn B, (1 / (q : ℝ)) := hB_loss
      _ ≤ (2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) *
            ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) *
            (2 * ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le, neg_div]; ring
      _ ≤ (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 200) := hthr
      _ = 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) := by
          rw [neg_div, Real.rpow_neg hlog_pos.le, inv_eq_one_div]
  linarith

private lemma eventually_pruning_threshold :
    ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N ∧
      (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) *
          (2 * ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ))) ≤
        (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 200) := by
  obtain ⟨C₀, _, hmert⟩ := exists_sum_primePow_inv_le
  let K : ℝ := (max 1600 (4 * C₀ + 1)) ^ (400 : ℝ)
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, hlog_tend.eventually_ge_atTop K] with N hN hK
  refine ⟨by omega, ?_⟩
  have hlog_pos : 0 < Real.log (N : ℝ) := (Real.exp_pos 1).trans (exp_one_lt_log_of_sixteen_le hN)
  let u : ℝ := (Real.log (N : ℝ)) ^ ((1 : ℝ) / 400)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hlog_pos _
  have hu_ge : max 1600 (4 * C₀ + 1) ≤ u := by
    have hpow : (max 1600 (4 * C₀ + 1) : ℝ) = K ^ ((1 : ℝ) / 400) := by
      dsimp only [K]; rw [← Real.rpow_mul (by positivity)]; norm_num
    exact hpow ▸ Real.rpow_le_rpow (by positivity) hK (by norm_num)
  have hu1600 : 1600 ≤ u := (le_max_left _ _).trans hu_ge
  have huC : 4 * C₀ + 1 ≤ u := (le_max_right _ _).trans hu_ge
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ 400 * u := by
    have heq : Real.log (N : ℝ) = u ^ (400 : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_mul hlog_pos.le]; norm_num
    rw [heq, Real.log_rpow hu_pos]
    linarith [(Real.log_le_sub_one_of_pos hu_pos).trans (by linarith : u - 1 ≤ u)]
  have hu_sq : u ^ 2 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
  have h2sum : 2 * ∑ q ∈ Nat.primePowersLE N, (1 / (q : ℝ)) ≤
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) := by
    have hm := hmert N (by omega); nlinarith
  have hpow_eq : (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 100) *
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) = (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 200) := by
    rw [← Real.rpow_add hlog_pos]; norm_num
  exact (mul_le_mul_of_nonneg_left h2sum (Real.rpow_nonneg hlog_pos.le _)).trans_eq hpow_eq

/-- Greedy pruning for local reciprocal sums: for sufficiently large $N$ and $A \subseteq [1, N]$,
there exists $B \subseteq A$ with $R(B) \ge R(A) - (\log N)^{-1/200}$ and
$R(B; q) \ge 2 (\log N)^{-1/100}$ for all $q \in \mathcal{Q}_B$. -/
theorem eventually_exists_subset_recSumAt_ge :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      ∃ B ⊆ A, (recSum A : ℝ) - 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum B : ℝ) ∧
        ∀ q ∈ primePowersIn B, 2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt B q : ℝ) :=
  eventually_pruning_threshold.mono fun _ ⟨hN, hthr⟩ A hA ↦
    exists_subset_recSumAt_ge_aux hN hthr A hA

/-- Greedy pruning with interval targeting: for sufficiently large $N$, $M \in [N^{1/2}, N]$,
$\alpha > 2 (\log N)^{-1/200}$, $A \subseteq [M, N]$ with $R(A) \ge \alpha + (\log N)^{-1/200}$
and $q \le M (\log N)^{-1/100}$ for all $q \in \mathcal{Q}_A$, there exists $B \subseteq A$ with
$R(B) \in [\alpha - 1/M, \alpha)$ and $R(B; q) \ge (\log N)^{-1/100}$ for all
$q \in \mathcal{Q}_B$. -/
theorem eventually_exists_subset_recSum_mem_Ico_and_recSumAt_ge :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (M : ℝ) (α : ℝ) (A : Finset ℕ),
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
      2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) < α →
      (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
      α + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) ≤ (recSum A : ℝ) →
      (∀ q ∈ primePowersIn A, (q : ℝ) ≤ M / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) →
      ∃ B ⊆ A, α - 1 / M ≤ (recSum B : ℝ) ∧ (recSum B : ℝ) < α ∧
        (∀ q ∈ primePowersIn B, 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt B q : ℝ)) := by
  filter_upwards [eventually_ge_atTop 4, eventually_pruning_threshold] with N hN4 ⟨hN2, hthr⟩
  intro M α A hM_lo hM_hi hα hA_mem hrecA hq_le
  have h2_le_sqrt : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := hsq
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN4) (by norm_num)
  have hM_pos : 0 < M := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hA_Icc : A ⊆ Finset.Icc 1 N := fun n hn ↦ Finset.mem_Icc.mpr
    ⟨by exact_mod_cast (by linarith [(hA_mem n hn).1] : (1 : ℝ) ≤ (n : ℝ)),
      by exact_mod_cast (hA_mem n hn).2⟩
  obtain ⟨A', hA'A, hrecA', hqA'⟩ := exists_subset_recSumAt_ge_aux hN2 hthr A hA_Icc
  have hA'_q_ge : ∀ q ∈ primePowersIn A',
      1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt A' q : ℝ) := fun q hq ↦ by
    have hpos : 0 < (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos hlog_pos _
    linarith [hqA' q hq, show 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤
      2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) by gcongr; norm_num]
  have hind : ∀ (n : ℕ) (D : Finset ℕ), D.card = n → D ⊆ A → α - 1 / M ≤ (recSum D : ℝ) →
      (∀ q ∈ primePowersIn D, 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt D q : ℝ)) →
      ∃ B ⊆ D, α - 1 / M ≤ (recSum B : ℝ) ∧ (recSum B : ℝ) < α ∧
        (∀ q ∈ primePowersIn B,
          1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt B q : ℝ)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hD_card hDA hD_rec hD_q
      by_cases hlt : (recSum D : ℝ) < α
      · exact ⟨D, Subset.rfl, hD_rec, hlt, hD_q⟩
      · have hα_le_D : α ≤ (recSum D : ℝ) := not_lt.mp hlt
        obtain ⟨B₀, hB₀D, hB₀_rec, hB₀_q⟩ :=
          exists_subset_recSumAt_ge_aux hN2 hthr D (hDA.trans hA_Icc)
        have hB₀_pos : 0 < (recSum B₀ : ℝ) := by
          have hpos : 0 < 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) :=
            one_div_pos.mpr (Real.rpow_pos_of_pos hlog_pos _)
          have h2div : 2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200) =
              2 * (1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 200)) := by ring
          linarith
        have hB₀_ne : B₀.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty, recSum_empty, Rat.cast_zero] at hB₀_pos
          exact hB₀_pos.false
        obtain ⟨x, hxB₀⟩ := hB₀_ne; have hxD : x ∈ D := hB₀D hxB₀
        let D' := D.erase x
        have hD'_rec : α - 1 / M ≤ (recSum D' : ℝ) := by
          have heq : (recSum D' : ℝ) = (recSum D : ℝ) - 1 / (x : ℝ) := by
            have := congrArg (Rat.cast (K := ℝ)) (recSum_erase hxD)
            simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using this
          linarith [one_div_le_one_div_of_le hM_pos (hA_mem x (hDA hxD)).1]
        have hD'_q : ∀ q ∈ primePowersIn D',
            1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) ≤ (recSumAt D' q : ℝ) := fun q hqD' ↦ by
          have hqD := primePowersIn_mono (Finset.erase_subset x D) hqD'
          by_cases hx_mem : x ∈ exactDivSub D q
          · have hq_bound := hq_le q (primePowersIn_mono hDA hqD)
            have hx_B₀ : x ∈ exactDivSub B₀ q := by
              rcases mem_exactDivSub.mp hx_mem with ⟨_, hdvd, hcop⟩
              exact mem_exactDivSub.mpr ⟨hxB₀, hdvd, hcop⟩
            have hB₀_ge := hB₀_q q (mem_primePowersIn.mpr
              ⟨isPrimePow_of_mem_primePowersIn hqD', ⟨x, hx_B₀⟩⟩)
            have hD_ge : (recSumAt B₀ q : ℝ) ≤ (recSumAt D q : ℝ) := by
              exact_mod_cast recSumAt_mono hB₀D q
            have heq : (recSumAt D' q : ℝ) = (recSumAt D q : ℝ) - (q : ℝ) / (x : ℝ) := by
              have := congrArg (Rat.cast (K := ℝ)) (recSumAt_erase_of_mem hx_mem)
              simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using this
            have hq_div_x : (q : ℝ) / (x : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) := by
              calc (q : ℝ) / (x : ℝ) ≤ (q : ℝ) / M :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg q) hM_pos (hA_mem x (hDA hxD)).1
                _ ≤ (M / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) / M :=
                    div_le_div_of_nonneg_right hq_bound hM_pos.le
                _ = 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) := by field_simp [hM_pos.ne']
            have h2div : 2 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100) =
                2 * (1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 100)) := by ring
            linarith
          · rw [recSumAt_erase_of_notMem hx_mem]; exact hD_q q hqD
        obtain ⟨B, hBD', hB1, hB2, hB3⟩ :=
          ih D'.card (hD_card ▸ Finset.card_erase_lt_of_mem hxD) D' rfl
            ((Finset.erase_subset x D).trans hDA) hD'_rec hD'_q
        exact ⟨B, hBD'.trans (Finset.erase_subset x D), hB1, hB2, hB3⟩
  obtain ⟨B, hBA', hB1, hB2, hB3⟩ :=
    hind A'.card A' rfl hA'A (by linarith [show (0 : ℝ) ≤ 1 / M by positivity]) hA'_q_ge
  exact ⟨B, hBA'.trans hA'A, hB1, hB2, hB3⟩

end GreedyPruning

end Papers.arxiv_2112_03726
