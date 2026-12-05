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

public import Papers.arxiv_2112_03726.Defs

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import PaperLib.NumberTheory.Sieve.PrimeAvoidance
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sieve Bounds, Turán Normal-Order Estimates, and Pomerance's Lower Bound

This module establishes the quantitative prime-avoidance sieve estimates, Turán normal-order
exceptional-set bounds, and Pomerance's lower bound on $\lambda(N)$ under standard Lean axioms
for `arXiv:2112.03726v2`.

## Main declarations

- **Prime-avoidance sieve bounds**:
  `Papers.arxiv_2112_03726.card_not_dvd_prime_Icc_real_le`,
  `Papers.arxiv_2112_03726.exists_card_not_dvd_prime_Icc_real_le`,
  `Papers.arxiv_2112_03726.exists_card_not_dvd_prime_Ico_real_le`,
  `Papers.arxiv_2112_03726.exists_ncard_not_dvd_prime_Ico_real_le`, and
  `Papers.arxiv_2112_03726.exists_card_not_dvd_prime_Ico_le`.
- **Two-prime sieve bound**:
  `Papers.arxiv_2112_03726.sum_prime_Icc_one_div_mul_log_le` and
  `Papers.arxiv_2112_03726.exists_card_sdiff_two_primes_four_lt_le`.
- **Turán normal-order estimates**:
  `Papers.arxiv_2112_03726.exists_sum_sq_omega_sub_log_log_le`,
  `Papers.arxiv_2112_03726.exists_card_omega_bad_Icc_le`,
  `Papers.arxiv_2112_03726.exists_card_omega_bad_Ico_real_le`,
  `Papers.arxiv_2112_03726.eventually_sum_rec_omega_bad_Icc_exp_sqrt_le`, and
  `Papers.arxiv_2112_03726.not_exists_card_omega_bad_Ico_real_exp_sqrt_le`.
- **Pomerance's lower bound**:
  `Papers.arxiv_2112_03726.pomeranceSet`, `pomeranceSet_def`, `mem_pomeranceSet`,
  `Papers.arxiv_2112_03726.not_hasUnitFracSubset_pomeranceSet`,
  `Papers.arxiv_2112_03726.exists_const_eventually_log_log_sq_le_recSum_pomeranceSet`, and
  `Papers.arxiv_2112_03726.exists_const_eventually_log_log_sq_le_maxUnitFracAvoid`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 202–212: `exists_card_not_dvd_prime_Ico_le`, together with the
  real-interval variants `exists_card_not_dvd_prime_Icc_real_le` and
  `exists_card_not_dvd_prime_Ico_real_le` used in lines 218–219 and 251–254.
- Lines 222–225 and 267–272: Turán's normal-order estimate `exists_sum_sq_omega_sub_log_log_le`,
  the `[1, N]` exceptional-set bound `exists_card_omega_bad_Icc_le`, the dyadic `[x, 2x)` bound
  `exists_card_omega_bad_Ico_real_le`, and the harmonic sum bound
  `eventually_sum_rec_omega_bad_Icc_exp_sqrt_le`.
- Lines 246–260: `sum_prime_Icc_one_div_mul_log_le` and
  `exists_card_sdiff_two_primes_four_lt_le`.
- Appendix A (`Pomerance's lower bound`, lines 582–610): `pomeranceSet`,
  `not_hasUnitFracSubset_pomeranceSet`, and
  `exists_const_eventually_log_log_sq_le_maxUnitFracAvoid`.

## Formalization Notes

- In `main.tex` (`arXiv:2112.03726v2`, lines 222–224), the proof of
  the quantitative main theorem defines $Y = \{n \in [1, N] : \omega(n) < \frac{99}{100} \log\log N
  \text{ or } \omega(n) \ge \frac{101}{100} \log\log N\}$ and states that Turán's estimate implies
  $|Y \cap [x, 2x)| \ll x / \log\log N$ for all $N \ge x \ge \exp(\sqrt{\log N})$. This
  intermediate bound fails at $x = \exp(\sqrt{\log N})$, where $\log\log(2x) \sim
  \frac{1}{2} \log\log N$ forces almost all $n \in [x, 2x)$ into $Y$ (formalized in
  `not_exists_card_omega_bad_Ico_real_exp_sqrt_le`). The bound holds once
  $\log\log x \ge \frac{995}{1000} \log\log N$ (for instance for $x \ge N^{1/\log\log N}$,
  repaired in `exists_card_omega_bad_Ico_real_le`), and the resulting harmonic sum bound
  $\sum_{n \in Y \cap [\exp(\sqrt{\log N}), N]} 1/n \ll \log N / \log\log N$ on line 225 remains
  valid (`eventually_sum_rec_omega_bad_Icc_exp_sqrt_le`).
-/

public section

open Filter Finset
open scoped ArithmeticFunction

namespace Papers.arxiv_2112_03726

private lemma log_le_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hsq := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (half_pos hsq)
  rw [Real.log_div hsq.ne' two_ne_zero, Real.log_sqrt hx.le] at h1
  linarith [Real.log_two_lt_d9]

private lemma exp_eight_gt : (256 : ℝ) < Real.exp 8 := by
  have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  exact hpow

/-! ### Part 1: Prime-Avoidance Sieve Bounds -/
section PrimeAvoidanceSieve

private lemma sum_prime_Ioc_inv_ge {y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    Real.log (Real.log z / Real.log y) - 30 / Real.log 2 ≤
      ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
        (1 / (p : ℝ)) := by
  have hm := (abs_le.mp (EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hy hyz)).1
  have hdiv : 30 / Real.log y ≤ 30 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two hy)
  linarith

private lemma exp_neg_sum_prime_avoid_le {x y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzx : z ≤ x) :
    Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊,
        {p : ℕ | p.Prime ∧ y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.indicator
          (fun p ↦ (1 : ℝ) / (p : ℝ)) p) ≤
      Real.exp (30 / Real.log 2) * (Real.log y / Real.log z) := by
  set K : Set ℕ := {p : ℕ | p.Prime ∧ y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}
  set S : Finset ℕ :=
    (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hsub : S ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦ by
    rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1 with ⟨hpIcc, hp_pr⟩
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hpIcc).2.trans (Nat.floor_mono hzx), hp_pr⟩
  have hmemK : ∀ p ∈ S, p ∈ K := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hpz, hpy⟩
    rcases Finset.mem_filter.mp hpz with ⟨hpIcc, hp_pr⟩
    have hpz_le : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hpIcc).2
    have hpy_gt : ⌊y⌋₊ < p := by
      by_contra hle
      exact hpy (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, Nat.le_of_not_lt hle⟩,
        hp_pr⟩)
    exact ⟨hp_pr, ((Nat.lt_floor_add_one y).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt hpy_gt)).le, hpz_le⟩
  have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p := by
    have hcongr : ∑ p ∈ S, (1 / (p : ℝ)) =
        ∑ p ∈ S, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p :=
      Finset.sum_congr rfl fun p hp ↦
        (Set.indicator_of_mem (hmemK p hp) (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))).symm
    exact hcongr.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ by positivity) p)
  have hlog_inv : -Real.log (Real.log z / Real.log y) = Real.log (Real.log y / Real.log z) := by
    rw [← Real.log_inv, inv_div]
  have hle : -∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p ≤
      Real.log (Real.log y / Real.log z) + 30 / Real.log 2 := by
    linarith [sum_prime_Ioc_inv_ge hy hyz, hsum_le, hlog_inv]
  calc Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p)
      ≤ Real.exp (Real.log (Real.log y / Real.log z) + 30 / Real.log 2) :=
        Real.exp_le_exp.mpr hle
    _ = Real.exp (30 / Real.log 2) * (Real.log y / Real.log z) := by
        rw [Real.exp_add, Real.exp_log (div_pos (Real.log_pos (by linarith))
          (Real.log_pos (by linarith))), mul_comm]

/-- Explicit prime-avoidance sieve upper bound on $[1, \lfloor x \rfloor_+]$: for any real
numbers $2 \le y \le z \le x$, the number of $n \in [1, \lfloor x \rfloor_+]$ divisible by no
prime $p \in [y, z]$ is at most
$25 \exp(24 + 30 / \log 2) \frac{\log y}{\log z} x$. -/
theorem card_not_dvd_prime_Icc_real_le {x y z : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (hzx : z ≤ x) :
    (((@Finset.filter ℕ (fun n : ℕ ↦
      ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
      (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ)) ≤
      (25 * Real.exp 24 * Real.exp (30 / Real.log 2)) * (Real.log y / Real.log z) * x := by
  classical
  set K : Set ℕ := {p : ℕ | p.Prime ∧ y ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}
  have hfilt_eq :
      @Finset.filter ℕ (fun n : ℕ ↦
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
        (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n) := by
    ext n; simp only [Finset.mem_filter, K, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h p ⟨hp, hpy, hpz⟩ ↦ h p hp hpy hpz, fun h p hp hpy hpz ↦ h p ⟨hp, hpy, hpz⟩⟩
  rw [hfilt_eq]
  have hsieve := Nat.card_filter_Icc_not_dvd_le K (fun _ hp ↦ hp.1) (by linarith : 1 ≤ x)
  have hexp := exp_neg_sum_prime_avoid_le hy hyz hzx
  have hx0 : 0 ≤ x := by linarith
  calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)).card : ℝ)
      ≤ (25 * Real.exp 24) * x *
          Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) :=
        hsieve
    _ ≤ (25 * Real.exp 24) * x * (Real.exp (30 / Real.log 2) * (Real.log y / Real.log z)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (25 * Real.exp 24 * Real.exp (30 / Real.log 2)) * (Real.log y / Real.log z) * x := by
        ring

/-- Prime-avoidance sieve upper bound on $[1, \lfloor x \rfloor_+]$ for real parameters
$2 \le y \le z \le x$. -/
theorem exists_card_not_dvd_prime_Icc_real_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℝ, 2 ≤ y → y ≤ z → z ≤ x →
      (((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
        (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card : ℝ)) ≤
        C * (Real.log y / Real.log z) * x :=
  ⟨25 * Real.exp 24 * Real.exp (30 / Real.log 2), by positivity,
    fun _ _ _ hy hyz hzx ↦ card_not_dvd_prime_Icc_real_le hy hyz hzx⟩

/-- Dyadic-interval prime-avoidance sieve bound on $[x, 2x) \cap \mathbb{N}$ for real
parameters $2 \le y \le z \le 2x$. -/
theorem exists_card_not_dvd_prime_Ico_real_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℝ, 2 ≤ y → y ≤ z → z ≤ 2 * x →
      (((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
        (Classical.decPred _) (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊)).card : ℝ)) ≤
        C * (Real.log y / Real.log z) * x := by
  refine ⟨50 * Real.exp 24 * Real.exp (30 / Real.log 2), by positivity,
    fun x y z hy hyz hzx ↦ ?_⟩
  have hsub : Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := fun n hn ↦ by
    rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_ceil_iff.mpr (by linarith)).trans hlo,
      (Nat.le_floor_iff (by linarith)).mpr (Nat.lt_ceil.mp hhi).le⟩
  have hcard : (((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
        (Classical.decPred _) (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊)).card : ℝ)) ≤
      (((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
        (Classical.decPred _) (Finset.Icc 1 ⌊2 * x⌋₊)).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card
      (@Finset.filter_subset_filter ℕ _ (Classical.decPred _) _ _ hsub)
  linarith [card_not_dvd_prime_Icc_real_le (x := 2 * x) hy hyz hzx]

/-- `Set.ncard` form of the dyadic-interval prime-avoidance sieve bound on $[x, 2x)$. -/
theorem exists_ncard_not_dvd_prime_Ico_real_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x y z : ℝ, 2 ≤ y → y ≤ z → z ≤ 2 * x →
      (({n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x ∧
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n}.ncard : ℝ)) ≤
        C * (Real.log y / Real.log z) * x := by
  obtain ⟨C, hC, hbd⟩ := exists_card_not_dvd_prime_Ico_real_le
  refine ⟨C, hC, fun x y z hy hyz hzx ↦ ?_⟩
  let S : Finset ℕ := @Finset.filter ℕ (fun n : ℕ ↦
    ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
    (Classical.decPred _) (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊)
  have hset : {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) < 2 * x ∧
      ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n} = (S : Set ℕ) := by
    ext n; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq,
      Nat.ceil_le, Nat.lt_ceil]; tauto
  rw [hset, Set.ncard_coe_finset]
  exact hbd x y z hy hyz hzx

/-- Prime-avoidance sieve upper bound on $[N, 2N)$ for real parameters
$3 \le y < z \le \log N$: the number of integers in $[N, 2N)$ divisible by no prime $p \in [y, z]$
is at most $C \frac{\log y}{\log z} N$. -/
theorem exists_card_not_dvd_prime_Ico_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ y z : ℝ,
      3 ≤ y → y < z → z ≤ Real.log (N : ℝ) →
      (((@Finset.filter ℕ (fun n : ℕ ↦
        ∀ p : ℕ, p.Prime → y ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
        (Classical.decPred _) (Finset.Ico N (2 * N))).card : ℝ)) ≤
        C * (Real.log y / Real.log z) * (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_card_not_dvd_prime_Ico_real_le
  refine ⟨C, hC, (Filter.eventually_ge_atTop 1).mono fun N hN y z hy hyz hzN ↦ ?_⟩
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hN)).trans (by linarith)
  have hIco : Finset.Ico N (2 * N) = Finset.Ico ⌈(N : ℝ)⌉₊ ⌈2 * (N : ℝ)⌉₊ := by
    rw [Nat.ceil_natCast, show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  rw [hIco]
  exact hbd (N : ℝ) y z (by linarith) hyz.le (hzN.trans (by linarith))

end PrimeAvoidanceSieve

/-! ### Part 2: Dyadic Prime Tail Bound and Two-Prime Sieve Bound -/
section TwoPrimeSieve

/-- Dyadic prime-tail reciprocal-log bound: for all real parameters $2 \le w \le z$,
$\sum_{w \le p \le z,\, p\text{ prime}} \frac{1}{p \log p} \le \frac{6 / \log 2}{\log w}$. -/
theorem sum_prime_Icc_one_div_mul_log_le {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) ≤
      (6 / Real.log 2) / Real.log w := by
  set P : Finset ℕ := (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime
  set K₁ : ℕ := Nat.log 2 ⌊w⌋₊
  set K₂ : ℕ := Nat.log 2 ⌊z⌋₊
  have hK₁_pos : 1 ≤ K₁ := Nat.log_pos one_lt_two (Nat.le_floor hw)
  have hK₁K₂ : K₁ ≤ K₂ := Nat.log_mono_right (Nat.floor_mono hwz)
  let B : ℕ → Finset ℕ := fun k ↦ P.filter (fun p ↦ Nat.log 2 p = k)
  have hcover : P ⊆ (Finset.Icc K₁ K₂).biUnion B := fun p hp ↦ by
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp_lo, hp_hi⟩
    exact Finset.mem_biUnion.mpr ⟨Nat.log 2 p, Finset.mem_Icc.mpr
      ⟨Nat.log_mono_right ((Nat.floor_le_ceil w).trans hp_lo), Nat.log_mono_right hp_hi⟩,
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hdisj : ((Finset.Icc K₁ K₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint B :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hblock : ∀ k ∈ Finset.Icc K₁ K₂,
      (∑ p ∈ B k, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) ≤
        (3 / Real.log 2 ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := fun k hk ↦ by
    have hk1 : 1 ≤ k := hK₁_pos.trans (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hBsub : B k ⊆ Nat.primesLE (2 ^ (k + 1)) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hlogp⟩
      have hlt : p < 2 ^ (k + 1) := hlogp ▸ Nat.lt_pow_succ_log_self one_lt_two p
      exact Nat.mem_primesLE.mpr ⟨hlt.le, (Finset.mem_filter.mp hpP).2⟩
    have hpi := Nat.primeCounting_le_125506_mul_div_log
      (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ k + 1) : 2 ≤ 2 ^ (k + 1))
    have hcard_bd : ((B k).card : ℝ) ≤
        3 * (2 : ℝ) ^ k / (((k : ℝ) + 1) * Real.log 2) := by
      have h1 : ((B k).card : ℝ) ≤
          (125506 / 100000 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
        (Nat.cast_le.mpr ((Nat.primesLE_card_eq_primeCounting _ ▸
          Finset.card_le_card hBsub : (B k).card ≤ (2 ^ (k + 1)).primeCounting))).trans hpi
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, pow_succ] at h1
      push_cast at h1
      have h2 : (125506 / 100000 : ℝ) * ((2 : ℝ) ^ k * 2) / (((k : ℝ) + 1) * Real.log 2) =
          ((125506 / 100000 : ℝ) * 2) * (2 : ℝ) ^ k / (((k : ℝ) + 1) * Real.log 2) := by ring
      rw [h2] at h1
      exact h1.trans (by gcongr; norm_num)
    have hterm : ∀ p ∈ B k, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
        1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2)) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hlogp⟩
      have hpow_le : (2 : ℝ) ^ k ≤ (p : ℝ) := by
        exact_mod_cast (hlogp ▸ Nat.pow_log_le_self 2 (Finset.mem_filter.mp hpP).2.ne_zero)
      have hlog_le : (k : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) :=
        (Real.log_pow 2 k).symm.trans_le (Real.log_le_log (by positivity) hpow_le)
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hpow_le hlog_le (by positivity) (by positivity))
    calc (∑ p ∈ B k, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))
        ≤ ((B k).card : ℝ) * (1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2))) :=
          (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (3 * (2 : ℝ) ^ k / (((k : ℝ) + 1) * Real.log 2)) *
            (1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2))) :=
          mul_le_mul_of_nonneg_right hcard_bd (by positivity)
      _ = (3 / Real.log 2 ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity, hlog2.ne', hk_pos.ne', hk1_pos.ne']
          ring
  have htele : ∑ k ∈ Finset.Icc K₁ K₂, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
      1 / (K₁ : ℝ) - 1 / ((K₂ : ℝ) + 1) := by
    have hfn : ∀ m : ℕ, K₁ ≤ m → ∑ k ∈ Finset.Icc K₁ m, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 / (K₁ : ℝ) - 1 / ((m : ℝ) + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
    exact hfn K₂ hK₁K₂
  have hsum_bd : (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) ≤
      (3 / Real.log 2 ^ 2) / (K₁ : ℝ) := by
    calc (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))
        ≤ ∑ p ∈ (Finset.Icc K₁ K₂).biUnion B, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ ↦
            div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p) (Real.log_natCast_nonneg p))
      _ = ∑ k ∈ Finset.Icc K₁ K₂, ∑ p ∈ B k, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.Icc K₁ K₂,
            (3 / Real.log 2 ^ 2) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum hblock
      _ = (3 / Real.log 2 ^ 2) * (1 / (K₁ : ℝ) - 1 / ((K₂ : ℝ) + 1)) := by
          rw [← Finset.mul_sum, htele]
      _ ≤ (3 / Real.log 2 ^ 2) / (K₁ : ℝ) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
            (sub_le_self (1 / (K₁ : ℝ)) (by positivity)) (by positivity)
  have hw_lt_pow : w < (2 : ℝ) ^ (K₁ + 1) :=
    (Nat.lt_floor_add_one w).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊w⌋₊)
  have hlogw_le : Real.log w ≤ 2 * (K₁ : ℝ) * Real.log 2 := by
    have h1 : Real.log w ≤ ((K₁ + 1 : ℕ) : ℝ) * Real.log 2 :=
      (Real.log_le_log (by linarith) hw_lt_pow.le).trans_eq (Real.log_pow 2 (K₁ + 1))
    have h2 : ((K₁ + 1 : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) := by exact_mod_cast (by omega : K₁ + 1 ≤ 2 * K₁)
    nlinarith
  have hK₁_inv : 1 / (K₁ : ℝ) ≤ 2 * Real.log 2 / Real.log w :=
    (div_le_div_iff₀ (Nat.cast_pos.mpr hK₁_pos) hlogw).mpr (by linarith)
  calc (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))
      ≤ (3 / Real.log 2 ^ 2) * (1 / (K₁ : ℝ)) := by simpa [div_eq_mul_inv] using hsum_bd
    _ ≤ (3 / Real.log 2 ^ 2) * (2 * Real.log 2 / Real.log w) :=
        mul_le_mul_of_nonneg_left hK₁_inv (by positivity)
    _ = (6 / Real.log 2) / Real.log w := by field_simp [hlog2.ne', hlogw.ne']; ring

/-- Two-prime sieve bound: for sufficiently large $N$ and real parameters $2 \le y$ and
$4y < z \le (\log N)^{1/2}$, the number of $n \in [1, N]$ NOT divisible by a pair of primes
$p_1, p_2 \in [y, z]$ with $4 p_1 < p_2$ is at most
$C \left(\frac{\log y}{\log z}\right)^{1/2} N$. -/
theorem exists_card_sdiff_two_primes_four_lt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ y z : ℝ,
      2 ≤ y → 4 * y < z → z ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) →
      (((@Finset.filter ℕ (fun n : ℕ ↦ ¬ ∃ p₁ p₂ : ℕ,
        p₁.Prime ∧ p₂.Prime ∧ y ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ z ∧
        y ≤ (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ z ∧ 4 * p₁ < p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n)
        (Classical.decPred _) (Finset.Icc 1 N)).card : ℝ)) ≤
        C * (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hS⟩ := exists_card_not_dvd_prime_Icc_real_le
  refine ⟨max 4 (C₀ * (1 + 24 / Real.log 2)), by positivity,
    Filter.Eventually.of_forall fun N y z hy hyz hzN ↦ ?_⟩
  set B : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ ¬ ∃ p₁ p₂ : ℕ,
    p₁.Prime ∧ p₂.Prime ∧ y ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ z ∧
    y ≤ (p₂ : ℝ) ∧ (p₂ : ℝ) ≤ z ∧ 4 * p₁ < p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n)
  rw [(congrArg (fun d ↦ @Finset.filter ℕ _ d (Finset.Icc 1 N)) (Subsingleton.elim _ _) :
    @Finset.filter ℕ _ (Classical.decPred _) (Finset.Icc 1 N) = B)]
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  by_cases hsmall : Real.log z ≤ 16 * Real.log y
  · have hsqrt : (1 / 4 : ℝ) ≤ (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have h16 : (1 / 4 : ℝ) = Real.sqrt (1 / 16 : ℝ) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact h16.trans_le (Real.sqrt_le_sqrt ((le_div_iff₀ hlogz).mpr (by linarith)))
    have hcard_le : (B.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    calc (B.card : ℝ) ≤ 4 * (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ max 4 (C₀ * (1 + 24 / Real.log 2)) *
            (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
          gcongr; exact le_max_left _ _
  · push Not at hsmall
    set w : ℝ := Real.exp (Real.sqrt (Real.log y * Real.log z))
    have hlogw_eq : Real.log w = Real.sqrt (Real.log y * Real.log z) := Real.log_exp _
    have hlogw_gt : 4 * Real.log y < Real.log w := by
      rw [hlogw_eq]
      exact (Real.sqrt_sq (by linarith)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
    have hlogw_lt : Real.log w < Real.log z := by
      rw [hlogw_eq]
      exact (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq hlogz.le)
    have hwz : w < z := (Real.log_lt_log_iff (Real.exp_pos _) (by linarith)).mp hlogw_lt
    have hy4_lt_w : y ^ 4 < w := by
      rw [← Real.exp_log (by positivity : 0 < y ^ 4), Real.log_pow]
      push_cast; dsimp [w]; exact Real.exp_lt_exp.mpr (hlogw_eq ▸ hlogw_gt)
    have h8y_lt_w : 8 * y < w := by
      have hfact : y ^ 4 - 8 * y = y * (y - 2) * (y ^ 2 + 2 * y + 4) := by ring
      have hnn : 0 ≤ y * (y - 2) * (y ^ 2 + 2 * y + 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have hw_ge_2 : 2 ≤ w := by linarith
    have hlogN_ge_z2 : z ^ 2 ≤ Real.log (N : ℝ) := by
      calc z ^ 2 ≤ ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hzN 2
        _ = Real.log (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_natCast_nonneg N)]; norm_num
    have hlogN_gt_64 : 64 < Real.log (N : ℝ) := by nlinarith
    have hN_pos : 0 < N := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hlogN_gt_64; norm_num at hlogN_gt_64
    have hlogN_le_N : Real.log (N : ℝ) ≤ (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hN_pos)).trans (by linarith)
    let B₀ : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦
      ∀ p : ℕ, p.Prime → w ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n)
    let P : Finset ℕ := (Finset.Icc ⌈w⌉₊ ⌊z⌋₊).filter Nat.Prime
    let Bp : ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 N).filter (fun n ↦
      p ∣ n ∧ ∀ p₁ : ℕ, p₁.Prime → y ≤ (p₁ : ℝ) → (p₁ : ℝ) ≤ (p : ℝ) / 4 - 1 → ¬ p₁ ∣ n)
    have hB_cover : B ⊆ B₀ ∪ P.biUnion Bp := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnotY⟩
      by_cases hdiv_w : ∀ p : ℕ, p.Prime → w ≤ (p : ℝ) → (p : ℝ) ≤ z → ¬ p ∣ n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, hdiv_w⟩)
      · push Not at hdiv_w; rcases hdiv_w with ⟨p, hp_pr, hwp, hpz, hpn⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.ceil_le.mpr hwp, (Nat.le_floor_iff (by linarith)).mpr hpz⟩, hp_pr⟩
        · refine Finset.mem_filter.mpr ⟨hnIcc, hpn, fun p₁ hp₁ hy₁ hp₁_le hp₁_dvd ↦ hnotY ?_⟩
          exact ⟨p₁, p, hp₁, hp_pr, hy₁, (hp₁_le.trans (by linarith)).trans hpz,
            (by linarith : y ≤ w).trans hwp, hpz,
            (by exact_mod_cast (by linarith : (4 * p₁ : ℝ) < p)), hp₁_dvd, hpn⟩
    have hB₀_bd : (B₀.card : ℝ) ≤ C₀ * (Real.log w / Real.log z) * (N : ℝ) := by
      simpa [B₀, Nat.floor_natCast, Finset.filter_congr_decidable] using
        hS (N : ℝ) w z hw_ge_2 hwz.le (by nlinarith)
    have hBp_bd : ∀ p ∈ P, (Bp p).card ≤ ((Finset.Icc 1 ⌊(N : ℝ) / (p : ℝ)⌋₊).filter (fun m ↦
        ∀ p₁ : ℕ, p₁.Prime → y ≤ (p₁ : ℝ) → (p₁ : ℝ) ≤ (p : ℝ) / 4 - 1 → ¬ p₁ ∣ m)).card :=
      fun p hp ↦ by
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
        refine Finset.card_le_card_of_injOn (· / p)
          (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
        · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hnIcc, hpn, havoid⟩
          rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
          have hpm_le : (p : ℝ) * ((n / p : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hpn).le.trans hnN
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpn) hp_pr.pos,
              (Nat.le_floor_iff (by positivity)).mpr
                ((le_div_iff₀ (Nat.cast_pos.mpr hp_pr.pos)).mpr (by linarith))⟩,
            fun p₁ hp₁ hy₁ hp₁_le hdiv ↦ havoid p₁ hp₁ hy₁ hp₁_le
              (hdiv.trans ⟨p, (Nat.div_mul_cancel hpn).symm⟩)⟩)
        · have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2.1
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2.1
          dsimp only at h
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h]
    have hBp_real : ∀ p ∈ P, ((Bp p).card : ℝ) ≤
        (4 * C₀ * Real.log y * (N : ℝ)) * ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) :=
      fun p hp ↦ by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp_lo, hp_hi⟩
        have hwp : w ≤ (p : ℝ) := Nat.ceil_le.mp hp_lo
        have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp hp_hi
        have hp_pos : (0 : ℝ) < p := by linarith
        set z' : ℝ := (p : ℝ) / 4 - 1
        have hz'_ge : (p : ℝ) / 8 ≤ z' := by dsimp [z']; linarith
        have hz'x : z' ≤ (N : ℝ) / (p : ℝ) := by
          have hp2 : (p : ℝ) ^ 2 ≤ (N : ℝ) :=
            (pow_le_pow_left₀ hp_pos.le hpz 2).trans (hlogN_ge_z2.trans hlogN_le_N)
          rw [le_div_iff₀ hp_pos]; dsimp [z']; nlinarith
        have hcard_le : ((Bp p).card : ℝ) ≤ C₀ * (Real.log y / Real.log z') * ((N : ℝ) / p) :=
          (Nat.cast_le.mpr (hBp_bd p hp)).trans
            (by simpa only [Finset.filter_congr_decidable] using
              hS ((N : ℝ) / p) y z' hy (by linarith) hz'x)
        have hlogz' : (1 / 4 : ℝ) * Real.log (p : ℝ) ≤ Real.log z' := by
          have h1 := Real.log_le_log (by linarith : (0 : ℝ) < p / 8) hz'_ge
          rw [Real.log_div hp_pos.ne' (by norm_num), show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
            Real.log_pow] at h1
          have h2 : 4 * Real.log 2 ≤ Real.log (p : ℝ) :=
            (Real.log_pow 2 4).symm.trans_le (Real.log_le_log (by norm_num) (by linarith))
          push_cast at h1 h2; linarith
        have hlog_inv : Real.log y / Real.log z' ≤ 4 * (Real.log y / Real.log (p : ℝ)) := by
          rw [show 4 * (Real.log y / Real.log (p : ℝ)) =
            Real.log y / ((1 / 4 : ℝ) * Real.log (p : ℝ)) by ring]
          exact div_le_div_of_nonneg_left hlogy.le
            (mul_pos (by norm_num) (Real.log_pos (by linarith))) hlogz'
        calc ((Bp p).card : ℝ)
            ≤ C₀ * (Real.log y / Real.log z') * ((N : ℝ) / p) := hcard_le
          _ ≤ C₀ * (4 * (Real.log y / Real.log (p : ℝ))) * ((N : ℝ) / p) := by gcongr
          _ = (4 * C₀ * Real.log y * (N : ℝ)) * ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by ring
    have hP_sum : ∑ p ∈ P, ((Bp p).card : ℝ) ≤
        (24 * C₀ / Real.log 2) * (Real.log y / Real.log w) * (N : ℝ) := by
      calc ∑ p ∈ P, ((Bp p).card : ℝ)
          ≤ (4 * C₀ * Real.log y * (N : ℝ)) *
              ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hBp_real
        _ ≤ (4 * C₀ * Real.log y * (N : ℝ)) * ((6 / Real.log 2) / Real.log w) :=
            mul_le_mul_of_nonneg_left (sum_prime_Icc_one_div_mul_log_le hw_ge_2 hwz.le)
              (by positivity)
        _ = (24 * C₀ / Real.log 2) * (Real.log y / Real.log w) * (N : ℝ) := by ring
    have hB_le : (B.card : ℝ) ≤ (B₀.card : ℝ) + ∑ p ∈ P, ((Bp p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hB_cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hratio1 : Real.log w / Real.log z = (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hlogy.le, hlogw_eq, Real.sqrt_mul hlogy.le]
      field_simp [hlogz.ne', (Real.sqrt_pos.mpr hlogz).ne']; rw [Real.sq_sqrt hlogz.le]
    have hratio2 : Real.log y / Real.log w = (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hlogy.le, hlogw_eq, Real.sqrt_mul hlogy.le]
      field_simp [hlogy.ne', hlogz.ne', (Real.sqrt_pos.mpr hlogy).ne',
        (Real.sqrt_pos.mpr hlogz).ne']
      rw [Real.sq_sqrt hlogy.le]
    calc (B.card : ℝ)
        ≤ C₀ * (Real.log w / Real.log z) * (N : ℝ) +
            (24 * C₀ / Real.log 2) * (Real.log y / Real.log w) * (N : ℝ) := by linarith
      _ = (C₀ * (1 + 24 / Real.log 2)) * (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
          rw [hratio1, hratio2]; ring
      _ ≤ max 4 (C₀ * (1 + 24 / Real.log 2)) *
            (Real.log y / Real.log z) ^ ((1 : ℝ) / 2) * (N : ℝ) := by gcongr; exact le_max_right _ _

end TwoPrimeSieve

/-! ### Part 3: Turán Normal-Order Estimates and Exceptional Sets -/
section TuranNormalOrder

/-- Turán's second-moment estimate for $\omega(n)$: there exists $C > 0$ such that for all
$M \ge 3$,
$\sum_{n=1}^M (\omega(n) - \log\log M)^2 \le C M \log\log M$. -/
theorem exists_sum_sq_omega_sub_log_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M →
      ∑ n ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log (M : ℝ))) ^ 2 ≤
        C * (M : ℝ) * Real.log (Real.log (M : ℝ)) := by
  have hlog3 : 1 < Real.log (3 : ℝ) := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hll3_pos : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3
  let K : ℝ := |EulerProduct.meisselMertensConstant| + 15 / Real.log 2
  refine ⟨102 + (102 * K + 2 * K ^ 2) / Real.log (Real.log (3 : ℝ)), by positivity, fun M hM ↦ ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
  have hllM_ge : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (M : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hM))
  let S : ℝ := ∑ p ∈ Nat.primesLE M, (1 / (p : ℝ))
  have htk := ArithmeticFunction.sum_sq_cardDistinctFactorsIn_sub_le Set.univ M
  simp only [ArithmeticFunction.cardDistinctFactorsIn_univ_eq_cardDistinctFactors,
    Set.indicator_univ] at htk
  have hm := EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hM2
  rw [Nat.floor_natCast, EulerProduct.filter_Icc_one_prime_eq_primesLE] at hm
  have hdiff_le : |S - Real.log (Real.log (M : ℝ))| ≤ K := by
    have hdiv : 15 / Real.log (M : ℝ) ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
        (Real.log_le_log zero_lt_two hM2)
    have h1 := abs_sub_le_iff.mp hm
    rw [abs_le]
    constructor <;> linarith [le_abs_self EulerProduct.meisselMertensConstant,
      neg_le_abs EulerProduct.meisselMertensConstant]
  have hS_le : S ≤ Real.log (Real.log (M : ℝ)) + K := by linarith [(abs_le.mp hdiff_le).2]
  have hdiff_sq : (S - Real.log (Real.log (M : ℝ))) ^ 2 ≤ K ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
  have hK_bd : 102 * K + 2 * K ^ 2 ≤
      ((102 * K + 2 * K ^ 2) / Real.log (Real.log (3 : ℝ))) * Real.log (Real.log (M : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hll3_pos]
    exact mul_le_mul_of_nonneg_left hllM_ge (by positivity)
  calc ∑ n ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log (M : ℝ))) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 M,
          (2 * ((ArithmeticFunction.cardDistinctFactors n : ℝ) - S) ^ 2 +
            2 * (S - Real.log (Real.log (M : ℝ))) ^ 2) := Finset.sum_le_sum fun n _ ↦ by
          nlinarith [sq_nonneg (((ArithmeticFunction.cardDistinctFactors n : ℝ) - S) -
            (S - Real.log (Real.log (M : ℝ))))]
    _ = 2 * (∑ n ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.cardDistinctFactors n : ℝ) - S) ^ 2) +
          2 * ((M : ℝ) * (S - Real.log (Real.log (M : ℝ))) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ 102 * (M : ℝ) * S + 2 * ((M : ℝ) * K ^ 2) := by
        have h1 : 2 * (∑ n ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.cardDistinctFactors n : ℝ) - S) ^ 2) ≤ 102 * (M : ℝ) * S := by
          linarith [htk]
        gcongr
    _ ≤ 102 * (M : ℝ) * (Real.log (Real.log (M : ℝ)) + K) + 2 * ((M : ℝ) * K ^ 2) := by gcongr
    _ = 102 * (M : ℝ) * Real.log (Real.log (M : ℝ)) + (M : ℝ) * (102 * K + 2 * K ^ 2) := by ring
    _ ≤ 102 * (M : ℝ) * Real.log (Real.log (M : ℝ)) +
          (M : ℝ) * (((102 * K + 2 * K ^ 2) / Real.log (Real.log (3 : ℝ))) *
            Real.log (Real.log (M : ℝ))) := by gcongr
    _ = (102 + (102 * K + 2 * K ^ 2) / Real.log (Real.log (3 : ℝ))) * (M : ℝ) *
          Real.log (Real.log (M : ℝ)) := by ring

/-- Turán normal-order exceptional-set bound on $[1, N]$: the number of $n \in [1, N]$ with
$\omega(n) < \frac{99}{100} \log\log N$ or $\frac{101}{100} \log\log N \le \omega(n)$ is at most
$C N / \log\log N$. -/
theorem exists_card_omega_bad_Icc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Icc 1 N).filter (fun n ↦
        (ArithmeticFunction.cardDistinctFactors n : ℝ) <
          (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ∨
        (101 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ))).card : ℝ) ≤
        C * (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C₀, hC₀, htur⟩ := exists_sum_sq_omega_sub_log_log_le
  refine ⟨10000 * C₀, by positivity, (Filter.eventually_ge_atTop 3).mono fun N hN ↦ ?_⟩
  set L : ℝ := Real.log (Real.log (N : ℝ))
  have hlog3 : 1 < Real.log (3 : ℝ) := (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hL_pos : 0 < L := (Real.log_pos hlog3).trans_le
    (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hN)))
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
    (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))
  have hpt : ∀ n ∈ S, (1 / 100 * L) ^ 2 ≤
      ((ArithmeticFunction.cardDistinctFactors n : ℝ) - L) ^ 2 := fun n hn ↦ by
    rcases (Finset.mem_filter.mp hn).2 with hlo | hhi
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 / 100 * L ≤
        L - (ArithmeticFunction.cardDistinctFactors n : ℝ)) 2).trans_eq (by ring)
    · exact pow_le_pow_left₀ (by positivity) (by linarith : 1 / 100 * L ≤
        (ArithmeticFunction.cardDistinctFactors n : ℝ) - L) 2
  have hsum_le : (S.card : ℝ) * (1 / 100 * L) ^ 2 ≤ C₀ * (N : ℝ) * L :=
    (by rw [Finset.sum_const, nsmul_eq_mul] :
        (S.card : ℝ) * (1 / 100 * L) ^ 2 = ∑ _n ∈ S, (1 / 100 * L) ^ 2).trans_le
      ((Finset.sum_le_sum hpt).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          sq_nonneg _).trans (htur N hN)))
  rw [le_div_iff₀ hL_pos]
  nlinarith [sq_pos_of_pos hL_pos]

/-- Dyadic-interval Turán exceptional-set bound on $[x, 2x)$: when $1 < x$,
$\frac{995}{1000} \log\log N \le \log\log x$, and $x \le N$, the number of $n \in [x, 2x)$ with
$\omega(n) < \frac{99}{100} \log\log N$ or $\frac{101}{100} \log\log N \le \omega(n)$ is at most
$C x / \log\log N$. -/
theorem exists_card_omega_bad_Ico_real_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ x : ℝ, 1 < x →
      (995 / 1000 : ℝ) * Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log x) →
      x ≤ (N : ℝ) →
      (((Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter (fun n ↦
        (ArithmeticFunction.cardDistinctFactors n : ℝ) <
          (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ∨
        (101 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ))).card : ℝ) ≤
        C * x / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C₀, hC₀, htur⟩ := exists_sum_sq_omega_sub_log_log_le
  refine ⟨160000 * C₀, by positivity, ?_⟩
  have hll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 4, hll_top.eventually_ge_atTop 1000]
    with N hN hL1000 x hx1 hx_ll hxN
  set L : ℝ := Real.log (Real.log (N : ℝ))
  have hL_pos : 0 < L := by linarith
  have hlogx_gt : Real.exp (995 : ℝ) ≤ Real.log x :=
    (Real.exp_le_exp.mpr (by linarith : (995 : ℝ) ≤ Real.log (Real.log x))).trans_eq
      (Real.exp_log (Real.log_pos hx1))
  have hx_ge4 : 4 ≤ x := by
    have hlog4 : Real.log 4 < Real.exp 995 := by
      have h1 : Real.log (4 : ℝ) ≤ 4 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith [Real.add_one_lt_exp (by norm_num : (995 : ℝ) ≠ 0)]
    exact (Real.log_le_log_iff (by norm_num) (by linarith)).mp (by linarith)
  set M : ℕ := ⌊2 * x⌋₊
  have hM_ge3 : 3 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hx_le_M : x ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (2 * x)]
  have hM_le_2x : (M : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hLM_lo : (995 / 1000 : ℝ) * L ≤ Real.log (Real.log (M : ℝ)) :=
    hx_ll.trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlogx_gt)
      (Real.log_le_log (by linarith) hx_le_M))
  have hLM_hi : Real.log (Real.log (M : ℝ)) ≤ (1002 / 1000 : ℝ) * L := by
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by nlinarith)).trans_eq
        (Real.log_pow (N : ℝ) 2)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have h1 := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < M))) hlogM_le
    rw [Real.log_mul two_ne_zero hlogN_pos.ne'] at h1
    linarith [Real.log_two_lt_d9]
  set LM : ℝ := Real.log (Real.log (M : ℝ))
  set S : Finset ℕ := (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter (fun n ↦
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
    (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))
  have hS_sub : S ⊆ Finset.Icc 1 M := fun n hn ↦ by
    have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_ceil_iff.mpr (by linarith)).trans hIco.1,
      (Nat.le_floor_iff (by linarith)).mpr (Nat.lt_ceil.mp hIco.2).le⟩
  have hpt : ∀ n ∈ S, (5 / 1000 * L) ^ 2 ≤
      ((ArithmeticFunction.cardDistinctFactors n : ℝ) - LM) ^ 2 := fun n hn ↦ by
    rcases (Finset.mem_filter.mp hn).2 with hlo | hhi
    · exact (pow_le_pow_left₀ (by positivity) (by dsimp [LM]; linarith :
        5 / 1000 * L ≤ LM - (ArithmeticFunction.cardDistinctFactors n : ℝ)) 2).trans_eq (by ring)
    · exact pow_le_pow_left₀ (by positivity) (by dsimp [LM]; linarith :
        5 / 1000 * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ) - LM) 2
  have hsum_le : (S.card : ℝ) * (5 / 1000 * L) ^ 2 ≤ C₀ * (M : ℝ) * LM :=
    (by rw [Finset.sum_const, nsmul_eq_mul] :
        (S.card : ℝ) * (5 / 1000 * L) ^ 2 = ∑ _n ∈ S, (5 / 1000 * L) ^ 2).trans_le
      ((Finset.sum_le_sum hpt).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _).trans
          (htur M hM_ge3)))
  have hrhs_le : C₀ * (M : ℝ) * LM ≤ C₀ * (2 * x) * (2 * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hM_le_2x hC₀.le) (by dsimp [LM]; linarith)
      (by dsimp [LM]; linarith) (by positivity)
  rw [le_div_iff₀ hL_pos]
  nlinarith [sq_pos_of_pos hL_pos]

/-- Harmonic sum bound over the $\omega$-exceptional set on $[\exp(\sqrt{\log N}), N]$:
$\sum_{n \in Y \cap [\exp(\sqrt{\log N}), N]} \frac{1}{n} \le C \frac{\log N}{\log\log N}$. -/
theorem eventually_sum_rec_omega_bad_Icc_exp_sqrt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (recSum ((Finset.Icc ⌈Real.exp (Real.sqrt (Real.log (N : ℝ)))⌉₊ N).filter (fun n ↦
        (ArithmeticFunction.cardDistinctFactors n : ℝ) <
          (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ∨
        (101 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ))) : ℝ) ≤
        C * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨C₀, hC₀, hico⟩ := exists_card_omega_bad_Ico_real_le
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlll : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (Real.log (N : ℝ))) ≤ (5 / 1000 : ℝ) * Real.log (Real.log (N : ℝ)) := by
    filter_upwards [hll_top.eventually_ge_atTop 1000000] with N hL
    have hL_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 1000000))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
    have hlog1e6 : Real.log (1000000 : ℝ) ≤ 20 := by
      have h := Real.log_le_log (by norm_num) (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20)
      rw [Real.log_pow] at h; push_cast at h; linarith [Real.log_two_lt_d9]
    linarith
  refine ⟨2 + 2 * C₀ / Real.log 2, by positivity, ?_⟩
  filter_upwards [hico, hll_top.eventually_ge_atTop 16, hlll, Filter.eventually_ge_atTop 4,
    hlog_top.eventually_ge_atTop 16] with N hicoN hL16 hlllN hN4 hlogN16
  set L : ℝ := Real.log (Real.log (N : ℝ))
  have hL_pos : 0 < L := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set Y : Finset ℕ := (Finset.Icc ⌈Real.exp (Real.sqrt (Real.log (N : ℝ)))⌉₊ N).filter (fun n ↦
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
    (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))
  set X₀ : ℝ := Real.exp (Real.log (N : ℝ) / L)
  have hX₀_pos : 0 < X₀ := Real.exp_pos _
  have hX₀_ge1 : 1 ≤ X₀ := Real.one_le_exp (div_nonneg hlogN_pos.le hL_pos.le)
  have hX₀_le_N : X₀ ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_self hlogN_pos.le (by linarith))).trans_eq
      (Real.exp_log (by positivity))
  let Y₁ : Finset ℕ := Y.filter (· ≤ ⌊X₀⌋₊)
  let Y₂ : Finset ℕ := Y.filter (fun n ↦ ¬ n ≤ ⌊X₀⌋₊)
  have hY_split : (recSum Y : ℝ) = (recSum Y₁ : ℝ) + (recSum Y₂ : ℝ) := by
    have hq : recSum Y = recSum Y₁ + recSum Y₂ := by
      conv_lhs => rw [← Finset.filter_union_filter_not_eq (· ≤ ⌊X₀⌋₊) Y]
      exact recSum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)
    exact_mod_cast hq
  have hY₁_bd : (recSum Y₁ : ℝ) ≤ 2 * (Real.log (N : ℝ) / L) := by
    have hY₁_sub : Y₁ ⊆ Finset.Icc 1 ⌊X₀⌋₊ := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnY, hnX₀⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.one_le_ceil_iff.mpr (Real.exp_pos _)).trans
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hnY).1).1, hnX₀⟩
    have hrec_le : (recSum Y₁ : ℝ) ≤ (recSum (Finset.Icc 1 ⌊X₀⌋₊) : ℝ) := by
      exact_mod_cast recSum_mono hY₁_sub
    have hlog_fl : Real.log ((⌊X₀⌋₊ : ℝ)) ≤ Real.log X₀ :=
      Real.log_le_log (by exact_mod_cast Nat.le_floor (by exact_mod_cast hX₀_ge1))
        (Nat.floor_le (by linarith))
    have hlog_X₀ : Real.log X₀ = Real.log (N : ℝ) / L := Real.log_exp _
    have hdiv_ge1 : 1 ≤ Real.log (N : ℝ) / L :=
      (one_le_div hL_pos).mpr (log_le_sqrt_of_pos hlogN_pos |>.trans
        (by nlinarith [Real.le_sqrt_of_sq_le (by linarith : (4 : ℝ) ^ 2 ≤ Real.log (N : ℝ)),
          Real.mul_self_sqrt hlogN_pos.le]))
    linarith [cast_recSum_Icc_one_le ⌊X₀⌋₊]
  set K : ℕ := ⌊Real.log ((N : ℝ) / X₀) / Real.log 2⌋₊
  let D : ℕ → Finset ℕ := fun k ↦
    Y₂.filter (fun n ↦ ⌈(2 : ℝ) ^ k * X₀⌉₊ ≤ n ∧ n < ⌈2 * ((2 : ℝ) ^ k * X₀)⌉₊)
  have hY₂_cover : Y₂ ⊆ (Finset.range (K + 1)).biUnion D := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnY, hn_gt⟩
    have hn_le_N : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnY).1).2
    have hX₀_lt_n : X₀ < (n : ℝ) :=
      (Nat.lt_floor_add_one X₀).trans_le (mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hn_gt))
    have hn_pos : (0 : ℝ) < n := hX₀_pos.trans hX₀_lt_n
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set k : ℕ := ⌊Real.log ((n : ℝ) / X₀) / Real.log 2⌋₊
    have hk_le : k ≤ K := Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (by exact_mod_cast hn_le_N) hX₀_pos.le)) hlog2.le)
    have hk_lo : (2 : ℝ) ^ k ≤ (n : ℝ) / X₀ := by
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / X₀) := (le_div_iff₀ hlog2).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hX₀_pos).mpr hX₀_lt_n.le))
          hlog2.le))
      rw [← Real.log_pow 2 k] at h1
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp (by simpa using h1)
    have hk_hi : (n : ℝ) / X₀ < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.log ((n : ℝ) / X₀) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
      rw [← Real.log_pow 2 (k + 1)] at h1
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by simpa using h1)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hn, Nat.ceil_le.mpr ((le_div_iff₀ hX₀_pos).mp hk_lo),
        Nat.lt_ceil.mpr (by
          rw [show 2 * ((2 : ℝ) ^ k * X₀) = (2 : ℝ) ^ (k + 1) * X₀ by rw [pow_succ]; ring]
          exact (div_lt_iff₀ hX₀_pos).mp hk_hi)⟩⟩
  have hD_disj : ((Finset.range (K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun n hna hnb ↦ ?_
    have ha := (Finset.mem_filter.mp hna).2
    have hb := (Finset.mem_filter.mp hnb).2
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have h1 : (n : ℝ) < 2 * ((2 : ℝ) ^ a * X₀) := Nat.lt_ceil.mp ha.2
      have h2 : (2 : ℝ) ^ b * X₀ ≤ (n : ℝ) := Nat.ceil_le.mp hb.1
      have h3 : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := mod_cast Nat.pow_le_pow_right two_pos hlt
      rw [show 2 * ((2 : ℝ) ^ a * X₀) = (2 : ℝ) ^ (a + 1) * X₀ by rw [pow_succ]; ring] at h1
      nlinarith
    · have h1 : (n : ℝ) < 2 * ((2 : ℝ) ^ b * X₀) := Nat.lt_ceil.mp hb.2
      have h2 : (2 : ℝ) ^ a * X₀ ≤ (n : ℝ) := Nat.ceil_le.mp ha.1
      have h3 : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := mod_cast Nat.pow_le_pow_right two_pos hlt
      rw [show 2 * ((2 : ℝ) ^ b * X₀) = (2 : ℝ) ^ (b + 1) * X₀ by rw [pow_succ]; ring] at h1
      nlinarith
  have hD_bd : ∀ k ∈ Finset.range (K + 1), (recSum (D k) : ℝ) ≤ C₀ / L := fun k _ ↦ by
    set xk : ℝ := (2 : ℝ) ^ k * X₀
    have hxk_ge : X₀ ≤ xk := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two; dsimp [xk]; nlinarith
    have hdiv_gt1 : 1 < Real.log (N : ℝ) / L :=
      (lt_div_iff₀ hL_pos).mpr (by
        have := log_le_sqrt_of_pos hlogN_pos
        have := Real.le_sqrt_of_sq_le (by linarith : (4 : ℝ) ^ 2 ≤ Real.log (N : ℝ))
        have := Real.mul_self_sqrt hlogN_pos.le
        nlinarith)
    have hX₀_gt1 : 1 < X₀ := Real.one_lt_exp_iff.mpr (by linarith)
    by_cases hN_lt : (N : ℝ) < xk
    · have hD_empty : D k = ∅ := by
        ext n; simp only [Finset.notMem_empty, iff_false]
        intro hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.1.1.1.2
        have hxn : xk ≤ (n : ℝ) := Nat.ceil_le.mp hn.2.1
        linarith
      rw [hD_empty, recSum_empty, Rat.cast_zero]; positivity
    · have hxk_le : xk ≤ (N : ℝ) := not_lt.mp hN_lt
      have hll_xk : (995 / 1000 : ℝ) * L ≤ Real.log (Real.log xk) := by
        have h1 := Real.log_le_log (by positivity)
          ((Real.log_exp _).symm.trans_le (Real.log_le_log hX₀_pos hxk_ge))
        rw [Real.log_div hlogN_pos.ne' hL_pos.ne'] at h1; linarith
      have hsub_D : D k ⊆ (Finset.Ico ⌈xk⌉₊ ⌈2 * xk⌉₊).filter (fun n ↦
          (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
          (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ)) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnY₂, hlo, hhi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hnY₂).1).2⟩
      have hcard_D1 : ((D k).card : ℝ) ≤ (((Finset.Ico ⌈xk⌉₊ ⌈2 * xk⌉₊).filter (fun n ↦
          (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
          (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_D
      have hcard_D : ((D k).card : ℝ) ≤ C₀ * xk / L :=
        hcard_D1.trans (hicoN xk (by linarith) hll_xk hxk_le)
      have hxk_pos : 0 < xk := by positivity
      calc (recSum (D k) : ℝ) = ∑ n ∈ D k, (1 / (n : ℝ)) := cast_recSum _
        _ ≤ ((D k).card : ℝ) / xk := by
            rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun n hn ↦
              one_div_le_one_div_of_le hxk_pos (Nat.ceil_le.mp (Finset.mem_filter.mp hn).2.1)
        _ ≤ (C₀ * xk / L) / xk := div_le_div_of_nonneg_right hcard_D hxk_pos.le
        _ = C₀ / L := by field_simp [hxk_pos.ne']
  have hK_le : (K : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hK_bd : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div (by positivity)).mpr hX₀_le_N))
        hlog2.le)).trans (div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (div_le_self (Nat.cast_nonneg N) hX₀_ge1)) hlog2.le)
    have h1 : 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
      (one_le_div hlog2).mpr ((Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 4)).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hN4)))
    linarith
  have hY₂_bd : (recSum Y₂ : ℝ) ≤ (2 * C₀ / Real.log 2) * (Real.log (N : ℝ) / L) := by
    have hsub : (recSum Y₂ : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), (recSum (D k) : ℝ) := by
      have h1 : (recSum Y₂ : ℝ) ≤ (recSum ((Finset.range (K + 1)).biUnion D) : ℝ) := by
        exact_mod_cast recSum_mono hY₂_cover
      rw [cast_recSum, cast_recSum, Finset.sum_biUnion hD_disj] at h1
      have h2 : ∑ k ∈ Finset.range (K + 1), ∑ n ∈ D k, (1 / (n : ℝ)) =
          ∑ k ∈ Finset.range (K + 1), (recSum (D k) : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ (cast_recSum _).symm
      rw [cast_recSum]
      exact h1.trans_eq h2
    calc (recSum Y₂ : ℝ)
        ≤ ∑ _k ∈ Finset.range (K + 1), (C₀ / L) := hsub.trans (Finset.sum_le_sum hD_bd)
      _ = ((K : ℝ) + 1) * (C₀ / L) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * (Real.log (N : ℝ) / Real.log 2)) * (C₀ / L) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (2 * C₀ / Real.log 2) * (Real.log (N : ℝ) / L) := by ring
  have hcomb : (recSum Y : ℝ) ≤ (2 + 2 * C₀ / Real.log 2) * (Real.log (N : ℝ) / L) := by linarith
  simpa only [mul_div_assoc] using hcomb

/-- Formal refutation of the intermediate $\exp(\sqrt{\log N})$ Turán claim on line 224 of
`main.tex` (`arXiv:2112.03726v2`): no constant $C > 0$ makes
$|\{n \in [x, 2x) : \omega(n) < \frac{99}{100}\log\log N \lor
\frac{101}{100}\log\log N \le \omega(n)\}| \le C x / \log\log N$ hold for all large $N$ and all
$\exp(\sqrt{\log N}) \le x \le N$, because at $x = \exp(\sqrt{\log N})$ almost all integers in
$[x, 2x)$ have $\omega(n) \approx \frac{1}{2}\log\log N < \frac{99}{100}\log\log N$. -/
theorem not_exists_card_omega_bad_Ico_real_exp_sqrt_le :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ x : ℝ,
      Real.exp (Real.sqrt (Real.log (N : ℝ))) ≤ x → x ≤ (N : ℝ) →
      (((Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter (fun n ↦
        (ArithmeticFunction.cardDistinctFactors n : ℝ) <
          (99 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ∨
        (101 / 100 : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          (ArithmeticFunction.cardDistinctFactors n : ℝ))).card : ℝ) ≤
        C * x / Real.log (Real.log (N : ℝ)) := by
  rintro ⟨C, hC, hev⟩
  obtain ⟨C₀, hC₀, htur⟩ := exists_sum_sq_omega_sub_log_log_le
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hsqrt_le_half_log : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (Real.log (N : ℝ)) + Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    filter_upwards [hlog_top.eventually_ge_atTop 100] with N hlogN
    have h10 : 10 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ Real.log (N : ℝ))
    linarith [Real.log_two_lt_d9, (by nlinarith : Real.sqrt (Real.log (N : ℝ)) ≤
      (1 / 10 : ℝ) * Real.log (N : ℝ))]
  obtain ⟨N, ⟨⟨hN_ev, hN_sqrt⟩, hN_L⟩, hN_log⟩ := (((hev.and hsqrt_le_half_log).and
    (hll_top.eventually_ge_atTop (max 100 (max (4 * C + 1) (200 * C₀ + 1))))).and
    (hlog_top.eventually_ge_atTop 100)).exists
  set L : ℝ := Real.log (Real.log (N : ℝ))
  have hL100 : 100 ≤ L := le_trans (le_max_left _ _) hN_L
  have hL4C : 4 * C + 1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_L)
  have hL200 : 200 * C₀ + 1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_L)
  have hL_pos : 0 < L := by linarith
  set x : ℝ := Real.exp (Real.sqrt (Real.log (N : ℝ)))
  have hx_ge4 : 4 ≤ x := by
    have h1 : 10 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h4 : (4 : ℝ) ≤ Real.exp 10 := by
      linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)]
    exact h4.trans (Real.exp_le_exp.mpr h1)
  have hx_le_N : x ≤ (N : ℝ) := by
    have hN_pos : (0 : ℝ) < N := by
      by_contra! h0
      have : N = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg N)
      subst this; norm_num at hN_log
    exact (Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9] :
      Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ))).trans_eq (Real.exp_log hN_pos)
  have hbound := hN_ev x le_rfl hx_le_N
  set M : ℕ := ⌊2 * x⌋₊
  have hM_ge3 : 3 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hM_le_2x : (M : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hLM_le : Real.log (Real.log (M : ℝ)) ≤ (3 / 4 : ℝ) * L := by
    have h10 : 10 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hlog2x : Real.log (2 * x) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      linarith [Real.log_two_lt_d9]
    have hlogM_le := (Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le_2x).trans hlog2x
    have h1 := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < M))) hlogM_le
    rw [Real.log_mul two_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne',
      Real.log_sqrt (by linarith)] at h1
    linarith [Real.log_two_lt_d9]
  set Good : Finset ℕ := (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter (fun n ↦
    (99 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ) ∧
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (101 / 100 : ℝ) * L)
  set Bad : Finset ℕ := (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter (fun n ↦
    (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
    (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ))
  have hsplit : (Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).card ≤ Bad.card + Good.card := by
    refine (Finset.card_le_card fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
    by_cases hbad : (ArithmeticFunction.cardDistinctFactors n : ℝ) < (99 / 100 : ℝ) * L ∨
        (101 / 100 : ℝ) * L ≤ (ArithmeticFunction.cardDistinctFactors n : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hbad⟩)
    · push Not at hbad; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hbad.1, hbad.2⟩)
  have hGood_sub : Good ⊆ Finset.Icc 1 M := fun n hn ↦ by
    have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_ceil_iff.mpr (by linarith)).trans hIco.1,
      (Nat.le_floor_iff (by linarith)).mpr (Nat.lt_ceil.mp hIco.2).le⟩
  have hGood_bd : (Good.card : ℝ) ≤ x / 4 := by
    set LM : ℝ := Real.log (Real.log (M : ℝ))
    have hLM_pos : 0 < LM := (Real.log_pos ((Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)))).trans_le
      (Real.log_le_log (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
        (Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge3)))
    have hsum : (Good.card : ℝ) * (24 / 100 * L) ^ 2 ≤ C₀ * (M : ℝ) * LM :=
      (by rw [Finset.sum_const, nsmul_eq_mul] :
          (Good.card : ℝ) * (24 / 100 * L) ^ 2 = ∑ _n ∈ Good, (24 / 100 * L) ^ 2).trans_le
        ((Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (by positivity)
          (by
            have := (Finset.mem_filter.mp hn).2.1
            change 24 / 100 * L ≤ _ - LM
            linarith) 2).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg hGood_sub fun _ _ _ ↦ sq_nonneg _).trans
            (htur M hM_ge3)))
    have hrhs : C₀ * (M : ℝ) * LM ≤ C₀ * (2 * x) * L :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_le_2x hC₀.le)
        (by dsimp [LM]; linarith) hLM_pos.le (by positivity)
    have hcomb : (Good.card : ℝ) * ((24 / 100 : ℝ) ^ 2 * L) ≤ 2 * C₀ * x :=
      (mul_le_mul_iff_left₀ hL_pos).mp (by
        have : (Good.card : ℝ) * (24 / 100 * L) ^ 2 =
            ((Good.card : ℝ) * ((24 / 100 : ℝ) ^ 2 * L)) * L := by ring
        linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) Good.card]
  have hIco_ge : x / 2 ≤ ((Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).card : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith))]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x), Nat.le_ceil (2 * x)]
  have hBad_lt : C * x / L < x / 4 := (div_lt_iff₀ hL_pos).mpr (by nlinarith)
  have hsplitR : ((Finset.Ico ⌈x⌉₊ ⌈2 * x⌉₊).card : ℝ) ≤ (Bad.card : ℝ) + (Good.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

end TuranNormalOrder

/-! ### Part 4: Appendix A — Pomerance's Lower Bound on $\lambda(N)$ -/
section PomeranceLowerBound

/-- Pomerance's extremal unit-fraction-avoiding set: integers $n \in [1, N]$ whose largest prime
factor $p$ satisfies $C n < p \log p$. -/
noncomputable def pomeranceSet (C : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) N).filter (fun n : ℕ ↦
    ∃ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) ∧ C * (n : ℝ) < (p : ℝ) * Real.log (p : ℝ))

/-- Defining equation for `pomeranceSet`. -/
lemma pomeranceSet_def (C : ℝ) (N : ℕ) :
    pomeranceSet C N = (Finset.Icc (1 : ℕ) N).filter (fun n : ℕ ↦
      ∃ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) ∧
        C * (n : ℝ) < (p : ℝ) * Real.log (p : ℝ)) := by rfl

/-- Membership characterization for `pomeranceSet C N`. -/
@[simp, grind =] lemma mem_pomeranceSet {C : ℝ} {N n : ℕ} :
    n ∈ pomeranceSet C N ↔ (1 ≤ n ∧ n ≤ N) ∧
      ∃ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) ∧
        C * (n : ℝ) < (p : ℝ) * Real.log (p : ℝ) := by
  rw [pomeranceSet_def, Finset.mem_filter, Finset.mem_Icc]

/-- For every $N \in \mathbb{N}$, `pomeranceSet 3 N` contains no subset with reciprocal sum $1$. -/
theorem not_hasUnitFracSubset_pomeranceSet (N : ℕ) :
    ¬ HasUnitFracSubset (pomeranceSet 3 N) := by
  rw [hasUnitFracSubset_iff]
  rintro ⟨S, hSA, hS1⟩
  have hSne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty.mp h0, recSum_empty] at hS1; norm_num at hS1
  have hS_ge2 : ∀ n ∈ S, 2 ≤ n := fun n hn ↦ by
    obtain ⟨hn1, p, hp, _, _⟩ := mem_pomeranceSet.mp (hSA hn)
    exact (Nat.prime_of_mem_primeFactors hp).two_le.trans
      (Nat.le_of_dvd hn1.1 (Nat.dvd_of_mem_primeFactors hp))
  let P : Finset ℕ := S.biUnion Nat.primeFactors
  have hP_ne : P.Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hSne; obtain ⟨_, p₀, hp₀, _, _⟩ := mem_pomeranceSet.mp (hSA hn₀)
    exact ⟨p₀, Finset.mem_biUnion.mpr ⟨n₀, hn₀, hp₀⟩⟩
  set p : ℕ := P.max' hP_ne
  obtain ⟨n₀, hn₀S, hp_n₀⟩ := Finset.mem_biUnion.mp (Finset.max'_mem P hP_ne)
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_n₀
  have hp_max : ∀ n ∈ S, ∀ q ∈ n.primeFactors, q ≤ p := fun n hn q hq ↦
    Finset.le_max' P q (Finset.mem_biUnion.mpr ⟨n, hn, hq⟩)
  let S₁ : Finset ℕ := S.filter (p ∣ ·)
  let S₂ : Finset ℕ := S.filter (fun n ↦ ¬ p ∣ n)
  have hS₁_ne : S₁.Nonempty :=
    ⟨n₀, Finset.mem_filter.mpr ⟨hn₀S, Nat.dvd_of_mem_primeFactors hp_n₀⟩⟩
  have hrec_split : recSum S₁ + recSum S₂ = 1 := by
    rw [← recSum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq (p ∣ ·) S, hS1]
  have hS₁_ineq : ∀ n ∈ S₁, 3 * (n : ℝ) < (p : ℝ) * Real.log (p : ℝ) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnS, hpn⟩
    obtain ⟨_, p', hp', hp'_max, hbd⟩ := mem_pomeranceSet.mp (hSA hnS)
    have hp_in_n : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_pr, hpn, Nat.ne_of_gt (by have := hS_ge2 n hnS; omega)⟩
    rwa [← le_antisymm (hp_max n hnS p' hp') (hp'_max p hp_in_n)]
  let M : Finset ℕ := S₁.image (· / p)
  have hM_ne : M.Nonempty := hS₁_ne.image _
  set m_max : ℕ := M.max' hM_ne
  obtain ⟨n_max, hn_max_S₁, hm_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem M hM_ne)
  have hn_max_mul : p * m_max = n_max := by
    have hm_eq : n_max / p = m_max := hm_max_eq
    rw [← hm_eq]; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn_max_S₁).2
  have hm_max_bd : 3 * (m_max : ℝ) < Real.log (p : ℝ) := by
    have h := hS₁_ineq n_max hn_max_S₁
    rw [← hn_max_mul, Nat.cast_mul] at h
    nlinarith [(Nat.cast_pos (α := ℝ)).mpr hp_pr.pos]
  set L : ℕ := Nat.lcmUpto m_max
  have hL_pos : 0 < L := Nat.lcmUpto_pos m_max
  have hm_range : ∀ m ∈ M, 1 ≤ m ∧ m ≤ m_max := fun m hm ↦ by
    obtain ⟨n, hnS₁, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by have := hS_ge2 n (Finset.mem_filter.mp hnS₁).1; omega)
      (Finset.mem_filter.mp hnS₁).2) hp_pr.pos, Finset.le_max' M (n / p) hm⟩
  have hm_dvd_L : ∀ m ∈ M, m ∣ L := fun m hm ↦
    Finset.dvd_lcm (Finset.mem_Icc.mpr (hm_range m hm))
  let c : ℕ := ∑ m ∈ M, L / m
  have hc_pos : 0 < c := by
    obtain ⟨m₀, hm₀⟩ := hM_ne
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd hL_pos (hm_dvd_L m₀ hm₀)) (hm_range m₀ hm₀).1)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₀)
  have hrecM : recSum M = (c : ℚ) / (L : ℚ) := by
    dsimp [c]; rw [recSum_def, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hm_range m hm).1; omega)
    have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hmul : ((L / m : ℕ) : ℚ) * (m : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hm_dvd_L m hm)
    field_simp [hm0, hL0]; linarith
  have hrecS₁ : recSum S₁ = (c : ℚ) / ((p : ℚ) * (L : ℚ)) := by
    have hinj : Set.InjOn (· / p) (S₁ : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
      dsimp only at heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
    have hsum : recSum S₁ = (p : ℚ)⁻¹ * recSum M := by
      rw [recSum_def, recSum_def, Finset.mul_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hpn := (Finset.mem_filter.mp hn).2
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
      have hdiv0 : ((n / p : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd
          (Nat.zero_lt_of_lt (hS_ge2 n (Finset.mem_filter.mp hn).1)) hpn) hp_pr.pos).ne'
      have hmul : ((p * (n / p) : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hpn
      rw [← hmul, Nat.cast_mul]; field_simp [hp0, hdiv0]
    rw [hsum, hrecM]; ring
  let b : ℕ := ∏ n ∈ S₂, n
  have hb_pos : 0 < b := Finset.prod_pos fun n hn ↦
    lt_of_lt_of_le (by decide) (hS_ge2 n (Finset.mem_filter.mp hn).1)
  have hp_not_dvd_b : ¬ p ∣ b := hp_pr.coprime_iff_not_dvd.mp
    (Nat.Coprime.prod_right fun _ hn ↦ hp_pr.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hn).2)
  let a_num : ℕ := ∑ n ∈ S₂, b / n
  have hrecS₂ : recSum S₂ = (a_num : ℚ) / (b : ℚ) := by
    dsimp [a_num]; rw [recSum_def, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (by have := hS_ge2 n (Finset.mem_filter.mp hn).1; omega)
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hmul : ((b / n : ℕ) : ℚ) * (n : ℚ) = (b : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem id hn)
    field_simp [hn0, hb0]; linarith
  have ha_num_le : a_num ≤ b := by
    have hle1 : recSum S₂ ≤ 1 := by linarith [recSum_nonneg S₁]
    exact_mod_cast (div_le_one (Nat.cast_pos.mpr hb_pos)).mp (hrecS₂ ▸ hle1)
  have hnat_eq : b * c = p * (b - a_num) * L := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    have hL0 : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hS₁_eq : (c : ℚ) / ((p : ℚ) * (L : ℚ)) = ((b - a_num : ℕ) : ℚ) / (b : ℚ) := by
      have ha_cast : ((b - a_num : ℕ) : ℚ) = (b : ℚ) - (a_num : ℚ) := Nat.cast_sub ha_num_le
      rw [← hrecS₁, ha_cast, sub_div, div_self hb0, ← hrecS₂]; linarith
    have hq : (b : ℚ) * (c : ℚ) = (p : ℚ) * ((b - a_num : ℕ) : ℚ) * (L : ℚ) := by
      rw [div_eq_div_iff (mul_ne_zero hp0 hL0) hb0] at hS₁_eq; linarith
    exact_mod_cast hq
  have hp_le_c : p ≤ c := Nat.le_of_dvd hc_pos
    ((hp_pr.dvd_mul.mp (hnat_eq ▸ ⟨(b - a_num) * L, by ring⟩)).resolve_left hp_not_dvd_b)
  by_cases hm1 : m_max = 1
  · have hM_eq : M = {1} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hM_ne, fun m hm ↦ by have := hm_range m hm; omega⟩
    have hL1 : L = 1 := by dsimp [L]; rw [hm1]; decide
    have hc1 : c = 1 := by simp [c, hM_eq, hL1]
    have := hp_pr.two_le; omega
  · have hm_ge2 : 2 ≤ m_max := by have := hm_range m_max (Finset.max'_mem M hM_ne); omega
    have hc_le_R : (c : ℝ) ≤ (L : ℝ) * (m_max : ℝ) := by
      have hM_sub : M ⊆ Finset.Icc 1 m_max := fun m hm ↦ Finset.mem_Icc.mpr (hm_range m hm)
      have hq : (c : ℚ) = (L : ℚ) * recSum M := by
        rw [hrecM, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hL_pos.ne')]
      have hc_eq : (c : ℝ) = (L : ℝ) * (recSum M : ℝ) := by exact_mod_cast hq
      have h1 : (recSum M : ℝ) ≤ (recSum (Finset.Icc 1 m_max) : ℝ) := by
        exact_mod_cast recSum_mono hM_sub
      have hm_pos : (0 : ℝ) < m_max := by exact_mod_cast (by omega : 0 < m_max)
      have h3 : Real.log (m_max : ℝ) + 1 ≤ (m_max : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hm_pos]
      rw [hc_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [cast_recSum_Icc_one_le m_max]) (by positivity)
    have hp_le_six : (p : ℝ) ≤ (6 : ℝ) ^ m_max := calc
      (p : ℝ) ≤ (c : ℝ) := by exact_mod_cast hp_le_c
      _ ≤ (L : ℝ) * (m_max : ℝ) := hc_le_R
      _ ≤ (3 : ℝ) ^ m_max * (2 : ℝ) ^ m_max :=
          mul_le_mul (by exact_mod_cast Nat.lcmUpto_le_three_pow m_max)
            (by exact_mod_cast (Nat.lt_two_pow_self (n := m_max)).le)
            (Nat.cast_nonneg _) (by positivity)
      _ = (6 : ℝ) ^ m_max := by rw [← mul_pow]; norm_num
    have hlogp_le : Real.log (p : ℝ) ≤ (m_max : ℝ) * Real.log 6 :=
      (Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) hp_le_six).trans_eq (Real.log_pow 6 m_max)
    have hlog6_lt3 : Real.log (6 : ℝ) < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    nlinarith

private lemma pomeranceSet_recSum_prime_ge {N M₁ : ℕ} (hM₁N : M₁ ≤ N)
    (hN_div : ∀ p : ℕ, p ≤ M₁ → (p : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ))
    (hlogN_pos : 0 < Real.log (N : ℝ)) :
    ∑ p ∈ (Nat.primesLE M₁).filter (fun p : ℕ ↦ Real.exp 16 ≤ (p : ℝ)),
        ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) ≤
      (recSum (pomeranceSet 3 N) : ℝ) := by
  let P_big : Finset ℕ := (Nat.primesLE M₁).filter (fun p : ℕ ↦ Real.exp 16 ≤ (p : ℝ))
  let T : Finset (Σ _ : ℕ, ℕ) := P_big.sigma (fun p ↦ Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊)
  have hmaps : ∀ x ∈ T, x.1 * x.2 ∈ pomeranceSet 3 N := fun ⟨p, m⟩ hx ↦ by
    rcases Finset.mem_sigma.mp hx with ⟨hp, hm⟩
    rcases Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1 with ⟨hpM₁, hp_pr⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm_le⟩
    have hm_R : (m : ℝ) ≤ Real.log (p : ℝ) / 4 := (Nat.le_floor_iff (by positivity)).mp hm_le
    have hpm_le_N : p * m ≤ N := by
      have hlogp_le := Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos)
        (by exact_mod_cast hpM₁.trans hM₁N : (p : ℝ) ≤ N)
      have hR : ((p * m : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_mul]
        calc (p : ℝ) * (m : ℝ) ≤ ((N : ℝ) / Real.log (N : ℝ)) * (Real.log (N : ℝ) / 4) :=
              mul_le_mul (hN_div p hpM₁) (by linarith) (Nat.cast_nonneg m) (by positivity)
          _ = (N : ℝ) / 4 := by field_simp [hlogN_pos.ne']
          _ ≤ (N : ℝ) := by linarith
      exact_mod_cast hR
    have hm_lt_p : m < p := by
      have h1 := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp_pr.pos)).trans_lt
        (by linarith : (p : ℝ) - 1 < (p : ℝ))
      exact_mod_cast (by linarith : (m : ℝ) < p)
    have hcond : 3 * ((p * m : ℕ) : ℝ) < (p : ℝ) * Real.log (p : ℝ) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
      rw [Nat.cast_mul]; nlinarith
    exact mem_pomeranceSet.mpr ⟨⟨Nat.mul_pos hp_pr.pos hm1, hpm_le_N⟩, p,
      Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_right p m, (Nat.mul_pos hp_pr.pos hm1).ne'⟩,
      fun q hq ↦ by
        rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, _⟩
        exact (hq_pr.dvd_mul.mp hq_dvd).elim (Nat.le_of_dvd hp_pr.pos)
          (fun h ↦ (Nat.le_of_dvd hm1 h).trans hm_lt_p.le), hcond⟩
  have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ x.1 * x.2) (T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p₁, m₁⟩ h₁ ⟨p₂, m₂⟩ h₂ heq; dsimp only at heq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₁) with ⟨hp₁, hm₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₂) with ⟨hp₂, hm₂⟩
    have hp₁_pr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₁).1).2
    have hp₂_pr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₂).1).2
    have hm₁_1 := (Finset.mem_Icc.mp hm₁).1; have hm₂_1 := (Finset.mem_Icc.mp hm₂).1
    have hlt₁ : m₁ < p₁ := by
      have := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm₁).2
      have := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp₁_pr.pos)
      exact_mod_cast (by linarith : (m₁ : ℝ) < p₁)
    have hlt₂ : m₂ < p₂ := by
      have := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm₂).2
      have := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp₂_pr.pos)
      exact_mod_cast (by linarith : (m₂ : ℝ) < p₂)
    have hp_eq : p₁ = p₂ := le_antisymm
      ((hp₁_pr.dvd_mul.mp (heq ▸ dvd_mul_right p₁ m₁)).elim (Nat.le_of_dvd hp₂_pr.pos)
        (fun h ↦ (Nat.le_of_dvd hm₂_1 h).trans hlt₂.le))
      ((hp₂_pr.dvd_mul.mp (heq.symm ▸ dvd_mul_right p₂ m₂)).elim (Nat.le_of_dvd hp₁_pr.pos)
        (fun h ↦ (Nat.le_of_dvd hm₁_1 h).trans hlt₁.le))
    subst hp_eq
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hp₁_pr.pos heq
    subst hm_eq; rfl
  have hsum_ge : ∑ x ∈ T, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) ≤ (recSum (pomeranceSet 3 N) : ℝ) := by
    rw [cast_recSum, ← Finset.sum_image (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      fun _ _ _ ↦ by positivity
  have hterm_p : ∀ p ∈ P_big,
      ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊, (1 : ℝ) / ((p * m : ℕ) : ℝ) :=
    fun p hp ↦ by
      have hp_exp := (Finset.mem_filter.mp hp).2
      have hp_pr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hlogp_ge16 : 16 ≤ Real.log (p : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hp_exp
      have hharm : (1 / 2 : ℝ) * Real.log (Real.log (p : ℝ)) ≤
          (recSum (Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊) : ℝ) := by
        have h1 := log_add_one_le_cast_recSum_Icc_one ⌊Real.log (p : ℝ) / 4⌋₊
        have h3 := Real.log_le_log (by linarith : (0 : ℝ) < Real.log (p : ℝ) / 4)
          (Nat.lt_floor_add_one _).le
        rw [Real.log_div (by linarith) (by norm_num)] at h3
        have h4 : 2 * Real.log 4 ≤ Real.log (Real.log (p : ℝ)) := (Real.log_pow 4 2).symm.trans_le
          (Real.log_le_log (by norm_num) (by norm_num; exact hlogp_ge16))
        linarith
      calc ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ)
          ≤ (recSum (Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊) : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right hharm (Nat.cast_nonneg p)
        _ = (1 / (p : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊, (1 / (m : ℝ)) := by
            rw [cast_recSum, one_div_mul_eq_div]
        _ = ∑ m ∈ Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊, (1 : ℝ) / ((p * m : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by rw [Nat.cast_mul]; ring
  have hsig : ∑ x ∈ T, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) =
      ∑ p ∈ P_big, ∑ m ∈ Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊, (1 : ℝ) / ((p * m : ℕ) : ℝ) :=
    Finset.sum_sigma (s := P_big) (t := fun p ↦ Finset.Icc 1 ⌊Real.log (p : ℝ) / 4⌋₊)
      (f := fun x : Σ _ : ℕ, ℕ ↦ (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ))
  exact (Finset.sum_le_sum hterm_p).trans (hsig.symm.trans_le hsum_ge)

/-- Quantitative lower bound for `recSum (pomeranceSet 3 N)`: there exists $c > 0$ such that for
all sufficiently large $N$, $c (\log\log N)^2 \le R(\mathrm{pomeranceSet}\ 3\ N)$. -/
theorem exists_const_eventually_log_log_sq_le_recSum_pomeranceSet :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ (recSum (pomeranceSet 3 N) : ℝ) := by
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / (160 * Real.log 2), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 16, hlog_top.eventually_ge_atTop (Real.exp 8),
    hll_top.eventually_ge_atTop (48 * Real.log 2)] with N hN16 hlogN_exp hL48
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_ge256 : 256 ≤ Real.log (N : ℝ) := exp_eight_gt.le.trans hlogN_exp
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  set M₁ : ℕ := ⌊(N : ℝ) / Real.log (N : ℝ)⌋₊
  have hN_div_ge : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN_pos]
    exact (mul_le_mul_of_nonneg_left (log_le_sqrt_of_pos hN_pos) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hN_pos.le)
  have hM₁_ge_half_sqrt : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) ≤ (M₁ : ℝ) := by
    have hsqrt4 : 4 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hN16)
    linarith [Nat.lt_floor_add_one ((N : ℝ) / Real.log (N : ℝ))]
  have hM₁_pos : 0 < M₁ := by
    have hsqrt4 : 4 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hN16)
    exact_mod_cast (by linarith : (0 : ℝ) < M₁)
  have hM₁_le_N : M₁ ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans (div_le_self hN_pos.le (by linarith))
  have hlogM₁_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M₁ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hM₁_ge_half_sqrt
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hN_pos).ne', Real.log_sqrt hN_pos.le] at h1
    have hlog2_le : Real.log 2 ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      have h := Real.log_le_log (by norm_num) (by exact_mod_cast hN16 : (16 : ℝ) ≤ N)
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at h; push_cast at h; linarith
    rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at h1; linarith
  have hsum_P_big := pomeranceSet_recSum_prime_ge hM₁_le_N
    (fun p hp ↦ (by exact_mod_cast hp : (p : ℝ) ≤ (M₁ : ℝ)).trans (Nat.floor_le (by positivity)))
    hlogN_pos
  set K₂ : ℕ := Nat.log 2 ⌊Real.log (M₁ : ℝ)⌋₊
  have hlogM₁_ge8 : 8 ≤ Real.log (M₁ : ℝ) := by linarith
  have hfl_logM₁ : 1 ≤ ⌊Real.log (M₁ : ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith)
  let B : ℕ → Finset ℕ := fun k ↦
    (Finset.Icc 1 ⌊Real.exp ((2 : ℝ) ^ (k + 1))⌋₊).filter Nat.Prime \
    (Finset.Icc 1 ⌊Real.exp ((2 : ℝ) ^ k)⌋₊).filter Nat.Prime
  have hB_disj : ((Finset.Ico 6 K₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    rcases Finset.mem_sdiff.mp hpa with ⟨hpa1, hpa2⟩
    rcases Finset.mem_sdiff.mp hpb with ⟨hpb1, hpb2⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hp1 := Finset.mem_filter.mp hpa1
      exact hpb2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp1.1).1,
        (Finset.mem_Icc.mp hp1.1).2.trans (Nat.floor_mono (Real.exp_le_exp.mpr
          (by exact_mod_cast Nat.pow_le_pow_right two_pos hlt)))⟩, hp1.2⟩)
    · have hp1 := Finset.mem_filter.mp hpb1
      exact hpa2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp1.1).1,
        (Finset.mem_Icc.mp hp1.1).2.trans (Nat.floor_mono (Real.exp_le_exp.mpr
          (by exact_mod_cast Nat.pow_le_pow_right two_pos hlt)))⟩, hp1.2⟩)
  have hB_sub : ∀ k ∈ Finset.Ico 6 K₂,
      B k ⊆ (Nat.primesLE M₁).filter (fun p : ℕ ↦ Real.exp 16 ≤ (p : ℝ)) := fun k hk p hp ↦ by
    rcases Finset.mem_Ico.mp hk with ⟨hk6, hkK₂⟩
    rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hpIcc, hp_pr⟩
    have hnat : 2 ^ (k + 1) ≤ ⌊Real.log (M₁ : ℝ)⌋₊ :=
      (Nat.pow_le_pow_right two_pos hkK₂).trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt hfl_logM₁))
    have hpow_le : (2 : ℝ) ^ (k + 1) ≤ Real.log (M₁ : ℝ) :=
      (by exact_mod_cast hnat : (2 : ℝ) ^ (k + 1) ≤ (⌊Real.log (M₁ : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hexp_le : Real.exp ((2 : ℝ) ^ (k + 1)) ≤ (M₁ : ℝ) :=
      (Real.exp_le_exp.mpr hpow_le).trans_eq (Real.exp_log (Nat.cast_pos.mpr hM₁_pos))
    have hp_le_M₁ : p ≤ M₁ := (Finset.mem_Icc.mp hpIcc).2.trans
      ((Nat.floor_mono hexp_le).trans_eq (Nat.floor_natCast M₁))
    have hp_gt : ⌊Real.exp ((2 : ℝ) ^ k)⌋₊ < p := by
      by_contra hle
      exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, Nat.le_of_not_lt hle⟩,
        hp_pr⟩)
    have hexp_lt_p : Real.exp ((2 : ℝ) ^ k) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hp_gt)
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (by decide : 16 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hk6)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_M₁, hp_pr⟩,
      (Real.exp_le_exp.mpr h16).trans hexp_lt_p.le⟩
  have hB_contrib : ∀ k ∈ Finset.Ico 6 K₂,
      (k : ℝ) * Real.log 2 / 10 ≤
        ∑ p ∈ B k, ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) := fun k hk ↦ by
    have hk6 : 6 ≤ k := (Finset.mem_Ico.mp hk).1
    set yk : ℝ := Real.exp ((2 : ℝ) ^ k)
    set zk : ℝ := Real.exp ((2 : ℝ) ^ (k + 1))
    have hyk_ge64 : 64 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hk6)
    have hyk_ge2 : 2 ≤ yk :=
      (by linarith [Real.add_one_lt_exp (by norm_num : (64 : ℝ) ≠ 0)] : (2 : ℝ) ≤ Real.exp 64).trans
        (Real.exp_le_exp.mpr hyk_ge64)
    have hm := (abs_le.mp (EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hyk_ge2
      (Real.exp_le_exp.mpr (by exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.le_succ k) :
        (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1))))).1
    have hlog_div : Real.log (Real.log zk / Real.log yk) = Real.log 2 := by
      dsimp [yk, zk]
      rw [Real.log_exp, Real.log_exp, pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    have h30 : 30 / Real.log yk ≤ 15 / 32 :=
      (div_le_iff₀ (by dsimp [yk]; rw [Real.log_exp]; linarith)).mpr
        (by dsimp [yk]; rw [Real.log_exp]; linarith)
    have hinv_sum : (1 / 5 : ℝ) ≤ ∑ p ∈ B k, (1 / (p : ℝ)) := by
      linarith [Real.log_two_gt_d9]
    have hpt : ∀ p ∈ B k, (1 / 2 : ℝ) * ((k : ℝ) * Real.log 2) * (1 / (p : ℝ)) ≤
        ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) := fun p hp ↦ by
      have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp_gt : ⌊yk⌋₊ < p := by
        by_contra hle
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hp_pr.one_le, Nat.le_of_not_lt hle⟩, hp_pr⟩)
      have h2k_lt_logp : (2 : ℝ) ^ k < Real.log (p : ℝ) := by
        simpa [yk, Real.log_exp] using Real.log_lt_log (Real.exp_pos _)
          ((Nat.lt_floor_add_one yk).trans_le (by exact_mod_cast Nat.succ_le_of_lt hp_gt))
      have hklog2_le : (k : ℝ) * Real.log 2 ≤ Real.log (Real.log (p : ℝ)) := by
        rw [← Real.log_pow 2 k]; exact Real.log_le_log (by positivity) h2k_lt_logp.le
      rw [mul_one_div, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hklog2_le (by norm_num))
        (by positivity)
    calc (k : ℝ) * Real.log 2 / 10
        = ((1 / 2 : ℝ) * ((k : ℝ) * Real.log 2)) * (1 / 5 : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * ((k : ℝ) * Real.log 2)) * ∑ p ∈ B k, (1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_sum (by positivity)
      _ = ∑ p ∈ B k, (1 / 2 : ℝ) * ((k : ℝ) * Real.log 2) * (1 / (p : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ B k, ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) :=
          Finset.sum_le_sum hpt
  have hK₂_lb : Real.log (Real.log (N : ℝ)) / (2 * Real.log 2) ≤ (K₂ : ℝ) := by
    have hfl_half : (1 / 2 : ℝ) * Real.log (M₁ : ℝ) ≤ (⌊Real.log (M₁ : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.log (M₁ : ℝ))]
    have hlt_pow : (⌊Real.log (M₁ : ℝ)⌋₊ : ℝ) < (2 : ℝ) ^ (K₂ + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊Real.log (M₁ : ℝ)⌋₊
    have h2 : Real.log ((1 / 8 : ℝ) * Real.log (N : ℝ)) ≤ ((K₂ : ℝ) + 1) * Real.log 2 :=
      (Real.log_le_log (by positivity) (by linarith : (1 / 8 : ℝ) * Real.log (N : ℝ) ≤
        (2 : ℝ) ^ (K₂ + 1))).trans_eq (by rw [Real.log_pow]; push_cast; ring)
    rw [Real.log_mul (by norm_num) hlogN_pos.ne',
      show Real.log (1 / 8 : ℝ) = -3 * Real.log 2 by
        rw [one_div, Real.log_inv, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
        push_cast; ring] at h2
    rw [div_le_iff₀ (by positivity)]; linarith
  have hK₂_ge12 : 12 ≤ K₂ := by
    exact_mod_cast (by rw [le_div_iff₀ (by positivity)]; linarith :
      (12 : ℝ) ≤ Real.log (Real.log (N : ℝ)) / (2 * Real.log 2)).trans hK₂_lb
  have hIco_sum : (1 / 4 : ℝ) * (K₂ : ℝ) ^ 2 ≤ ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) := by
    have hnat_sum_fn : ∀ m : ℕ, 12 ≤ m → ∑ k ∈ Finset.Ico 6 m, (2 * k) = m * (m - 1) - 30 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 6 ≤ m), ih]
        have hm_sub : 11 ≤ m - 1 := by omega
        have h30 : 30 ≤ m * (m - 1) := by nlinarith
        have hmul : m * (m - 1) + 2 * m = (m + 1) * m := by
          cases m with
          | zero => omega
          | succ k => simp; ring
        rw [← Nat.sub_add_comm h30, hmul, Nat.add_sub_cancel]
    have hnat_sum := hnat_sum_fn K₂ hK₂_ge12
    have hR_sum : 2 * ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) = (K₂ : ℝ) * ((K₂ : ℝ) - 1) - 30 := by
      have h1 : ((∑ k ∈ Finset.Ico 6 K₂, (2 * k) : ℕ) : ℝ) =
          ((K₂ * (K₂ - 1) - 30 : ℕ) : ℝ) := congrArg Nat.cast hnat_sum
      have hK₂_sub : 11 ≤ K₂ - 1 := by omega
      have h30 : 30 ≤ K₂ * (K₂ - 1) := by nlinarith
      rw [Nat.cast_sub h30, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K₂)] at h1
      push_cast at h1 ⊢; rwa [Finset.mul_sum]
    have : (12 : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK₂_ge12
    nlinarith
  have hblock_sum :
      ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) * Real.log 2 / 10 ≤
        ∑ p ∈ (Nat.primesLE M₁).filter (fun p : ℕ ↦ Real.exp 16 ≤ (p : ℝ)),
          ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) := by
    calc ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) * Real.log 2 / 10
        ≤ ∑ k ∈ Finset.Ico 6 K₂,
            ∑ p ∈ B k, ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) :=
          Finset.sum_le_sum hB_contrib
      _ = ∑ p ∈ (Finset.Ico 6 K₂).biUnion B,
            ((1 / 2 : ℝ) * Real.log (Real.log (p : ℝ))) / (p : ℝ) :=
          (Finset.sum_biUnion hB_disj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hB_sub)
            fun p hp _ ↦ by
              have h1 := (Real.log_exp 16).symm.trans_le
                (Real.log_le_log (Real.exp_pos 16) (Finset.mem_filter.mp hp).2)
              exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
                (Nat.cast_nonneg p)
  have hfinal_sum : (1 / (160 * Real.log 2)) * (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) * Real.log 2 / 10 := by
    have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by linarith
    have hsq_K₂ : (Real.log (Real.log (N : ℝ))) ^ 2 / (4 * Real.log 2 ^ 2) ≤ (K₂ : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hK₂_lb 2; rw [div_pow] at h
      convert h using 1; ring
    calc (1 / (160 * Real.log 2)) * (Real.log (Real.log (N : ℝ))) ^ 2
        = (Real.log 2 / 10) * ((1 / 4 : ℝ) *
            ((Real.log (Real.log (N : ℝ))) ^ 2 / (4 * Real.log 2 ^ 2))) := by
          field_simp [hlog2_pos.ne']; ring
      _ ≤ (Real.log 2 / 10) * ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hsq_K₂ (by positivity)).trans hIco_sum) (by positivity)
      _ = ∑ k ∈ Finset.Ico 6 K₂, (k : ℝ) * Real.log 2 / 10 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hfinal_sum.trans (hblock_sum.trans hsum_P_big)

/-- Pomerance's lower bound on the extremal unit-fraction-avoiding reciprocal sum: there exists
$c > 0$ such that $c (\log\log N)^2 \le \lambda(N)$ for all sufficiently large $N$. -/
theorem exists_const_eventually_log_log_sq_le_maxUnitFracAvoid :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ maxUnitFracAvoid N := by
  obtain ⟨c, hc, hrec⟩ := exists_const_eventually_log_log_sq_le_recSum_pomeranceSet
  refine ⟨c, hc, hrec.mono fun N hN ↦ hN.trans (le_maxUnitFracAvoid
    (Finset.filter_subset _ _) (not_hasUnitFracSubset_pomeranceSet N))⟩

end PomeranceLowerBound

end Papers.arxiv_2112_03726
