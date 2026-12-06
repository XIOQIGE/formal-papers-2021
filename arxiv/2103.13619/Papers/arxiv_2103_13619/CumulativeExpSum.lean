module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_13619.TotientFareyCounting

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2103_13619.NiederreiterFarey
import Papers.arxiv_2103_13619.VinogradovLargeSieve

/-!
# Uniform Cumulative Farey-Box Exponential Sum Asymptotic

This module proves the uniform asymptotic formula for the cumulative coprime-fraction box count
$$1 + \sum_{m=1}^{n} A(m, t, u) = \frac{t u}{\pi^2} n^3 + O\bigl(n^2 (\log n)^3\bigr)$$
uniformly for all integers $n \ge 2$ and all $(t, u) \in [0, 1]^2$, together with the
corresponding $O(n^2 (\log n)^{15/2})$ bound and `Asymptotics.IsBigO` corollary.

The proof combines:
1. **Baseline $u = 1$ estimate**: Mertens's totient summatory formula from
   `Papers.arxiv_2103_13619.TotientFareyCounting` and Niederreiter's uniform bound on
   `Papers.arxiv_2103_13619.moebiusFractCumul` from `Papers.arxiv_2103_13619.NiederreiterFarey`
   give $|(1 + \sum_{m=1}^n A(m, t, 1)) - t n^3 / \pi^2| \le C_0 n^2 \log n$ uniformly in
   $t \in [0, 1]$.
2. **Möbius-inverted geometric-progression bound**: for each nonzero frequency $h \in \mathbb{Z}$,
   Möbius inversion on $\gcd(i, j) = 1$, geometric summation over $m \in [k b, n]$, and
   residue-class bucketing over $a \bmod b$ yield a $t$-independent bound
   $O(n^2 (1 + \log n)(\tau(|h|) + 4))$.
3. **Divisor-weighted Fourier decay and Vinogradov window sandwich**: summing the Fourier decay of
   `Papers.arxiv_2103_13619.vinogradovWindow` at scale $J = n$ against $\tau(|h|) + 4$ gives an
   $O(n^2 (1 + \log n)^3)$ error for every smooth window, and sandwiching the indicator of $[0, u)$
   by upper and lower Vinogradov windows yields the uniform bound for all $u \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2103_13619.exists_abs_one_add_sum_coprimeFracSum_sub_le`: uniform quantitative
  bound with error $C n^2 (\log n)^3$ for all $n \ge 2$ and $t, u \in [0, 1]$.
- `Papers.arxiv_2103_13619.exists_abs_one_add_sum_coprimeFracSum_sub_le_rpow`: uniform
  quantitative bound with error $C n^2 (\log n)^{15/2}$ for all $n \ge 2$ and $t, u \in [0, 1]$.
- `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_sub_isBigO`: asymptotic `BigO` statement
  for fixed $t, u \in [0, 1]$.

## Source correspondence

- `BalancedWords4.tex`, Section 1 (Theorem 2, `BalancedWords4.tex:106-121`),
  Section 3 (Eq. (13), `BalancedWords4.tex:502-506`), and Section 5 (`BalancedWords4.tex:650-831`):
  `Papers.arxiv_2103_13619.exists_abs_one_add_sum_coprimeFracSum_sub_le`,
  `Papers.arxiv_2103_13619.exists_abs_one_add_sum_coprimeFracSum_sub_le_rpow`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_sub_isBigO`.

## Formalization Notes

None.
-/

public section

open CircleMethod
open scoped ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

section BaselineAndElementary

private lemma sum_Icc_sq_eq (n : ℕ) :
    6 * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), mul_add, ih]; push_cast; ring

private lemma sum_Icc_inv_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hharm : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← hharm]; exact harmonic_le_one_add_log n

private lemma sum_Ioc_inv_sq_le_sub {Q M : ℕ} (hQ : 1 ≤ Q) (hQM : Q ≤ M) :
    ∑ q ∈ Finset.Ioc Q M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (Q : ℝ) - 1 / (M : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hQM
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : Q ≤ Q + k := Nat.le_add_right Q k
    have hpos_k : (0 : ℝ) < ((Q + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos_s : (0 : ℝ) < ((Q + k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hins : Finset.Ioc Q (Q + (k + 1)) = insert (Q + k + 1) (Finset.Ioc Q (Q + k)) := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
    have hstep : (1 : ℝ) / ((Q + k + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((Q + k : ℕ) : ℝ) - 1 / ((Q + k + 1 : ℕ) : ℝ) := by
      have hsub : 1 / ((Q + k : ℕ) : ℝ) - 1 / ((Q + k + 1 : ℕ) : ℝ) =
          1 / (((Q + k : ℕ) : ℝ) * ((Q + k + 1 : ℕ) : ℝ)) := by
        field_simp [hpos_k.ne', hpos_s.ne']; push_cast; ring
      rw [hsub]; refine one_div_le_one_div_of_le (by positivity) ?_; push_cast; nlinarith
    have hcast : ((Q + (k + 1) : ℕ) : ℝ) = ((Q + k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; linarith [ih h1]

private lemma sum_Ioc_inv_sq_le {Q : ℕ} (hQ : 1 ≤ Q) (M : ℕ) :
    ∑ q ∈ Finset.Ioc Q M, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (Q : ℝ) := by
  rcases le_or_gt Q M with hQM | hMQ
  · exact (sum_Ioc_inv_sq_le_sub hQ hQM).trans (sub_le_self _ (by positivity))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma sum_Icc_inv_sq_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_Ioc_inv_sq_le (Q := 1) le_rfl M
    norm_num at htail ⊢; linarith

private lemma one_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hn)
  linarith

private lemma exists_abs_one_add_sum_totientSummatory_sub_le :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n →
      |(1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) - (n : ℝ) ^ 3 / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  obtain ⟨C_Φ, hC_Φ, hΦ⟩ := exists_abs_totientSummatory_sub_le
  refine ⟨C_Φ + 14, by positivity, fun n hn ↦ ?_⟩
  have hlog2 := one_le_two_mul_log hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hsum_err :
      |∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ) -
          ∑ m ∈ Finset.Icc 1 n, 3 * (m : ℝ) ^ 2 / Real.pi ^ 2| ≤
        (n : ℝ) + C_Φ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Icc 1 n, ((totientSummatory m : ℝ) - 3 * (m : ℝ) ^ 2 / Real.pi ^ 2)|
        ≤ ∑ m ∈ Finset.Icc 1 n, |(totientSummatory m : ℝ) - 3 * (m : ℝ) ^ 2 / Real.pi ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 n, (1 + C_Φ * (n : ℝ) * Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
          rcases eq_or_lt_of_le hm1 with rfl | hm2
          · rw [totientSummatory_one]
            have h3pi : 3 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have habs1 : |(1 : ℝ) - 3 * (1 : ℝ) ^ 2 / Real.pi ^ 2| ≤ 1 := by
              rw [one_pow, mul_one, abs_of_nonneg (by linarith)]
              linarith [show (0 : ℝ) < 3 / Real.pi ^ 2 by positivity]
            simpa using habs1.trans
              (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ C_Φ * (n : ℝ) * Real.log (n : ℝ)))
          · have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr hm1) (by exact_mod_cast hmn)
            have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
            have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
            have hstep : C_Φ * (m : ℝ) * Real.log (m : ℝ) ≤ C_Φ * (n : ℝ) * Real.log (n : ℝ) := by
              gcongr
            linarith [hΦ m hm2]
      _ = (n : ℝ) + C_Φ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring
  have hmain_id :
      ∑ m ∈ Finset.Icc 1 n, 3 * (m : ℝ) ^ 2 / Real.pi ^ 2 =
        (n : ℝ) ^ 3 / Real.pi ^ 2 + (3 * (n : ℝ) ^ 2 + (n : ℝ)) / (2 * Real.pi ^ 2) := by
    have hfac : ∑ m ∈ Finset.Icc 1 n, 3 * (m : ℝ) ^ 2 / Real.pi ^ 2 =
        (3 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]; have hsq := sum_Icc_sq_eq n; field_simp [Real.pi_ne_zero]; linarith
  have hrem_le : |(3 * (n : ℝ) ^ 2 + (n : ℝ)) / (2 * Real.pi ^ 2)| ≤ 4 * (n : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  have hdecomp :
      (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) - (n : ℝ) ^ 3 / Real.pi ^ 2 =
        1 + (∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ) -
            ∑ m ∈ Finset.Icc 1 n, 3 * (m : ℝ) ^ 2 / Real.pi ^ 2) +
          (3 * (n : ℝ) ^ 2 + (n : ℝ)) / (2 * Real.pi ^ 2) := by linarith [hmain_id]
  rw [hdecomp]
  have htri1 := abs_add_le
    (1 + (∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ) -
      ∑ m ∈ Finset.Icc 1 n, 3 * (m : ℝ) ^ 2 / Real.pi ^ 2))
    ((3 * (n : ℝ) ^ 2 + (n : ℝ)) / (2 * Real.pi ^ 2))
  have htri2 := abs_add_le (1 : ℝ)
    (∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ) -
      ∑ m ∈ Finset.Icc 1 n, 3 * (m : ℝ) ^ 2 / Real.pi ^ 2)
  rw [abs_one] at htri2
  nlinarith [sq_nonneg (n : ℝ)]

private lemma exists_abs_one_add_sum_coprimeFracSum_one_sub_le :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) -
          t * (n : ℝ) ^ 3 / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  obtain ⟨C_tot, hC_tot, htot⟩ := exists_abs_one_add_sum_totientSummatory_sub_le
  obtain ⟨C_μ, hC_μ, hμ⟩ := exists_abs_moebiusFractCumul_le
  refine ⟨C_tot + 2 * (C_μ + 2), by positivity, fun n hn t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hlog2 := one_le_two_mul_log hn
  have hcast : ((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) =
      1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ) := by push_cast; rfl
  rw [hcast]
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · simp only [coprimeFracSum_one_one, one_mul]
    have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [htot n hn, hC_μ]
  · rw [one_add_sum_coprimeFracSum_one_eq_of_lt_one n ht0 htlt]
    have hrew :
        1 - t + (n : ℝ) + t * (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) -
            moebiusFractCumul n t - t * (n : ℝ) ^ 3 / Real.pi ^ 2 =
          (1 - t + (n : ℝ)) +
            t * ((1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) -
              (n : ℝ) ^ 3 / Real.pi ^ 2) - moebiusFractCumul n t := by ring
    rw [hrew]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlin : |1 - t + (n : ℝ)| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by linarith)]; nlinarith
    have ht_term :
        |t * ((1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) -
          (n : ℝ) ^ 3 / Real.pi ^ 2)| ≤ C_tot * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (mul_le_mul ht1 (htot n hn) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htri := abs_sub ((1 - t + (n : ℝ)) +
      t * ((1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) -
        (n : ℝ) ^ 3 / Real.pi ^ 2)) (moebiusFractCumul n t)
    have htri2 := abs_add_le (1 - t + (n : ℝ))
      (t * ((1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) - (n : ℝ) ^ 3 / Real.pi ^ 2))
    have hsq_log : (C_μ + 2) * (n : ℝ) ^ 2 ≤ 2 * (C_μ + 2) * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have : 0 ≤ (C_μ + 2) * (n : ℝ) ^ 2 := by positivity
      nlinarith
    linarith [hμ n t]

end BaselineAndElementary

section ExponentialSumBound

private lemma norm_sum_Icc_stdExp_le {a b : ℕ} (ha : 1 ≤ a) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc a b, stdExp ((m : ℝ) * θ)‖ ≤ Real.expSumCap (b : ℝ) θ := by
  rcases le_or_gt a b with hab | hba
  · have hbij : ∑ m ∈ Finset.Icc a b, stdExp ((m : ℝ) * θ) =
        ∑ z ∈ Finset.Ioc ((a : ℤ) - 1) (b : ℤ), stdExp ((z : ℝ) * θ) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun z hz ↦ ?_) (fun _ _ ↦ by simp)
      · rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc]; omega
      · rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
    rw [hbij]
    refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) θ).trans (Real.expSumCap_mono_left ?_ θ)
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    push_cast; linarith
  · rw [Finset.Icc_eq_empty_of_lt hba, Finset.sum_empty, norm_zero]
    exact Real.expSumCap_nonneg (Nat.cast_nonneg b) θ

private lemma mod_eq_of_coprime_mul_mod_eq {h' b' a₁ a₂ : ℕ} (hcop : Nat.Coprime h' b')
    (heq : (h' * a₁) % b' = (h' * a₂) % b') : a₁ % b' = a₂ % b' := by
  have hdvd_mul : (b' : ℤ) ∣ (h' : ℤ) * ((a₁ : ℤ) - (a₂ : ℤ)) := by
    refine ⟨(((h' * a₁) / b' : ℕ) : ℤ) - (((h' * a₂) / b' : ℕ) : ℤ), ?_⟩
    have h1 : ((b' * ((h' * a₁) / b') + (h' * a₁) % b' : ℕ) : ℤ) = ((h' * a₁ : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_add_mod (h' * a₁) b'
    have h2 : ((b' * ((h' * a₂) / b') + (h' * a₂) % b' : ℕ) : ℤ) = ((h' * a₂ : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_add_mod (h' * a₂) b'
    have hm : (((h' * a₁) % b' : ℕ) : ℤ) = (((h' * a₂) % b' : ℕ) : ℤ) := by exact_mod_cast heq
    simp only [Nat.cast_add, Nat.cast_mul] at h1 h2
    linarith
  have hdvd : (b' : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) :=
    hcop.symm.isCoprime.dvd_of_dvd_mul_left hdvd_mul
  have hmodZ : (a₁ : ℤ) % (b' : ℤ) = (a₂ : ℤ) % (b' : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  exact_mod_cast hmodZ

private lemma sum_range_expSumCap_div_le {h : ℤ} (_hh : h ≠ 0) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    ∑ a ∈ Finset.range b, Real.expSumCap (n : ℝ) ((h : ℝ) * (a : ℝ) / (b : ℝ)) ≤
      (Nat.gcd h.natAbs b : ℝ) * (n : ℝ) + 2 * (b : ℝ) * (1 + Real.log (b : ℝ)) := by
  set H : ℕ := h.natAbs
  set d : ℕ := Nat.gcd H b
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right H hb
  set b' : ℕ := b / d
  set h' : ℕ := H / d
  have hb_eq : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right H b)
  have hH_eq : d * h' = H := Nat.mul_div_cancel' (Nat.gcd_dvd_left H b)
  have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right H b)) hd_pos
  have hcop : Nat.Coprime h' b' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'R : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr hb'_pos
  have hterm_eq : ∀ a : ℕ,
      Real.expSumCap (n : ℝ) ((h : ℝ) * (a : ℝ) / (b : ℝ)) =
        Real.expSumCap (n : ℝ) ((((h' * a) % b' : ℕ) : ℝ) / (b' : ℝ)) := fun a ↦ by
    have hsign : Real.expSumCap (n : ℝ) ((h : ℝ) * (a : ℝ) / (b : ℝ)) =
        Real.expSumCap (n : ℝ) ((H : ℝ) * (a : ℝ) / (b : ℝ)) := by
      rcases Int.natAbs_eq h with heq | heq
      · conv_lhs => rw [heq, Int.cast_natCast]
      · conv_lhs => rw [heq, Int.cast_neg, Int.cast_natCast]
        rw [neg_mul, neg_div, Real.expSumCap_neg_right]
    rw [hsign]
    have hred : (H : ℝ) * (a : ℝ) / (b : ℝ) = ((h' * a : ℕ) : ℝ) / (b' : ℝ) := by
      have hHR : (H : ℝ) = (d : ℝ) * (h' : ℝ) := by exact_mod_cast hH_eq.symm
      have hbR : (b : ℝ) = (d : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq.symm
      rw [hHR, hbR, Nat.cast_mul]; field_simp [hdR, hb'R.ne']
    rw [hred]
    have hmod_add : ((h' * a : ℕ) : ℝ) / (b' : ℝ) =
        (((h' * a) % b' : ℕ) : ℝ) / (b' : ℝ) + ((((h' * a) / b' : ℕ) : ℤ) : ℝ) := by
      have hdm : ((b' * ((h' * a) / b') + (h' * a) % b' : ℕ) : ℝ) = ((h' * a : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_add_mod (h' * a) b'
      simp only [Nat.cast_add, Nat.cast_mul] at hdm
      simp only [Int.cast_natCast, Nat.cast_mul]
      field_simp [hb'R.ne']; linarith
    rw [hmod_add, Real.expSumCap_add_intCast_right]
  have hsum_eq :
      ∑ a ∈ Finset.range b, Real.expSumCap (n : ℝ) ((h : ℝ) * (a : ℝ) / (b : ℝ)) =
        (d : ℝ) * ∑ r ∈ Finset.range b', Real.expSumCap (n : ℝ) ((r : ℝ) / (b' : ℝ)) := by
    rw [Finset.sum_congr rfl fun a _ ↦ hterm_eq a, ← hb_eq]
    let φ : ℕ → ℕ × ℕ := fun a ↦ (a / b', (h' * a) % b')
    have hinj : Set.InjOn φ (Finset.range (d * b')) := fun a₁ _ a₂ _ heq ↦ by
      have hq : a₁ / b' = a₂ / b' := congrArg Prod.fst heq
      have hmod := mod_eq_of_coprime_mul_mod_eq hcop (congrArg Prod.snd heq)
      rw [← Nat.div_add_mod a₁ b', ← Nat.div_add_mod a₂ b', hq, hmod]
    have hmaps : Set.MapsTo φ (Finset.range (d * b'))
        (Finset.range d ×ˢ Finset.range b' : Finset (ℕ × ℕ)) := fun a ha ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (mul_comm d b' ▸ ha), Nat.mod_lt _ hb'_pos⟩
    have hsurj : Set.SurjOn φ (Finset.range (d * b'))
        (Finset.range d ×ˢ Finset.range b' : Finset (ℕ × ℕ)) :=
      Finset.surjOn_of_injOn_of_card_le φ hmaps hinj (by simp)
    have hbij :
        ∑ a ∈ Finset.range (d * b'),
            Real.expSumCap (n : ℝ) ((((h' * a) % b' : ℕ) : ℝ) / (b' : ℝ)) =
          ∑ p ∈ Finset.range d ×ˢ Finset.range b',
            Real.expSumCap (n : ℝ) ((p.2 : ℝ) / (b' : ℝ)) :=
      Finset.sum_nbij φ (fun a ha ↦ hmaps ha) hinj hsurj (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq]
  have hsplit : Finset.range b' = insert 0 (Finset.Ioo 0 b') := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_div, Real.distInt_zero, Real.expSumCap_of_distInt_eq_zero]
  have hIoo_le :
      ∑ r ∈ Finset.Ioo 0 b', Real.expSumCap (n : ℝ) ((r : ℝ) / (b' : ℝ)) ≤
        2 * (b' : ℝ) * (1 + Real.log (b' : ℝ)) := by
    have hpt : ∀ r ∈ Finset.Ioo 0 b',
        Real.expSumCap (n : ℝ) ((r : ℝ) / (b' : ℝ)) ≤
          (b' : ℝ) / (r : ℝ) + (b' : ℝ) / ((b' - r : ℕ) : ℝ) := fun r hr ↦ by
      rcases Finset.mem_Ioo.mp hr with ⟨hr0, hrb'⟩
      have hfrac_lt : (r : ℝ) / (b' : ℝ) < 1 := (div_lt_one hb'R).mpr (by exact_mod_cast hrb')
      have hfract : Int.fract ((r : ℝ) / (b' : ℝ)) = (r : ℝ) / (b' : ℝ) :=
        Int.fract_eq_self.mpr ⟨by positivity, hfrac_lt⟩
      have hsub_eq : 1 - (r : ℝ) / (b' : ℝ) = ((b' - r : ℕ) : ℝ) / (b' : ℝ) := by
        rw [Nat.cast_sub hrb'.le]; field_simp [hb'R.ne']
      have hdist : Real.distInt ((r : ℝ) / (b' : ℝ)) =
          min ((r : ℝ) / (b' : ℝ)) (((b' - r : ℕ) : ℝ) / (b' : ℝ)) := by
        rw [Real.distInt_def, abs_sub_round_eq_min, hfract, hsub_eq]
      have hdist_pos : 0 < Real.distInt ((r : ℝ) / (b' : ℝ)) := by
        have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr0
        have hbrR : (0 : ℝ) < ((b' - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [hdist]; exact lt_min (by positivity) (by positivity)
      have hcap := Real.expSumCap_le_inv_distInt (Y := (n : ℝ)) hdist_pos
      rw [hdist] at hcap
      rcases le_total ((r : ℝ) / (b' : ℝ)) (((b' - r : ℕ) : ℝ) / (b' : ℝ)) with hle | hle
      · rw [min_eq_left hle, inv_div] at hcap
        exact hcap.trans (le_add_of_nonneg_right (by positivity))
      · rw [min_eq_right hle, inv_div] at hcap
        exact hcap.trans (le_add_of_nonneg_left (by positivity))
    have hsum1 : ∑ r ∈ Finset.Ioo 0 b', (b' : ℝ) / (r : ℝ) ≤
        (b' : ℝ) * (1 + Real.log (b' : ℝ)) := by
      have hsub : Finset.Ioo 0 b' ⊆ Finset.Icc 1 b' := fun r hr ↦ by
        rcases Finset.mem_Ioo.mp hr with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
      calc ∑ r ∈ Finset.Ioo 0 b', (b' : ℝ) / (r : ℝ)
          ≤ ∑ r ∈ Finset.Icc 1 b', (b' : ℝ) / (r : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (b' : ℝ) * ∑ r ∈ Finset.Icc 1 b', (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (b' : ℝ) * (1 + Real.log (b' : ℝ)) := by gcongr; exact sum_Icc_inv_le_one_add_log b'
    have hsum2 : ∑ r ∈ Finset.Ioo 0 b', (b' : ℝ) / ((b' - r : ℕ) : ℝ) =
        ∑ s ∈ Finset.Ioo 0 b', (b' : ℝ) / (s : ℝ) := by
      refine Finset.sum_nbij (fun r ↦ b' - r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro r hr; rcases Finset.mem_Ioo.mp hr with ⟨h1, h2⟩; rw [Finset.mem_Ioo]; omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rcases Finset.mem_Ioo.mp (Finset.mem_coe.mp hr₁) with ⟨_, h1⟩
        rcases Finset.mem_Ioo.mp (Finset.mem_coe.mp hr₂) with ⟨_, h2⟩
        dsimp only at heq; omega
      · intro s hs
        rcases Finset.mem_Ioo.mp (Finset.mem_coe.mp hs) with ⟨h1, h2⟩
        exact ⟨b' - s, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
    calc ∑ r ∈ Finset.Ioo 0 b', Real.expSumCap (n : ℝ) ((r : ℝ) / (b' : ℝ))
        ≤ ∑ r ∈ Finset.Ioo 0 b', ((b' : ℝ) / (r : ℝ) + (b' : ℝ) / ((b' - r : ℕ) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 2 * ∑ r ∈ Finset.Ioo 0 b', (b' : ℝ) / (r : ℝ) := by
          rw [Finset.sum_add_distrib, hsum2]; ring
      _ ≤ 2 * ((b' : ℝ) * (1 + Real.log (b' : ℝ))) := by gcongr
      _ = 2 * (b' : ℝ) * (1 + Real.log (b' : ℝ)) := by ring
  have hlog_le : Real.log (b' : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log hb'R (by exact_mod_cast Nat.div_le_self b d)
  have hdb : (d : ℝ) * (b' : ℝ) = (b : ℝ) := by exact_mod_cast hb_eq
  calc (d : ℝ) * ((n : ℝ) + ∑ r ∈ Finset.Ioo 0 b', Real.expSumCap (n : ℝ) ((r : ℝ) / (b' : ℝ)))
      ≤ (d : ℝ) * ((n : ℝ) + 2 * (b' : ℝ) * (1 + Real.log (b' : ℝ))) := by gcongr
    _ = (d : ℝ) * (n : ℝ) + 2 * ((d : ℝ) * (b' : ℝ)) * (1 + Real.log (b' : ℝ)) := by ring
    _ = (d : ℝ) * (n : ℝ) + 2 * (b : ℝ) * (1 + Real.log (b' : ℝ)) := by rw [hdb]
    _ ≤ (d : ℝ) * (n : ℝ) + 2 * (b : ℝ) * (1 + Real.log (b : ℝ)) := by gcongr

private lemma sum_Icc_gcd_le_divisors_mul {H : ℕ} (hH : 1 ≤ H) (M : ℕ) :
    ∑ b ∈ Finset.Icc 1 M, (Nat.gcd H b : ℝ) ≤ (H.divisors.card : ℝ) * (M : ℝ) := by
  have hpt : ∀ b ∈ Finset.Icc 1 M,
      (Nat.gcd H b : ℝ) ≤ ∑ d ∈ H.divisors, if d ∣ b then (d : ℝ) else 0 := fun b _ ↦ by
    have hmem : Nat.gcd H b ∈ H.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left H b, by omega⟩
    have hdvd : Nat.gcd H b ∣ b := Nat.gcd_dvd_right H b
    calc (Nat.gcd H b : ℝ) = if Nat.gcd H b ∣ b then (Nat.gcd H b : ℝ) else 0 := by simp [hdvd]
      _ ≤ ∑ d ∈ H.divisors, if d ∣ b then (d : ℝ) else 0 :=
          Finset.single_le_sum (f := fun d ↦ if d ∣ b then (d : ℝ) else 0)
            (fun d _ ↦ by split_ifs <;> positivity) hmem
  calc ∑ b ∈ Finset.Icc 1 M, (Nat.gcd H b : ℝ)
      ≤ ∑ b ∈ Finset.Icc 1 M, ∑ d ∈ H.divisors, if d ∣ b then (d : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ H.divisors, ∑ b ∈ Finset.Icc 1 M, if d ∣ b then (d : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ H.divisors, (M : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : (Finset.Icc 1 M).filter (d ∣ ·) ⊆ (Finset.Icc 1 (M / d)).image (d * ·) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbIcc, ⟨q, rfl⟩⟩
          rcases Finset.mem_Icc.mp hbIcc with ⟨hb1, hbM⟩
          refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · exact Nat.pos_of_mul_pos_left hb1
          · exact (Nat.le_div_iff_mul_le hd1).mpr (mul_comm q d ▸ hbM)
        have hcard : ((Finset.Icc 1 M).filter (d ∣ ·)).card ≤ M / d :=
          ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp [Nat.card_Icc])
        calc (((Finset.Icc 1 M).filter (d ∣ ·)).card : ℝ) * (d : ℝ)
            ≤ ((M / d : ℕ) : ℝ) * (d : ℝ) := by gcongr
          _ ≤ (M : ℝ) := by exact_mod_cast Nat.div_mul_le_self M d
    _ = (H.divisors.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]

private noncomputable def ratioIco (t : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 j).filter fun i : ℕ ↦ (i : ℝ) / (j : ℝ) ≤ t

private noncomputable def coprimeIco (t : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Ico 1 j).filter fun i : ℕ ↦ Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t

private noncomputable def cumulExpSum (n : ℕ) (t : ℝ) (h : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
    stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))

private lemma cumulExpSum_eq_moebius (n : ℕ) (t : ℝ) (h : ℤ) :
    cumulExpSum n t h =
      ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) *
        ∑ b ∈ Finset.Icc 1 (n / k), ∑ a ∈ ratioIco t b,
          ∑ m ∈ Finset.Icc (k * b) n, stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ))) := by
  classical
  have hmoeb : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j → j ≤ n →
      (if Nat.Coprime i j then (1 : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 n, if k ∣ i ∧ k ∣ j then (μ k : ℂ) else 0 := fun {i j} hi hj hjn ↦ by
    have hg_pos : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left j hi
    have h1 := DFunLike.congr_fun
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) (Nat.gcd i j)
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    have hcop_eq : (if Nat.Coprime i j then (1 : ℂ) else 0) =
        if Nat.gcd i j = 1 then 1 else 0 := by
      by_cases hcop : Nat.Coprime i j
      · simp [hcop]
      · simp [hcop]
    rw [hcop_eq, ← h1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ heq ↦ heq)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · have hd := Nat.dvd_of_mem_divisors hk
      have hle : k ≤ n := ((Nat.le_of_dvd hg_pos hd).trans (Nat.gcd_le_right i hj)).trans hjn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hg_pos, hle⟩,
        Nat.dvd_gcd_iff.mp hd⟩
    · rw [Finset.mem_filter] at hk
      exact ⟨k, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr hk.2, hg_pos.ne'⟩, rfl⟩
  -- Step 1: Expand `Nat.Coprime i j` via Möbius inversion and pull `k` outermost.
  have hstep1 :
      cumulExpSum n t h =
        ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ) *
          ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ (Finset.Icc 1 m).filter (k ∣ ·),
            ∑ i ∈ (ratioIco t j).filter (k ∣ ·),
              stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ))) := by
    have hexp :
        cumulExpSum n t h =
          ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ ratioIco t j,
            ∑ k ∈ Finset.Icc 1 n,
              if k ∣ i ∧ k ∣ j then
                (μ k : ℂ) * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))
              else 0 := by
      rw [cumulExpSum]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hm).2
      have hfilt : coprimeIco t j = (ratioIco t j).filter (Nat.Coprime · j) := by
        ext i; simp only [coprimeIco, ratioIco, Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
      have hmul := congrArg (· * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ))))
        (hmoeb hi1 hj1 hjn)
      rw [Finset.sum_mul] at hmul
      convert hmul using 1
      · split_ifs <;> simp
      · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hexp]
    have hcomm :
        (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ ratioIco t j, ∑ k ∈ Finset.Icc 1 n,
            if k ∣ i ∧ k ∣ j then (μ k : ℂ) * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))
            else 0) =
          ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ ratioIco t j,
            if k ∣ i ∧ k ∣ j then (μ k : ℂ) * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))
            else 0 := by
      calc _ = ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 n,
                ∑ i ∈ ratioIco t j, if k ∣ i ∧ k ∣ j then
                  (μ k : ℂ) * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ))) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
                ∑ i ∈ ratioIco t j, if k ∣ i ∧ k ∣ j then
                  (μ k : ℂ) * stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ))) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : k ∣ j
    · simp only [hkj, and_true, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    · simp [hkj]
  -- Step 2: For each `k`, divide out `k` (`j = k * b`, `i = k * a`) and swap `m` and `b`.
  rw [hstep1]
  refine Finset.sum_congr rfl fun k hk ↦ congrArg ((μ k : ℂ) * ·) ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv :
      (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ (Finset.Icc 1 m).filter (k ∣ ·),
          ∑ i ∈ (ratioIco t j).filter (k ∣ ·),
            stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))) =
        ∑ m ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (m / k), ∑ a ∈ ratioIco t b,
          stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbij_j : (Finset.Icc 1 m).filter (k ∣ ·) = (Finset.Icc 1 (m / k)).image (k * ·) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hj1, hjm⟩, ⟨b, rfl⟩⟩
        exact ⟨b, ⟨Nat.pos_of_mul_pos_left hj1, (Nat.le_div_iff_mul_le hk1).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨b, ⟨hb1, hbm⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hk1 hb1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1).mp hbm⟩,
          ⟨b, rfl⟩⟩
    rw [hbij_j, Finset.sum_image (fun _ _ _ _ heq ↦ mul_left_cancel₀ (by omega) heq)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hbij_i : (ratioIco t (k * b)).filter (k ∣ ·) = (ratioIco t b).image (k * ·) := by
      ext i; simp only [ratioIco, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hi1, hikb⟩, hle⟩, ⟨a, rfl⟩⟩
        have ha1 : 1 ≤ a := by nlinarith
        have hab : a < b := by nlinarith
        push_cast at hle; rw [mul_div_mul_left _ _ hkR] at hle
        exact ⟨a, ⟨⟨ha1, hab⟩, hle⟩, rfl⟩
      · rintro ⟨a, ⟨⟨ha1, hab⟩, hle⟩, rfl⟩
        refine ⟨⟨⟨Nat.mul_pos hk1 ha1, Nat.mul_lt_mul_of_pos_left hab hk1⟩, ?_⟩, ⟨a, rfl⟩⟩
        push_cast; rwa [mul_div_mul_left _ _ hkR]
    rw [hbij_i, Finset.sum_image (fun _ _ _ _ heq ↦ mul_left_cancel₀ (by omega) heq)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; push_cast; field_simp [hkR]
  rw [hdiv]
  have hswap :
      (∑ m ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (m / k), ∑ a ∈ ratioIco t b,
          stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ)))) =
        ∑ b ∈ Finset.Icc 1 (n / k), ∑ m ∈ Finset.Icc (k * b) n, ∑ a ∈ ratioIco t b,
          stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ))) := by
    conv_lhs => rw [Finset.sum_sigma']
    conv_rhs => rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨m, b⟩ hp ↦ ?_)
      (fun ⟨m₁, b₁⟩ _ ⟨m₂, b₂⟩ _ heq ↦ ?_) (fun ⟨b, m⟩ hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      have hkbm : k * b ≤ m := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk1).mp hp.2.2
      exact ⟨⟨hp.2.1, (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact hkbm.trans hp.1.2)⟩,
        ⟨hkbm, hp.1.2⟩⟩
    · injection heq with h2 h1
      exact Sigma.ext h1 (heq_of_eq h2)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      have hm1 : 1 ≤ m := (Nat.mul_pos hk1 hq.1.1).trans_le hq.2.1
      have hbmk : b ≤ m / k := (Nat.le_div_iff_mul_le hk1).mpr (mul_comm b k ▸ hq.2.1)
      exact ⟨⟨m, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hq.2.2⟩,
        Finset.mem_Icc.mpr ⟨hq.1.1, hbmk⟩⟩, rfl⟩
  rw [hswap]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma norm_cumulExpSum_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {h : ℤ} (hh : h ≠ 0) :
    ‖cumulExpSum n t h‖ ≤
      (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((h.natAbs.divisors.card : ℝ) + 4) := by
  rw [cumulExpSum_eq_moebius]
  have hH1 : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1log_nn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hk_bound : ∀ k ∈ Finset.Icc 1 n,
      ‖(μ k : ℂ) * ∑ b ∈ Finset.Icc 1 (n / k), ∑ a ∈ ratioIco t b,
          ∑ m ∈ Finset.Icc (k * b) n, stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ)))‖ ≤
        (h.natAbs.divisors.card : ℝ) * (n : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ)) +
          2 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hmu : ‖(μ k : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    have hinner :
        ‖∑ b ∈ Finset.Icc 1 (n / k), ∑ a ∈ ratioIco t b,
            ∑ m ∈ Finset.Icc (k * b) n, stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ)))‖ ≤
          ∑ b ∈ Finset.Icc 1 (n / k),
            ((Nat.gcd h.natAbs b : ℝ) * (n : ℝ) + 2 * (b : ℝ) * (1 + Real.log (n : ℝ))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hbnk⟩
      have hlog_b : Real.log (b : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hb1) (by exact_mod_cast hbnk.trans (Nat.div_le_self n k))
      have hsub : ratioIco t b ⊆ Finset.range b :=
        fun a ha ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
      calc ‖∑ a ∈ ratioIco t b, ∑ m ∈ Finset.Icc (k * b) n,
              stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ)))‖
          ≤ ∑ a ∈ ratioIco t b, ‖∑ m ∈ Finset.Icc (k * b) n,
              stdExp ((m : ℝ) * ((h : ℝ) * (a : ℝ) / (b : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ ratioIco t b, Real.expSumCap (n : ℝ) ((h : ℝ) * (a : ℝ) / (b : ℝ)) :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_Icc_stdExp_le (Nat.mul_pos hk1 hb1) _
        _ ≤ ∑ a ∈ Finset.range b, Real.expSumCap (n : ℝ) ((h : ℝ) * (a : ℝ) / (b : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ Real.expSumCap_nonneg (Nat.cast_nonneg n) _
        _ ≤ (Nat.gcd h.natAbs b : ℝ) * (n : ℝ) + 2 * (b : ℝ) * (1 + Real.log (b : ℝ)) :=
            sum_range_expSumCap_div_le hh hb1 n
        _ ≤ (Nat.gcd h.natAbs b : ℝ) * (n : ℝ) + 2 * (b : ℝ) * (1 + Real.log (n : ℝ)) := by gcongr
    have hnk_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
      (le_div_iff₀ hkR).mpr (by exact_mod_cast Nat.div_mul_le_self n k)
    have hgcd_sum :
        ∑ b ∈ Finset.Icc 1 (n / k), (Nat.gcd h.natAbs b : ℝ) * (n : ℝ) ≤
          (h.natAbs.divisors.card : ℝ) * (n : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ)) := by
      rw [← Finset.sum_mul]
      calc (∑ b ∈ Finset.Icc 1 (n / k), (Nat.gcd h.natAbs b : ℝ)) * (n : ℝ)
          ≤ ((h.natAbs.divisors.card : ℝ) * ((n / k : ℕ) : ℝ)) * (n : ℝ) := by
            gcongr; exact sum_Icc_gcd_le_divisors_mul hH1 (n / k)
        _ ≤ ((h.natAbs.divisors.card : ℝ) * ((n : ℝ) / (k : ℝ))) * (n : ℝ) := by gcongr
        _ = (h.natAbs.divisors.card : ℝ) * (n : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ)) := by ring
    have hb_sum :
        ∑ b ∈ Finset.Icc 1 (n / k), 2 * (b : ℝ) * (1 + Real.log (n : ℝ)) ≤
          2 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      have hlin : ∑ b ∈ Finset.Icc 1 (n / k), (b : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ 2 := by
        calc ∑ b ∈ Finset.Icc 1 (n / k), (b : ℝ)
            ≤ ∑ _b ∈ Finset.Icc 1 (n / k), ((n / k : ℕ) : ℝ) :=
              Finset.sum_le_sum fun b hb ↦ by exact_mod_cast (Finset.mem_Icc.mp hb).2
          _ = ((n / k : ℕ) : ℝ) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [sq]
          _ ≤ ((n : ℝ) / (k : ℝ)) ^ 2 := by gcongr
      calc ∑ b ∈ Finset.Icc 1 (n / k), 2 * (b : ℝ) * (1 + Real.log (n : ℝ))
          = (2 * (1 + Real.log (n : ℝ))) * ∑ b ∈ Finset.Icc 1 (n / k), (b : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 * (1 + Real.log (n : ℝ))) * ((n : ℝ) / (k : ℝ)) ^ 2 := by gcongr
        _ = 2 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
    rw [norm_mul]
    calc ‖(μ k : ℂ)‖ * ‖∑ b ∈ Finset.Icc 1 (n / k), _‖
        ≤ 1 * ‖∑ b ∈ Finset.Icc 1 (n / k), _‖ := mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
      _ ≤ (∑ b ∈ Finset.Icc 1 (n / k), (Nat.gcd h.natAbs b : ℝ) * (n : ℝ)) +
            ∑ b ∈ Finset.Icc 1 (n / k), 2 * (b : ℝ) * (1 + Real.log (n : ℝ)) := by
          rw [one_mul, ← Finset.sum_add_distrib]; exact hinner
      _ ≤ _ := add_le_add hgcd_sum hb_sum
  calc ‖∑ k ∈ Finset.Icc 1 n, _‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n,
          ((h.natAbs.divisors.card : ℝ) * (n : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ)) +
            2 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2)) :=
        Finset.sum_le_sum hk_bound
    _ = (h.natAbs.divisors.card : ℝ) * (n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) +
          2 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) *
            (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (h.natAbs.divisors.card : ℝ) * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) +
          2 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * 2 := by
        gcongr
        · exact sum_Icc_inv_le_one_add_log n
        · exact sum_Icc_inv_sq_le n
    _ = (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((h.natAbs.divisors.card : ℝ) + 4) := by ring

end ExponentialSumBound

section DivisorWeightedFourier

private noncomputable def vinogradovDecay (n m : ℕ) : ℝ :=
  if m = 0 then 0 else min (1 / (m : ℝ)) ((n : ℝ) / (m : ℝ) ^ 2)

private lemma vinogradovDecay_nonneg (n m : ℕ) : 0 ≤ vinogradovDecay n m := by
  unfold vinogradovDecay
  split_ifs
  · exact le_rfl
  · exact le_min (by positivity) (by positivity)

private lemma norm_vinogradovCoeff_le_decay {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hαβ : α ≤ β)
    (hW : β - α + 1 / (n : ℝ) < 1) {h : ℤ} (hh : h ≠ 0) :
    ‖vinogradovCoeff α β (n : ℝ) h‖ ≤ vinogradovDecay n h.natAbs := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH_ne : h.natAbs ≠ 0 := (Int.natAbs_pos.mpr hh).ne'
  have habs : |(h : ℝ)| = (h.natAbs : ℝ) := by
    rcases Int.natAbs_eq h with heq | heq
    · conv_lhs => rw [heq, Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    · conv_lhs => rw [heq, Int.cast_neg, Int.cast_natCast]
      rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)
  have hsq : (h : ℝ) ^ 2 = (h.natAbs : ℝ) ^ 2 := by rw [← sq_abs, habs]
  rw [vinogradovDecay, ite_eq_right hH_ne]
  refine (norm_vinogradovCoeff_le hαβ hn_pos hW hh).trans (min_le_min ?_ ?_)
  · rw [habs]
    have h2pi : (2 : ℝ) / Real.pi ≤ 1 :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    calc 2 / (Real.pi * (h.natAbs : ℝ)) = (2 / Real.pi) * (1 / (h.natAbs : ℝ)) := by ring
      _ ≤ 1 * (1 / (h.natAbs : ℝ)) := by gcongr
      _ = 1 / (h.natAbs : ℝ) := one_mul _
  · rw [mul_pow, hsq]
    have h2pi2 : (2 : ℝ) / Real.pi ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    calc 2 * (n : ℝ) / (Real.pi ^ 2 * (h.natAbs : ℝ) ^ 2)
        = (2 / Real.pi ^ 2) * ((n : ℝ) / (h.natAbs : ℝ) ^ 2) := by ring
      _ ≤ 1 * ((n : ℝ) / (h.natAbs : ℝ) ^ 2) := by gcongr
      _ = (n : ℝ) / (h.natAbs : ℝ) ^ 2 := one_mul _

private lemma sum_Icc_vinogradovDecay_mul_divisors_le {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, vinogradovDecay n m * (m.divisors.card : ℝ) ≤
      5 * (1 + Real.log (n : ℝ)) ^ 2 := by
  classical
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
  have hswap :
      ∑ m ∈ Finset.Icc 1 M, vinogradovDecay n m * (m.divisors.card : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q) := by
    have hlhs :
        ∑ m ∈ Finset.Icc 1 M, vinogradovDecay n m * (m.divisors.card : ℝ) =
          ∑ m ∈ Finset.Icc 1 M, ∑ _d ∈ m.divisors, vinogradovDecay n m :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 / p.2⟩) (fun ⟨m, d⟩ hp ↦ ?_)
      (fun ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq ↦ ?_) (fun ⟨d, q⟩ hq ↦ ?_) (fun ⟨m, d⟩ hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hp.2
      have hd_le_m : d ≤ m := Nat.le_of_dvd hp.1.1 (Nat.dvd_of_mem_divisors hp.2)
      exact ⟨⟨hd1, hd_le_m.trans hp.1.2⟩, ⟨Nat.div_pos hd_le_m hd1, Nat.div_le_div_right hp.1.2⟩⟩
    · simp only [Finset.mem_sigma] at hp₁ hp₂
      injection heq with hd hq; subst hd
      have hm : m₁ = m₂ := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp₁.2),
          show m₁ / d₁ = m₂ / d₁ from hq, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp₂.2)]
      subst hm; rfl
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      have hdm : d * q ≤ M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
      have hpos : 1 ≤ d * q := Nat.mul_pos hq.1.1 hq.2.1
      refine ⟨⟨d * q, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hdm⟩,
        Nat.mem_divisors.mpr ⟨⟨q, rfl⟩, Nat.ne_of_gt hpos⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel_left _ hq.1.1]
    · simp only [Finset.mem_sigma] at hp
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp.2)]
  rw [hswap]
  have hsplit_d :
      Finset.Icc 1 M = (Finset.Icc 1 M).filter (· ≤ n) ∪ (Finset.Icc 1 M).filter (n < ·) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]
    rcases le_or_gt d n with h | h <;> simp [h, not_lt_of_ge, not_le_of_gt]
  have hdisj_d :
      Disjoint ((Finset.Icc 1 M).filter (· ≤ n)) ((Finset.Icc 1 M).filter (n < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit_d, Finset.sum_union hdisj_d]
  have hsmall_d :
      ∑ d ∈ (Finset.Icc 1 M).filter (· ≤ n),
          ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q) ≤
        3 * (1 + Real.log (n : ℝ)) ^ 2 := by
    have hinner : ∀ d ∈ (Finset.Icc 1 M).filter (· ≤ n),
        ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q) ≤
          (3 + Real.log (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdn⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      set Q : ℕ := n / d
      have hQ1 : 1 ≤ Q := Nat.div_pos hdn hd1
      have hsplit_q :
          Finset.Icc 1 (M / d) =
            (Finset.Icc 1 (M / d)).filter (· ≤ Q) ∪ (Finset.Icc 1 (M / d)).filter (Q < ·) := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter]
        rcases le_or_gt q Q with h | h <;> simp [h, not_lt_of_ge, not_le_of_gt]
      have hdisj_q :
          Disjoint ((Finset.Icc 1 (M / d)).filter (· ≤ Q))
            ((Finset.Icc 1 (M / d)).filter (Q < ·)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hsplit_q, Finset.sum_union hdisj_q]
      have hq_lo :
          ∑ q ∈ (Finset.Icc 1 (M / d)).filter (· ≤ Q), vinogradovDecay n (d * q) ≤
            (1 + Real.log (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
        have hsub : (Finset.Icc 1 (M / d)).filter (· ≤ Q) ⊆ Finset.Icc 1 Q := fun q hq ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
            (Finset.mem_filter.mp hq).2⟩
        have hlogQ : Real.log (Q : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hQ1) (by exact_mod_cast Nat.div_le_self n d)
        calc ∑ q ∈ (Finset.Icc 1 (M / d)).filter (· ≤ Q), vinogradovDecay n (d * q)
            ≤ ∑ q ∈ (Finset.Icc 1 (M / d)).filter (· ≤ Q),
                ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (q : ℝ)) :=
              Finset.sum_le_sum fun q hq ↦ by
                have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
                rw [vinogradovDecay, ite_eq_right (Nat.mul_pos hd1 hq1).ne']
                exact (min_le_left _ _).trans_eq (by push_cast; ring)
          _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (q : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = ((1 : ℝ) / (d : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) :=
              (Finset.mul_sum ..).symm
          _ ≤ ((1 : ℝ) / (d : ℝ)) * (1 + Real.log (Q : ℝ)) := by
              gcongr; exact sum_Icc_inv_le_one_add_log Q
          _ ≤ ((1 : ℝ) / (d : ℝ)) * (1 + Real.log (n : ℝ)) := by gcongr
          _ = (1 + Real.log (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := mul_comm _ _
      have hq_hi :
          ∑ q ∈ (Finset.Icc 1 (M / d)).filter (Q < ·), vinogradovDecay n (d * q) ≤
            2 * ((1 : ℝ) / (d : ℝ)) := by
        have hfilt_eq : (Finset.Icc 1 (M / d)).filter (Q < ·) = Finset.Ioc Q (M / d) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hfilt_eq]
        have hn_le_2dQ : (n : ℝ) ≤ 2 * (d : ℝ) * (Q : ℝ) := by
          have hlt : n < d * (Q + 1) := Nat.lt_mul_div_succ n hd1
          exact_mod_cast (by nlinarith : n ≤ 2 * d * Q)
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
        calc ∑ q ∈ Finset.Ioc Q (M / d), vinogradovDecay n (d * q)
            ≤ ∑ q ∈ Finset.Ioc Q (M / d),
                ((n : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) :=
              Finset.sum_le_sum fun q hq ↦ by
                have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
                rw [vinogradovDecay, ite_eq_right (Nat.mul_pos hd1 hq1).ne']
                exact (min_le_right _ _).trans_eq (by push_cast; ring)
          _ = ((n : ℝ) / (d : ℝ) ^ 2) * ∑ q ∈ Finset.Ioc Q (M / d), (1 : ℝ) / (q : ℝ) ^ 2 :=
              (Finset.mul_sum ..).symm
          _ ≤ ((n : ℝ) / (d : ℝ) ^ 2) * (1 / (Q : ℝ)) := by
              gcongr; exact sum_Ioc_inv_sq_le hQ1 (M / d)
          _ = (n : ℝ) / ((d : ℝ) ^ 2 * (Q : ℝ)) := by ring
          _ ≤ (2 * (d : ℝ) * (Q : ℝ)) / ((d : ℝ) ^ 2 * (Q : ℝ)) := by gcongr
          _ = 2 * ((1 : ℝ) / (d : ℝ)) := by field_simp [hdR.ne', hQR.ne']
      linarith
    have hsub_d : (Finset.Icc 1 M).filter (· ≤ n) ⊆ Finset.Icc 1 n := fun d hd ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1,
        (Finset.mem_filter.mp hd).2⟩
    calc ∑ d ∈ (Finset.Icc 1 M).filter (· ≤ n),
            ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q)
        ≤ ∑ d ∈ (Finset.Icc 1 M).filter (· ≤ n),
            (3 + Real.log (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hinner
      _ ≤ ∑ d ∈ Finset.Icc 1 n, (3 + Real.log (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ ↦ by positivity
      _ = (3 + Real.log (n : ℝ)) * ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ (3 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) := by
          gcongr; exact sum_Icc_inv_le_one_add_log n
      _ ≤ 3 * (1 + Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hlarge_d :
      ∑ d ∈ (Finset.Icc 1 M).filter (n < ·),
          ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q) ≤ 2 := by
    have hfilt_eq : (Finset.Icc 1 M).filter (n < ·) = Finset.Ioc n M := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hfilt_eq]
    have hinner : ∀ d ∈ Finset.Ioc n M,
        ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q) ≤
          2 * (n : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := fun d hd ↦ by
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      calc ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q)
          ≤ ∑ q ∈ Finset.Icc 1 (M / d),
              ((n : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) :=
            Finset.sum_le_sum fun q hq ↦ by
              have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
              rw [vinogradovDecay, ite_eq_right (Nat.mul_pos hd1 hq1).ne']
              exact (min_le_right _ _).trans_eq (by push_cast; ring)
        _ = ((n : ℝ) / (d : ℝ) ^ 2) * ∑ q ∈ Finset.Icc 1 (M / d), (1 : ℝ) / (q : ℝ) ^ 2 :=
            (Finset.mul_sum ..).symm
        _ ≤ ((n : ℝ) / (d : ℝ) ^ 2) * 2 := by gcongr; exact sum_Icc_inv_sq_le (M / d)
        _ = 2 * (n : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc ∑ d ∈ Finset.Ioc n M, ∑ q ∈ Finset.Icc 1 (M / d), vinogradovDecay n (d * q)
        ≤ ∑ d ∈ Finset.Ioc n M, 2 * (n : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum hinner
      _ = 2 * (n : ℝ) * ∑ d ∈ Finset.Ioc n M, (1 : ℝ) / (d : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ 2 * (n : ℝ) * (1 / (n : ℝ)) := by gcongr; exact sum_Ioc_inv_sq_le hn M
      _ = 2 := by field_simp [hnR.ne']
  nlinarith

private noncomputable def divisorWeightNat (n m : ℕ) : ℝ :=
  vinogradovDecay n m * ((m.divisors.card : ℝ) + 4)

private lemma divisorWeightNat_zero (n : ℕ) : divisorWeightNat n 0 = 0 := by
  simp [divisorWeightNat, vinogradovDecay]

private lemma divisorWeightNat_nonneg (n m : ℕ) : 0 ≤ divisorWeightNat n m :=
  mul_nonneg (vinogradovDecay_nonneg n m) (by positivity)

private lemma sum_range_divisorWeightNat_le {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ m ∈ Finset.range M, divisorWeightNat n m ≤ 25 * (1 + Real.log (n : ℝ)) ^ 2 := by
  have hsub :
      ∑ m ∈ Finset.range M, divisorWeightNat n m ≤
        ∑ m ∈ Finset.Icc 1 M, divisorWeightNat n m := by
    rcases M with _ | M'
    · simp
    · have hsplit : Finset.range (M' + 1) = insert 0 (Finset.Icc 1 M') := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), divisorWeightNat_zero, zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ M'))
        fun _ _ _ ↦ divisorWeightNat_nonneg n _
  have h5 :
      ∑ m ∈ Finset.Icc 1 M, divisorWeightNat n m ≤
        5 * ∑ m ∈ Finset.Icc 1 M, vinogradovDecay n m * (m.divisors.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hcard1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
    have hnn := vinogradovDecay_nonneg n m
    dsimp only [divisorWeightNat]; nlinarith
  calc ∑ m ∈ Finset.range M, divisorWeightNat n m
      ≤ 5 * ∑ m ∈ Finset.Icc 1 M, vinogradovDecay n m * (m.divisors.card : ℝ) := hsub.trans h5
    _ ≤ 5 * (5 * (1 + Real.log (n : ℝ)) ^ 2) := by
        gcongr; exact sum_Icc_vinogradovDecay_mul_divisors_le hn M
    _ = 25 * (1 + Real.log (n : ℝ)) ^ 2 := by ring

private lemma summable_divisorWeightInt {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun h : ℤ ↦ divisorWeightNat n h.natAbs) := by
  have hnat : Summable (divisorWeightNat n) :=
    summable_of_sum_range_le (divisorWeightNat_nonneg n) (sum_range_divisorWeightNat_le hn)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat.congr fun _ ↦ by simp, hnat.congr fun _ ↦ by simp⟩

private lemma tsum_divisorWeightInt_le {n : ℕ} (hn : 1 ≤ n) :
    ∑' h : ℤ, divisorWeightNat n h.natAbs ≤ 50 * (1 + Real.log (n : ℝ)) ^ 2 := by
  have hnat : Summable (divisorWeightNat n) :=
    summable_of_sum_range_le (divisorWeightNat_nonneg n) (sum_range_divisorWeightNat_le hn)
  have hnat_tsum : ∑' m : ℕ, divisorWeightNat n m ≤ 25 * (1 + Real.log (n : ℝ)) ^ 2 :=
    Real.tsum_le_of_sum_range_le (divisorWeightNat_nonneg n) (sum_range_divisorWeightNat_le hn)
  have h1 : Summable (fun m : ℕ ↦ divisorWeightNat n (m : ℤ).natAbs) :=
    hnat.congr fun m ↦ by rw [Int.natAbs_natCast]
  have h2 : Summable (fun m : ℕ ↦ divisorWeightNat n (-(m : ℤ)).natAbs) :=
    hnat.congr fun m ↦ by rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hsplit := Summable.tsum_of_nat_of_neg (f := fun h : ℤ ↦ divisorWeightNat n h.natAbs) h1 h2
  rw [hsplit]
  have heq1 : (∑' m : ℕ, divisorWeightNat n (m : ℤ).natAbs) = ∑' m : ℕ, divisorWeightNat n m :=
    tsum_congr fun m ↦ by rw [Int.natAbs_natCast]
  have heq2 : (∑' m : ℕ, divisorWeightNat n (-(m : ℤ)).natAbs) = ∑' m : ℕ, divisorWeightNat n m :=
    tsum_congr fun m ↦ by rw [Int.natAbs_neg, Int.natAbs_natCast]
  rw [heq1, heq2, Int.natAbs_zero, divisorWeightNat_zero, sub_zero]
  linarith

private lemma abs_sum_vinogradovWindow_sub_le {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {α β : ℝ} (hαβ : α ≤ β) (hW : β - α + 1 / (n : ℝ) < 1) :
    |(∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
          vinogradovWindow α β (n : ℝ) ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
        (β - α + 1 / (n : ℝ)) *
          (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ((coprimeIco t j).card : ℝ))| ≤
      50 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hHasSum_all :
      HasSum (fun h : ℤ ↦ vinogradovCoeff α β (n : ℝ) h * cumulExpSum n t h)
        ((∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
          vinogradovWindow α β (n : ℝ) ((m : ℝ) * (i : ℝ) / (j : ℝ)) : ℝ) : ℂ) := by
    have hsum3 :
        HasSum (fun h : ℤ ↦
          ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            vinogradovCoeff α β (n : ℝ) h *
              stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ))))
          (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            (vinogradovWindow α β (n : ℝ) ((m : ℝ) * (i : ℝ) / (j : ℝ)) : ℂ)) :=
      hasSum_sum fun m _ ↦ hasSum_sum fun j _ ↦ hasSum_sum fun i _ ↦
        hasSum_vinogradovCoeff_mul_stdExp hαβ hn_pos hW ((m : ℝ) * (i : ℝ) / (j : ℝ))
    have hcongr :
        (fun h : ℤ ↦
          ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            vinogradovCoeff α β (n : ℝ) h *
              stdExp ((h : ℝ) * ((m : ℝ) * (i : ℝ) / (j : ℝ)))) =
        (fun h : ℤ ↦ vinogradovCoeff α β (n : ℝ) h * cumulExpSum n t h) := by
      funext h; rw [cumulExpSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    rw [hcongr] at hsum3
    simpa only [Complex.ofReal_sum] using hsum3
  have hzero_term :
      vinogradovCoeff α β (n : ℝ) 0 * cumulExpSum n t 0 =
        (((β - α + 1 / (n : ℝ)) *
          (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ((coprimeIco t j).card : ℝ)) : ℝ) : ℂ) := by
    rw [vinogradovCoeff_zero hαβ hn_pos hW, cumulExpSum]
    simp only [Int.cast_zero, zero_mul, stdExp_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  let f_nz : ℤ → ℂ := fun h ↦
    if h = 0 then 0 else vinogradovCoeff α β (n : ℝ) h * cumulExpSum n t h
  have hHasSum_nz :
      HasSum f_nz
        (((∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            vinogradovWindow α β (n : ℝ) ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
          (β - α + 1 / (n : ℝ)) *
            (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
              ((coprimeIco t j).card : ℝ)) : ℝ) : ℂ) := by
    have hsub := hHasSum_all.sub
      (hasSum_ite_eq (0 : ℤ) (vinogradovCoeff α β (n : ℝ) 0 * cumulExpSum n t 0))
    have hsub' : HasSum f_nz
        (((∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            vinogradovWindow α β (n : ℝ) ((m : ℝ) * (i : ℝ) / (j : ℝ)) : ℝ) : ℂ) -
          vinogradovCoeff α β (n : ℝ) 0 * cumulExpSum n t 0) :=
      hsub.congr_fun fun h ↦ by dsimp only [f_nz]; split_ifs with hh <;> simp [hh]
    rwa [hzero_term, ← Complex.ofReal_sub] at hsub'
  have hpt_bd : ∀ h : ℤ,
      ‖f_nz h‖ ≤ (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * divisorWeightNat n h.natAbs := fun h ↦ by
    dsimp only [f_nz]
    split_ifs with hh
    · rw [norm_zero]; exact mul_nonneg (by positivity) (divisorWeightNat_nonneg n _)
    · rw [norm_mul]
      calc ‖vinogradovCoeff α β (n : ℝ) h‖ * ‖cumulExpSum n t h‖
          ≤ vinogradovDecay n h.natAbs *
              ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ((h.natAbs.divisors.card : ℝ) + 4)) :=
            mul_le_mul (norm_vinogradovCoeff_le_decay hn hαβ hW hh)
              (norm_cumulExpSum_le hn t hh) (norm_nonneg _) (vinogradovDecay_nonneg n _)
        _ = (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * divisorWeightNat n h.natAbs := by
            dsimp only [divisorWeightNat]; ring
  have hmaj_summ :
      Summable (fun h : ℤ ↦ (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * divisorWeightNat n h.natAbs) :=
    (summable_divisorWeightInt hn).mul_left _
  have hnorm_summ : Summable (fun h : ℤ ↦ ‖f_nz h‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_bd hmaj_summ
  have habs_eq :
      |(∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
          vinogradovWindow α β (n : ℝ) ((m : ℝ) * (i : ℝ) / (j : ℝ))) -
        (β - α + 1 / (n : ℝ)) *
          (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ((coprimeIco t j).card : ℝ))| =
        ‖∑' h : ℤ, f_nz h‖ := by
    rw [hHasSum_nz.tsum_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq]
  calc ‖∑' h : ℤ, f_nz h‖
      ≤ ∑' h : ℤ, ‖f_nz h‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' h : ℤ, (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * divisorWeightNat n h.natAbs :=
        hnorm_summ.tsum_le_tsum hpt_bd hmaj_summ
    _ = (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * ∑' h : ℤ, divisorWeightNat n h.natAbs :=
        tsum_mul_left
    _ ≤ (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) * (50 * (1 + Real.log (n : ℝ)) ^ 2) := by
        gcongr; exact tsum_divisorWeightInt_le hn
    _ = 50 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by ring

end DivisorWeightedFourier

section MainAsymptotic

private lemma vinogradovWindow_eq_fract (α β J z : ℝ) :
    vinogradovWindow α β J z = vinogradovWindow α β J (Int.fract z) := by
  have hper := (periodic_vinogradovWindow α β J).int_mul ⌊z⌋ (Int.fract z)
  rwa [mul_one, Int.fract_add_floor] at hper

private lemma torusIntervalDist_ge_inv_of_fract_ge {J u z : ℝ} (hu : 2 / J ≤ u)
    (hz : u ≤ Int.fract z) : 1 / J ≤ torusIntervalDist (Int.fract z) (1 / J) (u - 1 / J) := by
  have h2J : 1 / J + 1 / J = 2 / J := by ring
  rw [torusIntervalDist_def]
  refine le_csInf ⟨_, 1 / J, Set.left_mem_Icc.mpr (by linarith), rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only; obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (Int.fract z - y); rw [hk]
  have hlt1 : Int.fract z < 1 := Int.fract_lt_one z
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    exact (by linarith [hy.2] : 1 / J ≤ Int.fract z - y - (k : ℝ)).trans (le_abs_self _)
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact (by linarith [hy.1] : 1 / J ≤ -((Int.fract z - y) - (k : ℝ))).trans (neg_le_abs _)

private lemma coprimeFracSum_zero_right (m : ℕ) (t : ℝ) : coprimeFracSum m t 0 = 0 := by
  rw [coprimeFracSum_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨_, _, hlt⟩
  linarith [Int.fract_nonneg ((m : ℝ) * (i : ℝ) / (j : ℝ))]

/-- **Theorem 2, part 1 cumulative sum (`BalancedWords4.tex:106-110`, sharpened to
$(\log n)^3`)**: uniform quantitative asymptotic formula for the cumulative coprime-fraction box
count: there exists an absolute constant $C > 0$ such that for all integers $n \ge 2$ and all
$t, u \in [0, 1]$,
$$\left|\left(1 + \sum_{m=1}^{n} A(m, t, u)\right) - \frac{t u}{\pi^2} n^3\right| \le
C n^2 (\log n)^3.$$ -/
theorem exists_abs_one_add_sum_coprimeFracSum_sub_le :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) -
          t * u * (n : ℝ) ^ 3 / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀, hbase⟩ := exists_abs_one_add_sum_coprimeFracSum_one_sub_le
  refine ⟨1393 + 4 * C₀, by positivity, fun n hn t ⟨ht0, ht1⟩ u ⟨hu0, hu1⟩ ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog2 := one_le_two_mul_log hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1log3 : (1 + Real.log (n : ℝ)) ^ 3 ≤ 27 * (Real.log (n : ℝ)) ^ 3 := by
    have hnn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith
    calc (1 + Real.log (n : ℝ)) ^ 3 ≤ (3 * Real.log (n : ℝ)) ^ 3 := by gcongr; linarith
      _ = 27 * (Real.log (n : ℝ)) ^ 3 := by ring
  have h1_le_log3 : (1 : ℝ) ≤ 8 * (Real.log (n : ℝ)) ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (2 * Real.log (n : ℝ)) ^ 3 := by gcongr
      _ = 8 * (Real.log (n : ℝ)) ^ 3 := by ring
  have hlog_le_log3 : Real.log (n : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 3 := by
    have hsq : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    nlinarith
  rcases hu0.eq_or_lt with rfl | hu_pos
  · have hsum0 : ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 0 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ coprimeFracSum_zero_right m t
    rw [hsum0]
    simp only [add_zero, Nat.cast_one, mul_zero, zero_mul, zero_div, sub_zero, abs_one]
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hpos3 : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by positivity
    nlinarith
  let z : ℕ → ℕ → ℕ → ℝ := fun m j i ↦ (m : ℝ) * (i : ℝ) / (j : ℝ)
  let Su : ℕ → ℕ → Finset ℕ := fun m j ↦ (coprimeIco t j).filter fun i ↦ Int.fract (z m j i) < u
  let A1 : ℝ := ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ((coprimeIco t j).card : ℝ)
  let Aplus : ℝ := ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ((Su m j).card : ℝ)
  have hA_eq :
      ((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) = 1 + (n : ℝ) + Aplus := by
    have hnat : 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u =
        1 + n + ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, (Su m j).card := by
      rw [one_add_sum_coprimeFracSum_eq n ht0 hu_pos]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card ?_
      ext i; simp only [Su, z, coprimeIco, Finset.mem_filter]; tauto
    rw [hnat]; push_cast; rfl
  have hA1_eq :
      ((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) = 1 + (n : ℝ) + A1 := by
    have hnat : 1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 =
        1 + n + ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, (coprimeIco t j).card := by
      rw [one_add_sum_coprimeFracSum_eq n ht0 zero_lt_one]; congr 1
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg Finset.card ?_
      ext i; simp only [coprimeIco, Finset.mem_filter, Int.fract_lt_one, and_true]
    rw [hnat]; push_cast; rfl
  have hAplus_nn : 0 ≤ Aplus :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hA1_nn : 0 ≤ A1 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hAplus_le_A1 : Aplus ≤ A1 :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hA1_le : A1 ≤ (n : ℝ) ^ 3 := by
    calc A1 ≤ ∑ _m ∈ Finset.Icc 1 n, ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
          calc ∑ j ∈ Finset.Icc 1 m, ((coprimeIco t j).card : ℝ)
              ≤ ∑ _j ∈ Finset.Icc 1 m, (n : ℝ) := Finset.sum_le_sum fun j hj ↦ by
                have hcard : (coprimeIco t j).card ≤ n :=
                  ((Finset.card_le_card (Finset.filter_subset _ _)).trans
                    (by simp [Nat.card_Ico])).trans ((Finset.mem_Icc.mp hj).2.trans hmn)
                exact_mod_cast hcard
            _ ≤ ∑ _j ∈ Finset.Icc 1 n, (n : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
                  fun _ _ _ ↦ Nat.cast_nonneg n
      _ = (n : ℝ) ^ 3 := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_succ, mul_assoc]
  have hinv_A1 : (1 / (n : ℝ)) * A1 ≤ (n : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hA1_le (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  have h1log3_ge1 : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
  have hn2_le_err : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hup : Aplus - u * A1 ≤ 51 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
    by_cases hhi : u ≤ 1 - 2 / (n : ℝ)
    · have hW : u - 0 + 1 / (n : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith [show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]
      have hbd := (abs_le.mp (abs_sum_vinogradovWindow_sub_le hn1 t hu0 hW)).2
      have hA_W : Aplus ≤ ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            vinogradovWindow 0 u (n : ℝ) (z m j i) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ by
          calc ((Su m j).card : ℝ) = ∑ i ∈ Su m j, vinogradovWindow 0 u (n : ℝ) (z m j i) := by
                rw [show ((Su m j).card : ℝ) = ∑ _i ∈ Su m j, (1 : ℝ) by simp]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [vinogradovWindow_eq_fract]
                exact (vinogradovWindow_eq_one_of_mem_Icc hn_pos
                  ⟨Int.fract_nonneg _, (Finset.mem_filter.mp hi).2.le⟩).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ vinogradovWindow_nonneg _ _ _ _
      dsimp only [A1, z] at hA_W hinv_A1 ⊢
      linarith [show (u - 0 + 1 / (n : ℝ)) * A1 = u * A1 + (1 / (n : ℝ)) * A1 by
        dsimp only [A1]; ring]
    · push Not at hhi
      have h1 : (1 - u) * A1 ≤ (2 / (n : ℝ)) * A1 :=
        mul_le_mul_of_nonneg_right (by linarith) hA1_nn
      calc Aplus - u * A1 ≤ A1 - u * A1 := by linarith
        _ = (1 - u) * A1 := by ring
        _ ≤ (2 / (n : ℝ)) * A1 := h1
        _ = 2 * ((1 / (n : ℝ)) * A1) := by ring
        _ ≤ 2 * (n : ℝ) ^ 2 := by linarith
        _ ≤ 51 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
            have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
            nlinarith
  have hlo : -(51 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3) ≤ Aplus - u * A1 := by
    by_cases hlo_u : 2 / (n : ℝ) ≤ u
    · have h2 : 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
      have hαβ : 1 / (n : ℝ) ≤ u - 1 / (n : ℝ) := by linarith
      have hW : (u - 1 / (n : ℝ)) - 1 / (n : ℝ) + 1 / (n : ℝ) < 1 := by
        have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith
      have hbd := (abs_le.mp (abs_sum_vinogradovWindow_sub_le hn1 t hαβ hW)).1
      have hW_A : (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ coprimeIco t j,
            vinogradovWindow (1 / (n : ℝ)) (u - 1 / (n : ℝ)) (n : ℝ) (z m j i)) ≤ Aplus :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ by
          calc _ = ∑ i ∈ Su m j,
                  vinogradovWindow (1 / (n : ℝ)) (u - 1 / (n : ℝ)) (n : ℝ) (z m j i) :=
                (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ by
                  have hge : u ≤ Int.fract (z m j i) := by
                    by_contra hlt; push Not at hlt
                    exact hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)
                  rw [vinogradovWindow_eq_fract]
                  exact vinogradovWindow_eq_zero_of_ge_inv hαβ hn_pos
                    (torusIntervalDist_ge_inv_of_fract_ge hlo_u hge)).symm
            _ ≤ ∑ _i ∈ Su m j, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ vinogradovWindow_le_one _ _ _ _
            _ = ((Su m j).card : ℝ) := by simp
      dsimp only [A1, z] at hW_A hinv_A1 ⊢
      linarith [show ((u - 1 / (n : ℝ)) - 1 / (n : ℝ) + 1 / (n : ℝ)) * A1 =
        u * A1 - (1 / (n : ℝ)) * A1 by dsimp only [A1]; ring]
    · push Not at hlo_u
      have h1 : u * A1 ≤ (2 / (n : ℝ)) * A1 := mul_le_mul_of_nonneg_right hlo_u.le hA1_nn
      have h2 : u * A1 ≤ 51 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 :=
        calc u * A1 ≤ (2 / (n : ℝ)) * A1 := h1
          _ = 2 * ((1 / (n : ℝ)) * A1) := by ring
          _ ≤ 2 * (n : ℝ) ^ 2 := by linarith
          _ ≤ 51 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := by
              have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
              nlinarith
      linarith
  have hmid : |Aplus - u * A1| ≤ 51 * 27 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 :=
    calc |Aplus - u * A1| ≤ 51 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) ^ 3 := abs_le.mpr ⟨hlo, hup⟩
      _ ≤ 51 * (n : ℝ) ^ 2 * (27 * (Real.log (n : ℝ)) ^ 3) := by gcongr
      _ = 51 * 27 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
  have hdecomp :
      ((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) -
          t * u * (n : ℝ) ^ 3 / Real.pi ^ 2 =
        (1 - u) * (1 + (n : ℝ)) + (Aplus - u * A1) +
          u * (((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) -
            t * (n : ℝ) ^ 3 / Real.pi ^ 2) := by rw [hA_eq, hA1_eq]; ring
  rw [hdecomp]
  have hlin_bd : |(1 - u) * (1 + (n : ℝ))| ≤ 16 * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    nlinarith [sq_nonneg (n : ℝ)]
  have hu_base :
      |u * (((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) -
          t * (n : ℝ) ^ 3 / Real.pi ^ 2)| ≤
        4 * C₀ * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
    rw [abs_mul, abs_of_nonneg hu0]
    calc u * |((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) -
            t * (n : ℝ) ^ 3 / Real.pi ^ 2|
        ≤ 1 * (C₀ * (n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
          mul_le_mul hu1 (hbase n hn t ⟨ht0, ht1⟩) (abs_nonneg _) zero_le_one
      _ = C₀ * (n : ℝ) ^ 2 * Real.log (n : ℝ) := one_mul _
      _ ≤ C₀ * (n : ℝ) ^ 2 * (4 * (Real.log (n : ℝ)) ^ 3) := by gcongr
      _ = 4 * C₀ * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by ring
  have htri1 := abs_add_le ((1 - u) * (1 + (n : ℝ)) + (Aplus - u * A1))
    (u * (((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t 1 : ℕ) : ℝ) -
      t * (n : ℝ) ^ 3 / Real.pi ^ 2))
  have htri2 := abs_add_le ((1 - u) * (1 + (n : ℝ))) (Aplus - u * A1)
  linarith

/-- **Theorem 2, part 1 cumulative sum (`BalancedWords4.tex:106-110`)**: uniform quantitative
asymptotic formula for the cumulative coprime-fraction box count with error
$O(n^2 (\log n)^{15/2})$ for all $n \ge 2$ and $t, u \in [0, 1]$. -/
theorem exists_abs_one_add_sum_coprimeFracSum_sub_le_rpow :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 2 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) -
          t * u * (n : ℝ) ^ 3 / Real.pi ^ 2| ≤
        C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_one_add_sum_coprimeFracSum_sub_le
  refine ⟨32 * C, by positivity, fun n hn t ht u hu ↦ ?_⟩
  have hlog2 := one_le_two_mul_log hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hrpow_lb : (1 / 32 : ℝ) ≤ (Real.log (n : ℝ)) ^ (9 / 2 : ℝ) := by
    calc (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℝ) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (9 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (Real.log (n : ℝ)) ^ (9 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hpow_split :
      (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) =
        (Real.log (n : ℝ)) ^ 3 * (Real.log (n : ℝ)) ^ (9 / 2 : ℝ) := by
    rw [show (15 / 2 : ℝ) = ((3 : ℕ) : ℝ) + (9 / 2 : ℝ) by norm_num,
      Real.rpow_add hlog_pos, Real.rpow_natCast]
  have hlog3_le : (Real.log (n : ℝ)) ^ 3 ≤ 32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by
    rw [hpow_split]; nlinarith [pow_nonneg hlog_pos.le 3]
  calc |((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) -
          t * u * (n : ℝ) ^ 3 / Real.pi ^ 2|
      ≤ C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := hbd n hn t ht u hu
    _ ≤ C * (n : ℝ) ^ 2 * (32 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by gcongr
    _ = (32 * C) * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) := by ring

/-- **Theorem 2, part 1 cumulative sum (`BalancedWords4.tex:106-110`)**: asymptotic `BigO`
formulation of the cumulative coprime-fraction box count for any fixed $t, u \in [0, 1]$:
$$(1 + \sum_{m=1}^{n} A(m, t, u)) - \frac{t u}{\pi^2} n^3 = O\bigl(n^2 (\log n)^{15/2}\bigr).$$ -/
theorem one_add_sum_coprimeFracSum_sub_isBigO {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (fun n : ℕ ↦ ((1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u : ℕ) : ℝ) -
        t * u * (n : ℝ) ^ 3 / Real.pi ^ 2)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_one_add_sum_coprimeFracSum_sub_le_rpow
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnn : 0 ≤ (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ (15 / 2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlog_nn _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn, ← mul_assoc]
  exact hbd n hn t ht u hu

end MainAsymptotic

end Papers.arxiv_2103_13619
