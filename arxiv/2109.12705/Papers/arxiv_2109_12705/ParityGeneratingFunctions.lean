module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Sprittulla, "The ordered Bell numbers
   as weighted sums of odd or even Stirling numbers of the second kind", arXiv:2109.12705,
   https://arxiv.org/abs/2109.12705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2109_12705.GeneratingFunctions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Parity Harmonic Generating Functions (Remark 1 of `arXiv:2109.12705`)

This module formalizes Remark 1 of Jacob Sprittulla's paper (*The ordered Bell numbers as weighted
sums of odd or even Stirling numbers of the second kind*, `arXiv:2109.12705`, `main.tex:184-199`)
with the swapped right-hand sides repaired, and independently of
`Papers.arxiv_2109_12705.BoyadzhievIdentities`:

- $\mathcal{H}_e(X) = \sum_{n=0}^{\infty} H_e(n) \frac{X^n}{n!} =
  -\frac{1}{2} \bigl(X + \log(2 - e^X)\bigr)$ formally and
  $-\frac{1}{2} \log\bigl(e^x (2 - e^x)\bigr)$ for $|x| < \log 2$.
- $\mathcal{H}_o(X) = \sum_{n=0}^{\infty} H_o(n) \frac{X^n}{n!} =
  \frac{1}{2} \bigl(X - \log(2 - e^X)\bigr)$ formally and
  $\mathrm{artanh}(e^x - 1) = \frac{1}{2} \log\bigl(\frac{e^x}{2 - e^x}\bigr)$ for $|x| < \log 2$.
- Direct deduction of `\eqref{eq:sum5}` ($H_e(n) = H_o(n) = B(n - 1)$ for $n \ge 2$) from these
  generating functions without appealing to `\eqref{eq:sum3}` (`main.tex:198`).

## Main declarations

- `Papers.arxiv_2109_12705.evenHarmonicSeries`, `Papers.arxiv_2109_12705.oddHarmonicSeries`,
  `Papers.arxiv_2109_12705.evenHarmonicSeries_eq`,
  `Papers.arxiv_2109_12705.oddHarmonicSeries_eq`: formal exponential generating series of
  $H_e(n)$ and $H_o(n)$.
- `Papers.arxiv_2109_12705.derivative_oddHarmonicSeries`,
  `Papers.arxiv_2109_12705.derivative_evenHarmonicSeries`,
  `Papers.arxiv_2109_12705.eq_sum5_of_egf`: formal derivative identities
  $\mathcal{H}_o'(X) = \mathcal{B}(X)$ and $\mathcal{H}_e'(X) = \mathcal{B}(X) - 1$, yielding
  `\eqref{eq:sum5}` directly.
- `Papers.arxiv_2109_12705.artanh_exp_sub_one_eq`,
  `Papers.arxiv_2109_12705.hasSum_evenHarmonicStirlingSum_div_factorial`,
  `Papers.arxiv_2109_12705.hasSum_oddHarmonicStirlingSum_div_factorial`,
  `Papers.arxiv_2109_12705.tsum_evenHarmonicStirlingSum_div_factorial`,
  `Papers.arxiv_2109_12705.tsum_oddHarmonicStirlingSum_div_factorial`: convergent real-analytic
  generating functions for $|x| < \log 2$.

## Source correspondence

Source file: `main.tex` (`arXiv:2109.12705`):

- Remark 1 (`main.tex:184-199`) and `\eqref{eq:sum5}` (`main.tex:151-157`):
  `evenHarmonicSeries_eq`, `oddHarmonicSeries_eq`, `derivative_oddHarmonicSeries`,
  `derivative_evenHarmonicSeries`, `eq_sum5_of_egf`, `artanh_exp_sub_one_eq`,
  `hasSum_evenHarmonicStirlingSum_div_factorial`, `hasSum_oddHarmonicStirlingSum_div_factorial`,
  `tsum_evenHarmonicStirlingSum_div_factorial`, `tsum_oddHarmonicStirlingSum_div_factorial`.

## Formalization Notes

In Remark 1 (`main.tex:190-197`), the generating functions for $H_e(n)$ and $H_o(n)$ are printed
with their right-hand sides interchanged; this module establishes the correct assignments, and
`Papers/arxiv_2109_12705/Errata.lean` provides formal and real-analytic counterexamples to the
printed equations.
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2109_12705

section HarmonicSeriesDefs

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series
$\mathcal{H}_e(X) = \sum_{n=0}^{\infty} H_e(n) \frac{X^n}{n!}$ of `evenHarmonicStirlingSum` over a
commutative $\mathbb{Q}$-algebra $R$. -/
def evenHarmonicSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((evenHarmonicStirlingSum n : ℚ) / (n.factorial : ℚ))

/-- Formal exponential generating series
$\mathcal{H}_o(X) = \sum_{n=0}^{\infty} H_o(n) \frac{X^n}{n!}$ of `oddHarmonicStirlingSum` over a
commutative $\mathbb{Q}$-algebra $R$. -/
def oddHarmonicSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((oddHarmonicStirlingSum n : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `evenHarmonicSeries`. -/
theorem evenHarmonicSeries_def :
    evenHarmonicSeries R =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((evenHarmonicStirlingSum n : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `evenHarmonicSeries R`. -/
@[simp, grind =]
theorem coeff_evenHarmonicSeries (n : ℕ) :
    PowerSeries.coeff n (evenHarmonicSeries R) =
      algebraMap ℚ R ((evenHarmonicStirlingSum n : ℚ) / (n.factorial : ℚ)) := by
  rw [evenHarmonicSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `evenHarmonicSeries R`. -/
@[simp]
theorem constantCoeff_evenHarmonicSeries :
    PowerSeries.constantCoeff (evenHarmonicSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evenHarmonicSeries]
  simp [evenHarmonicStirlingSum_zero]

/-- Definitional unfolding of `oddHarmonicSeries`. -/
theorem oddHarmonicSeries_def :
    oddHarmonicSeries R =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((oddHarmonicStirlingSum n : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `oddHarmonicSeries R`. -/
@[simp, grind =]
theorem coeff_oddHarmonicSeries (n : ℕ) :
    PowerSeries.coeff n (oddHarmonicSeries R) =
      algebraMap ℚ R ((oddHarmonicStirlingSum n : ℚ) / (n.factorial : ℚ)) := by
  rw [oddHarmonicSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `oddHarmonicSeries R`. -/
@[simp]
theorem constantCoeff_oddHarmonicSeries :
    PowerSeries.constantCoeff (oddHarmonicSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oddHarmonicSeries]
  simp [oddHarmonicStirlingSum_zero]

end HarmonicSeriesDefs

private lemma coeff_exp_sub_one_pow (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp R - 1) ^ k) =
      (k.factorial : R) *
        algebraMap ℚ R ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) := by
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]

private lemma coeff_one_sub_exp_pow (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.exp R) ^ k) =
      (-1 : R) ^ k * PowerSeries.coeff n ((PowerSeries.exp R - 1) ^ k) := by
  have hneg : (1 - PowerSeries.exp R : R⟦X⟧) = -(PowerSeries.exp R - 1) := by ring
  rw [hneg, neg_pow, show (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) by simp,
    PowerSeries.coeff_C_mul]

private lemma coeff_log_subst_support_subset (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    {w : R⟦X⟧} (hw : ∀ k : ℕ, n < k → PowerSeries.coeff n (w ^ k) = 0) :
    (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.log R) •
        PowerSeries.coeff n (w ^ k)).support ⊆ (Finset.Icc 1 n : Set ℕ) := by
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp at hk
  · by_contra hnk
    have hlt : n < k := by omega
    simp [hw k hlt] at hk

private lemma evenHarmonicStirlingSum_eq_sum_filter (n : ℕ) :
    evenHarmonicStirlingSum n =
      ∑ k ∈ Finset.Icc 1 n,
        if Even k then (k - 1).factorial * n.stirlingSecond k else 0 := by
  rw [← Finset.sum_filter, evenHarmonicStirlingSum_def]
  refine Finset.sum_nbij' (fun m ↦ 2 * m) (fun k ↦ k / 2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
  · intro k hk
    obtain ⟨hk_mem, hk_even⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_mem
    obtain ⟨m, rfl⟩ := hk_even
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m _
    omega
  · intro k hk
    obtain ⟨_, hk_even⟩ := Finset.mem_filter.mp hk
    obtain ⟨m, rfl⟩ := hk_even
    omega
  · intro m _
    rfl

private lemma oddHarmonicStirlingSum_eq_sum_filter (n : ℕ) :
    oddHarmonicStirlingSum n =
      ∑ k ∈ Finset.Icc 1 n,
        if Odd k then (k - 1).factorial * n.stirlingSecond k else 0 := by
  rw [← Finset.sum_filter, oddHarmonicStirlingSum_def]
  have htrunc :
      ∑ k ∈ Finset.range (n / 2 + 1), (2 * k).factorial * n.stirlingSecond (2 * k + 1) =
        ∑ k ∈ Finset.range ((n + 1) / 2), (2 * k).factorial * n.stirlingSecond (2 * k + 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m) / 2 + 1 = m + 1 := by omega
      have h2 : (m + m + 1) / 2 = m := by omega
      rw [h1, h2, Finset.sum_range_succ,
        Nat.stirlingSecond_eq_zero_of_lt (by omega : m + m < 2 * m + 1), mul_zero, add_zero]
    · have h1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2]
  rw [htrunc]
  refine Finset.sum_nbij' (fun m ↦ 2 * m + 1) (fun k ↦ (k - 1) / 2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hm' : m < (n + 1) / 2 := Finset.mem_range.mp hm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨m, rfl⟩⟩
  · intro k hk
    obtain ⟨hk_mem, hk_odd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_mem
    obtain ⟨m, rfl⟩ := hk_odd
    exact Finset.mem_range.mpr (by omega)
  · intro m _
    omega
  · intro k hk
    obtain ⟨_, hk_odd⟩ := Finset.mem_filter.mp hk
    obtain ⟨m, rfl⟩ := hk_odd
    omega
  · intro m _
    simp

/-- Formal generating-function identity
$\mathcal{H}_e(X) = -\frac{1}{2}\bigl(X + \log(2 - e^X)\bigr)$ in $R\llbracket X \rrbracket$,
proved directly from `PowerSeries.subst_log_exp_sub_one`, `PowerSeries.logOf`, and
`(e^X - 1)^k + (1 - e^X)^k`. -/
theorem evenHarmonicSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    evenHarmonicSeries R =
      -(1 / 2 : ℚ) • (PowerSeries.X + PowerSeries.logOf (2 - PowerSeries.exp R)) := by
  let u : R⟦X⟧ := PowerSeries.exp R - 1
  let v : R⟦X⟧ := 1 - PowerSeries.exp R
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.exp_sub_one
  have hv : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [v])
  have hx : PowerSeries.X = (PowerSeries.log R).subst u :=
    (PowerSeries.subst_log_exp_sub_one R).symm
  have hlog : PowerSeries.logOf (2 - PowerSeries.exp R) = (PowerSeries.log R).subst v := by
    rw [PowerSeries.logOf_eq]
    congr 1
    dsimp [v]
    ring
  rw [hx, hlog]
  ext n
  have hsupp_u := coeff_log_subst_support_subset R n (w := u) fun k hlt ↦ by
    simp [u, coeff_exp_sub_one_pow, Nat.stirlingSecond_eq_zero_of_lt hlt]
  have hsupp_v := coeff_log_subst_support_subset R n (w := v) fun k hlt ↦ by
    simp [v, coeff_one_sub_exp_pow, coeff_exp_sub_one_pow,
      Nat.stirlingSecond_eq_zero_of_lt hlt]
  rw [coeff_evenHarmonicSeries, PowerSeries.coeff_smul, map_add,
    PowerSeries.coeff_subst' hu, PowerSeries.coeff_subst' hv,
    finsum_eq_sum_of_support_subset _ hsupp_u, finsum_eq_sum_of_support_subset _ hsupp_v,
    ← Finset.sum_add_distrib, Finset.smul_sum, evenHarmonicStirlingSum_eq_sum_filter,
    Nat.cast_sum, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hcomb :
      PowerSeries.coeff n (u ^ k) + PowerSeries.coeff n (v ^ k) =
        PowerSeries.coeff n (u ^ k + v ^ k) := by
    rw [map_add]
  have hpow :
      PowerSeries.coeff n (u ^ k + v ^ k) =
        algebraMap ℚ R ((1 + (-1 : ℚ) ^ k) * (k.factorial : ℚ) *
          ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))) := by
    rw [map_add, coeff_one_sub_exp_pow, coeff_exp_sub_one_pow, map_mul, map_mul, map_add, map_one,
      map_pow, map_neg, map_one, map_natCast]
    ring
  rw [smul_eq_mul, smul_eq_mul, ← mul_add, hcomb, hpow, PowerSeries.coeff_log,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk0, Algebra.smul_def, ← map_mul, ← map_mul]
  congr 1
  have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk0).symm
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsign : (-1 : ℚ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have hsign1 : (-1 : ℚ) ^ (m + m + 1) = -1 := by
      rw [pow_succ, hsign]
      norm_num
    have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte, Nat.cast_mul, hsign, hsign1]
    rw [hfac]
    field_simp [hk_ne]
    ring
  · have hsign : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hodd : ¬Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte, Nat.cast_zero, zero_div, hsign]
    ring

/-- Formal generating-function identity
$\mathcal{H}_o(X) = \frac{1}{2}\bigl(X - \log(2 - e^X)\bigr)$ in $R\llbracket X \rrbracket$,
proved directly from `PowerSeries.subst_log_exp_sub_one`, `PowerSeries.logOf`, and
`(e^X - 1)^k - (1 - e^X)^k`. -/
theorem oddHarmonicSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    oddHarmonicSeries R =
      (1 / 2 : ℚ) • (PowerSeries.X - PowerSeries.logOf (2 - PowerSeries.exp R)) := by
  let u : R⟦X⟧ := PowerSeries.exp R - 1
  let v : R⟦X⟧ := 1 - PowerSeries.exp R
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.exp_sub_one
  have hv : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [v])
  have hx : PowerSeries.X = (PowerSeries.log R).subst u :=
    (PowerSeries.subst_log_exp_sub_one R).symm
  have hlog : PowerSeries.logOf (2 - PowerSeries.exp R) = (PowerSeries.log R).subst v := by
    rw [PowerSeries.logOf_eq]
    congr 1
    dsimp [v]
    ring
  rw [hx, hlog]
  ext n
  have hsupp_u := coeff_log_subst_support_subset R n (w := u) fun k hlt ↦ by
    simp [u, coeff_exp_sub_one_pow, Nat.stirlingSecond_eq_zero_of_lt hlt]
  have hsupp_v := coeff_log_subst_support_subset R n (w := v) fun k hlt ↦ by
    simp [v, coeff_one_sub_exp_pow, coeff_exp_sub_one_pow,
      Nat.stirlingSecond_eq_zero_of_lt hlt]
  rw [coeff_oddHarmonicSeries, PowerSeries.coeff_smul, map_sub,
    PowerSeries.coeff_subst' hu, PowerSeries.coeff_subst' hv,
    finsum_eq_sum_of_support_subset _ hsupp_u, finsum_eq_sum_of_support_subset _ hsupp_v,
    ← Finset.sum_sub_distrib, Finset.smul_sum, oddHarmonicStirlingSum_eq_sum_filter,
    Nat.cast_sum, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hcomb :
      PowerSeries.coeff n (u ^ k) - PowerSeries.coeff n (v ^ k) =
        PowerSeries.coeff n (u ^ k - v ^ k) := by
    rw [map_sub]
  have hpow :
      PowerSeries.coeff n (u ^ k - v ^ k) =
        algebraMap ℚ R ((1 - (-1 : ℚ) ^ k) * (k.factorial : ℚ) *
          ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))) := by
    rw [map_sub, coeff_one_sub_exp_pow, coeff_exp_sub_one_pow, map_mul, map_mul, map_sub, map_one,
      map_pow, map_neg, map_one, map_natCast]
    ring
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub, hcomb, hpow, PowerSeries.coeff_log,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk0, Algebra.smul_def, ← map_mul, ← map_mul]
  congr 1
  have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk0).symm
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsign : (-1 : ℚ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have heven : ¬Odd (m + m) := by
      rw [Nat.not_odd_iff_even]
      exact ⟨m, rfl⟩
    simp only [heven, ↓reduceIte, Nat.cast_zero, zero_div, hsign]
    ring
  · have hsign : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hsign1 : (-1 : ℚ) ^ (2 * m + 1 + 1) = 1 := by
      rw [pow_succ, hsign]
      norm_num
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte, Nat.cast_mul, hsign, hsign1]
    rw [hfac]
    field_simp [hk_ne]
    ring

private lemma rat_smul_powerSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] (q : ℚ)
    (f : R⟦X⟧) : q • f = algebraMap ℚ R q • f := by
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, Algebra.smul_def, smul_eq_mul]

/-- Formal derivative of the odd harmonic series:
$\mathcal{H}_o'(X) = \mathcal{B}(X)$ in $R\llbracket X \rrbracket$. -/
theorem derivative_oddHarmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.derivative (oddHarmonicSeries R) = orderedBellSeries R := by
  have hodd : oddHarmonicSeries R = (1 / 2 : ℚ) • shiftedHarmonicSeries R := by
    rw [oddHarmonicSeries_eq R, shiftedHarmonicSeries_eq R]
  rw [hodd, rat_smul_powerSeries_eq, Derivation.map_smul, derivative_shiftedHarmonicSeries R,
    smul_smul]
  have hscalar : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [hscalar, one_smul]

/-- Formal derivative of the even harmonic series:
$\mathcal{H}_e'(X) = \mathcal{B}(X) - 1$ in $R\llbracket X \rrbracket$. -/
theorem derivative_evenHarmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.derivative (evenHarmonicSeries R) = orderedBellSeries R - 1 := by
  have heven : evenHarmonicSeries R = oddHarmonicSeries R - PowerSeries.X := by
    rw [evenHarmonicSeries_eq R, oddHarmonicSeries_eq R]
    simp only [smul_add, smul_sub, neg_smul]
    module
  rw [heven, map_sub, derivative_oddHarmonicSeries R, PowerSeries.derivative_X]

/-- Direct formal EGF proof of the harmonic parity identities: for all $n \ge 2$,
$H_e(n) = B(n - 1)$ and $H_o(n) = B(n - 1)$, deduced directly from
`derivative_evenHarmonicSeries ℚ` and `derivative_oddHarmonicSeries ℚ` without using the
alternating harmonic Stirling identity. -/
theorem eq_sum5_of_egf {n : ℕ} (hn : 2 ≤ n) :
    evenHarmonicStirlingSum n = Nat.orderedBell (n - 1) ∧
      oddHarmonicStirlingSum n = Nat.orderedBell (n - 1) := by
  have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hne0 : n ≠ 0 := by omega
  have hm_ne : ((n - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
  have hfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hne0).symm
  have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    exact_mod_cast hsub1
  have hodd_c := congrArg (PowerSeries.coeff (n - 1)) (derivative_oddHarmonicSeries ℚ)
  rw [PowerSeries.coeff_derivative, hsub1, coeff_oddHarmonicSeries,
    coeff_orderedBellSeries] at hodd_c
  simp only [eq_ratCast, Rat.cast_eq_id, id_eq] at hodd_c
  have hodd_q : (oddHarmonicStirlingSum n : ℚ) = (Nat.orderedBell (n - 1) : ℚ) := by
    rw [hcast, hfac] at hodd_c
    calc
      (oddHarmonicStirlingSum n : ℚ)
          = ((oddHarmonicStirlingSum n : ℚ) / ((n : ℚ) * ((n - 1).factorial : ℚ)) *
              (n : ℚ)) * ((n - 1).factorial : ℚ) := by
                field_simp [hn_ne, hm_ne]
      _ = ((Nat.orderedBell (n - 1) : ℚ) / ((n - 1).factorial : ℚ)) *
            ((n - 1).factorial : ℚ) := by rw [hodd_c]
      _ = (Nat.orderedBell (n - 1) : ℚ) := by field_simp [hm_ne]
  have heven_c := congrArg (PowerSeries.coeff (n - 1)) (derivative_evenHarmonicSeries ℚ)
  have hm_ne0 : n - 1 ≠ 0 := by omega
  rw [PowerSeries.coeff_derivative, hsub1, coeff_evenHarmonicSeries, map_sub,
    coeff_orderedBellSeries, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne0), sub_zero] at heven_c
  simp only [eq_ratCast, Rat.cast_eq_id, id_eq] at heven_c
  have heven_q : (evenHarmonicStirlingSum n : ℚ) = (Nat.orderedBell (n - 1) : ℚ) := by
    rw [hcast, hfac] at heven_c
    calc
      (evenHarmonicStirlingSum n : ℚ)
          = ((evenHarmonicStirlingSum n : ℚ) / ((n : ℚ) * ((n - 1).factorial : ℚ)) *
              (n : ℚ)) * ((n - 1).factorial : ℚ) := by
                field_simp [hn_ne, hm_ne]
      _ = ((Nat.orderedBell (n - 1) : ℚ) / ((n - 1).factorial : ℚ)) *
            ((n - 1).factorial : ℚ) := by rw [heven_c]
      _ = (Nat.orderedBell (n - 1) : ℚ) := by field_simp [hm_ne]
  exact ⟨by exact_mod_cast heven_q, by exact_mod_cast hodd_q⟩

/-- Hyperbolic-logarithmic identity for $x < \log 2$:
$\mathrm{artanh}(e^x - 1) = \frac{1}{2} \log \bigl(\frac{e^x}{2 - e^x}\bigr)$. -/
theorem artanh_exp_sub_one_eq {x : ℝ} (hx : x < Real.log 2) :
    Real.artanh (Real.exp x - 1) = (1 / 2 : ℝ) * Real.log (Real.exp x / (2 - Real.exp x)) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_lt : Real.exp x < 2 := by
    calc
      Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx
      _ = 2 := Real.exp_log two_pos
  have hmem : Real.exp x - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [Real.artanh_eq_half_log hmem]
  congr 2
  ring

private lemma exp_lt_two_of_abs_lt_log_two {x : ℝ} (hx : |x| < Real.log 2) :
    Real.exp x < 2 := by
  have hx_lt : x < Real.log 2 := lt_of_le_of_lt (le_abs_self x) hx
  calc
    Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx_lt
    _ = 2 := Real.exp_log two_pos

/-- Convergent real exponential generating function for `evenHarmonicStirlingSum`:
$\sum_{n=0}^{\infty} H_e(n) \frac{x^n}{n!} = -\frac{1}{2} \log\bigl(e^x (2 - e^x)\bigr)$
for $|x| < \log 2$. -/
theorem hasSum_evenHarmonicStirlingSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (evenHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ))
      (-(1 / 2 : ℝ) * Real.log (Real.exp x * (2 - Real.exp x))) := by
  have hH := hasSum_harmonicStirlingSum_div_factorial hx
  have hx1 : HasSum (fun n : ℕ ↦ if n = 1 then x else 0) x := hasSum_ite_eq 1 x
  have hdiff := (hH.sub hx1).mul_left (1 / 2 : ℝ)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2sub_pos : 0 < 2 - Real.exp x := sub_pos.mpr (exp_lt_two_of_abs_lt_log_two hx)
  refine (hdiff.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rcases n with _ | _ | m
    · simp
    · simp [evenHarmonicStirlingSum_one, harmonicStirlingSum_one]
    · have h5 := eq_sum5_of_egf (by omega : 2 ≤ m + 1 + 1)
      have hsum :
          evenHarmonicStirlingSum (m + 1 + 1) + oddHarmonicStirlingSum (m + 1 + 1) =
            harmonicStirlingSum (m + 1 + 1) :=
        evenHarmonicStirlingSum_add_oddHarmonicStirlingSum (m + 1 + 1)
      have heven2 :
          (harmonicStirlingSum (m + 1 + 1) : ℝ) =
            2 * (evenHarmonicStirlingSum (m + 1 + 1) : ℝ) := by
        exact_mod_cast (by omega : harmonicStirlingSum (m + 1 + 1) =
          2 * evenHarmonicStirlingSum (m + 1 + 1))
      have hne : m + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, sub_zero]
      rw [heven2]
      ring
  · rw [Real.log_mul hexp_pos.ne' h2sub_pos.ne', Real.log_exp]
    ring

/-- Convergent real exponential generating function for `oddHarmonicStirlingSum`:
$\sum_{n=0}^{\infty} H_o(n) \frac{x^n}{n!} = \mathrm{artanh}(e^x - 1)$
for $|x| < \log 2$. -/
theorem hasSum_oddHarmonicStirlingSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (oddHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.artanh (Real.exp x - 1)) := by
  have hH := hasSum_harmonicStirlingSum_div_factorial hx
  have hx1 : HasSum (fun n : ℕ ↦ if n = 1 then x else 0) x := hasSum_ite_eq 1 x
  have hadd := (hH.add hx1).mul_left (1 / 2 : ℝ)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2sub_pos : 0 < 2 - Real.exp x := sub_pos.mpr (exp_lt_two_of_abs_lt_log_two hx)
  have hx_lt : x < Real.log 2 := lt_of_le_of_lt (le_abs_self x) hx
  refine (hadd.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rcases n with _ | _ | m
    · simp
    · simp [oddHarmonicStirlingSum_one, harmonicStirlingSum_one]
      ring
    · have h5 := eq_sum5_of_egf (by omega : 2 ≤ m + 1 + 1)
      have hsum :
          evenHarmonicStirlingSum (m + 1 + 1) + oddHarmonicStirlingSum (m + 1 + 1) =
            harmonicStirlingSum (m + 1 + 1) :=
        evenHarmonicStirlingSum_add_oddHarmonicStirlingSum (m + 1 + 1)
      have hodd2 :
          (harmonicStirlingSum (m + 1 + 1) : ℝ) =
            2 * (oddHarmonicStirlingSum (m + 1 + 1) : ℝ) := by
        exact_mod_cast (by omega : harmonicStirlingSum (m + 1 + 1) =
          2 * oddHarmonicStirlingSum (m + 1 + 1))
      have hne : m + 1 + 1 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, add_zero]
      rw [hodd2]
      ring
  · rw [artanh_exp_sub_one_eq hx_lt, Real.log_div hexp_pos.ne' h2sub_pos.ne', Real.log_exp]
    ring

/-- `tsum` form of `hasSum_evenHarmonicStirlingSum_div_factorial` for $|x| < \log 2$. -/
theorem tsum_evenHarmonicStirlingSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (evenHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ) =
      -(1 / 2 : ℝ) * Real.log (Real.exp x * (2 - Real.exp x)) :=
  (hasSum_evenHarmonicStirlingSum_div_factorial hx).tsum_eq

/-- `tsum` form of `hasSum_oddHarmonicStirlingSum_div_factorial` for $|x| < \log 2$. -/
theorem tsum_oddHarmonicStirlingSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (oddHarmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ) =
      Real.artanh (Real.exp x - 1) :=
  (hasSum_oddHarmonicStirlingSum_div_factorial hx).tsum_eq

end Papers.arxiv_2109_12705
