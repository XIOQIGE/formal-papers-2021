module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angeliki Koutsoukou-Argyraki, Wenda Li,
   Lawrence C. Paulson, "Irrationality and Transcendence Criteria for Infinite Series in
   Isabelle/HOL", arXiv:2101.05257, https://arxiv.org/abs/2101.05257, DOI:
   https://doi.org/10.1080/10586458.2021.1980465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CongruentPrimes.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime Number Theorem Asymptotics for Erdős–Straus Criteria

This module establishes the Prime Number Theorem asymptotics and prime-difference bounds used in
Section 3 of Angeliki Koutsoukou-Argyraki, Wenda Li, and Lawrence C. Paulson,
*Irrationality and Transcendence Criteria for Infinite Series in Isabelle/HOL* (`arXiv:2101.05257`),
proved unconditionally under standard Lean axioms.

Derived directly from the rational Prime Number Theorem
(`Nat.tendsto_primeCounting_floor_div_div_log`) via `Nat.primeCounting_nth_prime`, these results
provide $p_n \sim (n + 1) \log(n + 1)$ (and $1$-indexed `Nat.nthPrimeOne`), the consecutive-prime
ratio limit $p_{n+1} / p_n \to 1$, the doubled-index prime-difference bound
$(p_{2n} - p_n) / \sqrt{p_n} < n^{1/2 + \varepsilon}$, and the logarithmic growth comparison
$8 B \log n + 1 < \sqrt{n} / 4$.

## Main declarations

- `tendsto_nth_prime_atTop`: divergence $p_n \to \infty$ as $n \to \infty$.
- `tendsto_nth_prime_div_mul_log`, `tendsto_nthPrimeOne_div_mul_log`: Prime Number Theorem
  asymptotic $p_n \sim (n + 1) \log(n + 1)$ (and $1$-indexed `Nat.nthPrimeOne`).
- `tendsto_nth_prime_succ_div`: consecutive-prime ratio limit $p_{n+1} / p_n \to 1$.
- `eventually_nth_prime_double_sub_div_sqrt_lt`: doubled-index prime-difference bound
  $(p_{2n} - p_n) / \sqrt{p_n} < n^{1/2 + \varepsilon}$.
- `eventually_mul_log_add_one_lt_sqrt_div_four`: asymptotic growth bound
  $8 B \log n + 1 < \sqrt{n} / 4$.

## Source correspondence

- `main.tex`, Section 3.2.1 (`\label{eq:asym_ex}`):
  `eventually_mul_log_add_one_lt_sqrt_div_four`.
- `main.tex`, Section 3.2.2 (`\label{eq:consecutive_primes}`,
  `\label{eq:nth_prime_double_sqrt_less}`): `tendsto_nth_prime_atTop`,
  `tendsto_nth_prime_div_mul_log`, `tendsto_nthPrimeOne_div_mul_log`,
  `tendsto_nth_prime_succ_div`, `eventually_nth_prime_double_sub_div_sqrt_lt`.

## Formalization notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2101_05257

/-- Divergence of the $0$-indexed prime sequence: $p_n \to \infty$ as $n \to \infty$. -/
theorem tendsto_nth_prime_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
  tendsto_atTop_mono
    (fun n ↦ by exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))
    tendsto_natCast_atTop_atTop

private lemma tendsto_nth_prime_div_mul_log_prime :
    Tendsto
      (fun n : ℕ ↦
        (Nat.nth Nat.Prime n : ℝ) / ((n + 1 : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ)))
      atTop (𝓝 1) := by
  have hinv :=
    (Nat.tendsto_primeCounting_floor_div_div_log.comp tendsto_nth_prime_atTop).inv₀ one_ne_zero
  rw [inv_one] at hinv; refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hlog0 : Real.log (Nat.nth Nat.Prime n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.primeCounting_nth_prime,
    Nat.cast_add, Nat.cast_one]
  field_simp [show (Nat.nth Nat.Prime n : ℝ) ≠ 0 by linarith, hlog0,
    show (n + 1 : ℝ) ≠ 0 by positivity]

private lemma tendsto_log_nth_prime_div_log_succ :
    Tendsto
      (fun n : ℕ ↦ Real.log (Nat.nth Nat.Prime n : ℝ) / Real.log (n + 1 : ℝ))
      atTop (𝓝 1) := by
  have hlog_comp :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_nth_prime_div_mul_log_prime)
  rw [Real.log_one] at hlog_comp
  have hlogp_atTop : Tendsto (fun n : ℕ ↦ Real.log (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_nth_prime_atTop
  have hdiv := hlog_comp.div_atTop hlogp_atTop
  have hlog_self :
      Tendsto
        (fun n : ℕ ↦ Real.log (Real.log (Nat.nth Nat.Prime n : ℝ)) /
          Real.log (Nat.nth Nat.Prime n : ℝ))
        atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogp_atTop
  have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv.add hlog_self)
  rw [add_zero, sub_zero] at hcomb
  have hinv := hcomb.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hp0 : (Nat.nth Nat.Prime n : ℝ) ≠ 0 := by linarith
  have hlogp_ne : Real.log (Nat.nth Nat.Prime n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  rw [Real.log_div hp0 (mul_ne_zero hn0 hlogp_ne), Real.log_mul hn0 hlogp_ne]
  field_simp [hlogp_ne]
  ring

/-- Prime Number Theorem asymptotic for the $0$-indexed prime sequence:
$\frac{p_n}{(n + 1) \log(n + 1)} \to 1$ as $n \to \infty$. -/
theorem tendsto_nth_prime_div_mul_log :
    Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / ((n + 1 : ℝ) * Real.log (n + 1 : ℝ)))
      atTop (𝓝 1) := by
  have hmul := tendsto_nth_prime_div_mul_log_prime.mul tendsto_log_nth_prime_div_log_succ
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hlogp_ne : Real.log (Nat.nth Nat.Prime n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hn1 : (1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
  have hlogn_ne : Real.log (n + 1 : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  field_simp [hlogp_ne, hlogn_ne, show (n + 1 : ℝ) ≠ 0 by positivity]

/-- Prime Number Theorem asymptotic for the $1$-indexed prime sequence `Nat.nthPrimeOne`:
$\frac{\mathrm{nthPrimeOne}(n)}{n \log n} \to 1$ as $n \to \infty$. -/
theorem tendsto_nthPrimeOne_div_mul_log :
    Tendsto (fun n : ℕ ↦ (Nat.nthPrimeOne n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 1) := by
  refine (tendsto_nth_prime_div_mul_log.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  simp only [Function.comp_apply, Nat.nthPrimeOne_def, hcast]

private lemma tendsto_nat_add_two_div_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [add_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  ring

private lemma tendsto_log_add_two_div_log_add_one :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hlog_ratio :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_nat_add_two_div_add_one
  rw [Real.log_one] at hlog_ratio
  have hlog_den : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_ratio.div_atTop hlog_den)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
  have hlog0 : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
  dsimp only [Function.comp_apply]
  rw [Real.log_div (by positivity) (by positivity)]
  field_simp [hlog0]
  ring

/-- Ratio of consecutive prime numbers: $\frac{p_{n+1}}{p_n} \to 1$ as $n \to \infty$. -/
theorem tendsto_nth_prime_succ_div :
    Tendsto (fun n : ℕ ↦ (Nat.nth Nat.Prime (n + 1) : ℝ) / (Nat.nth Nat.Prime n : ℝ))
      atTop (𝓝 1) := by
  have hsucc := tendsto_nth_prime_div_mul_log.comp (tendsto_add_atTop_nat 1)
  have hinv := tendsto_nth_prime_div_mul_log.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hprod :=
    ((hsucc.mul hinv).mul tendsto_nat_add_two_div_add_one).mul tendsto_log_add_two_div_log_add_one
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp0 : (Nat.nth Nat.Prime n : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_nth_prime n).ne_zero
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
  have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 1 < n + 2)
  have hlog1 : Real.log ((n : ℝ) + 1) ≠ 0 := (Real.log_pos hn1).ne'
  have hlog2 : Real.log ((n : ℝ) + 2) ≠ 0 := (Real.log_pos hn2).ne'
  dsimp only [Function.comp_apply]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring]
  field_simp [hp0, hlog1, hlog2, show (n : ℝ) + 1 ≠ 0 by positivity,
    show (n : ℝ) + 2 ≠ 0 by positivity]

private lemma tendsto_two_mul_atTop : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩

private lemma tendsto_two_mul_add_one_div_nat :
    Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ ↦ 2 + (n : ℝ)⁻¹) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]

/-- Asymptotic upper bound on prime differences over doubled indices: for every $\varepsilon > 0$,
eventually $\frac{p_{2n} - p_n}{\sqrt{p_n}} < n^{1/2 + \varepsilon}$. -/
theorem eventually_nth_prime_double_sub_div_sqrt_lt :
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((Nat.nth Nat.Prime (2 * n) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) /
        Real.sqrt (Nat.nth Nat.Prime n : ℝ) < (n : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  have h2n_atTop : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hlog_rpow :
      Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp h2n_atTop
  have hprime2n :
      Tendsto
        (fun n : ℕ ↦ (Nat.nth Nat.Prime (2 * n) : ℝ) /
          ((2 * (n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 1)))
        atTop (𝓝 1) := by
    refine (tendsto_nth_prime_div_mul_log.comp tendsto_two_mul_atTop).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [Nat.cast_mul, Nat.cast_ofNat]
  have hrpow_ratio :
      Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / (n : ℝ)) ^ ε) atTop (𝓝 ((2 : ℝ) ^ ε)) :=
    (Real.continuousAt_rpow_const 2 ε (Or.inl two_ne_zero)).tendsto.comp
      tendsto_two_mul_add_one_div_nat
  have hprod := ((hprime2n.mul tendsto_two_mul_add_one_div_nat).mul hlog_rpow).mul hrpow_ratio
  rw [one_mul, mul_zero, zero_mul] at hprod
  have hlt1 : ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime (2 * n) : ℝ) / (n : ℝ) ^ (1 + ε) < 1 := by
    filter_upwards [(tendsto_order.mp hprod).2 1 one_pos, eventually_ge_atTop 1] with n hq hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hlog_ne : Real.log (2 * (n : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hrpow_eq :
        ((2 * (n : ℝ) + 1) / (n : ℝ)) ^ ε = (2 * (n : ℝ) + 1) ^ ε / (n : ℝ) ^ ε :=
      Real.div_rpow h2n1_pos.le hn_pos.le ε
    have hadd : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have hne1 : (2 * (n : ℝ) + 1) ^ ε ≠ 0 := (Real.rpow_pos_of_pos h2n1_pos ε).ne'
    have hne2 : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos ε).ne'
    have heq :
        (Nat.nth Nat.Prime (2 * n) : ℝ) / (n : ℝ) ^ (1 + ε) =
          (Nat.nth Nat.Prime (2 * n) : ℝ) / ((2 * (n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 1)) *
            ((2 * (n : ℝ) + 1) / (n : ℝ)) *
            (Real.log (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ ε) *
            ((2 * (n : ℝ) + 1) / (n : ℝ)) ^ ε := by
      rw [hrpow_eq, hadd]
      field_simp [hn_pos.ne', h2n1_pos.ne', hlog_ne, hne1, hne2]
      rw [mul_div_cancel_right₀ _ (by rw [mul_comm (n : ℝ) 2]; exact hlog_ne)]
    rwa [heq]
  filter_upwards [eventually_ge_atTop 1, hlt1] with n hn hquot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_ge : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (Nat.nth Nat.Prime n : ℝ) :=
    Real.sqrt_le_sqrt hp_ge
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiv_le :
      ((Nat.nth Nat.Prime (2 * n) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) /
          Real.sqrt (Nat.nth Nat.Prime n : ℝ) ≤
        (Nat.nth Nat.Prime (2 * n) : ℝ) / Real.sqrt (n : ℝ) :=
    div_le_div₀ (Nat.cast_nonneg _) (by linarith) hsqrt_pos hsqrt_le
  have hrpow_split : (n : ℝ) ^ (1 + ε) = Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; ring
  have hlt_prod :
      (Nat.nth Nat.Prime (2 * n) : ℝ) < Real.sqrt (n : ℝ) * (n : ℝ) ^ (1 / 2 + ε) := by
    rw [← hrpow_split]; exact (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hquot
  exact hdiv_le.trans_lt ((div_lt_iff₀' hsqrt_pos).mpr hlt_prod)

/-- Asymptotic growth comparison: for any real constant $B$, eventually
$8 B \log n + 1 < \sqrt{n} / 4$. -/
theorem eventually_mul_log_add_one_lt_sqrt_div_four :
    ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, 8 * B * Real.log (n : ℝ) + 1 < Real.sqrt (n : ℝ) / 4 := by
  intro B
  have hlog :
      Tendsto (fun n : ℕ ↦ 8 * B * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)))
        atTop (𝓝 (8 * B * 0)) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (8 * B)
  rw [mul_zero] at hlog
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum := hlog.add hinv
  rw [add_zero] at hsum
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hsum).2 (1 / 4) (by norm_num)] with
    n hn hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have heq :
      (8 * B * Real.log (n : ℝ) + 1) / Real.sqrt (n : ℝ) =
        8 * B * (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) + (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow]; ring
  rw [← heq, div_lt_iff₀ hsqrt_pos] at hbound
  linarith

end Papers.arxiv_2101_05257
