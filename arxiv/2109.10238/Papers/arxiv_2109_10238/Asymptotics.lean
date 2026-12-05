/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat,
"Distribution of Square-Prime Numbers", arXiv:2109.10238v4,
https://arxiv.org/abs/2109.10238 (Missouri J. Math. Sci. 34(1): 121-126, 2022,
DOI: 10.35834/2022/3401121). Original paper copyright (c) 2021 Raghavendra N. Bhat,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties per Section 5 (https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2109_10238.Defs

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent

/-!
# Asymptotic Density and Decimal Last-Digit Distribution of Square-Prime Numbers

This module establishes the asymptotic counting formulas, prime comparison, and decimal last-digit
equidistribution results for Square-Prime (SP) numbers studied by Raghavendra N. Bhat in
*Distribution of Square-Prime Numbers* (`arXiv:2109.10238v4`, Sections 4 and 6), proved under
standard Lean axioms.

Combining the prime number theorem over $\mathbb{Q}$, the prime number theorem in arithmetic
progressions modulo $10$, and Chebyshev's explicit prime-counting bound to dominate the dyadic tail
of $\sum_{a \ge 2} \pi(n / a^2)$, we prove:
- `SquarePrime.spCount` and `SquarePrime.spCountLt` are both asymptotic to
  $(\zeta(2) - 1) \frac{n}{\log n} = (\frac{\pi^2}{6} - 1) \frac{n}{\log n}$, and are eventually
  strictly smaller than `Nat.primeCounting` and `Nat.primeCounting'` respectively.
- Primes in each coprime residue class $r \in \{1, 3, 7, 9\}$ modulo $10$ have asymptotic density
  $\frac{1}{4}$ relative to $\frac{n}{\log n}$ (`SquarePrime.tendsto_primeCountMod10_div`,
  `SquarePrime.primeCountMod10_isEquivalent`).
- For every decimal last digit $d \in \{1, 3, 7, 9\}$ (`d < 10` coprime to `10`), the count of
  square-prime numbers ending in $d$ (`SquarePrime.spCountMod10` and `SquarePrime.spCountMod10Lt`)
  is asymptotic to
  $$\frac{\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 100}{400}
    \cdot \frac{n}{\log n}
    = \frac{3 \pi^2 - 25}{100} \cdot \frac{n}{\log n}.$$

## Main declarations

- **Modulo-10 prime counting asymptotics**:
  `SquarePrime.tendsto_primeCountMod10_div`, `SquarePrime.primeCountMod10_isEquivalent`.
- **Cumulative and strict square-prime asymptotics and comparison with primes**:
  `SquarePrime.spCount_isEquivalent_pi_sq`, `SquarePrime.spCount_isEquivalent_zeta`,
  `SquarePrime.spCountLt_isEquivalent_pi_sq`, `SquarePrime.spCountLt_isEquivalent_zeta`,
  `SquarePrime.eventually_spCount_lt_primeCounting`,
  `SquarePrime.eventually_spCountLt_lt_primeCounting'`.
- **Decimal last-digit constants and Hurwitz-zeta evaluation**:
  `SquarePrime.hurwitzZetaTwoMod10Sum`, `SquarePrime.hurwitzZetaTwoMod10Sum_def`,
  `SquarePrime.hurwitzZetaTwoMod10Sum_eq`, `SquarePrime.spLastDigitConstant`,
  `SquarePrime.spLastDigitConstant_def`, `SquarePrime.spLastDigitConstant_eq_pi_sq`,
  `SquarePrime.spLastDigitConstant_pos`.
- **Repaired decimal last-digit asymptotics and refutation of the `- 4` constant**:
  `SquarePrime.spCountMod10_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10Lt_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10_one_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10Lt_one_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10_isEquivalent_pi_sq`,
  `SquarePrime.spCountMod10Lt_isEquivalent_pi_sq`,
  `SquarePrime.not_spCountMod10_isEquivalent_sub_four`,
  `SquarePrime.not_spCountMod10Lt_isEquivalent_sub_four`,
  `SquarePrime.not_spCountMod10_one_isEquivalent_sub_four`,
  `SquarePrime.four_mul_sub_four_gt_total_density`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.10238v4`):
- Section 4, first theorem (lines 131–160): `SquarePrime.spCount_isEquivalent_zeta`,
  `SquarePrime.spCountLt_isEquivalent_zeta`, `SquarePrime.spCount_isEquivalent_pi_sq`,
  `SquarePrime.spCountLt_isEquivalent_pi_sq`.
- Section 4, corollary (lines 162–168): `SquarePrime.eventually_spCountLt_lt_primeCounting'`,
  `SquarePrime.eventually_spCount_lt_primeCounting`.
- Section 6, Theorem 6.1 and concluding remark (lines 218–236):
  `SquarePrime.tendsto_primeCountMod10_div`, `SquarePrime.primeCountMod10_isEquivalent`,
  `SquarePrime.hurwitzZetaTwoMod10Sum`, `SquarePrime.hurwitzZetaTwoMod10Sum_eq`,
  `SquarePrime.spLastDigitConstant`, `SquarePrime.spCountMod10_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10Lt_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10_one_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10_isEquivalent_pi_sq`.

## Formalization Notes

- **Section 6, Theorem 6.1 (`main.tex`, lines 220–236,
  `arXiv:2109.10238v4`)**: The displayed asymptotic formula on line 233 writes `- 4` inside the
  numerator $(\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 4)$. Two step
  discrepancies occur in lines 220–228: (1) the progressions $a = 10k + r$ for $r \in \{9, 3, 7\}$
  are indexed from $k = 1$ rather than $k = 0$, omitting the valid square-prime bases
  $a = 9, 3, 7 \ge 2$ (whereas for $r = 1$, starting at $k = 1$ rightly excludes $a = 1$); and
  (2) after factoring $\frac{1}{100}$ out of $\sum_{k=1}^\infty (10k + r)^{-2} =
  \frac{1}{100} \sum_{k=1}^\infty (k + r/10)^{-2}$, the subtracted $k = 0$ term of
  $\zeta(2, r/10) = \sum_{k=0}^\infty (k + r/10)^{-2}$ is $(r/10)^{-2} = 100 / r^2$ rather than
  $1$. Retaining $k = 0$ for $r \in \{3, 7, 9\}$ and subtracting $(1/10)^{-2} = 100$ for $r = 1$
  replaces `- 4` by `- 100`, giving asymptotic constant
  $(\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 100) / 400 =
  (3\pi^2 - 25) / 100 \approx 0.04609$ (`SquarePrime.spCountMod10_isEquivalent_hurwitz`,
  `SquarePrime.spCountMod10_isEquivalent_pi_sq`). The literal `- 4` constant
  $(3\pi^2 - 1) / 100 \approx 0.28609$ is refuted for every $d \in \{1, 3, 7, 9\}$ in
  `SquarePrime.not_spCountMod10_isEquivalent_sub_four` and
  `SquarePrime.not_spCountMod10Lt_isEquivalent_sub_four`; indeed, four times the `- 4` constant
  exceeds the total square-prime density $\pi^2 / 6 - 1$
  (`SquarePrime.four_mul_sub_four_gt_total_density`).
- **Section 4, boundary convention (`main.tex`, lines 132 and
  137–138, `arXiv:2109.10238v4`)**: Prose refers to square-prime numbers "smaller than $n$" while
  the proof counts pairs with $a^2 p \le n$. Because the strict and inclusive counts differ by at
  most $1 = o(n / \log n)$, the asymptotic equivalence and prime comparison hold under both
  conventions, and both are formalized (`SquarePrime.spCountLt` and `SquarePrime.spCount`).
-/

public section

open scoped NumberField Topology
open Asymptotics Filter

namespace Papers.arxiv_2109_10238

namespace SquarePrime

/-! ### Elementary analytic bounds and `< n` vs. `≤ n` transfer -/

private lemma n_div_log_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) / Real.log n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact div_pos (by positivity) (Real.log_pos hn1)

private lemma eventually_n_div_log_ne_zero :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / Real.log n ≠ 0 := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (n_div_log_pos hn).ne'

private lemma tendsto_n_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log n) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hlog_le : Real.log n ≤ 2 * √(n : ℝ) := by
    have h1 : Real.log √(n : ℝ) ≤ √(n : ℝ) - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log √(n : ℝ) = Real.log n / 2 := Real.log_sqrt hn0.le
    linarith
  rw [div_le_div_iff₀ two_pos hlog_pos]
  calc
    √(n : ℝ) * Real.log n ≤ √(n : ℝ) * (2 * √(n : ℝ)) := by gcongr
    _ = (√(n : ℝ) * √(n : ℝ)) * 2 := by ring
    _ = (n : ℝ) * 2 := by rw [Real.mul_self_sqrt hn0.le]

private lemma isEquivalent_const_mul_n_div_log_of_tendsto {f : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (htend : Tendsto (fun n : ℕ ↦ f n / ((n : ℝ) / Real.log n)) atTop (nhds c)) :
    f ~[atTop] (fun n : ℕ ↦ c * ((n : ℝ) / Real.log n)) := by
  refine isEquivalent_of_tendsto_one ?_
  have hdiv : Tendsto (fun n : ℕ ↦ c⁻¹ * (f n / ((n : ℝ) / Real.log n))) atTop (nhds (c⁻¹ * c)) :=
    htend.const_mul c⁻¹
  rw [inv_mul_cancel₀ hc] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n _
  change c⁻¹ * (f n / ((n : ℝ) / Real.log n)) = f n / (c * ((n : ℝ) / Real.log n))
  ring

private lemma isEquivalent_of_le_of_le_add_one {g₁ g₂ : ℕ → ℕ} {c : ℝ} (hc : c ≠ 0)
    (hle : ∀ n, g₁ n ≤ g₂ n) (hge : ∀ n, g₂ n ≤ g₁ n + 1)
    (heq : (fun n : ℕ ↦ (g₂ n : ℝ)) ~[atTop] (fun n : ℕ ↦ c * ((n : ℝ) / Real.log n))) :
    (fun n : ℕ ↦ (g₁ n : ℝ)) ~[atTop] (fun n : ℕ ↦ c * ((n : ℝ) / Real.log n)) := by
  have hnz : ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) / Real.log n) ≠ 0 := by
    filter_upwards [eventually_n_div_log_ne_zero] with n hn
    exact mul_ne_zero hc hn
  have htend₂ : Tendsto
      (fun n : ℕ ↦ (g₂ n : ℝ) / (c * ((n : ℝ) / Real.log n))) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one hnz).mp heq
  have hinv_zero : Tendsto (fun n : ℕ ↦ (c * ((n : ℝ) / Real.log n))⁻¹) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log n)⁻¹) atTop (nhds 0) :=
      tendsto_n_div_log_atTop.inv_tendsto_atTop
    have h2 : Tendsto (fun n : ℕ ↦ c⁻¹ * ((n : ℝ) / Real.log n)⁻¹) atTop (nhds (c⁻¹ * 0)) :=
      h1.const_mul c⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    rw [mul_inv]
  have hdiff : Tendsto
      (fun n : ℕ ↦ ((g₁ n : ℝ) - (g₂ n : ℝ)) / (c * ((n : ℝ) / Real.log n)))
      atTop (nhds 0) := by
    have habs_inv : Tendsto (fun n : ℕ ↦ |(c * ((n : ℝ) / Real.log n))⁻¹|) atTop (nhds 0) := by
      simpa only [abs_zero] using hinv_zero.abs
    refine squeeze_zero_norm (fun n ↦ ?_) habs_inv
    rw [Real.norm_eq_abs, abs_div, abs_inv]
    have h1 : (g₁ n : ℝ) ≤ g₂ n := by exact_mod_cast hle n
    have h2 : (g₂ n : ℝ) ≤ g₁ n + 1 := by exact_mod_cast hge n
    have habs_le : |(g₁ n : ℝ) - (g₂ n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |(g₁ n : ℝ) - (g₂ n : ℝ)| / |c * ((n : ℝ) / Real.log n)|
        ≤ 1 / |c * ((n : ℝ) / Real.log n)| := by gcongr
      _ = |c * ((n : ℝ) / Real.log n)|⁻¹ := one_div _
  refine isEquivalent_of_tendsto_one ?_
  have hsum := htend₂.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  change (g₂ n : ℝ) / (c * ((n : ℝ) / Real.log n)) +
      ((g₁ n : ℝ) - (g₂ n : ℝ)) / (c * ((n : ℝ) / Real.log n)) =
    (g₁ n : ℝ) / (c * ((n : ℝ) / Real.log n))
  ring

/-! ### Prime number theorem bridges over `ℚ` and modulo `10` -/

private lemma tauCeti_primeCount_rat_eq_card_filter (Q : ℕ → Prop) [DecidablePred Q] (n : ℕ) :
    TauCeti.primeCount ℚ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) |
        Q (Ideal.absNorm v.asIdeal)} (n : ℝ) =
      (((Finset.Icc 1 n).filter (fun p ↦ p.Prime ∧ Q p)).card : ℝ) := by
  rw [TauCeti.primeCount_eq_card]
  congr 1
  refine Finset.card_bij
    (fun v _ ↦ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_ofPred_eq,
      Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    have hp : (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      Rat.HeightOneSpectrum.prime_natGenerator v
    have hle : Rat.HeightOneSpectrum.natGenerator v ≤ n := by exact_mod_cast hv.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩, hp, hv.2⟩
  · intro v₁ _ v₂ _ heq
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext heq)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.2.1⟩
    have hv_eq : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ) = p :=
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply _)
    have hnorm : Ideal.absNorm v.asIdeal = p :=
      (Rat.HeightOneSpectrum.absNorm_asIdeal v).trans hv_eq
    refine ⟨v, ?_, hv_eq⟩
    simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_ofPred_eq, hnorm]
    exact ⟨by exact_mod_cast hp.1.2, hp.2.2⟩

private lemma tauCeti_primeCount_univ_rat_natCast (n : ℕ) :
    TauCeti.primeCount ℚ Set.univ (n : ℝ) = (Nat.primeCounting n : ℝ) := by
  have h := tauCeti_primeCount_rat_eq_card_filter (fun _ : ℕ ↦ True) n
  have huniv : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | True} = Set.univ := rfl
  rw [huniv] at h
  rw [h]
  simp only [and_true, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

private lemma primeCounting_isEquivalent_div_log :
    (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.log n) := by
  have h := (TauCeti.primeCount_univ_isEquivalent_div_log ℚ).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine h.congr_left (Eventually.of_forall fun n ↦ ?_)
  exact tauCeti_primeCount_univ_rat_natCast n

private lemma tendsto_primeCounting_div :
    Tendsto (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (nhds 1) :=
  (isEquivalent_iff_tendsto_one eventually_n_div_log_ne_zero).mp
    primeCounting_isEquivalent_div_log

/-- For any residue `r < 10` coprime to `10`, the count `primeCountMod10 r n` of primes `p ≤ n`
with `p % 10 = r`, divided by `n / log n`, tends to `1 / 4` as `n → ∞`. -/
theorem tendsto_primeCountMod10_div {r : ℕ} (hr10 : r < 10) (hcop : Nat.Coprime r 10) :
    Tendsto (fun n : ℕ ↦ (primeCountMod10 r n : ℝ) / ((n : ℝ) / Real.log n))
      atTop (nhds (1 / 4)) := by
  have hu : IsUnit (r : ZMod 10) := (ZMod.unitOfCoprime r hcop).isUnit
  have hcheb := (NumberField.Chebotarev.tendsto_primeCount_primesCongruent 10 r hu).comp
    tendsto_natCast_atTop_atTop
  have htot : (Nat.totient 10 : ℝ) = 4 := by
    have h4 : Nat.totient 10 = 4 := by decide
    exact_mod_cast h4
  rw [htot] at hcheb
  refine hcheb.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  rw [tauCeti_primeCount_rat_eq_card_filter (fun p ↦ p % 10 = r % 10) n,
    Nat.mod_eq_of_lt hr10, primeCountMod10_def]

/-- Primes `p ≤ n` congruent to `r` modulo `10` (for `r < 10` coprime to `10`) are asymptotic to
`(1 / 4) * (n / log n)`. -/
theorem primeCountMod10_isEquivalent {r : ℕ} (hr10 : r < 10) (hcop : Nat.Coprime r 10) :
    (fun n : ℕ ↦ (primeCountMod10 r n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (1 / 4) * ((n : ℝ) / Real.log n)) :=
  isEquivalent_const_mul_n_div_log_of_tendsto (by norm_num)
    (tendsto_primeCountMod10_div hr10 hcop)

/-! ### Unified dominated-tail sum engine -/

private lemma tendsto_nat_div_const_atTop {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ n / k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M * k, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr hn⟩

private lemma tendsto_div_sq_ratio {a : ℕ} (ha : 2 ≤ a) :
    Tendsto
      (fun n : ℕ ↦
        (((n / a ^ 2 : ℕ) : ℝ) / Real.log (n / a ^ 2 : ℕ)) / ((n : ℝ) / Real.log n))
      atTop (nhds (1 / (a : ℝ) ^ 2)) := by
  have ha2_pos : 0 < a ^ 2 := by positivity
  have ha2_real_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
  have hm_atTop : Tendsto (fun n : ℕ ↦ n / a ^ 2) atTop atTop :=
    tendsto_nat_div_const_atTop ha2_pos
  have hquot : Tendsto (fun n : ℕ ↦ ((n / a ^ 2 : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds (1 / (a : ℝ) ^ 2)) := by
    have hlow : Tendsto (fun n : ℕ ↦ 1 / (a : ℝ) ^ 2 - 1 / (n : ℝ))
        atTop (nhds (1 / (a : ℝ) ^ 2 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hmod : n < a ^ 2 * (n / a ^ 2) + a ^ 2 := by
        have h1 := Nat.div_add_mod n (a ^ 2)
        have h2 := Nat.mod_lt n ha2_pos
        omega
      have hmod_r : (n : ℝ) ≤ (a : ℝ) ^ 2 * (n / a ^ 2 : ℕ) + (a : ℝ) ^ 2 := by
        exact_mod_cast hmod.le
      have hprod_pos : (0 : ℝ) < (a : ℝ) ^ 2 * (n : ℝ) := mul_pos ha2_real_pos hn_pos
      rw [div_sub_div _ _ ha2_real_pos.ne' hn_pos.ne', div_le_div_iff₀ hprod_pos hn_pos]
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hle : a ^ 2 * (n / a ^ 2) ≤ n := Nat.mul_div_le n (a ^ 2)
      have hle_r : (a : ℝ) ^ 2 * (n / a ^ 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hle
      rw [div_le_div_iff₀ hn_pos ha2_real_pos]
      linarith
  have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log n / Real.log (n / a ^ 2 : ℕ))
      atTop (nhds 1) := by
    have hlog_m : Tendsto (fun n : ℕ ↦ Real.log (n / a ^ 2 : ℕ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_atTop)
    have hupper : Tendsto
        (fun n : ℕ ↦ 1 + Real.log (2 * (a : ℝ) ^ 2) / Real.log (n / a ^ 2 : ℕ))
        atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_m)
    rw [add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hm_atTop.eventually (eventually_ge_atTop 3)] with n hn
      have hm1 : (1 : ℝ) < (n / a ^ 2 : ℕ) := by exact_mod_cast (by omega : 1 < n / a ^ 2)
      have hlog_pos : 0 < Real.log (n / a ^ 2 : ℕ) := Real.log_pos hm1
      have hmn : (n / a ^ 2 : ℕ) ≤ n := Nat.div_le_self n (a ^ 2)
      rw [one_le_div hlog_pos]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    · filter_upwards [hm_atTop.eventually (eventually_ge_atTop 3)] with n hn
      have hm1 : (1 : ℝ) < (n / a ^ 2 : ℕ) := by exact_mod_cast (by omega : 1 < n / a ^ 2)
      have hlog_pos : 0 < Real.log (n / a ^ 2 : ℕ) := Real.log_pos hm1
      have hn_pos : (0 : ℝ) < n := by
        have hle : a ^ 2 * (n / a ^ 2) ≤ n := Nat.mul_div_le n (a ^ 2)
        have : 0 < n := by nlinarith
        exact_mod_cast this
      have hn_le : n ≤ 2 * a ^ 2 * (n / a ^ 2) := by
        have h1 := Nat.div_add_mod n (a ^ 2)
        have h2 := Nat.mod_lt n ha2_pos
        nlinarith
      have hlog_le : Real.log n ≤ Real.log (2 * (a : ℝ) ^ 2) + Real.log (n / a ^ 2 : ℕ) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log hn_pos (by exact_mod_cast hn_le)
      rw [div_le_iff₀ hlog_pos]
      have hident : (1 + Real.log (2 * (a : ℝ) ^ 2) / Real.log (n / a ^ 2 : ℕ)) *
          Real.log (n / a ^ 2 : ℕ) =
          Real.log (n / a ^ 2 : ℕ) + Real.log (2 * (a : ℝ) ^ 2) := by
        field_simp
      linarith
  have hprod := hquot.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm_atTop.eventually (eventually_ge_atTop 3)] with n hn
  have hm1 : (1 : ℝ) < (n / a ^ 2 : ℕ) := by exact_mod_cast (by omega : 1 < n / a ^ 2)
  have hlog_m : Real.log (n / a ^ 2 : ℕ) ≠ 0 := (Real.log_pos hm1).ne'
  have hn_gt1 : (1 : ℝ) < n := by
    have hmn : n / a ^ 2 ≤ n := Nat.div_le_self n (a ^ 2)
    exact_mod_cast (by omega : 1 < n)
  have hlog_n : Real.log n ≠ 0 := (Real.log_pos hn_gt1).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  change ((n / a ^ 2 : ℕ) : ℝ) / (n : ℝ) * (Real.log n / Real.log (n / a ^ 2 : ℕ)) =
    (((n / a ^ 2 : ℕ) : ℝ) / Real.log (n / a ^ 2 : ℕ)) / ((n : ℝ) / Real.log n)
  field_simp

private lemma tendsto_term_div_n_div_log {f : ℕ → ℕ} {c : ℝ}
    (htend : Tendsto (fun m : ℕ ↦ (f m : ℝ) / ((m : ℝ) / Real.log m)) atTop (nhds c))
    {a : ℕ} (ha : 2 ≤ a) :
    Tendsto (fun n : ℕ ↦ (f (n / a ^ 2) : ℝ) / ((n : ℝ) / Real.log n))
      atTop (nhds (c * (1 / (a : ℝ) ^ 2))) := by
  have hm_atTop : Tendsto (fun n : ℕ ↦ n / a ^ 2) atTop atTop :=
    tendsto_nat_div_const_atTop (by positivity)
  have hf_comp := htend.comp hm_atTop
  refine (hf_comp.mul (tendsto_div_sq_ratio ha)).congr' ?_
  filter_upwards [hm_atTop.eventually (eventually_ge_atTop 3)] with n hn
  simp only [Function.comp_apply]
  have hm1 : (1 : ℝ) < (n / a ^ 2 : ℕ) := by exact_mod_cast (by omega : 1 < n / a ^ 2)
  have hm_div_ne : ((n / a ^ 2 : ℕ) : ℝ) / Real.log (n / a ^ 2 : ℕ) ≠ 0 :=
    (div_pos (by positivity) (Real.log_pos hm1)).ne'
  exact div_mul_div_cancel₀ hm_div_ne

private lemma primeCounting_div_sq_le_of_le_sqrt_sqrt {n a : ℕ} (hn : 16 ≤ n) (ha2 : 2 ≤ a)
    (haB : a ≤ n.sqrt.sqrt) :
    (Nat.primeCounting (n / a ^ 2) : ℝ) / ((n : ℝ) / Real.log n) ≤
      8 * (Real.log 4 + 1) * (1 / (a : ℝ) ^ 2) := by
  set k := n.sqrt
  have hk4 : 4 ≤ k := Nat.le_sqrt.mpr (by omega)
  have ha_sq_le_k : a ^ 2 ≤ k := by
    rw [sq]
    exact Nat.le_sqrt.mp haB
  have ha2_pos : 0 < a ^ 2 := by positivity
  set m := n / a ^ 2
  have hk_le_m : k ≤ m := by
    rw [Nat.le_div_iff_mul_le ha2_pos]
    calc
      k * a ^ 2 ≤ k * k := Nat.mul_le_mul_left k ha_sq_le_k
      _ ≤ n := Nat.sqrt_le n
  have hm4 : 4 ≤ m := le_trans hk4 hk_le_m
  have hn_le_m4 : n ≤ m ^ 4 := by
    have hn_lt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hk_sq : k + 1 ≤ k * k := by nlinarith
    have hk_pow : (k + 1) * (k + 1) ≤ k ^ 4 := by
      calc
        (k + 1) * (k + 1) ≤ (k * k) * (k * k) := Nat.mul_le_mul hk_sq hk_sq
        _ = k ^ 4 := by ring
    have hm_pow : k ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hk_le_m 4
    omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_n_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hsqrt_m_ge2 : 2 ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ m))
  have hlog_sqrt_m_pos : 0 < Real.log √(m : ℝ) := Real.log_pos (by linarith)
  have hlog_n_le : Real.log n ≤ 8 * Real.log √(m : ℝ) := by
    have h1 : Real.log n ≤ Real.log ((m : ℝ) ^ 4) :=
      Real.log_le_log hn_pos (by exact_mod_cast hn_le_m4)
    have h2 : Real.log ((m : ℝ) ^ 4) = 4 * Real.log m := Real.log_pow m 4
    have h3 : Real.log √(m : ℝ) = Real.log m / 2 := Real.log_sqrt hm_pos.le
    linarith
  have hpi_le : (Nat.primeCounting m : ℝ) ≤ (Real.log 4 + 1) * (m : ℝ) / Real.log √(m : ℝ) := by
    have hcheb := Chebyshev.pi_le_log4_mul_div (x := (m : ℝ))
      (by exact_mod_cast (by omega : 1 < m))
    rw [Nat.floor_natCast] at hcheb
    have hlog_le_sqrt : Real.log √(m : ℝ) ≤ √(m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < √(m : ℝ))]
    have hsqrt_le : √(m : ℝ) ≤ (m : ℝ) / Real.log √(m : ℝ) := by
      rw [le_div_iff₀ hlog_sqrt_m_pos]
      calc
        √(m : ℝ) * Real.log √(m : ℝ) ≤ √(m : ℝ) * √(m : ℝ) := by gcongr
        _ = m := Real.mul_self_sqrt hm_pos.le
    calc
      (Nat.primeCounting m : ℝ) ≤ Real.log 4 * (m : ℝ) / Real.log √(m : ℝ) + √(m : ℝ) := hcheb
      _ ≤ Real.log 4 * (m : ℝ) / Real.log √(m : ℝ) + (m : ℝ) / Real.log √(m : ℝ) := by gcongr
      _ = (Real.log 4 + 1) * (m : ℝ) / Real.log √(m : ℝ) := by ring
  have hm_le_div : (m : ℝ) ≤ (n : ℝ) / (a : ℝ) ^ 2 := by
    have h := Nat.cast_div_le (α := ℝ) (m := n) (n := a ^ 2)
    rwa [Nat.cast_pow] at h
  have hlog4_pos : 0 ≤ Real.log 4 + 1 := by positivity
  rw [div_le_iff₀ (div_pos hn_pos hlog_n_pos)]
  calc
    (Nat.primeCounting m : ℝ)
      ≤ (Real.log 4 + 1) * (m : ℝ) / Real.log √(m : ℝ) := hpi_le
    _ = (Real.log 4 + 1) * (m : ℝ) * (1 / Real.log √(m : ℝ)) := by ring
    _ ≤ (Real.log 4 + 1) * ((n : ℝ) / (a : ℝ) ^ 2) * (8 / Real.log n) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hm_le_div hlog4_pos) ?_ (by positivity)
        (by positivity)
      rw [div_le_div_iff₀ hlog_sqrt_m_pos hlog_n_pos]
      linarith
    _ = 8 * (Real.log 4 + 1) * (1 / (a : ℝ) ^ 2) * ((n : ℝ) / Real.log n) := by ring

private lemma sum_Icc_one_div_sq_le_sub {B : ℕ} (hB : 1 ≤ B) (M : ℕ) :
    ∑ a ∈ Finset.Icc (B + 1) M, (1 / (a : ℝ) ^ 2) ≤
      1 / (B : ℝ) - 1 / ((max B M : ℕ) : ℝ) := by
  induction M with
  | zero =>
    have hemp : Finset.Icc (B + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, Nat.max_zero, sub_self]
  | succ M ih =>
    rcases lt_or_ge M B with hlt | hge
    · have hemp : Finset.Icc (B + 1) (M + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have hmax : max B (M + 1) = B := max_eq_left (by omega)
      rw [hemp, Finset.sum_empty, hmax, sub_self]
    · rw [Finset.sum_Icc_succ_top (by omega), max_eq_right (by omega : B ≤ M + 1)]
      rw [max_eq_right hge] at ih
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      have hstep : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hM_pos.ne' hM1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hM1_pos)
          (mul_pos hM_pos hM1_pos)]
        push_cast
        nlinarith
      linarith

private lemma sum_Icc_one_div_sq_le {B : ℕ} (hB : 1 ≤ B) (M : ℕ) :
    ∑ a ∈ Finset.Icc (B + 1) M, (1 / (a : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  have h := sum_Icc_one_div_sq_le_sub hB M
  have hnonneg : 0 ≤ 1 / ((max B M : ℕ) : ℝ) := by positivity
  linarith

private lemma primeCounting_le_self (m : ℕ) : Nat.primeCounting m ≤ m := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  calc
    ((Finset.Icc 1 m).filter Nat.Prime).card ≤ (Finset.Icc 1 m).card :=
      Finset.card_filter_le _ _
    _ = m := by simp

private lemma sum_far_tail_div_le_log_div_sqrt_sqrt {n : ℕ} (hn : 16 ≤ n) :
    (∑ a ∈ Finset.Icc (n.sqrt.sqrt + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
        ((n : ℝ) / Real.log n) ≤
      Real.log n / (n.sqrt.sqrt : ℝ) := by
  set B := n.sqrt.sqrt
  have hB1 : 1 ≤ B := by
    have hk4 : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hB2 : 2 ≤ B := Nat.le_sqrt.mpr (by omega)
    omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hB_pos : (0 : ℝ) < B := by positivity
  have hsum_le :
      ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ) ≤
        (n : ℝ) * (1 / (B : ℝ)) := by
    calc
      ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ)
        ≤ ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (n : ℝ) * (1 / (a : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have h1 : (Nat.primeCounting (n / a ^ 2) : ℝ) ≤ (n / a ^ 2 : ℕ) := by
            exact_mod_cast primeCounting_le_self (n / a ^ 2)
          have h2 : ((n / a ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) ^ 2 := by
            have h := Nat.cast_div_le (α := ℝ) (m := n) (n := a ^ 2)
            rwa [Nat.cast_pow] at h
          linarith [show (n : ℝ) / (a : ℝ) ^ 2 = (n : ℝ) * (1 / (a : ℝ) ^ 2) by ring]
      _ = (n : ℝ) * ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (1 / (a : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (n : ℝ) * (1 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le hB1 n.sqrt) hn_pos.le
  rw [div_le_iff₀ (div_pos hn_pos hlog_pos)]
  calc
    ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ)
      ≤ (n : ℝ) * (1 / (B : ℝ)) := hsum_le
    _ = (Real.log n / (B : ℝ)) * ((n : ℝ) / Real.log n) := by
      field_simp

private lemma tendsto_log_div_sqrt_sqrt :
    Tendsto (fun n : ℕ ↦ Real.log n / (n.sqrt.sqrt : ℝ)) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦ √(√(√(n : ℝ)))
  have hu_atTop : Tendsto u atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have h16_div_u : Tendsto (fun n : ℕ ↦ 16 / u n) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (u n)⁻¹) atTop (nhds 0) := hu_atTop.inv_tendsto_atTop
    have hmul : Tendsto (fun n : ℕ ↦ (16 : ℝ) * (u n)⁻¹) atTop (nhds ((16 : ℝ) * 0)) :=
      hinv.const_mul 16
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ (div_eq_mul_inv 16 (u n)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h16_div_u ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 256] with n hn
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hu_ge2 : 2 ≤ u n := by
      have h1 : (16 : ℝ) ≤ √(n : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 256 ≤ n))
      have h2 : (4 : ℝ) ≤ √(√(n : ℝ)) := Real.le_sqrt_of_sq_le (by nlinarith)
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hu_pos : 0 < u n := by linarith
    have hlog_eq : Real.log n = 8 * Real.log (u n) := by
      have h1 : Real.log √(n : ℝ) = Real.log n / 2 := Real.log_sqrt hn0
      have h2 : Real.log √(√(n : ℝ)) = Real.log √(n : ℝ) / 2 :=
        Real.log_sqrt (Real.sqrt_nonneg _)
      have h3 : Real.log (u n) = Real.log √(√(n : ℝ)) / 2 :=
        Real.log_sqrt (Real.sqrt_nonneg _)
      linarith
    have hlog_le : Real.log n ≤ 8 * u n := by
      have h := Real.log_le_sub_one_of_pos hu_pos
      linarith
    set B := n.sqrt.sqrt
    have hn_le_B : (n : ℝ) ≤ ((B + 1 : ℝ) ^ 2) ^ 2 := by
      have h1 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
      have h2 : n.sqrt < (B + 1) * (B + 1) := Nat.lt_succ_sqrt n.sqrt
      have h3 : n.sqrt + 1 ≤ (B + 1) * (B + 1) := by omega
      have h4 : n ≤ ((B + 1) * (B + 1)) * ((B + 1) * (B + 1)) :=
        le_trans (by omega : n ≤ (n.sqrt + 1) * (n.sqrt + 1)) (Nat.mul_le_mul h3 h3)
      have h5 : (n : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) *
          (((B + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ)) := by exact_mod_cast h4
      push_cast at h5
      nlinarith
    have hu_sq_le_B : u n ^ 2 ≤ (B : ℝ) + 1 := by
      have hsq1 : √(n : ℝ) ≤ (B + 1 : ℝ) ^ 2 :=
        (Real.sqrt_le_left (by positivity)).mpr hn_le_B
      have hsq2 : √(√(n : ℝ)) ≤ (B : ℝ) + 1 :=
        (Real.sqrt_le_left (by positivity)).mpr hsq1
      have husq : u n ^ 2 = √(√(n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      linarith
    have hB_lower : u n ^ 2 / 2 ≤ (B : ℝ) := by nlinarith
    have hB_pos : 0 < (B : ℝ) := by nlinarith
    rw [div_le_div_iff₀ hB_pos hu_pos]
    calc
      Real.log n * u n ≤ (8 * u n) * u n := by gcongr
      _ = 16 * (u n ^ 2 / 2) := by ring
      _ ≤ 16 * (B : ℝ) := by gcongr

private lemma tendsto_sum_div_sq_div_n_div_log
    {f : ℕ → ℕ} {c : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (hle : ∀ m : ℕ, f m ≤ Nat.primeCounting m)
    (htend : Tendsto (fun m : ℕ ↦ (f m : ℝ) / ((m : ℝ) / Real.log m)) atTop (nhds c)) :
    Tendsto
      (fun n : ℕ ↦
        (∑ a ∈ (Finset.Icc 2 n.sqrt).filter P, (f (n / a ^ 2) : ℝ)) /
          ((n : ℝ) / Real.log n))
      atTop
      (nhds (c * ∑' a : ℕ, if 2 ≤ a ∧ P a then 1 / (a : ℝ) ^ 2 else 0)) := by
  let g : ℕ → ℝ := fun a ↦ if 2 ≤ a ∧ P a then 1 / (a : ℝ) ^ 2 else 0
  have hzeta_sum : Summable (fun a : ℕ ↦ 1 / (a : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hg_summable : Summable g :=
    Summable.of_nonneg_of_le
      (fun a ↦ by dsimp only [g]; split_ifs <;> positivity)
      (fun a ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; positivity])
      hzeta_sum
  have hg_partial : Tendsto (fun A : ℕ ↦ c * ∑ a ∈ Finset.range (A + 1), g a)
      atTop (nhds (c * ∑' a : ℕ, g a)) :=
    (hg_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul c
  let tailBound : ℕ → ℝ := fun A ↦
    (∑' a : ℕ, 1 / (a : ℝ) ^ 2) - ∑ a ∈ Finset.range (A + 1), (1 / (a : ℝ) ^ 2)
  have htail_zero : Tendsto (fun A : ℕ ↦ 8 * (Real.log 4 + 1) * tailBound A)
      atTop (nhds 0) := by
    have hsub : Tendsto tailBound atTop
        (nhds ((∑' a : ℕ, 1 / (a : ℝ) ^ 2) - ∑' a : ℕ, 1 / (a : ℝ) ^ 2)) :=
      tendsto_const_nhds.sub
        (hzeta_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at hsub
    simpa only [mul_zero] using hsub.const_mul (8 * (Real.log 4 + 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hA_ev : ∀ᶠ A : ℕ in atTop,
      2 ≤ A ∧
        |c * (∑ a ∈ Finset.range (A + 1), g a) - c * ∑' a : ℕ, g a| < ε / 4 ∧
        8 * (Real.log 4 + 1) * tailBound A < ε / 4 := by
    filter_upwards [eventually_ge_atTop 2,
      (Metric.tendsto_nhds.mp hg_partial) (ε / 4) hε4,
      (tendsto_order.mp htail_zero).2 (ε / 4) hε4] with A hA2 hAg hAt
    rw [Real.dist_eq] at hAg
    exact ⟨hA2, hAg, hAt⟩
  obtain ⟨A, hA2, hAg, hAt⟩ := hA_ev.exists
  have hrange_eq : ∑ a ∈ Finset.range (A + 1), g a =
      ∑ a ∈ (Finset.Icc 2 A).filter P, (1 / (a : ℝ) ^ 2) := by
    dsimp only [g]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, by omega⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, h1, h3⟩⟩
  have hhead_tend : Tendsto
      (fun n : ℕ ↦
        (∑ a ∈ (Finset.Icc 2 A).filter P, (f (n / a ^ 2) : ℝ)) / ((n : ℝ) / Real.log n))
      atTop (nhds (c * ∑ a ∈ Finset.range (A + 1), g a)) := by
    rw [hrange_eq, Finset.mul_sum]
    refine (tendsto_finsetSum ((Finset.Icc 2 A).filter P) fun a ha ↦
      tendsto_term_div_n_div_log htend
        (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1).congr fun n ↦
      (Finset.sum_div _ _ _).symm
  have hn_ev : ∀ᶠ n : ℕ in atTop,
      max (A ^ 2) 16 ≤ n ∧
        |(∑ a ∈ (Finset.Icc 2 A).filter P, (f (n / a ^ 2) : ℝ)) / ((n : ℝ) / Real.log n) -
            c * ∑ a ∈ Finset.range (A + 1), g a| < ε / 4 ∧
        Real.log n / (n.sqrt.sqrt : ℝ) < ε / 4 := by
    filter_upwards [eventually_ge_atTop (max (A ^ 2) 16),
      (Metric.tendsto_nhds.mp hhead_tend) (ε / 4) hε4,
      (tendsto_order.mp tendsto_log_div_sqrt_sqrt).2 (ε / 4) hε4] with n hn1 hn2 hn3
    rw [Real.dist_eq] at hn2
    exact ⟨hn1, hn2, hn3⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, hhead_err, hfar_err⟩ := hN n hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hA_le_sqrt : A ≤ n.sqrt := by
    have hAsq : A * A ≤ n := by
      have := le_trans (le_max_left (A ^ 2) 16) hn_ge
      nlinarith
    exact Nat.le_sqrt.mpr hAsq
  have hsplit : (Finset.Icc 2 n.sqrt).filter P =
      (Finset.Icc 2 A).filter P ∪ (Finset.Icc (A + 1) n.sqrt).filter P := by
    rw [← Finset.filter_union]
    congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ((Finset.Icc 2 A).filter P)
      ((Finset.Icc (A + 1) n.sqrt).filter P) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha2).1).1
    omega
  have hn_div_pos : 0 < (n : ℝ) / Real.log n := n_div_log_pos (by omega)
  have htail_nonneg :
      0 ≤ (∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P, (f (n / a ^ 2) : ℝ)) /
          ((n : ℝ) / Real.log n) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hn_div_pos.le
  set B := n.sqrt.sqrt
  have hmid_bound :
      (∑ a ∈ Finset.Icc (A + 1) B, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
          ((n : ℝ) / Real.log n) < ε / 4 := by
    calc
      (∑ a ∈ Finset.Icc (A + 1) B, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
          ((n : ℝ) / Real.log n)
        = ∑ a ∈ Finset.Icc (A + 1) B,
            (Nat.primeCounting (n / a ^ 2) : ℝ) / ((n : ℝ) / Real.log n) := Finset.sum_div _ _ _
      _ ≤ ∑ a ∈ Finset.Icc (A + 1) B, 8 * (Real.log 4 + 1) * (1 / (a : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_mem := Finset.mem_Icc.mp ha
          exact primeCounting_div_sq_le_of_le_sqrt_sqrt hn16 (by omega) ha_mem.2
      _ = 8 * (Real.log 4 + 1) * ∑ a ∈ Finset.Icc (A + 1) B, (1 / (a : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ 8 * (Real.log 4 + 1) * tailBound A := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdisj_AB : Disjoint (Finset.range (A + 1)) (Finset.Icc (A + 1) B) := by
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            have := Finset.mem_range.mp ha1
            have := Finset.mem_Icc.mp ha2
            omega
          have hunion_le :
              ∑ a ∈ Finset.range (A + 1) ∪ Finset.Icc (A + 1) B, (1 / (a : ℝ) ^ 2) ≤
                ∑' a : ℕ, 1 / (a : ℝ) ^ 2 :=
            hzeta_sum.sum_le_tsum _ (fun _ _ ↦ by positivity)
          rw [Finset.sum_union hdisj_AB] at hunion_le
          dsimp only [tailBound]
          linarith
      _ < ε / 4 := hAt
  have htail_bound :
      (∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P, (f (n / a ^ 2) : ℝ)) /
          ((n : ℝ) / Real.log n) < ε / 4 + ε / 4 := by
    have hsub_union : Finset.Icc (A + 1) n.sqrt ⊆
        Finset.Icc (A + 1) B ∪ Finset.Icc (B + 1) n.sqrt := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_Icc] at ha ⊢
      omega
    have hdisj_B : Disjoint (Finset.Icc (A + 1) B) (Finset.Icc (B + 1) n.sqrt) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_Icc.mp ha1).2
      have h2 := (Finset.mem_Icc.mp ha2).1
      omega
    have hsum_le :
        ∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P, (f (n / a ^ 2) : ℝ) ≤
          (∑ a ∈ Finset.Icc (A + 1) B, (Nat.primeCounting (n / a ^ 2) : ℝ)) +
            ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ) := by
      calc
        ∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P, (f (n / a ^ 2) : ℝ)
          ≤ ∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P,
              (Nat.primeCounting (n / a ^ 2) : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ by exact_mod_cast hle (n / a ^ 2)
        _ ≤ ∑ a ∈ Finset.Icc (A + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ ≤ ∑ a ∈ Finset.Icc (A + 1) B ∪ Finset.Icc (B + 1) n.sqrt,
              (Nat.primeCounting (n / a ^ 2) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = (∑ a ∈ Finset.Icc (A + 1) B, (Nat.primeCounting (n / a ^ 2) : ℝ)) +
              ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ) :=
            Finset.sum_union hdisj_B
    have hfar_bound :
        (∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
            ((n : ℝ) / Real.log n) < ε / 4 :=
      lt_of_le_of_lt (sum_far_tail_div_le_log_div_sqrt_sqrt hn16) hfar_err
    calc
      (∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P, (f (n / a ^ 2) : ℝ)) /
          ((n : ℝ) / Real.log n)
        ≤ ((∑ a ∈ Finset.Icc (A + 1) B, (Nat.primeCounting (n / a ^ 2) : ℝ)) +
            ∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
              ((n : ℝ) / Real.log n) :=
          div_le_div_of_nonneg_right hsum_le hn_div_pos.le
      _ = (∑ a ∈ Finset.Icc (A + 1) B, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
            ((n : ℝ) / Real.log n) +
          (∑ a ∈ Finset.Icc (B + 1) n.sqrt, (Nat.primeCounting (n / a ^ 2) : ℝ)) /
            ((n : ℝ) / Real.log n) := add_div _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hmid_bound hfar_bound
  rw [Real.dist_eq, hsplit, Finset.sum_union hdisj, add_div]
  set xHead := (∑ a ∈ (Finset.Icc 2 A).filter P, (f (n / a ^ 2) : ℝ)) / ((n : ℝ) / Real.log n)
  set xTail := (∑ a ∈ (Finset.Icc (A + 1) n.sqrt).filter P, (f (n / a ^ 2) : ℝ)) /
    ((n : ℝ) / Real.log n)
  set yHead := c * ∑ a ∈ Finset.range (A + 1), g a
  set yInf := c * ∑' a : ℕ, g a
  rw [abs_lt] at hhead_err hAg ⊢
  constructor <;> linarith

/-! ### Asymptotics of `spCount` and `spCountLt` and comparison with primes -/

private lemma riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  have hcast : ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

private lemma tsum_ite_two_le_one_div_sq :
    (∑' a : ℕ, if 2 ≤ a then 1 / (a : ℝ) ^ 2 else 0) = Real.pi ^ 2 / 6 - 1 := by
  have hinit : HasSum (fun a : ℕ ↦ if a ∈ Finset.range 2 then (1 : ℝ) / (a : ℝ) ^ 2 else 0)
      (∑ a ∈ Finset.range 2, (1 : ℝ) / (a : ℝ) ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha
  have hsum2 : ∑ a ∈ Finset.range 2, (1 : ℝ) / (a : ℝ) ^ 2 = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum2] at hinit
  have hsub := hasSum_zeta_two.sub hinit
  refine HasSum.tsum_eq (hsub.congr_fun fun a ↦ ?_)
  simp only [Finset.mem_range]
  split_ifs with h1 h2 h2
  · omega
  · ring
  · ring
  · omega

private lemma pi_sq_div_six_sub_one_pos : 0 < Real.pi ^ 2 / 6 - 1 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

private lemma tendsto_spCount_div :
    Tendsto (fun n : ℕ ↦ (spCount n : ℝ) / ((n : ℝ) / Real.log n))
      atTop (nhds (Real.pi ^ 2 / 6 - 1)) := by
  have h := tendsto_sum_div_sq_div_n_div_log (fun _ : ℕ ↦ True) (fun _ ↦ le_rfl)
    tendsto_primeCounting_div
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ ↦ trivial), one_mul,
    tsum_ite_two_le_one_div_sq] at h
  refine h.congr fun n ↦ ?_
  rw [spCount_eq_sum_Icc_sqrt_primeCounting, Nat.cast_sum]

/-- Cumulative square-prime count asymptotic in terms of `π ^ 2 / 6 - 1`:
`spCount n ~ (π ^ 2 / 6 - 1) * (n / log n)` as `n → ∞`. -/
theorem spCount_isEquivalent_pi_sq :
    (fun n : ℕ ↦ (spCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Real.pi ^ 2 / 6 - 1) * ((n : ℝ) / Real.log n)) :=
  isEquivalent_const_mul_n_div_log_of_tendsto pi_sq_div_six_sub_one_pos.ne' tendsto_spCount_div

/-- Cumulative square-prime count asymptotic in terms of `(riemannZeta 2).re - 1`:
`spCount n ~ ((riemannZeta 2).re - 1) * (n / log n)` as `n → ∞`. -/
theorem spCount_isEquivalent_zeta :
    (fun n : ℕ ↦ (spCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((riemannZeta 2).re - 1) * ((n : ℝ) / Real.log n)) := by
  simpa only [riemannZeta_two_re] using spCount_isEquivalent_pi_sq

/-- Strict square-prime count asymptotic in terms of `π ^ 2 / 6 - 1`:
`spCountLt n ~ (π ^ 2 / 6 - 1) * (n / log n)` as `n → ∞`. -/
theorem spCountLt_isEquivalent_pi_sq :
    (fun n : ℕ ↦ (spCountLt n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (Real.pi ^ 2 / 6 - 1) * ((n : ℝ) / Real.log n)) :=
  isEquivalent_of_le_of_le_add_one pi_sq_div_six_sub_one_pos.ne'
    spCountLt_le_spCount spCount_le_spCountLt_add_one spCount_isEquivalent_pi_sq

/-- Strict square-prime count asymptotic in terms of `(riemannZeta 2).re - 1`:
`spCountLt n ~ ((riemannZeta 2).re - 1) * (n / log n)` as `n → ∞`. -/
theorem spCountLt_isEquivalent_zeta :
    (fun n : ℕ ↦ (spCountLt n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((riemannZeta 2).re - 1) * ((n : ℝ) / Real.log n)) := by
  simpa only [riemannZeta_two_re] using spCountLt_isEquivalent_pi_sq

/-- For all sufficiently large `n`, there are strictly fewer square-prime numbers at most `n`
than prime numbers at most `n`. -/
theorem eventually_spCount_lt_primeCounting :
    ∀ᶠ n : ℕ in atTop, spCount n < Nat.primeCounting n := by
  have hlt : Real.pi ^ 2 / 6 - 1 < 1 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have hdiff : Tendsto
      (fun n : ℕ ↦
        (spCount n : ℝ) / ((n : ℝ) / Real.log n) -
          (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n))
      atTop (nhds ((Real.pi ^ 2 / 6 - 1) - 1)) :=
    tendsto_spCount_div.sub tendsto_primeCounting_div
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_order.mp hdiff).2 0 (by linarith)] with n hn3 hneg
  have hpos : 0 < (n : ℝ) / Real.log n := n_div_log_pos hn3
  rw [← sub_div, div_lt_iff₀ hpos, zero_mul, sub_lt_zero] at hneg
  exact Nat.cast_lt.mp hneg

/-- For all sufficiently large `n`, there are strictly fewer square-prime numbers strictly smaller
than `n` than prime numbers strictly smaller than `n`. -/
theorem eventually_spCountLt_lt_primeCounting' :
    ∀ᶠ n : ℕ in atTop, spCountLt n < Nat.primeCounting' n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_spCount_lt_primeCounting
  rw [eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [spCountLt_succ, ← Nat.primeCounting_eq_primeCounting'_succ]
  exact hN m (by omega)

/-! ### Decimal last-digit Hurwitz-zeta constants and evaluation -/

/-- Sum of the real parts of the four Hurwitz zeta values `ζ(2, r / 10)` for `r ∈ {1, 9, 3, 7}`
governing the decimal last-digit distribution of square-prime numbers. -/
noncomputable def hurwitzZetaTwoMod10Sum : ℝ :=
  (HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re +
    (HurwitzZeta.hurwitzZeta (9 / 10 : ℝ) 2).re +
    (HurwitzZeta.hurwitzZeta (3 / 10 : ℝ) 2).re +
    (HurwitzZeta.hurwitzZeta (7 / 10 : ℝ) 2).re

lemma hurwitzZetaTwoMod10Sum_def :
    hurwitzZetaTwoMod10Sum =
      (HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re +
        (HurwitzZeta.hurwitzZeta (9 / 10 : ℝ) 2).re +
        (HurwitzZeta.hurwitzZeta (3 / 10 : ℝ) 2).re +
        (HurwitzZeta.hurwitzZeta (7 / 10 : ℝ) 2).re := by
  rw [hurwitzZetaTwoMod10Sum]

/-- Asymptotic density constant `(hurwitzZetaTwoMod10Sum - 100) / 400` for square-prime numbers
having a fixed decimal last digit `d ∈ {1, 3, 7, 9}` relative to `n / log n`. -/
noncomputable def spLastDigitConstant : ℝ :=
  (hurwitzZetaTwoMod10Sum - 100) / 400

lemma spLastDigitConstant_def :
    spLastDigitConstant = (hurwitzZetaTwoMod10Sum - 100) / 400 := by
  rw [spLastDigitConstant]

private lemma hasSum_mod_ten_one_div_sq {r : ℕ} (hr1 : 1 ≤ r) (hr9 : r ≤ 9) :
    HasSum (fun a : ℕ ↦ if a % 10 = r then 1 / (a : ℝ) ^ 2 else 0)
      ((HurwitzZeta.hurwitzZeta (((r : ℝ) / 10 : ℝ) : UnitAddCircle) 2).re / 100) := by
  let x : ℝ := (r : ℝ) / 10
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hr_le : (r : ℝ) ≤ 10 := by exact_mod_cast (by omega : r ≤ 10)
    dsimp only [x]
    linarith
  have hs : 1 < ((2 : ℂ)).re := by norm_num
  have hc := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hx_mem hs
  have hre : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + x) ^ 2)
      (HurwitzZeta.hurwitzZeta (x : UnitAddCircle) 2).re := by
    refine (Complex.reCLM.hasSum hc).congr_fun fun k ↦ ?_
    symm
    change (1 / ((k : ℂ) + (x : ℂ)) ^ (2 : ℂ)).re = 1 / ((k : ℝ) + x) ^ 2
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hcast : (1 : ℂ) / ((k : ℂ) + (x : ℂ)) ^ 2 =
        (((1 / ((k : ℝ) + x) ^ 2 : ℝ) : ℂ)) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  have hdiv : HasSum (fun k : ℕ ↦ 1 / ((10 * k + r : ℕ) : ℝ) ^ 2)
      ((HurwitzZeta.hurwitzZeta (x : UnitAddCircle) 2).re / 100) := by
    refine (hre.div_const 100).congr_fun fun k ↦ ?_
    symm
    change 1 / ((k : ℝ) + (r : ℝ) / 10) ^ 2 / 100 = 1 / ((10 * k + r : ℕ) : ℝ) ^ 2
    have hpos : (0 : ℝ) < ((10 * k + r : ℕ) : ℝ) := by
      have : 0 < 10 * k + r := by omega
      exact_mod_cast this
    have hpos' : (0 : ℝ) < (k : ℝ) + (r : ℝ) / 10 := by positivity
    push_cast
    field_simp
    ring
  have hinj : Function.Injective (fun k : ℕ ↦ 10 * k + r) := by
    intro k₁ k₂ h
    dsimp only at h
    omega
  refine (hinj.hasSum_iff ?_).mp (hdiv.congr_fun fun k ↦ ?_)
  · intro a ha
    split_ifs with hmod
    · exfalso
      refine ha ⟨a / 10, ?_⟩
      dsimp only
      omega
    · rfl
  · simp only [Function.comp_apply]
    have hmod : (10 * k + r) % 10 = r := by omega
    simp only [hmod, ↓reduceIte]

private lemma hasSum_dvd_one_div_sq {m : ℕ} (hm : 0 < m) :
    HasSum (fun a : ℕ ↦ if m ∣ a then 1 / (a : ℝ) ^ 2 else 0)
      ((1 / (m : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) := by
  have hmul : HasSum (fun k : ℕ ↦ 1 / ((m * k : ℕ) : ℝ) ^ 2)
      ((1 / (m : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) := by
    refine (hasSum_zeta_two.mul_left (1 / (m : ℝ) ^ 2)).congr_fun fun k ↦ ?_
    symm
    push_cast
    ring
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := mul_right_injective₀ hm.ne'
  refine (hinj.hasSum_iff ?_).mp (hmul.congr_fun fun k ↦ ?_)
  · intro a ha
    split_ifs with hdvd
    · exfalso
      rcases hdvd with ⟨k, rfl⟩
      exact ha ⟨k, rfl⟩
    · rfl
  · simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]

/-- Closed-form evaluation of `hurwitzZetaTwoMod10Sum` via modulo-10 inclusion-exclusion on
`ζ(2) = π ^ 2 / 6`:
`ζ(2, 1/10) + ζ(2, 9/10) + ζ(2, 3/10) + ζ(2, 7/10) = 12 * π ^ 2`. -/
theorem hurwitzZetaTwoMod10Sum_eq : hurwitzZetaTwoMod10Sum = 12 * Real.pi ^ 2 := by
  have h1 := hasSum_mod_ten_one_div_sq (r := 1) (by omega) (by omega)
  have h9 := hasSum_mod_ten_one_div_sq (r := 9) (by omega) (by omega)
  have h3 := hasSum_mod_ten_one_div_sq (r := 3) (by omega) (by omega)
  have h7 := hasSum_mod_ten_one_div_sq (r := 7) (by omega) (by omega)
  have hfour := ((h1.add h9).add h3).add h7
  have hall := hasSum_zeta_two
  have hd2 := hasSum_dvd_one_div_sq (m := 2) (by omega)
  have hd5 := hasSum_dvd_one_div_sq (m := 5) (by omega)
  have hd10 := hasSum_dvd_one_div_sq (m := 10) (by omega)
  have hsieve := ((hall.sub hd2).sub hd5).add hd10
  have hfour' : HasSum
      (fun a : ℕ ↦
        1 / (a : ℝ) ^ 2 - (if 2 ∣ a then 1 / (a : ℝ) ^ 2 else 0) -
          (if 5 ∣ a then 1 / (a : ℝ) ^ 2 else 0) +
          (if 10 ∣ a then 1 / (a : ℝ) ^ 2 else 0))
      ((HurwitzZeta.hurwitzZeta (((1 : ℕ) : ℝ) / 10 : ℝ) 2).re / 100 +
        (HurwitzZeta.hurwitzZeta (((9 : ℕ) : ℝ) / 10 : ℝ) 2).re / 100 +
        (HurwitzZeta.hurwitzZeta (((3 : ℕ) : ℝ) / 10 : ℝ) 2).re / 100 +
        (HurwitzZeta.hurwitzZeta (((7 : ℕ) : ℝ) / 10 : ℝ) 2).re / 100) := by
    refine hfour.congr_fun fun a ↦ ?_
    have hdvd2 : 2 ∣ a ↔ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero
    have hdvd5 : 5 ∣ a ↔ a % 5 = 0 := Nat.dvd_iff_mod_eq_zero
    have hdvd10 : 10 ∣ a ↔ a % 10 = 0 := Nat.dvd_iff_mod_eq_zero
    change 1 / (a : ℝ) ^ 2 - (if 2 ∣ a then 1 / (a : ℝ) ^ 2 else 0) -
          (if 5 ∣ a then 1 / (a : ℝ) ^ 2 else 0) +
          (if 10 ∣ a then 1 / (a : ℝ) ^ 2 else 0) =
        (if a % 10 = 1 then 1 / (a : ℝ) ^ 2 else 0) +
          (if a % 10 = 9 then 1 / (a : ℝ) ^ 2 else 0) +
          (if a % 10 = 3 then 1 / (a : ℝ) ^ 2 else 0) +
          (if a % 10 = 7 then 1 / (a : ℝ) ^ 2 else 0)
    simp only [hdvd2, hdvd5, hdvd10]
    have hrem : a % 10 = 0 ∨ a % 10 = 1 ∨ a % 10 = 2 ∨ a % 10 = 3 ∨ a % 10 = 4 ∨
        a % 10 = 5 ∨ a % 10 = 6 ∨ a % 10 = 7 ∨ a % 10 = 8 ∨ a % 10 = 9 := by omega
    have hmod2 : a % 2 = (a % 10) % 2 := by omega
    have hmod5 : a % 5 = (a % 10) % 5 := by omega
    rw [hmod2, hmod5]
    rcases hrem with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have heq := hfour'.unique hsieve
  rw [hurwitzZetaTwoMod10Sum_def]
  norm_num at heq
  linarith

/-- Closed-form expression for `spLastDigitConstant`:
`spLastDigitConstant = (3 * π ^ 2 - 25) / 100`. -/
theorem spLastDigitConstant_eq_pi_sq :
    spLastDigitConstant = (3 * Real.pi ^ 2 - 25) / 100 := by
  rw [spLastDigitConstant_def, hurwitzZetaTwoMod10Sum_eq]
  ring

/-- The decimal last-digit asymptotic constant `spLastDigitConstant` is strictly positive. -/
theorem spLastDigitConstant_pos : 0 < spLastDigitConstant := by
  rw [spLastDigitConstant_eq_pi_sq]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  nlinarith

/-! ### Repaired decimal last-digit asymptotics and refutation of `- 4` -/

private lemma tsum_ite_two_le_mod_ten_one :
    (∑' a : ℕ, if 2 ≤ a ∧ a % 10 = 1 then 1 / (a : ℝ) ^ 2 else 0) =
      (HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re / 100 - 1 := by
  have h1 := hasSum_mod_ten_one_div_sq (r := 1) (by omega) (by omega)
  have hsingle : HasSum (fun a : ℕ ↦ if a = 1 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 1 1
  have hsub : HasSum (fun a : ℕ ↦ if 2 ≤ a ∧ a % 10 = 1 then 1 / (a : ℝ) ^ 2 else 0)
      ((HurwitzZeta.hurwitzZeta (((1 : ℕ) : ℝ) / 10 : ℝ) 2).re / 100 - 1) := by
    refine (h1.sub hsingle).congr_fun fun a ↦ ?_
    change (if 2 ≤ a ∧ a % 10 = 1 then 1 / (a : ℝ) ^ 2 else 0) =
        (if a % 10 = 1 then 1 / (a : ℝ) ^ 2 else 0) - (if a = 1 then (1 : ℝ) else 0)
    rcases eq_or_ne a 1 with rfl | hne
    · norm_num
    · have ha_iff : (2 ≤ a ∧ a % 10 = 1) ↔ a % 10 = 1 :=
        ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩
      have hite : (if a = 1 then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hite, sub_zero]
      simp only [ha_iff]
  simpa only [Nat.cast_one] using hsub.tsum_eq

private lemma tsum_ite_two_le_mod_ten_of_two_le {r : ℕ} (hr2 : 2 ≤ r) (hr9 : r ≤ 9) :
    (∑' a : ℕ, if 2 ≤ a ∧ a % 10 = r then 1 / (a : ℝ) ^ 2 else 0) =
      (HurwitzZeta.hurwitzZeta (((r : ℝ) / 10 : ℝ) : UnitAddCircle) 2).re / 100 := by
  have hr := hasSum_mod_ten_one_div_sq (r := r) (by omega) hr9
  refine (hr.congr_fun fun a : ℕ ↦ ?_).tsum_eq
  have heq : (2 ≤ a ∧ a % 10 = r) ↔ a % 10 = r :=
    ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩
  simp only [heq]

private lemma coprime_nine_mul_mod_ten {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    Nat.Coprime ((9 * d) % 10) 10 := by
  have hd_cases : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 := by
    have hnot2 : d % 2 ≠ 0 := by
      intro h2
      have hdvd2 : 2 ∣ Nat.gcd d 10 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide)
      rw [hcop] at hdvd2
      omega
    have hnot5 : d % 5 ≠ 0 := by
      intro h5
      have hdvd5 : 5 ∣ Nat.gcd d 10 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5) (by decide)
      rw [hcop] at hdvd5
      omega
    omega
  rcases hd_cases with rfl | rfl | rfl | rfl <;> decide

private lemma tendsto_spCountMod10_div {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    Tendsto (fun n : ℕ ↦ (spCountMod10 d n : ℝ) / ((n : ℝ) / Real.log n))
      atTop (nhds ((hurwitzZetaTwoMod10Sum - 100) / 400)) := by
  have hd'_lt : (9 * d) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hd'_cop : Nat.Coprime ((9 * d) % 10) 10 := coprime_nine_mul_mod_ten hd10 hcop
  have ht1 := tendsto_sum_div_sq_div_n_div_log (fun a ↦ a % 10 = 1)
    (primeCountMod10_le_primeCounting d) (tendsto_primeCountMod10_div hd10 hcop)
  have ht9 := tendsto_sum_div_sq_div_n_div_log (fun a ↦ a % 10 = 9)
    (primeCountMod10_le_primeCounting d) (tendsto_primeCountMod10_div hd10 hcop)
  have ht3 := tendsto_sum_div_sq_div_n_div_log (fun a ↦ a % 10 = 3)
    (primeCountMod10_le_primeCounting ((9 * d) % 10))
    (tendsto_primeCountMod10_div hd'_lt hd'_cop)
  have ht7 := tendsto_sum_div_sq_div_n_div_log (fun a ↦ a % 10 = 7)
    (primeCountMod10_le_primeCounting ((9 * d) % 10))
    (tendsto_primeCountMod10_div hd'_lt hd'_cop)
  rw [tsum_ite_two_le_mod_ten_one] at ht1
  rw [tsum_ite_two_le_mod_ten_of_two_le (r := 9) (by omega) (by omega),
    show ((9 : ℕ) : ℝ) / 10 = 9 / 10 by norm_num] at ht9
  rw [tsum_ite_two_le_mod_ten_of_two_le (r := 3) (by omega) (by omega),
    show ((3 : ℕ) : ℝ) / 10 = 3 / 10 by norm_num] at ht3
  rw [tsum_ite_two_le_mod_ten_of_two_le (r := 7) (by omega) (by omega),
    show ((7 : ℕ) : ℝ) / 10 = 7 / 10 by norm_num] at ht7
  have hsum := ((ht1.add ht9).add ht3).add ht7
  have hconst :
      1 / 4 * ((HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re / 100 - 1) +
        1 / 4 * ((HurwitzZeta.hurwitzZeta (9 / 10 : ℝ) 2).re / 100) +
        1 / 4 * ((HurwitzZeta.hurwitzZeta (3 / 10 : ℝ) 2).re / 100) +
        1 / 4 * ((HurwitzZeta.hurwitzZeta (7 / 10 : ℝ) 2).re / 100) =
      (hurwitzZetaTwoMod10Sum - 100) / 400 := by
    rw [hurwitzZetaTwoMod10Sum_def]
    ring
  rw [hconst] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [spCountMod10_eq_sum_four_residues hd10 hcop n]
  push_cast
  ring

/-- Repaired decimal last-digit asymptotic in Hurwitz-zeta form: for any `d < 10` coprime to `10`
(`d ∈ {1, 3, 7, 9}`), the inclusive count `spCountMod10 d n` of square-prime numbers `m ≤ n` with
last digit `d` is asymptotic to `((hurwitzZetaTwoMod10Sum - 100) / 400) * (n / log n)`. -/
theorem spCountMod10_isEquivalent_hurwitz {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    (fun n : ℕ ↦ (spCountMod10 d n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((hurwitzZetaTwoMod10Sum - 100) / 400) * ((n : ℝ) / Real.log n)) := by
  have hc_ne : (hurwitzZetaTwoMod10Sum - 100) / 400 ≠ 0 := by
    rw [← spLastDigitConstant_def]
    exact spLastDigitConstant_pos.ne'
  exact isEquivalent_const_mul_n_div_log_of_tendsto hc_ne (tendsto_spCountMod10_div hd10 hcop)

/-- Repaired decimal last-digit asymptotic for the strict count `spCountMod10Lt d n` (`m < n`) in
Hurwitz-zeta form, for any `d < 10` coprime to `10`. -/
theorem spCountMod10Lt_isEquivalent_hurwitz {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    (fun n : ℕ ↦ (spCountMod10Lt d n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((hurwitzZetaTwoMod10Sum - 100) / 400) * ((n : ℝ) / Real.log n)) := by
  have hc_ne : (hurwitzZetaTwoMod10Sum - 100) / 400 ≠ 0 := by
    rw [← spLastDigitConstant_def]
    exact spLastDigitConstant_pos.ne'
  exact isEquivalent_of_le_of_le_add_one hc_ne
    (spCountMod10Lt_le_spCountMod10 d) (spCountMod10_le_spCountMod10Lt_add_one d)
    (spCountMod10_isEquivalent_hurwitz hd10 hcop)

/-- Explicit specialization of the repaired Hurwitz-zeta last-digit asymptotic to square-prime
numbers ending in `1` (`spCountMod10 1 n`), written directly with the four `HurwitzZeta.hurwitzZeta`
terms and `- 100`. -/
theorem spCountMod10_one_isEquivalent_hurwitz :
    (fun n : ℕ ↦ (spCountMod10 1 n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (((HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re +
            (HurwitzZeta.hurwitzZeta (9 / 10 : ℝ) 2).re +
            (HurwitzZeta.hurwitzZeta (3 / 10 : ℝ) 2).re +
            (HurwitzZeta.hurwitzZeta (7 / 10 : ℝ) 2).re - 100) / 400) *
          ((n : ℝ) / Real.log n)) := by
  rw [← hurwitzZetaTwoMod10Sum_def]
  exact spCountMod10_isEquivalent_hurwitz (by decide) (by decide)

/-- Explicit specialization of the repaired Hurwitz-zeta last-digit asymptotic to the strict count
`spCountMod10Lt 1 n` of square-prime numbers `< n` ending in `1`. -/
theorem spCountMod10Lt_one_isEquivalent_hurwitz :
    (fun n : ℕ ↦ (spCountMod10Lt 1 n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (((HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re +
            (HurwitzZeta.hurwitzZeta (9 / 10 : ℝ) 2).re +
            (HurwitzZeta.hurwitzZeta (3 / 10 : ℝ) 2).re +
            (HurwitzZeta.hurwitzZeta (7 / 10 : ℝ) 2).re - 100) / 400) *
          ((n : ℝ) / Real.log n)) := by
  rw [← hurwitzZetaTwoMod10Sum_def]
  exact spCountMod10Lt_isEquivalent_hurwitz (by decide) (by decide)

/-- Closed-form decimal last-digit asymptotic in terms of `(3 * π ^ 2 - 25) / 100`: for any
`d < 10` coprime to `10`, `spCountMod10 d n ~ ((3 * π ^ 2 - 25) / 100) * (n / log n)`. -/
theorem spCountMod10_isEquivalent_pi_sq {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    (fun n : ℕ ↦ (spCountMod10 d n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((3 * Real.pi ^ 2 - 25) / 100) * ((n : ℝ) / Real.log n)) := by
  have h := spCountMod10_isEquivalent_hurwitz hd10 hcop
  rw [← spLastDigitConstant_def, spLastDigitConstant_eq_pi_sq] at h
  exact h

/-- Closed-form decimal last-digit asymptotic for the strict count `spCountMod10Lt d n` in terms of
`(3 * π ^ 2 - 25) / 100`, for any `d < 10` coprime to `10`. -/
theorem spCountMod10Lt_isEquivalent_pi_sq {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    (fun n : ℕ ↦ (spCountMod10Lt d n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((3 * Real.pi ^ 2 - 25) / 100) * ((n : ℝ) / Real.log n)) := by
  have h := spCountMod10Lt_isEquivalent_hurwitz hd10 hcop
  rw [← spLastDigitConstant_def, spLastDigitConstant_eq_pi_sq] at h
  exact h

private lemma not_isEquivalent_const_mul_n_div_log_of_ne {f : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (heq₁ : f ~[atTop] (fun n : ℕ ↦ c₁ * ((n : ℝ) / Real.log n))) :
    ¬ (f ~[atTop] (fun n : ℕ ↦ c₂ * ((n : ℝ) / Real.log n))) := by
  intro heq₂
  have htrans := heq₁.symm.trans heq₂
  have hnz : ∀ᶠ n : ℕ in atTop, c₂ * ((n : ℝ) / Real.log n) ≠ 0 := by
    filter_upwards [eventually_n_div_log_ne_zero] with n hn
    exact mul_ne_zero hc₂ hn
  have htend := (isEquivalent_iff_tendsto_one hnz).mp htrans
  have hconst : Tendsto
      (fun n : ℕ ↦ (c₁ * ((n : ℝ) / Real.log n)) / (c₂ * ((n : ℝ) / Real.log n)))
      atTop (nhds (c₁ / c₂)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_n_div_log_ne_zero] with n hn
    exact (mul_div_mul_right c₁ c₂ hn).symm
  have hdiv_eq : c₁ / c₂ = 1 := tendsto_nhds_unique hconst htend
  exact hne ((div_eq_one_iff_eq hc₂).mp hdiv_eq)

/-- Refutation of the literal `- 4` constant for `spCountMod10`: for every `d < 10` coprime to
`10`, `spCountMod10 d n` is not asymptotic to
`((hurwitzZetaTwoMod10Sum - 4) / 400) * (n / log n)`. -/
theorem not_spCountMod10_isEquivalent_sub_four {d : ℕ} (hd10 : d < 10) (hcop : Nat.Coprime d 10) :
    ¬ ((fun n : ℕ ↦ (spCountMod10 d n : ℝ)) ~[atTop]
        (fun n : ℕ ↦ ((hurwitzZetaTwoMod10Sum - 4) / 400) * ((n : ℝ) / Real.log n))) := by
  have hc₂ : (hurwitzZetaTwoMod10Sum - 4) / 400 ≠ 0 := by
    rw [hurwitzZetaTwoMod10Sum_eq]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hne : (hurwitzZetaTwoMod10Sum - 100) / 400 ≠ (hurwitzZetaTwoMod10Sum - 4) / 400 := by
    linarith
  exact not_isEquivalent_const_mul_n_div_log_of_ne hc₂ hne
    (spCountMod10_isEquivalent_hurwitz hd10 hcop)

/-- Refutation of the literal `- 4` constant for the strict count `spCountMod10Lt`: for every
`d < 10` coprime to `10`, `spCountMod10Lt d n` is not asymptotic to
`((hurwitzZetaTwoMod10Sum - 4) / 400) * (n / log n)`. -/
theorem not_spCountMod10Lt_isEquivalent_sub_four {d : ℕ} (hd10 : d < 10)
    (hcop : Nat.Coprime d 10) :
    ¬ ((fun n : ℕ ↦ (spCountMod10Lt d n : ℝ)) ~[atTop]
        (fun n : ℕ ↦ ((hurwitzZetaTwoMod10Sum - 4) / 400) * ((n : ℝ) / Real.log n))) := by
  have hc₂ : (hurwitzZetaTwoMod10Sum - 4) / 400 ≠ 0 := by
    rw [hurwitzZetaTwoMod10Sum_eq]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hne : (hurwitzZetaTwoMod10Sum - 100) / 400 ≠ (hurwitzZetaTwoMod10Sum - 4) / 400 := by
    linarith
  exact not_isEquivalent_const_mul_n_div_log_of_ne hc₂ hne
    (spCountMod10Lt_isEquivalent_hurwitz hd10 hcop)

/-- Direct specialization at `d = 1` refuting the literal `- 4` Hurwitz-zeta asymptotic formula for
square-prime numbers ending in `1`. -/
theorem not_spCountMod10_one_isEquivalent_sub_four :
    ¬ ((fun n : ℕ ↦ (spCountMod10 1 n : ℝ)) ~[atTop]
        (fun n : ℕ ↦
          (((HurwitzZeta.hurwitzZeta (1 / 10 : ℝ) 2).re +
              (HurwitzZeta.hurwitzZeta (9 / 10 : ℝ) 2).re +
              (HurwitzZeta.hurwitzZeta (3 / 10 : ℝ) 2).re +
              (HurwitzZeta.hurwitzZeta (7 / 10 : ℝ) 2).re - 4) / 400) *
            ((n : ℝ) / Real.log n))) := by
  rw [← hurwitzZetaTwoMod10Sum_def]
  exact not_spCountMod10_isEquivalent_sub_four (by decide) (by decide)

/-- Density-overshoot sanity check on the literal `- 4` constant: summing
`(hurwitzZetaTwoMod10Sum - 4) / 400` across the four coprime last digits `{1, 3, 7, 9}` strictly
exceeds the total asymptotic density `π ^ 2 / 6 - 1` of all square-prime numbers combined. -/
theorem four_mul_sub_four_gt_total_density :
    Real.pi ^ 2 / 6 - 1 < 4 * ((hurwitzZetaTwoMod10Sum - 4) / 400) := by
  rw [hurwitzZetaTwoMod10Sum_eq]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  nlinarith

end SquarePrime

end Papers.arxiv_2109_10238
