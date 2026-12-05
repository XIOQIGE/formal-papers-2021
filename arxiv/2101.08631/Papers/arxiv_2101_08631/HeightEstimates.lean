module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Papers.arxiv_2101_08631.GaloisExtension
public import Papers.arxiv_2101_08631.Preliminaries
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic and Algebraic Estimates for the Effective Height Bound

This module proves the quantitative analytic and algebraic estimates used in Section 3.4
(`\label{b-root}`) of `arXiv:2101.08631` under standard Lean axioms, relating the archimedean
coefficient bound of the global polynomial `g` to the effective upper bound on the logarithmic
Weil height of a minimal-height root of `g`.

## Main declarations

* `Papers.«arxiv-2101.08631».inertiaDeg_int_le_finrank`: `f(v | p) ≤ [K : ℚ]` for a finite place
  `v` of a number field `K`.
* `Papers.«arxiv-2101.08631».one_le_deltaK`: `1 ≤ deltaK K` for every number field `K`.
* `Papers.«arxiv-2101.08631».auxPlace_absNorm_rpow_lt`: `N(v₀) ^ (1 / [K : ℚ]) < 2 * C` for an
  auxiliary place `v₀` above a prime `p₀` with `2 ≤ Pmax < p₀ ≤ 2 * Pmax ≤ 2 * C`.
* `Papers.«arxiv-2101.08631».effective_log_height_bound`: combines the leading discriminant /
  auxiliary-place factor and the local geometric-sum, `ε`, and degree-error terms into the
  effective height bound `\label{eqn:thm1}`.

## Source correspondence

* Section 3.4 (`\label{b-root}`, equations `\label{bo-h}`, `\label{eq-mi}`) of `arXiv:2101.08631`.

## Formalization Notes

See `README.md ## Formalization Notes`.
-/

public section

open scoped NumberField ValuativeRel

namespace Papers.arxiv_2101_08631

section HeightBoundEstimates

/-- The residue inertia degree of any height-one prime `v` of `𝓞 K` over `ℤ` is at most
`[K : ℚ]`. -/
theorem inertiaDeg_int_le_finrank {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  let p : Ideal ℤ := Ideal.span {((primeUnder v : ℕ) : ℤ)}
  have hp_prime : p.IsPrime :=
    (Ideal.span_singleton_prime (mod_cast (primeUnder_prime v).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (primeUnder_prime v))
  have hp_ne : p ≠ ⊥ := by simp [p, (primeUnder_prime v).ne_zero]
  have _ : p.IsMaximal := hp_prime.isMaximal hp_ne
  have _ : v.asIdeal.LiesOver p := liesOver_span_primeUnder v
  let _ : Fintype (p.primesOver (𝓞 K)) :=
    Set.Finite.fintype (IsDedekindDomain.primesOver_finite p (𝓞 K))
  let q₀ : p.primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, liesOver_span_primeUnder v⟩
  have he_pos : 0 < v.asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx_pos_of_isDedekindDomain' v.asIdeal hp_ne
  have hle_mul : v.asIdeal.inertiaDeg ℤ ≤ v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ :=
    Nat.le_mul_of_pos_left _ he_pos
  have hle_sum : q₀.1.ramificationIdx ℤ * q₀.1.inertiaDeg ℤ ≤
      ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 K) ↦
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀)
  have hsum_eq : ∑ q : p.primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℤ (𝓞 K) :=
    Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  exact hle_mul.trans (hle_sum.trans (hsum_eq.trans (NumberField.RingOfIntegers.rank K)).le)

/-- For every number field `K`, the small-representative constant satisfies `1 ≤ deltaK K`. -/
theorem one_le_deltaK (K : Type*) [Field K] [NumberField K] : 1 ≤ deltaK K := by
  rw [deltaK_def]
  have hm_ge1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hm_ge1 (by norm_num)
  have h2 : (1 : ℝ) ≤
      (2 : ℝ) ^ ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) / (2 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have h3 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt hdiscr_ge1
  calc (1 : ℝ)
      = 1 * 1 * 1 := by ring
    _ ≤ (Module.finrank ℚ K : ℝ) ^ ((3 : ℝ) / 2) *
          (2 : ℝ) ^ ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) / (2 : ℝ)) *
          Real.sqrt |(NumberField.discr K : ℝ)| := by gcongr

/-- For an auxiliary height-one prime `v₀` above a prime `p₀` satisfying
`2 ≤ Pmax`, `p₀ ≤ 2 * Pmax`, and `Pmax ≤ C`, one has `N(v₀) ^ (1 / [K : ℚ]) < 2 * C`. -/
theorem auxPlace_absNorm_rpow_lt {K : Type*} [Field K] [NumberField K]
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {p₀ Pmax C : ℕ}
    (hp₀ : p₀.Prime) (hPmax2 : 2 ≤ Pmax) (hp₀_le : p₀ ≤ 2 * Pmax)
    (hPC : Pmax ≤ C) (hv₀_prime : primeUnder v₀ = p₀) :
    (Ideal.absNorm v₀.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) < 2 * (C : ℝ) := by
  have hp₀_ne_mul : p₀ ≠ 2 * Pmax := fun h ↦ by
    have h2 : 2 ∣ p₀ := ⟨Pmax, h⟩
    rcases (Nat.dvd_prime hp₀).mp h2 with h21 | h2p <;> omega
  have hp₀_lt_C : p₀ < 2 * C := by omega
  have hnorm_eq : Ideal.absNorm v₀.asIdeal = p₀ ^ v₀.asIdeal.inertiaDeg ℤ := by
    rw [absNorm_eq_primeUnder_pow_inertiaDeg, hv₀_prime]
  have hnorm_real : (Ideal.absNorm v₀.asIdeal : ℝ) ≤ (p₀ : ℝ) ^ Module.finrank ℚ K := by
    exact_mod_cast hnorm_eq ▸ Nat.pow_le_pow_right hp₀.pos (inertiaDeg_int_le_finrank v₀)
  have hm_pos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hrpow_le : (Ideal.absNorm v₀.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ (p₀ : ℝ) := by
    calc (Ideal.absNorm v₀.asIdeal : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
        ≤ ((p₀ : ℝ) ^ Module.finrank ℚ K) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hnorm_real (by positivity)
      _ = (p₀ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p₀),
            mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  exact hrpow_le.trans_lt (by exact_mod_cast hp₀_lt_C)

private theorem log_leading_factor_le {K : Type*} [Field K] [NumberField K]
    {n C D : ℕ} (hn : 0 < n) (hC2 : 2 ≤ C) (hD_real : (6 : ℝ) ≤ (D : ℝ))
    (hKC : Module.finrank ℚ K ≤ C) (hDC : (NumberField.discr K).natAbs ≤ C) :
    Real.log (deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)) / (D : ℝ) ≤
      2 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hC_real : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC2
  have hdelta_le : deltaK K ≤ (C : ℝ) ^ 2 * (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) := by
    rw [deltaK_def]
    have hpow1 : (Module.finrank ℚ K : ℝ) ^ ((3 : ℝ) / 2) ≤ (C : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hKC) (by norm_num)
    have hexp_real : ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) : ℝ) / 2 ≤
        ((C * (C - 1) : ℕ) : ℝ) / 2 := by
      have : Module.finrank ℚ K * (Module.finrank ℚ K - 1) ≤ C * (C - 1) :=
        Nat.mul_le_mul hKC (Nat.sub_le_sub_right hKC 1)
      gcongr
    have hpow2 : (2 : ℝ) ^ ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) / (2 : ℝ)) ≤
        (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_real
    have hdiscr_le : |(NumberField.discr K : ℝ)| ≤ (C : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hDC
    have hsqrt_discr : Real.sqrt |(NumberField.discr K : ℝ)| ≤ (C : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (abs_nonneg _) hdiscr_le (by norm_num)
    have hC_sq : (C : ℝ) ^ ((3 : ℝ) / 2) * (C : ℝ) ^ ((1 : ℝ) / 2) = (C : ℝ) ^ 2 := by
      rw [← Real.rpow_add hC_pos]
      norm_num
    calc (Module.finrank ℚ K : ℝ) ^ ((3 : ℝ) / 2) *
          (2 : ℝ) ^ ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) / (2 : ℝ)) *
          Real.sqrt |(NumberField.discr K : ℝ)|
        ≤ (C : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) *
            (C : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
      _ = ((C : ℝ) ^ ((3 : ℝ) / 2) * (C : ℝ) ^ ((1 : ℝ) / 2)) *
            (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) := by ring
      _ = (C : ℝ) ^ 2 * (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) := by rw [hC_sq]
  have hsqrt_D : Real.sqrt ((D : ℝ) + 1) ≤ (D : ℝ) := by
    calc Real.sqrt ((D : ℝ) + 1)
        ≤ Real.sqrt ((D : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (D : ℝ) := Real.sqrt_sq hD_pos.le
  have hprod_pos : 0 < deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1) := by
    have := deltaK_pos K
    positivity
  have hprod_le : deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1) ≤
      2 * (C : ℝ) ^ 3 * (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) * (D : ℝ) := by
    calc deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)
        ≤ ((C : ℝ) ^ 2 * (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ))) *
            (2 * (C : ℝ)) * (D : ℝ) := by gcongr
      _ = 2 * (C : ℝ) ^ 3 * (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) * (D : ℝ) := by ring
  have hlog_le : Real.log (deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)) ≤
      Real.log 2 + 3 * Real.log (C : ℝ) +
        ((C * (C - 1) : ℕ) : ℝ) / 2 * Real.log 2 + Real.log (D : ℝ) := by
    have h1 := Real.log_le_log hprod_pos hprod_le
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((C * (C - 1) : ℕ) / (2 : ℝ)) := by positivity
    rw [Real.log_mul (by positivity) hD_pos.ne',
      Real.log_mul (by positivity) h2pos.ne',
      Real.log_mul (by norm_num) (pow_ne_zero 3 hC_pos.ne'),
      Real.log_pow, Real.log_rpow (by norm_num)] at h1
    linarith
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogC_lt : Real.log (C : ℝ) < (C : ℝ) := by linarith [Real.log_le_sub_one_of_pos hC_pos]
  have h1_lt_logD : 1 < Real.log (D : ℝ) := by
    have hexp_lt : Real.exp 1 < (D : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ)
        = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (D : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hpoly : 1 + 3 * (C : ℝ) + ((C * (C - 1) : ℕ) : ℝ) / 2 ≤ (C : ℝ) ^ 3 := by
    have hC1 : 1 ≤ C := by omega
    have hcast : ((C * (C - 1) : ℕ) : ℝ) = (C : ℝ) * ((C : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hC1, Nat.cast_one]
    rw [hcast]
    have hnonneg : 0 ≤ ((C : ℝ) - 2) * (2 * (C : ℝ) ^ 2 + 3 * (C : ℝ) + 1) := by positivity
    linarith
  have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by linarith
  have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := by linarith
  have hlog_num_le : Real.log (deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)) ≤
      2 * (C : ℝ) ^ 3 * Real.log (D : ℝ) := by
    have hmul_log2 : ((C * (C - 1) : ℕ) : ℝ) / 2 * Real.log 2 ≤
        ((C * (C - 1) : ℕ) : ℝ) / 2 * 1 := by gcongr
    have hC3_mul : (C : ℝ) ^ 3 * 1 ≤ (C : ℝ) ^ 3 * Real.log (D : ℝ) := by gcongr
    have hlogD_le : Real.log (D : ℝ) ≤ (C : ℝ) ^ 3 * Real.log (D : ℝ) := by
      calc Real.log (D : ℝ)
          = 1 * Real.log (D : ℝ) := (one_mul _).symm
        _ ≤ (C : ℝ) ^ 3 * Real.log (D : ℝ) := mul_le_mul_of_nonneg_right (one_le_pow₀ hC_ge1)
            hlogD_nonneg
    linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC_pow_le : (C : ℝ) ^ 3 ≤ (C : ℝ) ^ (2 * n + 2) :=
    pow_le_pow_right₀ hC_ge1 (by omega)
  have hcoeff_le : 2 * (C : ℝ) ^ 3 ≤ 2 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) := by
    calc 2 * (C : ℝ) ^ 3
        = 2 * 1 * (C : ℝ) ^ 3 := by ring
      _ ≤ 2 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) := by gcongr
  calc Real.log (deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)) / (D : ℝ)
      ≤ (2 * (C : ℝ) ^ 3 * Real.log (D : ℝ)) / (D : ℝ) :=
        div_le_div_of_nonneg_right hlog_num_le hD_pos.le
    _ = 2 * (C : ℝ) ^ 3 * (Real.log (D : ℝ) / (D : ℝ)) := by ring
    _ ≤ 2 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by gcongr

private theorem geom_sum_rpow_term_le {q f e M_K r k : ℕ} {ε_eff : ℝ}
    (hq2 : 2 ≤ q) (hf1 : 1 ≤ f) (he1 : 1 ≤ e) (hMK1 : 1 ≤ M_K) (hr_pos : 0 < r)
    (hqfk : ((q ^ (f * k) : ℕ) : ℝ) ≤ (1 + ε_eff) * (r : ℝ)) :
    ((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) / ((e : ℝ) * (r : ℝ)) *
        (Real.log (q : ℝ) / (M_K : ℝ)) ≤
      (1 / ((e : ℝ) * ((q : ℝ) ^ f - 1))) * (Real.log (q : ℝ) / (M_K : ℝ)) +
        (ε_eff / ((e : ℝ) * ((q : ℝ) ^ f - 1))) * (Real.log (q : ℝ) / (M_K : ℝ)) := by
  let Q : ℝ := (q : ℝ) ^ f
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hQ_ge2 : (2 : ℝ) ≤ Q :=
    (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans
      ((pow_le_pow_left₀ (by norm_num) hq_real 1).trans (pow_le_pow_right₀ (by linarith) hf1))
  have hQ1_pos : 0 < Q - 1 := by linarith
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hMK_pos : (0 : ℝ) < (M_K : ℝ) := by exact_mod_cast hMK1
  have hsum_eq : ((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) =
      ∑ l ∈ Finset.range k, Q ^ l := by
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ pow_mul (q : ℝ) f l
  have hQk_eq : Q ^ k = ((q ^ (f * k) : ℕ) : ℝ) := by
    dsimp [Q]
    push_cast
    rw [← pow_mul]
  have hmul_le : ((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) * (Q - 1) ≤
      (1 + ε_eff) * (r : ℝ) := by
    rw [hsum_eq, geom_sum_mul Q k, hQk_eq]
    linarith
  have hden_pos : 0 < (e : ℝ) * (Q - 1) * (r : ℝ) := by positivity
  have hdiv_le : ((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) / ((e : ℝ) * (r : ℝ)) ≤
      1 / ((e : ℝ) * (Q - 1)) + ε_eff / ((e : ℝ) * (Q - 1)) := by
    have h1 : ((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) / ((e : ℝ) * (r : ℝ)) =
        (((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) * (Q - 1)) /
          ((e : ℝ) * (Q - 1) * (r : ℝ)) := by
      field_simp [he_pos.ne', hr_real_pos.ne', hQ1_pos.ne']
    have h2 : (((1 + ε_eff) * (r : ℝ))) / ((e : ℝ) * (Q - 1) * (r : ℝ)) =
        1 / ((e : ℝ) * (Q - 1)) + ε_eff / ((e : ℝ) * (Q - 1)) := by
      field_simp [he_pos.ne', hr_real_pos.ne', hQ1_pos.ne']
    rw [h1, ← h2]
    exact div_le_div_of_nonneg_right hmul_le hden_pos.le
  have hlog_nonneg : 0 ≤ Real.log (q : ℝ) / (M_K : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) hMK_pos.le
  calc ((∑ l ∈ Finset.range k, q ^ (f * l) : ℕ) : ℝ) / ((e : ℝ) * (r : ℝ)) *
        (Real.log (q : ℝ) / (M_K : ℝ))
      ≤ (1 / ((e : ℝ) * (Q - 1)) + ε_eff / ((e : ℝ) * (Q - 1))) *
          (Real.log (q : ℝ) / (M_K : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv_le hlog_nonneg
    _ = (1 / ((e : ℝ) * ((q : ℝ) ^ f - 1))) * (Real.log (q : ℝ) / (M_K : ℝ)) +
          (ε_eff / ((e : ℝ) * ((q : ℝ) ^ f - 1))) * (Real.log (q : ℝ) / (M_K : ℝ)) := by
        ring

private theorem eps_term_le {q f e M_K : ℕ} {ε : ℝ}
    (hq2 : 2 ≤ q) (hf1 : 1 ≤ f) (he1 : 1 ≤ e) (hMK1 : 1 ≤ M_K) (hε : 0 ≤ ε) :
    (ε / ((e : ℝ) * ((q : ℝ) ^ f - 1))) * (Real.log (q : ℝ) / (M_K : ℝ)) ≤ ε := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_le : Real.log (q : ℝ) ≤ (q : ℝ) - 1 := Real.log_le_sub_one_of_pos hq_pos
  have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ f :=
    (pow_one (q : ℝ)).symm.le.trans (pow_le_pow_right₀ (by linarith) hf1)
  have hQ1_pos : 0 < (q : ℝ) ^ f - 1 := by linarith
  have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
  have hMK_ge1 : (1 : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast hMK1
  have hden_ge : (q : ℝ) ^ f - 1 ≤ (e : ℝ) * ((q : ℝ) ^ f - 1) * (M_K : ℝ) := by
    calc (q : ℝ) ^ f - 1
        = 1 * ((q : ℝ) ^ f - 1) * 1 := by ring
      _ ≤ (e : ℝ) * ((q : ℝ) ^ f - 1) * (M_K : ℝ) := by gcongr
  have hlog_le_den : Real.log (q : ℝ) ≤ (e : ℝ) * ((q : ℝ) ^ f - 1) * (M_K : ℝ) := by linarith
  have hden_pos : 0 < (e : ℝ) * ((q : ℝ) ^ f - 1) * (M_K : ℝ) := by positivity
  have hratio_le : Real.log (q : ℝ) / ((e : ℝ) * ((q : ℝ) ^ f - 1) * (M_K : ℝ)) ≤ 1 :=
    (div_le_one hden_pos).mpr hlog_le_den
  have heq : (ε / ((e : ℝ) * ((q : ℝ) ^ f - 1))) * (Real.log (q : ℝ) / (M_K : ℝ)) =
      ε * (Real.log (q : ℝ) / ((e : ℝ) * ((q : ℝ) ^ f - 1) * (M_K : ℝ))) := by
    field_simp
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hratio_le hε).trans_eq (mul_one ε)

private theorem degree_error_terms_le {q f e M_K d r k C n : ℕ}
    (hq2 : 2 ≤ q) (hf1 : 1 ≤ f) (he1 : 1 ≤ e) (hMK1 : 1 ≤ M_K)
    (hd_pos : 0 < d) (hr_pos : 0 < r) (hD_real : (6 : ℝ) ≤ ((d * r : ℕ) : ℝ))
    (hdC : d ≤ C ^ n) (hqfC : q ^ f ≤ C) (hqfk : ((q ^ (f * k) : ℕ) : ℝ) ≤ 2 * (r : ℝ)) :
    ((k : ℝ) / ((e : ℝ) * (r : ℝ))) * (Real.log (q : ℝ) / (M_K : ℝ)) +
        ((2 * ((4 * C ^ (n + 1) : ℕ) : ℝ)) / ((e : ℝ) * (r : ℝ))) *
          (Real.log (q : ℝ) / (M_K : ℝ)) ≤
      11 * (C : ℝ) ^ (2 * n + 2) * (Real.log ((d * r : ℕ) : ℝ) / ((d * r : ℕ) : ℝ)) := by
  let D : ℕ := d * r
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
  have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf1
  have hMK_ge1 : (1 : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast hMK1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_eq : (D : ℝ) = (d : ℝ) * (r : ℝ) := by push_cast [D]; ring
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by
    have h2qf : 2 ≤ q ^ f :=
      (by norm_num : 2 ≤ 2 ^ 1).trans
        ((Nat.pow_le_pow_left hq2 1).trans (Nat.pow_le_pow_right (by omega) hf1))
    exact_mod_cast h2qf.trans hqfC
  have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by linarith
  have hqfk_pos : (0 : ℝ) < ((q ^ (f * k) : ℕ) : ℝ) := by positivity
  have hqfk_le_D2 : ((q ^ (f * k) : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 := by
    have hr_le_dr : (r : ℝ) ≤ (d : ℝ) * (r : ℝ) := le_mul_of_one_le_left hr_pos_real.le hd_ge1
    calc ((q ^ (f * k) : ℕ) : ℝ)
        ≤ 2 * (r : ℝ) := hqfk
      _ ≤ (D : ℝ) * ((d : ℝ) * (r : ℝ)) := by gcongr; linarith
      _ = (D : ℝ) ^ 2 := by rw [← hD_eq, sq]
  have hlog_qfk : ((f * k : ℕ) : ℝ) * Real.log (q : ℝ) ≤ 2 * Real.log (D : ℝ) := by
    have h1 := Real.log_le_log hqfk_pos hqfk_le_D2
    rwa [Nat.cast_pow, Real.log_pow, Real.log_pow] at h1
  have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by linarith)
  have hdC_real : (d : ℝ) ≤ (C : ℝ) ^ n := by exact_mod_cast hdC
  have hterm1_id : ((k : ℝ) / ((e : ℝ) * (r : ℝ))) * (Real.log (q : ℝ) / (M_K : ℝ)) =
      (((f * k : ℕ) : ℝ) * Real.log (q : ℝ)) /
        ((e : ℝ) * (f : ℝ) * (M_K : ℝ) * (r : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp [hf_pos.ne']
  have hden1_ge : (r : ℝ) ≤ (e : ℝ) * (f : ℝ) * (M_K : ℝ) * (r : ℝ) := by
    calc (r : ℝ)
        = 1 * 1 * 1 * (r : ℝ) := by ring
      _ ≤ (e : ℝ) * (f : ℝ) * (M_K : ℝ) * (r : ℝ) := by gcongr
  have hterm1_le : ((k : ℝ) / ((e : ℝ) * (r : ℝ))) * (Real.log (q : ℝ) / (M_K : ℝ)) ≤
      3 * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by
    rw [hterm1_id]
    have h1 : (((f * k : ℕ) : ℝ) * Real.log (q : ℝ)) /
          ((e : ℝ) * (f : ℝ) * (M_K : ℝ) * (r : ℝ)) ≤
        (2 * Real.log (D : ℝ)) / (r : ℝ) :=
      div_le_div₀ (by positivity) hlog_qfk hr_pos_real hden1_ge
    have h2 : (2 * Real.log (D : ℝ)) / (r : ℝ) =
        2 * (d : ℝ) * (Real.log (D : ℝ) / (D : ℝ)) := by
      rw [hD_eq]
      field_simp [hd_pos_real.ne', hr_pos_real.ne']
    have hCn_le : (C : ℝ) ^ n ≤ (C : ℝ) ^ (2 * n + 2) :=
      pow_le_pow_right₀ hC_ge1 (by omega)
    have hcoeff : 2 * (d : ℝ) ≤ 3 * (C : ℝ) ^ (2 * n + 2) := by
      calc 2 * (d : ℝ)
          ≤ 2 * (C : ℝ) ^ n := by gcongr
        _ ≤ 2 * (C : ℝ) ^ (2 * n + 2) := by gcongr
        _ ≤ 3 * (C : ℝ) ^ (2 * n + 2) := by gcongr; norm_num
    have h3 : 2 * (d : ℝ) * (Real.log (D : ℝ) / (D : ℝ)) ≤
        3 * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (div_nonneg hlogD_nonneg hD_pos.le)
    exact h1.trans (h2 ▸ h3)
  have hlogq_le_C : Real.log (q : ℝ) ≤ (C : ℝ) := by
    have h1 : Real.log (q : ℝ) ≤ (q : ℝ) := by linarith [Real.log_le_sub_one_of_pos hq_pos]
    have h2 : (q : ℝ) ≤ (q : ℝ) ^ f :=
      (pow_one (q : ℝ)).symm.le.trans (pow_le_pow_right₀ (by linarith) hf1)
    have h3 : (q : ℝ) ^ f ≤ (C : ℝ) := by exact_mod_cast hqfC
    linarith
  have hlogq_div_le : Real.log (q : ℝ) / (M_K : ℝ) ≤ (C : ℝ) := by
    calc Real.log (q : ℝ) / (M_K : ℝ)
        ≤ (C : ℝ) / 1 := div_le_div₀ (by linarith) hlogq_le_C zero_lt_one hMK_ge1
      _ = (C : ℝ) := div_one _
  have hlogq_div_nonneg : 0 ≤ Real.log (q : ℝ) / (M_K : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have h1_le_logD : 1 ≤ Real.log (D : ℝ) := by
    have hexp_lt : Real.exp 1 < (D : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlt : (1 : ℝ) < Real.log (D : ℝ) :=
      (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) hexp_lt
    exact hlt.le
  have hterm2_le :
      ((2 * ((4 * C ^ (n + 1) : ℕ) : ℝ)) / ((e : ℝ) * (r : ℝ))) *
        (Real.log (q : ℝ) / (M_K : ℝ)) ≤
      8 * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by
    have hnum_eq : 2 * ((4 * C ^ (n + 1) : ℕ) : ℝ) = 8 * (C : ℝ) ^ (n + 1) := by
      push_cast
      ring
    rw [hnum_eq]
    have hden2 : (r : ℝ) ≤ (e : ℝ) * (r : ℝ) :=
      (one_mul (r : ℝ)).symm.le.trans (mul_le_mul_of_nonneg_right he_ge1 hr_pos_real.le)
    have h1 : (8 * (C : ℝ) ^ (n + 1)) / ((e : ℝ) * (r : ℝ)) ≤
        (8 * (C : ℝ) ^ (n + 1)) / (r : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hr_pos_real hden2
    have h2 : ((8 * (C : ℝ) ^ (n + 1)) / ((e : ℝ) * (r : ℝ))) * (Real.log (q : ℝ) / (M_K : ℝ)) ≤
        ((8 * (C : ℝ) ^ (n + 1)) / (r : ℝ)) * (C : ℝ) :=
      mul_le_mul h1 hlogq_div_le hlogq_div_nonneg (by positivity)
    have h3 : ((8 * (C : ℝ) ^ (n + 1)) / (r : ℝ)) * (C : ℝ) =
        8 * (C : ℝ) ^ (n + 2) * (d : ℝ) * (1 / (D : ℝ)) := by
      rw [hD_eq]
      field_simp [hd_pos_real.ne', hr_pos_real.ne']
      ring
    have h4 : 8 * (C : ℝ) ^ (n + 2) * (d : ℝ) * (1 / (D : ℝ)) ≤
        8 * (C : ℝ) ^ (n + 2) * (C : ℝ) ^ n * (Real.log (D : ℝ) / (D : ℝ)) := by
      gcongr
    have h5 : 8 * (C : ℝ) ^ (n + 2) * (C : ℝ) ^ n * (Real.log (D : ℝ) / (D : ℝ)) =
        8 * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by
      rw [mul_assoc (8 : ℝ), ← pow_add, show n + 2 + n = 2 * n + 2 by omega]
    exact h2.trans (h3 ▸ (h4.trans_eq h5))
  linarith

private theorem absNorm_place_ge_two_est {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  rw [← v.natCard_residueField_adicCompletion_eq_absNorm (K := K)]
  exact Finite.one_lt_card

/-- **Effective logarithmic height bound**: bounds `log (B_strict * √(d * r + 1)) / (d * r)` by the
asymptotic local-splitting sum plus `13 * n * C ^ (2 * n + 2) * log (d * r) / (d * r)` plus
`(if n = 1 then 0 else n * ε)`. -/
theorem effective_log_height_bound {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n)
    (v : Fin n → IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ((v i).adicCompletion K) (E i)]
    [∀ i, ValuativeExtension ((v i).adicCompletion K) (E i)]
    {d r C : ℕ} (hd_pos : 0 < d) (hr_pos : 0 < r) (hC2 : 2 ≤ C)
    (hKC : Module.finrank ℚ K ≤ C) (hDC : (NumberField.discr K).natAbs ≤ C)
    (hdC : d ≤ C ^ n)
    (he_dvd : ∀ i, TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) ∣ d)
    (hqfC : ∀ i, Ideal.absNorm (v i).asIdeal ^
      TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) ≤ C)
    (k : Fin n → ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hqfk : ∀ i, ((Ideal.absNorm (v i).asIdeal ^
      (TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) * k i) : ℕ) : ℝ) ≤
      (1 + (if n = 1 then 0 else ε)) * (r : ℝ))
    (hD6 : (6 : ℝ) ≤ ((d * r : ℕ) : ℝ)) :
    let c : ℕ := 4 * C ^ (n + 1)
    let m : Fin n → ℕ := fun i ↦
      (d / TauCeti.ramificationIndex ((v i).adicCompletion K) (E i)) *
        (∑ l ∈ Finset.range (k i), Ideal.absNorm (v i).asIdeal ^
          (TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) * l) + k i + 2 * c)
    let B_strict : ℝ := deltaK K * (2 * (C : ℝ)) *
      ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^
        ((1 : ℝ) / Module.finrank ℚ K)
    Real.log (B_strict * Real.sqrt (((d * r : ℕ) : ℝ) + 1)) / ((d * r : ℕ) : ℝ) ≤
      (∑ i : Fin n,
        (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (Module.finrank ℚ K : ℝ)) *
          (Real.log (primeUnder (v i)) /
            ((TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) : ℝ) *
              ((Ideal.absNorm (v i).asIdeal : ℝ) ^
                TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) - 1)))) +
      13 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) *
        (Real.log ((d * r : ℕ) : ℝ) / ((d * r : ℕ) : ℝ)) +
      (if n = 1 then 0 else (n : ℝ) * ε) := by
  intro c m B_strict
  let D : ℕ := d * r
  let M_K : ℕ := Module.finrank ℚ K
  have hMK1 : 1 ≤ M_K := Module.finrank_pos
  have hMK_pos : (0 : ℝ) < (M_K : ℝ) := by exact_mod_cast hMK1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hr_pos
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hq2 : ∀ i, 2 ≤ Ideal.absNorm (v i).asIdeal := fun i ↦ absNorm_place_ge_two_est (v i)
  have hqi_pos : ∀ i : Fin n, (0 : ℝ) < (Ideal.absNorm (v i).asIdeal : ℝ) := fun i ↦
    by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (hq2 i)
  have hprod_pos : (0 : ℝ) <
      ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (pow_pos (hqi_pos i) _) _
  have hlog_prod_eq :
      Real.log (∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^
        ((1 : ℝ) / M_K)) =
      ∑ i : Fin n, ((m i : ℝ) / (M_K : ℝ)) * Real.log (Ideal.absNorm (v i).asIdeal : ℝ) := by
    rw [Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos (pow_pos (hqi_pos i) _) _).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hqi_pos i).le, Real.log_rpow (hqi_pos i)]
    ring
  have hsplit_log :
      Real.log (B_strict * Real.sqrt ((D : ℝ) + 1)) / (D : ℝ) =
      Real.log (deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)) / (D : ℝ) +
        ∑ i : Fin n, ((m i : ℝ) / (D : ℝ)) *
          (Real.log (Ideal.absNorm (v i).asIdeal : ℝ) / (M_K : ℝ)) := by
    have hdelta_pos := deltaK_pos K
    have hsqrt_pos : 0 < Real.sqrt ((D : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hB_eq : B_strict * Real.sqrt ((D : ℝ) + 1) =
        (deltaK K * (2 * (C : ℝ)) * Real.sqrt ((D : ℝ) + 1)) *
          ∏ i : Fin n, ((Ideal.absNorm (v i).asIdeal : ℝ) ^ (m i)) ^ ((1 : ℝ) / M_K) := by
      dsimp [B_strict]
      ring
    rw [hB_eq, Real.log_mul (by positivity) hprod_pos.ne', hlog_prod_eq, add_div, Finset.sum_div]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  have hlead := log_leading_factor_le hn hC2 hD6 hKC hDC
  let ε_eff : ℝ := if n = 1 then 0 else ε
  have hterm_le : ∀ i : Fin n,
      ((m i : ℝ) / (D : ℝ)) * (Real.log (Ideal.absNorm (v i).asIdeal : ℝ) / (M_K : ℝ)) ≤
      (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (M_K : ℝ)) *
        (Real.log (primeUnder (v i)) /
          ((TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) : ℝ) *
            ((Ideal.absNorm (v i).asIdeal : ℝ) ^
              TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) - 1))) +
      (if n = 1 then 0 else ε) +
      11 * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by
    intro i
    let e_i := TauCeti.ramificationIndex ((v i).adicCompletion K) (E i)
    let f_i := TauCeti.inertiaDegree ((v i).adicCompletion K) (E i)
    let q_i := Ideal.absNorm (v i).asIdeal
    have he1 : 1 ≤ e_i := TauCeti.ramificationIndex_pos
    have hf1 : 1 ≤ f_i := TauCeti.inertiaDegree_pos
    have hqi2 : 2 ≤ q_i := hq2 i
    have he_pos_real : (0 : ℝ) < (e_i : ℝ) := by exact_mod_cast he1
    have hD_eq : (D : ℝ) = (d : ℝ) * (r : ℝ) := by push_cast [D]; ring
    have hdiv_cancel : ((d / e_i : ℕ) : ℝ) = (d : ℝ) / (e_i : ℝ) := by
      have hmulR : ((d / e_i : ℕ) : ℝ) * (e_i : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel (he_dvd i)
      exact eq_div_of_mul_eq he_pos_real.ne' hmulR
    have hm_split : ((m i : ℝ) / (D : ℝ)) * (Real.log (q_i : ℝ) / (M_K : ℝ)) =
        ((∑ l ∈ Finset.range (k i), q_i ^ (f_i * l) : ℕ) : ℝ) / ((e_i : ℝ) * (r : ℝ)) *
          (Real.log (q_i : ℝ) / (M_K : ℝ)) +
        (((k i : ℝ) / ((e_i : ℝ) * (r : ℝ))) * (Real.log (q_i : ℝ) / (M_K : ℝ)) +
          ((2 * (c : ℝ)) / ((e_i : ℝ) * (r : ℝ))) * (Real.log (q_i : ℝ) / (M_K : ℝ))) := by
      have hm_real : (m i : ℝ) = ((d / e_i : ℕ) : ℝ) *
          (((∑ l ∈ Finset.range (k i), q_i ^ (f_i * l) : ℕ) : ℝ) + (k i : ℝ) + 2 * (c : ℝ)) := by
        dsimp [m, e_i, f_i, q_i]
        push_cast
        ring
      rw [hm_real, hdiv_cancel, hD_eq]
      field_simp [hd_pos_real.ne', hr_pos_real.ne', he_pos_real.ne']
      ring
    have hgeom := geom_sum_rpow_term_le hqi2 hf1 he1 hMK1 hr_pos (hqfk i)
    have hq_norm : (q_i : ℝ) = (primeUnder (v i) : ℝ) ^ (v i).asIdeal.inertiaDeg ℤ := by
      exact_mod_cast absNorm_eq_primeUnder_pow_inertiaDeg (v i)
    have hlog_q : Real.log (q_i : ℝ) =
        ((v i).asIdeal.inertiaDeg ℤ : ℝ) * Real.log (primeUnder (v i)) := by
      rw [hq_norm, Real.log_pow]
    have hmain_eq : (1 / ((e_i : ℝ) * ((q_i : ℝ) ^ f_i - 1))) *
          (Real.log (q_i : ℝ) / (M_K : ℝ)) =
        (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (M_K : ℝ)) *
          (Real.log (primeUnder (v i)) / ((e_i : ℝ) * ((q_i : ℝ) ^ f_i - 1))) := by
      rw [hlog_q]
      ring
    have heps_bound : (ε_eff / ((e_i : ℝ) * ((q_i : ℝ) ^ f_i - 1))) *
          (Real.log (q_i : ℝ) / (M_K : ℝ)) ≤
        if n = 1 then 0 else ε := by
      by_cases hn1 : n = 1
      · simp [ε_eff, hn1]
      · simp only [ε_eff, hn1, ↓reduceIte]
        exact eps_term_le hqi2 hf1 he1 hMK1 hε0.le
    have hε_eff_le : ε_eff ≤ 1 := by
      dsimp [ε_eff]
      split_ifs <;> linarith
    have hqfk_two : ((q_i ^ (f_i * k i) : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      calc ((q_i ^ (f_i * k i) : ℕ) : ℝ)
          ≤ (1 + ε_eff) * (r : ℝ) := hqfk i
        _ ≤ 2 * (r : ℝ) := by gcongr; linarith
    have hdeg_err := degree_error_terms_le hqi2 hf1 he1 hMK1 hd_pos hr_pos hD6 hdC
      (hqfC i) hqfk_two
    linarith
  have hsum_bound :
      (∑ i : Fin n, ((m i : ℝ) / (D : ℝ)) *
        (Real.log (Ideal.absNorm (v i).asIdeal : ℝ) / (M_K : ℝ))) ≤
      (∑ i : Fin n,
        (((v i).asIdeal.inertiaDeg ℤ : ℝ) / (M_K : ℝ)) *
          (Real.log (primeUnder (v i)) /
            ((TauCeti.ramificationIndex ((v i).adicCompletion K) (E i) : ℝ) *
              ((Ideal.absNorm (v i).asIdeal : ℝ) ^
                TauCeti.inertiaDegree ((v i).adicCompletion K) (E i) - 1)))) +
      (if n = 1 then 0 else (n : ℝ) * ε) +
      11 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by
    have hsum1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm_le i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum1
    have heps_sum : (n : ℝ) * (if n = 1 then (0 : ℝ) else ε) =
        if n = 1 then 0 else (n : ℝ) * ε := by
      split_ifs <;> ring
    have hdeg_sum : (n : ℝ) * (11 * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ))) =
        11 * (n : ℝ) * (C : ℝ) ^ (2 * n + 2) * (Real.log (D : ℝ) / (D : ℝ)) := by ring
    rw [heps_sum, hdeg_sum] at hsum1
    exact hsum1
  rw [hsplit_log]
  linarith

end HeightBoundEstimates

end Papers.arxiv_2101_08631
