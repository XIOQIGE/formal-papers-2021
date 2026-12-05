module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPGridMean

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poissonized Mean Convergence and `tspBeta` for 2D Euclidean TSP

This module defines the Beardwood–Halton–Hammersley constant `tspBeta` as the limit of the
Poissonized expected TSP tour length `poissonTspMean t / √t`, and de-Poissonizes to establish
`tspMean n / √n → tspBeta` as `n → ∞`.

## Main definitions

- `poissonTspMean`: Poissonized expected TSP cost at rate `t : ℝ≥0`.
- `tspBeta`: the 2D Euclidean TSP Beardwood–Halton–Hammersley constant.

## Main results

- `tendsto_poissonTspMean_div_sqrt`: `poissonTspMean t / √t → tspBeta` as `t → ∞`.
- `tendsto_tspMean_div_sqrt`: `tspMean n / √n → tspBeta` as `n → ∞`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat

public section

namespace Papers.arxiv_2109_06958

section PoissonizationAndBeta

/-- Poissonized expected TSP tour length at rate `t : ℝ≥0`. -/
noncomputable def poissonTspMean (t : ℝ≥0) : ℝ :=
  ∫ n : ℕ, tspMean n ∂poissonMeasure t

private theorem integrable_tspMean_poisson (t : ℝ≥0) : Integrable tspMean (poissonMeasure t) := by
  have h1 : Integrable (fun n : ℕ ↦ 3 * (n : ℝ) + 6) (poissonMeasure t) :=
    ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure t (p := 1) zero_le_one).congr
      (Filter.Eventually.of_forall fun n ↦ by simp)).const_mul 3 |>.add (integrable_const 6)
  refine h1.mono' (Measurable.of_discrete (f := tspMean)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (tspMean_nonneg n)]
  have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    have : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    rwa [Real.sqrt_sq (by positivity)] at this
  have hle := tspMean_le n
  -- Use `√n ≤ n` for `n ≥ 1`, and `tspMean 0 = 0 ≤ 6`.
  cases n with
  | zero =>
    have h0 : tspMean 0 = 0 := by rw [tspMean_eq]; simp [tspCostFin_eq]
    rw [h0]; norm_num
  | succ k =>
    have h1n : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsq' : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith

/-- `poissonTspMean t` is nonnegative. -/
theorem poissonTspMean_nonneg (t : ℝ≥0) : 0 ≤ poissonTspMean t :=
  integral_nonneg tspMean_nonneg

/-- Upper bound `poissonTspMean t ≤ 3 * √t + 6`. -/
theorem poissonTspMean_le (t : ℝ≥0) : poissonTspMean t ≤ 3 * Real.sqrt (t : ℝ) + 6 := by
  have hsq : ∫ n : ℕ, Real.sqrt (n : ℝ) ∂poissonMeasure t ≤ Real.sqrt (t : ℝ) := by
    have hmean : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure t = (t : ℝ) :=
      TauCeti.Probability.integral_natCast_poissonMeasure t
    have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure t) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure t (p := 1) zero_le_one
    have hint_sq : Integrable (fun n : ℕ ↦ Real.sqrt (n : ℝ)) (poissonMeasure t) := by
      refine (hint_n.add (integrable_const 1)).mono'
        (Measurable.of_discrete.aestronglyMeasurable) (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      rwa [Real.sqrt_sq (by positivity)] at this
    by_cases ht : (t : ℝ) = 0
    · have ht0 : t = 0 := NNReal.eq ht
      subst ht0
      rw [TauCeti.Probability.poissonMeasure_zero]; simp
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2 (Ne.symm ht)
      have ha : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
      have ham : ∀ n : ℕ, Real.sqrt (n : ℝ) ≤ (n : ℝ) / (2 * Real.sqrt (t : ℝ)) +
          Real.sqrt (t : ℝ) / 2 := fun n ↦ by
        have h1 : 0 ≤ (Real.sqrt (n : ℝ) - Real.sqrt (t : ℝ)) ^ 2 := sq_nonneg _
        have h2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have h3 : (Real.sqrt (t : ℝ)) ^ 2 = (t : ℝ) := Real.sq_sqrt t.2
        have h4 : 2 * Real.sqrt (t : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) + (t : ℝ) := by nlinarith
        have h5 : (n : ℝ) / (2 * Real.sqrt (t : ℝ)) + Real.sqrt (t : ℝ) / 2 =
            ((n : ℝ) + (t : ℝ)) / (2 * Real.sqrt (t : ℝ)) := by
          field_simp [ha.ne']; nlinarith
        rw [h5, le_div_iff₀ (by positivity)]
        linarith
      calc ∫ n : ℕ, Real.sqrt (n : ℝ) ∂poissonMeasure t
          ≤ ∫ n : ℕ, ((n : ℝ) / (2 * Real.sqrt (t : ℝ)) + Real.sqrt (t : ℝ) / 2)
              ∂poissonMeasure t :=
            integral_mono hint_sq ((hint_n.div_const _).add (integrable_const _)) ham
        _ = (t : ℝ) / (2 * Real.sqrt (t : ℝ)) + Real.sqrt (t : ℝ) / 2 := by
            rw [integral_add (hint_n.div_const _) (integrable_const _), integral_div, hmean,
              integral_const, probReal_univ, one_smul]
        _ = Real.sqrt (t : ℝ) := by
            have hhalf : (t : ℝ) / (2 * Real.sqrt (t : ℝ)) = Real.sqrt (t : ℝ) / 2 := by
              rw [div_eq_div_iff (by positivity) (by norm_num)]
              calc (t : ℝ) * 2 = (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) * 2 := by
                    rw [Real.mul_self_sqrt (NNReal.coe_nonneg t)]
                _ = Real.sqrt (t : ℝ) * (2 * Real.sqrt (t : ℝ)) := by ring
            linarith
  have hint_sq : Integrable (fun n : ℕ ↦ 3 * Real.sqrt (n : ℝ) + 6) (poissonMeasure t) := by
    have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure t) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure t (p := 1) zero_le_one
    have hdom : Integrable (fun n : ℕ ↦ 3 * (n : ℝ) + 9) (poissonMeasure t) :=
      (hint_n.const_mul 3).add (integrable_const 9)
    refine hdom.mono'
      (Measurable.of_discrete.aestronglyMeasurable) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
      have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      rwa [Real.sqrt_sq (by positivity)] at h1
    linarith
  unfold poissonTspMean
  calc ∫ n : ℕ, tspMean n ∂poissonMeasure t
      ≤ ∫ n : ℕ, (3 * Real.sqrt (n : ℝ) + 6) ∂poissonMeasure t :=
        integral_mono (integrable_tspMean_poisson t) hint_sq tspMean_le
    _ = 3 * (∫ n : ℕ, Real.sqrt (n : ℝ) ∂poissonMeasure t) + 6 := by
        have hint_r : Integrable (fun n : ℕ ↦ Real.sqrt (n : ℝ)) (poissonMeasure t) := by
          have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure t) := by
            simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure t (p := 1)
              zero_le_one
          refine (hint_n.add (integrable_const 1)).mono'
            (Measurable.of_discrete.aestronglyMeasurable) (Filter.Eventually.of_forall fun n ↦ ?_)
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
          rwa [Real.sqrt_sq (by positivity)] at h1
        rw [integral_add (hint_r.const_mul 3) (integrable_const 6), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 3 * Real.sqrt (t : ℝ) + 6 := by linarith

/-- Poisson–Binomial thinning identity: averaging `binomAvg m n tspMean` against `Po(m² s)`
recovers `poissonTspMean s`. -/
private theorem integral_binomAvg_poisson {m : ℕ} (hm : 1 ≤ m) (s : ℝ≥0) :
    ∫ n : ℕ, binomAvg m n tspMean ∂poissonMeasure (⟨(m : ℝ) ^ 2, by positivity⟩ * s) =
      poissonTspMean s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set t : ℝ≥0 := ⟨(m : ℝ) ^ 2, by positivity⟩ * s
  have ht_val : (t : ℝ) = (m : ℝ) ^ 2 * (s : ℝ) := rfl
  rw [ProbabilityTheory.integral_poissonMeasure, poissonTspMean,
    ProbabilityTheory.integral_poissonMeasure]
  simp only [smul_eq_mul]
  -- Rewrite LHS as a double sum over `(r, u) : ℕ × ℕ` with `n = r + u`.
  let term : ℕ × ℕ → ℝ := fun p ↦
    (Real.exp (-(s : ℝ)) * (s : ℝ) ^ p.1 / (p.1 ! : ℝ) * tspMean p.1) *
    (Real.exp (-(((m : ℝ) ^ 2 - 1) * (s : ℝ))) * (((m : ℝ) ^ 2 - 1) * (s : ℝ)) ^ p.2 /
      (p.2 ! : ℝ))
  have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ term p := fun ⟨r, u⟩ ↦ by
    dsimp only [term]
    have h1 : 0 ≤ (m : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have h2 : 0 ≤ tspMean r := tspMean_nonneg r
    positivity
  have hsum_u : ∀ r : ℕ, HasSum (fun u : ℕ ↦ term (r, u))
      (Real.exp (-(s : ℝ)) * (s : ℝ) ^ r / (r ! : ℝ) * tspMean r) := fun r ↦ by
    let r' : ℝ≥0 := ⟨((m : ℝ) ^ 2 - 1) * (s : ℝ), by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2 : 0 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith
      exact mul_nonneg h2 s.2⟩
    have hr' : (r' : ℝ) = ((m : ℝ) ^ 2 - 1) * (s : ℝ) := rfl
    have h1 := (ProbabilityTheory.hasSum_one_poissonMeasure r').mul_left
      (Real.exp (-(s : ℝ)) * (s : ℝ) ^ r / (r ! : ℝ) * tspMean r)
    simpa [term, hr', mul_one] using h1
  have hsum_r : HasSum (fun r : ℕ ↦ Real.exp (-(s : ℝ)) * (s : ℝ) ^ r / (r ! : ℝ) * tspMean r)
      (∫ r : ℕ, tspMean r ∂poissonMeasure s) := by
    simpa [smul_eq_mul] using
      ProbabilityTheory.hasSum_integral_poissonMeasure (integrable_tspMean_poisson s)
  have hsum_prod : Summable term :=
    (summable_prod_of_nonneg hterm_nn).mpr
      ⟨fun r ↦ (hsum_u r).summable, by
        simp_rw [(hsum_u _).tsum_eq]; exact hsum_r.summable⟩
  have htsum_eq : ∑' p : ℕ × ℕ, term p =
      ∑' r : ℕ, Real.exp (-(s : ℝ)) * (s : ℝ) ^ r / (r ! : ℝ) * tspMean r := by
    rw [hsum_prod.tsum_prod' (fun r ↦ (hsum_u r).summable)]
    simp_rw [(hsum_u _).tsum_eq]
  -- Group `∑' (r, u), term (r, u)` by `n = r + u` via `Equiv.sigmaFiberEquiv`.
  have hdiag : ∀ n : ℕ,
      Real.exp (-(t : ℝ)) * (t : ℝ) ^ n / (n ! : ℝ) * binomAvg m n tspMean =
        ∑ r ∈ Finset.range (n + 1), term (r, n - r) := by
    intro n
    rw [binomAvg_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hchoose : (n.choose r : ℝ) / (n ! : ℝ) = 1 / ((r ! : ℝ) * ((n - r) ! : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hrn
      have hR : (n.choose r : ℝ) * (r ! : ℝ) * ((n - r) ! : ℝ) = (n ! : ℝ) := by exact_mod_cast hnat
      have hfn : (n ! : ℝ) ≠ 0 := by positivity
      have hfr : (r ! : ℝ) ≠ 0 := by positivity
      have hfu : ((n - r) ! : ℝ) ≠ 0 := by positivity
      field_simp [hfn, hfr, hfu]
      linarith
    have hexp : Real.exp (-(t : ℝ)) =
        Real.exp (-(s : ℝ)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * (s : ℝ))) := by
      rw [← Real.exp_add, ht_val]; congr 1; ring
    have hpow : (t : ℝ) ^ n * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) =
        (s : ℝ) ^ r * (((m : ℝ) ^ 2 - 1) * (s : ℝ)) ^ (n - r) := by
      have hsplit : (t : ℝ) ^ n = (t : ℝ) ^ r * (t : ℝ) ^ (n - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrn]
      rw [hsplit, ht_val]
      have h1 : ((m : ℝ) ^ 2 * (s : ℝ)) * (1 / (m : ℝ) ^ 2) = (s : ℝ) := by
        field_simp [hm_pos.ne']
      have h2 : ((m : ℝ) ^ 2 * (s : ℝ)) * (1 - 1 / (m : ℝ) ^ 2) = ((m : ℝ) ^ 2 - 1) * (s : ℝ) := by
        field_simp [hm_pos.ne']
      calc ((m : ℝ) ^ 2 * (s : ℝ)) ^ r * ((m : ℝ) ^ 2 * (s : ℝ)) ^ (n - r) *
            (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r)
          = (((m : ℝ) ^ 2 * (s : ℝ)) ^ r * (1 / (m : ℝ) ^ 2) ^ r) *
              (((m : ℝ) ^ 2 * (s : ℝ)) ^ (n - r) * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r)) := by ring
        _ = (((m : ℝ) ^ 2 * (s : ℝ)) * (1 / (m : ℝ) ^ 2)) ^ r *
              (((m : ℝ) ^ 2 * (s : ℝ)) * (1 - 1 / (m : ℝ) ^ 2)) ^ (n - r) := by
            rw [← mul_pow, ← mul_pow]
        _ = (s : ℝ) ^ r * (((m : ℝ) ^ 2 - 1) * (s : ℝ)) ^ (n - r) := by rw [h1, h2]
    dsimp only [term]
    rw [hexp]
    have hfn : (n ! : ℝ) ≠ 0 := by positivity
    have hfr : (r ! : ℝ) ≠ 0 := by positivity
    have hfu : ((n - r) ! : ℝ) ≠ 0 := by positivity
    calc Real.exp (-(s : ℝ)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * (s : ℝ))) * (t : ℝ) ^ n / (n ! : ℝ) *
          ((n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * tspMean r)
        = Real.exp (-(s : ℝ)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * (s : ℝ))) *
          ((t : ℝ) ^ n * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r)) *
          ((n.choose r : ℝ) / (n ! : ℝ)) * tspMean r := by ring
      _ = Real.exp (-(s : ℝ)) * Real.exp (-(((m : ℝ) ^ 2 - 1) * (s : ℝ))) *
          ((s : ℝ) ^ r * (((m : ℝ) ^ 2 - 1) * (s : ℝ)) ^ (n - r)) *
          (1 / ((r ! : ℝ) * ((n - r) ! : ℝ))) * tspMean r := by rw [hpow, hchoose]
      _ = (Real.exp (-(s : ℝ)) * (s : ℝ) ^ r / (r ! : ℝ) * tspMean r) *
          (Real.exp (-(((m : ℝ) ^ 2 - 1) * (s : ℝ))) * (((m : ℝ) ^ 2 - 1) * (s : ℝ)) ^ (n - r) /
            ((n - r) ! : ℝ)) := by field_simp [hfr, hfu]
  simp_rw [hdiag]
  -- Apply `tsum_eq_tsum_of_hasSum_iff_hasSum` via `HasSum.antidiagonal` (`tsum_antidiagonal`).
  have hanti : ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), term (r, n - r) = ∑' p : ℕ × ℕ, term p := by
    have heq_anti : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), term (r, n - r) =
        ∑ p ∈ Finset.antidiagonal n, term p := fun n ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r u ↦ term (r, u)) n]
    let e : (Σ n : ℕ, { p : ℕ × ℕ // p ∈ Finset.antidiagonal n }) ≃ ℕ × ℕ :=
      { toFun := fun s ↦ s.2.1
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨n, ⟨⟨r, u⟩, h⟩⟩ ↦ by
          have hn : r + u = n := Finset.mem_antidiagonal.mp h
          subst hn; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum_sig : Summable (fun s : Σ n : ℕ, { p : ℕ × ℕ // p ∈ Finset.antidiagonal n } ↦
        term (e s)) :=
      e.summable_iff.mpr hsum_prod
    calc ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), term (r, n - r)
        = ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, term p := by simp_rw [heq_anti]
      _ = ∑' n : ℕ, ∑' p : { p : ℕ × ℕ // p ∈ Finset.antidiagonal n }, term p.1 := by
          congr 1; ext n
          rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) term]
      _ = ∑' s : Σ n : ℕ, { p : ℕ × ℕ // p ∈ Finset.antidiagonal n }, term (e s) :=
          (hsum_sig.tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)).symm
      _ = ∑' p : ℕ × ℕ, term p := e.tsum_eq term
  rw [hanti, htsum_eq]

/-- Grid subadditivity for the Poissonized TSP mean. -/
theorem poissonTspMean_mul_sq_le {m : ℕ} (hm : 1 ≤ m) (s : ℝ≥0) :
    poissonTspMean (⟨(m : ℝ) ^ 2, by positivity⟩ * s) ≤
      (m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 2 := by
  set t : ℝ≥0 := ⟨(m : ℝ) ^ 2, by positivity⟩ * s
  have hint_b : Integrable (fun n ↦ binomAvg m n tspMean) (poissonMeasure t) := by
    have hbd : ∀ n : ℕ, 0 ≤ binomAvg m n tspMean ∧ binomAvg m n tspMean ≤ 3 * (n : ℝ) + 6 := by
      intro n
      have hsub := tspMean_grid_superadd hm n
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hnn : 0 ≤ binomAvg m n tspMean := by
        rw [binomAvg_eq]
        refine Finset.sum_nonneg fun r _ ↦ ?_
        have h1 : 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            nlinarith
          rw [sub_nonneg, div_le_one (by positivity)]; exact this
        have h2 := tspMean_nonneg r
        positivity
      have hle_b : binomAvg m n tspMean ≤ 3 * (n : ℝ) + 6 := by
        rw [binomAvg_eq]
        have hsum1 : ∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) = 1 := by
          calc ∑ r ∈ Finset.range (n + 1),
                (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r)
              = ∑ r ∈ Finset.range (n + 1),
                  (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * (n.choose r : ℝ) :=
                Finset.sum_congr rfl fun r _ ↦ by ring
            _ = (1 / (m : ℝ) ^ 2 + (1 - 1 / (m : ℝ) ^ 2)) ^ n := (add_pow _ _ _).symm
            _ = 1 := by simp
        calc ∑ r ∈ Finset.range (n + 1),
              (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * tspMean r
            ≤ ∑ r ∈ Finset.range (n + 1),
              (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) *
                (3 * (n : ℝ) + 6) := by
              refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by
                have h1 : 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
                  have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
                    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                    nlinarith
                  rw [sub_nonneg, div_le_one (by positivity)]; exact this
                positivity)
              have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have hsq : Real.sqrt (r : ℝ) ≤ (n : ℝ) := by
                cases r with
                | zero => simp
                | succ r' =>
                  have h1 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r'
                  have hle : ((r' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
                  have : Real.sqrt ((r' + 1 : ℕ) : ℝ) ≤ Real.sqrt (((r' + 1 : ℕ) : ℝ) ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith)
                  rw [Real.sqrt_sq (by positivity)] at this; linarith
              linarith [tspMean_le r]
          _ = (3 * (n : ℝ) + 6) := by rw [← Finset.sum_mul, hsum1, one_mul]
      exact ⟨hnn, hle_b⟩
    have hint_n : Integrable (fun n : ℕ ↦ 3 * (n : ℝ) + 6) (poissonMeasure t) :=
      ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure t (p := 1) zero_le_one).congr
        (Filter.Eventually.of_forall fun n ↦ by simp)).const_mul 3 |>.add (integrable_const 6)
    exact hint_n.mono' (Measurable.of_discrete.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_of_nonneg (hbd n).1]; exact (hbd n).2)
  have hint_m : Integrable (fun n : ℕ ↦ (m : ℝ) * binomAvg m n tspMean + 6 * (m : ℝ))
      (poissonMeasure t) :=
    (hint_b.const_mul (m : ℝ)).add (integrable_const _)
  unfold poissonTspMean
  calc ∫ n : ℕ, tspMean n ∂poissonMeasure t
      ≤ ∫ n : ℕ, ((m : ℝ) * binomAvg m n tspMean + 6 * (m : ℝ) + 2) ∂poissonMeasure t :=
        integral_mono (integrable_tspMean_poisson t)
          (hint_m.add (integrable_const _))
          (tspMean_grid_subadd hm)
    _ = (m : ℝ) * (∫ n : ℕ, binomAvg m n tspMean ∂poissonMeasure t) + 6 * (m : ℝ) + 2 := by
        rw [integral_add hint_m (integrable_const _),
          integral_add (hint_b.const_mul (m : ℝ)) (integrable_const _), integral_const_mul,
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
    _ = (m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 2 := by rw [integral_binomAvg_poisson hm s]

/-- Grid superadditivity for the Poissonized TSP mean. -/
theorem poissonTspMean_mul_sq_ge {m : ℕ} (hm : 1 ≤ m) (s : ℝ≥0) :
    (m : ℝ) * poissonTspMean s ≤
      poissonTspMean (⟨(m : ℝ) ^ 2, by positivity⟩ * s) + 12 * (m : ℝ) := by
  set t : ℝ≥0 := ⟨(m : ℝ) ^ 2, by positivity⟩ * s
  have hint_b : Integrable (fun n ↦ binomAvg m n tspMean) (poissonMeasure t) := by
    have hint_n : Integrable (fun n : ℕ ↦ 3 * (n : ℝ) + 6) (poissonMeasure t) :=
      ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure t (p := 1) zero_le_one).congr
        (Filter.Eventually.of_forall fun n ↦ by simp)).const_mul 3 |>.add (integrable_const 6)
    refine hint_n.mono' (Measurable.of_discrete.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hnn : 0 ≤ binomAvg m n tspMean := by
      rw [binomAvg_eq]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      have h1 : 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      have h2 := tspMean_nonneg r; positivity
    rw [Real.norm_of_nonneg hnn]
    rw [binomAvg_eq]
    have hsum1 : ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) = 1 := by
      calc ∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r)
          = ∑ r ∈ Finset.range (n + 1),
              (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * (n.choose r : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (1 / (m : ℝ) ^ 2 + (1 - 1 / (m : ℝ) ^ 2)) ^ n := (add_pow _ _ _).symm
        _ = 1 := by simp
    calc ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) * tspMean r
        ≤ ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℝ) * (1 / (m : ℝ) ^ 2) ^ r * (1 - 1 / (m : ℝ) ^ 2) ^ (n - r) *
            (3 * (n : ℝ) + 6) := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by
            have h1 : 0 ≤ 1 - 1 / (m : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
            positivity)
          have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsq : Real.sqrt (r : ℝ) ≤ (n : ℝ) := by
            cases r with
            | zero => simp
            | succ r' =>
              have h1 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r'
              have hle : ((r' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
              have : Real.sqrt ((r' + 1 : ℕ) : ℝ) ≤ Real.sqrt (((r' + 1 : ℕ) : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
              rw [Real.sqrt_sq (by positivity)] at this; linarith
          linarith [tspMean_le r]
      _ = 3 * (n : ℝ) + 6 := by rw [← Finset.sum_mul, hsum1, one_mul]
  rw [← integral_binomAvg_poisson hm s]
  calc (m : ℝ) * (∫ n : ℕ, binomAvg m n tspMean ∂poissonMeasure t)
      = ∫ n : ℕ, (m : ℝ) * binomAvg m n tspMean ∂poissonMeasure t := (integral_const_mul _ _).symm
    _ ≤ ∫ n : ℕ, (tspMean n + 12 * (m : ℝ)) ∂poissonMeasure t :=
        integral_mono (hint_b.const_mul (m : ℝ))
          ((integrable_tspMean_poisson t).add (integrable_const _)) (tspMean_grid_superadd hm)
    _ = poissonTspMean t + 12 * (m : ℝ) := by
        rw [integral_add (integrable_tspMean_poisson t) (integrable_const _),
          integral_const, probReal_univ, one_smul]; rfl

/-- Monotonicity and increment stability of `poissonTspMean`. -/
theorem poissonTspMean_mono_and_sub_le {t₁ t₂ : ℝ≥0} (h : t₁ ≤ t₂) :
    poissonTspMean t₁ ≤ poissonTspMean t₂ ∧
      poissonTspMean t₂ - poissonTspMean t₁ ≤ 3 * Real.sqrt ((t₂ : ℝ) - (t₁ : ℝ)) + 10 := by
  set d : ℝ≥0 := t₂ - t₁
  have hadd : t₁ + d = t₂ := add_tsub_cancel_of_le h
  have hd_val : (d : ℝ) = (t₂ : ℝ) - (t₁ : ℝ) := NNReal.coe_sub h
  let P := (poissonMeasure t₁).prod (poissonMeasure d)
  have hfst : Measure.map (Prod.fst : ℕ × ℕ → ℕ) P = poissonMeasure t₁ := by
    simp [P, Measure.map_fst_prod]
  have hsnd_map : Measure.map (Prod.snd : ℕ × ℕ → ℕ) P = poissonMeasure d := by
    simp [P, Measure.map_snd_prod]
  have hlaw : HasLaw (fun p : ℕ × ℕ ↦ p.1 + p.2) (poissonMeasure t₂) P := by
    have hind : IndepFun (Prod.fst : ℕ × ℕ → ℕ) Prod.snd P := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable, hfst, hsnd_map]
      exact Measure.map_id
    have h1 : HasLaw (Prod.fst : ℕ × ℕ → ℕ) (poissonMeasure t₁) P :=
      ⟨measurable_fst.aemeasurable, hfst⟩
    have h2 : HasLaw (Prod.snd : ℕ × ℕ → ℕ) (poissonMeasure d) P :=
      ⟨measurable_snd.aemeasurable, hsnd_map⟩
    have h12 := hind.hasLaw_add_poissonMeasure h1 h2
    rw [hadd] at h12
    exact h12
  have hI2 : poissonTspMean t₂ = ∫ p : ℕ × ℕ, tspMean (p.1 + p.2) ∂P := by
    rw [poissonTspMean, ← hlaw.map_eq, integral_map measurable_add.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hI1 : poissonTspMean t₁ = ∫ p : ℕ × ℕ, tspMean p.1 ∂P := by
    rw [poissonTspMean, ← hfst,
      integral_map measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hInt1 : Integrable (fun p : ℕ × ℕ ↦ tspMean p.1) P :=
    (integrable_tspMean_poisson t₁).comp_fst (poissonMeasure d)
  have hInt2 : Integrable (fun p : ℕ × ℕ ↦ tspMean (p.1 + p.2)) P := by
    have := (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_add.aemeasurable).mp (by rw [hlaw.map_eq]; exact integrable_tspMean_poisson t₂)
    exact this
  constructor
  · rw [hI1, hI2]
    exact integral_mono hInt1 hInt2 fun p ↦ tspMean_mono (Nat.le_add_right p.1 p.2)
  · have hId : ∫ p : ℕ × ℕ, (3 * Real.sqrt (p.2 : ℝ) + 10) ∂P ≤
        3 * Real.sqrt (d : ℝ) + 10 := by
      have hsq_int : Integrable (fun n : ℕ ↦ Real.sqrt (n : ℝ)) (poissonMeasure d) := by
        have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure d) := by
          simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure d (p := 1)
            zero_le_one
        refine (hint_n.add (integrable_const 1)).mono'
          Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n ↦ ?_)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        rwa [Real.sqrt_sq (by positivity)] at this
      have hsq_le : ∫ n : ℕ, Real.sqrt (n : ℝ) ∂poissonMeasure d ≤ Real.sqrt (d : ℝ) := by
        by_cases hd0 : (d : ℝ) = 0
        · have hd0' : d = 0 := NNReal.eq hd0
          rw [hd0', TauCeti.Probability.poissonMeasure_zero]; simp
        · have hd_pos : 0 < (d : ℝ) := lt_of_le_of_ne d.2 (Ne.symm hd0)
          have ha : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
          have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure d) := by
            simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure d (p := 1)
              zero_le_one
          calc ∫ n : ℕ, Real.sqrt (n : ℝ) ∂poissonMeasure d
              ≤ ∫ n : ℕ, ((n : ℝ) / (2 * Real.sqrt (d : ℝ)) + Real.sqrt (d : ℝ) / 2)
                  ∂poissonMeasure d :=
                integral_mono hsq_int ((hint_n.div_const _).add (integrable_const _)) fun n ↦ by
                  have h1 : 0 ≤ (Real.sqrt (n : ℝ) - Real.sqrt (d : ℝ)) ^ 2 := sq_nonneg _
                  have h2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
                  have h3 : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt d.2
                  have h4 : 2 * Real.sqrt (d : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) + (d : ℝ) := by
                    nlinarith
                  rw [show (n : ℝ) / (2 * Real.sqrt (d : ℝ)) + Real.sqrt (d : ℝ) / 2 =
                      ((n : ℝ) + (d : ℝ)) / (2 * Real.sqrt (d : ℝ)) by
                    field_simp [ha.ne']; nlinarith, le_div_iff₀ (by positivity)]
                  linarith
            _ = (d : ℝ) / (2 * Real.sqrt (d : ℝ)) + Real.sqrt (d : ℝ) / 2 := by
                rw [integral_add (hint_n.div_const _) (integrable_const _), integral_div,
                  TauCeti.Probability.integral_natCast_poissonMeasure, integral_const,
                  probReal_univ, one_smul]
            _ = Real.sqrt (d : ℝ) := by
                have hhalf : (d : ℝ) / (2 * Real.sqrt (d : ℝ)) = Real.sqrt (d : ℝ) / 2 := by
                  rw [div_eq_div_iff (by positivity) (by norm_num)]
                  calc (d : ℝ) * 2 = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * 2 := by
                        rw [Real.mul_self_sqrt (NNReal.coe_nonneg d)]
                    _ = Real.sqrt (d : ℝ) * (2 * Real.sqrt (d : ℝ)) := by ring
                linarith
      have hsnd : ∫ p : ℕ × ℕ, (3 * Real.sqrt (p.2 : ℝ) + 10) ∂P =
          3 * (∫ n : ℕ, Real.sqrt (n : ℝ) ∂poissonMeasure d) + 10 := by
        have hcomp : ∫ p : ℕ × ℕ, (3 * Real.sqrt (p.2 : ℝ) + 10) ∂P =
            ∫ n : ℕ, (3 * Real.sqrt (n : ℝ) + 10) ∂poissonMeasure d := by
          rw [← hsnd_map,
            integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
        rw [hcomp, integral_add (hsq_int.const_mul 3) (integrable_const 10), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      linarith
    rw [hI1, hI2, ← integral_sub hInt2 hInt1, ← hd_val]
    have hint_rhs : Integrable (fun p : ℕ × ℕ ↦ 3 * Real.sqrt (p.2 : ℝ) + 10) P := by
      have hsq_int : Integrable (fun n : ℕ ↦ 3 * Real.sqrt (n : ℝ) + 10) (poissonMeasure d) := by
        have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure d) := by
          simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure d (p := 1)
            zero_le_one
        have hdom : Integrable (fun n : ℕ ↦ 3 * (n : ℝ) + 13) (poissonMeasure d) :=
          (hint_n.const_mul 3).add (integrable_const 13)
        refine hdom.mono'
          Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
          have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
          rwa [Real.sqrt_sq (by positivity)] at h1
        linarith
      exact hsq_int.comp_snd (poissonMeasure t₁)
    calc ∫ p : ℕ × ℕ, (tspMean (p.1 + p.2) - tspMean p.1) ∂P
        ≤ ∫ p : ℕ × ℕ, (3 * Real.sqrt (p.2 : ℝ) + 10) ∂P :=
          integral_mono (hInt2.sub hInt1) hint_rhs fun p ↦ by
            simpa [Nat.add_sub_cancel_left] using tspMean_sub_le (Nat.le_add_right p.1 p.2)
      _ ≤ 3 * Real.sqrt (d : ℝ) + 10 := hId

/-- Existence of the Beardwood–Halton–Hammersley constant `β` as the limit of
`poissonTspMean t / √t`. -/
private theorem exists_tspBeta_tendsto :
    ∃ β : ℝ, Tendsto (fun t : ℝ≥0 ↦ poissonTspMean t / Real.sqrt (t : ℝ)) atTop (𝓝 β) := by
  have hcomp_bound : ∀ {s t : ℝ≥0}, (1 : ℝ≥0) ≤ s → s ≤ t →
      let m := ⌊Real.sqrt ((t : ℝ) / (s : ℝ))⌋₊
      |poissonTspMean t / Real.sqrt (t : ℝ) - poissonTspMean s / Real.sqrt (s : ℝ)| ≤
        22 / Real.sqrt (s : ℝ) + 9 / Real.sqrt (m : ℝ) := by
    intro s t hs hst m
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := hs
    have hs_pos : 0 < (s : ℝ) := by linarith
    have ht_ge_s : (s : ℝ) ≤ (t : ℝ) := hst
    have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le hs_pos ht_ge_s
    have hsq_s_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
    have hsq_t_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
    have hrat1 : 1 ≤ Real.sqrt ((t : ℝ) / (s : ℝ)) := by
      rw [Real.one_le_sqrt, one_le_div hs_pos]; exact ht_ge_s
    have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hrat1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hsq_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hm_le : (m : ℝ) ≤ Real.sqrt ((t : ℝ) / (s : ℝ)) := Nat.floor_le (by positivity)
    have hlt_m1 : Real.sqrt ((t : ℝ) / (s : ℝ)) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm2s_le : (m : ℝ) ^ 2 * (s : ℝ) ≤ (t : ℝ) := by
      have h1 : (m : ℝ) ^ 2 ≤ (t : ℝ) / (s : ℝ) := by
        calc (m : ℝ) ^ 2 ≤ (Real.sqrt ((t : ℝ) / (s : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hm_pos) hm_le 2
          _ = (t : ℝ) / (s : ℝ) := Real.sq_sqrt (by positivity)
      exact (le_div_iff₀ hs_pos).mp h1
    have ht_lt_m1 : (t : ℝ) < ((m : ℝ) + 1) ^ 2 * (s : ℝ) := by
      have h1 : (t : ℝ) / (s : ℝ) < ((m : ℝ) + 1) ^ 2 := by
        calc (t : ℝ) / (s : ℝ) = (Real.sqrt ((t : ℝ) / (s : ℝ))) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ < ((m : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ hlt_m1 (Real.sqrt_nonneg _) (by norm_num)
      exact (div_lt_iff₀ hs_pos).mp h1
    have hms_le_sqt : (m : ℝ) * Real.sqrt (s : ℝ) ≤ Real.sqrt (t : ℝ) := by
      calc (m : ℝ) * Real.sqrt (s : ℝ)
          = Real.sqrt ((m : ℝ) ^ 2 * (s : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hm_pos)]
        _ ≤ Real.sqrt (t : ℝ) := Real.sqrt_le_sqrt hm2s_le
    have hsqt_le_m1s : Real.sqrt (t : ℝ) ≤ ((m : ℝ) + 1) * Real.sqrt (s : ℝ) := by
      calc Real.sqrt (t : ℝ)
          ≤ Real.sqrt (((m : ℝ) + 1) ^ 2 * (s : ℝ)) := Real.sqrt_le_sqrt (le_of_lt ht_lt_m1)
        _ = ((m : ℝ) + 1) * Real.sqrt (s : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    set t₀ : ℝ≥0 := ⟨(m : ℝ) ^ 2, by positivity⟩ * s
    have ht₀_le : t₀ ≤ t := hm2s_le
    have hdiff_t : (t : ℝ) - (t₀ : ℝ) ≤ 3 * (m : ℝ) * (s : ℝ) := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      change (t : ℝ) - (m : ℝ) ^ 2 * (s : ℝ) ≤ _
      nlinarith
    have hpert := poissonTspMean_mono_and_sub_le ht₀_le
    have hsub_add := poissonTspMean_mul_sq_le hm1 s
    have hsup_add := poissonTspMean_mul_sq_ge hm1 s
    have hgs_le : poissonTspMean s / Real.sqrt (s : ℝ) ≤ 9 := by
      have h1 := poissonTspMean_le s
      have hsq1 : 1 ≤ Real.sqrt (s : ℝ) := by rw [Real.one_le_sqrt]; exact hs1
      rw [div_le_iff₀ hsq_s_pos]; nlinarith
    -- Upper bound on `g(t) / √t - g(s) / √s`.
    have hup : poissonTspMean t / Real.sqrt (t : ℝ) - poissonTspMean s / Real.sqrt (s : ℝ) ≤
        22 / Real.sqrt (s : ℝ) + 9 / Real.sqrt (m : ℝ) := by
      have hsq_diff : 3 * Real.sqrt ((t : ℝ) - (t₀ : ℝ)) ≤
          6 * Real.sqrt ((m : ℝ) * (s : ℝ)) := by
        have h1 : Real.sqrt ((t : ℝ) - (t₀ : ℝ)) ≤ Real.sqrt (4 * ((m : ℝ) * (s : ℝ))) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
        linarith
      have hgt_le : poissonTspMean t ≤
          (m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 12 + 6 * Real.sqrt ((m : ℝ) * (s : ℝ)) := by
        linarith
      have hdiv_le : poissonTspMean t / Real.sqrt (t : ℝ) ≤
          ((m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 12 + 6 * Real.sqrt ((m : ℝ) * (s : ℝ))) /
            ((m : ℝ) * Real.sqrt (s : ℝ)) := by
        have hnn : 0 ≤ (m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 12 +
            6 * Real.sqrt ((m : ℝ) * (s : ℝ)) := by
          have := poissonTspMean_nonneg s; positivity
        calc poissonTspMean t / Real.sqrt (t : ℝ)
            ≤ ((m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 12 +
                6 * Real.sqrt ((m : ℝ) * (s : ℝ))) / Real.sqrt (t : ℝ) :=
              div_le_div_of_nonneg_right hgt_le (le_of_lt hsq_t_pos)
          _ ≤ _ := div_le_div_of_nonneg_left hnn (mul_pos hm_pos hsq_s_pos) hms_le_sqt
      have hsimp : ((m : ℝ) * poissonTspMean s + 6 * (m : ℝ) + 12 +
            6 * Real.sqrt ((m : ℝ) * (s : ℝ))) / ((m : ℝ) * Real.sqrt (s : ℝ)) =
          poissonTspMean s / Real.sqrt (s : ℝ) + 6 / Real.sqrt (s : ℝ) +
            12 / ((m : ℝ) * Real.sqrt (s : ℝ)) + 6 / Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_mul (le_of_lt hm_pos)]
        have hsq_m2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hm_pos)
        field_simp [hm_pos.ne', hsq_s_pos.ne', hsq_m_pos.ne']
        nlinarith [hsq_m2]
      have h12 : 12 / ((m : ℝ) * Real.sqrt (s : ℝ)) ≤ 12 / Real.sqrt (s : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hsq_s_pos (by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith)
      have h612 : 6 / Real.sqrt (s : ℝ) + 12 / Real.sqrt (s : ℝ) = 18 / Real.sqrt (s : ℝ) := by ring
      have h69 : 6 / Real.sqrt (m : ℝ) ≤ 9 / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsq_m_pos)
      have h18 : 18 / Real.sqrt (s : ℝ) ≤ 22 / Real.sqrt (s : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsq_s_pos)
      linarith
    -- Lower bound on `g(t) / √t - g(s) / √s`.
    have hlo : -(22 / Real.sqrt (s : ℝ) + 9 / Real.sqrt (m : ℝ)) ≤
        poissonTspMean t / Real.sqrt (t : ℝ) - poissonTspMean s / Real.sqrt (s : ℝ) := by
      have hgt_ge : (m : ℝ) * poissonTspMean s - 12 * (m : ℝ) ≤ poissonTspMean t := by linarith
      have hgt_div : ((m : ℝ) * poissonTspMean s - 12 * (m : ℝ)) / (((m : ℝ) +
        1) * Real.sqrt (s : ℝ)) ≤
          poissonTspMean t / Real.sqrt (t : ℝ) := by
        by_cases hpos : 0 ≤ (m : ℝ) * poissonTspMean s - 12 * (m : ℝ)
        · calc ((m : ℝ) * poissonTspMean s - 12 * (m : ℝ)) / (((m : ℝ) + 1) * Real.sqrt (s : ℝ))
              ≤ ((m : ℝ) * poissonTspMean s - 12 * (m : ℝ)) / Real.sqrt (t : ℝ) :=
                div_le_div_of_nonneg_left hpos hsq_t_pos hsqt_le_m1s
            _ ≤ poissonTspMean t / Real.sqrt (t : ℝ) :=
                div_le_div_of_nonneg_right hgt_ge (le_of_lt hsq_t_pos)
        · push Not at hpos
          have hl : ((m : ℝ) * poissonTspMean s - 12 * (m : ℝ)) /
              (((m : ℝ) + 1) * Real.sqrt (s : ℝ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (le_of_lt hpos) (by positivity)
          exact le_trans hl (div_nonneg (poissonTspMean_nonneg t) (le_of_lt hsq_t_pos))
      have hdiff_eq : poissonTspMean s / Real.sqrt (s : ℝ) -
            ((m : ℝ) * poissonTspMean s - 12 * (m : ℝ)) / (((m : ℝ) + 1) * Real.sqrt (s : ℝ)) =
          (poissonTspMean s / Real.sqrt (s : ℝ)) / ((m : ℝ) + 1) +
            12 * ((m : ℝ) / ((m : ℝ) + 1)) / Real.sqrt (s : ℝ) := by
        field_simp [hsq_s_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
        ring
      have hterm1 : (poissonTspMean s / Real.sqrt (s : ℝ)) / ((m : ℝ) + 1) ≤
          9 / Real.sqrt (m : ℝ) := by
        have hsqm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) + 1 := by
          have : Real.sqrt (m : ℝ) ≤ Real.sqrt (((m : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_sq (by positivity)] at this
        calc (poissonTspMean s / Real.sqrt (s : ℝ)) / ((m : ℝ) + 1)
            ≤ 9 / ((m : ℝ) + 1) := div_le_div_of_nonneg_right hgs_le (by positivity)
          _ ≤ 9 / Real.sqrt (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hsq_m_pos hsqm_le
      have hterm2 : 12 * ((m : ℝ) / ((m : ℝ) + 1)) / Real.sqrt (s : ℝ) ≤
        12 / Real.sqrt (s : ℝ) := by
        have : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq_s_pos)
      have h12_22 : 12 / Real.sqrt (s : ℝ) ≤ 22 / Real.sqrt (s : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hsq_s_pos)
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  -- Show Cauchy convergence along `atTop : Filter ℝ≥0`.
  have hcauchy : Cauchy (Filter.map (fun t : ℝ≥0 ↦ poissonTspMean t / Real.sqrt (t : ℝ)) atTop)
    := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    set S₀ : ℝ≥0 := ⟨max 1 ((88 / ε) ^ 2 + 1), by positivity⟩
    refine ⟨(fun t : ℝ≥0 ↦ poissonTspMean t / Real.sqrt (t : ℝ)) '' Set.Ici S₀,
      Filter.image_mem_map (Filter.Ici_mem_atTop S₀), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs' : max 1 ((88 / ε) ^ 2 + 1) ≤ (s : ℝ) := hs
    have ht' : max 1 ((88 / ε) ^ 2 + 1) ≤ (t : ℝ) := ht
    have hs1 : (1 : ℝ≥0) ≤ s := by
      change (1 : ℝ) ≤ (s : ℝ); exact le_trans (le_max_left _ _) hs'
    have ht1 : (1 : ℝ≥0) ≤ t := by
      change (1 : ℝ) ≤ (t : ℝ); exact le_trans (le_max_left _ _) ht'
    have h22_s : 22 / Real.sqrt (s : ℝ) < ε / 4 := by
      have hs_gt : (88 / ε) ^ 2 < (s : ℝ) :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hs')
      have hsq : 88 / ε < Real.sqrt (s : ℝ) := by
        calc 88 / ε = Real.sqrt ((88 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt (s : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hs_gt
      have hsq_pos : 0 < Real.sqrt (s : ℝ) :=
        Real.sqrt_pos.mpr (by linarith [show (1 : ℝ) ≤ (s : ℝ) from hs1])
      rw [div_lt_iff₀ hsq_pos]
      have h1 := (div_lt_iff₀ hε).mp hsq
      linarith
    have h22_t : 22 / Real.sqrt (t : ℝ) < ε / 4 := by
      have ht_gt : (88 / ε) ^ 2 < (t : ℝ) :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht')
      have hsq : 88 / ε < Real.sqrt (t : ℝ) := by
        calc 88 / ε = Real.sqrt ((88 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt (t : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) ht_gt
      have hsq_pos : 0 < Real.sqrt (t : ℝ) :=
        Real.sqrt_pos.mpr (by linarith [show (1 : ℝ) ≤ (t : ℝ) from ht1])
      rw [div_lt_iff₀ hsq_pos]
      have h1 := (div_lt_iff₀ hε).mp hsq
      linarith
    -- Pick a large common `T ≥ max s t` so `9 / √⌊√(T/s)⌋₊ < ε/4` and `9 / √⌊√(T/t)⌋₊ < ε/4`.
    set K : ℝ := (36 / ε) ^ 2 + 2
    set T : ℝ≥0 := ⟨(K ^ 2) * max (s : ℝ) (t : ℝ), by positivity⟩
    have hK2 : 1 ≤ K ^ 2 := by
      have : 2 ≤ K := by dsimp only [K]; linarith [sq_nonneg (36 / ε)]
      nlinarith
    have hsT : s ≤ T := by
      change (s : ℝ) ≤ K ^ 2 * max (s : ℝ) (t : ℝ)
      have h1 : (s : ℝ) ≤ max (s : ℝ) (t : ℝ) := le_max_left _ _
      exact le_trans h1 (le_mul_of_one_le_left (le_trans s.2 h1) hK2)
    have htT : t ≤ T := by
      change (t : ℝ) ≤ K ^ 2 * max (s : ℝ) (t : ℝ)
      have h1 : (t : ℝ) ≤ max (s : ℝ) (t : ℝ) := le_max_right _ _
      exact le_trans h1 (le_mul_of_one_le_left (le_trans t.2 h1) hK2)
    have h9_bound : ∀ {u : ℝ≥0}, (1 : ℝ≥0) ≤ u → (u : ℝ) ≤ max (s : ℝ) (t : ℝ) →
        9 / Real.sqrt (⌊Real.sqrt ((T : ℝ) / (u : ℝ))⌋₊ : ℝ) < ε / 4 := by
      intro u hu1 humax
      have hu_pos : 0 < (u : ℝ) := by linarith [show (1 : ℝ) ≤ (u : ℝ) from hu1]
      have hK_le : K ≤ Real.sqrt ((T : ℝ) / (u : ℝ)) := by
        have h1 : K ^ 2 ≤ (T : ℝ) / (u : ℝ) := by
          rw [le_div_iff₀ hu_pos]
          change K ^ 2 * (u : ℝ) ≤ K ^ 2 * max (s : ℝ) (t : ℝ)
          exact mul_le_mul_of_nonneg_left humax (sq_nonneg K)
        calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq (by dsimp only [K]; positivity)).symm
          _ ≤ Real.sqrt ((T : ℝ) / (u : ℝ)) := Real.sqrt_le_sqrt h1
      have hfl_gt : (36 / ε) ^ 2 < (⌊Real.sqrt ((T : ℝ) / (u : ℝ))⌋₊ : ℝ) := by
        have h1 : Real.sqrt ((T : ℝ) / (u : ℝ)) - 1 < (⌊Real.sqrt ((T : ℝ) / (u : ℝ))⌋₊ : ℝ) := by
          linarith [Nat.lt_floor_add_one (Real.sqrt ((T : ℝ) / (u : ℝ)))]
        dsimp only [K] at hK_le; linarith
      have hsq : 36 / ε < Real.sqrt (⌊Real.sqrt ((T : ℝ) / (u : ℝ))⌋₊ : ℝ) := by
        calc 36 / ε = Real.sqrt ((36 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt (⌊Real.sqrt ((T : ℝ) / (u : ℝ))⌋₊ : ℝ) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hfl_gt
      have hsq_pos : 0 < Real.sqrt (⌊Real.sqrt ((T : ℝ) / (u : ℝ))⌋₊ : ℝ) :=
        lt_trans (by positivity) hsq
      rw [div_lt_iff₀ hsq_pos]
      have h1 := (div_lt_iff₀ hε).mp hsq
      linarith
    have hds := hcomp_bound hs1 hsT
    have hdt := hcomp_bound ht1 htT
    have h9s := h9_bound hs1 (le_max_left _ _)
    have h9t := h9_bound ht1 (le_max_right _ _)
    dsimp only at hds hdt ⊢
    rw [Real.dist_eq]
    calc |poissonTspMean s / Real.sqrt (s : ℝ) - poissonTspMean t / Real.sqrt (t : ℝ)|
        ≤ |poissonTspMean s / Real.sqrt (s : ℝ) - poissonTspMean T / Real.sqrt (T : ℝ)| +
            |poissonTspMean T / Real.sqrt (T : ℝ) - poissonTspMean t / Real.sqrt (t : ℝ)| :=
          abs_sub_le _ _ _
      _ = |poissonTspMean T / Real.sqrt (T : ℝ) - poissonTspMean s / Real.sqrt (s : ℝ)| +
            |poissonTspMean T / Real.sqrt (T : ℝ) - poissonTspMean t / Real.sqrt (t : ℝ)| := by
          rw [abs_sub_comm (poissonTspMean s / Real.sqrt (s : ℝ))]
      _ < ε := by linarith
  exact CompleteSpace.complete hcauchy

/-- The 2D Euclidean TSP Beardwood–Halton–Hammersley constant `β`. -/
noncomputable def tspBeta : ℝ :=
  exists_tspBeta_tendsto.choose

/-- `poissonTspMean t / √t → tspBeta` as `t → ∞`. -/
theorem tendsto_poissonTspMean_div_sqrt :
    Tendsto (fun t : ℝ≥0 ↦ poissonTspMean t / Real.sqrt (t : ℝ)) atTop (𝓝 tspBeta) :=
  exists_tspBeta_tendsto.choose_spec

/-- De-Poissonization error bound: `|poissonTspMean n - tspMean n| ≤ 3 * √(√n) + 10`. -/
theorem abs_poissonTspMean_sub_tspMean_le {n : ℕ} (hn : 1 ≤ n) :
    |poissonTspMean (n : ℝ≥0) - tspMean n| ≤ 3 * Real.sqrt (Real.sqrt (n : ℝ)) + 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq2_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
  set r : ℝ≥0 := (n : ℝ≥0)
  have hr_val : (r : ℝ) = (n : ℝ) := by simp [r]
  have hint_n : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) zero_le_one
  have hint_sq : Integrable (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 2) (poissonMeasure r) := by
    have h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure r) := by
      simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p :=
        2) (by norm_num)
    have hexp : (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ)) ^ 2) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 - (2 * (n : ℝ)) * (k : ℝ) + (n : ℝ) ^ 2 := by ext k; ring
    rw [hexp]
    exact (h2.sub (hint_n.const_mul _)).add (integrable_const _)
  have hvar : ∫ k : ℕ, ((k : ℝ) - (n : ℝ)) ^ 2 ∂poissonMeasure r = (n : ℝ) := by
    have hv := TauCeti.Probability.variance_natCast_poissonMeasure r
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
      TauCeti.Probability.integral_natCast_poissonMeasure, hr_val] at hv
    exact hv
  set a : ℝ := 3 / (4 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))
  set b : ℝ := 3 * (Real.sqrt (n : ℝ) / (4 * Real.sqrt (Real.sqrt (n : ℝ))) +
    Real.sqrt (Real.sqrt (n : ℝ)) / 2) + 10
  have hpt : ∀ k : ℕ, |tspMean k - tspMean n| ≤ a * ((k : ℝ) - (n : ℝ)) ^ 2 + b := by
    intro k
    have h1 := abs_tspMean_sub_le k n
    have h2 : |(k : ℝ) - (n : ℝ)| ≤
        ((k : ℝ) - (n : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2 := by
      have ha : 0 ≤ (|(k : ℝ) - (n : ℝ)| - Real.sqrt (n : ℝ)) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, Real.sq_sqrt (le_of_lt hn_pos)] at ha
      rw [show ((k : ℝ) - (n : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2 =
          (((k : ℝ) - (n : ℝ)) ^ 2 + (n : ℝ)) / (2 * Real.sqrt (n : ℝ)) by
        have hms := Real.mul_self_sqrt (le_of_lt hn_pos)
        field_simp [hsq_pos.ne']; nlinarith [hms], le_div_iff₀ (by positivity)]
      linarith
    have h3 : Real.sqrt |(k : ℝ) - (n : ℝ)| ≤
        |(k : ℝ) - (n : ℝ)| / (2 * Real.sqrt (Real.sqrt (n : ℝ))) +
          Real.sqrt (Real.sqrt (n : ℝ)) / 2 := by
      have ha : 0 ≤ (Real.sqrt |(k : ℝ) - (n : ℝ)| - Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
        sq_nonneg _
      rw [sub_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (le_of_lt hsq_pos)] at ha
      rw [show |(k : ℝ) - (n : ℝ)| / (2 * Real.sqrt (Real.sqrt (n : ℝ))) +
            Real.sqrt (Real.sqrt (n : ℝ)) / 2 =
          (|(k : ℝ) - (n : ℝ)| + Real.sqrt (n : ℝ)) / (2 * Real.sqrt (Real.sqrt (n : ℝ))) by
        have hms := Real.mul_self_sqrt (le_of_lt hsq_pos)
        field_simp [hsq2_pos.ne']; nlinarith [hms], le_div_iff₀ (by positivity)]
      linarith
    have h4 : |(k : ℝ) - (n : ℝ)| / (2 * Real.sqrt (Real.sqrt (n : ℝ))) ≤
        (((k : ℝ) - (n : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2) /
          (2 * Real.sqrt (Real.sqrt (n : ℝ))) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have hlin : 3 * ((((k : ℝ) - (n : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2) /
          (2 * Real.sqrt (Real.sqrt (n : ℝ))) + Real.sqrt (Real.sqrt (n : ℝ)) / 2) + 10 =
        a * ((k : ℝ) - (n : ℝ)) ^ 2 + b := by
      dsimp only [a, b]
      field_simp [hsq_pos.ne', hsq2_pos.ne']
      ring
    linarith
  have hsub_eq : poissonTspMean r - tspMean n =
      ∫ k : ℕ, (tspMean k - tspMean n) ∂poissonMeasure r := by
    rw [poissonTspMean, integral_sub (integrable_tspMean_poisson r) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [hsub_eq]
  have hint_rhs : Integrable (fun k : ℕ ↦ a * ((k : ℝ) - (n : ℝ)) ^ 2 + b) (poissonMeasure r) :=
    (hint_sq.const_mul a).add (integrable_const b)
  calc |∫ k : ℕ, (tspMean k - tspMean n) ∂poissonMeasure r|
      ≤ ∫ k : ℕ, |tspMean k - tspMean n| ∂poissonMeasure r := abs_integral_le_integral_abs
    _ ≤ ∫ k : ℕ, (a * ((k : ℝ) - (n : ℝ)) ^ 2 + b) ∂poissonMeasure r :=
        integral_mono ((integrable_tspMean_poisson r).sub (integrable_const _)).abs hint_rhs hpt
    _ = a * (n : ℝ) + b := by
        rw [integral_add (hint_sq.const_mul a) (integrable_const b), integral_const_mul,
          hvar, integral_const, probReal_univ, one_smul]
    _ = 3 * Real.sqrt (Real.sqrt (n : ℝ)) + 10 := by
        dsimp only [a, b]
        have h1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hn_pos)
        have h2 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
            Real.sqrt (n : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hsq_pos)
        field_simp [hsq_pos.ne', hsq2_pos.ne']
        nlinarith [h1, h2]

/-- The expected optimal TSP tour length of `n` i.i.d. uniform points in `[0, 1]²` satisfies
`tspMean n / √n → tspBeta`. -/
theorem tendsto_tspMean_div_sqrt :
    Tendsto (fun n : ℕ ↦ tspMean n / Real.sqrt (n : ℝ)) atTop (𝓝 tspBeta) := by
  have hpo : Tendsto (fun n : ℕ ↦ poissonTspMean (n : ℝ≥0) / Real.sqrt (n : ℝ)) atTop (𝓝 tspBeta)
    := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
        ⟨⌈(b : ℝ)⌉₊, fun n hn ↦ by
          change (b : ℝ) ≤ (n : ℝ)
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hn)⟩
    simpa [Function.comp_def] using tendsto_poissonTspMean_div_sqrt.comp hnat
  have herr : Tendsto (fun n : ℕ ↦ tspMean n / Real.sqrt (n : ℝ) -
      poissonTspMean (n : ℝ≥0) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (3 * Real.sqrt (Real.sqrt (n : ℝ)) + 10) / Real.sqrt (n : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hsq_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (abs_poissonTspMean_sub_tspMean_le hn) (le_of_lt hsq_pos)
    · have h1 : Tendsto (fun n : ℕ ↦ 3 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ))
          atTop (𝓝 0) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            3 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) =
              3 / Real.sqrt (Real.sqrt (n : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          have hsq2_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
          field_simp [hsq_pos.ne', hsq2_pos.ne']
          rw [Real.sq_sqrt (le_of_lt hsq_pos)]
        refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
        exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      have h2 : Tendsto (fun n : ℕ ↦ (10 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [add_div] using h1.add h2
  have hsum := herr.add hpo
  simpa [sub_add_cancel] using hsum

/-- The 2D Beardwood–Halton–Hammersley TSP constant `tspBeta` is nonnegative. -/
theorem tspBeta_nonneg : 0 ≤ tspBeta :=
  ge_of_tendsto tendsto_tspMean_div_sqrt (Filter.Eventually.of_forall fun n ↦
    div_nonneg (tspMean_nonneg n) (Real.sqrt_nonneg _))

/-- The 2D Beardwood–Halton–Hammersley TSP constant satisfies `tspBeta ≤ 3`. -/
theorem tspBeta_le_three : tspBeta ≤ 3 := by
  have hup : Tendsto (fun n : ℕ ↦ (3 * Real.sqrt (n : ℝ) + 6) / Real.sqrt (n : ℝ)) atTop (𝓝 3) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (3 * Real.sqrt (n : ℝ) + 6) / Real.sqrt (n : ℝ) = 3 + 6 / Real.sqrt (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      rw [add_div, mul_div_cancel_right₀ _ hsq_pos.ne']
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact le_of_tendsto_of_tendsto tendsto_tspMean_div_sqrt hup
    (Filter.Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (tspMean_le n) (Real.sqrt_nonneg _))

end PoissonizationAndBeta

end Papers.arxiv_2109_06958
