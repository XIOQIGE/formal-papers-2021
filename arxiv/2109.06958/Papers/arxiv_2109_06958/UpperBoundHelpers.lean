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

public import Papers.arxiv_2109_06958.TSPBoundaryPatch
public import Papers.arxiv_2109_06958.TSPUpperBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Analytical, Probabilistic, and Voronoi Helpers for the `0.915 + α` Upper Bound

This module collects the certified numerical lower bound for `(1 - λ*) * ξ_{λ*}`, strong-law and
a.a.s. probability utilities, and the deterministic Voronoi grid-patching bound (proving
Bompadre–Dror–Orlin Lemma 15 from scratch) used in `UpperBoundRatio.lean`.

## Main definitions

- `lamStar`: explicit parameter `1 - exp(-(99 / 100)²)` achieving
  `(1 - lamStar) * xi lamStar > 0.078674`.
- `expNegPoly`: Taylor partial sum `∑_{k < m} (-x)^k / k!` for `exp (-x)`.
- `openUnitSquare`: half-open unit square `[0, 1)² ⊆ ℝ²`.

## Main results

- `expNegPoly_bounds`: alternating Taylor bounds on `Real.exp (-x)` for `x ≥ 0`.
- `lamStar_xi_lower_bound`: certified rational lower bound
  `78674 / 1000000 < (1 - lamStar) * xi lamStar` and
  `1 - (1 - lamStar) * xi lamStar / betaUpper < 915 / 1000`.
- `eventAAS_of_ae_eventually`: almost-sure eventual occurrence implies `EventAAS`.
- `ae_tendsto_nnDist_avg`: strong law of large numbers for `nnDist (X i ω) S` with strictly
  positive limit `∫ p, nnDist p S ∂uniformMeasure unitSquare`.
- `multiDepot_voronoi_tsp_sum_le`: deterministic Voronoi grid-patching upper bound on
  `∑_{O ∈ S} tspCost (insert O V_O)` uniformly over closest-depot assignments.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section UpperBoundHelpers

/-! ### 1. Certified numerical lower bound for `(1 - λ) * ξ_λ` -/

/-- Explicit parameter `λ* = 1 - exp(-(99 / 100)²)` used in Section 4.3 (`main.tex:843`),
achieving `(1 - λ*) * ξ_{λ*} > 0.078674`. -/
noncomputable def lamStar : ℝ :=
  1 - Real.exp (-((99 / 100 : ℝ) ^ 2))

theorem lamStar_eq : lamStar = 1 - Real.exp (-((99 / 100 : ℝ) ^ 2)) := by rw [lamStar]

theorem lamStar_pos : 0 < lamStar := by
  rw [lamStar_eq]
  have hlt : Real.exp (-((99 / 100 : ℝ) ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

theorem lamStar_lt_one : lamStar < 1 := by
  rw [lamStar_eq]
  linarith [Real.exp_pos (-((99 / 100 : ℝ) ^ 2))]

/-- Taylor partial sum `∑_{k < m} (-x)^k / k!` for `Real.exp (-x)`. -/
noncomputable def expNegPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-x) ^ k / (k.factorial : ℝ)

theorem expNegPoly_eq (m : ℕ) (x : ℝ) :
    expNegPoly m x = ∑ k ∈ Finset.range m, (-x) ^ k / (k.factorial : ℝ) := by rw [expNegPoly]

private theorem hasDerivAt_expNegPoly_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ expNegPoly (m + 1) t) (-expNegPoly m x) x := by
  have hfn : (fun t ↦ expNegPoly (m + 1) t) =
      fun t ↦ (∑ k ∈ Finset.range m, (-t) ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    funext t
    rw [expNegPoly_eq, Finset.sum_range_succ']
    simp
  rw [hfn, expNegPoly_eq]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range m, (-t) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range m, -((-x) ^ k / (k.factorial : ℝ))) x := by
    have hterm : ∀ k ∈ Finset.range m,
        HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (-((-x) ^ k / (k.factorial : ℝ))) x := by
      intro k _
      have h1 : HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (-x) ^ k * (-1)) x := by
        have hfn' : (fun t : ℝ ↦ (-t) ^ (k + 1)) = fun t ↦ (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) := by
          funext t; rw [neg_eq_neg_one_mul, mul_pow]
        rw [hfn']
        refine ((hasDerivAt_pow (k + 1) x).const_mul ((-1 : ℝ) ^ (k + 1))).congr_deriv ?_
        rw [Nat.add_sub_cancel, neg_eq_neg_one_mul, mul_pow, pow_succ]
        ring
      have h2 := h1.div_const ((k + 1).factorial : ℝ)
      refine h2.congr_deriv ?_
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hk1_ne, hfk_ne]
    exact HasDerivAt.fun_sum hterm
  have hadd := hsum.add (hasDerivAt_const x (1 : ℝ))
  refine hadd.congr_deriv ?_
  rw [add_zero, Finset.sum_neg_distrib]

/-- Alternating Taylor bounds on `Real.exp (-x)` for `x ≥ 0`: even partial sums lower-bound
`Real.exp (-x)` and odd partial sums upper-bound `Real.exp (-x)`. -/
theorem expNegPoly_bounds (m : ℕ) :
    (∀ x : ℝ, 0 ≤ x → expNegPoly (2 * m) x ≤ Real.exp (-x)) ∧
    (∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ expNegPoly (2 * m + 1) x) := by
  induction m with
  | zero =>
    refine ⟨fun x _ ↦ by simp [expNegPoly, (Real.exp_pos _).le], fun x hx ↦ ?_⟩
    simp only [mul_zero, zero_add, expNegPoly, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ m ih =>
    have hstep_lo : ∀ x : ℝ, 0 ≤ x → expNegPoly (2 * m + 2) x ≤ Real.exp (-x) := by
      intro x hx
      let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - expNegPoly (2 * m + 2) t
      have hf_deriv : ∀ t : ℝ, HasDerivAt f (expNegPoly (2 * m + 1) t - Real.exp (-t)) t := by
        intro t
        have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have hp := hasDerivAt_expNegPoly_succ (2 * m + 1) t
        refine (he.sub hp).congr_deriv ?_
        ring
      have hcont : Continuous (fun t ↦ expNegPoly (2 * m + 1) t - Real.exp (-t)) := by
        unfold expNegPoly; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hf_deriv t) (hcont.intervalIntegrable 0 x)
      have hf0 : f 0 = 0 := by
        dsimp only [f, expNegPoly]
        rw [Finset.sum_range_succ']
        simp only [neg_zero, Real.exp_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        have hzero : ∑ k ∈ Finset.range (2 * m + 1),
            (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)]
        rw [hzero]; ring
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (expNegPoly (2 * m + 1) t - Real.exp (-t)) :=
        intervalIntegral.integral_nonneg hx fun t ht ↦ sub_nonneg.mpr (ih.2 t ht.1)
      have hfx : 0 ≤ f x := by linarith [hftc, hf0, hnn]
      dsimp only [f] at hfx
      linarith
    have hstep_hi : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ expNegPoly (2 * m + 3) x := by
      intro x hx
      let f : ℝ → ℝ := fun t ↦ expNegPoly (2 * m + 3) t - Real.exp (-t)
      have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp (-t) - expNegPoly (2 * m + 2) t) t := by
        intro t
        have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have hp := hasDerivAt_expNegPoly_succ (2 * m + 2) t
        refine (hp.sub he).congr_deriv ?_
        ring
      have hcont : Continuous (fun t ↦ Real.exp (-t) - expNegPoly (2 * m + 2) t) := by
        unfold expNegPoly; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hf_deriv t) (hcont.intervalIntegrable 0 x)
      have hf0 : f 0 = 0 := by
        dsimp only [f, expNegPoly]
        rw [Finset.sum_range_succ']
        simp only [neg_zero, Real.exp_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        have hzero : ∑ k ∈ Finset.range (2 * m + 2),
            (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)]
        rw [hzero]; ring
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp (-t) - expNegPoly (2 * m + 2) t) :=
        intervalIntegral.integral_nonneg hx fun t ht ↦ sub_nonneg.mpr (hstep_lo t ht.1)
      have hfx : 0 ≤ f x := by linarith [hftc, hf0, hnn]
      dsimp only [f] at hfx
      linarith
    exact ⟨by simpa [Nat.mul_add] using hstep_lo,
      by simpa [Nat.mul_add, Nat.add_assoc] using hstep_hi⟩

private theorem intervalIntegral_sum_range {a b : ℝ} (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k < n, Continuous (f k)) :
    (∫ t in a..b, ∑ k ∈ Finset.range n, f k t) =
      ∑ k ∈ Finset.range n, ∫ t in a..b, f k t := by
  have hcont_sum : ∀ m ≤ n, Continuous (fun t ↦ ∑ k ∈ Finset.range m, f k t) := by
    intro m
    induction m with
    | zero => intro _; simpa using continuous_const
    | succ m ih =>
      intro hm
      have hfn : (fun t ↦ ∑ k ∈ Finset.range (m + 1), f k t) =
          fun t ↦ (∑ k ∈ Finset.range m, f k t) + f m t := by
        funext t; exact Finset.sum_range_succ (fun k ↦ f k t) m
      rw [hfn]
      exact (ih (by omega)).add (hf m (by omega))
  induction n with
  | zero => simp
  | succ n ih =>
    have hfun : (fun t ↦ ∑ k ∈ Finset.range (n + 1), f k t) =
        fun t ↦ (∑ k ∈ Finset.range n, f k t) + f n t := by
      funext t; exact Finset.sum_range_succ (fun k ↦ f k t) n
    have hc1 : Continuous (fun t ↦ ∑ k ∈ Finset.range n, f k t) :=
      hcont_sum n (Nat.le_succ n)
    have hc2 : Continuous (f n) := hf n (Nat.lt_succ_self n)
    rw [hfun,
      intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
      ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) (fun m hm ↦ hcont_sum m (by omega)),
      Finset.sum_range_succ]

private theorem xi_lamStar_eq_integral :
    xi lamStar =
      (1 / Real.sqrt Real.pi) *
        ∫ t in (0 : ℝ)..(99 / 100 : ℝ), 2 * t ^ 2 * Real.exp (-t ^ 2) := by
  have hu0 : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have h1m : 1 - lamStar = Real.exp (-((99 / 100 : ℝ) ^ 2)) := by rw [lamStar_eq]; ring
  have hlog : Real.log (1 / (1 - lamStar)) = (99 / 100 : ℝ) ^ 2 := by
    rw [h1m, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hsq_u : Real.sqrt (Real.log (1 / (1 - lamStar))) = 99 / 100 := by
    rw [hlog, Real.sqrt_sq hu0]
  have hsq_pi : Real.sqrt ((1 / Real.pi) * Real.log (1 / (1 - lamStar))) =
      (99 / 100 : ℝ) / Real.sqrt Real.pi := by
    rw [hlog, Real.sqrt_mul (by positivity), Real.sqrt_sq hu0, one_div, Real.sqrt_inv]
    ring
  rw [xi_eq, hsq_u, hsq_pi, h1m]
  let G : ℝ → ℝ := fun t ↦
    (1 / 2) * TauCeti.Real.erf t - t * Real.exp (-t ^ 2) / Real.sqrt Real.pi
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ t : ℝ,
      HasDerivAt G ((1 / Real.sqrt Real.pi) * (2 * t ^ 2 * Real.exp (-t ^ 2))) t := by
    intro t
    have herf := (TauCeti.Real.hasDerivAt_erf t).const_mul (1 / 2)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-(2 * t) * Real.exp (-t ^ 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) * u ^ 2) ((-1 : ℝ) * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (-1 : ℝ)
      have h2 : (fun u : ℝ ↦ Real.exp ((-1 : ℝ) * u ^ 2)) = fun u ↦ Real.exp (-u ^ 2) := by
        funext u; congr 1; ring
      have h3 := h1.exp.congr_deriv (by rw [neg_one_mul]; ring :
        Real.exp ((-1 : ℝ) * t ^ 2) * ((-1 : ℝ) * (2 * t)) = -(2 * t) * Real.exp (-t ^ 2))
      rwa [h2] at h3
    have hprod := ((hasDerivAt_id t).mul hexp).div_const (Real.sqrt Real.pi)
    refine (herf.sub hprod).congr_deriv ?_
    simp only [id_eq]
    field_simp [hpi_ne]
    ring
  have hcont : Continuous (fun t : ℝ ↦ (1 / Real.sqrt Real.pi) * (2 * t ^ 2 * Real.exp (-t ^ 2))) :=
    by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 (99 / 100 : ℝ))
  have hG0 : G 0 = 0 := by simp [G, TauCeti.Real.erf_zero]
  rw [← intervalIntegral.integral_const_mul, hftc, hG0, sub_zero]
  dsimp only [G]
  ring

/-- Certified rational lower bound `(1 - lamStar) * xi lamStar > 0.078674` (`main.tex:843`),
proving `1 - (1 - lamStar) * xi lamStar / betaUpper < 0.915`. -/
theorem lamStar_xi_lower_bound :
    (78674 / 1000000 : ℝ) < (1 - lamStar) * xi lamStar ∧
    1 - (1 - lamStar) * xi lamStar / betaUpper < (915 / 1000 : ℝ) := by
  have hu0 : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have h1m : 1 - lamStar = Real.exp (-((99 / 100 : ℝ) ^ 2)) := by rw [lamStar_eq]; ring
  have he_lb : expNegPoly 10 ((99 / 100 : ℝ) ^ 2) ≤ 1 - lamStar := by
    rw [h1m]
    exact (expNegPoly_bounds 5).1 ((99 / 100 : ℝ) ^ 2) (by norm_num)
  have hint_lb :
      (∫ t in (0 : ℝ)..(99 / 100 : ℝ), 2 * t ^ 2 * expNegPoly 10 (t ^ 2)) ≤
      ∫ t in (0 : ℝ)..(99 / 100 : ℝ), 2 * t ^ 2 * Real.exp (-t ^ 2) := by
    have hc1 : Continuous (fun t : ℝ ↦ 2 * t ^ 2 * expNegPoly 10 (t ^ 2)) := by
      unfold expNegPoly; fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ 2 * t ^ 2 * Real.exp (-t ^ 2)) := by fun_prop
    exact intervalIntegral.integral_mono_on hu0 (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun t _ ↦
        mul_le_mul_of_nonneg_left ((expNegPoly_bounds 5).1 (t ^ 2) (sq_nonneg t)) (by positivity)
  have hint_eval :
      (∫ t in (0 : ℝ)..(99 / 100 : ℝ), 2 * t ^ 2 * expNegPoly 10 (t ^ 2)) =
        ∑ k ∈ Finset.range 10,
          (-1 : ℝ) ^ k / (k.factorial : ℝ) *
            (2 * (99 / 100 : ℝ) ^ (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ)) := by
    have hrew : (fun t : ℝ ↦ 2 * t ^ 2 * expNegPoly 10 (t ^ 2)) =
        fun t ↦ ∑ k ∈ Finset.range 10,
          ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (2 * t ^ (2 * k + 2)) := by
      funext t
      unfold expNegPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      ring
    rw [hrew, intervalIntegral_sum_range 10 _ (fun k _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hcast : ((2 * k + 2 : ℕ) : ℝ) + 1 = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    ring
  have hsqrt_pi_lt : Real.sqrt Real.pi < (1772454 / 1000000 : ℝ) := by
    have hsq : Real.pi < (1772454 / 1000000 : ℝ) ^ 2 := by
      have hpi := Real.pi_lt_d6
      linarith [show (3.141593 : ℝ) < (1772454 / 1000000 : ℝ) ^ 2 by norm_num]
    have h1 := Real.sqrt_lt_sqrt (le_of_lt Real.pi_pos) hsq
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hpoly_val :
      (375273 / 1000000 : ℝ) < expNegPoly 10 ((99 / 100 : ℝ) ^ 2) := by
    unfold expNegPoly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hint_val :
      (371587 / 1000000 : ℝ) <
        ∑ k ∈ Finset.range 10,
          (-1 : ℝ) ^ k / (k.factorial : ℝ) *
            (2 * (99 / 100 : ℝ) ^ (2 * k + 3) / ((2 * k + 3 : ℕ) : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have h1m_gt : (375273 / 1000000 : ℝ) < 1 - lamStar := lt_of_lt_of_le hpoly_val he_lb
  have hint_gt : (371587 / 1000000 : ℝ) <
      ∫ t in (0 : ℝ)..(99 / 100 : ℝ), 2 * t ^ 2 * Real.exp (-t ^ 2) :=
    lt_of_lt_of_le (hint_eval ▸ hint_val) hint_lb
  have hxi_gt :
      (371587 / 1000000 : ℝ) / (1772454 / 1000000 : ℝ) < xi lamStar := by
    rw [xi_lamStar_eq_integral, one_div_mul_eq_div]
    calc (371587 / 1000000 : ℝ) / (1772454 / 1000000 : ℝ)
        < (371587 / 1000000 : ℝ) / Real.sqrt Real.pi :=
          div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos) hsqrt_pi_lt
      _ < (∫ t in (0 : ℝ)..(99 / 100 : ℝ), 2 * t ^ 2 * Real.exp (-t ^ 2)) / Real.sqrt Real.pi :=
          div_lt_div_of_pos_right hint_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hprod_gt : (78674 / 1000000 : ℝ) < (1 - lamStar) * xi lamStar := by
    have hnum : (78674 / 1000000 : ℝ) <
        (375273 / 1000000 : ℝ) * ((371587 / 1000000 : ℝ) / (1772454 / 1000000 : ℝ)) := by norm_num
    have hmul : (375273 / 1000000 : ℝ) * ((371587 / 1000000 : ℝ) / (1772454 / 1000000 : ℝ)) <
        (1 - lamStar) * xi lamStar :=
      mul_lt_mul'' h1m_gt hxi_gt (by norm_num) (by norm_num)
    exact lt_trans hnum hmul
  refine ⟨hprod_gt, ?_⟩
  rw [betaUpper_eq]
  have hdiv : (78674 / 1000000 : ℝ) / (0.92117 : ℝ) <
      (1 - lamStar) * xi lamStar / (0.92117 : ℝ) :=
    div_lt_div_of_pos_right hprod_gt (by norm_num)
  linarith [show (85 / 1000 : ℝ) < (78674 / 1000000 : ℝ) / (0.92117 : ℝ) by norm_num]

/-! ### 2. Probability helpers: a.e. eventual events, `[0, 1)²`, and `nnDist` SLLN -/

/-- Almost-sure eventual occurrence implies `EventAAS`, with no measurability hypothesis on `E`. -/
theorem eventAAS_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ E n) :
    EventAAS P E := by
  rw [eventAAS_iff]
  let A : ℕ → Set Ω := fun N ↦ ⋂ n ≥ N, E n
  have hmono : Monotone A := fun N₁ N₂ hle ω hω ↦ by
    simp only [A, Set.mem_iInter] at hω ⊢
    exact fun n hn ↦ hω n (le_trans hle hn)
  have hunion_eq : (⋃ N : ℕ, A N) = { ω | ∀ᶠ n in atTop, ω ∈ E n } := by
    ext ω
    simp only [A, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, Filter.eventually_atTop]
  have hcompl_zero : P (⋃ N : ℕ, A N)ᶜ = 0 := by
    rw [hunion_eq]
    exact ae_iff.mp h
  have hunion_one : P (⋃ N : ℕ, A N) = 1 := by
    apply le_antisymm prob_le_one
    have h1 : P Set.univ ≤ P (⋃ N : ℕ, A N) + P (⋃ N : ℕ, A N)ᶜ := by
      have hu : (Set.univ : Set Ω) = (⋃ N : ℕ, A N) ∪ (⋃ N : ℕ, A N)ᶜ :=
        (Set.union_compl_self _).symm
      rw [hu]
      exact measure_union_le _ _
    rw [measure_univ, hcompl_zero, add_zero] at h1
    exact h1
  have htend_enn : Tendsto (fun N ↦ P (A N)) atTop (𝓝 1) := by
    rw [← hunion_one]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have htend_real : Tendsto (fun N ↦ P.real (A N)) atTop (𝓝 1) := by
    have hcont : ContinuousAt ENNReal.toReal (1 : ℝ≥0∞) :=
      ENNReal.continuousAt_toReal ENNReal.one_ne_top
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
      hcont.tendsto.comp htend_enn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend_real tendsto_const_nhds
    (fun n ↦ measureReal_mono (fun ω hω ↦ by
      simp only [A, Set.mem_iInter] at hω; exact hω n le_rfl) (measure_ne_top P _))
    (fun n ↦ measureReal_le_one P (E n))

/-- Intersecting an a.a.s. event sequence with a probability-1 constant event preserves `EventAAS`.
-/
theorem EventAAS.inter_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {Ω₀ : Set Ω}
    (hE : EventAAS P E) (hΩ₀ : ∀ᵐ ω ∂P, ω ∈ Ω₀) :
    EventAAS P (fun n ↦ E n ∩ Ω₀) := by
  have hnull : NullMeasurableSet Ω₀ P := by
    have hc : P Ω₀ᶜ = 0 := ae_iff.mp hΩ₀
    simpa only [compl_compl] using (NullMeasurableSet.of_null hc).compl
  have hconst : EventAAS P (fun _ ↦ Ω₀) :=
    eventAAS_of_ae_eventually (by
      filter_upwards [hΩ₀] with ω hω
      exact Eventually.of_forall fun _ ↦ hω)
  exact hE.inter₀ hconst (fun _ ↦ hnull)

/-- Half-open unit square `[0, 1)² ⊆ ℝ²`. -/
def openUnitSquare : Set Plane :=
  { p | p 0 ∈ Set.Ico (0 : ℝ) 1 ∧ p 1 ∈ Set.Ico (0 : ℝ) 1 }

theorem mem_openUnitSquare_iff {p : Plane} :
    p ∈ openUnitSquare ↔ p 0 ∈ Set.Ico (0 : ℝ) 1 ∧ p 1 ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

theorem openUnitSquare_subset_unitSquare : openUnitSquare ⊆ unitSquare :=
  fun _ hp ↦ mem_unitSquare_iff.mpr ⟨⟨hp.1.1, le_of_lt hp.1.2⟩, ⟨hp.2.1, le_of_lt hp.2.2⟩⟩

theorem measurableSet_openUnitSquare : MeasurableSet openUnitSquare := by
  have h0 : Measurable (fun p : Plane ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun p : Plane ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (h0 measurableSet_Ico).inter (h1 measurableSet_Ico)

/-- Almost surely every i.i.d. uniform point on `[0, 1]²` lies in `[0, 1)²`. -/
theorem ae_mem_openUnitSquare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ openUnitSquare := by
  have hLaw := (isUniformIID_iff.mp hX).2.2
  refine ae_all_iff.mpr fun i ↦ ?_
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_ho : uRect.halfOpen = openUnitSquare := by
    ext p; simp [uRect, Rect.mem_halfOpen_iff, mem_openUnitSquare_iff]
  have hu_to : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  have hzero : uniformMeasure unitSquare openUnitSquareᶜ = 0 := by
    rw [uniformMeasure_unitSquare, Measure.restrict_apply measurableSet_openUnitSquare.compl]
    have hdiff : openUnitSquareᶜ ∩ unitSquare = uRect.toSet \ uRect.halfOpen := by
      rw [hu_ho, hu_to, Set.sdiff_eq, Set.inter_comm]
    rw [hdiff, measure_sdiff uRect.halfOpen_subset_toSet
      uRect.measurableSet_halfOpen.nullMeasurableSet
      (by rw [uRect.volume_halfOpen]; exact ENNReal.ofReal_ne_top),
      uRect.volume_toSet, uRect.volume_halfOpen, tsub_self]
  rw [ae_iff]
  change P ((X i) ⁻¹' openUnitSquareᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (hLaw i).aemeasurable
    measurableSet_openUnitSquare.compl, (hLaw i).map_eq]
  exact hzero

/-- Continuity of `p ↦ nnDist p S` for any nonempty finite set `S ⊆ ℝ²`. -/
theorem continuous_nnDist_right {S : Finset Plane} (hS : S.Nonempty) :
    Continuous (fun p : Plane ↦ nnDist p S) := by
  have hcont_inf : ∀ (T : Finset Plane) (hT : T.Nonempty),
      Continuous (fun p : Plane ↦ T.inf' hT (fun q ↦ dist p q)) := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton O =>
      simpa using (continuous_id.dist continuous_const)
    | cons O T' hOT hT' ih =>
      have hfun : (fun p : Plane ↦ (Finset.cons O T' hOT).inf' (Finset.cons_nonempty hOT)
          (fun q ↦ dist p q)) = fun p ↦ min (dist p O) (T'.inf' hT' (fun q ↦ dist p q)) := by
        funext p
        exact Finset.inf'_cons (f := fun q : Plane ↦ dist p q) hT'
      rw [hfun]
      exact (continuous_id.dist continuous_const).min ih
  have heq : (fun p : Plane ↦ nnDist p S) = fun p ↦ S.inf' hS (fun O ↦ dist p O) := by
    funext p
    exact nnDist_eq_inf' hS
  rw [heq]
  exact hcont_inf S hS

/-- Strict positivity of the expected distance to any nonempty finite depot set `S ⊆ ℝ²` for a
uniform random point in `[0, 1]²`. -/
theorem integral_nnDist_pos {S : Finset Plane} (hS : S.Nonempty) :
    0 < ∫ p, nnDist p S ∂uniformMeasure unitSquare := by
  have hScard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set r : ℝ := 1 / (4 * Real.sqrt (S.card : ℝ))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let box (O : Plane) : Rect :=
    ⟨O 0 - r, 2 * r, O 1 - r, 2 * r, by linarith, by linarith⟩
  let G : Set Plane := { p ∈ unitSquare | r ≤ nnDist p S }
  have hG_meas : MeasurableSet G :=
    measurableSet_unitSquare.inter
      (measurableSet_le measurable_const (continuous_nnDist_right hS).measurable)
  have hG_sub : G ⊆ unitSquare := fun _ hp ↦ hp.1
  have hcov : unitSquare ⊆ G ∪ ⋃ O ∈ S, (box O).toSet := by
    intro p hpU
    by_cases hG : r ≤ nnDist p S
    · exact Or.inl ⟨hpU, hG⟩
    · push Not at hG
      obtain ⟨O, hOS, hOeq⟩ := exists_mem_nnDist_eq (x := p) hS
      have hdp : dist p O < r := by rw [hOeq]; exact hG
      refine Or.inr (Set.mem_biUnion hOS ?_)
      rw [Rect.mem_toSet_iff]
      have h0 : |p 0 - O 0| ≤ r := (abs_sub_le_dist_plane p O 0).trans (le_of_lt hdp)
      have h1 : |p 1 - O 1| ≤ r := (abs_sub_le_dist_plane p O 1).trans (le_of_lt hdp)
      simp only [box, Set.mem_Icc]
      exact ⟨⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩,
        ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩
  have hvol_union : volume (⋃ O ∈ S, (box O).toSet) ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    calc volume (⋃ O ∈ S, (box O).toSet)
        ≤ ∑ O ∈ S, volume (box O).toSet := measure_biUnion_finset_le S _
      _ = ∑ _O ∈ S, ENNReal.ofReal (4 * r ^ 2) := by
          refine Finset.sum_congr rfl fun O _ ↦ ?_
          rw [(box O).volume_toSet, Rect.area_eq]
          simp only [box]
          congr 1; ring
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (4 * r ^ 2) := by simp
      _ = ENNReal.ofReal ((S.card : ℝ) * (4 * r ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (1 / 4 : ℝ) := by
          congr 1
          dsimp only [r]
          rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hScard)]
          field_simp [hScard.ne']
  have hvol_G : ENNReal.ofReal (3 / 4 : ℝ) ≤ volume G := by
    have h1 : volume unitSquare ≤ volume G + volume (⋃ O ∈ S, (box O).toSet) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [volume_unitSquare] at h1
    have h2 : (1 : ℝ≥0∞) ≤ volume G + ENNReal.ofReal (1 / 4 : ℝ) :=
      h1.trans (add_le_add le_rfl hvol_union)
    have h3 : (1 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [h3] at h2
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  have hint_cont : Integrable (fun p ↦ nnDist p S) (uniformMeasure unitSquare) := by
    have ⟨O₀, hO₀⟩ := hS
    refine Integrable.of_bound (continuous_nnDist_right hS).aestronglyMeasurable
      (dist O₀ 0 + 2) ?_
    rw [ae_iff, uniformMeasure_unitSquare, Measure.restrict_apply' measurableSet_unitSquare]
    have hsub : { p | ¬ ‖nnDist p S‖ ≤ dist O₀ 0 + 2 } ∩ unitSquare = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn hp
      apply hn
      rw [Real.norm_of_nonneg (nnDist_nonneg p S)]
      have h1 : nnDist p S ≤ dist p O₀ := nnDist_le_dist hO₀
      have h2 : dist p O₀ ≤ dist p 0 + dist 0 O₀ := dist_triangle p 0 O₀
      have h3 : dist p 0 ≤ 2 := by
        have h0p := dist_plane_le_l1 p 0
        rw [mem_unitSquare_iff] at hp
        simp only [PiLp.zero_apply, sub_zero] at h0p
        rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1] at h0p
        linarith [hp.1.2, hp.2.2]
      rw [dist_comm 0 O₀] at h2
      linarith
    rw [hsub, measure_empty]
  have hle_int :
      (∫ p, G.indicator (fun _ ↦ r) p ∂uniformMeasure unitSquare) ≤
      ∫ p, nnDist p S ∂uniformMeasure unitSquare := by
    refine integral_mono ((integrable_const r).indicator hG_meas) hint_cont fun p ↦ ?_
    by_cases hp : p ∈ G
    · rw [Set.indicator_of_mem hp]; exact hp.2
    · rw [Set.indicator_of_notMem hp]; exact nnDist_nonneg p S
  have hlhs : ∫ p, G.indicator (fun _ ↦ r) p ∂uniformMeasure unitSquare =
      (uniformMeasure unitSquare).real G * r := by
    rw [integral_indicator_const _ hG_meas, smul_eq_mul]
  have huG : (3 / 4 : ℝ) ≤ (uniformMeasure unitSquare).real G := by
    rw [measureReal_def, uniformMeasure_unitSquare, Measure.restrict_apply hG_meas,
      Set.inter_eq_left.mpr hG_sub]
    have hG_fin : volume G ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono hG_sub)
        (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)).ne
    have hto := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hG_fin).mpr hvol_G
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hto
  have hpos : 0 < (3 / 4 : ℝ) * r := by positivity
  linarith [mul_le_mul_of_nonneg_right huG (le_of_lt hr_pos)]

/-- Strong law of large numbers for `nnDist (X i ω) S` under i.i.d. uniform sampling on `[0, 1]²`.
-/
theorem ae_tendsto_nnDist_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {S : Finset Plane} (hS : S.Nonempty) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, nnDist (X i ω) S) / (n : ℝ))
      atTop (𝓝 (∫ p, nnDist p S ∂uniformMeasure unitSquare)) := by
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hInd : iIndepFun X P := (isUniformIID_iff.mp hX).2.1
  have hLaw := (isUniformIID_iff.mp hX).2.2
  have hf_meas : Measurable (fun p ↦ nnDist p S) := (continuous_nnDist_right hS).measurable
  let Y : ℕ → Ω → ℝ := fun i ω ↦ nnDist (X i ω) S
  have hY_law : ∀ i, HasLaw (Y i) ((uniformMeasure unitSquare).map (fun p ↦ nnDist p S)) P := by
    intro i
    refine ⟨hf_meas.comp_aemeasurable (hLaw i).aemeasurable, ?_⟩
    change P.map ((fun p ↦ nnDist p S) ∘ X i) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable (hLaw i).aemeasurable,
      (hLaw i).map_eq]
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    ⟨(hY_law i).aemeasurable, (hY_law 0).aemeasurable, by rw [(hY_law i).map_eq, (hY_law 0).map_eq]⟩
  have hindep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P) := fun i j hij ↦
    (hInd.indepFun hij).comp hf_meas hf_meas
  obtain ⟨O₀, hO₀⟩ := hS
  have hY0_int : Integrable (Y 0) P := by
    have hbdd : ∀ᵐ ω ∂P, ‖Y 0 ω‖ ≤ dist O₀ 0 + 2 := by
      filter_upwards [ae_mem_openUnitSquare hX] with ω hω
      have hp := openUnitSquare_subset_unitSquare (hω 0)
      dsimp only [Y]
      rw [Real.norm_of_nonneg (nnDist_nonneg _ S)]
      have h1 : nnDist (X 0 ω) S ≤ dist (X 0 ω) O₀ := nnDist_le_dist hO₀
      have h2 := dist_triangle (X 0 ω) 0 O₀
      have h3 : dist (X 0 ω) 0 ≤ 2 := by
        have h0p := dist_plane_le_l1 (X 0 ω) 0
        rw [mem_unitSquare_iff] at hp
        simp only [PiLp.zero_apply, sub_zero] at h0p
        rw [abs_of_nonneg hp.1.1, abs_of_nonneg hp.2.1] at h0p
        linarith [hp.1.2, hp.2.2]
      rw [dist_comm 0 O₀] at h2
      linarith
    exact Integrable.of_bound (hY_law 0).aemeasurable.aestronglyMeasurable (dist O₀ 0 + 2) hbdd
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY0_int hindep hident
  have hmean : ∫ ω, Y 0 ω ∂P = ∫ p, nnDist p S ∂uniformMeasure unitSquare := by
    change ∫ ω, nnDist (X 0 ω) S ∂P = _
    rw [← (hLaw 0).map_eq,
      integral_map (hLaw 0).aemeasurable hf_meas.aestronglyMeasurable]
  rwa [hmean] at hslln

/-! ### 3. Deterministic Voronoi grid-patching bound (Bompadre–Dror–Orlin Lemma 15) -/

private noncomputable def gridCenter (m : ℕ) (i j : Fin m) : Plane :=
  WithLp.toLp 2 ![((i.val : ℝ) + 1 / 2) / (m : ℝ), ((j.val : ℝ) + 1 / 2) / (m : ℝ)]

private theorem dist_gridCenter_le {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) {p : Plane}
    (hp : p ∈ (gridRect m i j).toSet) :
    dist (gridCenter m i j) p ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Rect.mem_toSet_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hp
  simp only [Set.mem_Icc] at hp
  have hx : |gridCenter m i j 0 - p 0| ≤ 1 / (2 * (m : ℝ)) := by
    have hc0 : gridCenter m i j 0 = ((i.val : ℝ) + 1 / 2) / (m : ℝ) := rfl
    rw [hc0, abs_le]
    have h1 : ((i.val : ℝ) + 1 / 2) / (m : ℝ) - (i.val : ℝ) / (m : ℝ) = 1 / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    have h2 : ((i.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) - ((i.val : ℝ) + 1 / 2) / (m : ℝ) =
        1 / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    constructor <;> linarith [hp.1.1, hp.1.2]
  have hy : |gridCenter m i j 1 - p 1| ≤ 1 / (2 * (m : ℝ)) := by
    have hc1 : gridCenter m i j 1 = ((j.val : ℝ) + 1 / 2) / (m : ℝ) := rfl
    rw [hc1, abs_le]
    have h1 : ((j.val : ℝ) + 1 / 2) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    have h2 : ((j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ)) - ((j.val : ℝ) + 1 / 2) / (m : ℝ) =
        1 / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    constructor <;> linarith [hp.2.1, hp.2.2]
  have h1 := dist_plane_le_l1 (gridCenter m i j) p
  have hsum : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']; ring
  linarith

private theorem gridCenter_mem_unitSquare {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) :
    gridCenter m i j ∈ unitSquare := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [mem_unitSquare_iff]
  have h1 : ∀ a : Fin m, ((a.val : ℝ) + 1 / 2) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
    have ha : (a.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast a.isLt
    exact ⟨by positivity, (div_le_one hm_pos).mpr (by linarith)⟩
  exact ⟨h1 i, h1 j⟩

private theorem mem_gridRect_halfOpen_of_mem_openUnitSquare {m : ℕ} (hm : 1 ≤ m)
    {p : Plane} (hp : p ∈ openUnitSquare) :
    p ∈ (gridRect m (gridCellIdx m hm (p 0)) (gridCellIdx m hm (p 1))).halfOpen := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [mem_openUnitSquare_iff] at hp
  rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h]
  have hcoord : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      ((gridCellIdx m hm x).val : ℝ) / (m : ℝ) ≤ x ∧
      x < ((gridCellIdx m hm x).val : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
    intro x hx
    have hfl : ⌊x * (m : ℝ)⌋₊ < m := by
      rw [Nat.floor_lt (mul_nonneg hx.1 (le_of_lt hm_pos))]; nlinarith [hx.2]
    have hval : (gridCellIdx m hm x).val = ⌊x * (m : ℝ)⌋₊ := by
      rw [gridCellIdx_val]; exact Nat.min_eq_right (by omega)
    rw [hval]
    refine ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (mul_nonneg hx.1 (le_of_lt hm_pos))), ?_⟩
    rw [← add_div, lt_div_iff₀ hm_pos]
    exact Nat.lt_floor_add_one _
  exact ⟨hcoord (p 0) hp.1, hcoord (p 1) hp.2⟩

private theorem card_fin_prod_le_of_fiber {m K : ℕ} (B : Finset (Fin m × Fin m))
    (f : Fin m × Fin m → Fin m) (hfib : ∀ t : Fin m, (B.filter (fun c ↦ f c = t)).card ≤ K) :
    B.card ≤ K * m := by
  have hsum : B.card = ∑ t : Fin m, (B.filter (fun c ↦ f c = t)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := B)
      (t := (Finset.univ : Finset (Fin m))) (fun _ _ ↦ Finset.mem_univ _)
    exact h1
  rw [hsum]
  calc ∑ t : Fin m, (B.filter (fun c ↦ f c = t)).card
      ≤ ∑ _t : Fin m, K := Finset.sum_le_sum fun t _ ↦ hfib t
    _ = m * K := by simp
    _ = K * m := Nat.mul_comm _ _

private theorem card_pairBdry_le {O₁ O₂ : Plane} (hne : O₁ ≠ O₂) {m : ℕ} (hm : 1 ≤ m) :
    let B : Finset (Fin m × Fin m) :=
      Finset.univ.filter fun c ↦
        |dist O₁ (gridCenter m c.1 c.2) - dist O₂ (gridCenter m c.1 c.2)| ≤ 2 / (m : ℝ)
    (B.card : ℝ) ≤
      ((Nat.floor (8 * max (dist O₁ 0 + 2) (dist O₂ 0 + 2) / dist O₁ O₂) + 1 : ℕ) : ℝ) *
        (m : ℝ) := by
  classical
  intro B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set d : ℝ := dist O₁ O₂
  have hd_pos : 0 < d := dist_pos.mpr hne
  set M : ℝ := max (dist O₁ 0 + 2) (dist O₂ 0 + 2)
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  set L : ℕ := Nat.floor (8 * M / d)
  set a : ℝ := 2 * (O₂ 0 - O₁ 0)
  set b : ℝ := 2 * (O₂ 1 - O₁ 1)
  set c₀ : ℝ := O₁ 0 ^ 2 + O₁ 1 ^ 2 - (O₂ 0 ^ 2 + O₂ 1 ^ 2)
  have hdist_sq_eq : ∀ q : Plane,
      dist O₁ q ^ 2 - dist O₂ q ^ 2 = a * q 0 + b * q 1 + c₀ := fun q ↦ by
    have hsq : ∀ u : Plane, dist u q ^ 2 = (u 0 - q 0) ^ 2 + (u 1 - q 1) ^ 2 := fun u ↦ by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq O₁, hsq O₂]
    dsimp only [a, b, c₀]; ring
  have hlin_bd : ∀ c ∈ B, |a * gridCenter m c.1 c.2 0 + b * gridCenter m c.1 c.2 1 + c₀| ≤
      4 * M / (m : ℝ) := by
    intro c hc
    have hdiff : |dist O₁ (gridCenter m c.1 c.2) - dist O₂ (gridCenter m c.1 c.2)| ≤ 2 / (m : ℝ) :=
      (Finset.mem_filter.mp hc).2
    have hq_unit := gridCenter_mem_unitSquare hm c.1 c.2
    have hq0 : dist 0 (gridCenter m c.1 c.2) ≤ 2 := by
      have h0p := dist_plane_le_l1 0 (gridCenter m c.1 c.2)
      rw [mem_unitSquare_iff] at hq_unit
      have ha0 : |0 - gridCenter m c.1 c.2 0| = gridCenter m c.1 c.2 0 := by
        rw [zero_sub, abs_neg, abs_of_nonneg hq_unit.1.1]
      have ha1 : |0 - gridCenter m c.1 c.2 1| = gridCenter m c.1 c.2 1 := by
        rw [zero_sub, abs_neg, abs_of_nonneg hq_unit.2.1]
      simp only [PiLp.zero_apply] at h0p
      linarith [hq_unit.1.2, hq_unit.2.2]
    have hsum_le : dist O₁ (gridCenter m c.1 c.2) + dist O₂ (gridCenter m c.1 c.2) ≤ 2 * M := by
      have h1 : dist O₁ (gridCenter m c.1 c.2) ≤ M :=
        (dist_triangle O₁ 0 _).trans ((add_le_add le_rfl hq0).trans (le_max_left _ _))
      have h2 : dist O₂ (gridCenter m c.1 c.2) ≤ M :=
        (dist_triangle O₂ 0 _).trans ((add_le_add le_rfl hq0).trans (le_max_right _ _))
      linarith
    rw [← hdist_sq_eq (gridCenter m c.1 c.2)]
    have hfac : dist O₁ (gridCenter m c.1 c.2) ^ 2 - dist O₂ (gridCenter m c.1 c.2) ^ 2 =
        (dist O₁ (gridCenter m c.1 c.2) - dist O₂ (gridCenter m c.1 c.2)) *
        (dist O₁ (gridCenter m c.1 c.2) + dist O₂ (gridCenter m c.1 c.2)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    calc |dist O₁ (gridCenter m c.1 c.2) - dist O₂ (gridCenter m c.1 c.2)| *
            (dist O₁ (gridCenter m c.1 c.2) + dist O₂ (gridCenter m c.1 c.2))
        ≤ (2 / (m : ℝ)) * (2 * M) :=
          mul_le_mul hdiff hsum_le (add_nonneg dist_nonneg dist_nonneg) (by positivity)
      _ = 4 * M / (m : ℝ) := by ring
  have hnorm_ab : a ^ 2 + b ^ 2 = 4 * d ^ 2 := by
    have hsq : d ^ 2 = (O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2 := by
      dsimp only [d]
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    dsimp only [a, b]
    rw [hsq]; ring
  have hmax_ab : d ≤ |a| ∨ d ≤ |b| := by
    by_contra h
    push Not at h
    have ha2 : a ^ 2 < d ^ 2 := by
      rw [← sq_abs a]; exact sq_lt_sq' (by linarith [abs_nonneg a]) h.1
    have hb2 : b ^ 2 < d ^ 2 := by
      rw [← sq_abs b]; exact sq_lt_sq' (by linarith [abs_nonneg b]) h.2
    nlinarith [sq_pos_of_pos hd_pos]
  have hinterval_card : ∀ (S₀ : Finset (Fin m)),
      (∀ u ∈ S₀, ∀ v ∈ S₀, |(u.val : ℝ) - (v.val : ℝ)| ≤ 8 * M / d) →
      S₀.card ≤ L + 1 := by
    intro S₀ hdiam
    rcases S₀.eq_empty_or_nonempty with rfl | hneS
    · simp
    · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image S₀ (fun u : Fin m ↦ u.val) hneS
      have hsub : S₀.image Fin.val ⊆ Finset.Icc u₀.val (u₀.val + L) := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_Icc]
        refine ⟨hmin v hv, ?_⟩
        have h1 : (v.val : ℝ) - (u₀.val : ℝ) ≤ 8 * M / d := (abs_le.mp (hdiam v hv u₀ hu₀)).2
        have hnat : v.val - u₀.val ≤ L := by
          apply Nat.le_floor
          rw [Nat.cast_sub (hmin v hv)]
          exact h1
        omega
      calc S₀.card
          = (S₀.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc u₀.val (u₀.val + L)).card := Finset.card_le_card hsub
        _ = L + 1 := by rw [Nat.card_Icc]; omega
  rcases hmax_ab with ha_ge | hb_ge
  · have hle_nat : B.card ≤ (L + 1) * m := by
      refine card_fin_prod_le_of_fiber B Prod.snd fun j ↦ ?_
      have hinj : Set.InjOn Prod.fst (B.filter (fun c ↦ c.2 = j) : Set (Fin m × Fin m)) := by
        intro c₁ hc₁ c₂ hc₂ hEq
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        exact Prod.ext hEq (h1.trans h2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      refine hinterval_card _ fun i₁ hi₁ i₂ hi₂ ↦ ?_
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hi₂
      have h1 := hlin_bd c₁ (Finset.mem_filter.mp hc₁).1
      have h2 := hlin_bd c₂ (Finset.mem_filter.mp hc₂).1
      have hy_eq : c₁.2 = c₂.2 :=
        (Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm
      have hsub_eq : a * (gridCenter m c₁.1 c₁.2 0 - gridCenter m c₂.1 c₂.2 0) =
          (a * gridCenter m c₁.1 c₁.2 0 + b * gridCenter m c₁.1 c₁.2 1 + c₀) -
          (a * gridCenter m c₂.1 c₂.2 0 + b * gridCenter m c₂.1 c₂.2 1 + c₀) := by
        have hy : gridCenter m c₁.1 c₁.2 1 = gridCenter m c₂.1 c₂.2 1 := by
          change ((c₁.2.val : ℝ) + 1 / 2) / (m : ℝ) = ((c₂.2.val : ℝ) + 1 / 2) / (m : ℝ)
          rw [hy_eq]
        rw [hy]; ring
      have hsub_le : |a| * |((c₁.1.val : ℝ) - (c₂.1.val : ℝ)) / (m : ℝ)| ≤ 8 * M / (m : ℝ) := by
        have hdx : gridCenter m c₁.1 c₁.2 0 - gridCenter m c₂.1 c₂.2 0 =
            ((c₁.1.val : ℝ) - (c₂.1.val : ℝ)) / (m : ℝ) := by
          change ((c₁.1.val : ℝ) + 1 / 2) / (m : ℝ) - ((c₂.1.val : ℝ) + 1 / 2) / (m : ℝ) = _
          field_simp [hm_pos.ne']; ring
        rw [← hdx, ← abs_mul, hsub_eq]
        calc |(a * gridCenter m c₁.1 c₁.2 0 + b * gridCenter m c₁.1 c₁.2 1 + c₀) -
                (a * gridCenter m c₂.1 c₂.2 0 + b * gridCenter m c₂.1 c₂.2 1 + c₀)|
            ≤ |a * gridCenter m c₁.1 c₁.2 0 + b * gridCenter m c₁.1 c₁.2 1 + c₀| +
              |a * gridCenter m c₂.1 c₂.2 0 + b * gridCenter m c₂.1 c₂.2 1 + c₀| := abs_sub _ _
          _ ≤ 4 * M / (m : ℝ) + 4 * M / (m : ℝ) := add_le_add h1 h2
          _ = 8 * M / (m : ℝ) := by ring
      rw [abs_div, abs_of_pos hm_pos] at hsub_le
      have hmul : |a| * |(c₁.1.val : ℝ) - (c₂.1.val : ℝ)| ≤ 8 * M := by
        have := mul_le_mul_of_nonneg_right hsub_le (le_of_lt hm_pos)
        have hlhs : |a| * (|(c₁.1.val : ℝ) - (c₂.1.val : ℝ)| / (m : ℝ)) * (m : ℝ) =
            |a| * |(c₁.1.val : ℝ) - (c₂.1.val : ℝ)| := by field_simp [hm_pos.ne']
        have hrhs : 8 * M / (m : ℝ) * (m : ℝ) = 8 * M := div_mul_cancel₀ _ hm_pos.ne'
        linarith
      exact (le_div_iff₀ hd_pos).mpr (by
        linarith [mul_le_mul_of_nonneg_right ha_ge (abs_nonneg ((c₁.1.val : ℝ) - (c₂.1.val : ℝ)))])
    exact_mod_cast hle_nat
  · have hle_nat : B.card ≤ (L + 1) * m := by
      refine card_fin_prod_le_of_fiber B Prod.fst fun i ↦ ?_
      have hinj : Set.InjOn Prod.snd (B.filter (fun c ↦ c.1 = i) : Set (Fin m × Fin m)) := by
        intro c₁ hc₁ c₂ hc₂ hEq
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        exact Prod.ext (h1.trans h2.symm) hEq
      rw [← Finset.card_image_of_injOn hinj]
      refine hinterval_card _ fun j₁ hj₁ j₂ hj₂ ↦ ?_
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hj₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hj₂
      have h1 := hlin_bd c₁ (Finset.mem_filter.mp hc₁).1
      have h2 := hlin_bd c₂ (Finset.mem_filter.mp hc₂).1
      have hx_eq : c₁.1 = c₂.1 :=
        (Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm
      have hsub_eq : b * (gridCenter m c₁.1 c₁.2 1 - gridCenter m c₂.1 c₂.2 1) =
          (a * gridCenter m c₁.1 c₁.2 0 + b * gridCenter m c₁.1 c₁.2 1 + c₀) -
          (a * gridCenter m c₂.1 c₂.2 0 + b * gridCenter m c₂.1 c₂.2 1 + c₀) := by
        have hx : gridCenter m c₁.1 c₁.2 0 = gridCenter m c₂.1 c₂.2 0 := by
          change ((c₁.1.val : ℝ) + 1 / 2) / (m : ℝ) = ((c₂.1.val : ℝ) + 1 / 2) / (m : ℝ)
          rw [hx_eq]
        rw [hx]; ring
      have hsub_le : |b| * |((c₁.2.val : ℝ) - (c₂.2.val : ℝ)) / (m : ℝ)| ≤ 8 * M / (m : ℝ) := by
        have hdy : gridCenter m c₁.1 c₁.2 1 - gridCenter m c₂.1 c₂.2 1 =
            ((c₁.2.val : ℝ) - (c₂.2.val : ℝ)) / (m : ℝ) := by
          change ((c₁.2.val : ℝ) + 1 / 2) / (m : ℝ) - ((c₂.2.val : ℝ) + 1 / 2) / (m : ℝ) = _
          field_simp [hm_pos.ne']; ring
        rw [← hdy, ← abs_mul, hsub_eq]
        calc |(a * gridCenter m c₁.1 c₁.2 0 + b * gridCenter m c₁.1 c₁.2 1 + c₀) -
                (a * gridCenter m c₂.1 c₂.2 0 + b * gridCenter m c₂.1 c₂.2 1 + c₀)|
            ≤ |a * gridCenter m c₁.1 c₁.2 0 + b * gridCenter m c₁.1 c₁.2 1 + c₀| +
              |a * gridCenter m c₂.1 c₂.2 0 + b * gridCenter m c₂.1 c₂.2 1 + c₀| := abs_sub _ _
          _ ≤ 4 * M / (m : ℝ) + 4 * M / (m : ℝ) := add_le_add h1 h2
          _ = 8 * M / (m : ℝ) := by ring
      rw [abs_div, abs_of_pos hm_pos] at hsub_le
      have hmul : |b| * |(c₁.2.val : ℝ) - (c₂.2.val : ℝ)| ≤ 8 * M := by
        have := mul_le_mul_of_nonneg_right hsub_le (le_of_lt hm_pos)
        have hlhs : |b| * (|(c₁.2.val : ℝ) - (c₂.2.val : ℝ)| / (m : ℝ)) * (m : ℝ) =
            |b| * |(c₁.2.val : ℝ) - (c₂.2.val : ℝ)| := by field_simp [hm_pos.ne']
        have hrhs : 8 * M / (m : ℝ) * (m : ℝ) = 8 * M := div_mul_cancel₀ _ hm_pos.ne'
        linarith
      exact (le_div_iff₀ hd_pos).mpr (by
        linarith [mul_le_mul_of_nonneg_right hb_ge (abs_nonneg ((c₁.2.val : ℝ) - (c₂.2.val : ℝ)))])
    exact_mod_cast hle_nat

/-- Deterministic Voronoi grid-patching upper bound (proving Bompadre–Dror–Orlin Lemma 15 from
scratch): for any fixed nonempty finite depot set `S ⊆ ℝ²`, there exist constants `K_S ≥ 0` and
`R_S ≥ 0` depending only on `S` such that for every grid resolution `m ≥ 1`, every finite point
set `V ⊆ [0, 1)²`, and every closest-depot assignment `assign`,
`∑ O ∈ S, tspCost (insert O V_O) ≤ tspCost V + 3 |S| √(K_S / m) √|V| + C(S, m)`. -/
theorem multiDepot_voronoi_tsp_sum_le {S : Finset Plane} (hS : S.Nonempty) :
    ∃ (K_S R_S : ℝ), 0 ≤ K_S ∧ 0 ≤ R_S ∧
      ∀ {m : ℕ} (_ : 1 ≤ m) {V : Finset Plane},
        (∀ p ∈ V, p ∈ openUnitSquare) →
        ∀ {assign : Plane → Plane}, IsClosestDepotAssignment S V assign →
          ∑ O ∈ S, tspCost (insert O (V.filter (fun x ↦ assign x = O))) ≤
            tspCost V +
              3 * (S.card : ℝ) * Real.sqrt (K_S / (m : ℝ)) * Real.sqrt (V.card : ℝ) +
              (S.card : ℝ) * (6 * (m : ℝ) + 2 + 6 * K_S) + 12 * (m : ℝ) + R_S := by
  classical
  let pairBound (p : Plane × Plane) : ℝ :=
    if p.1 = p.2 then 0
    else ((Nat.floor (8 * max (dist p.1 0 + 2) (dist p.2 0 + 2) / dist p.1 p.2) + 1 : ℕ) : ℝ)
  let K_S : ℝ := ∑ p ∈ S ×ˢ S, pairBound p
  let R_S : ℝ := ∑ O ∈ S, 2 * (dist O 0 + 2)
  have hKS_nn : 0 ≤ K_S := Finset.sum_nonneg fun p _ ↦ by
    dsimp only [pairBound]; split_ifs <;> positivity
  have hRS_nn : 0 ≤ R_S := Finset.sum_nonneg fun O _ ↦ by positivity
  refine ⟨K_S, R_S, hKS_nn, hRS_nn, ?_⟩
  intro m hm V hV_ho assign hassign
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hV_unit : ∀ p ∈ V, p ∈ unitSquare := fun p hp ↦
    openUnitSquare_subset_unitSquare (hV_ho p hp)
  have hinsert_drop :
      ∑ O ∈ S, tspCost (insert O (V.filter (fun x ↦ assign x = O))) ≤
        (∑ O ∈ S, tspCost (V.filter (fun x ↦ assign x = O))) + R_S := by
    have hcell : ∀ O ∈ S,
        tspCost (insert O (V.filter (fun x ↦ assign x = O))) ≤
          tspCost (V.filter (fun x ↦ assign x = O)) + 2 * (dist O 0 + 2) := by
      intro O _
      rcases (V.filter (fun x ↦ assign x = O)).eq_empty_or_nonempty with hemp | hne
      · rw [hemp]
        have hins : insert O (∅ : Finset Plane) = {O} := rfl
        rw [hins, tspCost_singleton, tspCost_empty]
        positivity
      · obtain ⟨q, hq⟩ := hne
        have hqU := hV_unit q (Finset.mem_filter.mp hq).1
        have h0q : dist 0 q ≤ 2 := by
          have h1 := dist_plane_le_l1 0 q
          rw [mem_unitSquare_iff] at hqU
          have ha0 : |0 - q 0| = q 0 := by rw [zero_sub, abs_neg, abs_of_nonneg hqU.1.1]
          have ha1 : |0 - q 1| = q 1 := by rw [zero_sub, abs_neg, abs_of_nonneg hqU.2.1]
          simp only [PiLp.zero_apply] at h1
          linarith [hqU.1.2, hqU.2.2]
        have hdist : dist O q ≤ dist O 0 + 2 := (dist_triangle O 0 q).trans (by linarith)
        exact (tspCost_insert_le hq).trans (by linarith)
    calc ∑ O ∈ S, tspCost (insert O (V.filter (fun x ↦ assign x = O)))
        ≤ ∑ O ∈ S, (tspCost (V.filter (fun x ↦ assign x = O)) + 2 * (dist O 0 + 2)) :=
          Finset.sum_le_sum hcell
      _ = (∑ O ∈ S, tspCost (V.filter (fun x ↦ assign x = O))) + R_S := Finset.sum_add_distrib
  let cellAll (c : Fin m × Fin m) : Finset Plane :=
    V.filter (fun p ↦ gridCellIdx m hm (p 0) = c.1 ∧ gridCellIdx m hm (p 1) = c.2)
  let cellO (O : Plane) (c : Fin m × Fin m) : Finset Plane :=
    (V.filter (fun x ↦ assign x = O)).filter
      (fun p ↦ gridCellIdx m hm (p 0) = c.1 ∧ gridCellIdx m hm (p 1) = c.2)
  have hsubadd : ∑ O ∈ S, tspCost (V.filter (fun x ↦ assign x = O)) ≤
      (∑ c : Fin m × Fin m, ∑ O ∈ S, tspCost (cellO O c)) +
        (S.card : ℝ) * (6 * (m : ℝ) + 2) := by
    have hO : ∀ O ∈ S,
        tspCost (V.filter (fun x ↦ assign x = O)) ≤
          (∑ c : Fin m × Fin m, tspCost (cellO O c)) + (6 * (m : ℝ) + 2) := fun O _ ↦ by
      have h1 := tspCost_grid_subadd hm (F := V.filter (fun x ↦ assign x = O))
        (fun p hp ↦ hV_unit p (Finset.mem_filter.mp hp).1)
      have hprod : ∑ i : Fin m, ∑ j : Fin m, tspCost (cellO O (i, j)) =
          ∑ c : Fin m × Fin m, tspCost (cellO O c) :=
        (Fintype.sum_prod_type (fun c : Fin m × Fin m ↦ tspCost (cellO O c))).symm
      linarith
    calc ∑ O ∈ S, tspCost (V.filter (fun x ↦ assign x = O))
        ≤ ∑ O ∈ S, ((∑ c : Fin m × Fin m, tspCost (cellO O c)) + (6 * (m : ℝ) + 2)) :=
          Finset.sum_le_sum hO
      _ = (∑ O ∈ S, ∑ c : Fin m × Fin m, tspCost (cellO O c)) +
            (S.card : ℝ) * (6 * (m : ℝ) + 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ c : Fin m × Fin m, ∑ O ∈ S, tspCost (cellO O c)) +
            (S.card : ℝ) * (6 * (m : ℝ) + 2) := by rw [Finset.sum_comm]
  let Bdry : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun c ↦
      ∃ O₁ ∈ S, ∃ O₂ ∈ S, O₁ ≠ O₂ ∧
        |dist O₁ (gridCenter m c.1 c.2) - dist O₂ (gridCenter m c.1 c.2)| ≤ 2 / (m : ℝ)
  let IntCells : Finset (Fin m × Fin m) := Finset.univ \ Bdry
  have hsplit : ∑ c : Fin m × Fin m, ∑ O ∈ S, tspCost (cellO O c) =
      (∑ c ∈ IntCells, ∑ O ∈ S, tspCost (cellO O c)) +
        ∑ c ∈ Bdry, ∑ O ∈ S, tspCost (cellO O c) := by
    have hdisj : Disjoint IntCells Bdry := Finset.sdiff_disjoint
    have hunion : IntCells ∪ Bdry = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ _)
    rw [← Finset.sum_union hdisj, hunion]
  have hint_single : ∀ c ∈ IntCells,
      ∑ O ∈ S, tspCost (cellO O c) = tspCost (cellAll c) := by
    intro c hc
    have hnotB : c ∉ Bdry := (Finset.mem_sdiff.mp hc).2
    obtain ⟨Ostar, hOstarS, hOstar_eq⟩ := exists_mem_nnDist_eq (x := gridCenter m c.1 c.2) hS
    have hOstar_le : ∀ O ∈ S, dist Ostar (gridCenter m c.1 c.2) ≤ dist O (gridCenter m c.1 c.2) :=
      fun O hO ↦ by
        rw [dist_comm Ostar, dist_comm O, hOstar_eq]
        exact nnDist_le_dist hO
    have hassign_eq : ∀ p ∈ cellAll c, assign p = Ostar := by
      intro p hp
      have hpV : p ∈ V := (Finset.mem_filter.mp hp).1
      have hidx := (Finset.mem_filter.mp hp).2
      have hp_rect : p ∈ (gridRect m c.1 c.2).toSet := by
        have h1 := mem_gridRect_of_mem_unitSquare hm (hV_unit p hpV)
        rwa [hidx.1, hidx.2] at h1
      have hdist_c : dist (gridCenter m c.1 c.2) p ≤ 1 / (m : ℝ) :=
        dist_gridCenter_le hm c.1 c.2 hp_rect
      have hassign_p := (isClosestDepotAssignment_iff.mp hassign) p hpV
      by_contra hne
      have hgt : 2 / (m : ℝ) <
          |dist Ostar (gridCenter m c.1 c.2) - dist (assign p) (gridCenter m c.1 c.2)| := by
        by_contra hle
        push Not at hle
        exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ c, Ostar, hOstarS, assign p,
          hassign_p.1, Ne.symm hne, hle⟩)
      have hle_c := hOstar_le (assign p) hassign_p.1
      have hgap : dist Ostar (gridCenter m c.1 c.2) + 2 / (m : ℝ) <
          dist (assign p) (gridCenter m c.1 c.2) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle_c)] at hgt
        linarith
      have htri1 : dist Ostar p ≤ dist Ostar (gridCenter m c.1 c.2) + 1 / (m : ℝ) :=
        (dist_triangle Ostar (gridCenter m c.1 c.2) p).trans (by linarith)
      have htri2 : dist (assign p) (gridCenter m c.1 c.2) ≤ dist (assign p) p + 1 / (m : ℝ) :=
        (dist_triangle (assign p) p (gridCenter m c.1 c.2)).trans
          (by rw [dist_comm p]; linarith)
      have hmin_p : dist (assign p) p ≤ dist Ostar p := by
        rw [hassign_p.2]; exact nearestDepotDist_le_dist hOstarS p
      have h2m : 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
      linarith
    have hzero_other : ∀ O ∈ S, O ≠ Ostar → tspCost (cellO O c) = 0 := by
      intro O _ hne
      have hemp : cellO O c = ∅ := by
        ext p
        simp only [cellO, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro ⟨hpV, hEq⟩ hidx1 hidx2
        have hp_all : p ∈ cellAll c := Finset.mem_filter.mpr ⟨hpV, hidx1, hidx2⟩
        exact hne (hEq.symm.trans (hassign_eq p hp_all))
      rw [hemp, tspCost_empty]
    have hsame : cellO Ostar c = cellAll c := by
      ext p
      simp only [cellO, cellAll, Finset.mem_filter]
      exact ⟨fun ⟨⟨hpV, _⟩, hidx⟩ ↦ ⟨hpV, hidx⟩,
        fun ⟨hpV, hidx⟩ ↦ ⟨⟨hpV, hassign_eq p (Finset.mem_filter.mpr ⟨hpV, hidx⟩)⟩, hidx⟩⟩
    rw [Finset.sum_eq_single Ostar hzero_other (fun h ↦ (h hOstarS).elim), hsame]
  have hint_bound : ∑ c ∈ IntCells, ∑ O ∈ S, tspCost (cellO O c) ≤ tspCost V + 12 * (m : ℝ) := by
    rw [Finset.sum_congr rfl hint_single]
    have hdisj : ∀ c₁ ∈ IntCells, ∀ c₂ ∈ IntCells, c₁ ≠ c₂ →
        Disjoint (gridRect m c₁.1 c₁.2).halfOpen (gridRect m c₂.1 c₂.2).halfOpen := by
      intro c₁ _ c₂ _ hne
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hp1 hp2
      simp only [Set.mem_Ico] at hp1 hp2
      have hcoord_eq : ∀ a b : Fin m, ∀ x : ℝ,
          (a.val : ℝ) / (m : ℝ) ≤ x → x < (a.val : ℝ) / (m : ℝ) + 1 / (m : ℝ) →
          (b.val : ℝ) / (m : ℝ) ≤ x → x < (b.val : ℝ) / (m : ℝ) + 1 / (m : ℝ) → a = b := by
        intro a b x ha1 ha2 hb1 hb2
        have h1 : (a.val : ℝ) < (b.val : ℝ) + 1 := by
          have : (a.val : ℝ) / (m : ℝ) < ((b.val : ℝ) + 1) / (m : ℝ) := by
            rw [add_div]; linarith
          exact (div_lt_div_iff_of_pos_right hm_pos).mp this
        have h2 : (b.val : ℝ) < (a.val : ℝ) + 1 := by
          have : (b.val : ℝ) / (m : ℝ) < ((a.val : ℝ) + 1) / (m : ℝ) := by
            rw [add_div]; linarith
          exact (div_lt_div_iff_of_pos_right hm_pos).mp this
        have ha_lt : a.val < b.val + 1 := by exact_mod_cast h1
        have hb_lt : b.val < a.val + 1 := by exact_mod_cast h2
        exact Fin.ext (by omega)
      exact hne (Prod.ext (hcoord_eq c₁.1 c₂.1 (p 0) hp1.1.1 hp1.1.2 hp2.1.1 hp2.1.2)
        (hcoord_eq c₁.2 c₂.2 (p 1) hp1.2.1 hp1.2.2 hp2.2.1 hp2.2.2))
    have hsup := tspCost_disjoint_rects_superadd IntCells (fun c ↦ gridRect m c.1 c.2) hdisj
      V cellAll (fun c _ ↦ Finset.filter_subset _ V) (fun c _ p hp ↦ by
        have hpV := (Finset.mem_filter.mp hp).1
        have hidx := (Finset.mem_filter.mp hp).2
        have hho := mem_gridRect_halfOpen_of_mem_openUnitSquare hm (hV_ho p hpV)
        rwa [hidx.1, hidx.2] at hho)
    have hperim : 3 * ∑ c ∈ IntCells, (gridRect m c.1 c.2).perim ≤ 12 * (m : ℝ) := by
      have hterm : ∀ c : Fin m × Fin m, (gridRect m c.1 c.2).perim = 4 / (m : ℝ) := fun c ↦ by
        rw [Rect.perim_eq, gridRect_w, gridRect_h]; ring
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : (IntCells.card : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hle : IntCells.card ≤ Fintype.card (Fin m × Fin m) := Finset.card_le_univ _
        rw [Fintype.card_prod, Fintype.card_fin] at hle
        exact_mod_cast (by simpa [sq] using hle)
      calc 3 * ((IntCells.card : ℝ) * (4 / (m : ℝ)))
          ≤ 3 * ((m : ℝ) ^ 2 * (4 / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard (by positivity)) (by norm_num)
        _ = 12 * (m : ℝ) := by field_simp [hm_pos.ne']; ring
    linarith
  have hBdry_card : (Bdry.card : ℝ) ≤ K_S * (m : ℝ) := by
    let pairSet (p : Plane × Plane) : Finset (Fin m × Fin m) :=
      if p.1 = p.2 then ∅
      else Finset.univ.filter fun c ↦
        |dist p.1 (gridCenter m c.1 c.2) - dist p.2 (gridCenter m c.1 c.2)| ≤ 2 / (m : ℝ)
    have hsub : Bdry ⊆ (S ×ˢ S).biUnion pairSet := by
      intro c hc
      obtain ⟨O₁, hO₁, O₂, hO₂, hne, hle⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_biUnion.mpr ⟨(O₁, O₂), Finset.mem_product.mpr ⟨hO₁, hO₂⟩, ?_⟩
      simp only [pairSet, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hle
    have hcard_le : (Bdry.card : ℝ) ≤ ∑ p ∈ S ×ˢ S, ((pairSet p).card : ℝ) := by
      have h1 : Bdry.card ≤ ∑ p ∈ S ×ˢ S, (pairSet p).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have hpair_le : ∀ p ∈ S ×ˢ S, ((pairSet p).card : ℝ) ≤ pairBound p * (m : ℝ) := by
      intro p _
      dsimp only [pairSet, pairBound]
      split_ifs with heq
      · simp
      · exact card_pairBdry_le heq hm
    calc (Bdry.card : ℝ)
        ≤ ∑ p ∈ S ×ˢ S, ((pairSet p).card : ℝ) := hcard_le
      _ ≤ ∑ p ∈ S ×ˢ S, pairBound p * (m : ℝ) := Finset.sum_le_sum hpair_le
      _ = K_S * (m : ℝ) := (Finset.sum_mul _ _ _).symm
  have hBdry_bound : ∑ c ∈ Bdry, ∑ O ∈ S, tspCost (cellO O c) ≤
      3 * (S.card : ℝ) * Real.sqrt (K_S / (m : ℝ)) * Real.sqrt (V.card : ℝ) +
        (S.card : ℝ) * (6 * K_S) := by
    have hcell_rect : ∀ c ∈ Bdry, ∀ O ∈ S,
        tspCost (cellO O c) ≤
          (3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) + 6 / (m : ℝ) := by
      intro c _ O _
      have hmem : ∀ p ∈ cellO O c, p ∈ (gridRect m c.1 c.2).toSet := fun p hp ↦ by
        have hpV := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hidx := (Finset.mem_filter.mp hp).2
        have h1 := mem_gridRect_of_mem_unitSquare hm (hV_unit p hpV)
        rwa [hidx.1, hidx.2] at h1
      have hle := tspCost_rect_le hmem
      rw [gridRect_w, gridRect_h] at hle
      have hsub_c : (cellO O c).card ≤ (cellAll c).card :=
        Finset.card_le_card fun p hp ↦ by
          simp only [cellO, cellAll, Finset.mem_filter] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
      have hsq_eq : Real.sqrt (1 / (m : ℝ) * (1 / (m : ℝ)) * ((cellO O c).card : ℝ)) =
          (1 / (m : ℝ)) * Real.sqrt ((cellO O c).card : ℝ) := by
        rw [Real.sqrt_mul (by positivity), ← sq, Real.sqrt_sq (by positivity)]
      rw [hsq_eq] at hle
      have hsq_le : Real.sqrt ((cellO O c).card : ℝ) ≤ Real.sqrt ((cellAll c).card : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hsub_c)
      have h3m : 3 * ((1 / (m : ℝ)) * Real.sqrt ((cellO O c).card : ℝ)) ≤
          (3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) := by
        have : 3 * ((1 / (m : ℝ)) * Real.sqrt ((cellO O c).card : ℝ)) =
            (3 / (m : ℝ)) * Real.sqrt ((cellO O c).card : ℝ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h6m : 3 * (1 / (m : ℝ)) + 3 * (1 / (m : ℝ)) = 6 / (m : ℝ) := by ring
      linarith
    have hsum1 : ∑ c ∈ Bdry, ∑ O ∈ S, tspCost (cellO O c) ≤
        (S.card : ℝ) * ((3 / (m : ℝ)) * (∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ)) +
          (6 / (m : ℝ)) * (Bdry.card : ℝ)) := by
      have hinner : ∀ c ∈ Bdry,
          ∑ O ∈ S, tspCost (cellO O c) ≤
            (S.card : ℝ) * ((3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) + 6 / (m : ℝ)) := by
        intro c hc
        calc ∑ O ∈ S, tspCost (cellO O c)
            ≤ ∑ _O ∈ S, ((3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) + 6 / (m : ℝ)) :=
              Finset.sum_le_sum fun O hO ↦ hcell_rect c hc O hO
          _ = (S.card : ℝ) * ((3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) + 6 / (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc ∑ c ∈ Bdry, ∑ O ∈ S, tspCost (cellO O c)
          ≤ ∑ c ∈ Bdry,
              (S.card : ℝ) * ((3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) + 6 / (m : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = (S.card : ℝ) *
              ∑ c ∈ Bdry, ((3 / (m : ℝ)) * Real.sqrt ((cellAll c).card : ℝ) + 6 / (m : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = (S.card : ℝ) * ((3 / (m : ℝ)) * (∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ)) +
              (6 / (m : ℝ)) * (Bdry.card : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
    have hsum_card : ∑ c ∈ Bdry, ((cellAll c).card : ℝ) ≤ (V.card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (Bdry : Set (Fin m × Fin m)) cellAll := by
        intro c₁ _ c₂ _ hne
        change Disjoint (cellAll c₁) (cellAll c₂)
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      have hsub : Bdry.biUnion cellAll ⊆ V :=
        Finset.biUnion_subset.mpr fun c _ ↦ Finset.filter_subset _ V
      have hnat : ∑ c ∈ Bdry, (cellAll c).card ≤ V.card := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hcs : ∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ) ≤
        Real.sqrt (K_S * (m : ℝ)) * Real.sqrt (V.card : ℝ) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Bdry
        (fun _ ↦ (1 : ℝ)) (fun c ↦ Real.sqrt ((cellAll c).card : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
      have hsq_rhs : ∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ) ^ 2 =
          ∑ c ∈ Bdry, ((cellAll c).card : ℝ) :=
        Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      rw [hsq_rhs] at hsq
      have hle_prod : (∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ)) ^ 2 ≤
          (K_S * (m : ℝ)) * (V.card : ℝ) :=
        hsq.trans (mul_le_mul hBdry_card hsum_card
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
      have hsqrt := Real.sqrt_le_sqrt hle_prod
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
        Real.sqrt_mul (by positivity)] at hsqrt
      exact hsqrt
    have hterm_a : (3 / (m : ℝ)) * (∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ)) ≤
        3 * Real.sqrt (K_S / (m : ℝ)) * Real.sqrt (V.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 3 / (m : ℝ) by positivity)
      have heq : (3 / (m : ℝ)) * (Real.sqrt (K_S * (m : ℝ)) * Real.sqrt (V.card : ℝ)) =
          3 * Real.sqrt (K_S / (m : ℝ)) * Real.sqrt (V.card : ℝ) := by
        rw [Real.sqrt_mul hKS_nn, Real.sqrt_div hKS_nn]
        have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hm_pos)
        have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        calc (3 / (m : ℝ)) * (Real.sqrt K_S * Real.sqrt (m : ℝ) * Real.sqrt (V.card : ℝ))
            = (3 / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) *
                (Real.sqrt K_S * Real.sqrt (m : ℝ) * Real.sqrt (V.card : ℝ)) := by rw [hsq_m]
          _ = 3 * (Real.sqrt K_S / Real.sqrt (m : ℝ)) * Real.sqrt (V.card : ℝ) := by
              field_simp [hsq_ne]
      linarith
    have hterm_b : (6 / (m : ℝ)) * (Bdry.card : ℝ) ≤ 6 * K_S := by
      calc (6 / (m : ℝ)) * (Bdry.card : ℝ)
          ≤ (6 / (m : ℝ)) * (K_S * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hBdry_card (by positivity)
        _ = 6 * K_S := by field_simp [hm_pos.ne']
    calc ∑ c ∈ Bdry, ∑ O ∈ S, tspCost (cellO O c)
        ≤ (S.card : ℝ) * ((3 / (m : ℝ)) * (∑ c ∈ Bdry, Real.sqrt ((cellAll c).card : ℝ)) +
            (6 / (m : ℝ)) * (Bdry.card : ℝ)) := hsum1
      _ ≤ (S.card : ℝ) * (3 * Real.sqrt (K_S / (m : ℝ)) * Real.sqrt (V.card : ℝ) + 6 * K_S) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm_a hterm_b) (Nat.cast_nonneg _)
      _ = 3 * (S.card : ℝ) * Real.sqrt (K_S / (m : ℝ)) * Real.sqrt (V.card : ℝ) +
            (S.card : ℝ) * (6 * K_S) := by ring
  linarith

end UpperBoundHelpers

end Papers.arxiv_2109_06958
