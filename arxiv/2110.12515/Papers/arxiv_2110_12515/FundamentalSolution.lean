module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import Papers.arxiv_2110_12515.ResolventAndConvolution
public import Mathlib.Topology.UniformSpace.UniformConvergence

import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Invariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Fundamental Solution of Delay Evolution Equations (Theorem 5, Remarks 2 & 6, Corollary 7)

This module formalizes the core fundamental-solution results of Section 3 of Huseynov and Mahmudov
(`arXiv:2110.12515`) under standard Lean axioms:
- **Growth bounds and compact uniform convergence (Theorem 5, Parts 1–2)**:
  `norm_dysonSeries_le_pureDelayedExp`, `norm_dysonSeries_le_exp`, and
  `tendstoUniformlyOn_dysonSeries_compact`.
- **Volterra integral equations, Remark 6, and Corollary 7**: `dysonSeries_volterra`,
  `remark6_dysonTerm_right_integral`, `dysonSeries_volterra_right`, and
  `corollary7_piecewise_fundamental_solution`.
- **Theorem 5 (existence, regularity, DDE, uniqueness) and Remark 2**:
  `theorem5_isFundamentalSolution`, `theorem5_isFundamentalSolution_unique`, and
  `remark2_right_dde`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-- For `0 < τ` and any `t : ℝ`, there exists `N : ℕ` with `t < (N + 1) * τ`. -/
private theorem exists_nat_lt_succ_mul {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∃ N : ℕ, t < ((N + 1 : ℕ) : ℝ) * τ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  have h1 : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
  have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
  exact ⟨N, by linarith⟩

/-- Interval integral of a finite `Finset.range` sum of interval-integrable functions. -/
private theorem intervalIntegral_range_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ → E} {a b : ℝ} (n : ℕ)
    (hf : ∀ k < n, IntervalIntegrable (f k) volume a b) :
    ∫ x in a..b, ∑ k ∈ Finset.range n, f k x = ∑ k ∈ Finset.range n, ∫ x in a..b, f k x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : ∀ k < n, IntervalIntegrable (f k) volume a b :=
      fun k hk => hf k (Nat.lt_succ_of_lt hk)
    have hsum_int : IntervalIntegrable (fun x => ∑ k ∈ Finset.range n, f k x) volume a b := by
      clear ih hf
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact (ihm fun k hk => hprev k (Nat.lt_succ_of_lt hk)).add (hprev m (Nat.lt_succ_self m))
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum_int (hf n (Nat.lt_succ_self n)), ih hprev]

/-- A function vanishing on `(a, b)` (for `a ≤ b`) is interval-integrable on `a..b` with
integral `0`. -/
private theorem intervalIntegrable_zero_of_eq_zero_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (h0 : ∀ s, a < s → s < b → f s = 0) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = 0 := by
  have hne : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
  have hae : (fun _ : ℝ => (0 : E)) =ᵐ[volume.restrict (Set.uIoc a b)] f := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
    filter_upwards [hne] with s hne hs using (h0 s hs.1 (lt_of_le_of_ne hs.2 hne)).symm
  refine ⟨(intervalIntegrable_const (c := (0 : E))).congr_ae hae, ?_⟩
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_ae measurableSet_Ioc
      (by filter_upwards [hne] with s hne hs using h0 s hs.1 (lt_of_le_of_ne hs.2 hne))]
  simp

/-! ## Section 1: Growth Bounds and Compact Uniform Convergence (Theorem 5, Parts 1–2) -/

section GrowthAndConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Pure delayed exponential norm bound for `dysonSeries`: `‖S(t; τ)‖ ≤ M * exp(ω * t) * exp_τ(M
* ‖A₁‖ * exp(-ω * τ) * t)`. -/
theorem norm_dysonSeries_le_pureDelayedExp
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ ω M t : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M) (ht : 0 ≤ t) :
    ‖dysonSeries T A₁ τ t‖ ≤
      M * Real.exp (ω * t) * pureDelayedExpScaled τ (M * ‖A₁‖ * Real.exp (-ω * τ)) t := by
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
  rw [dysonSeries_eq_sum T A₁ hτ ht hN.le, pureDelayedExpScaled_eq_sum hτ ht hN.le, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  by_cases hn : (n : ℝ) * τ ≤ t
  · rw [delayIndicator_of_le hn, mul_one]
    calc ‖dysonTerm T A₁ τ n t‖
        ≤ M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
            ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * t) :=
          norm_dysonTerm_le T A₁ hτ hb n hn
      _ = M * Real.exp (ω * t) * ((M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
            ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ))) := by ring
  · push Not at hn
    rw [dysonTerm_of_lt T A₁ hτ n hn, norm_zero, delayIndicator_of_lt hn, mul_zero, mul_zero]

/-- Exponential growth bound for `dysonSeries`: `‖S(t; τ)‖ ≤ M * exp((ω + M * ‖A₁‖ * exp(-ω *
τ)) * t)`. -/
theorem norm_dysonSeries_le_exp
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ ω M t : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M) (ht : 0 ≤ t) :
    ‖dysonSeries T A₁ τ t‖ ≤
      M * Real.exp ((ω + M * ‖A₁‖ * Real.exp (-ω * τ)) * t) := by
  set c : ℝ := M * ‖A₁‖ * Real.exp (-ω * τ)
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hc : 0 ≤ c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
  have hdelay_le : pureDelayedExpScaled τ c t ≤ Real.exp (c * t) := by
    rw [pureDelayedExpScaled_eq_sum hτ ht hN.le]
    calc ∑ k ∈ Finset.range (N + 1),
            c ^ k * ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ)) * delayIndicator τ k t
        ≤ ∑ k ∈ Finset.range (N + 1), (c * t) ^ k / (k.factorial : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : (k : ℝ) * τ ≤ t
          · rw [delayIndicator_of_le hk, mul_one]
            have hsub_le : t - (k : ℝ) * τ ≤ t :=
              sub_le_self t (mul_nonneg (Nat.cast_nonneg k) hτ.le)
            calc c ^ k * ((t - (k : ℝ) * τ) ^ k / (k.factorial : ℝ))
                ≤ c ^ k * (t ^ k / (k.factorial : ℝ)) := by gcongr
              _ = (c * t) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
          · push Not at hk; rw [delayIndicator_of_lt hk, mul_zero]; positivity
      _ ≤ Real.exp (c * t) := Real.sum_le_exp_of_nonneg (mul_nonneg hc ht) (N + 1)
  calc ‖dysonSeries T A₁ τ t‖
      ≤ M * Real.exp (ω * t) * pureDelayedExpScaled τ c t :=
        norm_dysonSeries_le_pureDelayedExp T A₁ hτ hb ht
    _ ≤ M * Real.exp (ω * t) * Real.exp (c * t) := by gcongr
    _ = M * Real.exp ((ω + c) * t) := by rw [mul_assoc, ← Real.exp_add, add_mul]

/-- Uniform convergence in operator norm of the delayed Dyson–Phillips partial sums to
`dysonSeries T A₁ τ` on every compact subset `K ⊆ [0, ∞)`. -/
theorem tendstoUniformlyOn_dysonSeries_compact
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    TendstoUniformlyOn
      (fun N t => ∑ n ∈ Finset.range N, dysonTerm T A₁ τ n t)
      (dysonSeries T A₁ τ) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_lt_succ_mul hτ (max R 0)
  refine Filter.eventually_atTop.mpr ⟨N₀ + 1, fun N hN t ht => ?_⟩
  have ht0 : 0 ≤ t := hK0 ht
  have htR : t ≤ max R 0 := by
    have hmem : dist t 0 ≤ R := hR ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hmem
    exact le_trans hmem (le_max_left R 0)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have htM : t ≤ ((M + 1 : ℕ) : ℝ) * τ := by
    have h2 : ((N₀ + 1 : ℕ) : ℝ) * τ ≤ ((M + 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hτ.le
    linarith
  rw [dysonSeries_eq_sum T A₁ hτ ht0 htM, dist_self]
  exact hε

end GrowthAndConvergence

/-! ## Section 2: Volterra Integral Equations, Remark 6, and Corollary 7 -/

section VolterraAndRemark6

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Joint continuity of `(r, y) ↦ dysonTerm T A₁ τ n r y` on `[n * τ, ∞) × X`. -/
private theorem continuousOn_dysonTerm_apply_prod
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × X => dysonTerm T A₁ τ n p.1 p.2)
      (Set.Ici ((n : ℝ) * τ) ×ˢ Set.univ) := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  intro ⟨r₀, y₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set R := r₀ + 1
  have hr₀ : (n : ℝ) * τ ≤ r₀ := hp₀.1
  have hRn : 0 ≤ R - (n : ℝ) * τ := by linarith
  set C := M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
    ((R - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (max ω 0 * R) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_dysonTerm_apply_Ici T A₁ hτ n y₀ r₀ hr₀)
      (ε / 2) (half_pos hε)
  set δ₂ := ε / (2 * C)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos (div_pos hε (by positivity))) zero_lt_one,
    fun ⟨r, y⟩ hp hdist => ?_⟩
  have hdr : dist r r₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdy : dist y y₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_right _ _) hdist
  have hr_ge : (n : ℝ) * τ ≤ r := hp.1
  have hr_le_R : r ≤ R := by
    have h1 : |r - r₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hdr (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have hnorm_le : ‖dysonTerm T A₁ τ n r‖ ≤ C := by
    have h1 := norm_dysonTerm_le T A₁ hτ hb n hr_ge
    have hrn : 0 ≤ r - (n : ℝ) * τ := sub_nonneg.mpr hr_ge
    have hr0 : 0 ≤ r := le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) hr_ge
    have hexp : Real.exp (ω * r) ≤ Real.exp (max ω 0 * R) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left ω 0) hr0).trans
        (mul_le_mul_of_nonneg_left hr_le_R (le_max_right ω 0)))
    have hC1 : M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
          ((r - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * r) ≤ C - 1 := by
      simp only [C, add_sub_cancel_right]; gcongr
    linarith
  have h1 : ‖dysonTerm T A₁ τ n r (y - y₀)‖ < ε / 2 := by
    have hy_lt : ‖y - y₀‖ < δ₂ := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hdy (le_trans (min_le_left _ _) (min_le_right _ _))
    calc ‖dysonTerm T A₁ τ n r (y - y₀)‖
        ≤ ‖dysonTerm T A₁ τ n r‖ * ‖y - y₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y - y₀‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      _ < C * δ₂ := mul_lt_mul_of_pos_left hy_lt hC_pos
      _ = ε / 2 := by simp only [δ₂]; field_simp [hC_pos.ne']
  have h2 : ‖dysonTerm T A₁ τ n r y₀ - dysonTerm T A₁ τ n r₀ y₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hδ₁ hr_ge (lt_of_lt_of_le hdr (le_trans (min_le_left _ _) (min_le_left _ _)))
  rw [dist_eq_norm, show dysonTerm T A₁ τ n r y - dysonTerm T A₁ τ n r₀ y₀ =
      dysonTerm T A₁ τ n r (y - y₀) + (dysonTerm T A₁ τ n r y₀ - dysonTerm T A₁ τ n r₀ y₀) by
    rw [map_sub]; abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)

/-- Recursive integral formula for `dysonTerm` extended to `[0, t]` with `IntervalIntegrable`. -/
private theorem dysonTerm_succ_eq_integral_zero
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (k : ℕ) (x : X) :
    IntervalIntegrable
      (fun s => T.realOperator (t - s) (A₁ (dysonTerm T A₁ τ k (s - τ) x))) volume 0 t ∧
    dysonTerm T A₁ τ (k + 1) t x =
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (dysonTerm T A₁ τ k (s - τ) x)) := by
  set a : ℝ := ((k + 1 : ℕ) : ℝ) * τ
  set g : ℝ → X := fun s => T.realOperator (t - s) (A₁ (dysonTerm T A₁ τ k (s - τ) x))
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hzero_lt : ∀ s < a, g s = 0 := fun s hs => by
    have hlt : s - τ < (k : ℝ) * τ := by simp only [a, Nat.cast_add, Nat.cast_one] at hs; linarith
    simp [g, dysonTerm_of_lt T A₁ hτ k hlt]
  by_cases hta : a ≤ t
  · obtain ⟨hint1, hI1⟩ := intervalIntegrable_zero_of_eq_zero_Ioo ha0 fun s _ hs => hzero_lt s hs
    have hint2 : IntervalIntegrable g volume a t := by
      refine (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (A₁.continuous.comp_continuousOn
          ((continuousOn_dysonTerm_apply_Ici T A₁ hτ k x).comp
            (continuousOn_id.sub continuousOn_const) fun s hs => ?_))).intervalIntegrable_of_Icc hta
      have hs1 : a ≤ s := hs.1
      change (k : ℝ) * τ ≤ s - τ
      simp only [a, Nat.cast_add, Nat.cast_one] at hs1; linarith
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, zero_add]
    exact dysonTerm_succ_apply T A₁ hτ k hta x
  · push Not at hta
    obtain ⟨hint, hI⟩ :=
      intervalIntegrable_zero_of_eq_zero_Ioo ht fun s _ hs => hzero_lt s (lt_trans hs hta)
    exact ⟨hint, by rw [hI, dysonTerm_of_lt T A₁ hτ (k + 1) hta, zero_apply]⟩

/-- Left Volterra integral equation for `dysonSeries`: `S(t; τ) x = T(t) x + ∫₀^t T(t - s) A₁
S(s - τ; τ) x ds`. -/
theorem dysonSeries_volterra
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (x : X) :
    dysonSeries T A₁ τ t x =
      T.realOperator t x +
        ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (dysonSeries T A₁ τ (s - τ) x)) := by
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
  have hle2 : t ≤ ((N + 2 : ℕ) : ℝ) * τ :=
    le_trans hN.le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (N + 1)) hτ.le)
  rw [dysonSeries_eq_sum T A₁ hτ ht hle2, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_range_succ', dysonTerm_zero_of_nonneg T A₁ hτ ht, add_comm]
  congr 1
  have hsum : ∑ k ∈ Finset.range (N + 1), dysonTerm T A₁ τ (k + 1) t x =
      ∑ k ∈ Finset.range (N + 1),
        ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (dysonTerm T A₁ τ k (s - τ) x)) :=
    Finset.sum_congr rfl fun k _ => (dysonTerm_succ_eq_integral_zero T A₁ hτ ht k x).2
  rw [hsum, ← intervalIntegral_range_sum (N + 1) fun k _ =>
    (dysonTerm_succ_eq_integral_zero T A₁ hτ ht k x).1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [← map_sum, ← map_sum]
  congr 2
  by_cases hst : τ ≤ s
  · rw [dysonSeries_eq_sum T A₁ hτ (sub_nonneg.mpr hst) (N := N) (by linarith [hs.2]),
      FunLike.coe_sum, Finset.sum_apply]
  · push Not at hst
    have hneg : s - τ < 0 := sub_neg.mpr hst
    rw [dysonSeries_of_neg T A₁ τ hneg, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dysonTerm_of_lt T A₁ hτ k (lt_of_lt_of_le hneg (mul_nonneg (Nat.cast_nonneg k) hτ.le)),
      zero_apply]

/-- Right-convolution recursion for the delayed Dyson–Phillips iterates: `S_{n+1}(t, (n+1)τ) x =
∫₀^{t - (n+1)τ} S_n(t - s - τ, nτ) A₁ T(s) x ds`. -/
theorem remark6_dysonTerm_right_integral
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {t : ℝ} (ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t) (x : X) :
    dysonTerm T A₁ τ (n + 1) t x =
      ∫ s in (0 : ℝ)..(t - ((n + 1 : ℕ) : ℝ) * τ),
        dysonTerm T A₁ τ n (t - s - τ) (A₁ (T.realOperator s x)) := by
  induction n generalizing t x with
  | zero =>
    rw [dysonTerm_succ_apply T A₁ hτ 0 ht x]
    have h1 : ((0 + 1 : ℕ) : ℝ) * τ = τ := by norm_num
    rw [h1] at ht ⊢
    have hsub := intervalIntegral.integral_comp_add_right
      (f := fun u => T.realOperator (t - u) (A₁ (dysonTerm T A₁ τ 0 (u - τ) x)))
      (a := (0 : ℝ)) (b := t - τ) τ
    simp only [zero_add, sub_add_cancel] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (sub_nonneg.mpr ht)] at hs
    rw [add_sub_cancel_right, dysonTerm_zero_of_nonneg T A₁ hτ hs.1,
      dysonTerm_zero_of_nonneg T A₁ hτ (by linarith [hs.2]), sub_add_eq_sub_sub]
  | succ n ih =>
    set a : ℝ := ((n + 2 : ℕ) : ℝ) * τ
    have ha_le : a ≤ t := ht
    have hta0 : 0 ≤ t - a := sub_nonneg.mpr ha_le
    rw [dysonTerm_succ_apply T A₁ hτ (n + 1) ha_le x]
    set F : ℝ × ℝ → X := fun p =>
      T.realOperator (t - p.1) (A₁ (dysonTerm T A₁ τ n (p.1 - p.2 - 2 * τ)
        (A₁ (T.realOperator p.2 x))))
    have hrewrite : ∫ u in a..t,
          T.realOperator (t - u) (A₁ (dysonTerm T A₁ τ (n + 1) (u - τ) x)) =
        ∫ u in a..t, ∫ s in (0 : ℝ)..(u - a), F (u, s) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha_le] at hu
      have hu_ge : ((n + 1 : ℕ) : ℝ) * τ ≤ u - τ := by
        have h1 : a ≤ u := hu.1
        simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 ⊢; linarith
      rw [ih hu_ge x, show u - τ - ((n + 1 : ℕ) : ℝ) * τ = u - a by
        simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring]
      have hcont_s : ContinuousOn
          (fun s => dysonTerm T A₁ τ n (u - τ - s - τ) (A₁ (T.realOperator s x)))
          (Set.Icc 0 (u - a)) := by
        refine (continuousOn_dysonTerm_apply_prod T A₁ hτ n).comp
          (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).prodMk
            (A₁.continuous.comp_continuousOn ((T.realOperator_continuousOn_Ici x).mono
              fun _ (hs : _ ∈ Set.Icc (0 : ℝ) (u - a)) => hs.1))) fun s hs => ⟨?_, trivial⟩
        have hs2 : s ≤ u - a := hs.2
        change (n : ℝ) * τ ≤ u - τ - s - τ
        simp only [a, Nat.cast_add, Nat.cast_ofNat] at hs2; linarith
      have hint_s : IntervalIntegrable
          (fun s => dysonTerm T A₁ τ n (u - τ - s - τ) (A₁ (T.realOperator s x))) volume 0
          (u - a) := hcont_s.intervalIntegrable_of_Icc (sub_nonneg.mpr hu.1)
      have hcomp := ContinuousLinearMap.intervalIntegral_comp_comm
        ((T.realOperator (t - u)).comp A₁) hint_s
      simp only [ContinuousLinearMap.comp_apply] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ => by
        simp only [F, show u - τ - s - τ = u - s - 2 * τ by ring]
    rw [hrewrite]
    set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1 - a}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_snd (measurable_fst.sub measurable_const)
    set μ₁ : Measure ℝ := volume.restrict (Set.Ioc a t)
    set μ₂ : Measure ℝ := volume.restrict (Set.Ioc 0 (t - a))
    have hK_cont : ContinuousOn F ((Set.Icc a t ×ˢ Set.Icc 0 (t - a)) ∩ S) := by
      refine T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_fst)
        (A₁.continuous.comp_continuousOn
          ((continuousOn_dysonTerm_apply_prod T A₁ hτ n).comp
            (((continuousOn_fst.sub continuousOn_snd).sub continuousOn_const).prodMk
              (A₁.continuous.comp_continuousOn
                ((T.realOperator_continuousOn_Ici x).comp continuousOn_snd
                  fun p (hp : p ∈ (Set.Icc a t ×ˢ Set.Icc (0 : ℝ) (t - a)) ∩ S) => hp.1.2.1)))
            fun p hp => ⟨?_, trivial⟩))
      have hpS : p.2 ≤ p.1 - a := hp.2
      change (n : ℝ) * τ ≤ p.1 - p.2 - 2 * τ
      simp only [a, Nat.cast_add, Nat.cast_ofNat] at hpS; linarith
    obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_snd (continuous_fst.sub continuous_const))
      ).exists_bound_of_continuousOn hK_cont
    have hF_int : Integrable (Function.uncurry fun u s => S.indicator F (u, s)) (μ₁.prod μ₂) := by
      have hsub : Set.Ioc a t ×ˢ Set.Ioc 0 (t - a) ⊆ Set.Icc a t ×ˢ Set.Icc 0 (t - a) :=
        Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      have hmeas : AEStronglyMeasurable (S.indicator F) (μ₁.prod μ₂) := by
        rw [Measure.prod_restrict, aestronglyMeasurable_indicator_iff hS_meas,
          Measure.restrict_restrict hS_meas]
        exact (hK_cont.aestronglyMeasurable
          (((isClosed_Icc.prod isClosed_Icc).measurableSet).inter hS_meas)).mono_measure
            (Measure.restrict_mono (show S ∩ (Set.Ioc a t ×ˢ Set.Ioc 0 (t - a)) ⊆
              (Set.Icc a t ×ˢ Set.Icc 0 (t - a)) ∩ S from fun p hp => ⟨hsub hp.2, hp.1⟩) le_rfl)
      have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
      have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
      refine Integrable.of_bound hmeas (max B 0) ?_
      rw [Measure.prod_restrict,
        MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      filter_upwards with p hp
      change ‖S.indicator F p‖ ≤ max B 0
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS]; exact (hB p ⟨hsub hp, hpS⟩).trans (le_max_left B 0)
      · rw [Set.indicator_of_notMem hpS, norm_zero]; exact le_max_right B 0
    have hLHS : ∫ u in a..t, ∫ s in (0 : ℝ)..(u - a), F (u, s) =
        ∫ u, ∫ s, S.indicator F (u, s) ∂μ₂ ∂μ₁ := by
      rw [intervalIntegral.integral_of_le ha_le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.1.le),
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases h1 : s ∈ Set.Ioc (0 : ℝ) (u - a)
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_mem (Set.Ioc_subset_Ioc_right (sub_le_sub_right hu.2 a) h1),
          Set.indicator_of_mem (show (u, s) ∈ S from h1.2)]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : s ∈ Set.Ioc (0 : ℝ) (t - a)
        · rw [Set.indicator_of_mem h2,
            Set.indicator_of_notMem (show (u, s) ∉ S from fun h => h1 ⟨h2.1, h⟩)]
        · rw [Set.indicator_of_notMem h2]
    have hRHS : ∫ s, ∫ u, S.indicator F (u, s) ∂μ₁ ∂μ₂ =
        ∫ s in (0 : ℝ)..(t - a),
          dysonTerm T A₁ τ (n + 1) (t - s - τ) (A₁ (T.realOperator s x)) := by
      rw [intervalIntegral.integral_of_le hta0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hsa : s + a ≤ t := by linarith [hs.2]
      have hge : ((n + 1 : ℕ) : ℝ) * τ ≤ t - s - τ := by
        simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hsa ⊢; linarith
      rw [dysonTerm_succ_apply T A₁ hτ n hge (A₁ (T.realOperator s x))]
      have hshift := intervalIntegral.integral_comp_sub_right
        (f := fun w => T.realOperator (t - s - τ - w)
          (A₁ (dysonTerm T A₁ τ n (w - τ) (A₁ (T.realOperator s x)))))
        (a := s + a) (b := t) (s + τ)
      rw [show s + a - (s + τ) = ((n + 1 : ℕ) : ℝ) * τ by
        simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring,
        show t - (s + τ) = t - s - τ by ring] at hshift
      rw [← hshift, intervalIntegral.integral_of_le hsa,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ u ∂volume, u ≠ s + a := by rw [ae_iff]; simp
      filter_upwards [hne] with u hne
      by_cases h1 : u ∈ Set.Ioc (s + a) t
      · rw [Set.indicator_of_mem h1,
          Set.indicator_of_mem (Set.Ioc_subset_Ioc_left (by linarith [hs.1]) h1),
          Set.indicator_of_mem (show (u, s) ∈ S by change s ≤ u - a; linarith [h1.1])]
        simp only [F, show t - s - τ - (u - (s + τ)) = t - u by ring,
          show u - (s + τ) - τ = u - s - 2 * τ by ring]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : u ∈ Set.Ioc a t
        · have hlt : u < s + a := lt_of_le_of_ne (not_lt.mp fun h => h1 ⟨h, h2.2⟩) hne
          rw [Set.indicator_of_mem h2,
            Set.indicator_of_notMem (show (u, s) ∉ S by change ¬ s ≤ u - a; linarith)]
        · rw [Set.indicator_of_notMem h2]
    rw [hLHS, MeasureTheory.integral_integral_swap hF_int, hRHS]

/-- Right-convolution integral for `dysonTerm` extended to `[0, t]` with `IntervalIntegrable`. -/
private theorem dysonTerm_succ_eq_right_integral_zero
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (k : ℕ) (x : X) :
    IntervalIntegrable
      (fun s => dysonTerm T A₁ τ k (t - s - τ) (A₁ (T.realOperator s x))) volume 0 t ∧
    dysonTerm T A₁ τ (k + 1) t x =
      ∫ s in (0 : ℝ)..t, dysonTerm T A₁ τ k (t - s - τ) (A₁ (T.realOperator s x)) := by
  set a : ℝ := ((k + 1 : ℕ) : ℝ) * τ
  set g : ℝ → X := fun s => dysonTerm T A₁ τ k (t - s - τ) (A₁ (T.realOperator s x))
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hzero_gt : ∀ s, t - a < s → g s = 0 := fun s hs => by
    have hlt : t - s - τ < (k : ℝ) * τ := by
      simp only [a, Nat.cast_add, Nat.cast_one] at hs; linarith
    simp [g, dysonTerm_of_lt T A₁ hτ k hlt]
  by_cases hta : a ≤ t
  · have hint1 : IntervalIntegrable g volume 0 (t - a) := by
      refine ((continuousOn_dysonTerm_apply_prod T A₁ hτ k).comp
        (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).prodMk
          (A₁.continuous.comp_continuousOn
            ((T.realOperator_continuousOn_Ici x).mono
              fun _ (hs : _ ∈ Set.Icc (0 : ℝ) (t - a)) => hs.1)))
        fun s hs => ⟨?_, trivial⟩).intervalIntegrable_of_Icc (sub_nonneg.mpr hta)
      have hs2 : s ≤ t - a := hs.2
      change (k : ℝ) * τ ≤ t - s - τ
      simp only [a, Nat.cast_add, Nat.cast_one] at hs2; linarith
    obtain ⟨hint2, hI2⟩ :=
      intervalIntegrable_zero_of_eq_zero_Ioo (by linarith : t - a ≤ t) fun s hs _ => hzero_gt s hs
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI2, add_zero]
    exact remark6_dysonTerm_right_integral T A₁ hτ k hta x
  · push Not at hta
    obtain ⟨hint, hI⟩ :=
      intervalIntegrable_zero_of_eq_zero_Ioo ht fun s hs _ => hzero_gt s (by linarith)
    exact ⟨hint, by rw [hI, dysonTerm_of_lt T A₁ hτ (k + 1) hta, zero_apply]⟩

/-- Right Volterra integral equation for `dysonSeries`: `S(t; τ) x = T(t) x + ∫₀^t S(t - s - τ;
τ) A₁ T(s) x ds`. -/
theorem dysonSeries_volterra_right
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (x : X) :
    dysonSeries T A₁ τ t x =
      T.realOperator t x +
        ∫ s in (0 : ℝ)..t, dysonSeries T A₁ τ (t - s - τ) (A₁ (T.realOperator s x)) := by
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
  have hle2 : t ≤ ((N + 2 : ℕ) : ℝ) * τ :=
    le_trans hN.le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (N + 1)) hτ.le)
  rw [dysonSeries_eq_sum T A₁ hτ ht hle2, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_range_succ', dysonTerm_zero_of_nonneg T A₁ hτ ht, add_comm]
  congr 1
  have hsum : ∑ k ∈ Finset.range (N + 1), dysonTerm T A₁ τ (k + 1) t x =
      ∑ k ∈ Finset.range (N + 1),
        ∫ s in (0 : ℝ)..t, dysonTerm T A₁ τ k (t - s - τ) (A₁ (T.realOperator s x)) :=
    Finset.sum_congr rfl fun k _ => (dysonTerm_succ_eq_right_integral_zero T A₁ hτ ht k x).2
  rw [hsum, ← intervalIntegral_range_sum (N + 1) fun k _ =>
    (dysonTerm_succ_eq_right_integral_zero T A₁ hτ ht k x).1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  by_cases hst : 0 ≤ t - s - τ
  · rw [dysonSeries_eq_sum T A₁ hτ hst (N := N) (by linarith [hs.1]),
      FunLike.coe_sum, Finset.sum_apply]
  · push Not at hst
    rw [dysonSeries_of_neg T A₁ τ hst, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dysonTerm_of_lt T A₁ hτ k (lt_of_lt_of_le hst (mul_nonneg (Nat.cast_nonneg k) hτ.le)),
      zero_apply]

/-- Piecewise finite-sum representation of `dysonSeries` on `n * τ < t ≤ (n + 1) * τ`. -/
theorem corollary7_piecewise_fundamental_solution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (n : ℕ)
    (ht : t ∈ Set.Ioc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) :
    dysonSeries T A₁ τ t = ∑ k ∈ Finset.range (n + 1), dysonTerm T A₁ τ k t :=
  dysonSeries_eq_sum T A₁ hτ (le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) ht.1.le) ht.2

end VolterraAndRemark6

/-! ## Section 3: Theorem 5 (Existence, Regularity, Uniqueness) and Remark 2 -/

section Theorem5AndRemark2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Shift representation of `dysonTerm` as a `semigroupConv` for `u ≥ 0`. -/
private theorem dysonTerm_succ_shift_eq_semigroupConv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (x : X) :
    dysonTerm T A₁ τ (n + 1) (u + ((n + 1 : ℕ) : ℝ) * τ) x =
      semigroupConv T (fun r => A₁ (dysonTerm T A₁ τ n (r + (n : ℝ) * τ) x)) u := by
  rw [dysonTerm_succ_apply T A₁ hτ n (by linarith) x, semigroupConv_def]
  have hsub := intervalIntegral.integral_comp_add_right
    (f := fun s => T.realOperator (u + ((n + 1 : ℕ) : ℝ) * τ - s)
      (A₁ (dysonTerm T A₁ τ n (s - τ) x)))
    (a := (0 : ℝ)) (b := u) (((n + 1 : ℕ) : ℝ) * τ)
  simp only [zero_add] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [show u + ((n + 1 : ℕ) : ℝ) * τ - (r + ((n + 1 : ℕ) : ℝ) * τ) = u - r by ring,
    show r + ((n + 1 : ℕ) : ℝ) * τ - τ = r + (n : ℝ) * τ by push_cast; ring]

/-- Auxiliary right-DDE expression for the `n`-th shifted iterate. -/
private def dysonTermShiftRHS
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) (x : X) (hx : x ∈ T.domain) (n : ℕ) (u : ℝ) : X :=
  dysonTerm T A₁ τ n (u + (n : ℝ) * τ) (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩) +
    match n with | 0 => 0 | k + 1 => dysonTerm T A₁ τ k (u + (k : ℝ) * τ) (A₁ x)

/-- Simultaneous induction on `n` proving domain invariance, left-DDE Leibniz derivative, and
right-DDE formula for the shifted iterates `u ↦ S_n(u + nτ, nτ) x`. -/
private theorem dysonTerm_shift_deriv_props
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (x : X) (hx : x ∈ T.domain) (n : ℕ) :
    (∀ u ≥ 0, dysonTerm T A₁ τ n (u + (n : ℝ) * τ) x ∈ T.domain) ∧
    (∀ u ≥ 0,
      HasDerivWithinAt (fun r => dysonTerm T A₁ τ n (r + (n : ℝ) * τ) x)
        (dysonTermShiftRHS T A₁ τ x hx n u) (Set.Ici 0) u) ∧
    (∀ u ≥ 0, ∀ (hmem : dysonTerm T A₁ τ n (u + (n : ℝ) * τ) x ∈ T.domain),
      T.generator ⟨dysonTerm T A₁ τ n (u + (n : ℝ) * τ) x,
          by rw [T.generator_domain]; exact hmem⟩ +
        (match n with | 0 => 0 | k + 1 => A₁ (dysonTerm T A₁ τ k (u + (k : ℝ) * τ) x)) =
      dysonTermShiftRHS T A₁ τ x hx n u) := by
  set Ax : X := T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩
  induction n with
  | zero =>
    have hcongr : ∀ r ≥ 0, dysonTerm T A₁ τ 0 (r + (0 : ℕ) * τ) x = T.realOperator r x :=
      fun r hr =>
      by simp [dysonTerm_zero_of_nonneg T A₁ hτ hr]
    refine ⟨fun u hu => by rw [hcongr u hu]; exact T.realOperator_mem_domain hx,
      fun u hu => ?_, fun u hu hmem => ?_⟩
    · have h0 := T.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ hu
      rw [T.realOperator_generator_map ⟨x, hx⟩] at h0
      rw [show dysonTermShiftRHS T A₁ τ x hx 0 u = T.realOperator u Ax by
        simp [dysonTermShiftRHS, Ax, dysonTerm_zero_of_nonneg T A₁ hτ hu]]
      exact h0.congr (fun r hr => hcongr r hr) (hcongr u hu)
    · have hgen : T.generator ⟨dysonTerm T A₁ τ 0 (u + (0 : ℕ) * τ) x,
            by rw [T.generator_domain]; exact hmem⟩ =
          T.generator ⟨T.realOperator u x,
            by rw [T.generator_domain]; exact T.realOperator_mem_domain hx⟩ :=
        congrArg T.generator (Subtype.ext (hcongr u hu))
      rw [hgen, T.realOperator_generator_map ⟨x, hx⟩]
      simp [dysonTermShiftRHS, dysonTerm_zero_of_nonneg T A₁ hτ hu]
  | succ n ih =>
    rcases ih with ⟨hmem_n, hderiv_n, _⟩
    set φ : ℝ → X := fun r => dysonTerm T A₁ τ n (r + (n : ℝ) * τ) x
    set φ' : ℝ → X := dysonTermShiftRHS T A₁ τ x hx n
    have hφ_deriv : ∀ r ≥ 0, HasDerivWithinAt (fun s => A₁ (φ s)) (A₁ (φ' r)) (Set.Ici 0) r :=
      fun r hr => A₁.hasFDerivAt.comp_hasDerivWithinAt r (hderiv_n r hr)
    have hφ'_cont : ContinuousOn (fun r => A₁ (φ' r)) (Set.Ici 0) := by
      refine A₁.continuous.comp_continuousOn ?_
      have hc : ∀ (m : ℕ) (y : X),
          ContinuousOn (fun r => dysonTerm T A₁ τ m (r + (m : ℝ) * τ) y) (Set.Ici 0) := fun m y =>
        (continuousOn_dysonTerm_apply_Ici T A₁ hτ m y).comp
          (continuousOn_id.add continuousOn_const) fun r hr => by
            change (m : ℝ) * τ ≤ r + (m : ℝ) * τ; linarith [hr.out]
      cases n with
      | zero => exact (hc 0 Ax).congr fun r _ => by simp [φ', dysonTermShiftRHS, Ax]
      | succ k => exact (hc (k + 1) Ax).add (hc k (A₁ x))
    obtain ⟨hconv_deriv, hconv_mem, hconv_eq, _⟩ :=
      lemma14_semigroupConv_deriv_leibniz T hφ_deriv hφ'_cont
    have hshift_eq : ∀ u ≥ 0,
        dysonTerm T A₁ τ (n + 1) (u + ((n + 1 : ℕ) : ℝ) * τ) x =
          semigroupConv T (fun r => A₁ (φ r)) u :=
      fun u hu => dysonTerm_succ_shift_eq_semigroupConv T A₁ hτ n hu x
    have hRHS_eq : ∀ u ≥ 0,
        T.realOperator u (A₁ (φ 0)) + ∫ r in (0 : ℝ)..u, T.realOperator (u - r) (A₁ (φ' r)) =
          dysonTermShiftRHS T A₁ τ x hx (n + 1) u := by
      intro u hu
      cases n with
      | zero =>
        rw [show φ 0 = x by simp [φ, dysonTerm_zero_of_nonneg T A₁ hτ le_rfl],
          dysonTermShiftRHS, add_comm]
        congr 1
        · rw [dysonTerm_succ_shift_eq_semigroupConv T A₁ hτ 0 hu Ax, semigroupConv_def]
          exact intervalIntegral.integral_congr fun r _ => by simp [φ', dysonTermShiftRHS, Ax]
        · simp [dysonTerm_zero_of_nonneg T A₁ hτ hu]
      | succ k =>
        rw [show φ 0 = 0 by simp only [φ, zero_add]; rw [dysonTerm_succ_self T A₁ hτ k, zero_apply],
          map_zero, map_zero, zero_add, dysonTermShiftRHS]
        have hint : ∀ (m : ℕ) (y : X), IntervalIntegrable
            (fun r => T.realOperator (u - r) (A₁ (dysonTerm T A₁ τ m (r + (m : ℝ) * τ) y)))
            volume 0 u := fun m y =>
          (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
            (A₁.continuous.comp_continuousOn
              ((continuousOn_dysonTerm_apply_Ici T A₁ hτ m y).comp
                (continuousOn_id.add continuousOn_const) fun r hr => by
                  change (m : ℝ) * τ ≤ r + (m : ℝ) * τ; linarith [hr.1]))
            ).intervalIntegrable_of_Icc hu
        have hcongr : ∀ r, T.realOperator (u - r) (A₁ (φ' r)) =
            T.realOperator (u - r) (A₁ (dysonTerm T A₁ τ (k + 1)
              (r + ((k + 1 : ℕ) : ℝ) * τ) Ax)) +
            T.realOperator (u - r) (A₁ (dysonTerm T A₁ τ k (r + (k : ℝ) * τ) (A₁ x))) :=
          fun r => by simp only [φ', dysonTermShiftRHS, Ax, map_add]
        simp_rw [hcongr]
        rw [intervalIntegral.integral_add (hint (k + 1) Ax) (hint k (A₁ x)),
          dysonTerm_succ_shift_eq_semigroupConv T A₁ hτ (k + 1) hu Ax,
          dysonTerm_succ_shift_eq_semigroupConv T A₁ hτ k hu (A₁ x),
          semigroupConv_def, semigroupConv_def]
    refine ⟨fun u hu => by rw [hshift_eq u hu]; exact hconv_mem u hu,
      fun u hu => by
        have h0 := hconv_deriv u hu; rw [hRHS_eq u hu] at h0
        exact h0.congr (fun r hr => hshift_eq r hr) (hshift_eq u hu),
      fun u hu hmem => ?_⟩
    have hgen : T.generator ⟨dysonTerm T A₁ τ (n + 1) (u + ((n + 1 : ℕ) : ℝ) * τ) x,
          by rw [T.generator_domain]; exact hmem⟩ =
        T.generator ⟨semigroupConv T (fun r => A₁ (φ r)) u,
          by rw [T.generator_domain]; exact hconv_mem u hu⟩ :=
      congrArg T.generator (Subtype.ext (hshift_eq u hu))
    rw [hgen, add_comm, ← hconv_eq u hu (hconv_mem u hu)]
    exact hRHS_eq u hu

/-- For every `k : ℕ`, `t : ℝ`, and `x ∈ T.domain`, `dysonTerm T A₁ τ k t x ∈ T.domain`. -/
private theorem dysonTerm_mem_domain
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (k : ℕ) {x : X} (hx : x ∈ T.domain) :
    dysonTerm T A₁ τ k t x ∈ T.domain := by
  by_cases hk : (k : ℝ) * τ ≤ t
  · have h0 := (dysonTerm_shift_deriv_props T A₁ hτ x hx k).1 (t - (k : ℝ) * τ) (sub_nonneg.mpr hk)
    rwa [sub_add_cancel] at h0
  · push Not at hk; rw [dysonTerm_of_lt T A₁ hτ k hk, zero_apply]; exact T.domain.zero_mem

/-- Derivative of `dysonTerm T A₁ τ 0` for `t > 0`. -/
private theorem dysonTerm_zero_hasDerivAt_of_pos
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) {x : X} (hx : x ∈ T.domain) :
    HasDerivAt (fun s => dysonTerm T A₁ τ 0 s x)
      (dysonTerm T A₁ τ 0 t (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩)) t := by
  rw [dysonTerm_zero_of_nonneg T A₁ hτ ht.le]
  have h0 := (T.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ ht.le).hasDerivAt (Ici_mem_nhds ht)
  rw [T.realOperator_generator_map ⟨x, hx⟩] at h0
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using dysonTerm_zero_of_nonneg T A₁ hτ hs.le ▸ rfl

/-- For `k ≥ 2`, `t ↦ dysonTerm T A₁ τ k t x` is everywhere differentiable on `ℝ` for
`x ∈ T.domain`. -/
private theorem hasDerivAt_dysonTerm_succ_succ
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {x : X} (hx : x ∈ T.domain) (t : ℝ) :
    HasDerivAt (fun s => dysonTerm T A₁ τ (k + 2) s x)
      (dysonTerm T A₁ τ (k + 2) t (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩) +
        dysonTerm T A₁ τ (k + 1) (t - τ) (A₁ x)) t := by
  set Ax := T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩
  set a : ℝ := ((k + 2 : ℕ) : ℝ) * τ
  have hzero_le : ∀ r ≤ a, dysonTerm T A₁ τ (k + 2) r x = 0 := fun r hr => by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [dysonTerm_succ_self T A₁ hτ (k + 1), zero_apply]
    · rw [dysonTerm_of_lt T A₁ hτ (k + 2) hlt, zero_apply]
  have hleft : ∀ s ≤ a, HasDerivWithinAt (fun r => dysonTerm T A₁ τ (k + 2) r x) 0
      (Set.Iic a) s := fun s hs =>
    (hasDerivWithinAt_const s (Set.Iic a) (0 : X)).congr (fun r hr => hzero_le r hr) (hzero_le s hs)
  have hright : ∀ s ≥ a,
      HasDerivWithinAt (fun r => dysonTerm T A₁ τ (k + 2) r x)
        (dysonTerm T A₁ τ (k + 2) s Ax + dysonTerm T A₁ τ (k + 1) (s - τ) (A₁ x))
        (Set.Ici a) s := fun s hs => by
    have hd := (dysonTerm_shift_deriv_props T A₁ hτ x hx (k + 2)).2.1 (s - a) (sub_nonneg.mpr hs)
    have hcomp := hd.scomp s ((hasDerivWithinAt_id s (Set.Ici a)).sub_const a)
      (fun r hr => show (0 : ℝ) ≤ r - a from sub_nonneg.mpr hr)
    have hsub2 : s - a + ((k + 1 : ℕ) : ℝ) * τ = s - τ := by
      simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
    simpa only [Function.comp_def, id_eq, one_smul, sub_add_cancel, dysonTermShiftRHS, Ax,
      show ((k + 2 : ℕ) : ℝ) * τ = a from rfl, hsub2] using hcomp
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · have hD0 : dysonTerm T A₁ τ (k + 2) t Ax + dysonTerm T A₁ τ (k + 1) (t - τ) (A₁ x) = 0 := by
      have hlt' : t - τ < ((k + 1 : ℕ) : ℝ) * τ := by
        simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hlt ⊢; linarith
      rw [dysonTerm_of_lt T A₁ hτ (k + 2) hlt, dysonTerm_of_lt T A₁ hτ (k + 1) hlt']; simp
    rw [hD0]; exact (hleft t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · have hD0 : dysonTerm T A₁ τ (k + 2) a Ax + dysonTerm T A₁ τ (k + 1) (a - τ) (A₁ x) = 0 := by
      rw [show a - τ = ((k + 1 : ℕ) : ℝ) * τ by
        simp only [a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring,
        dysonTerm_succ_self T A₁ hτ (k + 1), dysonTerm_succ_self T A₁ hτ k]; simp
    rw [hD0]
    have hR := hright a le_rfl; rw [hD0] at hR
    have hU := (hleft a le_rfl).union hR; rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · exact (hright t hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- Derivative of `dysonTerm T A₁ τ k t x` on `Set.Ici t` (and two-sided when `t > 0`, `t ≠ τ`),
together with the equality between the left- and right-DDE expressions. -/
private theorem dysonTerm_deriv_and_eq
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {x : X} (hx : x ∈ T.domain) :
    let Ax := T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩
    (∀ (k : ℕ) (t : ℝ),
      T.generator ⟨dysonTerm T A₁ τ k t x,
          by rw [T.generator_domain]; exact dysonTerm_mem_domain T A₁ hτ k hx⟩ +
        (match k with | 0 => 0 | j + 1 => A₁ (dysonTerm T A₁ τ j (t - τ) x)) =
      dysonTerm T A₁ τ k t Ax +
        match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x)) ∧
    (∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun s => dysonTerm T A₁ τ k s x)
        (dysonTerm T A₁ τ k t Ax +
          match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x))
        (Set.Ici t) t) ∧
    (∀ (k : ℕ) (t : ℝ), 0 < t → t ≠ τ →
      HasDerivAt (fun s => dysonTerm T A₁ τ k s x)
        (dysonTerm T A₁ τ k t Ax +
          match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x)) t) := by
  intro Ax
  have hEq : ∀ (k : ℕ) (t : ℝ),
      T.generator ⟨dysonTerm T A₁ τ k t x,
          by rw [T.generator_domain]; exact dysonTerm_mem_domain T A₁ hτ k hx⟩ +
        (match k with | 0 => 0 | j + 1 => A₁ (dysonTerm T A₁ τ j (t - τ) x)) =
      dysonTerm T A₁ τ k t Ax +
        match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x) := by
    intro k t
    by_cases hk : (k : ℝ) * τ ≤ t
    · have hprops := dysonTerm_shift_deriv_props T A₁ hτ x hx k
      have h0 := hprops.2.2 (t - (k : ℝ) * τ) (sub_nonneg.mpr hk)
        (hprops.1 (t - (k : ℝ) * τ) (sub_nonneg.mpr hk))
      have hgen : T.generator ⟨dysonTerm T A₁ τ k t x,
            by rw [T.generator_domain]; exact dysonTerm_mem_domain T A₁ hτ k hx⟩ =
          T.generator ⟨dysonTerm T A₁ τ k (t - (k : ℝ) * τ + (k : ℝ) * τ) x,
            by rw [T.generator_domain]; exact hprops.1 (t - (k : ℝ) * τ) (sub_nonneg.mpr hk)⟩ :=
        congrArg T.generator (Subtype.ext (by
          change dysonTerm T A₁ τ k t x = dysonTerm T A₁ τ k (t - (k : ℝ) * τ + (k : ℝ) * τ) x
          rw [sub_add_cancel]))
      rw [hgen]
      cases k with
      | zero => simpa [dysonTermShiftRHS] using h0
      | succ j =>
        have h1 : t - ((j + 1 : ℕ) : ℝ) * τ + ((j + 1 : ℕ) : ℝ) * τ = t := sub_add_cancel _ _
        have h2 : t - ((j + 1 : ℕ) : ℝ) * τ + (j : ℝ) * τ = t - τ := by push_cast; ring
        simp only [dysonTermShiftRHS] at h0
        simpa only [← h2, h1] using h0
    · push Not at hk
      have hsub : (⟨dysonTerm T A₁ τ k t x,
          by rw [T.generator_domain]; exact dysonTerm_mem_domain T A₁ hτ k hx⟩ :
          T.generator.domain) = 0 := by
        apply Subtype.ext; change dysonTerm T A₁ τ k t x = 0
        rw [dysonTerm_of_lt T A₁ hτ k hk, zero_apply]
      have hgen0 : T.generator ⟨dysonTerm T A₁ τ k t x,
          by rw [T.generator_domain]; exact dysonTerm_mem_domain T A₁ hτ k hx⟩ = 0 := by
        rw [hsub]; exact map_zero T.generator.toFun
      rw [hgen0, zero_add, dysonTerm_of_lt T A₁ hτ k hk, zero_apply, zero_add]
      cases k with
      | zero => rfl
      | succ j =>
        simp [dysonTerm_of_lt T A₁ hτ j
          (by push_cast at hk; linarith : t - τ < (j : ℝ) * τ)]
  have hAt : ∀ (k : ℕ) (t : ℝ), 0 < t → t ≠ τ →
      HasDerivAt (fun s => dysonTerm T A₁ τ k s x)
        (dysonTerm T A₁ τ k t Ax +
          match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x)) t := by
    intro k t ht hne
    match k with
    | 0 => rw [add_zero]; exact dysonTerm_zero_hasDerivAt_of_pos T A₁ hτ ht hx
    | 1 =>
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hD0 : dysonTerm T A₁ τ 1 t Ax + dysonTerm T A₁ τ 0 (t - τ) (A₁ x) = 0 := by
          rw [dysonTerm_of_lt T A₁ hτ 1 (by simpa using hlt),
            dysonTerm_of_lt T A₁ hτ 0 (by simpa using sub_neg.mpr hlt)]; simp
        rw [hD0]
        refine (hasDerivAt_const t (0 : X)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [dysonTerm_of_lt T A₁ hτ 1 (by simpa using hs), zero_apply]
      · have hd := ((dysonTerm_shift_deriv_props T A₁ hτ x hx 1).2.1 (t - τ)
          (sub_nonneg.mpr hgt.le)).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hgt))
        simpa [Function.comp_def, one_smul, dysonTermShiftRHS, Ax] using
          hd.scomp t ((hasDerivAt_id t).sub_const τ)
    | k + 2 => exact hasDerivAt_dysonTerm_succ_succ T A₁ hτ k hx t
  have hRight : ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun s => dysonTerm T A₁ τ k s x)
        (dysonTerm T A₁ τ k t Ax +
          match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x))
        (Set.Ici t) t := by
    intro k t ht
    by_cases h0 : t = 0
    · subst h0
      match k with
      | 0 =>
        rw [add_zero, dysonTerm_zero_of_nonneg T A₁ hτ le_rfl]
        have hd := T.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ le_rfl
        rw [T.realOperator_generator_map ⟨x, hx⟩] at hd
        exact hd.congr (fun s hs => by rw [dysonTerm_zero_of_nonneg T A₁ hτ hs])
          (by rw [dysonTerm_zero_of_nonneg T A₁ hτ le_rfl])
      | 1 =>
        have hD0 : dysonTerm T A₁ τ 1 0 Ax + dysonTerm T A₁ τ 0 (0 - τ) (A₁ x) = 0 := by
          rw [dysonTerm_of_lt T A₁ hτ 1 (by simpa using hτ),
            dysonTerm_of_lt T A₁ hτ 0 (by simpa using hτ)]; simp
        rw [hD0]
        refine (hasDerivAt_const (0 : ℝ) (0 : X)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ)] with s hs
          rw [dysonTerm_of_lt T A₁ hτ 1 (by simpa using hs), zero_apply]
        · rw [dysonTerm_of_lt T A₁ hτ 1 (by simpa using hτ), zero_apply]
      | k + 2 => exact (hasDerivAt_dysonTerm_succ_succ T A₁ hτ k hx 0).hasDerivWithinAt
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      by_cases htau : t = τ
      · subst htau
        match k with
        | 0 =>
          rw [add_zero]
          exact (dysonTerm_zero_hasDerivAt_of_pos T A₁ hτ ht_pos hx).hasDerivWithinAt
        | 1 =>
          have hd := (dysonTerm_shift_deriv_props T A₁ hτ x hx 1).2.1 0 le_rfl
          have hd' : HasDerivWithinAt (fun r => dysonTerm T A₁ t 1 (r + (1 : ℕ) * t) x)
              (dysonTermShiftRHS T A₁ t x hx 1 0) (Set.Ici 0) (t - t) := by
            simpa [sub_self] using hd
          have hsub : HasDerivWithinAt (fun s => s - t) 1 (Set.Ici t) t :=
            (hasDerivWithinAt_id t (Set.Ici t)).sub_const t
          have hcomp := hd'.scomp (h := fun s => s - t) t hsub
            (fun s (hs : t ≤ s) => Set.mem_Ici.mpr (sub_nonneg.mpr hs))
          simpa [Function.comp_def, one_smul, dysonTermShiftRHS, Ax] using hcomp
        | k + 2 => exact (hasDerivAt_dysonTerm_succ_succ T A₁ hτ k hx t).hasDerivWithinAt
      · exact (hAt k t ht_pos htau).hasDerivWithinAt
  exact ⟨hEq, hRight, hAt⟩

/-- Finite-sum identity relating the left- and right-DDE derivatives of `dysonSeries`. -/
private theorem dysonSeries_deriv_sum_eq
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {x : X} (hx : x ∈ T.domain)
    (hmem : dysonSeries T A₁ τ t x ∈ T.domain) {N : ℕ} (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    let Ax := T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩
    (∑ k ∈ Finset.range (N + 2),
        (dysonTerm T A₁ τ k t Ax +
          match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x))) =
      T.generator ⟨dysonSeries T A₁ τ t x, by rw [T.generator_domain]; exact hmem⟩ +
        A₁ (dysonSeries T A₁ τ (t - τ) x) ∧
    (∑ k ∈ Finset.range (N + 2),
        (dysonTerm T A₁ τ k t Ax +
          match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x))) =
      dysonSeries T A₁ τ t Ax + dysonSeries T A₁ τ (t - τ) (A₁ x) := by
  intro Ax
  have hN2 : t ≤ ((N + 2 : ℕ) : ℝ) * τ :=
    le_trans hN (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (N + 1)) hτ.le)
  have hSsub : ∀ y : X,
      ∑ k ∈ Finset.range (N + 2),
        (match k with | 0 => (0 : X) | j + 1 => dysonTerm T A₁ τ j (t - τ) y) =
      dysonSeries T A₁ τ (t - τ) y := by
    intro y
    rw [Finset.sum_range_succ']; simp only [add_zero]
    by_cases hst : τ ≤ t
    · rw [dysonSeries_eq_sum T A₁ hτ (sub_nonneg.mpr hst) (N := N) (by linarith),
        FunLike.coe_sum, Finset.sum_apply]
    · push Not at hst
      have hneg : t - τ < 0 := sub_neg.mpr hst
      rw [dysonSeries_of_neg T A₁ τ hneg, zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dysonTerm_of_lt T A₁ hτ j (lt_of_lt_of_le hneg (mul_nonneg (Nat.cast_nonneg j) hτ.le)),
        zero_apply]
  constructor
  · have hrew : ∑ k ∈ Finset.range (N + 2),
          (dysonTerm T A₁ τ k t Ax +
            match k with | 0 => 0 | j + 1 => dysonTerm T A₁ τ j (t - τ) (A₁ x)) =
        (∑ k ∈ Finset.range (N + 2), T.generator.toFun ⟨dysonTerm T A₁ τ k t x,
            by rw [T.generator_domain]; exact dysonTerm_mem_domain T A₁ hτ k hx⟩) +
        (∑ k ∈ Finset.range (N + 2),
            match k with | 0 => (0 : X) | j + 1 => A₁ (dysonTerm T A₁ τ j (t - τ) x)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => ((dysonTerm_deriv_and_eq T A₁ hτ hx).1 k t).symm
    rw [hrew]
    congr 1
    · rw [← map_sum]
      change T.generator _ = T.generator _
      congr 1; apply Subtype.ext
      rw [Submodule.coe_sum]
      change ∑ i ∈ Finset.range (N + 2), dysonTerm T A₁ τ i t x = dysonSeries T A₁ τ t x
      rw [dysonSeries_eq_sum T A₁ hτ ht (N := N + 1) hN2, FunLike.coe_sum, Finset.sum_apply]
    · rw [← hSsub x, map_sum]
      exact Finset.sum_congr rfl fun k _ => by cases k <;> simp
  · rw [Finset.sum_add_distrib, hSsub (A₁ x)]
    congr 1
    rw [dysonSeries_eq_sum T A₁ hτ ht (N := N + 1) hN2, FunLike.coe_sum, Finset.sum_apply]

/-- For `0 < τ`, the delayed Dyson–Phillips series `dysonSeries T A₁ τ` is a fundamental
solution in the sharp sense of `IsFundamentalSolution`. -/
theorem theorem5_isFundamentalSolution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) :
    IsFundamentalSolution T A₁ τ (dysonSeries T A₁ τ) := by
  have hmem : ∀ t, 0 ≤ t → ∀ x ∈ T.domain, dysonSeries T A₁ τ t x ∈ T.domain := by
    intro t ht x hx
    obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
    rw [dysonSeries_eq_sum T A₁ hτ ht hN.le, FunLike.coe_sum, Finset.sum_apply]
    exact Submodule.sum_mem T.domain fun k _ => dysonTerm_mem_domain T A₁ hτ k hx
  refine
    { eq_zero_of_Ico := fun t _ hlt => dysonSeries_of_neg T A₁ τ hlt
      eq_id_zero := dysonSeries_zero T A₁ hτ
      strongCont := continuousOn_dysonSeries_apply T A₁ hτ
      mem_domain := hmem
      hasDerivRight := fun t ht x hx => ?_
      hasDerivAt_of_ne := fun t ht hne x hx => ?_ }
  · obtain ⟨N, hlt1⟩ := exists_nat_lt_succ_mul hτ (t + 1)
    have hN2 : t + 1 < ((N + 2 : ℕ) : ℝ) * τ :=
      lt_of_lt_of_le hlt1
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (N + 1)) hτ.le)
    have hd_sum : HasDerivWithinAt
        (fun s => ∑ k ∈ Finset.range (N + 2), dysonTerm T A₁ τ k s x)
        (T.generator ⟨dysonSeries T A₁ τ t x,
            by rw [T.generator_domain]; exact hmem t ht x hx⟩ +
          A₁ (dysonSeries T A₁ τ (t - τ) x))
        (Set.Ici t) t := by
      rw [← (dysonSeries_deriv_sum_eq T A₁ hτ ht hx (hmem t ht x hx) (N := N) (by linarith)).1]
      exact HasDerivWithinAt.fun_sum fun k _ => (dysonTerm_deriv_and_eq T A₁ hτ hx).2.1 k t ht
    refine hd_sum.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < t + 1)),
        self_mem_nhdsWithin] with s hs1 hst
      rw [dysonSeries_eq_sum T A₁ hτ (le_trans ht hst) (N := N + 1) (by linarith [hs1.out]),
        FunLike.coe_sum, Finset.sum_apply]
    · rw [dysonSeries_eq_sum T A₁ hτ ht (N := N + 1) (by linarith),
        FunLike.coe_sum, Finset.sum_apply]
  · obtain ⟨N, hlt1⟩ := exists_nat_lt_succ_mul hτ (t + 1)
    have hN2 : t + 1 < ((N + 2 : ℕ) : ℝ) * τ :=
      lt_of_lt_of_le hlt1
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (N + 1)) hτ.le)
    have hd_sum : HasDerivAt
        (fun s => ∑ k ∈ Finset.range (N + 2), dysonTerm T A₁ τ k s x)
        (T.generator ⟨dysonSeries T A₁ τ t x,
            by rw [T.generator_domain]; exact hmem t ht.le x hx⟩ +
          A₁ (dysonSeries T A₁ τ (t - τ) x)) t := by
      rw [← (dysonSeries_deriv_sum_eq T A₁ hτ ht.le hx (hmem t ht.le x hx)
        (N := N) (by linarith)).1]
      exact HasDerivAt.fun_sum fun k _ => (dysonTerm_deriv_and_eq T A₁ hτ hx).2.2 k t ht hne
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht (by linarith : t < t + 1)] with s hs
    rw [dysonSeries_eq_sum T A₁ hτ hs.1.le (N := N + 1) (by linarith [hs.2]),
      FunLike.coe_sum, Finset.sum_apply]

/-- The delayed Dyson–Phillips fundamental solution also satisfies the right-operator delay
differential equation `(d/dt) S(t; τ) x = S(t; τ) A₀ x + S(t - τ; τ) A₁ x` for `x ∈ D(A₀)`. -/
theorem remark2_right_dde
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (x : X) (hx : x ∈ T.domain) :
    (∀ t ≥ 0, HasDerivWithinAt (fun s => dysonSeries T A₁ τ s x)
      (dysonSeries T A₁ τ t (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩) +
        dysonSeries T A₁ τ (t - τ) (A₁ x))
      (Set.Ici t) t) ∧
    (∀ t > 0, t ≠ τ → HasDerivAt (fun s => dysonSeries T A₁ τ s x)
      (dysonSeries T A₁ τ t (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩) +
        dysonSeries T A₁ τ (t - τ) (A₁ x)) t) := by
  have hFS := theorem5_isFundamentalSolution T A₁ hτ
  have hEq : ∀ (t : ℝ) (ht : 0 ≤ t),
      T.generator ⟨dysonSeries T A₁ τ t x,
          by rw [T.generator_domain]; exact hFS.mem_domain t ht x hx⟩ +
        A₁ (dysonSeries T A₁ τ (t - τ) x) =
      dysonSeries T A₁ τ t (T.generator ⟨x, by rw [T.generator_domain]; exact hx⟩) +
        dysonSeries T A₁ τ (t - τ) (A₁ x) := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul hτ t
    have hboth := dysonSeries_deriv_sum_eq T A₁ hτ ht hx (hFS.mem_domain t ht x hx) hN.le
    exact hboth.1.symm.trans hboth.2
  exact ⟨fun t ht => by rw [← hEq t ht]; exact hFS.hasDerivRight t ht x hx,
    fun t ht hne => by rw [← hEq t ht.le]; exact hFS.hasDerivAt_of_ne t ht hne x hx⟩

/-- Product rule for `s ↦ T.realOperator (t - s) (S s x)` when `S` is a fundamental solution. -/
private theorem hasDerivAt_realOperator_sub_fundamental
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} {S : ℝ → X →L[ℝ] X} (hS : IsFundamentalSolution T A₁ τ S)
    {t s : ℝ} (hs0 : 0 < s) (hst : s < t) (hsne : s ≠ τ) {x : X} (hx : x ∈ T.domain) :
    HasDerivAt (fun r => T.realOperator (t - r) (S r x))
      (T.realOperator (t - s) (A₁ (S (s - τ) x))) s := by
  have hmem : S s x ∈ T.domain := hS.mem_domain s hs0.le x hx
  set D : X := T.generator ⟨S s x, by rw [T.generator_domain]; exact hmem⟩ + A₁ (S (s - τ) x)
  have hSd : HasDerivAt (fun r => S r x) D s := hS.hasDerivAt_of_ne s hs0 hsne x hx
  have hTd : HasDerivAt (fun r => T.realOperator (t - r) (S s x))
      (-(T.realOperator (t - s) (T.generator ⟨S s x, by rw [T.generator_domain]; exact hmem⟩)))
      s := by
    have h0 := (T.realOperator_hasDerivWithinAt_Ici ⟨S s x, hmem⟩
      (sub_nonneg.mpr hst.le)).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hst))
    rw [T.realOperator_generator_map ⟨S s x, hmem⟩] at h0
    simpa [Function.comp_def] using h0.scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  rw [hasDerivAt_iff_tendsto_slope]
  have hsub_t : Tendsto (fun r : ℝ => t - r) (𝓝[≠] s) (𝓝 (t - s)) :=
    ((continuous_const (y := t)).sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hadd := (T.tendsto_realOperator_apply hsub_t (hasDerivAt_iff_tendsto_slope.mp hSd)).add
    (hasDerivAt_iff_tendsto_slope.mp hTd)
  rw [show T.realOperator (t - s) D +
      -(T.realOperator (t - s) (T.generator ⟨S s x, by rw [T.generator_domain]; exact hmem⟩)) =
      T.realOperator (t - s) (A₁ (S (s - τ) x)) by simp only [D, map_add]; abel] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [slope_def_module, map_smul, map_sub, smul_sub]; abel

/-- Every `IsFundamentalSolution` satisfies the left Volterra integral equation on `D(A₀)`. -/
private theorem isFundamentalSolution_volterra_of_mem_domain
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {S : ℝ → X →L[ℝ] X} (hS : IsFundamentalSolution T A₁ τ S)
    {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ T.domain) :
    S t x = T.realOperator t x +
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (S (s - τ) x)) := by
  set g : ℝ → X := fun s => T.realOperator (t - s) (S s x)
  set f : ℝ → X := fun s => T.realOperator (t - s) (A₁ (S (s - τ) x))
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      ((hS.strongCont x).mono fun _ hs => hs.1)
  have hf_zero : ∀ s, 0 < s → s < τ → f s = 0 := fun s hs0 hsτ => by
    simp [f, hS.eq_zero_of_Ico (s - τ) (by linarith) (sub_neg.mpr hsτ)]
  have hint_eq : ∫ s in (0 : ℝ)..t, f s = g t - g 0 := by
    by_cases htle : t ≤ τ
    · obtain ⟨hint, _⟩ := intervalIntegrable_zero_of_eq_zero_Ioo ht
        fun s hs0 hst => hf_zero s hs0 (lt_of_lt_of_le hst htle)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont
        (fun s hs => hasDerivAt_realOperator_sub_fundamental T A₁ hS hs.1 hs.2
          (ne_of_lt (lt_of_lt_of_le hs.2 htle)) hx) hint
    · push Not at htle
      obtain ⟨hint1, _⟩ := intervalIntegrable_zero_of_eq_zero_Ioo hτ.le hf_zero
      have hint2 : IntervalIntegrable f volume τ t :=
        (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
          (A₁.continuous.comp_continuousOn
            ((hS.strongCont x).comp (continuousOn_id.sub continuousOn_const)
              fun s (hs : s ∈ Set.Icc τ t) => sub_nonneg.mpr hs.1))).intervalIntegrable_of_Icc
                htle.le
      have hI1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
        (hg_cont.mono (Set.Icc_subset_Icc_right htle.le))
        (fun s hs => hasDerivAt_realOperator_sub_fundamental T A₁ hS hs.1
          (lt_trans hs.2 htle) (ne_of_lt hs.2) hx) hint1
      have hI2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htle.le
        (hg_cont.mono (Set.Icc_subset_Icc_left hτ.le))
        (fun s hs => hasDerivAt_realOperator_sub_fundamental T A₁ hS
          (lt_trans hτ hs.1) hs.2 (ne_of_gt hs.1) hx) hint2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2]; abel
  simp only [g, sub_self, sub_zero, T.realOperator_zero_apply, hS.eq_id_zero,
    ContinuousLinearMap.id_apply] at hint_eq
  exact eq_add_of_sub_eq' hint_eq.symm

/-- Any `IsFundamentalSolution T A₁ τ S` coincides with `dysonSeries T A₁ τ` on `[-τ, ∞)`. -/
theorem theorem5_isFundamentalSolution_unique
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {S : ℝ → X →L[ℝ] X} (hS : IsFundamentalSolution T A₁ τ S) :
    ∀ t ≥ -τ, S t = dysonSeries T A₁ τ t := by
  have hstep : ∀ (x : X) (_hx : x ∈ T.domain) (n : ℕ) (t : ℝ),
      -τ ≤ t → t ≤ (n : ℝ) * τ → S t x = dysonSeries T A₁ τ t x := by
    intro x hx n
    induction n with
    | zero =>
      intro t ht hle
      simp only [Nat.cast_zero, zero_mul] at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hS.eq_id_zero, dysonSeries_zero T A₁ hτ]
      · rw [hS.eq_zero_of_Ico t ht hlt, dysonSeries_of_neg T A₁ τ hlt]
    | succ n ih =>
      intro t ht hle
      by_cases ht0 : t < 0
      · rw [hS.eq_zero_of_Ico t ht ht0, dysonSeries_of_neg T A₁ τ ht0]
      · push Not at ht0
        rw [isFundamentalSolution_volterra_of_mem_domain T A₁ hτ hS ht0 hx,
          dysonSeries_volterra T A₁ hτ ht0 x]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht0] at hs
        rw [ih (s - τ) (by linarith [hs.1]) (by push_cast at hle; linarith [hs.2])]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact T.continuousLinearMap_ext_of_eqOn_domain fun x hx =>
    hstep x hx n t ht ((div_lt_iff₀ hτ).mp hn).le

end Theorem5AndRemark2

end Papers.arxiv_2110_12515

end
