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

public import Papers.arxiv_2109_06958.TSPUpperBoundMath
public import Papers.arxiv_2109_06958.TSPUpperBoundOrderStats
public import Papers.arxiv_2109_06958.TSPUpperBoundSerpentine
public import Papers.arxiv_2109_06958.TSPUpperBoundStripY

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Single-Strip Expectation Bounds for the 1-Strip-With-Swap Heuristic

This module evaluates and bounds the expected cost `stripExp m k` of the deterministic
1-strip-with-swap tour for `k` i.i.d. uniform points in a horizontal strip `[0, 1) × [j/m, (j+1)/m)`
of height `1 / m` against the analytical constants `stripMeanExp` and `swapSavingExp` from
`TSPUpperBoundMath.lean`.

## Main definitions

- `swapBlockLower`: explicit finite-`(δ, s)` lower bound on the per-block rescaled swap saving.

## Main results

- `stripExp_typical_upper_bound`: sharp rescaled upper bound on `s * stripExp m k` in the typical
  `k`-band `s * stripW * (1 - δ) + 1 ≤ k ≤ s * stripW * (1 + δ)`.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section SingleStripExpectation

/-- Explicit finite-`(δ, s)` lower bound on the per-block rescaled swap saving (converges to
`3 * swapSavingExp` as `δ → 0⁺` and `s → ∞`). -/
noncomputable def swapBlockLower (δ s : ℝ) : ℝ :=
  let w := stripW
  let α := 1 - δ
  let γ := 1 + δ
  let r := w * γ / s
  let elo : ℝ → ℝ := fun t ↦ Real.exp (-w * γ * t - r * t ^ 2)
  let ehi : ℝ → ℝ := fun t ↦ Real.exp (-w * α * t)
  (4 / 81 : ℝ) *
    (((7 / 6 : ℝ) ^ 2 *
        ((1 - ehi (1 / 2) - ehi (2 / 5) + elo (9 / 10)) / (259 / 100) +
          ((elo (1 / 2) - ehi (3 / 2)) - (ehi (9 / 10) - elo (19 / 10))) / (392 / 100))) -
      (1 / (w * α)) * (1 - elo (2 / 5) * (1 + w * α * (2 / 5))))

theorem swapBlockLower_eq (δ s : ℝ) : swapBlockLower δ s =
    (4 / 81 : ℝ) *
      (((7 / 6 : ℝ) ^ 2 *
          ((1 - Real.exp (-stripW * (1 - δ) * (1 / 2)) - Real.exp (-stripW * (1 - δ) * (2 / 5)) +
              Real.exp (-stripW * (1 + δ) * (9 / 10) -
                (stripW * (1 + δ) / s) * (9 / 10) ^ 2)) / (259 / 100) +
            ((Real.exp (-stripW * (1 + δ) * (1 / 2) -
                  (stripW * (1 + δ) / s) * (1 / 2) ^ 2) -
                Real.exp (-stripW * (1 - δ) * (3 / 2))) -
              (Real.exp (-stripW * (1 - δ) * (9 / 10)) -
                Real.exp (-stripW * (1 + δ) * (19 / 10) -
                  (stripW * (1 + δ) / s) * (19 / 10) ^ 2))) / (392 / 100))) -
        (1 / (stripW * (1 - δ))) *
          (1 - Real.exp (-stripW * (1 + δ) * (2 / 5) - (stripW * (1 + δ) / s) * (2 / 5) ^ 2) *
            (1 + stripW * (1 - δ) * (2 / 5)))) := by
  rw [swapBlockLower]

/-- Helper: integrability of `(x + C) * (β * exp(-β * x))` on `Ioi 0` for `β > 0`. -/
private theorem integrableOn_sqrt_mul_exp {β y : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) :
    IntegrableOn (fun x : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2) * (β * Real.exp (-β * x)))
      (Set.Ioi 0) volume := by
  have hx_int : IntegrableOn (fun x : ℝ ↦ x * (β * Real.exp (-β * x))) (Set.Ioi 0) volume := by
    have h1 := integrableOn_exp_mul_Ioi (a := -(β / 2)) (by linarith) 0
    refine (h1.const_mul 2).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hx0 : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : β * x / 2 ≤ Real.exp (β * x / 2) := by
      linarith [Real.add_one_le_exp (β * x / 2)]
    have hsplit : Real.exp (-β * x) = Real.exp (-(β / 2) * x) * Real.exp (-(β * x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, Real.exp_neg]
    have hpos : 0 < Real.exp (β * x / 2) := Real.exp_pos _
    have hle1 : (β * x) * (Real.exp (β * x / 2))⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    calc x * (β * (Real.exp (-(β / 2) * x) * (Real.exp (β * x / 2))⁻¹))
        = Real.exp (-(β / 2) * x) * ((β * x) * (Real.exp (β * x / 2))⁻¹) := by ring
      _ ≤ Real.exp (-(β / 2) * x) * 2 :=
          mul_le_mul_of_nonneg_left hle1 (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp (-(β / 2) * x) := mul_comm _ _
  have hdom : IntegrableOn (fun x : ℝ ↦ (x + y) * (β * Real.exp (-β * x))) (Set.Ioi 0) volume := by
    have hEq : (fun x : ℝ ↦ (x + y) * (β * Real.exp (-β * x))) =
        fun x ↦ x * (β * Real.exp (-β * x)) + (y * β) * Real.exp (-β * x) := by ext x; ring
    rw [hEq]
    exact hx_int.add ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).const_mul (y * β))
  refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Rescaled interior edge upper bound in the typical `k`-band. -/
private theorem single_edge_typical_le {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k)
    (hk_lo : s * stripW * (1 - δ) + 1 ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ s * stripW * (1 + δ)) :
    ∫ x : Fin k → ℝ,
        (∫ y : ℝ × ℝ, Real.sqrt ((s * orderGap (sortedX x) i) ^ 2 + (y.1 - y.2) ^ 2)
          ∂((yMeasure stripW).prod (yMeasure stripW)))
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) ≤
      ((1 + δ) / (1 - δ) ^ 2) * stripMeanExp := by
  have hw := stripW_pos
  have hα : 0 < 1 - δ := by linarith
  have hα_le1 : 1 - δ ≤ 1 := by linarith
  have hγ : 0 < 1 + δ := by linarith
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure hw
  let g : ℝ → ℝ := fun u ↦
    ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
      Real.sqrt ((s * u) ^ 2 + y ^ 2)
  have hg_eq : ∀ u : ℝ, ∫ y : ℝ × ℝ, Real.sqrt ((s * u) ^ 2 + (y.1 - y.2) ^ 2)
      ∂((yMeasure stripW).prod (yMeasure stripW)) = g u := fun u ↦ by
    have h1 : ∀ y : ℝ × ℝ, Real.sqrt ((s * u) ^ 2 + (y.1 - y.2) ^ 2) =
        Real.sqrt ((s * u) ^ 2 + |y.1 - y.2| ^ 2) := fun y ↦ by rw [sq_abs]
    simp_rw [h1]
    exact yDiff_integral hw (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt ((s * u) ^ 2 + t ^ 2))
  simp_rw [hg_eq]
  have hg_cont : Continuous g := by
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦
        (2 * (stripW - p.2) / stripW ^ 2) * Real.sqrt ((s * p.1) ^ 2 + p.2 ^ 2)) := by fun_prop
    refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
    let B : ℝ := (2 / stripW) * (s * (|u₀| + 1) + stripW)
    refine continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrableOn_const (hs := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
    · exact Filter.Eventually.of_forall fun u ↦
        (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
      have hu_bd : |u| ≤ |u₀| + 1 := by
        have h1 : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
        linarith [abs_sub_abs_le_abs_sub u u₀]
      have hpdf : 0 ≤ 2 * (stripW - y) / stripW ^ 2 := by
        have : 0 ≤ stripW - y := by linarith [hy.2]
        positivity
      have hpdf_le : 2 * (stripW - y) / stripW ^ 2 ≤ 2 / stripW := by
        rw [div_le_div_iff₀ (by positivity) hw]; nlinarith [hy.1]
      have hsq_le : Real.sqrt ((s * u) ^ 2 + y ^ 2) ≤ s * (|u₀| + 1) + stripW := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsu : |s * u| ≤ s * (|u₀| + 1) := by
          rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hu_bd (le_of_lt hs)
        have hsu2 : (s * u) ^ 2 ≤ (s * (|u₀| + 1)) ^ 2 := by
          rw [← sq_abs (s * u)]; nlinarith [abs_nonneg (s * u)]
        have hsu_nn : 0 ≤ s * (|u₀| + 1) := by positivity
        nlinarith [hy.1, hy.2]
      rw [Real.norm_of_nonneg (mul_nonneg hpdf (Real.sqrt_nonneg _))]
      exact mul_le_mul hpdf_le hsq_le (Real.sqrt_nonneg _) (by positivity)
    · exact Filter.Eventually.of_forall fun y ↦
        (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hg_int : IntegrableOn (fun u : ℝ ↦ g u * ((k : ℝ) * (1 - u) ^ (k - 1)))
      (Set.Ioo (0 : ℝ) 1) volume :=
    ((hg_cont.mul (by fun_prop : Continuous _)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [(integral_sortedX_gap hk i hg_cont.measurable hg_int).2]
  let H : ℝ × ℝ → ℝ := fun p ↦
    ((2 * (stripW - p.2) / stripW ^ 2) * Real.sqrt ((s * p.1) ^ 2 + p.2 ^ 2)) *
      ((k : ℝ) * (1 - p.1) ^ (k - 1))
  have hH_int : IntegrableOn H (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) stripW)
      (volume.prod volume) :=
    ((by fun_prop : Continuous H).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hlhs_fub : ∫ u in Set.Ioo (0 : ℝ) 1, g u * ((k : ℝ) * (1 - u) ^ (k - 1)) =
      ∫ y in Set.Ioo (0 : ℝ) stripW, (2 * (stripW - y) / stripW ^ 2) *
        ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt ((s * u) ^ 2 + y ^ 2) *
          ((k : ℝ) * (1 - u) ^ (k - 1)) := by
    have h1 : ∀ u : ℝ, g u * ((k : ℝ) * (1 - u) ^ (k - 1)) =
        ∫ y in Set.Ioo (0 : ℝ) stripW, H (u, y) := fun u ↦ by
      dsimp only [g, H]; rw [← integral_mul_const]
    have hH_int' : Integrable H ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) stripW))) := by
      rwa [Measure.prod_restrict]
    simp_rw [h1]
    rw [← integral_prod _ hH_int', integral_prod_symm _ hH_int']
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp only [H]; ring
  rw [hlhs_fub, stripMeanExp_eq, ← integral_const_mul]
  have hinner_le : ∀ y ∈ Set.Ioo (0 : ℝ) stripW,
      ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt ((s * u) ^ 2 + y ^ 2) *
          ((k : ℝ) * (1 - u) ^ (k - 1)) ≤
        ((1 + δ) / (1 - δ) ^ 2) *
          ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) *
            (stripW * Real.exp (-stripW * x)) := by
    intro y hy
    have hsub_x : ∫ u in Set.Ioo (0 : ℝ) 1,
          Real.sqrt ((s * u) ^ 2 + y ^ 2) * ((k : ℝ) * (1 - u) ^ (k - 1)) =
        ∫ x in Set.Ioo (0 : ℝ) s, Real.sqrt (x ^ 2 + y ^ 2) *
          (((k : ℝ) / s) * (1 - x / s) ^ (k - 1)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hs)]
      have hsc := intervalIntegral.integral_comp_mul_left
        (fun x : ℝ ↦ Real.sqrt (x ^ 2 + y ^ 2) * (((k : ℝ) / s) * (1 - x / s) ^ (k - 1)))
        (a := (0 : ℝ)) (b := 1) hs.ne'
      simp only [mul_zero, mul_one, mul_div_cancel_left₀ _ hs.ne', smul_eq_mul] at hsc
      have hsc' : ∫ x in (0 : ℝ)..s,
            Real.sqrt (x ^ 2 + y ^ 2) * (((k : ℝ) / s) * (1 - x / s) ^ (k - 1)) =
          s * ∫ u in (0 : ℝ)..1,
            Real.sqrt ((s * u) ^ 2 + y ^ 2) * (((k : ℝ) / s) * (1 - u) ^ (k - 1)) := by
        rw [hsc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      rw [hsc', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      field_simp [hs.ne']
    rw [hsub_x]
    have hdens : ∀ x ∈ Set.Ioo (0 : ℝ) s,
        Real.sqrt (x ^ 2 + y ^ 2) * (((k : ℝ) / s) * (1 - x / s) ^ (k - 1)) ≤
          ((1 + δ) / (1 - δ)) * (Real.sqrt (x ^ 2 + y ^ 2) *
            ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x))) := by
      intro x hx
      have h1 := one_sub_div_pow_le_exp (k - 1) hs (le_of_lt hx.2)
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
      have hexp_le : Real.exp (-((k - 1 : ℕ) : ℝ) * x / s) ≤
          Real.exp (-(1 - δ) * stripW * x) := by
        apply Real.exp_le_exp.mpr
        rw [hk1_cast, show -(1 - δ) * stripW * x = -(s * stripW * (1 - δ)) * x / s by
          field_simp [hs.ne']]
        apply div_le_div_of_nonneg_right _ (le_of_lt hs)
        nlinarith [hx.1]
      have hks : (k : ℝ) / s ≤ (1 + δ) * stripW := (div_le_iff₀ hs).mpr (by linarith)
      have hprod : ((k : ℝ) / s) * (1 - x / s) ^ (k - 1) ≤
          ((1 + δ) / (1 - δ)) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) := by
        have hfac : ((1 + δ) / (1 - δ)) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) =
            ((1 + δ) * stripW) * Real.exp (-(1 - δ) * stripW * x) := by field_simp [hα.ne']
        rw [hfac]
        exact mul_le_mul hks (h1.trans hexp_le) (pow_nonneg (sub_nonneg.mpr
          ((div_le_one hs).mpr (le_of_lt hx.2))) _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg (x ^ 2 + y ^ 2))]
    have hstep1 : ∫ x in Set.Ioo (0 : ℝ) s,
          Real.sqrt (x ^ 2 + y ^ 2) * (((k : ℝ) / s) * (1 - x / s) ^ (k - 1)) ≤
        ((1 + δ) / (1 - δ)) *
          ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) *
            ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) := by
      have hIoo_sub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx.1
      have hβ_int : IntegrableOn (fun x : ℝ ↦
            Real.sqrt (x ^ 2 + y ^ 2) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)))
          (Set.Ioi 0) volume := by
        convert integrableOn_sqrt_mul_exp (mul_pos hα hw) (le_of_lt hy.1) using 1
        ext x; congr 3; ring
      have hmono1 := setIntegral_mono_on
        ((by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        ((hβ_int.mono_set hIoo_sub).const_mul ((1 + δ) / (1 - δ))) measurableSet_Ioo hdens
      rw [integral_const_mul] at hmono1
      have hmono2 : ∫ x in Set.Ioo (0 : ℝ) s,
            Real.sqrt (x ^ 2 + y ^ 2) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) ≤
          ∫ x in Set.Ioi (0 : ℝ),
            Real.sqrt (x ^ 2 + y ^ 2) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) :=
        setIntegral_mono_set hβ_int (Filter.Eventually.of_forall fun x ↦ by positivity)
          (Filter.Eventually.of_forall hIoo_sub)
      exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
    have hstep2 : ∫ x in Set.Ioi (0 : ℝ),
          Real.sqrt (x ^ 2 + y ^ 2) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) ≤
        (1 / (1 - δ)) * ∫ t in Set.Ioi (0 : ℝ),
          Real.sqrt (t ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * t)) := by
      have hchg := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ Real.sqrt ((t / (1 - δ)) ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * t)))
        (a := (0 : ℝ)) hα
      simp only [mul_zero, mul_div_cancel_left₀ _ hα.ne', smul_eq_mul] at hchg
      have hlhs_eq : ∫ x in Set.Ioi (0 : ℝ),
            Real.sqrt (x ^ 2 + y ^ 2) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x)) =
          ∫ t in Set.Ioi (0 : ℝ),
            Real.sqrt ((t / (1 - δ)) ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * t)) := by
        have h1 : (fun x : ℝ ↦
              Real.sqrt (x ^ 2 + y ^ 2) * ((1 - δ) * stripW * Real.exp (-(1 - δ) * stripW * x))) =
            fun x ↦ (1 - δ) *
              (Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * ((1 - δ) * x)))) := by
          ext x; ring_nf
        rw [h1, integral_const_mul, hchg, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      rw [hlhs_eq, ← integral_const_mul]
      have hpt : ∀ t : ℝ,
          Real.sqrt ((t / (1 - δ)) ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * t)) ≤
          (1 / (1 - δ)) *
            (Real.sqrt (t ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * t))) := fun t ↦ by
        have hsq : Real.sqrt ((t / (1 - δ)) ^ 2 + y ^ 2) ≤
            (1 / (1 - δ)) * Real.sqrt (t ^ 2 + y ^ 2) := by
          rw [← Real.sqrt_sq (show 0 ≤ 1 / (1 - δ) by positivity), ← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          have hinv : 1 ≤ (1 / (1 - δ)) ^ 2 := by
            rw [one_div, inv_pow, one_le_inv₀ (pow_pos hα 2)]; nlinarith
          have : (1 / (1 - δ)) ^ 2 * (t ^ 2 + y ^ 2) =
              (t / (1 - δ)) ^ 2 + (1 / (1 - δ)) ^ 2 * y ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg y]
        have he_nn : 0 ≤ stripW * Real.exp (-stripW * t) := by positivity
        linarith [mul_le_mul_of_nonneg_right hsq he_nn]
      have hint_w := integrableOn_sqrt_mul_exp hw (le_of_lt hy.1)
      have hint_lhs : IntegrableOn (fun t : ℝ ↦
            Real.sqrt ((t / (1 - δ)) ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * t)))
          (Set.Ioi 0) volume := by
        refine (hint_w.const_mul (1 / (1 - δ))).mono'
          (by fun_prop : Continuous _).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t _ ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt t
      exact setIntegral_mono_on hint_lhs (hint_w.const_mul (1 / (1 - δ))) measurableSet_Ioi
        fun t _ ↦ hpt t
    calc ∫ x in Set.Ioo (0 : ℝ) s,
          Real.sqrt (x ^ 2 + y ^ 2) * (((k : ℝ) / s) * (1 - x / s) ^ (k - 1))
        ≤ ((1 + δ) / (1 - δ)) *
            ((1 / (1 - δ)) *
              ∫ t in Set.Ioi (0 : ℝ), Real.sqrt (t ^ 2 + y ^ 2) *
                (stripW * Real.exp (-stripW * t))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ = ((1 + δ) / (1 - δ) ^ 2) *
            ∫ t in Set.Ioi (0 : ℝ), Real.sqrt (t ^ 2 + y ^ 2) *
              (stripW * Real.exp (-stripW * t)) := by
          rw [← mul_assoc]; congr 1; field_simp [hα.ne']
  have hRHS_int : IntegrableOn (fun y : ℝ ↦ ((1 + δ) / (1 - δ) ^ 2) *
        ((2 * (stripW - y) / stripW ^ 2) *
          ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) *
            (stripW * Real.exp (-stripW * x)))) (Set.Ioo (0 : ℝ) stripW) volume := by
    have hcont_rhs : Continuous (fun y : ℝ ↦
        ∫ x in Set.Ioi (0 : ℝ), Real.sqrt (x ^ 2 + y ^ 2) * (stripW * Real.exp (-stripW * x))) := by
      refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
      refine continuousAt_of_dominated
        (bound := fun x ↦ Real.sqrt (x ^ 2 + (|y₀| + 1) ^ 2) * (stripW * Real.exp (-stripW * x)))
        (Filter.Eventually.of_forall fun y ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
        ?_ (integrableOn_sqrt_mul_exp hw (by positivity))
        (Filter.Eventually.of_forall fun x ↦ (by fun_prop : Continuous _).continuousAt)
      refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x _ ↦ ?_)
      have hy_bd : |y| ≤ |y₀| + 1 := by
        have h1 : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy
        linarith [abs_sub_abs_le_abs_sub y y₀]
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
      rw [← sq_abs y]; nlinarith [abs_nonneg y]
    exact ((continuous_const.mul ((by fun_prop : Continuous _).mul hcont_rhs)).integrableOn_Icc
      ).mono_set Set.Ioo_subset_Icc_self
  have hLHS_int : IntegrableOn (fun y : ℝ ↦ (2 * (stripW - y) / stripW ^ 2) *
        ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt ((s * u) ^ 2 + y ^ 2) *
          ((k : ℝ) * (1 - u) ^ (k - 1))) (Set.Ioo (0 : ℝ) stripW) volume := by
    have h1 : Continuous (fun y : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
        Real.sqrt ((s * u) ^ 2 + y ^ 2) * ((k : ℝ) * (1 - u) ^ (k - 1))) := by
      refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
      refine continuousAt_of_dominated (bound := fun _ ↦ (s + (|y₀| + 1)) * (k : ℝ))
        (Filter.Eventually.of_forall fun y ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
        ?_ (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (Filter.Eventually.of_forall fun u ↦ (by fun_prop : Continuous _).continuousAt)
      refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hy_bd : |y| ≤ |y₀| + 1 := by
        have h1 : |y - y₀| < 1 := by simpa [Real.dist_eq] using hy
        linarith [abs_sub_abs_le_abs_sub y y₀]
      have h1u : 0 ≤ 1 - u := by linarith [hu.2]
      have h1u_le : (1 - u) ^ (k - 1) ≤ 1 := pow_le_one₀ h1u (by linarith [hu.1])
      have hsq : Real.sqrt ((s * u) ^ 2 + y ^ 2) ≤ s + (|y₀| + 1) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hsu_le : s * u ≤ s := by nlinarith [hu.2]
        have hsu_nn : 0 ≤ s * u := by nlinarith [hu.1]
        have hy2 : y ^ 2 ≤ (|y₀| + 1) ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
        have hy0_nn : 0 ≤ |y₀| + 1 := by positivity
        nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc Real.sqrt ((s * u) ^ 2 + y ^ 2) * ((k : ℝ) * (1 - u) ^ (k - 1))
          ≤ (s + (|y₀| + 1)) * ((k : ℝ) * 1) :=
            mul_le_mul hsq (mul_le_mul_of_nonneg_left h1u_le (Nat.cast_nonneg k)) (by positivity)
              (by positivity)
        _ = (s + (|y₀| + 1)) * (k : ℝ) := by ring
    exact (((by fun_prop : Continuous _).mul h1).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioo fun y hy ↦ ?_
  have hpdf_nn : 0 ≤ 2 * (stripW - y) / stripW ^ 2 := by
    have : 0 ≤ stripW - y := by linarith [hy.2]
    positivity
  linarith [mul_le_mul_of_nonneg_left (hinner_le y hy) hpdf_nn]

/-- Explicit `x`-gap integral evaluation for the 4-point block lower bound. -/
private theorem single_block_LB_ge {s δ : ℝ} (hs4 : 4 ≤ s) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk4 : 4 ≤ k) (i1 i2 i3 : Fin k) (hi2_pos : 0 < i2.val)
    (hne12 : i1 ≠ i2) (hne32 : i3 ≠ i2)
    (hk_lo : s * stripW * (1 - δ) + 1 ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ s * stripW * (1 + δ)) :
    swapBlockLower δ s ≤
      ∫ x : Fin k → ℝ,
        (if s * orderGap (sortedX x) i2 ≤ 2 / 5 then
          ((2 / 81 : ℝ) * (7 / 6) ^ 2) * wStep (s * orderGap (sortedX x) i1) +
          ((2 / 81 : ℝ) * (7 / 6) ^ 2) * wStep (s * orderGap (sortedX x) i3) -
          (4 / 81 : ℝ) * (s * orderGap (sortedX x) i2)
        else 0) ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) := by
  have hs : 0 < s := by linarith
  have hw := stripW_pos
  have hα : 0 < 1 - δ := by linarith
  let μx := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  have hgap_nn : ∀ x : Fin k → ℝ, 0 ≤ orderGap (sortedX x) i2 := fun x ↦ by
    rw [orderGap_succ _ hi2_pos]
    exact sub_nonneg.mpr (monotone_sortedX x (by simp [Fin.le_def]))
  have hmeas_gap : ∀ j : Fin k, Measurable (fun x : Fin k → ℝ ↦ orderGap (sortedX x) j) := by
    intro j
    by_cases hj : 0 < j.val
    · have hEq : (fun x : Fin k → ℝ ↦ orderGap (sortedX x) j) =
          fun x ↦ sortedX x j - sortedX x ⟨j.val - 1, by omega⟩ :=
        funext fun x ↦ orderGap_succ _ hj
      rw [hEq]
      exact ((measurable_pi_apply j).comp (measurable_sortedX k)).sub
        ((measurable_pi_apply _).comp (measurable_sortedX k))
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by change j.val = 0; omega)
      have hEq : (fun x : Fin k → ℝ ↦ orderGap (sortedX x) j) =
          fun x ↦ sortedX x ⟨0, by omega⟩ := funext fun x ↦ by rw [hj0, orderGap_zero]
      rw [hEq]; exact (measurable_pi_apply _).comp (measurable_sortedX k)
  let p1 : Fin k → (Fin k → ℝ) → ℝ := fun j x ↦
    if orderGap (sortedX x) j ≤ (1 / 2) / s ∧ orderGap (sortedX x) i2 ≤ (2 / 5) / s
    then 1 else 0
  let p2 : Fin k → (Fin k → ℝ) → ℝ := fun j x ↦
    if (1 / 2) / s < orderGap (sortedX x) j ∧ orderGap (sortedX x) j ≤ (3 / 2) / s ∧
        orderGap (sortedX x) i2 ≤ (2 / 5) / s
    then 1 else 0
  let m2 : (Fin k → ℝ) → ℝ := fun x ↦
    if orderGap (sortedX x) i2 ≤ (2 / 5) / s then orderGap (sortedX x) i2 else 0
  have hint_p1 : ∀ j : Fin k, Integrable (p1 j) μx := fun j ↦
    Integrable.of_bound (Measurable.ite
      ((measurableSet_le (hmeas_gap j) measurable_const).inter
        (measurableSet_le (hmeas_gap i2) measurable_const))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [p1]; split_ifs <;> norm_num)
  have hint_p2 : ∀ j : Fin k, Integrable (p2 j) μx := fun j ↦
    Integrable.of_bound (Measurable.ite
      ((measurableSet_lt measurable_const (hmeas_gap j)).inter
        ((measurableSet_le (hmeas_gap j) measurable_const).inter
          (measurableSet_le (hmeas_gap i2) measurable_const)))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [p2]; split_ifs <;> norm_num)
  have hint_m2 : Integrable m2 μx :=
    Integrable.of_bound (Measurable.ite (measurableSet_le (hmeas_gap i2) measurable_const)
      (hmeas_gap i2) measurable_const).aestronglyMeasurable ((2 / 5) / s)
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [m2]; split_ifs with hle
        · rw [Real.norm_of_nonneg (hgap_nn x)]; exact hle
        · rw [norm_zero]; positivity)
  have hLB_decomp : (fun x : Fin k → ℝ ↦
      if s * orderGap (sortedX x) i2 ≤ 2 / 5 then
        ((2 / 81 : ℝ) * (7 / 6) ^ 2) * wStep (s * orderGap (sortedX x) i1) +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2) * wStep (s * orderGap (sortedX x) i3) -
        (4 / 81 : ℝ) * (s * orderGap (sortedX x) i2)
      else 0) = fun x ↦
      (((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * p1 i1 x +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * p2 i1 x) +
      (((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * p1 i3 x +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * p2 i3 x) -
      ((4 / 81 : ℝ) * s) * m2 x := by
    ext x
    have hiff2 : s * orderGap (sortedX x) i2 ≤ 2 / 5 ↔ orderGap (sortedX x) i2 ≤ (2 / 5) / s :=
      ⟨fun h ↦ (le_div_iff₀ hs).mpr (by linarith), fun h ↦ by linarith [(le_div_iff₀ hs).mp h]⟩
    have hw_eq : ∀ j : Fin k,
        (if orderGap (sortedX x) i2 ≤ (2 / 5) / s
          then wStep (s * orderGap (sortedX x) j) else 0) =
          (100 / 259 : ℝ) * p1 j x + (100 / 392 : ℝ) * p2 j x := fun j ↦ by
      have h1 : s * orderGap (sortedX x) j ≤ 1 / 2 ↔ orderGap (sortedX x) j ≤ (1 / 2) / s :=
        ⟨fun h ↦ (le_div_iff₀ hs).mpr (by linarith), fun h ↦ by linarith [(le_div_iff₀ hs).mp h]⟩
      have h3 : s * orderGap (sortedX x) j ≤ 3 / 2 ↔ orderGap (sortedX x) j ≤ (3 / 2) / s :=
        ⟨fun h ↦ (le_div_iff₀ hs).mpr (by linarith), fun h ↦ by linarith [(le_div_iff₀ hs).mp h]⟩
      dsimp only [p1, p2]
      rw [wStep_eq]
      by_cases hc : orderGap (sortedX x) i2 ≤ (2 / 5) / s
      · by_cases ha : orderGap (sortedX x) j ≤ (1 / 2) / s
        · have ha' : s * orderGap (sortedX x) j ≤ 1 / 2 := h1.mpr ha
          have hnot : ¬ (1 / 2) / s < orderGap (sortedX x) j := not_lt.mpr ha
          simp only [hc, ha, ha', hnot, and_true, false_and, ↓reduceIte]; ring
        · have ha' : ¬ s * orderGap (sortedX x) j ≤ 1 / 2 := fun h ↦ ha (h1.mp h)
          have hgt : (1 / 2) / s < orderGap (sortedX x) j := lt_of_not_ge ha
          by_cases hb : orderGap (sortedX x) j ≤ (3 / 2) / s
          · have hb' : s * orderGap (sortedX x) j ≤ 3 / 2 := h3.mpr hb
            simp only [hc, ha, ha', hgt, hb, hb', and_true, ↓reduceIte]; ring
          · have hb' : ¬ s * orderGap (sortedX x) j ≤ 3 / 2 := fun h ↦ hb (h3.mp h)
            simp only [hc, ha, ha', hgt, hb, hb', and_true, and_false, ↓reduceIte]; ring
      · simp only [hc, and_false, ↓reduceIte]; ring
    dsimp only [m2]
    by_cases hc : orderGap (sortedX x) i2 ≤ (2 / 5) / s
    · have hc' : s * orderGap (sortedX x) i2 ≤ 2 / 5 := hiff2.mpr hc
      have h1 := hw_eq i1; have h3 := hw_eq i3
      simp only [hc, hc', ↓reduceIte] at h1 h3 ⊢
      rw [h1, h3]; ring
    · have hc' : ¬ s * orderGap (sortedX x) i2 ≤ 2 / 5 := fun h ↦ hc (hiff2.mp h)
      have h1 := hw_eq i1; have h3 := hw_eq i3
      simp only [hc, hc', ↓reduceIte] at h1 h3 ⊢
      linarith
  have hiA : Integrable (fun x ↦
      ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * p1 i1 x +
      ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * p2 i1 x) μx :=
    ((hint_p1 i1).const_mul _).add ((hint_p2 i1).const_mul _)
  have hiB : Integrable (fun x ↦
      ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * p1 i3 x +
      ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * p2 i3 x) μx :=
    ((hint_p1 i3).const_mul _).add ((hint_p2 i3).const_mul _)
  have hiAB : Integrable (fun x ↦
      (((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * p1 i1 x +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * p2 i1 x) +
      (((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * p1 i3 x +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * p2 i3 x)) μx := hiA.add hiB
  rw [hLB_decomp, integral_sub hiAB (hint_m2.const_mul _), integral_add hiA hiB,
    integral_add ((hint_p1 i1).const_mul _) ((hint_p2 i1).const_mul _),
    integral_add ((hint_p1 i3).const_mul _) ((hint_p2 i3).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have hsum1 : (1 / 2 : ℝ) / s + (2 / 5) / s ≤ 1 := by rw [← add_div, div_le_one hs]; linarith
  have hsum2 : (3 / 2 : ℝ) / s + (2 / 5) / s ≤ 1 := by rw [← add_div, div_le_one hs]; linarith
  have hp1_1 := integral_sortedX_twoGaps_indicator (by omega : 2 ≤ k) hne12
    (by positivity) (by positivity) hsum1
  have hp1_3 := integral_sortedX_twoGaps_indicator (by omega : 2 ≤ k) hne32
    (by positivity) (by positivity) hsum1
  have hp2_1 := integral_sortedX_twoGaps_band_indicator (by omega : 2 ≤ k) hne12
    (a₁ := (1 / 2 : ℝ) / s) (a₂ := (3 / 2 : ℝ) / s) (c := (2 / 5 : ℝ) / s)
    (by positivity) (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hs))
    (by positivity) hsum2
  have hp2_3 := integral_sortedX_twoGaps_band_indicator (by omega : 2 ≤ k) hne32
    (a₁ := (1 / 2 : ℝ) / s) (a₂ := (3 / 2 : ℝ) / s) (c := (2 / 5 : ℝ) / s)
    (by positivity) (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hs))
    (by positivity) hsum2
  have hm2_v := integral_sortedX_gap_indicator_mul (by omega : 1 ≤ k) i2
    (c := (2 / 5) / s) (by positivity) ((div_le_one hs).mpr (by linarith))
  dsimp only [p1, p2, m2]
  rw [hp1_1, hp1_3, hp2_1, hp2_3, hm2_v]
  have hpow_hi : ∀ {t : ℝ}, 0 ≤ t → t ≤ 2 →
      (1 - t / s) ^ k ≤ Real.exp (-stripW * (1 - δ) * t) := fun {t} ht0 ht2 ↦ by
    refine (one_sub_div_pow_le_exp k hs (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    rw [show -stripW * (1 - δ) * t = -(s * stripW * (1 - δ)) * t / s by field_simp [hs.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hs)
  have hpow_lo : ∀ {t : ℝ}, 0 ≤ t → t ≤ 2 →
      Real.exp (-stripW * (1 + δ) * t - (stripW * (1 + δ) / s) * t ^ 2) ≤ (1 - t / s) ^ k :=
    fun {t} ht0 ht2 ↦ by
      refine (Real.exp_le_exp.mpr ?_).trans (exp_le_one_sub_div_pow k ht0 hs (by linarith))
      have h1 : -stripW * (1 + δ) * t ≤ -(k : ℝ) * t / s := by
        rw [show -stripW * (1 + δ) * t = -(s * stripW * (1 + δ)) * t / s by field_simp [hs.ne']]
        exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hs)
      have h2 : -(stripW * (1 + δ) / s) * t ^ 2 ≤ -((k : ℝ) * t ^ 2 / s ^ 2) := by
        rw [show -(stripW * (1 + δ) / s) * t ^ 2 = -(s * stripW * (1 + δ)) * t ^ 2 / s ^ 2 by
          field_simp [hs.ne'], show -((k : ℝ) * t ^ 2 / s ^ 2) = -(k : ℝ) * t ^ 2 / s ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) (by positivity)
      linarith only [h1, h2]
  have hsub9 : 1 - (1 / 2 : ℝ) / s - (2 / 5) / s = 1 - (9 / 10 : ℝ) / s := by ring
  have hsub19 : 1 - (3 / 2 : ℝ) / s - (2 / 5) / s = 1 - (19 / 10 : ℝ) / s := by ring
  rw [hsub9, hsub19]
  have hhi12 := hpow_hi (t := 1 / 2) (by norm_num) (by norm_num)
  have hhi25 := hpow_hi (t := 2 / 5) (by norm_num) (by norm_num)
  have hhi32 := hpow_hi (t := 3 / 2) (by norm_num) (by norm_num)
  have hhi910 := hpow_hi (t := 9 / 10) (by norm_num) (by norm_num)
  have hlo12 := hpow_lo (t := 1 / 2) (by norm_num) (by norm_num)
  have hlo25 := hpow_lo (t := 2 / 5) (by norm_num) (by norm_num)
  have hlo910 := hpow_lo (t := 9 / 10) (by norm_num) (by norm_num)
  have hlo1910 := hpow_lo (t := 19 / 10) (by norm_num) (by norm_num)
  have hm2_le : s * ((1 - (1 - (2 / 5) / s) ^ k * (1 + (k : ℝ) * ((2 / 5) / s))) /
        ((k : ℝ) + 1)) ≤
      (1 / (stripW * (1 - δ))) *
        (1 - Real.exp (-stripW * (1 + δ) * (2 / 5) - (stripW * (1 + δ) / s) * (2 / 5) ^ 2) *
          (1 + stripW * (1 - δ) * (2 / 5))) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac1 : s / ((k : ℝ) + 1) ≤ 1 / (stripW * (1 - δ)) := by
      rw [div_le_div_iff₀ hk1_pos (mul_pos hw hα)]; linarith
    have h1k : 1 + stripW * (1 - δ) * (2 / 5) ≤ 1 + (k : ℝ) * ((2 / 5) / s) := by
      have : stripW * (1 - δ) ≤ (k : ℝ) / s := (le_div_iff₀ hs).mpr (by linarith)
      have hmul : (k : ℝ) * ((2 / 5) / s) = ((k : ℝ) / s) * (2 / 5) := by ring
      rw [hmul]; linarith
    have hprod_ge : Real.exp (-stripW * (1 + δ) * (2 / 5) -
          (stripW * (1 + δ) / s) * (2 / 5) ^ 2) * (1 + stripW * (1 - δ) * (2 / 5)) ≤
        (1 - (2 / 5) / s) ^ k * (1 + (k : ℝ) * ((2 / 5) / s)) :=
      mul_le_mul hlo25 h1k (by positivity) (pow_nonneg (sub_nonneg.mpr
        ((div_le_one hs).mpr (by linarith))) _)
    have hnum_nn : 0 ≤ 1 - (1 - (2 / 5) / s) ^ k * (1 + (k : ℝ) * ((2 / 5) / s)) := by
      have hnn : 0 ≤ ∫ x, (if orderGap (sortedX x) i2 ≤ (2 / 5) / s
          then orderGap (sortedX x) i2 else 0) ∂μx :=
        integral_nonneg fun x ↦ by
          split_ifs
          · exact hgap_nn x
          · exact le_rfl
      rw [hm2_v] at hnn
      exact (div_nonneg_iff.mp hnn).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    rw [show s * ((1 - (1 - (2 / 5) / s) ^ k * (1 + (k : ℝ) * ((2 / 5) / s))) /
        ((k : ℝ) + 1)) =
      (s / ((k : ℝ) + 1)) * (1 - (1 - (2 / 5) / s) ^ k * (1 + (k : ℝ) * ((2 / 5) / s))) by ring]
    exact mul_le_mul hfac1 (by linarith only [hprod_ge]) hnum_nn (by positivity)
  set A1 := 1 - (1 - (1 / 2) / s) ^ k - (1 - (2 / 5) / s) ^ k + (1 - (9 / 10) / s) ^ k
  set A2 := ((1 - (1 / 2) / s) ^ k - (1 - (3 / 2) / s) ^ k) -
    ((1 - (9 / 10) / s) ^ k - (1 - (19 / 10) / s) ^ k)
  set M2 := (1 - (1 - (2 / 5) / s) ^ k * (1 + (k : ℝ) * ((2 / 5) / s))) / ((k : ℝ) + 1)
  have h1a : 1 - Real.exp (-stripW * (1 - δ) * (1 / 2)) -
      Real.exp (-stripW * (1 - δ) * (2 / 5)) +
      Real.exp (-stripW * (1 + δ) * (9 / 10) - (stripW * (1 + δ) / s) * (9 / 10) ^ 2) ≤ A1 := by
    dsimp only [A1]; linarith only [hhi12, hhi25, hlo910]
  have h1b : (Real.exp (-stripW * (1 + δ) * (1 / 2) - (stripW * (1 + δ) / s) * (1 / 2) ^ 2) -
        Real.exp (-stripW * (1 - δ) * (3 / 2))) -
      (Real.exp (-stripW * (1 - δ) * (9 / 10)) -
        Real.exp (-stripW * (1 + δ) * (19 / 10) -
          (stripW * (1 + δ) / s) * (19 / 10) ^ 2)) ≤ A2 := by
    dsimp only [A2]; linarith only [hlo12, hhi32, hhi910, hlo1910]
  have hrhs_eq : (((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * A1 +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * A2) +
      (((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 259)) * A1 +
        ((2 / 81 : ℝ) * (7 / 6) ^ 2 * (100 / 392)) * A2) -
      ((4 / 81 : ℝ) * s) * M2 =
      (4 / 81 : ℝ) * ((7 / 6 : ℝ) ^ 2 * (A1 / (259 / 100) + A2 / (392 / 100)) - s * M2) := by ring
  rw [swapBlockLower_eq, hrhs_eq]
  linarith only [h1a, h1b, hm2_le]

/-- Rescaled 4-point swap block saving lower bound in the typical `k`-band (`s ≥ 4`, `k ≥ 4`). -/
private theorem single_block_saving_ge {s δ : ℝ} (hs4 : 4 ≤ s) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k : ℕ} (hk4 : 4 ≤ k) (b : Fin ((k - 1) / 3))
    (hk_lo : s * stripW * (1 - δ) + 1 ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ s * stripW * (1 + δ)) :
    let i1 : Fin k := ⟨3 * b.val + 1, by omega⟩
    let i2 : Fin k := ⟨3 * b.val + 2, by omega⟩
    let i3 : Fin k := ⟨3 * b.val + 3, by omega⟩
    swapBlockLower δ s ≤
      ∫ x : Fin k → ℝ,
        (∫ y : Fin 4 → ℝ,
          max 0 ((Real.sqrt ((s * orderGap (sortedX x) i1) ^ 2 + (y 1 - y 0) ^ 2) +
              Real.sqrt ((s * orderGap (sortedX x) i3) ^ 2 + (y 3 - y 2) ^ 2)) -
            (Real.sqrt ((s * (orderGap (sortedX x) i1 + orderGap (sortedX x) i2)) ^ 2 +
                (y 2 - y 0) ^ 2) +
              Real.sqrt ((s * (orderGap (sortedX x) i2 + orderGap (sortedX x) i3)) ^ 2 +
                (y 3 - y 1) ^ 2)))
          ∂Measure.pi (fun _ : Fin 4 ↦ yMeasure stripW))
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) := by
  intro i1 i2 i3
  have hs : 0 < s := by linarith
  have hw := stripW_pos
  have hα : 0 < 1 - δ := by linarith
  have hγ : 0 < 1 + δ := by linarith
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure hw
  let μx := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  let μ4 := Measure.pi (fun _ : Fin 4 ↦ yMeasure stripW)
  let E : Set (Fin 4 → ℝ) := { y | swapEventY y }
  have hgap_nn : ∀ (x : Fin k → ℝ) (i : Fin k), 0 < i.val → 0 ≤ orderGap (sortedX x) i := by
    intro x i hi
    rw [orderGap_succ _ hi]
    exact sub_nonneg.mpr (monotone_sortedX x (by simp [Fin.le_def]))
  -- Lower bound the inner `y`-integral pointwise via `scaledBlockSaving_ge`.
  let LB : (Fin k → ℝ) → ℝ := fun x ↦
    if s * orderGap (sortedX x) i2 ≤ 2 / 5 then
      ((2 / 81 : ℝ) * (7 / 6) ^ 2) * wStep (s * orderGap (sortedX x) i1) +
      ((2 / 81 : ℝ) * (7 / 6) ^ 2) * wStep (s * orderGap (sortedX x) i3) -
      (4 / 81 : ℝ) * (s * orderGap (sortedX x) i2)
    else 0
  have hinner_ge : ∀ x : Fin k → ℝ, LB x ≤
      ∫ y : Fin 4 → ℝ,
        max 0 ((Real.sqrt ((s * orderGap (sortedX x) i1) ^ 2 + (y 1 - y 0) ^ 2) +
            Real.sqrt ((s * orderGap (sortedX x) i3) ^ 2 + (y 3 - y 2) ^ 2)) -
          (Real.sqrt ((s * (orderGap (sortedX x) i1 + orderGap (sortedX x) i2)) ^ 2 +
              (y 2 - y 0) ^ 2) +
            Real.sqrt ((s * (orderGap (sortedX x) i2 + orderGap (sortedX x) i3)) ^ 2 +
              (y 3 - y 1) ^ 2))) ∂μ4 := by
    intro x
    set X1 := s * orderGap (sortedX x) i1
    set X2 := s * orderGap (sortedX x) i2
    set X3 := s * orderGap (sortedX x) i3
    have hX1 : 0 ≤ X1 := mul_nonneg (le_of_lt hs) (hgap_nn x i1 (by simp [i1]))
    have hX2 : 0 ≤ X2 := mul_nonneg (le_of_lt hs) (hgap_nn x i2 (by simp [i2]))
    have hX3 : 0 ≤ X3 := mul_nonneg (le_of_lt hs) (hgap_nn x i3 (by simp [i3]))
    have hsw_int := swapEventY_integrals
    have hswap_meas : MeasurableSet { y : Fin 4 → ℝ | swapEventY y } := by
      have h1 : MeasurableSet { y : Fin 4 → ℝ | y 0 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧
          y 2 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧ y 1 ∈ Set.Ioo (2 * stripW / 3) stripW ∧
          y 3 ∈ Set.Ioo (2 * stripW / 3) stripW } :=
        (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
          ((measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
            ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
              (measurableSet_Ioo.preimage (measurable_pi_apply 3))))
      have h2 : MeasurableSet { y : Fin 4 → ℝ | y 0 ∈ Set.Ioo (2 * stripW / 3) stripW ∧
          y 2 ∈ Set.Ioo (2 * stripW / 3) stripW ∧ y 1 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧
          y 3 ∈ Set.Ioo (0 : ℝ) (stripW / 3) } :=
        (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
          ((measurableSet_Ioo.preimage (measurable_pi_apply 2)).inter
            ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
              (measurableSet_Ioo.preimage (measurable_pi_apply 3))))
      have hE_eq : { y : Fin 4 → ℝ | swapEventY y } =
          { y : Fin 4 → ℝ | y 0 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧
              y 2 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧ y 1 ∈ Set.Ioo (2 * stripW / 3) stripW ∧
              y 3 ∈ Set.Ioo (2 * stripW / 3) stripW } ∪
          { y : Fin 4 → ℝ | y 0 ∈ Set.Ioo (2 * stripW / 3) stripW ∧
              y 2 ∈ Set.Ioo (2 * stripW / 3) stripW ∧ y 1 ∈ Set.Ioo (0 : ℝ) (stripW / 3) ∧
              y 3 ∈ Set.Ioo (0 : ℝ) (stripW / 3) } := by
        ext y; exact swapEventY_iff y
      rw [hE_eq]
      exact h1.union h2
    have hae4 : ∀ᵐ y : Fin 4 → ℝ ∂μ4, ∀ j : Fin 4, y j ∈ Set.Ioo (0 : ℝ) stripW := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ yMeasure stripW) j
      have h1 : ∀ᵐ t : ℝ ∂yMeasure stripW, t ∈ Set.Ioo (0 : ℝ) stripW := by
        rw [ae_iff]
        change yMeasure stripW (Set.Ioo (0 : ℝ) stripW)ᶜ = 0
        rw [yMeasure_eq, smul_apply, Measure.restrict_apply measurableSet_Ioo.compl]
        simp
      exact hmp.quasiMeasurePreserving.ae h1
    have hRHS_int : Integrable (fun y : Fin 4 → ℝ ↦
        max 0 ((Real.sqrt (X1 ^ 2 + (y 1 - y 0) ^ 2) + Real.sqrt (X3 ^ 2 + (y 3 - y 2) ^ 2)) -
          (Real.sqrt ((X1 + X2) ^ 2 + (y 2 - y 0) ^ 2) +
            Real.sqrt ((X2 + X3) ^ 2 + (y 3 - y 1) ^ 2)))) μ4 := by
      have hcont : Continuous (fun y : Fin 4 → ℝ ↦
          max 0 ((Real.sqrt (X1 ^ 2 + (y 1 - y 0) ^ 2) + Real.sqrt (X3 ^ 2 + (y 3 - y 2) ^ 2)) -
            (Real.sqrt ((X1 + X2) ^ 2 + (y 2 - y 0) ^ 2) +
              Real.sqrt ((X2 + X3) ^ 2 + (y 3 - y 1) ^ 2)))) := by fun_prop
      have hcomp : IsCompact (Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) stripW) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.of_bound hcont.measurable.aestronglyMeasurable (max C 0) ?_
      filter_upwards [hae4] with y hy
      exact le_trans (hC y fun j _ ↦ ⟨le_of_lt (hy j).1, le_of_lt (hy j).2⟩) (le_max_left _ _)
    by_cases hX2_le : X2 ≤ 2 / 5
    · have hint_sw : ∀ F : (Fin 4 → ℝ) → ℝ, Continuous F → Integrable (E.indicator F) μ4 :=
        fun F hF ↦ by
          have hcomp : IsCompact (Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) stripW) :=
            isCompact_univ_pi fun _ ↦ isCompact_Icc
          obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
          refine Integrable.of_bound
            (hF.measurable.indicator hswap_meas).aestronglyMeasurable (max C 0) ?_
          filter_upwards [hae4] with y hy
          by_cases hsw : y ∈ E
          · rw [Set.indicator_of_mem hsw]
            exact le_trans (hC y fun j _ ↦ ⟨le_of_lt (hy j).1, le_of_lt (hy j).2⟩) (le_max_left _ _)
          · rw [Set.indicator_of_notMem hsw]; simp
      have hLB_eq : LB x =
          ∫ y : Fin 4 → ℝ, E.indicator (fun y ↦
            ((y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) * wStep X1 +
            ((y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) * wStep X3 - 2 * X2) y ∂μ4 := by
        have ht1 := hint_sw (fun y ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) (by fun_prop)
        have ht2 := hint_sw (fun y ↦ (y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) (by fun_prop)
        have ht3 := hint_sw (fun _ ↦ (1 : ℝ)) continuous_const
        have hEq : E.indicator (fun y : Fin 4 → ℝ ↦
              ((y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) * wStep X1 +
              ((y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) * wStep X3 - 2 * X2) =
            fun y ↦ (E.indicator (fun y ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) y * wStep X1 +
              E.indicator (fun y ↦ (y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) y * wStep X3) -
              (2 * X2) * E.indicator (fun _ ↦ (1 : ℝ)) y := by
          ext y
          by_cases hs' : y ∈ E
          · simp only [Set.indicator_of_mem hs']; ring
          · simp only [Set.indicator_of_notMem hs']; ring
        have hadd12 : Integrable (fun y : Fin 4 → ℝ ↦
            E.indicator (fun y ↦ (y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) y * wStep X1 +
            E.indicator (fun y ↦ (y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) y * wStep X3) μ4 :=
          (ht1.mul_const _).add (ht2.mul_const _)
        rw [hEq, integral_sub hadd12 (ht3.const_mul (2 * X2)),
          integral_add (ht1.mul_const _) (ht2.mul_const _), integral_mul_const, integral_mul_const,
          integral_const_mul, hsw_int.1, hsw_int.2.1, hsw_int.2.2]
        have hX2_le' : s * orderGap (sortedX x) i2 ≤ 2 / 5 := hX2_le
        dsimp only [LB]
        simp only [hX2_le', ↓reduceIte]
        ring
      have hLHS_int : Integrable (E.indicator (fun y : Fin 4 → ℝ ↦
            ((y 1 - y 0) ^ 2 - (y 2 - y 0) ^ 2) * wStep X1 +
            ((y 3 - y 2) ^ 2 - (y 3 - y 1) ^ 2) * wStep X3 - 2 * X2)) μ4 :=
        hint_sw _ (by fun_prop)
      rw [hLB_eq]
      simp_rw [mul_add]
      refine integral_mono hLHS_int hRHS_int fun y ↦ ?_
      have hpt := scaledBlockSaving_ge hX1 hX2 hX3 y
      simp only [hX2_le, ↓reduceIte] at hpt
      exact hpt
    · have hX2_le' : ¬ s * orderGap (sortedX x) i2 ≤ 2 / 5 := hX2_le
      dsimp only [LB]
      simp only [hX2_le', ↓reduceIte]
      exact integral_nonneg fun y ↦ le_max_left 0 _
  -- Integrate `LB x` over `x ∂μx` using our closed-form 1-gap and 2-gap formulas!
  have hmeas_gap : ∀ j : Fin k, Measurable (fun x : Fin k → ℝ ↦ orderGap (sortedX x) j) := by
    intro j
    by_cases hj : 0 < j.val
    · have hEq : (fun x : Fin k → ℝ ↦ orderGap (sortedX x) j) =
          fun x ↦ sortedX x j - sortedX x ⟨j.val - 1, by omega⟩ :=
        funext fun x ↦ orderGap_succ _ hj
      rw [hEq]
      exact ((measurable_pi_apply j).comp (measurable_sortedX k)).sub
        ((measurable_pi_apply _).comp (measurable_sortedX k))
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by change j.val = 0; omega)
      have hEq : (fun x : Fin k → ℝ ↦ orderGap (sortedX x) j) =
          fun x ↦ sortedX x ⟨0, by omega⟩ := funext fun x ↦ by rw [hj0, orderGap_zero]
      rw [hEq]; exact (measurable_pi_apply _).comp (measurable_sortedX k)
  have hLB_int : Integrable LB μx := by
    have hm_w : ∀ j : Fin k,
        Measurable (fun x : Fin k → ℝ ↦ wStep (s * orderGap (sortedX x) j)) := by
      intro j
      simp_rw [wStep_eq]
      exact Measurable.ite
        (measurableSet_le (measurable_const.mul (hmeas_gap j)) measurable_const)
        measurable_const
        (Measurable.ite (measurableSet_le (measurable_const.mul (hmeas_gap j)) measurable_const)
          measurable_const measurable_const)
    have hm_LB : Measurable LB :=
      Measurable.ite (measurableSet_le (measurable_const.mul (hmeas_gap i2)) measurable_const)
        (((measurable_const.mul (hm_w i1)).add (measurable_const.mul (hm_w i3))).sub
          (measurable_const.mul (measurable_const.mul (hmeas_gap i2)))) measurable_const
    refine Integrable.of_bound hm_LB.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [LB]
    split_ifs with hle
    · have hw_bd : ∀ t : ℝ, 0 ≤ wStep t ∧ wStep t ≤ 100 / 259 := fun t ↦ by
        rw [wStep_eq]; split_ifs <;> constructor <;> norm_num
      have hX2_nn : 0 ≤ s * orderGap (sortedX x) i2 :=
        mul_nonneg (le_of_lt hs) (hgap_nn x i2 (by simp [i2]))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hw_bd (s * orderGap (sortedX x) i1)).1,
        (hw_bd (s * orderGap (sortedX x) i1)).2, (hw_bd (s * orderGap (sortedX x) i3)).1,
        (hw_bd (s * orderGap (sortedX x) i3)).2]
    · simp
  have hRHS_int_x : Integrable (fun x : Fin k → ℝ ↦
        ∫ y : Fin 4 → ℝ,
          max 0 ((Real.sqrt ((s * orderGap (sortedX x) i1) ^ 2 + (y 1 - y 0) ^ 2) +
              Real.sqrt ((s * orderGap (sortedX x) i3) ^ 2 + (y 3 - y 2) ^ 2)) -
            (Real.sqrt ((s * (orderGap (sortedX x) i1 + orderGap (sortedX x) i2)) ^ 2 +
                (y 2 - y 0) ^ 2) +
              Real.sqrt ((s * (orderGap (sortedX x) i2 + orderGap (sortedX x) i3)) ^ 2 +
                (y 3 - y 1) ^ 2))) ∂μ4) μx := by
    let Fxy : (Fin k → ℝ) × (Fin 4 → ℝ) → ℝ := fun p ↦
      max 0 ((Real.sqrt ((s * orderGap (sortedX p.1) i1) ^ 2 + (p.2 1 - p.2 0) ^ 2) +
          Real.sqrt ((s * orderGap (sortedX p.1) i3) ^ 2 + (p.2 3 - p.2 2) ^ 2)) -
        (Real.sqrt ((s * (orderGap (sortedX p.1) i1 + orderGap (sortedX p.1) i2)) ^ 2 +
            (p.2 2 - p.2 0) ^ 2) +
          Real.sqrt ((s * (orderGap (sortedX p.1) i2 + orderGap (sortedX p.1) i3)) ^ 2 +
            (p.2 3 - p.2 1) ^ 2)))
    have hFxy_meas : Measurable Fxy := by
      have hm_g : ∀ j : Fin k, Measurable (fun p : (Fin k → ℝ) × (Fin 4 → ℝ) ↦
          orderGap (sortedX p.1) j) := fun j ↦ (hmeas_gap j).comp measurable_fst
      have hm_y : ∀ a : Fin 4, Measurable (fun p : (Fin k → ℝ) × (Fin 4 → ℝ) ↦ p.2 a) :=
        fun a ↦ (measurable_pi_apply a).comp measurable_snd
      have hsq : ∀ f g : (Fin k → ℝ) × (Fin 4 → ℝ) → ℝ, Measurable f → Measurable g →
          Measurable (fun p ↦ Real.sqrt (f p ^ 2 + g p ^ 2)) := fun f g hf hg ↦
        Real.continuous_sqrt.measurable.comp ((hf.pow_const 2).add (hg.pow_const 2))
      exact measurable_const.max
        (((hsq _ _ (measurable_const.mul (hm_g i1)) ((hm_y 1).sub (hm_y 0))).add
          (hsq _ _ (measurable_const.mul (hm_g i3)) ((hm_y 3).sub (hm_y 2)))).sub
         ((hsq _ _ (measurable_const.mul ((hm_g i1).add (hm_g i2))) ((hm_y 2).sub (hm_y 0))).add
          (hsq _ _ (measurable_const.mul ((hm_g i2).add (hm_g i3))) ((hm_y 3).sub (hm_y 1)))))
    have hFxy_int : Integrable Fxy (μx.prod μ4) := by
      refine Integrable.of_bound hFxy_meas.aestronglyMeasurable (2 * s + 2 * stripW) ?_
      have hae_x : ∀ᵐ x : Fin k → ℝ ∂μx, ∀ j : Fin k, x j ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ae_all_iff.mpr fun j ↦ ?_
        have hmp := measurePreserving_eval (fun _ : Fin k ↦ unitIooMeasure) j
        have h1 : ∀ᵐ t : ℝ ∂unitIooMeasure, t ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [ae_iff]; change unitIooMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
          rw [unitIooMeasure_eq, Measure.restrict_apply measurableSet_Ioo.compl]; simp
        exact hmp.quasiMeasurePreserving.ae h1
      have hae_y : ∀ᵐ y : Fin 4 → ℝ ∂μ4, ∀ a : Fin 4, y a ∈ Set.Ioo (0 : ℝ) stripW := by
        refine ae_all_iff.mpr fun a ↦ ?_
        have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ yMeasure stripW) a
        have h1 : ∀ᵐ t : ℝ ∂yMeasure stripW, t ∈ Set.Ioo (0 : ℝ) stripW := by
          rw [ae_iff]; change yMeasure stripW (Set.Ioo (0 : ℝ) stripW)ᶜ = 0
          rw [yMeasure_eq, smul_apply, Measure.restrict_apply measurableSet_Ioo.compl]; simp
        exact hmp.quasiMeasurePreserving.ae h1
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_x).and
        (Measure.quasiMeasurePreserving_snd.ae hae_y)] with ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      have hgap_le1 : ∀ j : Fin k, 0 < j.val → orderGap (sortedX x) j ≤ 1 := fun j hj ↦ by
        rw [orderGap_succ _ hj, sortedX_apply, sortedX_apply]
        linarith [(hx (Tuple.sort x j)).1, (hx (Tuple.sort x j)).2,
          (hx (Tuple.sort x ⟨j.val - 1, by omega⟩)).1,
          (hx (Tuple.sort x ⟨j.val - 1, by omega⟩)).2]
      have hsq_bd : ∀ (u a b : ℝ), 0 ≤ u → u ≤ 1 → a ∈ Set.Ioo (0 : ℝ) stripW →
          b ∈ Set.Ioo (0 : ℝ) stripW → Real.sqrt ((s * u) ^ 2 + (a - b) ^ 2) ≤ s + stripW := by
        intro u a b hu0 hu1 ha hb
        rw [Real.sqrt_le_left (by positivity)]
        have hsu : s * u ≤ s := by nlinarith
        have hab : |a - b| ≤ stripW :=
          abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
        have hab2 : (a - b) ^ 2 ≤ stripW ^ 2 := by
          rw [← sq_abs (a - b)]; nlinarith [abs_nonneg (a - b)]
        nlinarith [mul_nonneg (le_of_lt hs) hu0]
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      refine max_le (by positivity) ?_
      have hb1 := hsq_bd _ _ _ (hgap_nn x i1 (by simp [i1])) (hgap_le1 i1 (by simp [i1]))
        (hy 1) (hy 0)
      have hb2 := hsq_bd _ _ _ (hgap_nn x i3 (by simp [i3])) (hgap_le1 i3 (by simp [i3]))
        (hy 3) (hy 2)
      linarith [Real.sqrt_nonneg ((s * (orderGap (sortedX x) i1 + orderGap (sortedX x) i2)) ^ 2 +
        (y 2 - y 0) ^ 2), Real.sqrt_nonneg ((s * (orderGap (sortedX x) i2 +
        orderGap (sortedX x) i3)) ^ 2 + (y 3 - y 1) ^ 2)]
    exact hFxy_int.integral_prod_left
  have hstep_int : ∫ x, LB x ∂μx ≤
      ∫ x, (∫ y : Fin 4 → ℝ,
        max 0 ((Real.sqrt ((s * orderGap (sortedX x) i1) ^ 2 + (y 1 - y 0) ^ 2) +
            Real.sqrt ((s * orderGap (sortedX x) i3) ^ 2 + (y 3 - y 2) ^ 2)) -
          (Real.sqrt ((s * (orderGap (sortedX x) i1 + orderGap (sortedX x) i2)) ^ 2 +
              (y 2 - y 0) ^ 2) +
            Real.sqrt ((s * (orderGap (sortedX x) i2 + orderGap (sortedX x) i3)) ^ 2 +
              (y 3 - y 1) ^ 2))) ∂μ4) ∂μx :=
    integral_mono hLB_int hRHS_int_x hinner_ge
  -- Evaluate `∫ x, LB x ∂μx` via `single_block_LB_ge`.
  have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hne32 : i3 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i3, i2] at this; omega
  have hLB_val : swapBlockLower δ s ≤ ∫ x, LB x ∂μx :=
    single_block_LB_ge hs4 hδ0 hδ1 hk4 i1 i2 i3 (by simp [i2]) hne12 hne32 hk_lo hk_hi
  exact hLB_val.trans hstep_int

/-- Main single-strip rescaled expectation upper bound in the typical `k`-band (`s = m * stripW`).
-/
theorem stripExp_typical_upper_bound {m k : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs4 : 4 ≤ (m : ℝ) * stripW) (hk4 : 4 ≤ k)
    (hk_lo : ((m : ℝ) * stripW) * stripW * (1 - δ) + 1 ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ ((m : ℝ) * stripW) * stripW * (1 + δ)) :
    let s := (m : ℝ) * stripW
    s * stripExp m k ≤
      2 * s / ((k : ℝ) + 1) + 2 * stripW +
        ((k - 1 : ℕ) : ℝ) * (((1 + δ) / (1 - δ) ^ 2) * stripMeanExp) -
        (((k - 1) / 3 : ℕ) : ℝ) * swapBlockLower δ s := by
  intro s
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw := stripW_pos
  have hs : 0 < s := by linarith
  have hk : 0 < k := by omega
  have : IsProbabilityMeasure (yMeasure stripW) := isProbabilityMeasure_yMeasure hw
  let μx := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  let μy := Measure.pi (fun _ : Fin k ↦ yMeasure stripW)
  have hmp := measurePreserving_stripPhi hm ⟨0, hm⟩ k
  have hpull : stripExp m k =
      ∫ p : (Fin k → ℝ) × (Fin k → ℝ),
        stripTourCost m ⟨0, hm⟩ (fun i ↦ stripMap m ⟨0, hm⟩ (p.1 i, p.2 i)) ∂(μx.prod μy) := by
    rw [stripExp_eq_of_pos hm, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_stripTourCost m ⟨0, hm⟩ k).aestronglyMeasurable]
  rw [hpull, ← integral_const_mul]
  -- Express `s * stripTourCost` in `(sortedX x, y ∘ Tuple.sort x)` and apply independence.
  let Fxy : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun u v ↦
    Real.sqrt ((s * u ⟨0, hk⟩) ^ 2 + (v ⟨0, hk⟩) ^ 2) +
    (∑ i : Fin (k - 1),
      Real.sqrt ((s * orderGap u ⟨i.val + 1, by omega⟩) ^ 2 +
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2)) +
    Real.sqrt ((s * (1 - u ⟨k - 1, by omega⟩)) ^ 2 + (v ⟨k - 1, by omega⟩) ^ 2) -
    ∑ b : Fin ((k - 1) / 3),
      max 0 ((Real.sqrt ((s * orderGap u ⟨3 * b.val + 1, by omega⟩) ^ 2 +
            (v ⟨3 * b.val + 1, by omega⟩ - v ⟨3 * b.val, by omega⟩) ^ 2) +
          Real.sqrt ((s * orderGap u ⟨3 * b.val + 3, by omega⟩) ^ 2 +
            (v ⟨3 * b.val + 3, by omega⟩ - v ⟨3 * b.val + 2, by omega⟩) ^ 2)) -
        (Real.sqrt ((s * (orderGap u ⟨3 * b.val + 1, by omega⟩ +
              orderGap u ⟨3 * b.val + 2, by omega⟩)) ^ 2 +
            (v ⟨3 * b.val + 2, by omega⟩ - v ⟨3 * b.val, by omega⟩) ^ 2) +
          Real.sqrt ((s * (orderGap u ⟨3 * b.val + 2, by omega⟩ +
              orderGap u ⟨3 * b.val + 3, by omega⟩)) ^ 2 +
            (v ⟨3 * b.val + 3, by omega⟩ - v ⟨3 * b.val + 1, by omega⟩) ^ 2)))
  have hdist_scale : ∀ (u₁ y₁ u₂ y₂ : ℝ),
      s * dist (stripMap m ⟨0, hm⟩ (u₁, y₁)) (stripMap m ⟨0, hm⟩ (u₂, y₂)) =
        Real.sqrt ((s * (u₂ - u₁)) ^ 2 + (y₂ - y₁) ^ 2) := fun u₁ y₁ u₂ y₂ ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [stripMap_eq, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_zero, zero_div, zero_add,
      Real.norm_eq_abs, sq_abs]
    conv_lhs => rw [← Real.sqrt_sq (le_of_lt hs), ← Real.sqrt_mul (sq_nonneg s)]
    congr 1; dsimp only [s]; field_simp [hm_pos.ne', hw.ne']; ring
  have hF_eq : ∀ p : (Fin k → ℝ) × (Fin k → ℝ),
      s * stripTourCost m ⟨0, hm⟩ (fun i ↦ stripMap m ⟨0, hm⟩ (p.1 i, p.2 i)) =
        Fxy (sortedX p.1) (fun i ↦ p.2 (Tuple.sort p.1 i)) := fun ⟨x, y⟩ ↦ by
    rw [stripTourCost_eq_of_pos m ⟨0, hm⟩ hk]
    have hsort : (fun t : Fin k ↦ stripMap m ⟨0, hm⟩ (x t, y t) 0) = x :=
      funext fun _ ↦ by simp [stripMap_eq]
    have hL : stripLeftPt m ⟨0, hm⟩ = stripMap m ⟨0, hm⟩ (0, 0) := by
      rw [stripLeftPt_eq]; ext a; fin_cases a <;> simp [stripMap_eq]
    have hR : stripRightPt m ⟨0, hm⟩ = stripMap m ⟨0, hm⟩ (1, 0) := by
      rw [stripRightPt_eq]; ext a; fin_cases a <;> simp [stripMap_eq]
    simp only [hsort, hL, hR, fourPtSaving_eq]
    rw [mul_sub, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    dsimp only [Fxy]
    have hL' : s * dist (stripMap m ⟨0, hm⟩ (0, 0))
        (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨0, hk⟩), y (Tuple.sort x ⟨0, hk⟩))) =
        Real.sqrt ((s * sortedX x ⟨0, hk⟩) ^ 2 + (y (Tuple.sort x ⟨0, hk⟩)) ^ 2) := by
      rw [hdist_scale, sub_zero, sub_zero, sortedX_apply]
    have hR' : s * dist (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨k - 1, by omega⟩),
          y (Tuple.sort x ⟨k - 1, by omega⟩))) (stripMap m ⟨0, hm⟩ (1, 0)) =
        Real.sqrt ((s * (1 - sortedX x ⟨k - 1, by omega⟩)) ^ 2 +
          (y (Tuple.sort x ⟨k - 1, by omega⟩)) ^ 2) := by
      rw [hdist_scale, zero_sub, neg_sq, sortedX_apply]
    have hM' : ∀ i : Fin (k - 1),
        s * dist (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨i.val, by omega⟩),
            y (Tuple.sort x ⟨i.val, by omega⟩)))
          (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨i.val + 1, by omega⟩),
            y (Tuple.sort x ⟨i.val + 1, by omega⟩))) =
        Real.sqrt ((s * orderGap (sortedX x) ⟨i.val + 1, by omega⟩) ^ 2 +
          (y (Tuple.sort x ⟨i.val + 1, by omega⟩) - y (Tuple.sort x ⟨i.val, by omega⟩)) ^ 2) := by
      intro i
      rw [hdist_scale, orderGap_succ _ (by simp), sortedX_apply, sortedX_apply]
      simp
    have hB' : ∀ b : Fin ((k - 1) / 3),
        s * max 0 ((dist (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val, by omega⟩)))
              (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val + 1, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val + 1, by omega⟩))) +
            dist (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val + 2, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val + 2, by omega⟩)))
              (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val + 3, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val + 3, by omega⟩)))) -
          (dist (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val, by omega⟩)))
              (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val + 2, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val + 2, by omega⟩))) +
            dist (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val + 1, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val + 1, by omega⟩)))
              (stripMap m ⟨0, hm⟩ (x (Tuple.sort x ⟨3 * b.val + 3, by omega⟩),
                y (Tuple.sort x ⟨3 * b.val + 3, by omega⟩))))) =
        max 0 ((Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩) ^ 2 +
              (y (Tuple.sort x ⟨3 * b.val + 1, by omega⟩) -
                y (Tuple.sort x ⟨3 * b.val, by omega⟩)) ^ 2) +
            Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩) ^ 2 +
              (y (Tuple.sort x ⟨3 * b.val + 3, by omega⟩) -
                y (Tuple.sort x ⟨3 * b.val + 2, by omega⟩)) ^ 2)) -
          (Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩ +
                orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩)) ^ 2 +
              (y (Tuple.sort x ⟨3 * b.val + 2, by omega⟩) -
                y (Tuple.sort x ⟨3 * b.val, by omega⟩)) ^ 2) +
            Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩ +
                orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩)) ^ 2 +
              (y (Tuple.sort x ⟨3 * b.val + 3, by omega⟩) -
                y (Tuple.sort x ⟨3 * b.val + 1, by omega⟩)) ^ 2))) := by
      intro b
      rw [mul_max_of_nonneg _ _ (le_of_lt hs), mul_zero, mul_sub, mul_add, mul_add,
        hdist_scale, hdist_scale, hdist_scale, hdist_scale]
      have hg1 : orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩ =
          x (Tuple.sort x ⟨3 * b.val + 1, by omega⟩) - x (Tuple.sort x ⟨3 * b.val, by omega⟩) := by
        rw [orderGap_succ _ (by simp), sortedX_apply, sortedX_apply]; simp
      have hg2 : orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩ =
          x (Tuple.sort x ⟨3 * b.val + 2, by omega⟩) -
            x (Tuple.sort x ⟨3 * b.val + 1, by omega⟩) := by
        rw [orderGap_succ _ (by simp), sortedX_apply, sortedX_apply]; simp
      have hg3 : orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩ =
          x (Tuple.sort x ⟨3 * b.val + 3, by omega⟩) -
            x (Tuple.sort x ⟨3 * b.val + 2, by omega⟩) := by
        rw [orderGap_succ _ (by simp), sortedX_apply, sortedX_apply]; simp
      rw [hg1, hg2, hg3]
      congr 2; congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hL', hR']
    simp_rw [hM', hB']
  have hF_int : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      Fxy (sortedX p.1) (fun i ↦ p.2 (Tuple.sort p.1 i))) (μx.prod μy) := by
    have hEq : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
          Fxy (sortedX p.1) (fun i ↦ p.2 (Tuple.sort p.1 i))) =
        fun p ↦ s * stripTourCost m ⟨0, hm⟩ (fun i ↦ stripMap m ⟨0, hm⟩ (p.1 i, p.2 i)) :=
      funext fun p ↦ (hF_eq p).symm
    rw [hEq]
    exact ((hmp.integrable_comp (measurable_stripTourCost m ⟨0, hm⟩ k).aestronglyMeasurable).mpr
      (integral_stripTourCost_eq_stripExp hm ⟨0, hm⟩ k).1).const_mul s
  simp_rw [hF_eq]
  rw [integral_sortedX_and_y hF_int]
  -- Split `Fxy (sortedX x) y` into its 4 pieces and bound each expectation!
  have hae_x : ∀ᵐ x : Fin k → ℝ ∂μx, ∀ j : Fin k, x j ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have h1 := measurePreserving_eval (fun _ : Fin k ↦ unitIooMeasure) j
    have h2 : ∀ᵐ t : ℝ ∂unitIooMeasure, t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; change unitIooMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
      rw [unitIooMeasure_eq, Measure.restrict_apply measurableSet_Ioo.compl]; simp
    exact h1.quasiMeasurePreserving.ae h2
  have hae_y : ∀ᵐ y : Fin k → ℝ ∂μy, ∀ j : Fin k, y j ∈ Set.Ioo (0 : ℝ) stripW := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have h1 := measurePreserving_eval (fun _ : Fin k ↦ yMeasure stripW) j
    have h2 : ∀ᵐ t : ℝ ∂yMeasure stripW, t ∈ Set.Ioo (0 : ℝ) stripW := by
      rw [ae_iff]; change yMeasure stripW (Set.Ioo (0 : ℝ) stripW)ᶜ = 0
      rw [yMeasure_eq, smul_apply, Measure.restrict_apply measurableSet_Ioo.compl]; simp
    exact h1.quasiMeasurePreserving.ae h2
  have hint_y_cont : ∀ G : (Fin k → ℝ) → ℝ, Continuous G → Integrable G μy := fun G hG ↦ by
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) stripW) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
    refine Integrable.of_bound hG.measurable.aestronglyMeasurable (max C 0) ?_
    filter_upwards [hae_y] with y hy
    exact le_trans (hC y fun j _ ↦ ⟨le_of_lt (hy j).1, le_of_lt (hy j).2⟩) (le_max_left _ _)
  -- Define the 4 pieces as functions of `x` (after integrating out `y`).
  let fL : (Fin k → ℝ) → ℝ := fun x ↦
    ∫ y : Fin k → ℝ, Real.sqrt ((s * sortedX x ⟨0, hk⟩) ^ 2 + (y ⟨0, hk⟩) ^ 2) ∂μy
  let fM : Fin (k - 1) → (Fin k → ℝ) → ℝ := fun i x ↦
    ∫ y : Fin k → ℝ, Real.sqrt ((s * orderGap (sortedX x) ⟨i.val + 1, by omega⟩) ^ 2 +
      (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2) ∂μy
  let fR : (Fin k → ℝ) → ℝ := fun x ↦
    ∫ y : Fin k → ℝ, Real.sqrt ((s * (1 - sortedX x ⟨k - 1, by omega⟩)) ^ 2 +
      (y ⟨k - 1, by omega⟩) ^ 2) ∂μy
  let fB : Fin ((k - 1) / 3) → (Fin k → ℝ) → ℝ := fun b x ↦
    ∫ y : Fin k → ℝ,
      max 0 ((Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩) ^ 2 +
            (y ⟨3 * b.val + 1, by omega⟩ - y ⟨3 * b.val, by omega⟩) ^ 2) +
          Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩) ^ 2 +
            (y ⟨3 * b.val + 3, by omega⟩ - y ⟨3 * b.val + 2, by omega⟩) ^ 2)) -
        (Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩ +
              orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩)) ^ 2 +
            (y ⟨3 * b.val + 2, by omega⟩ - y ⟨3 * b.val, by omega⟩) ^ 2) +
          Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩ +
              orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩)) ^ 2 +
            (y ⟨3 * b.val + 3, by omega⟩ - y ⟨3 * b.val + 1, by omega⟩) ^ 2))) ∂μy
  have hinner_split : ∀ x : Fin k → ℝ,
      (∫ y : Fin k → ℝ, Fxy (sortedX x) y ∂μy) =
        fL x + (∑ i : Fin (k - 1), fM i x) + fR x - ∑ b : Fin ((k - 1) / 3), fB b x := by
    intro x
    have hL_i := hint_y_cont _ (by fun_prop : Continuous fun y : Fin k → ℝ ↦
      Real.sqrt ((s * sortedX x ⟨0, hk⟩) ^ 2 + (y ⟨0, hk⟩) ^ 2))
    have hM_i : ∀ i : Fin (k - 1), Integrable (fun y : Fin k → ℝ ↦
        Real.sqrt ((s * orderGap (sortedX x) ⟨i.val + 1, by omega⟩) ^ 2 +
          (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2)) μy :=
      fun i ↦ hint_y_cont _ (by fun_prop)
    have hR_i := hint_y_cont _ (by fun_prop : Continuous fun y : Fin k → ℝ ↦
      Real.sqrt ((s * (1 - sortedX x ⟨k - 1, by omega⟩)) ^ 2 + (y ⟨k - 1, by omega⟩) ^ 2))
    have hB_i : ∀ b : Fin ((k - 1) / 3), Integrable (fun y : Fin k → ℝ ↦
        max 0 ((Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩) ^ 2 +
              (y ⟨3 * b.val + 1, by omega⟩ - y ⟨3 * b.val, by omega⟩) ^ 2) +
            Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩) ^ 2 +
              (y ⟨3 * b.val + 3, by omega⟩ - y ⟨3 * b.val + 2, by omega⟩) ^ 2)) -
          (Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩ +
                orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩)) ^ 2 +
              (y ⟨3 * b.val + 2, by omega⟩ - y ⟨3 * b.val, by omega⟩) ^ 2) +
            Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩ +
                orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩)) ^ 2 +
              (y ⟨3 * b.val + 3, by omega⟩ - y ⟨3 * b.val + 1, by omega⟩) ^ 2)))) μy :=
      fun b ↦ hint_y_cont _ (by fun_prop)
    have hLM : Integrable (fun y : Fin k → ℝ ↦
        Real.sqrt ((s * sortedX x ⟨0, hk⟩) ^ 2 + (y ⟨0, hk⟩) ^ 2) +
        ∑ i : Fin (k - 1), Real.sqrt ((s * orderGap (sortedX x) ⟨i.val + 1, by omega⟩) ^ 2 +
          (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2)) μy :=
      hL_i.add (integrable_finsetSum _ fun i _ ↦ hM_i i)
    have hLMR : Integrable (fun y : Fin k → ℝ ↦
        Real.sqrt ((s * sortedX x ⟨0, hk⟩) ^ 2 + (y ⟨0, hk⟩) ^ 2) +
        (∑ i : Fin (k - 1), Real.sqrt ((s * orderGap (sortedX x) ⟨i.val + 1, by omega⟩) ^ 2 +
          (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2)) +
        Real.sqrt ((s * (1 - sortedX x ⟨k - 1, by omega⟩)) ^ 2 + (y ⟨k - 1, by omega⟩) ^ 2)) μy :=
      hLM.add hR_i
    dsimp only [Fxy, fL, fM, fR, fB]
    rw [integral_sub hLMR (integrable_finsetSum _ fun b _ ↦ hB_i b),
      integral_add hLM hR_i, integral_add hL_i (integrable_finsetSum _ fun i _ ↦ hM_i i),
      integral_finsetSum _ fun i _ ↦ hM_i i, integral_finsetSum _ fun b _ ↦ hB_i b]
  change (∫ x : Fin k → ℝ, (∫ y : Fin k → ℝ, Fxy (sortedX x) y ∂μy) ∂μx) ≤ _
  simp_rw [hinner_split]
  -- Integrability in `x` of `fL, fM i, fR, fB b` (bounded continuous functions of `sortedX x`).
  have hint_x_of_bd : ∀ {G : (Fin k → ℝ) → (Fin k → ℝ) → ℝ} {C : ℝ},
      Continuous (Function.uncurry G) →
      (∀ x : Fin k → ℝ, (∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) →
        ∀ y : Fin k → ℝ, (∀ j, y j ∈ Set.Ioo (0 : ℝ) stripW) → ‖G (sortedX x) y‖ ≤ C) →
      Integrable (fun x : Fin k → ℝ ↦ ∫ y : Fin k → ℝ, G (sortedX x) y ∂μy) μx := by
    intro G C hG hbd
    have hmeas_G : Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ G (sortedX p.1) p.2) :=
      hG.measurable.comp (((measurable_sortedX k).comp measurable_fst).prodMk measurable_snd)
    have hInt_prod : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ G (sortedX p.1) p.2)
        (μx.prod μy) := by
      refine Integrable.of_bound hmeas_G.aestronglyMeasurable C ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_x).and
        (Measure.quasiMeasurePreserving_snd.ae hae_y)] with ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      exact hbd x hx y hy
    exact hInt_prod.integral_prod_left
  have hsq_bd : ∀ {u a : ℝ}, |u| ≤ 1 → |a| ≤ stripW →
      Real.sqrt ((s * u) ^ 2 + a ^ 2) ≤ s + stripW := by
    intro u a hu ha
    rw [Real.sqrt_le_left (by positivity)]
    have hu_sq : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
    have hu2 : (s * u) ^ 2 ≤ s ^ 2 := by
      rw [mul_pow, ← sq_abs u]; nlinarith [sq_nonneg s]
    have ha2 : a ^ 2 ≤ stripW ^ 2 := by rw [← sq_abs a]; nlinarith [abs_nonneg a]
    nlinarith
  have hgap_abs : ∀ (x : Fin k → ℝ), (∀ j, x j ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ j : Fin k, 0 < j.val → |orderGap (sortedX x) j| ≤ 1 := fun x hx j hj ↦ by
    have h1 := hx (Tuple.sort x j)
    have h2 := hx (Tuple.sort x ⟨j.val - 1, by omega⟩)
    rw [orderGap_succ _ hj, sortedX_apply, sortedX_apply, abs_le]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hfL_int : Integrable fL μx :=
    hint_x_of_bd (G := fun u v ↦ Real.sqrt ((s * u ⟨0, hk⟩) ^ 2 + (v ⟨0, hk⟩) ^ 2))
      (C := s + stripW) (by fun_prop) fun x hx y hy ↦ by
        have hx0 := hx (Tuple.sort x ⟨0, hk⟩)
        have hy0 := hy ⟨0, hk⟩
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hsq_bd (abs_le.mpr ⟨by rw [sortedX_apply]; linarith [hx0.1],
            by rw [sortedX_apply]; linarith [hx0.2]⟩)
          (abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩)
  have hfR_int : Integrable fR μx :=
    hint_x_of_bd (G := fun u v ↦ Real.sqrt ((s * (1 - u ⟨k - 1, by omega⟩)) ^ 2 +
        (v ⟨k - 1, by omega⟩) ^ 2))
      (C := s + stripW) (by fun_prop) fun x hx y hy ↦ by
        have hx1 := hx (Tuple.sort x ⟨k - 1, by omega⟩)
        have hy1 := hy ⟨k - 1, by omega⟩
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hsq_bd (abs_le.mpr ⟨by rw [sortedX_apply]; linarith [hx1.2],
            by rw [sortedX_apply]; linarith [hx1.1]⟩)
          (abs_le.mpr ⟨by linarith [hy1.1], by linarith [hy1.2]⟩)
  have hfM_int : ∀ i : Fin (k - 1), Integrable (fM i) μx := fun i ↦ by
    have hcont : Continuous (Function.uncurry fun (u v : Fin k → ℝ) ↦
        Real.sqrt ((s * (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩)) ^ 2 +
          (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2)) := by fun_prop
    have hEq : fM i = fun x ↦ ∫ y, Real.sqrt ((s * (sortedX x ⟨i.val + 1, by omega⟩ -
          sortedX x ⟨i.val, by omega⟩)) ^ 2 +
        (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2) ∂μy := by
      ext x; simp [fM, orderGap_succ]
    rw [hEq]
    exact hint_x_of_bd (C := s + stripW) hcont fun x hx y hy ↦ by
      have hxa := hx (Tuple.sort x ⟨i.val + 1, by omega⟩)
      have hxb := hx (Tuple.sort x ⟨i.val, by omega⟩)
      have hya := hy ⟨i.val + 1, by omega⟩
      have hyb := hy ⟨i.val, by omega⟩
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hsq_bd (abs_le.mpr ⟨by rw [sortedX_apply, sortedX_apply]; linarith [hxa.1, hxb.2],
          by rw [sortedX_apply, sortedX_apply]; linarith [hxa.2, hxb.1]⟩)
        (abs_le.mpr ⟨by linarith [hya.1, hyb.2], by linarith [hya.2, hyb.1]⟩)
  have hfB_int : ∀ b : Fin ((k - 1) / 3), Integrable (fB b) μx := fun b ↦ by
    let Gb : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun u v ↦
      max 0 ((Real.sqrt ((s * (u ⟨3 * b.val + 1, by omega⟩ - u ⟨3 * b.val, by omega⟩)) ^ 2 +
            (v ⟨3 * b.val + 1, by omega⟩ - v ⟨3 * b.val, by omega⟩) ^ 2) +
          Real.sqrt ((s * (u ⟨3 * b.val + 3, by omega⟩ - u ⟨3 * b.val + 2, by omega⟩)) ^ 2 +
            (v ⟨3 * b.val + 3, by omega⟩ - v ⟨3 * b.val + 2, by omega⟩) ^ 2)) -
        (Real.sqrt ((s * (u ⟨3 * b.val + 2, by omega⟩ - u ⟨3 * b.val, by omega⟩)) ^ 2 +
            (v ⟨3 * b.val + 2, by omega⟩ - v ⟨3 * b.val, by omega⟩) ^ 2) +
          Real.sqrt ((s * (u ⟨3 * b.val + 3, by omega⟩ - u ⟨3 * b.val + 1, by omega⟩)) ^ 2 +
            (v ⟨3 * b.val + 3, by omega⟩ - v ⟨3 * b.val + 1, by omega⟩) ^ 2)))
    have hEq : fB b = fun x ↦ ∫ y, Gb (sortedX x) y ∂μy := by
      ext x; dsimp only [fB, Gb]; congr 1; ext y
      have h1 : orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩ =
          sortedX x ⟨3 * b.val + 1, by omega⟩ - sortedX x ⟨3 * b.val, by omega⟩ := by
        rw [orderGap_succ _ (show 0 < 3 * b.val + 1 by omega)]; simp
      have h2 : orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩ =
          sortedX x ⟨3 * b.val + 2, by omega⟩ - sortedX x ⟨3 * b.val + 1, by omega⟩ := by
        rw [orderGap_succ _ (show 0 < 3 * b.val + 2 by omega)]; simp
      have h3 : orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩ =
          sortedX x ⟨3 * b.val + 3, by omega⟩ - sortedX x ⟨3 * b.val + 2, by omega⟩ := by
        rw [orderGap_succ _ (show 0 < 3 * b.val + 3 by omega)]; simp
      rw [h1, h2, h3]
      congr 2; congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hEq]
    refine hint_x_of_bd (G := Gb) (C := 2 * (s + stripW)) (by dsimp only [Gb]; fun_prop)
      fun x hx y hy ↦ ?_
    dsimp only [Gb]
    rw [Real.norm_of_nonneg (le_max_left 0 _)]
    refine max_le (by positivity) ?_
    have hx0 := hx (Tuple.sort x ⟨3 * b.val, by omega⟩)
    have hx1 := hx (Tuple.sort x ⟨3 * b.val + 1, by omega⟩)
    have hx2 := hx (Tuple.sort x ⟨3 * b.val + 2, by omega⟩)
    have hx3 := hx (Tuple.sort x ⟨3 * b.val + 3, by omega⟩)
    have hy0 := hy ⟨3 * b.val, by omega⟩
    have hy1 := hy ⟨3 * b.val + 1, by omega⟩
    have hy2 := hy ⟨3 * b.val + 2, by omega⟩
    have hy3 := hy ⟨3 * b.val + 3, by omega⟩
    have hb1 := hsq_bd (u := sortedX x ⟨3 * b.val + 1, by omega⟩ - sortedX x ⟨3 * b.val, by omega⟩)
      (a := y ⟨3 * b.val + 1, by omega⟩ - y ⟨3 * b.val, by omega⟩)
      (abs_le.mpr ⟨by rw [sortedX_apply, sortedX_apply]; linarith [hx1.1, hx0.2],
        by rw [sortedX_apply, sortedX_apply]; linarith [hx1.2, hx0.1]⟩)
      (abs_le.mpr ⟨by linarith [hy1.1, hy0.2], by linarith [hy1.2, hy0.1]⟩)
    have hb2 := hsq_bd
      (u := sortedX x ⟨3 * b.val + 3, by omega⟩ - sortedX x ⟨3 * b.val + 2, by omega⟩)
      (a := y ⟨3 * b.val + 3, by omega⟩ - y ⟨3 * b.val + 2, by omega⟩)
      (abs_le.mpr ⟨by rw [sortedX_apply, sortedX_apply]; linarith [hx3.1, hx2.2],
        by rw [sortedX_apply, sortedX_apply]; linarith [hx3.2, hx2.1]⟩)
      (abs_le.mpr ⟨by linarith [hy3.1, hy2.2], by linarith [hy3.2, hy2.1]⟩)
    linarith [Real.sqrt_nonneg ((s * (sortedX x ⟨3 * b.val + 2, by omega⟩ -
        sortedX x ⟨3 * b.val, by omega⟩)) ^ 2 +
        (y ⟨3 * b.val + 2, by omega⟩ - y ⟨3 * b.val, by omega⟩) ^ 2),
      Real.sqrt_nonneg ((s * (sortedX x ⟨3 * b.val + 3, by omega⟩ -
        sortedX x ⟨3 * b.val + 1, by omega⟩)) ^ 2 +
        (y ⟨3 * b.val + 3, by omega⟩ - y ⟨3 * b.val + 1, by omega⟩) ^ 2)]
  have hLM_x : Integrable (fun x ↦ fL x + ∑ i : Fin (k - 1), fM i x) μx :=
    hfL_int.add (integrable_finsetSum _ fun i _ ↦ hfM_int i)
  have hLMR_x : Integrable (fun x ↦ fL x + (∑ i : Fin (k - 1), fM i x) + fR x) μx :=
    hLM_x.add hfR_int
  rw [integral_sub hLMR_x (integrable_finsetSum _ fun b _ ↦ hfB_int b),
    integral_add hLM_x hfR_int, integral_add hfL_int (integrable_finsetSum _ fun i _ ↦ hfM_int i),
    integral_finsetSum _ fun i _ ↦ hfM_int i, integral_finsetSum _ fun b _ ↦ hfB_int b]
  -- Bound the 4 pieces!
  have hL_le : ∫ x, fL x ∂μx ≤ s / ((k : ℝ) + 1) + stripW := by
    have hpt : ∀ᵐ x : Fin k → ℝ ∂μx, fL x ≤ s * sortedX x ⟨0, hk⟩ + stripW := by
      filter_upwards [hae_x] with x hx
      dsimp only [fL]
      have h1 : ∀ᵐ y : Fin k → ℝ ∂μy,
          Real.sqrt ((s * sortedX x ⟨0, hk⟩) ^ 2 + (y ⟨0, hk⟩) ^ 2) ≤
            s * sortedX x ⟨0, hk⟩ + stripW := by
        filter_upwards [hae_y] with y hy
        have hx0 : 0 ≤ s * sortedX x ⟨0, hk⟩ := by
          rw [sortedX_apply]; exact mul_nonneg (le_of_lt hs) (le_of_lt (hx _).1)
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [(hy ⟨0, hk⟩).1, (hy ⟨0, hk⟩).2]
      have hle := integral_mono_ae (hint_y_cont _ (by fun_prop)) (integrable_const _) h1
      simpa [integral_const, probReal_univ] using hle
    have hdom_int : Integrable (fun x : Fin k → ℝ ↦ s * sortedX x ⟨0, hk⟩ + stripW) μx := by
      have h0 : Integrable (fun x : Fin k → ℝ ↦ sortedX x ⟨0, hk⟩) μx := by
        refine Integrable.of_bound
          ((measurable_pi_apply _).comp (measurable_sortedX k)).aestronglyMeasurable 1 ?_
        filter_upwards [hae_x] with x hx
        rw [sortedX_apply, Real.norm_of_nonneg (le_of_lt (hx _).1)]
        exact le_of_lt (hx _).2
      exact (h0.const_mul s).add (integrable_const stripW)
    calc ∫ x, fL x ∂μx ≤ ∫ x, (s * sortedX x ⟨0, hk⟩ + stripW) ∂μx :=
          integral_mono_ae hfL_int hdom_int hpt
      _ = s * (∫ x, sortedX x ⟨0, hk⟩ ∂μx) + stripW := by
          have h0 : Integrable (fun x : Fin k → ℝ ↦ sortedX x ⟨0, hk⟩) μx := by
            refine Integrable.of_bound
              ((measurable_pi_apply _).comp (measurable_sortedX k)).aestronglyMeasurable 1 ?_
            filter_upwards [hae_x] with x hx
            rw [sortedX_apply, Real.norm_of_nonneg (le_of_lt (hx _).1)]; exact le_of_lt (hx _).2
          rw [integral_add (h0.const_mul s) (integrable_const stripW), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ = s / ((k : ℝ) + 1) + stripW := by rw [integral_sortedX_first hk]; ring
  have hR_le : ∫ x, fR x ∂μx ≤ s / ((k : ℝ) + 1) + stripW := by
    have hpt : ∀ᵐ x : Fin k → ℝ ∂μx, fR x ≤ s * (1 - sortedX x ⟨k - 1, by omega⟩) + stripW := by
      filter_upwards [hae_x] with x hx
      dsimp only [fR]
      have hx0 : 0 ≤ s * (1 - sortedX x ⟨k - 1, by omega⟩) := by
        have h1 := hx (Tuple.sort x ⟨k - 1, by omega⟩)
        rw [sortedX_apply]; exact mul_nonneg (le_of_lt hs) (by linarith [h1.2])
      have h1 : ∀ᵐ y : Fin k → ℝ ∂μy,
          Real.sqrt ((s * (1 - sortedX x ⟨k - 1, by omega⟩)) ^ 2 + (y ⟨k - 1, by omega⟩) ^ 2) ≤
            s * (1 - sortedX x ⟨k - 1, by omega⟩) + stripW := by
        filter_upwards [hae_y] with y hy
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [(hy ⟨k - 1, by omega⟩).1, (hy ⟨k - 1, by omega⟩).2]
      have hle := integral_mono_ae (hint_y_cont _ (by fun_prop)) (integrable_const _) h1
      simpa [integral_const, probReal_univ] using hle
    have h0 : Integrable (fun x : Fin k → ℝ ↦ 1 - sortedX x ⟨k - 1, by omega⟩) μx := by
      have hm0 : Measurable (fun x : Fin k → ℝ ↦ 1 - sortedX x ⟨k - 1, by omega⟩) :=
        measurable_const.sub ((measurable_pi_apply _).comp (measurable_sortedX k))
      refine Integrable.of_bound hm0.aestronglyMeasurable 1 ?_
      filter_upwards [hae_x] with x hx
      have h1 := hx (Tuple.sort x ⟨k - 1, by omega⟩)
      rw [sortedX_apply, Real.norm_of_nonneg (by linarith [h1.2])]
      linarith [h1.1]
    calc ∫ x, fR x ∂μx ≤ ∫ x, (s * (1 - sortedX x ⟨k - 1, by omega⟩) + stripW) ∂μx :=
          integral_mono_ae hfR_int ((h0.const_mul s).add (integrable_const stripW)) hpt
      _ = s * (∫ x, (1 - sortedX x ⟨k - 1, by omega⟩) ∂μx) + stripW := by
          rw [integral_add (h0.const_mul s) (integrable_const stripW), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ = s / ((k : ℝ) + 1) + stripW := by rw [integral_sortedX_last_gap hk]; ring
  have hM_le : ∀ i : Fin (k - 1), ∫ x, fM i x ∂μx ≤ ((1 + δ) / (1 - δ) ^ 2) * stripMeanExp := by
    intro i
    let emb2 : Fin 2 ↪ Fin k :=
      ⟨![⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩], fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exfalso; have := congrArg Fin.val hab; simp at this
        · exfalso; have := congrArg Fin.val hab; simp at this
        · rfl⟩
    have hmp2 : MeasurePreserving
        (fun y : Fin k → ℝ ↦ (y ⟨i.val + 1, by omega⟩, y ⟨i.val, by omega⟩))
        μy ((yMeasure stripW).prod (yMeasure stripW)) := by
      have h1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ yMeasure stripW) emb2
      have h2 := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ yMeasure stripW)
      exact h2.comp h1
    have hfM_eq : ∀ x : Fin k → ℝ, fM i x =
        ∫ p : ℝ × ℝ, Real.sqrt ((s * orderGap (sortedX x) ⟨i.val + 1, by omega⟩) ^ 2 +
          (p.1 - p.2) ^ 2) ∂((yMeasure stripW).prod (yMeasure stripW)) := fun x ↦ by
      dsimp only [fM]
      rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable]
    simp_rw [hfM_eq]
    exact single_edge_typical_le hs hδ0 hδ1 hk ⟨i.val + 1, by omega⟩ hk_lo hk_hi
  have hB_ge : ∀ b : Fin ((k - 1) / 3), swapBlockLower δ s ≤ ∫ x, fB b x ∂μx := by
    intro b
    let emb4 : Fin 4 ↪ Fin k :=
      ⟨![⟨3 * b.val, by omega⟩, ⟨3 * b.val + 1, by omega⟩,
         ⟨3 * b.val + 2, by omega⟩, ⟨3 * b.val + 3, by omega⟩], fun a c hac ↦ by
        fin_cases a <;> fin_cases c <;>
          first | rfl | (exfalso; have := congrArg Fin.val hac; dsimp at this; omega)⟩
    have hmp4 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ yMeasure stripW) emb4
    have hfB_eq : ∀ x : Fin k → ℝ, fB b x =
        ∫ y : Fin 4 → ℝ,
          max 0 ((Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩) ^ 2 +
                (y 1 - y 0) ^ 2) +
              Real.sqrt ((s * orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩) ^ 2 +
                (y 3 - y 2) ^ 2)) -
            (Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 1, by omega⟩ +
                  orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩)) ^ 2 +
                (y 2 - y 0) ^ 2) +
              Real.sqrt ((s * (orderGap (sortedX x) ⟨3 * b.val + 2, by omega⟩ +
                  orderGap (sortedX x) ⟨3 * b.val + 3, by omega⟩)) ^ 2 +
                (y 3 - y 1) ^ 2)))
          ∂Measure.pi (fun _ : Fin 4 ↦ yMeasure stripW) := fun x ↦ by
      dsimp only [fB]
      rw [← hmp4.map_eq, integral_map hmp4.measurable.aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable]
      rfl
    simp_rw [hfB_eq]
    exact single_block_saving_ge hs4 hδ0 hδ1 hk4 b hk_lo hk_hi
  have hM_sum : ∑ i : Fin (k - 1), ∫ x, fM i x ∂μx ≤
      ((k - 1 : ℕ) : ℝ) * (((1 + δ) / (1 - δ) ^ 2) * stripMeanExp) := by
    calc ∑ i : Fin (k - 1), ∫ x, fM i x ∂μx
        ≤ ∑ _i : Fin (k - 1), (((1 + δ) / (1 - δ) ^ 2) * stripMeanExp) :=
          Finset.sum_le_sum fun i _ ↦ hM_le i
      _ = ((k - 1 : ℕ) : ℝ) * (((1 + δ) / (1 - δ) ^ 2) * stripMeanExp) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB_sum : (((k - 1) / 3 : ℕ) : ℝ) * swapBlockLower δ s ≤
      ∑ b : Fin ((k - 1) / 3), ∫ x, fB b x ∂μx := by
    calc (((k - 1) / 3 : ℕ) : ℝ) * swapBlockLower δ s
        = ∑ _b : Fin ((k - 1) / 3), swapBlockLower δ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ b : Fin ((k - 1) / 3), ∫ x, fB b x ∂μx :=
          Finset.sum_le_sum fun b _ ↦ hB_ge b
  have h2s : 2 * s / ((k : ℝ) + 1) = s / ((k : ℝ) + 1) + s / ((k : ℝ) + 1) := by ring
  linarith only [hL_le, hR_le, hM_sum, hB_sum, h2s]

end SingleStripExpectation

end Papers.arxiv_2109_06958
