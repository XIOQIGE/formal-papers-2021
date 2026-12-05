module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2107_09342.AnyonDispersions

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Anyon Noncommutative Space Rescaled Equations and Case-2 Refutations

This module formalizes the rescaled noncommutative-space radial equations for the relativistic
Jackiw-Nair anyon (`arXiv:2107.09342v2`, `EPL_clean.tex:227-284`) and establishes
standard-Lean-axiom refutations of the printed variational claims, proving that the printed `d = 0`
and finite-`d` radial Rayleigh quotients are unbounded below (`¬ BddBelow`) due to the omitted
`-1 / (2 (1 + d^2 q^2) q^2)` potential term.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_09342

open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology

/-! ## Rescaled Printed and Repaired Noncommutative Potentials -/

/-- Printed rescaled radial potential `U_{(d,λ)}^{(x,y)}(q)` from the noncommutative radial
equation. -/
def paperNcPotential (d lam q : ℝ) : ℝ :=
  (1 / 2) * ((1 + lam * (1 + d ^ 2 * q ^ 2)) * d ^ 2 / (1 + d ^ 2 * q ^ 2) ^ 2 +
    (1 / q ^ 2) * (3 + 4 * lam * (lam - 2) +
      4 * (lam - 1) * (1 - lam * (1 + d ^ 2 * q ^ 2)) / √(1 + d ^ 2 * q ^ 2) +
      lam * (1 + 2 * lam) * d ^ 2 * q ^ 2))

theorem paperNcPotential_def :
    paperNcPotential = fun d lam q ↦
      (1 / 2) * ((1 + lam * (1 + d ^ 2 * q ^ 2)) * d ^ 2 / (1 + d ^ 2 * q ^ 2) ^ 2 +
        (1 / q ^ 2) * (3 + 4 * lam * (lam - 2) +
          4 * (lam - 1) * (1 - lam * (1 + d ^ 2 * q ^ 2)) / √(1 + d ^ 2 * q ^ 2) +
          lam * (1 + 2 * lam) * d ^ 2 * q ^ 2)) := by
  funext _ _ _; rw [paperNcPotential]

@[simp]
theorem paperNcPotential_apply (d lam q : ℝ) :
    paperNcPotential d lam q =
      (1 / 2) * ((1 + lam * (1 + d ^ 2 * q ^ 2)) * d ^ 2 / (1 + d ^ 2 * q ^ 2) ^ 2 +
        (1 / q ^ 2) * (3 + 4 * lam * (lam - 2) +
          4 * (lam - 1) * (1 - lam * (1 + d ^ 2 * q ^ 2)) / √(1 + d ^ 2 * q ^ 2) +
          lam * (1 + 2 * lam) * d ^ 2 * q ^ 2)) := by rw [paperNcPotential]

/-- Repaired rescaled radial potential `d² V_true^{(x,y)}(λ, 1, d q)`. -/
def trueNcPotential (d lam q : ℝ) : ℝ := d ^ 2 * truePotentialXY lam 1 (d * q)

theorem trueNcPotential_def :
    trueNcPotential = fun d lam q ↦ d ^ 2 * truePotentialXY lam 1 (d * q) := by
  funext _ _ _; rw [trueNcPotential]

@[simp]
theorem trueNcPotential_apply (d lam q : ℝ) :
    trueNcPotential d lam q = d ^ 2 * truePotentialXY lam 1 (d * q) := by rw [trueNcPotential]

private lemma energy2D_rescaling_nc {m : ℝ} (hm : 0 < m) (d q : ℝ) :
    energy2D m (m * d * q) 0 = m * √(1 + d ^ 2 * q ^ 2) := by
  rw [energy2D_apply, show m ^ 2 + (m * d * q) ^ 2 + 0 ^ 2 = m ^ 2 * (1 + d ^ 2 * q ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]

/-- Rescaling identity deriving `paperNcPotential` from `paperPotentialXYRadial` via
`p = m d q` (`d ≠ 0`, `q ≠ 0`). -/
theorem paperNcPotential_rescaling {m d q : ℝ} (hm : 0 < m) (hd : d ≠ 0) (hq : q ≠ 0)
    (lam : ℝ) :
    (m * d) ^ 2 * paperPotentialXYRadial lam m (m * d * q) = paperNcPotential d lam q := by
  rw [paperPotentialXYRadial_apply, paperNcPotential_apply, energy2D_rescaling_nc hm d q]
  set s : ℝ := √(1 + d ^ 2 * q ^ 2)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'; have hm0 : m ≠ 0 := hm.ne'
  have hs_sq : 1 + d ^ 2 * q ^ 2 = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  field_simp; rw [hs_sq]; ring

/-- Rescaling identity deriving `trueNcPotential` from `truePotentialXY` via `p = m d q`. -/
theorem trueNcPotential_rescaling {m : ℝ} (hm : 0 < m) (d lam q : ℝ) :
    (m * d) ^ 2 * truePotentialXY lam m (m * d * q) = trueNcPotential d lam q := by
  rw [trueNcPotential_apply, truePotentialXY_apply, truePotentialXY_apply,
    truePotentialRP_apply, truePotentialRP_apply, energy2D_rescaling_nc hm d q,
    show energy2D 1 (d * q) 0 = √(1 + d ^ 2 * q ^ 2) by rw [energy2D_apply]; congr 1; ring]
  set s : ℝ := √(1 + d ^ 2 * q ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs1 : s + 1 ≠ 0 := by linarith
  have hms : m * s + m ≠ 0 := by positivity
  have hm0 : m ≠ 0 := hm.ne'; have hs0 : s ≠ 0 := hs_pos.ne'
  field_simp

/-- Nonnegativity of `trueNcPotential d lam q` for `0 ≤ λ`. -/
theorem trueNcPotential_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (d q : ℝ) :
    0 ≤ trueNcPotential d lam q := by
  rw [trueNcPotential_apply, truePotentialXY_apply]
  exact mul_nonneg (sq_nonneg d) (truePotentialRP_nonneg hlam zero_lt_one (d * q))

/-- Uniform lower bound `λ d² / 2 ≤ trueNcPotential d lam q` for `0 ≤ λ`. -/
theorem trueNcPotential_ge {lam : ℝ} (hlam : 0 ≤ lam) (d q : ℝ) :
    lam * d ^ 2 / 2 ≤ trueNcPotential d lam q := by
  rw [trueNcPotential_apply, truePotentialXY_apply]
  have h := truePotentialRP_ge hlam zero_lt_one (d * q)
  rw [show lam / (2 * (1 : ℝ) ^ 2) = lam / 2 by ring] at h
  calc lam * d ^ 2 / 2 = d ^ 2 * (lam / 2) := by ring
    _ ≤ d ^ 2 * truePotentialRP lam 1 (d * q) := by gcongr

/-- Sharp uniform lower bound `λ (1 + 2 λ) d² / 2 ≤ trueNcPotential d lam q` for `0 ≤ λ ≤ 1`. -/
theorem trueNcPotential_ge_sharp {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (d q : ℝ) :
    lam * (1 + 2 * lam) * d ^ 2 / 2 ≤ trueNcPotential d lam q := by
  rw [trueNcPotential_apply, truePotentialXY_apply]
  have h := truePotentialRP_ge_sharp hlam0 hlam1 zero_lt_one (d * q)
  rw [show lam * (1 + 2 * lam) / (2 * (1 : ℝ) ^ 2) = lam * (1 + 2 * lam) / 2 by ring] at h
  calc lam * (1 + 2 * lam) * d ^ 2 / 2 = d ^ 2 * (lam * (1 + 2 * lam) / 2) := by ring
    _ ≤ d ^ 2 * truePotentialRP lam 1 (d * q) := by gcongr

private lemma abs_truePotentialRP_one_le (lam r : ℝ) :
    |truePotentialRP lam 1 r| ≤ (|lam| + 1) + (|lam| + 1) ^ 2 := by
  rw [truePotentialRP_apply]; dsimp only
  set E := energy2D 1 r 0
  have hE := energy2D_pos zero_lt_one r 0; have hmE := le_energy2D zero_le_one r 0
  have hE0 : E ≠ 0 := hE.ne'
  have hlamE : |lam * E ^ 2 + 1 ^ 2| ≤ (|lam| + 1) * E ^ 2 := by
    calc |lam * E ^ 2 + 1 ^ 2| ≤ |lam * E ^ 2| + |(1 : ℝ) ^ 2| := abs_add_le _ _
      _ = |lam| * E ^ 2 + 1 := by rw [abs_mul, abs_of_nonneg (sq_nonneg E)]; norm_num
      _ ≤ (|lam| + 1) * E ^ 2 := by nlinarith
  have ht1 : |(lam * E ^ 2 + 1 ^ 2) * (E ^ 2 + 1 ^ 2) / (2 * 1 ^ 2 * E ^ 4)| ≤ |lam| + 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * 1 ^ 2 * E ^ 4), abs_mul,
      abs_of_pos (by positivity : 0 < E ^ 2 + 1 ^ 2)]
    calc |lam * E ^ 2 + 1 ^ 2| * (E ^ 2 + 1 ^ 2) / (2 * 1 ^ 2 * E ^ 4)
        ≤ ((|lam| + 1) * E ^ 2) * (2 * E ^ 2) / (2 * 1 ^ 2 * E ^ 4) := by gcongr; nlinarith
      _ = |lam| + 1 := by field_simp
  have hElam : (E * lam + 1) ^ 2 ≤ (E * (|lam| + 1)) ^ 2 := by
    rw [← sq_abs (E * lam + 1)]
    have ha : |E * lam + 1| ≤ E * (|lam| + 1) := by
      calc |E * lam + 1| ≤ |E * lam| + |1| := abs_add_le _ _
        _ = E * |lam| + 1 := by rw [abs_mul, abs_of_pos hE, abs_one]
        _ ≤ E * (|lam| + 1) := by linarith
    gcongr
  have ht2 : |(E * lam + 1) ^ 2 * (E - 1) / (E ^ 2 * 1 ^ 2 * (E + 1))| ≤ (|lam| + 1) ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hmE)) (by positivity)),
      div_le_iff₀ (by positivity)]
    calc (E * lam + 1) ^ 2 * (E - 1)
        ≤ (E * (|lam| + 1)) ^ 2 * (E + 1) :=
          mul_le_mul hElam (by linarith) (sub_nonneg.mpr hmE) (by positivity)
      _ = (|lam| + 1) ^ 2 * (E ^ 2 * 1 ^ 2 * (E + 1)) := by ring
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- Uniform upper bound on `trueNcPotential d lam q` valid for all `d, lam, q : ℝ`. -/
theorem trueNcPotential_le (d lam q : ℝ) :
    trueNcPotential d lam q ≤ d ^ 2 * ((|lam| + 1) + (|lam| + 1) ^ 2) := by
  rw [trueNcPotential_apply, truePotentialXY_apply]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_truePotentialRP_one_le lam (d * q))) (sq_nonneg d)

/-- Exact `λ`-cancellation in `paperNcPotential 0 lam q = -(1 / (2 q²))` for all `λ` and
`q ≠ 0`. -/
theorem paperNcPotential_zero_d (lam : ℝ) {q : ℝ} (hq : q ≠ 0) :
    paperNcPotential 0 lam q = -(1 / (2 * q ^ 2)) := by
  rw [paperNcPotential_apply]; field_simp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    Real.sqrt_one]; ring

/-- At `d = 0`, `trueNcPotential 0 lam q` vanishes identically. -/
theorem trueNcPotential_zero_d (lam q : ℝ) : trueNcPotential 0 lam q = 0 := by
  simp [trueNcPotential_apply]

/-- Exact difference between the printed and repaired rescaled potentials:
`paperNcPotential d lam q - trueNcPotential d lam q = -(1 / (2 (1 + d² q²) q²))`. -/
theorem paperNcPotential_sub_trueNcPotential (d lam : ℝ) {q : ℝ} (hq : q ≠ 0) :
    paperNcPotential d lam q - trueNcPotential d lam q =
      -(1 / (2 * (1 + d ^ 2 * q ^ 2) * q ^ 2)) := by
  by_cases hd : d = 0
  · subst hd; rw [paperNcPotential_zero_d lam hq, trueNcPotential_zero_d]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      mul_one, sub_zero]
  · have hp := paperNcPotential_rescaling zero_lt_one hd hq lam
    have ht := trueNcPotential_rescaling zero_lt_one d lam q
    simp only [one_mul] at hp ht
    rw [← hp, ← ht, ← mul_sub, paperPotentialXYRadial_diff_true zero_lt_one (mul_ne_zero hd hq),
      show energy2D 1 (d * q) 0 ^ 2 = 1 + d ^ 2 * q ^ 2 by rw [energy2D_sq]; ring]
    have h1dq : 1 + d ^ 2 * q ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- Limit `paperNcPotential d lam q → -(1 / (2 q²))` as `d → 0` for fixed `q ≠ 0` and any `λ`. -/
theorem tendsto_paperNcPotential_zero_d (lam : ℝ) {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun d ↦ paperNcPotential d lam q) (𝓝 (0 : ℝ)) (𝓝 (-(1 / (2 * q ^ 2)))) := by
  rw [← paperNcPotential_zero_d lam hq]
  have hcont : Continuous fun d : ℝ ↦ paperNcPotential d lam q := by
    simp only [paperNcPotential_def]
    refine Continuous.mul continuous_const (Continuous.add
      (Continuous.div (by fun_prop) (by fun_prop) fun d ↦ by positivity)
      (Continuous.mul continuous_const (Continuous.add (Continuous.add continuous_const
        (Continuous.div (by fun_prop) (by fun_prop)
          fun d ↦ (Real.sqrt_pos.mpr (by positivity)).ne')) (by fun_prop))))
  exact hcont.continuousAt.tendsto

/-- Pointwise limit `trueNcPotential d lam q → 0` as `d → 0`. -/
theorem tendsto_trueNcPotential_zero_d (lam q : ℝ) :
    Tendsto (fun d ↦ trueNcPotential d lam q) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hdom : Tendsto (fun d : ℝ ↦ d ^ 2 * ((|lam| + 1) + (|lam| + 1) ^ 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuous_pow 2).mul_const ((|lam| + 1) + (|lam| + 1) ^ 2)).continuousAt.tendsto
      (x := (0 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hdom.neg) hdom
    (fun d ↦ ?_) (fun d ↦ trueNcPotential_le d lam q)
  rw [trueNcPotential_apply, truePotentialXY_apply]
  have hlow := (abs_le.mp (abs_truePotentialRP_one_le lam (d * q))).1
  calc -(d ^ 2 * ((|lam| + 1) + (|lam| + 1) ^ 2))
      = d ^ 2 * -((|lam| + 1) + (|lam| + 1) ^ 2) := by ring
    _ ≤ d ^ 2 * truePotentialRP lam 1 (d * q) := mul_le_mul_of_nonneg_left hlow (sq_nonneg d)

/-- Large-`q` limit `trueNcPotential d lam q → λ (1 + 2 λ) d² / 2` as `q → ∞`. -/
theorem tendsto_trueNcPotential_atTop_q (d lam : ℝ) :
    Tendsto (fun q ↦ trueNcPotential d lam q) atTop (𝓝 (lam * (1 + 2 * lam) * d ^ 2 / 2)) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hmul : Tendsto (fun q : ℝ ↦ |d| * q) atTop atTop :=
      tendsto_id.const_mul_atTop (abs_pos.mpr hd)
    have hev : (fun q ↦ trueNcPotential d lam q) =
        fun q ↦ d ^ 2 * truePotentialRP lam 1 (|d| * q) := by
      ext q; rw [trueNcPotential_apply, truePotentialXY_apply, truePotentialRP_apply,
        truePotentialRP_apply, show energy2D 1 (d * q) 0 = energy2D 1 (|d| * q) 0 by
          rw [energy2D_apply, energy2D_apply, mul_pow, mul_pow, sq_abs]]
    rw [hev]
    have hlim := ((truePotentialRP_tendsto_atTop lam zero_lt_one).comp hmul).const_mul (d ^ 2)
    simpa only [Function.comp_def, show d ^ 2 * (lam * (1 + 2 * lam) / (2 * (1 : ℝ) ^ 2)) =
      lam * (1 + 2 * lam) * d ^ 2 / 2 by ring] using hlim

/-- Large-`q` limit `paperNcPotential d lam q → λ (1 + 2 λ) d² / 2` as `q → ∞`. -/
theorem tendsto_paperNcPotential_atTop_q (d lam : ℝ) :
    Tendsto (fun q ↦ paperNcPotential d lam q) atTop (𝓝 (lam * (1 + 2 * lam) * d ^ 2 / 2)) := by
  have hev : (fun q ↦ paperNcPotential d lam q) =ᶠ[atTop]
      fun q ↦ trueNcPotential d lam q - 1 / (2 * (1 + d ^ 2 * q ^ 2) * q ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact (sub_eq_iff_eq_add'.mp
      (paperNcPotential_sub_trueNcPotential d lam hq.ne')).trans (by ring)
  have hrem0 : Tendsto (fun q : ℝ ↦ 1 / (2 * (1 + d ^ 2 * q ^ 2) * q ^ 2)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun q : ℝ ↦ (2 * q ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
        zero_lt_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun q ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (d * q)]
  have hlim := (tendsto_trueNcPotential_atTop_q d lam).sub hrem0
  rw [sub_zero] at hlim; exact hlim.congr' hev.symm

/-- Large-`d` limit at `λ = 0`: `paperNcPotential d 0 q → 3 / (2 q²)` as `d → ∞` for `q ≠ 0`. -/
theorem tendsto_paperNcPotential_atTop_d_zero {q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun d ↦ paperNcPotential d 0 q) atTop (𝓝 (3 / (2 * q ^ 2))) := by
  have heq : (fun d ↦ paperNcPotential d 0 q) = fun d ↦ (1 / 2) *
      (d ^ 2 / (1 + d ^ 2 * q ^ 2) ^ 2 + (1 / q ^ 2) * (3 - 4 / √(1 + d ^ 2 * q ^ 2))) := by
    ext d; rw [paperNcPotential_apply]; ring
  have h1 : Tendsto (fun d : ℝ ↦ 1 + d ^ 2 * q ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_pow_atTop (by norm_num)).atTop_mul_const (sq_pos_iff.mpr hq))
  have hsqrt : Tendsto (fun d : ℝ ↦ √(1 + d ^ 2 * q ^ 2)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ (tendsto_atTop_atTop.mp h1 (max b 0 ^ 2)).imp fun d hd a ha ↦
      le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le (hd a ha))
  have ht1 : Tendsto (fun d : ℝ ↦ d ^ 2 / (1 + d ^ 2 * q ^ 2) ^ 2) atTop (𝓝 0) := by
    have hdom : Tendsto (fun d : ℝ ↦ (d ^ 2 * q ^ 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const
        (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun d ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    have hden : d ^ 4 * q ^ 4 ≤ (1 + d ^ 2 * q ^ 2) ^ 2 := by
      have : d ^ 2 * q ^ 2 ≤ 1 + d ^ 2 * q ^ 2 := by linarith
      calc d ^ 4 * q ^ 4 = (d ^ 2 * q ^ 2) ^ 2 := by ring
        _ ≤ (1 + d ^ 2 * q ^ 2) ^ 2 := by gcongr
    calc d ^ 2 / (1 + d ^ 2 * q ^ 2) ^ 2 ≤ d ^ 2 / (d ^ 4 * q ^ 4) := by gcongr
      _ = (d ^ 2 * q ^ 4)⁻¹ := by field_simp [hd.ne', hq]
  have ht2 : Tendsto (fun d : ℝ ↦ 4 / √(1 + d ^ 2 * q ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  rw [heq]
  have h3 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (3 : ℝ)) atTop (𝓝 3)).sub ht2).const_mul
    (1 / q ^ 2)
  have hlim := (ht1.add h3).const_mul (1 / 2)
  simp only [sub_zero, zero_add] at hlim
  rwa [show (1 / 2 : ℝ) * (1 / q ^ 2 * 3) = 3 / (2 * q ^ 2) by ring] at hlim

/-! ## Case-2 Disproofs of the Printed Noncommutative Variational Claims -/

/-- Weighted 2D radial `L²` norm squared `∫_0^∞ q ‖v q‖² dq`. -/
def paperNcNormSq (v : ℝ → ℂ) : ℝ := ∫ q in Ioi (0 : ℝ), q * ‖v q‖ ^ 2
theorem paperNcNormSq_def :
    paperNcNormSq = fun v ↦ ∫ q in Ioi (0 : ℝ), q * ‖v q‖ ^ 2 := by funext _; rw [paperNcNormSq]
@[simp] theorem paperNcNormSq_apply (v : ℝ → ℂ) :
    paperNcNormSq v = ∫ q in Ioi (0 : ℝ), q * ‖v q‖ ^ 2 := by rw [paperNcNormSq]

/-- Printed `d = 0` radial energy functional `∫_0^∞ q (‖v'(q)‖² - (2 q²)⁻¹ ‖v(q)‖²) dq`. -/
def paperNcEnergyD0 (v : ℝ → ℂ) : ℝ :=
  ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 - (1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)
theorem paperNcEnergyD0_def : paperNcEnergyD0 = fun v ↦
    ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 - (1 / (2 * q ^ 2)) * ‖v q‖ ^ 2) := by
  funext _; rw [paperNcEnergyD0]
@[simp] theorem paperNcEnergyD0_apply (v : ℝ → ℂ) : paperNcEnergyD0 v =
    ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 - (1 / (2 * q ^ 2)) * ‖v q‖ ^ 2) := by
  rw [paperNcEnergyD0]

/-- Printed `d = 0` radial Rayleigh quotient. -/
def paperNcRayleighD0 (v : ℝ → ℂ) : ℝ := paperNcEnergyD0 v / paperNcNormSq v
theorem paperNcRayleighD0_def :
    paperNcRayleighD0 = fun v ↦ paperNcEnergyD0 v / paperNcNormSq v := by
  funext _; rw [paperNcRayleighD0]
@[simp] theorem paperNcRayleighD0_apply (v : ℝ → ℂ) :
    paperNcRayleighD0 v = paperNcEnergyD0 v / paperNcNormSq v := by rw [paperNcRayleighD0]

/-- Printed finite-`d` radial energy functional. -/
def paperNcEnergy (d lam : ℝ) (v : ℝ → ℂ) : ℝ :=
  ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 + paperNcPotential d lam q * ‖v q‖ ^ 2)
theorem paperNcEnergy_def : paperNcEnergy = fun d lam v ↦
    ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 + paperNcPotential d lam q * ‖v q‖ ^ 2) := by
  funext _ _ _; rw [paperNcEnergy]
@[simp] theorem paperNcEnergy_apply (d lam : ℝ) (v : ℝ → ℂ) : paperNcEnergy d lam v =
    ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 + paperNcPotential d lam q * ‖v q‖ ^ 2) := by
  rw [paperNcEnergy]

/-- Printed finite-`d` radial Rayleigh quotient. -/
def paperNcRayleigh (d lam : ℝ) (v : ℝ → ℂ) : ℝ := paperNcEnergy d lam v / paperNcNormSq v
theorem paperNcRayleigh_def :
    paperNcRayleigh = fun d lam v ↦ paperNcEnergy d lam v / paperNcNormSq v := by
  funext _ _ _; rw [paperNcRayleigh]
@[simp] theorem paperNcRayleigh_apply (d lam : ℝ) (v : ℝ → ℂ) :
    paperNcRayleigh d lam v = paperNcEnergy d lam v / paperNcNormSq v := by rw [paperNcRayleigh]

/-- Printed `d = 0` radial Sturm-Liouville operator `(-∂_q² - q⁻¹ ∂_q - (2 q²)⁻¹) v`. -/
def paperNcOpD0 (v : ℝ → ℂ) (q : ℝ) : ℂ :=
  -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q - ((1 / (2 * q ^ 2) : ℝ) : ℂ) * v q
theorem paperNcOpD0_def : paperNcOpD0 = fun (v : ℝ → ℂ) (q : ℝ) ↦
    -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q - ((1 / (2 * q ^ 2) : ℝ) : ℂ) * v q := by
  funext _ _; rw [paperNcOpD0]
@[simp] theorem paperNcOpD0_apply (v : ℝ → ℂ) (q : ℝ) : paperNcOpD0 v q =
    -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q - ((1 / (2 * q ^ 2) : ℝ) : ℂ) * v q := by
  rw [paperNcOpD0]

/-- Printed finite-`d` radial Sturm-Liouville operator
`(-∂_q² - q⁻¹ ∂_q + U_{(d,λ)}^{(x,y)}(q)) v`. -/
def paperNcOp (d lam : ℝ) (v : ℝ → ℂ) (q : ℝ) : ℂ :=
  -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q + (paperNcPotential d lam q : ℂ) * v q
theorem paperNcOp_def : paperNcOp = fun d lam (v : ℝ → ℂ) (q : ℝ) ↦
    -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q + (paperNcPotential d lam q : ℂ) * v q := by
  funext _ _ _ _; rw [paperNcOp]
@[simp] theorem paperNcOp_apply (d lam : ℝ) (v : ℝ → ℂ) (q : ℝ) : paperNcOp d lam v q =
    -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q + (paperNcPotential d lam q : ℂ) * v q := by
  rw [paperNcOp]

/-- Canonical radial extension `V(p) = v √(p₁² + p₂²)` to `ℝ²`. -/
def radialExtension (v : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := v √(p.1 ^ 2 + p.2 ^ 2)
theorem radialExtension_def : radialExtension = fun v p ↦ v √(p.1 ^ 2 + p.2 ^ 2) := by
  funext _ _; rw [radialExtension]
@[simp] theorem radialExtension_apply (v : ℝ → ℂ) (p : ℝ × ℝ) :
    radialExtension v p = v √(p.1 ^ 2 + p.2 ^ 2) := by rw [radialExtension]

private lemma star_mul_ofReal_mul_re (c : ℝ) (z : ℂ) :
    (star z * ((c : ℂ) * z)).re = c * ‖z‖ ^ 2 := by
  rw [show star z * ((c : ℂ) * z) = (c : ℂ) * (star z * z) by ring, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp [Complex.sq_norm, Complex.normSq_apply]

private lemma eq_zero_of_not_mem_tsupport {α β : Type*} [TopologicalSpace α] [Zero β]
    {f : α → β} {s : Set α} {x : α} (hsupp : tsupport f ⊆ s) (hx : x ∉ s) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)

private lemma deriv_eq_zero_of_not_mem_tsupport {f : ℝ → ℂ} {a b q : ℝ}
    (hsupp : tsupport f ⊆ Icc a b) (hq : q ∉ Icc a b) : deriv f q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp (tsupport_deriv_subset h))

private lemma derivR_eq_zero_of_not_mem_tsupport {f : ℝ → ℝ} {a b q : ℝ}
    (hsupp : tsupport f ⊆ Icc a b) (hq : q ∉ Icc a b) : deriv f q = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp (tsupport_deriv_subset h))

private lemma mem_tsupport_of_ne {α β : Type*} [TopologicalSpace α] [Zero β]
    {f : α → β} {s : Set α} {x₀ : α} (hsupp : tsupport f ⊆ s) (hx₀ : f x₀ ≠ 0) : x₀ ∈ s := by
  by_contra hnot; exact hx₀ (eq_zero_of_not_mem_tsupport hsupp hnot)

private lemma exists_smooth_bump_Icc (a b x₀ : ℝ) (ha : a < x₀) (hb : x₀ < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc a b ∧ φ x₀ = 1 := by
  obtain ⟨φ, hsupp, _, hsm, _, hval⟩ :=
    exists_contDiff_tsupport_subset (s := Ioo a b) (x := x₀) (n := (⊤ : ℕ∞)) (Ioo_mem_nhds ha hb)
  exact ⟨φ, hsm, hsupp.trans Ioo_subset_Icc_self, hval⟩

private lemma setIntegral_Ioi_eq_intervalIntegral_of_tsupport {g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hg_supp : ∀ q, q ∉ Icc a b → g q = 0) :
    ∫ q in Ioi (0 : ℝ), g q = ∫ q in (a / 2)..(b + 1), g q := by
  have hfull1 : ∫ q in Ioi (0 : ℝ), g q = ∫ q, g q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
      hg_supp q fun hmem ↦ hq (lt_of_lt_of_le ha hmem.1)
  by_cases hab : a ≤ b
  · have hfull2 : ∫ q in Ioc (a / 2) (b + 1), g q = ∫ q, g q :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦
        hg_supp q fun hmem ↦ hq ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [hfull1, ← hfull2, intervalIntegral.integral_of_le (by linarith)]
  · have hg0 : g = 0 := by ext q; exact hg_supp q fun hmem ↦ hab (hmem.1.trans hmem.2)
    simp [hg0]

private lemma integrableOn_Ioi_of_tsupport {g : ℝ → ℝ} (a b : ℝ)
    (hg_cont : Continuous g) (hg_supp : ∀ q, q ∉ Icc a b → g q = 0) :
    IntegrableOn g (Ioi (0 : ℝ)) :=
  (hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun q hq ↦ by by_contra hnot; exact hq (hg_supp q hnot))).integrableOn

private lemma pos_integral_Ioi_of_tsupport {g : ℝ → ℝ} {a b q₀ : ℝ}
    (ha : 0 < a) (hg_cont : Continuous g) (hg_nonneg : ∀ q, 0 ≤ g q)
    (hg_supp : ∀ q, q ∉ Icc a b → g q = 0) (hq₀_mem : q₀ ∈ Icc a b) (hq₀_pos : 0 < g q₀) :
    0 < ∫ q in Ioi (0 : ℝ), g q := by
  have hab : a ≤ b := hq₀_mem.1.trans hq₀_mem.2
  rw [setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hg_supp]
  exact intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn
    (fun x _ ↦ hg_nonneg x) ⟨q₀, ⟨by linarith [hq₀_mem.1], by linarith [hq₀_mem.2]⟩, hq₀_pos⟩

private lemma continuous_mul_sq_of_tsupport {a b : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv_cont : Continuous v) (hsupp : tsupport v ⊆ Icc a b) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Ioi (0 : ℝ))) :
    Continuous fun q : ℝ ↦ q * (V q * ‖v q‖ ^ 2) := by
  rw [continuous_iff_continuousAt]; intro q
  by_cases hqa : q < a
  · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [Iio_mem_nhds hqa] with t ht
    simp [eq_zero_of_not_mem_tsupport hsupp (fun h ↦ absurd h.1 (not_le.mpr ht))]
  · have hqpos : 0 < q := lt_of_lt_of_le ha (not_lt.mp hqa)
    exact continuousAt_id.mul ((hV.continuousAt (isOpen_Ioi.mem_nhds hqpos)).mul (by fun_prop))

private lemma continuousOn_paperNcPotential_Ioi (d lam : ℝ) :
    ContinuousOn (fun q : ℝ ↦ paperNcPotential d lam q) (Ioi (0 : ℝ)) := by
  intro q (hq : 0 < q); simp only [paperNcPotential_def]
  have hsq : ContinuousAt (fun t : ℝ ↦ 1 + d ^ 2 * t ^ 2) q := by fun_prop
  have hnum1 : ContinuousAt (fun t : ℝ ↦ (1 + lam * (1 + d ^ 2 * t ^ 2)) * d ^ 2) q :=
    (continuousAt_const.add (continuousAt_const.mul hsq)).mul continuousAt_const
  have hnum2 : ContinuousAt (fun t : ℝ ↦ 4 * (lam - 1) * (1 - lam * (1 + d ^ 2 * t ^ 2))) q :=
    continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hsq))
  have hm3 : ContinuousAt (fun t : ℝ ↦ lam * (1 + 2 * lam) * d ^ 2 * t ^ 2) q := by fun_prop
  have hden1 : ((fun t : ℝ ↦ 1 + d ^ 2 * t ^ 2) q) ^ 2 ≠ 0 := by dsimp only; positivity
  have hdens : √((fun t : ℝ ↦ 1 + d ^ 2 * t ^ 2) q) ≠ 0 := by
    dsimp only; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (continuousAt_const.mul ((hnum1.div (hsq.pow 2) hden1).add
    ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hq.ne')).mul
    (((continuousAt_const.add (hnum2.div hsq.sqrt hdens)).add hm3))))).continuousWithinAt

/-- Strict positivity of `paperNcNormSq v` for any nonzero `C¹` profile compactly supported in
`(0, ∞)`. -/
theorem paperNcNormSq_pos {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) {v : ℝ → ℂ}
    (hv : ContDiff ℝ 1 v) (hsupp : tsupport v ⊆ Icc a b) (hne : ∃ q, v q ≠ 0) :
    0 < paperNcNormSq v := by
  rw [paperNcNormSq_apply]; obtain ⟨q₀, hq₀⟩ := hne
  have hq₀_mem : q₀ ∈ Icc a b := mem_tsupport_of_ne hsupp hq₀
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le ha hq₀_mem.1
  have hv_cont : Continuous v := hv.continuous
  exact pos_integral_Ioi_of_tsupport ha (by fun_prop)
    (fun q ↦ by
      by_cases hq : q ∈ Icc a b
      · exact mul_nonneg (lt_of_lt_of_le ha hq.1).le (sq_nonneg _)
      · simp [eq_zero_of_not_mem_tsupport hsupp hq])
    (fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]) hq₀_mem (by positivity)

private lemma integral_conj_mul_radialOp_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {v : ℝ → ℂ}
    (hv : ContDiff ℝ 2 v) (hsupp : tsupport v ⊆ Icc a b) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Ioi (0 : ℝ))) :
    ∫ q in Ioi (0 : ℝ),
        q * (star (v q) * (-(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q + (V q : ℂ) * v q)).re =
      ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 + V q * ‖v q‖ ^ 2) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hdv : ContDiff ℝ 1 (deriv v) := hv.deriv' (n := 1)
  have hv_cont : Continuous v := hv.continuous; have hdv_cont : Continuous (deriv v) :=
    hdv.continuous
  have hdv2_cont : Continuous (deriv (deriv v)) := (hdv.deriv' (n := 0)).continuous
  let op0 : ℝ → ℂ := fun q ↦ -(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q
  have hkin_supp : ∀ q, q ∉ Icc a b → q * ‖deriv v q‖ ^ 2 = 0 := fun q hq ↦ by
    simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq]
  have hop0_supp : ∀ q, q ∉ Icc a b → q * (star (v q) * op0 q).re = 0 := fun q hq ↦ by
    simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hop0_cont : Continuous fun q : ℝ ↦ q * (star (v q) * op0 q).re := by
    rw [continuous_iff_continuousAt]; intro q
    by_cases hqa : q < a
    · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [Iio_mem_nhds hqa] with t ht
      simp [eq_zero_of_not_mem_tsupport hsupp (fun h ↦ absurd h.1 (not_le.mpr ht))]
    · have hqpos : 0 < q := lt_of_lt_of_le ha (not_lt.mp hqa)
      have hinv : ContinuousAt (fun t : ℝ ↦ (t⁻¹ : ℂ)) q :=
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ hqpos.ne')).congr
          (Eventually.of_forall fun t ↦ by simp)
      exact continuousAt_id.mul (Complex.continuous_re.continuousAt.comp
        ((continuous_star.continuousAt.comp hv_cont.continuousAt).mul
          ((hdv2_cont.continuousAt.neg).sub (hinv.mul hdv_cont.continuousAt))))
  have hkin_cont : Continuous fun q : ℝ ↦ q * ‖deriv v q‖ ^ 2 := by fun_prop
  let F : ℝ → ℝ := fun q ↦ q * (star (v q) * deriv v q).re
  have hF_deriv : ∀ q ∈ uIcc (a / 2) (b + 1),
      HasDerivAt F (q * ‖deriv v q‖ ^ 2 - q * (star (v q) * op0 q).re) q := by
    intro q hq; rw [uIcc_of_le (by linarith)] at hq; have hq_pos : 0 < q := by linarith [hq.1]
    have hstar_q : HasDerivAt (fun t ↦ star (v t)) (star (deriv v q)) q :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt q
        (hv1.differentiable_one q).hasDerivAt
    have hFc : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (star (v t) * deriv v t))
        ((1 : ℂ) * (star (v q) * deriv v q) +
          (q : ℂ) * (star (deriv v q) * deriv v q + star (v q) * deriv (deriv v) q)) q :=
      ((hasDerivAt_id q).ofReal_comp.mul
        (hstar_q.mul (hdv.differentiable_one q).hasDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hFre : HasDerivAt F
        (Complex.reCLM ((1 : ℂ) * (star (v q) * deriv v q) +
          (q : ℂ) * (star (deriv v q) * deriv v q + star (v q) * deriv (deriv v) q))) q := by
      convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hFc using 1
      ext t; simp [F, Complex.reCLM_apply, Complex.mul_re]
    refine hFre.congr_deriv ?_
    have hst : star (deriv v q) * deriv v q = ((‖deriv v q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hin : (star (v q) * ((q : ℂ)⁻¹ * deriv v q)).re = q⁻¹ * (star (v q) * deriv v q).re := by
      rw [← mul_assoc, mul_comm (star (v q)) ((q : ℂ)⁻¹), mul_assoc, ← Complex.ofReal_inv]
      simp [Complex.mul_re]
    have hcancel : q * (q⁻¹ * (star (v q) * deriv v q).re) = (star (v q) * deriv v q).re := by
      field_simp [hq_pos.ne']
    have hop_eq : (star (v q) * op0 q).re =
        -(star (v q) * deriv (deriv v) q).re - q⁻¹ * (star (v q) * deriv v q).re := by
      simp only [op0, mul_sub, mul_neg, Complex.sub_re, Complex.neg_re, hin]
    have hmul_q : Complex.reCLM ((1 : ℂ) * (star (v q) * deriv v q) +
        (q : ℂ) * (star (deriv v q) * deriv v q + star (v q) * deriv (deriv v) q)) =
        (star (v q) * deriv v q).re +
          q * (‖deriv v q‖ ^ 2 + (star (v q) * deriv (deriv v) q).re) := by
      rw [hst]; simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, one_mul]
    rw [hop_eq, hmul_q]; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((hkin_cont.sub hop0_cont).intervalIntegrable _ _)
  have hva : v (a / 2) = 0 := eq_zero_of_not_mem_tsupport hsupp (fun h ↦ by linarith [h.1])
  have hvb : v (b + 1) = 0 := eq_zero_of_not_mem_tsupport hsupp (fun h ↦ by linarith [h.2])
  rw [show F (a / 2) = 0 by simp [F, hva], show F (b + 1) = 0 by simp [F, hvb], sub_zero,
    intervalIntegral.integral_sub (hkin_cont.intervalIntegrable _ _)
      (hop0_cont.intervalIntegrable _ _)] at hftc
  have hibp : ∫ q in Ioi (0 : ℝ), q * (star (v q) * op0 q).re =
      ∫ q in Ioi (0 : ℝ), q * ‖deriv v q‖ ^ 2 := by
    rw [setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hop0_supp,
      setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hkin_supp]; linarith
  have hV_cont := continuous_mul_sq_of_tsupport ha hv_cont hsupp hV
  have hV_supp : ∀ q, q ∉ Icc a b → q * (V q * ‖v q‖ ^ 2) = 0 := fun q hq ↦ by
    simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hint_op0 := integrableOn_Ioi_of_tsupport a b hop0_cont hop0_supp
  have hint_kin := integrableOn_Ioi_of_tsupport a b hkin_cont hkin_supp
  have hint_V := integrableOn_Ioi_of_tsupport a b hV_cont hV_supp
  have hcongr_lhs : (fun q : ℝ ↦ q * (star (v q) * (op0 q + (V q : ℂ) * v q)).re) =
      fun q ↦ q * (star (v q) * op0 q).re + q * (V q * ‖v q‖ ^ 2) := by
    ext q; rw [mul_add, Complex.add_re, star_mul_ofReal_mul_re, mul_add]
  have hcongr_rhs : (fun q : ℝ ↦ q * (‖deriv v q‖ ^ 2 + V q * ‖v q‖ ^ 2)) =
      fun q ↦ q * ‖deriv v q‖ ^ 2 + q * (V q * ‖v q‖ ^ 2) := by ext q; ring
  change ∫ q in Ioi (0 : ℝ), q * (star (v q) * (op0 q + (V q : ℂ) * v q)).re = _
  rw [hcongr_lhs, hcongr_rhs, integral_add hint_op0 hint_V, integral_add hint_kin hint_V, hibp]

/-- Integration by parts for `paperNcOpD0`: on `C²` functions compactly supported in `(0, ∞)`,
`∫_0^∞ q Re(v* L_0 v) dq = paperNcEnergyD0 v`. -/
theorem integral_conj_mul_paperNcOpD0_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {v : ℝ → ℂ}
    (hv : ContDiff ℝ 2 v) (hsupp : tsupport v ⊆ Icc a b) :
    ∫ q in Ioi (0 : ℝ), q * (star (v q) * paperNcOpD0 v q).re = paperNcEnergyD0 v := by
  have hV : ContinuousOn (fun q : ℝ ↦ -(1 / (2 * q ^ 2))) (Ioi (0 : ℝ)) := fun q (hq : 0 < q) ↦
    (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq.ne'))).neg.continuousWithinAt
  have h := integral_conj_mul_radialOp_eq ha hab hv hsupp hV
  have hlhs : (fun q : ℝ ↦ q * (star (v q) * paperNcOpD0 v q).re) =
      fun q ↦ q * (star (v q) * (-(deriv (deriv v) q) - (q⁻¹ : ℂ) * deriv v q +
        ((-(1 / (2 * q ^ 2)) : ℝ) : ℂ) * v q)).re := by
    ext q; congr 3; simp only [paperNcOpD0_apply, Complex.ofReal_neg]; ring
  have hrhs : paperNcEnergyD0 v =
      ∫ q in Ioi (0 : ℝ), q * (‖deriv v q‖ ^ 2 + (-(1 / (2 * q ^ 2))) * ‖v q‖ ^ 2) := by
    rw [paperNcEnergyD0_apply]; congr 1; ext q; ring
  rw [hlhs, hrhs]; exact h

/-- Integration by parts for `paperNcOp d lam`: on `C²` functions compactly supported in `(0, ∞)`,
`∫_0^∞ q Re(v* L_{d,λ} v) dq = paperNcEnergy d lam v`. -/
theorem integral_conj_mul_paperNcOp_eq (d lam : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (hsupp : tsupport v ⊆ Icc a b) :
    ∫ q in Ioi (0 : ℝ), q * (star (v q) * paperNcOp d lam v q).re = paperNcEnergy d lam v := by
  have h := integral_conj_mul_radialOp_eq ha hab hv hsupp (continuousOn_paperNcPotential_Ioi d lam)
  rw [paperNcEnergy_apply]; simp_rw [paperNcOp_apply]; exact h

/-- Operator-expectation form of `paperNcRayleighD0` on `C²` radial profiles compactly
supported in `(0, ∞)` without vacuous compactly supported eigenfunction assumptions. -/
theorem paperNcRayleighD0_eq_operator_expectation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (hsupp : tsupport v ⊆ Icc a b) (hne : ∃ q, v q ≠ 0) :
    0 < paperNcNormSq v ∧
      paperNcRayleighD0 v =
        (∫ q in Ioi (0 : ℝ), q * (star (v q) * paperNcOpD0 v q).re) / paperNcNormSq v := by
  refine ⟨paperNcNormSq_pos ha hab (hv.of_le (by norm_num)) hsupp hne, ?_⟩
  rw [paperNcRayleighD0_apply, integral_conj_mul_paperNcOpD0_eq ha hab hv hsupp]

/-- Operator-expectation form of `paperNcRayleigh` on `C²` radial profiles compactly
supported in `(0, ∞)` without vacuous compactly supported eigenfunction assumptions. -/
theorem paperNcRayleigh_eq_operator_expectation (d lam : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (hsupp : tsupport v ⊆ Icc a b) (hne : ∃ q, v q ≠ 0) :
    0 < paperNcNormSq v ∧
      paperNcRayleigh d lam v =
        (∫ q in Ioi (0 : ℝ), q * (star (v q) * paperNcOp d lam v q).re) / paperNcNormSq v := by
  refine ⟨paperNcNormSq_pos ha hab (hv.of_le (by norm_num)) hsupp hne, ?_⟩
  rw [paperNcRayleigh_apply, integral_conj_mul_paperNcOp_eq d lam ha hab hv hsupp]

/-- Any `C^∞` radial profile `v` compactly supported in `[a, b] ⊂ (0, ∞)` extends to a `C^∞`
compactly supported function `radialExtension v` on `ℝ²`. -/
theorem contDiff_radialExtension {a b : ℝ} (ha : 0 < a) {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (hsupp : tsupport v ⊆ Icc a b) :
    ContDiff ℝ ∞ (radialExtension v) ∧ HasCompactSupport (radialExtension v) := by
  constructor
  · rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 = 0
    · have hev : radialExtension v =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
          continuous_const).mem_nhds (by simpa [hp] using sq_pos_of_pos ha)] with q hq
        rw [radialExtension_apply]
        exact eq_zero_of_not_mem_tsupport hsupp
          fun hmem ↦ absurd hmem.1 (not_le.mpr ((Real.sqrt_lt' ha).mpr hq))
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact hv.contDiffAt.comp p
        (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt hp)
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -max b 0) (b := max b 0)).prod
        (isCompact_Icc (a := -max b 0) (b := max b 0))) fun p hp ↦ ?_
    rw [Function.mem_support, radialExtension_apply] at hp
    have hmem := mem_tsupport_of_ne hsupp hp
    have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ max b 0 ^ 2 := by
      have hle : √(p.1 ^ 2 + p.2 ^ 2) ≤ max b 0 := hmem.2.trans (le_max_left b 0)
      calc p.1 ^ 2 + p.2 ^ 2 = (√(p.1 ^ 2 + p.2 ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ max b 0 ^ 2 := by gcongr
    have h1 : |p.1| ≤ max b 0 := by
      rw [← abs_of_nonneg (le_max_right b 0), ← sq_le_sq]; nlinarith [sq_nonneg p.2]
    have h2 : |p.2| ≤ max b 0 := by
      rw [← abs_of_nonneg (le_max_right b 0), ← sq_le_sq]; nlinarith [sq_nonneg p.1]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩

private lemma log_div_mem_Icc_iff {q K ε : ℝ} (hq : 0 < q) (hK : 0 < K) (hε : 0 < ε) :
    Real.log (q / ε) / K ∈ Icc (1 : ℝ) 3 ↔ q ∈ Icc (ε * Real.exp K) (ε * Real.exp (3 * K)) := by
  constructor
  · rintro ⟨h1, h3⟩
    have hexp1 : Real.exp K ≤ q / ε := by
      simpa [Real.exp_log (div_pos hq hε)] using Real.exp_le_exp.mpr ((le_div_iff₀ hK).mp h1)
    have hexp3 : q / ε ≤ Real.exp (3 * K) := by
      simpa [Real.exp_log (div_pos hq hε)] using Real.exp_le_exp.mpr ((div_le_iff₀ hK).mp h3)
    exact ⟨by nlinarith [(le_div_iff₀ hε).mp hexp1], by nlinarith [(div_le_iff₀ hε).mp hexp3]⟩
  · rintro ⟨h1, h3⟩
    have hq1 : Real.exp K ≤ q / ε := (le_div_iff₀ hε).mpr (by linarith)
    have hq3 : q / ε ≤ Real.exp (3 * K) := (div_le_iff₀ hε).mpr (by linarith)
    have hl1 : K ≤ Real.log (q / ε) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos K) hq1
    have hl3 : Real.log (q / ε) ≤ 3 * K := by
      simpa [Real.log_exp] using Real.log_le_log (div_pos hq hε) hq3
    exact ⟨(le_div_iff₀ hK).mpr (by linarith), (div_le_iff₀ hK).mpr (by linarith)⟩

private lemma integral_inv_mul_log_scale {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ u, u ∉ Icc (1 : ℝ) 3 → g u = 0) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∫ q in Ioi (0 : ℝ), (if 0 < q then q⁻¹ * g (Real.log (q / ε) / K) else 0) =
      K * ∫ u in Ioi (0 : ℝ), g u := by
  let a : ℝ := ε * Real.exp K; let b : ℝ := ε * Real.exp (3 * K)
  have ha : 0 < a := by positivity
  let f : ℝ → ℝ := fun q ↦ if 0 < q then q⁻¹ * g (Real.log (q / ε) / K) else 0
  have hf_supp : ∀ q, q ∉ Icc a b → f q = 0 := fun q hq ↦ by
    by_cases hqpos : 0 < q
    · simp [f, hqpos, hg_supp _ fun hmem ↦ hq ((log_div_mem_Icc_iff hqpos hK hε).mp hmem)]
    · simp [f, hqpos]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro q
    by_cases hqa : q < a
    · refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [Iio_mem_nhds hqa] with t ht
      exact hf_supp t fun hmem ↦ absurd hmem.1 (not_le.mpr ht)
    · have hqpos : 0 < q := lt_of_lt_of_le ha (not_lt.mp hqa)
      have hev : f =ᶠ[𝓝 q] fun t ↦ t⁻¹ * g (Real.log (t / ε) / K) := by
        filter_upwards [isOpen_Ioi.mem_nhds hqpos] with t ht; simp [f, show 0 < t from ht]
      have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (t / ε) / K) q :=
        ((continuousAt_id.div_const ε).log (div_pos hqpos hε).ne').div_const K
      exact ((continuousAt_inv₀ hqpos.ne').mul (hg_cont.continuousAt.comp hlog)).congr hev.symm
  let G : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, g t
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 u)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have ha_lt_b : a / 2 ≤ b + 1 := by
    have hK3 : K < 3 * K := by linarith
    have hexp : a < b := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hK3) hε
    linarith
  have hcomp_deriv : ∀ q ∈ uIcc (a / 2) (b + 1),
      HasDerivAt (fun t ↦ K * G (Real.log (t / ε) / K)) (f q) q := by
    intro q hq; rw [uIcc_of_le ha_lt_b] at hq
    have hqpos : 0 < q := by linarith [hq.1]
    have h1 : HasDerivAt (fun t : ℝ ↦ t / ε) ε⁻¹ q := by simpa using (hasDerivAt_id q).div_const ε
    have hl0 : HasDerivAt (fun t : ℝ ↦ Real.log (t / ε)) ((q / ε)⁻¹ * ε⁻¹) q :=
      HasDerivAt.comp q (Real.hasDerivAt_log (div_pos hqpos hε).ne') h1
    have hl : HasDerivAt (fun t : ℝ ↦ Real.log (t / ε) / K) ((K * q)⁻¹) q :=
      (hl0.div_const K).congr_deriv (by field_simp [hK.ne', hε.ne', hqpos.ne'])
    refine ((HasDerivAt.comp q (hG_deriv (Real.log (q / ε) / K)) hl).const_mul K).congr_deriv ?_
    dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hqpos h]; field_simp [hK.ne', hqpos.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
    (hf_cont.intervalIntegrable _ _)
  rw [setIntegral_Ioi_eq_intervalIntegral_of_tsupport ha hf_supp, hftc]
  have hlo_lt : Real.log ((a / 2) / ε) / K < 1 := by
    rw [show (a / 2) / ε = Real.exp K / 2 by dsimp [a]; field_simp [hε.ne'],
      div_lt_one hK, Real.log_lt_iff_lt_exp (by positivity)]; linarith [Real.exp_pos K]
  have hGlo : G (Real.log ((a / 2) / ε) / K) = 0 := by
    dsimp only [G]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.mem_uIcc] at ht
    exact hg_supp t fun hmem ↦
      absurd hmem.1 (not_le.mpr (by rcases ht with h | h <;> linarith [h.2]))
  have hhi_gt : 3 < Real.log ((b + 1) / ε) / K := by
    rw [lt_div_iff₀ hK, Real.lt_log_iff_exp_lt (by positivity)]
    calc Real.exp (3 * K) = b / ε := by dsimp [b]; field_simp [hε.ne']
      _ < (b + 1) / ε := div_lt_div_of_pos_right (by linarith) hε
  have hGhi : G (Real.log ((b + 1) / ε) / K) = ∫ u in Ioi (0 : ℝ), g u := by
    dsimp only [G]; set uhi := Real.log ((b + 1) / ε) / K
    have hfull1 : ∫ t in (0 : ℝ)..uhi, g t = ∫ t, g t := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        hg_supp t fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hfull2 : ∫ u in Ioi (0 : ℝ), g u = ∫ u, g u :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
        hg_supp u fun hmem ↦ hu (lt_of_lt_of_le zero_lt_one hmem.1)
    exact hfull1.trans hfull2.symm
  rw [hGlo, hGhi, mul_zero, sub_zero]

private lemma integral_q_mul_log_scale {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : ∀ u, u ∉ Icc (1 : ℝ) 3 → g u = 0) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∫ q in Ioi (0 : ℝ), (if 0 < q then q * g (Real.log (q / ε) / K) else 0) =
      ε ^ 2 * K * ∫ u in Ioi (0 : ℝ), Real.exp (2 * K * u) * g u := by
  let h : ℝ → ℝ := fun u ↦ Real.exp (2 * K * u) * g u
  have hh_cont : Continuous h := (by fun_prop : Continuous fun u ↦ Real.exp (2 * K * u)).mul hg_cont
  have hsc := integral_inv_mul_log_scale hh_cont (fun u hu ↦ by simp [h, hg_supp u hu]) hK hε
  have hcongr : (fun q : ℝ ↦ if 0 < q then q * g (Real.log (q / ε) / K) else 0) =
      fun q ↦ ε ^ 2 * (if 0 < q then q⁻¹ * h (Real.log (q / ε) / K) else 0) := by
    ext q; by_cases hq : 0 < q
    · simp only [ite_eq_left_iff.mpr fun hc ↦ absurd hq hc, h]
      have hexp : Real.exp (2 * K * (Real.log (q / ε) / K)) = (q / ε) ^ 2 := by
        rw [show 2 * K * (Real.log (q / ε) / K) = ((2 : ℕ) : ℝ) * Real.log (q / ε) by
          field_simp [hK.ne']; ring, Real.exp_nat_mul, Real.exp_log (div_pos hq hε)]
      rw [hexp]; field_simp [hε.ne', hq.ne']
    · simp [hq]
  rw [hcongr, integral_const_mul, hsc]; ring

/-- Smooth log-bump family `v_{K,ε}(q) = ψ(log(q/ε)/K)`: each `v_{K,ε}` and its radial 2D
extension are `C^∞` and compactly supported, `paperNcEnergyD0 v_{K,ε}` is independent of `ε`, and
`paperNcNormSq v_{K,ε}` scales as `ε² K D₀(K)`. -/
theorem logBump_family_scaling :
    ∃ (ψ : ℝ → ℝ) (I_kin I_mass : ℝ), 0 < I_mass ∧ 0 ≤ I_kin ∧
      ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Icc 1 3 ∧ ψ 2 = 1 ∧
      ∀ K ε : ℝ, 0 < K → 0 < ε →
        let v : ℝ → ℂ := fun q ↦ if 0 < q then ((ψ (Real.log (q / ε) / K) : ℝ) : ℂ) else 0
        let D0 : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (2 * K * u) * ψ u ^ 2
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
          tsupport v ⊆ Icc (ε * Real.exp K) (ε * Real.exp (3 * K)) ∧
          (∃ q, v q ≠ 0) ∧
          ContDiff ℝ ∞ (radialExtension v) ∧ HasCompactSupport (radialExtension v) ∧
          0 < D0 ∧
          paperNcEnergyD0 v = K⁻¹ * I_kin - (K / 2) * I_mass ∧
          paperNcNormSq v = ε ^ 2 * K * D0 := by
  obtain ⟨ψ, hψ_smooth, hψ_cc, hψ_val⟩ := exists_smooth_bump_Icc 1 3 2 (by norm_num) (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by simp)
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hdψ_cont : Continuous (deriv ψ) := hψ1.continuous_deriv_one
  let I_kin : ℝ := ∫ u in Ioi (0 : ℝ), deriv ψ u ^ 2; let I_mass : ℝ := ∫ u in Ioi (0 : ℝ), ψ u ^ 2
  have hψ_supp : ∀ u, u ∉ Icc (1 : ℝ) 3 → ψ u = 0 := fun u hu ↦
    eq_zero_of_not_mem_tsupport hψ_cc hu
  have hdψ_supp : ∀ u, u ∉ Icc (1 : ℝ) 3 → deriv ψ u = 0 := fun u hu ↦
    derivR_eq_zero_of_not_mem_tsupport hψ_cc hu
  have hI_mass_pos : 0 < I_mass :=
    pos_integral_Ioi_of_tsupport (b := 3) (q₀ := 2) zero_lt_one (by fun_prop)
      (fun _ ↦ sq_nonneg _) (fun u hu ↦ by simp [hψ_supp u hu]) ⟨by norm_num, by norm_num⟩
      (by simp [hψ_val])
  refine ⟨ψ, I_kin, I_mass, hI_mass_pos, integral_nonneg fun _ ↦ sq_nonneg _,
    hψ_smooth, hψ_cc, hψ_val, ?_⟩
  intro K ε hK hε; let a : ℝ := ε * Real.exp K; let b : ℝ := ε * Real.exp (3 * K)
  have ha : 0 < a := by positivity
  let v : ℝ → ℂ := fun q ↦ if 0 < q then ((ψ (Real.log (q / ε) / K) : ℝ) : ℂ) else 0
  let D0 : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (2 * K * u) * ψ u ^ 2
  have hv_tsupp : tsupport v ⊆ Icc a b := closure_minimal (fun q hq ↦ by
    rw [Function.mem_support] at hq
    have hqpos : 0 < q := by by_contra hle; simp [v, hle] at hq
    exact (log_div_mem_Icc_iff hqpos hK hε).mp
      (mem_tsupport_of_ne hψ_cc (by simpa [v, hqpos] using hq))) isClosed_Icc
  have hv_cs : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun q hq ↦ hv_tsupp (subset_closure hq)
  have hv_smooth : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]; intro q
    by_cases hqpos : 0 < q
    · have hev : v =ᶠ[𝓝 q] fun t ↦ ((ψ (Real.log (t / ε) / K) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hqpos] with t ht; simp [v, show 0 < t from ht]
      have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (t / ε) / K) q :=
        ((contDiffAt_id.div_const ε).log (div_pos hqpos hε).ne').div_const K
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q
        (hψ_smooth.contDiffAt.comp q hlog)).congr_of_eventuallyEq hev
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp hqpos) ha)] with t ht
      exact eq_zero_of_not_mem_tsupport hv_tsupp (fun h ↦ absurd h.1 (not_le.mpr ht))
  have hv_ne : ∃ q, v q ≠ 0 := ⟨ε * Real.exp (2 * K), by
    have hqpos : 0 < ε * Real.exp (2 * K) := by positivity
    have harg : Real.log ((ε * Real.exp (2 * K)) / ε) / K = 2 := by
      rw [mul_div_cancel_left₀ _ hε.ne', Real.log_exp]; field_simp [hK.ne']
    simp [v, hqpos, harg, hψ_val]⟩
  obtain ⟨hV_smooth, hV_cs⟩ := contDiff_radialExtension ha hv_smooth hv_tsupp
  have hD0_pos : 0 < D0 :=
    pos_integral_Ioi_of_tsupport (b := 3) (q₀ := 2) zero_lt_one (by fun_prop)
      (fun _ ↦ by positivity) (fun u hu ↦ by simp [hψ_supp u hu])
      ⟨by norm_num, by norm_num⟩ (by simp [hψ_val, Real.exp_pos])
  have hv_deriv_pos : ∀ {q : ℝ}, 0 < q →
      deriv v q = (((K * q)⁻¹ * deriv ψ (Real.log (q / ε) / K) : ℝ) : ℂ) := fun {q} hqpos ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / ε) ε⁻¹ q := by simpa using (hasDerivAt_id q).div_const ε
    have hl0 : HasDerivAt (fun t : ℝ ↦ Real.log (t / ε)) ((q / ε)⁻¹ * ε⁻¹) q :=
      HasDerivAt.comp q (Real.hasDerivAt_log (div_pos hqpos hε).ne') h1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t / ε) / K) ((K * q)⁻¹) q :=
      (hl0.div_const K).congr_deriv (by field_simp [hK.ne', hε.ne', hqpos.ne'])
    have h3 : HasDerivAt (fun t : ℝ ↦ ψ (Real.log (t / ε) / K))
        (deriv ψ (Real.log (q / ε) / K) * (K * q)⁻¹) q :=
      HasDerivAt.comp q (hψ1.differentiable_one _).hasDerivAt h2
    have h4 : HasDerivAt (fun t : ℝ ↦ ((ψ (Real.log (t / ε) / K) : ℝ) : ℂ))
        (((K * q)⁻¹ * deriv ψ (Real.log (q / ε) / K) : ℝ) : ℂ) q := by
      simpa [mul_comm] using h3.ofReal_comp
    have hev : (fun t : ℝ ↦ ((ψ (Real.log (t / ε) / K) : ℝ) : ℂ)) =ᶠ[𝓝 q] v := by
      filter_upwards [isOpen_Ioi.mem_nhds hqpos] with t ht; simp [v, show 0 < t from ht]
    exact (h4.congr_of_eventuallyEq hev.symm).deriv
  have hkin_eq : ∫ q in Ioi (0 : ℝ), q * ‖deriv v q‖ ^ 2 = K⁻¹ * I_kin := by
    have hcongr : Set.EqOn (fun q ↦ q * ‖deriv v q‖ ^ 2)
        (fun q ↦ K ^ (-2 : ℝ) * (if 0 < q then q⁻¹ * deriv ψ (Real.log (q / ε) / K) ^ 2 else 0))
        (Ioi (0 : ℝ)) := fun q (hq : 0 < q) ↦ by
      dsimp only; rw [hv_deriv_pos hq, ite_eq_left_iff.mpr fun hc ↦ absurd hq hc,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        show (K : ℝ) ^ (-2 : ℝ) = (K ^ 2)⁻¹ by rw [Real.rpow_neg hK.le]; norm_cast]
      field_simp [hK.ne', hq.ne']
    have hsc := integral_inv_mul_log_scale (g := fun u ↦ deriv ψ u ^ 2) (by fun_prop)
      (fun u hu ↦ by simp [hdψ_supp u hu]) hK hε
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsc,
      show (K : ℝ) ^ (-2 : ℝ) = (K ^ 2)⁻¹ by rw [Real.rpow_neg hK.le]; norm_cast]
    dsimp [I_kin]; field_simp [hK.ne']
  have hmass_eq : ∫ q in Ioi (0 : ℝ), q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2) = (K / 2) * I_mass := by
    have hcongr : Set.EqOn (fun q ↦ q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2))
        (fun q ↦ (1 / 2) * (if 0 < q then q⁻¹ * ψ (Real.log (q / ε) / K) ^ 2 else 0))
        (Ioi (0 : ℝ)) := fun q (hq : 0 < q) ↦ by
      simp only [v, ite_eq_left_iff.mpr fun hc ↦ absurd hq hc, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]; field_simp [hq.ne']
    have hsc := integral_inv_mul_log_scale (g := fun u ↦ ψ u ^ 2) (by fun_prop)
      (fun u hu ↦ by simp [hψ_supp u hu]) hK hε
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      hsc]; dsimp [I_mass]; ring
  have henergy_eq : paperNcEnergyD0 v = K⁻¹ * I_kin - (K / 2) * I_mass := by
    have hv1 : ContDiff ℝ 1 v := hv_smooth.of_le (by simp)
    have hdv_cont : Continuous (deriv v) := hv1.continuous_deriv_one
    have hv_cont : Continuous v := hv_smooth.continuous
    have hi1 : IntegrableOn (fun q ↦ q * ‖deriv v q‖ ^ 2) (Ioi (0 : ℝ)) :=
      integrableOn_Ioi_of_tsupport a b (by fun_prop)
        fun q hq ↦ by simp [deriv_eq_zero_of_not_mem_tsupport hv_tsupp hq]
    have hi2_cont := continuous_mul_sq_of_tsupport ha hv_cont hv_tsupp
      (V := fun q ↦ 1 / (2 * q ^ 2)) fun q (hq : 0 < q) ↦
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq.ne'))).continuousWithinAt
    have hi2 : IntegrableOn (fun q ↦ q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)) (Ioi (0 : ℝ)) :=
      integrableOn_Ioi_of_tsupport a b hi2_cont
        fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hv_tsupp hq]
    have hsub : (fun q : ℝ ↦ q * (‖deriv v q‖ ^ 2 - (1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)) =
        fun q ↦ q * ‖deriv v q‖ ^ 2 - q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2) := funext fun _ ↦ by ring
    rw [paperNcEnergyD0_apply, hsub, integral_sub hi1 hi2, hkin_eq, hmass_eq]
  have hnorm_eq : paperNcNormSq v = ε ^ 2 * K * D0 := by
    have hcongr : Set.EqOn (fun q ↦ q * ‖v q‖ ^ 2)
        (fun q ↦ if 0 < q then q * ψ (Real.log (q / ε) / K) ^ 2 else 0) (Ioi (0 : ℝ)) :=
      fun q (hq : 0 < q) ↦ by simp [v, hq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsc := integral_q_mul_log_scale (g := fun u ↦ ψ u ^ 2) (by fun_prop)
      (fun u hu ↦ by simp [hψ_supp u hu]) hK hε
    rw [paperNcNormSq_apply, setIntegral_congr_fun measurableSet_Ioi hcongr, hsc]
  exact ⟨hv_smooth, hv_cs, hv_tsupp, hv_ne, hV_smooth, hV_cs, hD0_pos, henergy_eq, hnorm_eq⟩

/-- **Case-2 Refutation of the printed `d = 0` radial Rayleigh bound**: for every `M : ℝ`, there
exists a `C^∞` nonzero radial profile compactly supported in `(0, ∞)` with
`paperNcRayleighD0 v < M`. -/
theorem exists_smooth_radial_paperNcRayleighD0_lt (M : ℝ) :
    ∃ (a b : ℝ) (v : ℝ → ℂ), 0 < a ∧ a < b ∧ ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ Icc a b ∧ (∃ q, v q ≠ 0) ∧ paperNcRayleighD0 v < M := by
  obtain ⟨ψ, I_kin, I_mass, hIm_pos, hIk_nn, _hψ_sm, _hψ_cc, _hψ_v, hfam⟩ :=
    logBump_family_scaling
  let K : ℝ := max 1 (2 * (I_kin + 1) / I_mass)
  have hK_ge1 : 1 ≤ K := le_max_left _ _; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let D0 : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (2 * K * u) * ψ u ^ 2
  have hD0_pos : 0 < D0 := (hfam K 1 hK_pos zero_lt_one).2.2.2.2.2.2.1
  let B : ℝ := max 1 (1 - M)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε : ℝ := (√(K * D0 * B))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let v : ℝ → ℂ := fun q ↦ if 0 < q then ((ψ (Real.log (q / ε) / K) : ℝ) : ℂ) else 0
  obtain ⟨hv_sm, hv_cs, hv_tsupp, hv_ne, _, _, _, henergy, hnorm⟩ := hfam K ε hK_pos hε_pos
  have henergy_le : paperNcEnergyD0 v ≤ -1 := by
    rw [henergy]
    have h1 : K⁻¹ * I_kin ≤ I_kin := mul_le_of_le_one_left hIk_nn (inv_le_one_of_one_le₀ hK_ge1)
    have h2 : I_kin + 1 ≤ (K / 2) * I_mass := by
      have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * (I_kin + 1) / I_mass))
        hIm_pos.le
      rw [div_mul_cancel₀ _ hIm_pos.ne'] at this; linarith
    linarith
  have hden_eq : ε ^ 2 * K * D0 = B⁻¹ := by
    have hsq : √(K * D0 * B) ^ 2 = K * D0 * B := Real.sq_sqrt (by positivity)
    dsimp [ε]; rw [inv_pow, hsq]; field_simp [hK_pos.ne', hD0_pos.ne', hB_pos.ne']
  have hray_lt : paperNcRayleighD0 v < M := by
    rw [paperNcRayleighD0_apply, hnorm, hden_eq]
    have h1 : paperNcEnergyD0 v / B⁻¹ ≤ (-1 : ℝ) / B⁻¹ :=
      div_le_div_of_nonneg_right henergy_le (inv_nonneg.mpr hB_pos.le)
    have h2 : (-1 : ℝ) / B⁻¹ = -B := by rw [div_inv_eq_mul]; ring
    have h3 : -B ≤ M - 1 := by dsimp [B]; linarith [le_max_right (1 : ℝ) (1 - M)]
    linarith
  refine ⟨ε * Real.exp K, ε * Real.exp (3 * K), v, by positivity,
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hε_pos, hv_sm, hv_cs, hv_tsupp,
    hv_ne, hray_lt⟩

/-- **Case-2 Refutation of the printed positive `d = 0` eigenvalue claim**: there exists no
positive lower bound `σ₀ > 0` for `paperNcRayleighD0` on `C^∞` compactly supported radial profiles
in `(0, ∞)`. -/
theorem not_exists_pos_lower_bound_paperNcRayleighD0 :
    ¬ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ (a b : ℝ) (v : ℝ → ℂ), 0 < a → a < b →
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Icc a b →
      (∃ q, v q ≠ 0) → σ₀ ≤ paperNcRayleighD0 v := by
  rintro ⟨σ₀, _hσ₀, hlb⟩
  obtain ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, hlt⟩ :=
    exists_smooth_radial_paperNcRayleighD0_lt 0
  linarith [hlb a b v ha hab hv hcs hsupp hne]

/-- The `d = 0` printed Rayleigh quotient is not bounded below on `C^∞` compactly supported radial
profiles in `(0, ∞)`. -/
theorem not_bddBelow_paperNcRayleighD0 :
    ¬ BddBelow { r : ℝ | ∃ (a b : ℝ) (v : ℝ → ℂ), 0 < a ∧ a < b ∧ ContDiff ℝ ∞ v ∧
      HasCompactSupport v ∧ tsupport v ⊆ Icc a b ∧ (∃ q, v q ≠ 0) ∧ r = paperNcRayleighD0 v } := by
  rintro ⟨M, hM⟩
  obtain ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, hlt⟩ :=
    exists_smooth_radial_paperNcRayleighD0_lt M
  linarith [hM ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, rfl⟩]

/-- For every `d ≥ 0`, every `λ : ℝ`, and every `M : ℝ`, there exists a `C^∞` nonzero radial
profile compactly supported in `(0, ∞)` with `paperNcRayleigh d lam v < M`. -/
theorem exists_smooth_radial_paperNcRayleigh_lt {d : ℝ} (_hd : 0 ≤ d) (lam M : ℝ) :
    ∃ (a b : ℝ) (v : ℝ → ℂ), 0 < a ∧ a < b ∧ ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      tsupport v ⊆ Icc a b ∧ (∃ q, v q ≠ 0) ∧ paperNcRayleigh d lam v < M := by
  let C : ℝ := d ^ 2 * ((|lam| + 1) + (|lam| + 1) ^ 2 + 1 / 2)
  obtain ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, hlt⟩ :=
    exists_smooth_radial_paperNcRayleighD0_lt (M - C)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hv_cont : Continuous v := hv.continuous; have hdv_cont : Continuous (deriv v) :=
    hv1.continuous_deriv_one
  have hnorm_pos : 0 < paperNcNormSq v := paperNcNormSq_pos ha hab.le hv1 hsupp hne
  have hpot_le : ∀ {q : ℝ}, q ≠ 0 → paperNcPotential d lam q + 1 / (2 * q ^ 2) ≤ C :=
    fun {q} hq ↦ by
      have hdiff := paperNcPotential_sub_trueNcPotential d lam hq
      have hrem : 1 / (2 * q ^ 2) - 1 / (2 * (1 + d ^ 2 * q ^ 2) * q ^ 2) =
          d ^ 2 / (2 * (1 + d ^ 2 * q ^ 2)) := by
        have h1dq : 1 + d ^ 2 * q ^ 2 ≠ 0 := by positivity
        field_simp; ring
      have hrem_le : d ^ 2 / (2 * (1 + d ^ 2 * q ^ 2)) ≤ d ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg d) zero_lt_two (by nlinarith [sq_nonneg (d * q)])
      have hC : C = d ^ 2 * ((|lam| + 1) + (|lam| + 1) ^ 2) + d ^ 2 / 2 := by dsimp [C]; ring
      linarith [trueNcPotential_le d lam q]
  have hi_pot : IntegrableOn (fun q ↦ q * (paperNcPotential d lam q * ‖v q‖ ^ 2)) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b
      (continuous_mul_sq_of_tsupport ha hv_cont hsupp (continuousOn_paperNcPotential_Ioi d lam))
      fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hi_inv : IntegrableOn (fun q ↦ q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b
      (continuous_mul_sq_of_tsupport ha hv_cont hsupp fun q (hq : 0 < q) ↦
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq.ne'))).continuousWithinAt)
      fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have hi_kin : IntegrableOn (fun q ↦ q * ‖deriv v q‖ ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b (by fun_prop)
      fun q hq ↦ by simp [deriv_eq_zero_of_not_mem_tsupport hsupp hq]
  have hi_norm : IntegrableOn (fun q ↦ q * ‖v q‖ ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_of_tsupport a b (by fun_prop)
      fun q hq ↦ by simp [eq_zero_of_not_mem_tsupport hsupp hq]
  have henergy_le : paperNcEnergy d lam v ≤ paperNcEnergyD0 v + C * paperNcNormSq v := by
    have hs1 : (fun q ↦ q * (‖deriv v q‖ ^ 2 + paperNcPotential d lam q * ‖v q‖ ^ 2)) =
        fun q ↦ q * ‖deriv v q‖ ^ 2 + q * (paperNcPotential d lam q * ‖v q‖ ^ 2) := by ext q; ring
    have hs2 : (fun q ↦ q * (‖deriv v q‖ ^ 2 - (1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)) =
        fun q ↦ q * ‖deriv v q‖ ^ 2 - q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2) := by ext q; ring
    rw [paperNcEnergy_apply, paperNcEnergyD0_apply, paperNcNormSq_apply, hs1, hs2,
      integral_add hi_kin hi_pot, integral_sub hi_kin hi_inv, ← integral_const_mul]
    have hdiff : (∫ q in Ioi (0 : ℝ), q * (paperNcPotential d lam q * ‖v q‖ ^ 2)) +
        (∫ q in Ioi (0 : ℝ), q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)) ≤
        ∫ q in Ioi (0 : ℝ), C * (q * ‖v q‖ ^ 2) := by
      rw [← integral_add hi_pot hi_inv]
      refine setIntegral_mono_on (hi_pot.add hi_inv) (hi_norm.const_mul C) measurableSet_Ioi
        fun q (hq : 0 < q) ↦ ?_
      calc q * (paperNcPotential d lam q * ‖v q‖ ^ 2) + q * ((1 / (2 * q ^ 2)) * ‖v q‖ ^ 2)
          = (paperNcPotential d lam q + 1 / (2 * q ^ 2)) * (q * ‖v q‖ ^ 2) := by ring
        _ ≤ C * (q * ‖v q‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hpot_le hq.ne') (mul_nonneg hq.le (sq_nonneg _))
    linarith
  have hray_le : paperNcRayleigh d lam v ≤ paperNcRayleighD0 v + C := by
    rw [paperNcRayleigh_apply, paperNcRayleighD0_apply]
    calc paperNcEnergy d lam v / paperNcNormSq v
        ≤ (paperNcEnergyD0 v + C * paperNcNormSq v) / paperNcNormSq v :=
          div_le_div_of_nonneg_right henergy_le hnorm_pos.le
      _ = paperNcEnergyD0 v / paperNcNormSq v + C := by
          rw [add_div, mul_div_cancel_right₀ _ hnorm_pos.ne']
  exact ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, by linarith⟩

/-- **Case-2 Refutation of the printed finite-`d` radial Rayleigh bound**: for every `d ≥ 0` and
every `λ : ℝ`, the printed radial Rayleigh quotient `paperNcRayleigh d lam` is unbounded below on
`C^∞` compactly supported radial profiles in `(0, ∞)`. -/
theorem not_bddBelow_paperNcRayleigh {d : ℝ} (hd : 0 ≤ d) (lam : ℝ) :
    ¬ BddBelow { r : ℝ | ∃ (a b : ℝ) (v : ℝ → ℂ), 0 < a ∧ a < b ∧ ContDiff ℝ ∞ v ∧
      HasCompactSupport v ∧ tsupport v ⊆ Icc a b ∧ (∃ q, v q ≠ 0) ∧
      r = paperNcRayleigh d lam v } := by
  rintro ⟨M, hM⟩
  obtain ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, hlt⟩ :=
    exists_smooth_radial_paperNcRayleigh_lt hd lam M
  linarith [hM ⟨a, b, v, ha, hab, hv, hcs, hsupp, hne, rfl⟩]

end Papers.arxiv_2107_09342

end

end
