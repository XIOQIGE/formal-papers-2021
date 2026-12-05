module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjun Deng, Yan Jiang, Hongyu Liu, Kai
   Zhang, "On new surface-localized transmission eigenmodes", arXiv:2103.08415v1,
   https://arxiv.org/abs/2103.08415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ExtendedChebyshev.BesselDerivZero
public import Papers.arxiv_2103_08415.Defs

import PaperLib.Analysis.Fourier.RadialBessel
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bessel Zero Asymptotics and Transmission Wavenumber Estimates

This module formalizes variable-frequency Sturm–Picone oscillation bounds for real-order Bessel
functions `J_ν`, the order asymptotics `j_{ν, s} / ν → 1` and `j'_{ν, 1} / ν → 1`, and Lemmas
2.1, 2.2, and 2.3 (Equations (2.9), (2.12)–(2.14), and their three-dimensional half-integer-order
counterparts in Section 2.2) from Youjun Deng, Yan Jiang, Hongyu Liu, and Kai Zhang, *On new
surface-localized transmission eigenmodes* (`arXiv:2103.08415v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter PaperLib.Real Real Set Topology

namespace Papers.arxiv_2103_08415

/-! ### Variable-frequency Sturm–Picone zero bounds and order asymptotics -/

private def varSturmWronskian (ν a ω y : ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) * besselJ ν t) y * sin (ω * (y - a)) -
    (y ^ ((1 : ℝ) / 2) * besselJ ν y) * (ω * cos (ω * (y - a)))

private lemma hasDerivAt_varSturmWronskian (ν a ω : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (varSturmWronskian ν a ω)
      (((ν ^ 2 - 1 / 4) / r ^ 2 + ω ^ 2 - 1) * (r ^ ((1 : ℝ) / 2) * besselJ ν r) *
        sin (ω * (r - a))) r := by
  have hu := Real.hasDerivAt_rpow_half_mul_besselJ ν hr
  have hu' := hu.congr_deriv hu.deriv.symm
  have hdu := Real.hasDerivAt_deriv_rpow_half_mul_besselJ ν hr
  have hlin : HasDerivAt (fun y : ℝ ↦ ω * (y - a)) ω r := by
    simpa using ((hasDerivAt_id' r).sub_const a).const_mul ω
  have hsin : HasDerivAt (fun y : ℝ ↦ sin (ω * (y - a))) (ω * cos (ω * (r - a))) r :=
    hlin.sin.congr_deriv (mul_comm _ _)
  have hcos : HasDerivAt (fun y : ℝ ↦ ω * cos (ω * (y - a))) (-(ω ^ 2) * sin (ω * (r - a))) r :=
    (hlin.cos.const_mul ω).congr_deriv (by ring)
  exact ((hdu.mul hsin).sub (hu'.mul hcos)).congr_deriv (by ring)

/-- **Variable-frequency open-interval Sturm–Picone oscillation**: for `ν ≥ 1/2`, frequency
`ω ∈ (0, 1)`, and `a ≥ ν / √(1 - ω²)`, `J_ν` has a zero in `(a, a + π / ω)`. -/
theorem exists_besselJ_zero_mem_Ioo_of_freq {ν a ω : ℝ} (hν : 1 / 2 ≤ ν)
    (hω : ω ∈ Ioo (0 : ℝ) 1) (ha : ν / Real.sqrt (1 - ω ^ 2) ≤ a) :
    ∃ r ∈ Ioo a (a + π / ω), besselJ ν r = 0 := by
  have h1m : 0 < 1 - ω ^ 2 := by nlinarith [hω.1, hω.2]
  have hsq : 0 < √(1 - ω ^ 2) := sqrt_pos.mpr h1m
  have ha0 : 0 < a := lt_of_lt_of_le (div_pos (by linarith) hsq) ha
  have hab : a < a + π / ω := by linarith [div_pos pi_pos hω.1]
  by_contra! hne
  let x₀ : ℝ := a + π / (2 * ω)
  have hx₀ : x₀ ∈ Ioo a (a + π / ω) := by
    refine ⟨by dsimp [x₀]; linarith [div_pos pi_pos (mul_pos zero_lt_two hω.1)], ?_⟩
    have : π / (2 * ω) < π / ω := by
      rw [div_lt_div_iff₀ (mul_pos zero_lt_two hω.1) hω.1]; nlinarith [pi_pos, hω.1]
    dsimp [x₀]; linarith
  let σ : ℝ := if 0 < besselJ ν x₀ then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have hx₀_pos : 0 < σ * besselJ ν x₀ := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) (hne x₀ hx₀)]
  have hsub : Icc a (a + π / ω) ⊆ Ioi 0 := fun _ hr ↦ ha0.trans_le hr.1
  have hpos : ∀ r ∈ Icc a (a + π / ω), 0 ≤ σ * besselJ ν r := by
    intro r hr; by_contra! hr_neg
    rcases le_total r x₀ with hrx | hxr
    · have hcont : ContinuousOn (fun x ↦ σ * besselJ ν x) (Icc r x₀) :=
        ((contDiffOn_besselJ ν).continuousOn.mono
          ((Icc_subset_Icc hr.1 hx₀.2.le).trans hsub)).const_mul σ
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hrx hcont ⟨hr_neg.le, hx₀_pos.le⟩
      have hcr : c ≠ r := fun h ↦ hr_neg.ne (h ▸ hc0)
      exact hne c ⟨lt_of_le_of_lt hr.1 (lt_of_le_of_ne hc.1 hcr.symm),
        lt_of_le_of_lt hc.2 hx₀.2⟩ ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
    · have hcont : ContinuousOn (fun x ↦ σ * besselJ ν x) (Icc x₀ r) :=
        ((contDiffOn_besselJ ν).continuousOn.mono
          ((Icc_subset_Icc hx₀.1.le hr.2).trans hsub)).const_mul σ
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hxr hcont ⟨hr_neg.le, hx₀_pos.le⟩
      have hcr : c ≠ r := fun h ↦ hr_neg.ne (h ▸ hc0)
      exact hne c ⟨lt_of_lt_of_le hx₀.1 hc.1,
        lt_of_lt_of_le (lt_of_le_of_ne hc.2 hcr) hr.2⟩ ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
  let g : ℝ → ℝ := fun y ↦ σ * varSturmWronskian ν a ω y
  have hg_deriv : ∀ r ∈ Icc a (a + π / ω),
      HasDerivAt g
        (σ * (((ν ^ 2 - 1 / 4) / r ^ 2 + ω ^ 2 - 1) * (r ^ ((1 : ℝ) / 2) * besselJ ν r) *
          sin (ω * (r - a)))) r :=
    fun r hr ↦ (hasDerivAt_varSturmWronskian ν a ω (hsub hr)).const_mul σ
  have hcoef : ∀ r ∈ Icc a (a + π / ω), (ν ^ 2 - 1 / 4) / r ^ 2 + ω ^ 2 - 1 < 0 := by
    intro r hr
    have hr0 : 0 < r := hsub hr
    have hsq_le : (ν / √(1 - ω ^ 2)) ^ 2 ≤ r ^ 2 :=
      sq_le_sq' (by linarith [div_pos (by linarith : 0 < ν) hsq, hr0]) (ha.trans hr.1)
    rw [div_pow, sq_sqrt h1m.le] at hsq_le
    have hmul : ν ^ 2 ≤ r ^ 2 * (1 - ω ^ 2) := (div_le_iff₀ h1m).mp hsq_le
    rw [show (ν ^ 2 - 1 / 4) / r ^ 2 + ω ^ 2 - 1 =
        (ν ^ 2 - 1 / 4 - r ^ 2 * (1 - ω ^ 2)) / r ^ 2 by field_simp [hr0.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hr0)
  have hanti : AntitoneOn g (Icc a (a + π / ω)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr ↦ (hg_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hrm := Ioo_subset_Icc_self hr
    rw [(hg_deriv r hrm).deriv]
    have hsin : 0 ≤ sin (ω * (r - a)) := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg hω.1.le (sub_nonneg.mpr hr.1.le))
      (calc ω * (r - a) ≤ ω * (π / ω) := mul_le_mul_of_nonneg_left (by linarith [hr.2]) hω.1.le
        _ = π := mul_div_cancel₀ π hω.1.ne')
    have hrew : σ * (((ν ^ 2 - 1 / 4) / r ^ 2 + ω ^ 2 - 1) *
        (r ^ ((1 : ℝ) / 2) * besselJ ν r) * sin (ω * (r - a))) =
        ((ν ^ 2 - 1 / 4) / r ^ 2 + ω ^ 2 - 1) *
          (r ^ ((1 : ℝ) / 2) * (σ * besselJ ν r) * sin (ω * (r - a))) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonpos_of_nonneg (hcoef r hrm).le
      (mul_nonneg (mul_nonneg (rpow_nonneg (hsub hrm).le _) (hpos r hrm)) hsin)
  have hd_neg :
      σ * (((ν ^ 2 - 1 / 4) / x₀ ^ 2 + ω ^ 2 - 1) * (x₀ ^ ((1 : ℝ) / 2) * besselJ ν x₀) *
        sin (ω * (x₀ - a))) < 0 := by
    have hsin1 : sin (ω * (x₀ - a)) = 1 := by
      rw [show ω * (x₀ - a) = π / 2 by dsimp [x₀]; field_simp [hω.1.ne']; ring, sin_pi_div_two]
    have hrew : σ * (((ν ^ 2 - 1 / 4) / x₀ ^ 2 + ω ^ 2 - 1) *
        (x₀ ^ ((1 : ℝ) / 2) * besselJ ν x₀) * sin (ω * (x₀ - a))) =
        ((ν ^ 2 - 1 / 4) / x₀ ^ 2 + ω ^ 2 - 1) *
          (x₀ ^ ((1 : ℝ) / 2) * (σ * besselJ ν x₀)) := by rw [hsin1]; ring
    rw [hrew]
    exact mul_neg_of_neg_of_pos (hcoef x₀ (Ioo_subset_Icc_self hx₀))
      (mul_pos (rpow_pos_of_pos (ha0.trans hx₀.1) _) hx₀_pos)
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g (x₀ + t) - g x₀) < 0 := by
    simpa [smul_eq_mul] using
      (hg_deriv x₀ (Ioo_subset_Icc_self hx₀)).tendsto_slope_zero_right.eventually
        (gt_mem_nhds hd_neg)
  obtain ⟨t, ht_neg, ht_mem⟩ := (hev1.and (Ioo_mem_nhdsGT (sub_pos.mpr hx₀.2))).exists
  have hgx1_lt : g (x₀ + t) < g x₀ := by nlinarith [inv_pos.mpr ht_mem.1]
  have hgb_lt_ga : g (a + π / ω) < g a := by
    have hx1 : x₀ + t ∈ Icc a (a + π / ω) :=
      ⟨by linarith [hx₀.1, ht_mem.1], by linarith [ht_mem.2]⟩
    linarith [hanti hx1 (right_mem_Icc.mpr hab.le) (by linarith [ht_mem.2]),
      hanti (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx₀) hx₀.1.le]
  have hga : g a ≤ 0 := by
    have hrew : g a = -(ω * a ^ ((1 : ℝ) / 2) * (σ * besselJ ν a)) := by
      simp only [g, varSturmWronskian, sub_self, mul_zero, sin_zero, cos_zero]; ring
    rw [hrew]
    linarith [mul_nonneg (mul_nonneg hω.1.le (rpow_nonneg ha0.le ((1 : ℝ) / 2)))
      (hpos a (left_mem_Icc.mpr hab.le))]
  have hgb : 0 ≤ g (a + π / ω) := by
    have hrew : g (a + π / ω) =
        ω * (a + π / ω) ^ ((1 : ℝ) / 2) * (σ * besselJ ν (a + π / ω)) := by
      simp only [g, varSturmWronskian, add_sub_cancel_left]
      rw [mul_div_cancel₀ π hω.1.ne', sin_pi, cos_pi]; ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg hω.1.le (rpow_nonneg (ha0.trans hab).le _))
      (hpos (a + π / ω) (right_mem_Icc.mpr hab.le))
  linarith

/-- **Variable-frequency closed-interval Sturm–Picone oscillation**: for `ν ≥ 1/2`, frequency
`ω ∈ (0, 1)`, and `a ≥ ν / √(1 - ω²)`, `J_ν` has a zero in `[a, a + π / ω]`. -/
theorem exists_besselJ_zero_mem_Icc_of_freq {ν a ω : ℝ} (hν : 1 / 2 ≤ ν)
    (hω : ω ∈ Ioo (0 : ℝ) 1) (ha : ν / Real.sqrt (1 - ω ^ 2) ≤ a) :
    ∃ r ∈ Icc a (a + π / ω), besselJ ν r = 0 :=
  let ⟨r, hr, hr0⟩ := exists_besselJ_zero_mem_Ioo_of_freq hν hω ha
  ⟨r, Ioo_subset_Icc_self hr, hr0⟩

/-- **Variable-frequency upper bound on Bessel zeros**: for `ν ≥ 1/2`, `ω ∈ (0, 1)`, and
`s : ℕ`, `j_{ν, s} ≤ ν / √(1 - ω²) + s * (π / ω)`. -/
theorem besselJOrderZero_le_of_freq {ν ω : ℝ} (hν : 1 / 2 ≤ ν)
    (hω : ω ∈ Ioo (0 : ℝ) 1) (s : ℕ) :
    besselJOrderZero ν s ≤ ν / Real.sqrt (1 - ω ^ 2) + (s : ℝ) * (π / ω) := by
  have hpiω : 0 < π / ω := div_pos pi_pos hω.1
  induction s with
  | zero =>
    rw [besselJOrderZero_zero, Nat.cast_zero, zero_mul, add_zero]
    exact div_nonneg (by linarith) (sqrt_nonneg _)
  | succ s ih =>
    let a : ℝ := max (ν / Real.sqrt (1 - ω ^ 2)) (besselJOrderZero ν s)
    obtain ⟨r, hr, hr0⟩ := exists_besselJ_zero_mem_Ioo_of_freq hν hω (le_max_left _ _)
    have hle_r : besselJOrderZero ν (s + 1) ≤ r := by
      rw [besselJOrderZero_succ]
      exact csInf_le ⟨besselJOrderZero ν s, fun _ hx ↦ hx.1.le⟩
        ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr0⟩
    have ha_le : a ≤ ν / Real.sqrt (1 - ω ^ 2) + (s : ℝ) * (π / ω) :=
      max_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg s) hpiω.le)) ih
    calc besselJOrderZero ν (s + 1) ≤ r := hle_r
      _ ≤ a + π / ω := hr.2.le
      _ ≤ ν / Real.sqrt (1 - ω ^ 2) + (s : ℝ) * (π / ω) + π / ω := by linarith
      _ = ν / Real.sqrt (1 - ω ^ 2) + ((s + 1 : ℕ) : ℝ) * (π / ω) := by push_cast; ring

/-- Ordering `ν < j'_{ν, 1} < j_{ν, s}` for every `ν > 0` and `s ≥ 1`. -/
theorem lt_besselJDerivOrderZero_one_and_lt_besselJOrderZero {ν : ℝ} (hν : 0 < ν)
    {s : ℕ} (hs : 1 ≤ s) :
    ν < besselJDerivOrderZero ν 1 ∧ besselJDerivOrderZero ν 1 < besselJOrderZero ν s :=
  ⟨lt_besselJDerivOrderZero_one hν,
    (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν).trans_le
      ((Real.strictMono_besselJOrderZero (by linarith)).monotone hs)⟩

/-- **Order asymptotic for Bessel zeros**: for fixed `s ≥ 1`, `j_{ν, s} / ν → 1` as `ν → ∞`. -/
theorem tendsto_besselJOrderZero_div_atTop {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun ν : ℝ ↦ besselJOrderZero ν s / ν) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hlt := lt_besselJDerivOrderZero_one_and_lt_besselJOrderZero hν hs
    exact ha.trans ((one_lt_div hν).mpr (hlt.1.trans hlt.2))
  · let c : ℝ := (1 + b) / 2
    have hc1 : 1 < c := by dsimp [c]; linarith
    have hc0 : 0 < c := by linarith
    have h1m : 0 < 1 - 1 / c ^ 2 := by rw [sub_pos, div_lt_one (sq_pos_of_pos hc0)]; nlinarith
    let ω : ℝ := √(1 - 1 / c ^ 2)
    have hω : ω ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨sqrt_pos.mpr h1m, ?_⟩
      rw [← sqrt_one]
      exact sqrt_lt_sqrt h1m.le (by linarith [div_pos zero_lt_one (sq_pos_of_pos hc0)])
    have hsq_eq : √(1 - ω ^ 2) = 1 / c := by
      rw [sq_sqrt h1m.le, sub_sub_cancel, one_div, sqrt_inv, sqrt_sq hc0.le, one_div]
    have hlim : Tendsto (fun ν : ℝ ↦ c + (s : ℝ) * (π / ω) / ν) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun ν : ℝ ↦ ν) atTop atTop))
    filter_upwards [eventually_ge_atTop (1 / 2 : ℝ),
        hlim.eventually (gt_mem_nhds (by dsimp [c]; linarith : c < b))] with ν hν hlt
    have hν0 : 0 < ν := by linarith
    have hdiv := div_le_div_of_nonneg_right (besselJOrderZero_le_of_freq hν hω s) hν0.le
    rw [add_div, hsq_eq, div_div, mul_comm (1 / c) ν, ← div_div,
      div_self hν0.ne', one_div_one_div] at hdiv
    exact hdiv.trans_lt hlt

/-- **Order asymptotic for the first positive zero of `J'_ν`**: `j'_{ν, 1} / ν → 1` as
`ν → ∞`. -/
theorem tendsto_besselJDerivOrderZero_one_div_atTop :
    Tendsto (fun ν : ℝ ↦ besselJDerivOrderZero ν 1 / ν) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_besselJOrderZero_div_atTop le_rfl) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact ((one_lt_div hν).mpr (lt_besselJDerivOrderZero_one hν)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact div_le_div_of_nonneg_right
      (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν).le hν.le

/-! ### Lemma 2.1 (`lem:1`, Equation (2.9)) -/

/-- Continuous-order form of Lemma 2.1: for `n > 1` and `s₀ : ℕ`, eventually `j_{ν, s₀} / n ≤ ν`
as `ν → ∞`. -/
theorem eventually_besselJOrderZero_div_le {n : ℝ} (hn : 1 < n) (s₀ : ℕ) :
    ∀ᶠ ν : ℝ in atTop, besselJOrderZero ν s₀ / n ≤ ν := by
  rcases Nat.eq_zero_or_pos s₀ with rfl | hs₀
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ν hν
    simpa [besselJOrderZero_zero] using hν
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_besselJOrderZero_div_atTop hs₀).eventually (gt_mem_nhds hn)] with ν hν hlt
    exact (div_le_iff₀ (by linarith)).mpr (by linarith [(div_lt_iff₀ hν).mp hlt])

/-- **Lemma 2.1 (`lem:1`, Equation (2.9))**: for `n > 1` and `s₀ : ℕ`, there exists `m₀ : ℕ`
such that `j_{m, s₀} / n ≤ m` for all `m > m₀`. -/
theorem lemma_2_1 {n : ℝ} (hn : 1 < n) (s₀ : ℕ) :
    ∃ m₀ : ℕ, ∀ m > m₀, besselJNatZero m s₀ / n ≤ (m : ℝ) := by
  rcases eventually_atTop.mp
      (tendsto_natCast_atTop_atTop.eventually (eventually_besselJOrderZero_div_le hn s₀)) with
    ⟨m₀, hm₀⟩
  exact ⟨m₀, fun m hm ↦ by simpa [besselJOrderZero_natCast] using hm₀ m hm.le⟩

/-- **Three-dimensional Lemma 2.1 (Section 2.2)**: for `n > 1` and `s₀ : ℕ`, there exists
`m₀ : ℕ` such that `j_{m + 1/2, s₀} / n ≤ m + 1/2` for all `m > m₀`. -/
theorem lemma_2_1_threeD {n : ℝ} (hn : 1 < n) (s₀ : ℕ) :
    ∃ m₀ : ℕ, ∀ m > m₀, besselJOrderZero ((m : ℝ) + 1 / 2) s₀ / n ≤ (m : ℝ) + 1 / 2 := by
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rcases eventually_atTop.mp (htend.eventually (eventually_besselJOrderZero_div_le hn s₀)) with
    ⟨m₀, hm₀⟩
  exact ⟨m₀, fun m hm ↦ hm₀ m hm.le⟩

/-! ### Sign alternation and Lemma 2.2 (`lem:2`, Equation (2.12)) -/

/-- At any positive zero `r` of `J_ν`, `J_{ν - 1}(r) = J'_ν(r)`. -/
theorem besselJ_sub_one_eq_deriv_of_eq_zero {ν r : ℝ} (hr : 0 < r) (hz : besselJ ν r = 0) :
    besselJ (ν - 1) r = deriv (besselJ ν) r := by
  have hrec := Real.two_mul_self_mul_besselJ ν r
  rw [hz, mul_zero] at hrec
  have hsum : besselJ (ν - 1) r + besselJ (ν + 1) r = 0 :=
    (mul_eq_zero.mp (by linarith : r * (besselJ (ν - 1) r + besselJ (ν + 1) r) = 0)).resolve_left
      hr.ne'
  rw [Real.deriv_besselJ_eq_sub_div ν hr]
  linarith

/-- Sign alternation of `J_{ν - 1}` at consecutive positive zeros of `J_ν`: for `ν > -1` and
`s ≥ 1`, `J_{ν - 1}(j_{ν, s}) * J_{ν - 1}(j_{ν, s + 1}) < 0`. -/
theorem besselJ_sub_one_mul_succ_zero_neg {ν : ℝ} (hν : -1 < ν) {s : ℕ} (hs : 1 ≤ s) :
    besselJ (ν - 1) (besselJOrderZero ν s) * besselJ (ν - 1) (besselJOrderZero ν (s + 1)) < 0 := by
  set r₁ : ℝ := besselJOrderZero ν s
  set r₂ : ℝ := besselJOrderZero ν (s + 1)
  have hr₁ : 0 < r₁ := Real.besselJOrderZero_pos hν hs
  have hr₁₂ : r₁ < r₂ := Real.strictMono_besselJOrderZero hν (Nat.lt_succ_self s)
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hz₁ : besselJ ν r₁ = 0 := Real.besselJ_besselJOrderZero hν hs
  have hz₂ : besselJ ν r₂ = 0 := Real.besselJ_besselJOrderZero hν (Nat.succ_le_succ (Nat.zero_le s))
  rw [besselJ_sub_one_eq_deriv_of_eq_zero hr₁ hz₁, besselJ_sub_one_eq_deriv_of_eq_zero hr₂ hz₂]
  set d₁ : ℝ := deriv (besselJ ν) r₁
  set d₂ : ℝ := deriv (besselJ ν) r₂
  have hno : ∀ x ∈ Ioo r₁ r₂, besselJ ν x ≠ 0 := fun x hx hzx ↦ by
    have hle : r₂ ≤ x := by
      rw [show r₂ = sInf {r : ℝ | r₁ < r ∧ besselJ ν r = 0} from Real.besselJOrderZero_succ ν s]
      exact csInf_le ⟨r₁, fun _ h ↦ h.1.le⟩ ⟨hx.1, hzx⟩
    linarith [hx.2]
  have hdiff₁ : HasDerivAt (besselJ ν) d₁ r₁ :=
    (((contDiffOn_besselJ ν).differentiableOn (by simp) r₁ hr₁).differentiableAt
      (Ioi_mem_nhds hr₁)).hasDerivAt
  have hdiff₂ : HasDerivAt (besselJ ν) d₂ r₂ :=
    (((contDiffOn_besselJ ν).differentiableOn (by simp) r₂ hr₂).differentiableAt
      (Ioi_mem_nhds hr₂)).hasDerivAt
  have hev₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < d₁ * (t⁻¹ * (besselJ ν (r₁ + t) - besselJ ν r₁)) := by
    simpa [smul_eq_mul] using (hdiff₁.tendsto_slope_zero_right.const_mul d₁).eventually
      (lt_mem_nhds (mul_self_pos.mpr (Real.deriv_besselJ_besselJOrderZero_ne_zero hν hs)))
  obtain ⟨t₁, ht₁_pos, ht₁_mem⟩ := (hev₁.and (Ioo_mem_nhdsGT (sub_pos.mpr hr₁₂))).exists
  have hx₁ : r₁ + t₁ ∈ Ioo r₁ r₂ := ⟨by linarith [ht₁_mem.1], by linarith [ht₁_mem.2]⟩
  have hprod₁ : 0 < d₁ * besselJ ν (r₁ + t₁) := by
    rw [hz₁, sub_zero] at ht₁_pos
    nlinarith [inv_pos.mpr ht₁_mem.1]
  have hev₂ : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < d₂ * (t⁻¹ * (besselJ ν (r₂ + t) - besselJ ν r₂)) := by
    simpa [smul_eq_mul] using (hdiff₂.tendsto_slope_zero_left.const_mul d₂).eventually
      (lt_mem_nhds (mul_self_pos.mpr
        (Real.deriv_besselJ_besselJOrderZero_ne_zero hν (Nat.succ_le_succ (Nat.zero_le s)))))
  obtain ⟨t₂, ht₂_pos, ht₂_mem⟩ := (hev₂.and (Ioo_mem_nhdsLT (sub_neg.mpr hr₁₂))).exists
  have hx₂ : r₂ + t₂ ∈ Ioo r₁ r₂ := ⟨by linarith [ht₂_mem.1], by linarith [ht₂_mem.2]⟩
  have hprod₂ : d₂ * besselJ ν (r₂ + t₂) < 0 := by
    rw [hz₂, sub_zero] at ht₂_pos
    nlinarith [inv_lt_zero.mpr ht₂_mem.2]
  have hsame : 0 < besselJ ν (r₁ + t₁) * besselJ ν (r₂ + t₂) := by
    by_contra! hle
    have hlt := lt_of_le_of_ne hle (mul_ne_zero (hno _ hx₁) (hno _ hx₂))
    rcases le_total (r₁ + t₁) (r₂ + t₂) with h12 | h21
    · have hsub : Icc (r₁ + t₁) (r₂ + t₂) ⊆ Ioo r₁ r₂ :=
        fun _ hx ↦ ⟨lt_of_lt_of_le hx₁.1 hx.1, lt_of_le_of_lt hx.2 hx₂.2⟩
      have hcont : ContinuousOn (besselJ ν) (Icc (r₁ + t₁) (r₂ + t₂)) :=
        (contDiffOn_besselJ ν).continuousOn.mono fun _ hx ↦ hr₁.trans (hsub hx).1
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' h12 hcont ⟨h2.le, h1.le⟩
        exact hno c (hsub hc) hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc h12 hcont ⟨h1.le, h2.le⟩
        exact hno c (hsub hc) hc0
    · have hsub : Icc (r₂ + t₂) (r₁ + t₁) ⊆ Ioo r₁ r₂ :=
        fun _ hx ↦ ⟨lt_of_lt_of_le hx₂.1 hx.1, lt_of_le_of_lt hx.2 hx₁.2⟩
      have hcont : ContinuousOn (besselJ ν) (Icc (r₂ + t₂) (r₁ + t₁)) :=
        (contDiffOn_besselJ ν).continuousOn.mono fun _ hx ↦ hr₁.trans (hsub hx).1
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc h21 hcont ⟨h2.le, h1.le⟩
        exact hno c (hsub hc) hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' h21 hcont ⟨h1.le, h2.le⟩
        exact hno c (hsub hc) hc0
  have : (d₁ * d₂) * (besselJ ν (r₁ + t₁) * besselJ ν (r₂ + t₂)) < 0 := by
    linarith [mul_neg_of_pos_of_neg hprod₁ hprod₂]
  nlinarith

/-- **Endpoint sign-change inequality (Equation (2.12))**: for `ν > 0`, `n > 1`, `s₀ ≥ 1`, and
`j_{ν, s₀ + 1} / n ≤ ν`, `transCharFun ν n` takes opposite strict signs at `j_{ν, s₀} / n` and
`j_{ν, s₀ + 1} / n`. -/
theorem transCharFun_mul_endpoint_neg {ν n : ℝ} (hν : 0 < ν) (hn : 1 < n)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hbound : besselJOrderZero ν (s₀ + 1) / n ≤ ν) :
    transCharFun ν n (besselJOrderZero ν s₀ / n) *
      transCharFun ν n (besselJOrderZero ν (s₀ + 1) / n) < 0 := by
  have hν' : -1 < ν := by linarith
  have hn0 : 0 < n := by linarith
  set k₁ : ℝ := besselJOrderZero ν s₀ / n
  set k₂ : ℝ := besselJOrderZero ν (s₀ + 1) / n
  have hk₁0 : 0 < k₁ := div_pos (Real.besselJOrderZero_pos hν' hs₀) hn0
  have hk₁₂ : k₁ < k₂ :=
    div_lt_div_of_pos_right (Real.strictMono_besselJOrderZero hν' (Nat.lt_succ_self s₀)) hn0
  have hν_lt : ν < besselJOrderZero ν 1 :=
    (lt_besselJDerivOrderZero_one hν).trans
      (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν)
  have hJ₁ : 0 < besselJ ν k₁ :=
    Real.besselJ_pos_of_pos_of_lt_first_zero hν' hk₁0 ((hk₁₂.trans_le hbound).trans hν_lt)
  have hJ₂ : 0 < besselJ ν k₂ :=
    Real.besselJ_pos_of_pos_of_lt_first_zero hν' (hk₁0.trans hk₁₂) (hbound.trans_lt hν_lt)
  have hf₁ : transCharFun ν n k₁ = -n * besselJ ν k₁ * besselJ (ν - 1) (besselJOrderZero ν s₀) := by
    rw [transCharFun_apply, show k₁ * n = besselJOrderZero ν s₀ from div_mul_cancel₀ _ hn0.ne',
      Real.besselJ_besselJOrderZero hν' hs₀]; ring
  have hf₂ : transCharFun ν n k₂ =
      -n * besselJ ν k₂ * besselJ (ν - 1) (besselJOrderZero ν (s₀ + 1)) := by
    rw [transCharFun_apply,
      show k₂ * n = besselJOrderZero ν (s₀ + 1) from div_mul_cancel₀ _ hn0.ne',
      Real.besselJ_besselJOrderZero hν' (Nat.succ_le_succ (Nat.zero_le s₀))]; ring
  rw [show transCharFun ν n k₁ * transCharFun ν n k₂ =
      (n ^ 2 * besselJ ν k₁ * besselJ ν k₂) *
        (besselJ (ν - 1) (besselJOrderZero ν s₀) *
          besselJ (ν - 1) (besselJOrderZero ν (s₀ + 1))) by rw [hf₁, hf₂]; ring]
  exact mul_neg_of_pos_of_neg (by positivity) (besselJ_sub_one_mul_succ_zero_neg hν' hs₀)

/-- Existence of a zero of `transCharFun ν n` in `(j_{ν, s₀} / n, j_{ν, s₀ + 1} / n)` under
`j_{ν, s₀ + 1} / n ≤ ν`. -/
theorem exists_transCharFun_zero_mem_Ioo {ν n : ℝ} (hν : 0 < ν) (hn : 1 < n)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hbound : besselJOrderZero ν (s₀ + 1) / n ≤ ν) :
    ∃ k ∈ Ioo (besselJOrderZero ν s₀ / n) (besselJOrderZero ν (s₀ + 1) / n),
      transCharFun ν n k = 0 := by
  have hn0 : 0 < n := by linarith
  have hν' : -1 < ν := by linarith
  have hk₁0 : 0 < besselJOrderZero ν s₀ / n := div_pos (Real.besselJOrderZero_pos hν' hs₀) hn0
  have hk₁₂ : besselJOrderZero ν s₀ / n < besselJOrderZero ν (s₀ + 1) / n :=
    div_lt_div_of_pos_right (Real.strictMono_besselJOrderZero hν' (Nat.lt_succ_self s₀)) hn0
  have hcont : ContinuousOn (transCharFun ν n)
      (Icc (besselJOrderZero ν s₀ / n) (besselJOrderZero ν (s₀ + 1) / n)) :=
    (continuousOn_transCharFun ν n hn0).mono fun _ hx ↦ hk₁0.trans_le hx.1
  rcases mul_neg_iff.mp (transCharFun_mul_endpoint_neg hν hn hs₀ hbound) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Ioo' hk₁₂.le hcont ⟨h2, h1⟩
  · exact intermediate_value_Ioo hk₁₂.le hcont ⟨h1, h2⟩

/-- **Lemma 2.2 (`lem:2`, 2D)**: for `n > 1` and `s₀ ≥ 1`, there exists `m₀ : ℕ` such that for
all `m > m₀`, `transCharFun2D m n` has a root in `(j_{m, s₀} / n, j_{m, s₀ + 1} / n)`. -/
theorem lemma_2_2 {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ m₀ : ℕ, ∀ m > m₀,
      ∃ k ∈ Ioo (besselJNatZero m s₀ / n) (besselJNatZero m (s₀ + 1) / n),
        transCharFun2D m n k = 0 := by
  obtain ⟨m₀, hm₀⟩ := lemma_2_1 hn (s₀ + 1)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hbound : besselJOrderZero (m : ℝ) (s₀ + 1) / n ≤ (m : ℝ) := by
    simpa [besselJOrderZero_natCast] using hm₀ m hm
  simpa [besselJOrderZero_natCast, transCharFun2D_apply] using
    exists_transCharFun_zero_mem_Ioo hm_pos hn hs₀ hbound

/-- **Lemma 2.2 (3D, Section 2.2)**: for `n > 1` and `s₀ ≥ 1`, there exists `m₀ : ℕ` such that
for all `m > m₀`, `transCharFun3D m n` has a root in
`(j_{m + 1/2, s₀} / n, j_{m + 1/2, s₀ + 1} / n)`. -/
theorem lemma_2_2_threeD {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ m₀ : ℕ, ∀ m > m₀,
      ∃ k ∈ Ioo (besselJOrderZero ((m : ℝ) + 1 / 2) s₀ / n)
          (besselJOrderZero ((m : ℝ) + 1 / 2) (s₀ + 1) / n),
        transCharFun3D m n k = 0 := by
  obtain ⟨m₀, hm₀⟩ := lemma_2_1_threeD hn (s₀ + 1)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  simpa [transCharFun3D_apply] using
    exists_transCharFun_zero_mem_Ioo (by positivity) hn hs₀ (hm₀ m hm)

/-! ### Selected transmission wavenumber sequence `k_{l_m}` and Lemma 2.3 (`lem:3`) -/

/-- Canonical root selector for `transCharFun ν n` in `(j_{ν, s₀} / n, j_{ν, s₀ + 1} / n)`. -/
def selectedTransWavenumber (ν n : ℝ) (s₀ : ℕ) : ℝ :=
  Classical.epsilon fun k : ℝ ↦
    k ∈ Ioo (besselJOrderZero ν s₀ / n) (besselJOrderZero ν (s₀ + 1) / n) ∧
      transCharFun ν n k = 0

/-- Unfolding lemma for `selectedTransWavenumber`. -/
lemma selectedTransWavenumber_def (ν n : ℝ) (s₀ : ℕ) :
    selectedTransWavenumber ν n s₀ =
      Classical.epsilon fun k : ℝ ↦
        k ∈ Ioo (besselJOrderZero ν s₀ / n) (besselJOrderZero ν (s₀ + 1) / n) ∧
          transCharFun ν n k = 0 := by rfl

/-- Selected 2D transmission wavenumber sequence `k_{l_m}` (Equation (2.13)). -/
def transWavenumber2D (n : ℝ) (s₀ m : ℕ) : ℝ :=
  selectedTransWavenumber (m : ℝ) n s₀

/-- Unfolding lemma for `transWavenumber2D`. -/
@[simp]
theorem transWavenumber2D_apply (n : ℝ) (s₀ m : ℕ) :
    transWavenumber2D n s₀ m = selectedTransWavenumber (m : ℝ) n s₀ := by rfl

/-- Selected 3D transmission wavenumber sequence `k_{l_m}` (Section 2.2). -/
def transWavenumber3D (n : ℝ) (s₀ m : ℕ) : ℝ :=
  selectedTransWavenumber ((m : ℝ) + 1 / 2) n s₀

/-- Unfolding lemma for `transWavenumber3D`. -/
@[simp]
theorem transWavenumber3D_apply (n : ℝ) (s₀ m : ℕ) :
    transWavenumber3D n s₀ m = selectedTransWavenumber ((m : ℝ) + 1 / 2) n s₀ := by rfl

/-- Specification of `selectedTransWavenumber` under `j_{ν, s₀ + 1} / n ≤ ν`. -/
theorem selectedTransWavenumber_mem_Ioo_and_eq_zero {ν n : ℝ} (hν : 0 < ν) (hn : 1 < n)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hbound : besselJOrderZero ν (s₀ + 1) / n ≤ ν) :
    selectedTransWavenumber ν n s₀ ∈
        Ioo (besselJOrderZero ν s₀ / n) (besselJOrderZero ν (s₀ + 1) / n) ∧
      transCharFun ν n (selectedTransWavenumber ν n s₀) = 0 :=
  Classical.epsilon_spec (exists_transCharFun_zero_mem_Ioo hν hn hs₀ hbound)

/-- Order asymptotic `selectedTransWavenumber ν n s₀ / ν → 1 / n` as `ν → ∞`. -/
theorem tendsto_selectedTransWavenumber_div_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun ν : ℝ ↦ selectedTransWavenumber ν n s₀ / ν) atTop (𝓝 (1 / n)) := by
  have hl : Tendsto (fun ν : ℝ ↦ besselJOrderZero ν s₀ / n / ν) atTop (𝓝 (1 / n)) :=
    ((tendsto_besselJOrderZero_div_atTop hs₀).div_const n).congr fun _ ↦ by ring
  have hu : Tendsto (fun ν : ℝ ↦ besselJOrderZero ν (s₀ + 1) / n / ν) atTop (𝓝 (1 / n)) :=
    ((tendsto_besselJOrderZero_div_atTop
      (Nat.succ_le_succ (Nat.zero_le s₀))).div_const n).congr fun _ ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_besselJOrderZero_div_le hn (s₀ + 1)] with ν hν hbound
    exact div_le_div_of_nonneg_right
      (selectedTransWavenumber_mem_Ioo_and_eq_zero hν hn hs₀ hbound).1.1.le hν.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
        eventually_besselJOrderZero_div_le hn (s₀ + 1)] with ν hν hbound
    exact div_le_div_of_nonneg_right
      (selectedTransWavenumber_mem_Ioo_and_eq_zero hν hn hs₀ hbound).1.2.le hν.le

/-- Order asymptotic `n * selectedTransWavenumber ν n s₀ / ν → 1` as `ν → ∞`. -/
theorem tendsto_mul_selectedTransWavenumber_div_atTop {n : ℝ} (hn : 1 < n)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun ν : ℝ ↦ n * selectedTransWavenumber ν n s₀ / ν) atTop (𝓝 1) := by
  have h := (tendsto_selectedTransWavenumber_div_atTop hn hs₀).const_mul n
  rw [mul_one_div_cancel (by linarith)] at h
  exact h.congr fun _ ↦ by ring

/-- Ratio asymptotic `j'_{ν, 1} / (n * selectedTransWavenumber ν n s₀) → 1` as `ν → ∞`. -/
theorem tendsto_besselJDerivOrderZero_one_div_mul_selectedTransWavenumber_atTop
    {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun ν : ℝ ↦ besselJDerivOrderZero ν 1 / (n * selectedTransWavenumber ν n s₀))
      atTop (𝓝 1) := by
  have h := tendsto_besselJDerivOrderZero_one_div_atTop.div
    (tendsto_mul_selectedTransWavenumber_div_atTop hn hs₀) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  dsimp only [Pi.div_apply]
  field_simp [hν.ne']

/-- Divergence `selectedTransWavenumber ν n s₀ → ∞` as `ν → ∞`. -/
theorem tendsto_selectedTransWavenumber_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun ν : ℝ ↦ selectedTransWavenumber ν n s₀) atTop atTop := by
  have h := (tendsto_selectedTransWavenumber_div_atTop hn hs₀).pos_mul_atTop
    (div_pos zero_lt_one (by linarith)) tendsto_id
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  exact div_mul_cancel₀ _ hν.ne'

/-- Eventual enclosure and characteristic-equation satisfaction for `transWavenumber2D`. -/
theorem eventually_transWavenumber2D_mem_Ioo_and_eq_zero {n : ℝ} (hn : 1 < n)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∀ᶠ m : ℕ in atTop,
      transWavenumber2D n s₀ m ∈ Ioo (besselJNatZero m s₀ / n) (besselJNatZero m (s₀ + 1) / n) ∧
        transCharFun2D m n (transWavenumber2D n s₀ m) = 0 := by
  filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually
        (eventually_besselJOrderZero_div_le hn (s₀ + 1))] with m hm hbound
  simpa [besselJOrderZero_natCast, transWavenumber2D_apply, transCharFun2D_apply] using
    selectedTransWavenumber_mem_Ioo_and_eq_zero (Nat.cast_pos.mpr hm) hn hs₀ hbound

/-- Order asymptotic `transWavenumber2D n s₀ m / m → 1 / n` as `m → ∞`. -/
theorem tendsto_transWavenumber2D_div_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ transWavenumber2D n s₀ m / (m : ℝ)) atTop (𝓝 (1 / n)) :=
  (tendsto_selectedTransWavenumber_div_atTop hn hs₀).comp tendsto_natCast_atTop_atTop

/-- Order asymptotic `n * transWavenumber2D n s₀ m / m → 1` as `m → ∞`. -/
theorem tendsto_mul_transWavenumber2D_div_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ n * transWavenumber2D n s₀ m / (m : ℝ)) atTop (𝓝 1) :=
  (tendsto_mul_selectedTransWavenumber_div_atTop hn hs₀).comp tendsto_natCast_atTop_atTop

/-- Ratio asymptotic `j'_{m, 1} / (n * transWavenumber2D n s₀ m) → 1` as `m → ∞`. -/
theorem tendsto_besselJDerivOrderZero_one_div_mul_transWavenumber2D_atTop
    {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ besselJDerivOrderZero (m : ℝ) 1 / (n * transWavenumber2D n s₀ m))
      atTop (𝓝 1) :=
  (tendsto_besselJDerivOrderZero_one_div_mul_selectedTransWavenumber_atTop hn hs₀).comp
    tendsto_natCast_atTop_atTop

/-- Divergence `transWavenumber2D n s₀ m → ∞` as `m → ∞`. -/
theorem tendsto_transWavenumber2D_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ transWavenumber2D n s₀ m) atTop atTop :=
  (tendsto_selectedTransWavenumber_atTop hn hs₀).comp tendsto_natCast_atTop_atTop

/-- Eventual enclosure and characteristic-equation satisfaction for `transWavenumber3D`. -/
theorem eventually_transWavenumber3D_mem_Ioo_and_eq_zero {n : ℝ} (hn : 1 < n)
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∀ᶠ m : ℕ in atTop,
      transWavenumber3D n s₀ m ∈
          Ioo (besselJOrderZero ((m : ℝ) + 1 / 2) s₀ / n)
            (besselJOrderZero ((m : ℝ) + 1 / 2) (s₀ + 1) / n) ∧
        transCharFun3D m n (transWavenumber3D n s₀ m) = 0 := by
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [htend.eventually (eventually_besselJOrderZero_div_le hn (s₀ + 1))] with m hbound
  simpa [transWavenumber3D_apply, transCharFun3D_apply] using
    selectedTransWavenumber_mem_Ioo_and_eq_zero (by positivity) hn hs₀ hbound

/-- Order asymptotic `transWavenumber3D n s₀ m / (m + 1/2) → 1 / n` as `m → ∞`. -/
theorem tendsto_transWavenumber3D_div_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ transWavenumber3D n s₀ m / ((m : ℝ) + 1 / 2)) atTop (𝓝 (1 / n)) :=
  (tendsto_selectedTransWavenumber_div_atTop hn hs₀).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Order asymptotic `n * transWavenumber3D n s₀ m / (m + 1/2) → 1` as `m → ∞`. -/
theorem tendsto_mul_transWavenumber3D_div_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ n * transWavenumber3D n s₀ m / ((m : ℝ) + 1 / 2)) atTop (𝓝 1) :=
  (tendsto_mul_selectedTransWavenumber_div_atTop hn hs₀).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Ratio asymptotic `j'_{m + 1/2, 1} / (n * transWavenumber3D n s₀ m) → 1` as `m → ∞`. -/
theorem tendsto_besselJDerivOrderZero_one_div_mul_transWavenumber3D_atTop
    {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto
      (fun m : ℕ ↦ besselJDerivOrderZero ((m : ℝ) + 1 / 2) 1 / (n * transWavenumber3D n s₀ m))
      atTop (𝓝 1) :=
  (tendsto_besselJDerivOrderZero_one_div_mul_selectedTransWavenumber_atTop hn hs₀).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Divergence `transWavenumber3D n s₀ m → ∞` as `m → ∞`. -/
theorem tendsto_transWavenumber3D_atTop {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    Tendsto (fun m : ℕ ↦ transWavenumber3D n s₀ m) atTop atTop :=
  (tendsto_selectedTransWavenumber_atTop hn hs₀).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### Logarithmic derivative estimate and Lemma 2.3 (`lem:3`, Equation (2.14)) -/

/-- Logarithmic derivative upper bound `J'_ν(x) / J_ν(x) < ν / x` for `ν > 0` and
`0 < x < j_{ν, 1}`. -/
theorem deriv_besselJ_div_besselJ_lt {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ν 1) :
    deriv (besselJ ν) x / besselJ ν x < ν / x := by
  have hJ : 0 < besselJ ν x := Real.besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx0 hx1
  have hJ1 : 0 < besselJ (ν + 1) x := Real.besselJ_pos_of_pos_of_lt_first_zero (by linarith) hx0
    (hx1.trans (Real.besselJOrderZero_lt_add_one_lt_succ (by linarith) le_rfl).1)
  rw [Real.deriv_besselJ ν hx0, sub_div, mul_div_cancel_right₀ _ hJ.ne']
  exact sub_lt_self _ (div_pos hJ1 hJ)

/-- Product form `x * (J'_ν(x) / J_ν(x)) < ν` for `ν > 0` and `0 < x < j_{ν, 1}`. -/
theorem mul_deriv_besselJ_div_besselJ_lt {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ν 1) :
    x * (deriv (besselJ ν) x / besselJ ν x) < ν :=
  calc x * (deriv (besselJ ν) x / besselJ ν x)
      < x * (ν / x) := mul_lt_mul_of_pos_left (deriv_besselJ_div_besselJ_lt hν hx0 hx1) hx0
    _ = ν := mul_div_cancel₀ ν hx0.ne'

private lemma deriv_besselJ_div_besselJ_selectedTransWavenumber_lt {ν n : ℝ} (hν : 0 < ν)
    (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hbound : besselJOrderZero ν (s₀ + 1) / n ≤ ν) :
    deriv (besselJ ν) (selectedTransWavenumber ν n s₀) /
      besselJ ν (selectedTransWavenumber ν n s₀) < n := by
  have hn0 : 0 < n := by linarith
  have hspec := (selectedTransWavenumber_mem_Ioo_and_eq_zero hν hn hs₀ hbound).1
  have hlt_ord := lt_besselJDerivOrderZero_one_and_lt_besselJOrderZero hν hs₀
  have hν_lt_j1 : ν < besselJOrderZero ν 1 :=
    (lt_besselJDerivOrderZero_one hν).trans
      (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν)
  have hk_gt : ν / n < selectedTransWavenumber ν n s₀ :=
    (div_lt_div_of_pos_right (hlt_ord.1.trans hlt_ord.2) hn0).trans hspec.1
  calc deriv (besselJ ν) (selectedTransWavenumber ν n s₀) /
        besselJ ν (selectedTransWavenumber ν n s₀)
      < ν / selectedTransWavenumber ν n s₀ :=
        deriv_besselJ_div_besselJ_lt hν ((div_pos hν hn0).trans hk_gt)
          ((hspec.2.trans_le hbound).trans hν_lt_j1)
    _ < ν / (ν / n) := div_lt_div_of_pos_left hν (div_pos hν hn0) hk_gt
    _ = n := by field_simp [hν.ne', hn0.ne']

/-- **Lemma 2.3 (`lem:3`, Equation (2.14))**: for `n > 1` and `s₀ ≥ 1`, there exist `m₀ : ℕ`
and constants `C > 0`, `γ > 0` such that `J'_m(k_{l_m}) / J_m(k_{l_m}) ≤ C * m ^ γ` for all
`m > m₀`. -/
theorem lemma_2_3 {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ (m₀ : ℕ) (C γ : ℝ), 0 < C ∧ 0 < γ ∧
      ∀ m > m₀,
        deriv (besselJ (m : ℝ)) (transWavenumber2D n s₀ m) /
          besselJ (m : ℝ) (transWavenumber2D n s₀ m) ≤ C * (m : ℝ) ^ γ := by
  obtain ⟨m₀, hm₀⟩ := lemma_2_1 hn (s₀ + 1)
  refine ⟨m₀, n, 1, by linarith, zero_lt_one, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm)
  have hbound : besselJOrderZero (m : ℝ) (s₀ + 1) / n ≤ (m : ℝ) := by
    simpa [besselJOrderZero_natCast] using hm₀ m hm
  have hlt := deriv_besselJ_div_besselJ_selectedTransWavenumber_lt (by linarith) hn hs₀ hbound
  rw [transWavenumber2D_apply, rpow_one]
  exact hlt.le.trans (by nlinarith)

/-- **Three-dimensional Lemma 2.3 (Section 2.2)**: for `n > 1` and `s₀ ≥ 1`, there exist
`m₀ : ℕ` and constants `C > 0`, `γ > 0` such that
`J'_{m + 1/2}(k_{l_m}) / J_{m + 1/2}(k_{l_m}) ≤ C * (m + 1/2) ^ γ` for all `m > m₀`. -/
theorem lemma_2_3_threeD {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∃ (m₀ : ℕ) (C γ : ℝ), 0 < C ∧ 0 < γ ∧
      ∀ m > m₀,
        deriv (besselJ ((m : ℝ) + 1 / 2)) (transWavenumber3D n s₀ m) /
          besselJ ((m : ℝ) + 1 / 2) (transWavenumber3D n s₀ m) ≤
          C * ((m : ℝ) + 1 / 2) ^ γ := by
  obtain ⟨m₀, hm₀⟩ := lemma_2_1_threeD hn (s₀ + 1)
  refine ⟨m₀, n, 1, by linarith, zero_lt_one, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm)
    linarith
  have hlt := deriv_besselJ_div_besselJ_selectedTransWavenumber_lt (by linarith) hn hs₀ (hm₀ m hm)
  rw [transWavenumber3D_apply, rpow_one]
  exact hlt.le.trans (by nlinarith)

end Papers.arxiv_2103_08415
