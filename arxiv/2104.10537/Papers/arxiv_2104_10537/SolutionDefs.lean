module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.BoundaryPotential
public import Papers.arxiv_2104_10537.InitialPotential

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Generalized Velocity and Mass Potential

This module defines the generalized velocity profile $u(x, t)$ and the generalized mass potential
$m(x, t)$ for the one-dimensional pressureless gas dynamics initial-boundary value problem
(`arXiv:2104.10537v1`) on $x \ge 0$, $t > 0$ under standard Lean axioms, establishing strict
denominator positivity in all shock/contact regimes, characteristic velocity squeeze bounds,
uniform $L^\infty$ bounds, joint Borel measurability, global spatial monotonicity of $m(\cdot, t)$,
exact one-sided spatial limits, and the spatial $x \to +\infty$ limit.

## Main declarations

- `velocity`: generalized velocity $u(x, t)$ across boundary, interior initial, interior boundary,
  and equal-potential regimes, with `velocity_def`, branch rewrites, strict denominator positivity
  (`initShock_denom_pos`, `bdryShock_denom_pos`, `equalPotential_denom_pos`,
  `velocity_zero_eq_denom_pos`), shock squeeze bounds (`velocity_lt_squeeze_of_init_lt`,
  `velocity_squeeze_of_init_lt`, `velocity_lt_squeeze_of_bdry_lt`, `velocity_squeeze_of_bdry_lt`),
  positivity `velocity_pos_of_bdry_lt`, uniform $L^\infty$ bound `abs_velocity_le_max`, and joint
  Borel measurability `measurable_velocity_Ici_prod_Ioi`.
- `massPotential`: generalized mass potential $m(x, t)$ clamped for $x \le 0$, with
  `massPotential_def`, branch rewrites, compact box bounds `massPotential_mem_Icc_of_mem_box`,
  joint Borel measurability `measurable_massPotential_prod_Ici`, global spatial monotonicity
  `monotone_massPotential_space`, one-sided spatial limits (`tendsto_massPotential_nhdsGT_of_le`,
  `tendsto_massPotential_nhdsGT_of_bdry_lt`, `tendsto_massPotential_nhdsLT_of_init_lt`,
  `tendsto_massPotential_nhdsLT_of_bdry_le`, `tendsto_massPotential_nhdsLT_of_nonpos`), and
  `tendsto_massPotential_atTop`.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Definition `` (lines 743--759): `velocity`, `velocity_zero_of_eq`, shock squeeze and
    uniform bound lemmas, `measurable_velocity_Ici_prod_Ioi`.
  - Definition `` (lines 761--770): `massPotential`, `monotone_massPotential_space`, and
    one-sided spatial limit theorems.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### 1. Clamped Primitives, Measurability, Coercivity Cutoffs, and Equal-Potential Helpers -/

section ClampedPrimitives

lemma continuousOn_primitive_Ici {g : ℝ → ℝ}
    (hg : ∀ y ≥ 0, IntervalIntegrable g volume 0 y) :
    ContinuousOn (fun y : ℝ ↦ ∫ η in (0 : ℝ)..y, g η) (Set.Ici 0) := by
  intro y₀ hy₀
  have h1 : (0 : ℝ) ≤ y₀ + 1 := by linarith [Set.mem_Ici.mp hy₀]
  have hc := intervalIntegral.continuousOn_primitive_interval' (hg (y₀ + 1) h1)
    (Set.left_mem_uIcc (a := 0) (b := y₀ + 1))
  rw [Set.uIcc_of_le h1] at hc
  have hmem : Set.Icc 0 (y₀ + 1) ∈ 𝓝[Set.Ici 0] y₀ := by
    rw [← Set.Ici_inter_Iic]
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one y₀)))
  exact (hc y₀ ⟨hy₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

lemma continuous_clamped_primitive {g : ℝ → ℝ}
    (hg : ∀ y ≥ 0, IntervalIntegrable g volume 0 y) :
    Continuous (fun y : ℝ ↦ ∫ η in (0 : ℝ)..max 0 y, g η) :=
  (continuousOn_primitive_Ici hg).comp_continuous (continuous_const.max continuous_id)
    fun y ↦ le_max_left 0 y

lemma measurable_intervalIntegral_comp {X : Type*} [MeasurableSpace X] {g : ℝ → ℝ}
    (hg : ∀ y ≥ 0, IntervalIntegrable g volume 0 y) {a b : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) :
    Measurable (fun x ↦ ∫ η in a x..b x, g η) := by
  have hc := continuous_clamped_primitive hg
  have heq : (fun x ↦ ∫ η in a x..b x, g η) =
      fun x ↦ (∫ η in (0 : ℝ)..max 0 (b x), g η) - ∫ η in (0 : ℝ)..max 0 (a x), g η := by
    ext x
    rw [max_eq_right (hb0 x), max_eq_right (ha0 x)]
    exact (intervalIntegral.integral_interval_sub_left (hg _ (hb0 x)) (hg _ (ha0 x))).symm
  rw [heq]
  exact (hc.measurable.comp hb).sub (hc.measurable.comp ha)

private lemma strict_moment_squeeze {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b)
    (hpos : ∀ η ∈ Set.Ioo a b, 0 < f η) :
    a * (∫ η in a..b, f η) < (∫ η in a..b, η * f η) ∧
      (∫ η in a..b, η * f η) < b * (∫ η in a..b, f η) := by
  have hηf : IntervalIntegrable (fun η ↦ η * f η) volume a b := hf.continuousOn_mul continuousOn_id
  have hlow : 0 < (∫ η in a..b, η * f η) - a * (∫ η in a..b, f η) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hηf (hf.const_mul a),
      show (∫ η in a..b, (η * f η - a * f η)) = ∫ η in a..b, (η - a) * f η from
        intervalIntegral.integral_congr fun η _ ↦ by ring]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hf.continuousOn_mul (continuousOn_id.sub continuousOn_const))
      (fun η hη ↦ mul_pos (sub_pos.mpr hη.1) (hpos η hη)) hab
  have hhigh : 0 < b * (∫ η in a..b, f η) - ∫ η in a..b, η * f η := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hf.const_mul b) hηf,
      show (∫ η in a..b, (b * f η - η * f η)) = ∫ η in a..b, (b - η) * f η from
        intervalIntegral.integral_congr fun η _ ↦ by ring]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hf.continuousOn_mul (continuousOn_const.sub continuousOn_id))
      (fun η hη ↦ mul_pos (sub_pos.mpr hη.2) (hpos η hη)) hab
  exact ⟨by linarith, by linarith⟩

private def clampQuadrant (p : ℝ × ℝ) : ↥(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
  ⟨(max 0 p.1, max 0 p.2), le_max_left 0 p.1, le_max_left 0 p.2⟩

private lemma continuous_clampQuadrant : Continuous clampQuadrant :=
  ((continuous_const.max continuous_fst).prodMk
    (continuous_const.max continuous_snd)).subtype_mk _

lemma abs_integral_u₀_mul_ρ₀_le {ρ₀ u₀ : ℝ → ℝ} (hρ₀_meas : Measurable ρ₀)
    (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
    (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
    {M₀ a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) :
    |∫ η in a..b, u₀ η * ρ₀ η| ≤ M₀ * ∫ η in a..b, ρ₀ η := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Real.norm_eq_abs, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.norm_integral_le_of_norm_le
    (((intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd ha (ha.trans hab)).1).const_mul M₀) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
  have hη0 : 0 ≤ η := ha.trans hη.1.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hρ₀_pos η hη0)]
  exact mul_le_mul_of_nonneg_right (hu₀_bound η hη0) (hρ₀_pos η hη0).le

end ClampedPrimitives

section InitialVelocityHelpers

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

/-- Lower coercivity bound on initial minimizers: if `|u₀| ≤ M₀` on `[0, ∞)` and `t ≥ 0`, every
`y ∈ initArgmin ρ₀ u₀ x t` satisfies `max 0 (x - t * M₀) ≤ y`. -/
theorem max_sub_le_of_mem_initArgmin {M₀ x t y : ℝ} (ht : 0 ≤ t)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) (hy : y ∈ initArgmin ρ₀ u₀ x t) :
    max 0 (x - t * M₀) ≤ y := by
  rw [mem_initArgmin_iff] at hy
  refine max_le hy.1 ?_
  by_contra! hlt
  set Y₁ := x - t * M₀
  have hY₁ : 0 ≤ Y₁ := hy.1.trans hlt.le
  have hdiff := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hy.1 hY₁ x t
  have hint : IntervalIntegrable (fun η ↦ (x - η - t * u₀ η) * ρ₀ η) volume y Y₁ :=
    (intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
      x t hy.1 hY₁).neg.congr fun η _ ↦ by simp only [Pi.neg_apply]; ring
  have hpos : 0 < ∫ η in y..Y₁, (x - η - t * u₀ η) * ρ₀ η :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun η hη ↦ by
      have hη0 : 0 ≤ η := hy.1.trans hη.1.le
      have htu : t * u₀ η ≤ t * M₀ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu₀_bound η hη0)) ht
      exact mul_pos (by linarith [hη.2]) (hρ₀_pos η hη0)) hlt
  have hneg : ∫ η in y..Y₁, (t * u₀ η + η - x) * ρ₀ η < 0 := by
    have heq : (∫ η in y..Y₁, (x - η - t * u₀ η) * ρ₀ η) =
        -(∫ η in y..Y₁, (t * u₀ η + η - x) * ρ₀ η) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun η _ ↦ by ring
    linarith
  linarith [hy.2, initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hY₁ x t]

/-- If `initPotential ρ₀ u₀ x t = 0` for `t ≥ 0` and `|u₀| ≤ M₀` on `[0, ∞)`, then
`x ≤ t * M₀`. -/
theorem space_le_mul_of_initPotential_eq_zero {M₀ x t : ℝ} (ht : 0 ≤ t)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) (hzero : initPotential ρ₀ u₀ x t = 0) :
    x ≤ t * M₀ := by
  have hle := max_sub_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd ht hu₀_bound
    ⟨le_rfl, (initPotentialFun_zero ρ₀ u₀ x t).trans hzero.symm⟩
  linarith [le_max_right (0 : ℝ) (x - t * M₀)]

/-- Characteristic slope bound `|(x - y) / t| ≤ M₀` for any `y ∈ initArgmin ρ₀ u₀ x t` when
`0 ≤ x`, `0 < t`, and `|u₀| ≤ M₀` on `[0, ∞)`. -/
theorem abs_sub_div_le_of_mem_initArgmin {M₀ x t y : ℝ} (hM₀ : 0 ≤ M₀) (hx : 0 ≤ x) (ht : 0 < t)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) (hy : y ∈ initArgmin ρ₀ u₀ x t) :
    |(x - y) / t| ≤ M₀ := by
  have hlow := (le_max_right 0 (x - t * M₀)).trans
    (max_sub_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd ht.le hu₀_bound hy)
  have hhigh := (initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hu₀_bound x t
    hy).2
  rw [abs_of_pos ht, max_eq_right (by positivity)] at hhigh
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the initial-shock denominator when `yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t`. -/
theorem initShock_denom_pos {x t : ℝ} (hshock : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t) :
    0 < ∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η :=
  intervalIntegral_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd
    (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) hshock

/-- Strict initial-shock velocity squeeze: when `0 < t` and `yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t`,
`(x - yMax) / t < (∫_{yMin}^{yMax} u₀ ρ₀) / (∫_{yMin}^{yMax} ρ₀) < (x - yMin) / t`. -/
theorem initShock_ratio_lt {x t : ℝ} (ht : 0 < t) (hshock : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t) :
    (x - yMax ρ₀ u₀ x t) / t <
        (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
          (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η) ∧
      (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
          (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η) <
        (x - yMin ρ₀ u₀ x t) / t := by
  set y₁ := yMin ρ₀ u₀ x t
  set y₂ := yMax ρ₀ u₀ x t
  have hy₁ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy₂ : 0 ≤ y₂ := hy₁.trans hshock.le
  have hden := initShock_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hshock
  have hzero : ∫ η in y₁..y₂, (t * u₀ η + η - x) * ρ₀ η = 0 := by
    rw [← initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ hy₂ x t,
      initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t,
      initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t, sub_self]
  have huρ : IntervalIntegrable (fun η ↦ u₀ η * ρ₀ η) volume y₁ y₂ :=
    intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ hy₂
  have hηρ := intervalIntegrable_id_mul_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂
  have hρ := intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂
  have hbal : t * (∫ η in y₁..y₂, u₀ η * ρ₀ η) =
      x * (∫ η in y₁..y₂, ρ₀ η) - ∫ η in y₁..y₂, η * ρ₀ η := by
    have heq : (fun η ↦ (t * u₀ η + η - x) * ρ₀ η) =
        fun η ↦ t * (u₀ η * ρ₀ η) + η * ρ₀ η - x * ρ₀ η := by ext η; ring
    rw [heq, intervalIntegral.integral_sub ((huρ.const_mul t).add hηρ) (hρ.const_mul x),
      intervalIntegral.integral_add (huρ.const_mul t) hηρ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
    linarith
  have hmom := strict_moment_squeeze hshock hρ fun η hη ↦ hρ₀_pos η (hy₁.trans hη.1.le)
  exact ⟨(div_lt_div_iff₀ ht hden).mpr (by linarith [hmom.2]),
    (div_lt_div_iff₀ hden ht).mpr (by linarith [hmom.1])⟩

end InitialVelocityHelpers

section BoundaryVelocityHelpers

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

lemma measurable_bdryPotential_clamped :
    Measurable (fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2)) :=
  ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp_continuous
    ((continuous_const.max continuous_fst).prodMk (continuous_const.max continuous_snd))
    fun p ↦ ⟨le_max_left 0 p.1, le_max_left 0 p.2⟩).measurable

lemma measurable_tauMin_clamped :
    Measurable (fun p : ℝ × ℝ ↦ tauMin ρ_b u_b (max 0 p.1) (max 0 p.2)) :=
  ((lowerSemicontinuous_restrict_iff.mpr
    (lowerSemicontinuousOn_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd)).comp
    continuous_clampQuadrant).measurable

lemma measurable_tauMax_clamped :
    Measurable (fun p : ℝ × ℝ ↦ tauMax ρ_b u_b (max 0 p.1) (max 0 p.2)) :=
  ((upperSemicontinuousOn_iff_restrict.mpr
    (upperSemicontinuousOn_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd)).comp
    continuous_clampQuadrant).measurable

lemma abs_integral_rhob_mul_ub_sq_le {M_b a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hub_le : ∀ η ≥ 0, u_b η ≤ M_b) :
    |∫ η in a..b, ρ_b η * u_b η ^ 2| ≤ M_b * ∫ η in a..b, ρ_b η * u_b η := by
  have hb : 0 ≤ b := ha.trans hab
  rw [abs_of_nonneg (integral_rhob_mul_ub_sq_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
    hub_bdd ha hab), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ha hb)
    ((intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ha hb).const_mul M_b)
    fun η hη ↦ ?_
  have hη0 : 0 ≤ η := ha.trans hη.1
  calc
    ρ_b η * u_b η ^ 2 = u_b η * (ρ_b η * u_b η) := by ring
    _ ≤ M_b * (ρ_b η * u_b η) := mul_le_mul_of_nonneg_right (hub_le η hη0)
        (mul_nonneg (hρb_pos η hη0).le (hub_pos η hη0).le)

/-- Strict positivity `0 < t - tauMax ρ_b u_b x t` in the interior `x > 0`, `t > 0`. -/
theorem sub_tauMax_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < t - tauMax ρ_b u_b x t :=
  sub_pos.mpr (tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht)

/-- Strict positivity `0 < t - tauMin ρ_b u_b x t` in the interior `x > 0`, `t > 0`. -/
theorem sub_tauMin_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < t - tauMin ρ_b u_b x t :=
  (sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).trans_le
    (sub_le_sub_left (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx.le t) t)

/-- Strict positivity of the boundary-shock denominator for `x ≥ 0` when
`tauMin ρ_b u_b x t < tauMax ρ_b u_b x t`. -/
theorem bdryShock_denom_pos {x t : ℝ} (hx : 0 ≤ x)
    (hshock : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t) :
    0 < ∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η :=
  integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t) hshock

/-- When `bdryPotential ρ_b u_b x t < 0` (`x ≥ 0`, `t ≥ 0`) and `u_b ≤ M_b` (`0 < M_b`),
`tauMax ρ_b u_b x t ≤ t - x / M_b`. -/
theorem tauMax_le_sub_div_of_bdryPotential_neg {M_b x t : ℝ} (hM_b : 0 < M_b)
    (hub_le : ∀ η ≥ 0, u_b η ≤ M_b) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hneg : bdryPotential ρ_b u_b x t < 0) :
    tauMax ρ_b u_b x t ≤ t - x / M_b := by
  have hx_lt : x < t * M_b := by
    by_contra! hge
    linarith [(bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hM_b hub_le ht hge).1]
  have hpos_sub : 0 < t - x / M_b := sub_pos.mpr ((div_lt_iff₀ hM_b).mpr hx_lt)
  have hmem := tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  by_contra! hgt
  have hgt_max : max 0 (t - x / M_b) < tauMax ρ_b u_b x t := by rwa [max_eq_right hpos_sub.le]
  linarith [hmem.2, bdryPotentialFun_max_sub_div_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
    hub_bdd hM_b hub_le hx hgt_max, bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
    hub_bdd hx (le_max_left 0 (t - x / M_b)) t]

/-- Strict boundary-shock velocity squeeze: when `0 < x`, `0 < t`, and
`tauMin ρ_b u_b x t < tauMax ρ_b u_b x t`,
`x / (t - tauMin) < (∫_{tauMin}^{tauMax} ρ_b u_b^2) / (∫_{tauMin}^{tauMax} ρ_b u_b) <
x / (t - tauMax)`. -/
theorem bdryShock_ratio_lt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hshock : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t) :
    x / (t - tauMin ρ_b u_b x t) <
        (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) /
          (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η) ∧
      (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) /
          (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η) <
        x / (t - tauMax ρ_b u_b x t) := by
  set τ₁ := tauMin ρ_b u_b x t
  set τ₂ := tauMax ρ_b u_b x t
  have hτ₁ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hτ₂ : 0 ≤ τ₂ := hτ₁.trans hshock.le
  have hsub₂ := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hsub₁ := sub_tauMin_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hden := bdryShock_denom_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hshock
  have hzero : ∫ η in τ₁..τ₂, (x - u_b η * (t - η)) * ρ_b η * u_b η = 0 := by
    rw [← bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂ x t,
      bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t,
      bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t, sub_self]
  have h1 := intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂
  have h2 := intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂
  have h3 := intervalIntegrable_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁ hτ₂
  have hbal : x * (∫ η in τ₁..τ₂, ρ_b η * u_b η) =
      t * (∫ η in τ₁..τ₂, ρ_b η * u_b η ^ 2) - ∫ η in τ₁..τ₂, η * ρ_b η * u_b η ^ 2 := by
    have heq : (fun η ↦ (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        fun η ↦ x * (ρ_b η * u_b η) - t * (ρ_b η * u_b η ^ 2) + η * ρ_b η * u_b η ^ 2 := by
      ext η; ring
    rw [heq, intervalIntegral.integral_add ((h1.const_mul x).sub (h2.const_mul t)) h3,
      intervalIntegral.integral_sub (h1.const_mul x) (h2.const_mul t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
    linarith
  have hmom := strict_moment_squeeze (f := fun η ↦ ρ_b η * u_b η ^ 2) hshock h2 fun η hη ↦
    mul_pos (hρb_pos η (hτ₁.trans hη.1.le)) (pow_pos (hub_pos η (hτ₁.trans hη.1.le)) 2)
  have hmom_eq : (∫ η in τ₁..τ₂, η * (ρ_b η * u_b η ^ 2)) =
      ∫ η in τ₁..τ₂, η * ρ_b η * u_b η ^ 2 :=
    intervalIntegral.integral_congr fun η _ ↦ by ring
  rw [hmom_eq] at hmom
  exact ⟨(div_lt_div_iff₀ hsub₁ hden).mpr (by linarith [hmom.1]),
    (div_lt_div_iff₀ hden hsub₂).mpr (by linarith [hmom.2])⟩

end BoundaryVelocityHelpers

/-! ### 2. Generalized Velocity `velocity` -/

/-- Generalized velocity profile `u(x, t)` for the pressureless gas initial-boundary value
problem, matching the boundary, interior initial, interior boundary, and equal-potential regimes. -/
noncomputable def velocity (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x = 0 then
    if bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t then u_b t
    else if initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t then 0
    else if yMax ρ₀ u₀ 0 t ≠ 0 ∨ tauMax ρ_b u_b 0 t ≠ 0 then
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b 0 t, ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) /
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b 0 t, ρ_b η * u_b η) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η)
    else 0
  else
    if initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t then
      if yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t then
        (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
          (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η)
      else (x - yMin ρ₀ u₀ x t) / t
    else if bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t then
      if tauMin ρ_b u_b x t < tauMax ρ_b u_b x t then
        (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) /
          (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η)
      else x / (t - tauMin ρ_b u_b x t)
    else
      if yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0 then
        ((∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) +
          ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
        ((∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η) +
          ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η)
      else x / t

/-- Unfolding equation for `velocity`. -/
theorem velocity_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    velocity ρ₀ u₀ ρ_b u_b x t =
      if x = 0 then
        if bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t then u_b t
        else if initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t then 0
        else if yMax ρ₀ u₀ 0 t ≠ 0 ∨ tauMax ρ_b u_b 0 t ≠ 0 then
          ((∫ η in (0 : ℝ)..tauMax ρ_b u_b 0 t, ρ_b η * u_b η ^ 2) +
            ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) /
          ((∫ η in (0 : ℝ)..tauMax ρ_b u_b 0 t, ρ_b η * u_b η) +
            ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η)
        else 0
      else
        if initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t then
          if yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t then
            (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
              (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η)
          else (x - yMin ρ₀ u₀ x t) / t
        else if bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t then
          if tauMin ρ_b u_b x t < tauMax ρ_b u_b x t then
            (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) /
              (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η)
          else x / (t - tauMin ρ_b u_b x t)
        else
          if yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0 then
            ((∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) +
              ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
            ((∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η) +
              ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η)
          else x / t := rfl

section VelocityBranches

@[simp, grind =]
theorem velocity_zero_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ}
    (hlt : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    velocity ρ₀ u₀ ρ_b u_b 0 t = u_b t := by simp [velocity_def, hlt]

@[simp, grind =]
theorem velocity_zero_of_init_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ}
    (hlt : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) :
    velocity ρ₀ u₀ ρ_b u_b 0 t = 0 := by
  rw [velocity_def, ite_eq_left rfl, ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt]

theorem velocity_zero_of_eq_of_ne {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ}
    (heq : initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t)
    (hne : yMax ρ₀ u₀ 0 t ≠ 0 ∨ tauMax ρ_b u_b 0 t ≠ 0) :
    velocity ρ₀ u₀ ρ_b u_b 0 t =
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b 0 t, ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) /
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b 0 t, ρ_b η * u_b η) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η) := by
  rw [velocity_def, ite_eq_left rfl, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_left hne]

theorem velocity_zero_of_eq_of_zero {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {t : ℝ}
    (heq : initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t)
    (hy : yMax ρ₀ u₀ 0 t = 0) (hτ : tauMax ρ_b u_b 0 t = 0) :
    velocity ρ₀ u₀ ρ_b u_b 0 t = 0 := by
  rw [velocity_def, ite_eq_left rfl, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by simp [hy, hτ])]

theorem velocity_of_init_lt_of_yMin_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t)
    (hshock : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t) :
    velocity ρ₀ u₀ ρ_b u_b x t =
      (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
        (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η) := by
  rw [velocity_def, ite_eq_right hx, ite_eq_left hlt, ite_eq_left hshock]

theorem velocity_of_init_lt_of_not_yMin_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t)
    (hno_shock : ¬ yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t) :
    velocity ρ₀ u₀ ρ_b u_b x t = (x - yMin ρ₀ u₀ x t) / t := by
  rw [velocity_def, ite_eq_right hx, ite_eq_left hlt, ite_eq_right hno_shock]

theorem velocity_of_bdry_lt_of_tauMin_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t)
    (hshock : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t) :
    velocity ρ₀ u₀ ρ_b u_b x t =
      (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) /
        (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η) := by
  rw [velocity_def, ite_eq_right hx, ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt,
    ite_eq_left hshock]

theorem velocity_of_bdry_lt_of_not_tauMin_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t)
    (hno_shock : ¬ tauMin ρ_b u_b x t < tauMax ρ_b u_b x t) :
    velocity ρ₀ u₀ ρ_b u_b x t = x / (t - tauMin ρ_b u_b x t) := by
  rw [velocity_def, ite_eq_right hx, ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt,
    ite_eq_right hno_shock]

theorem velocity_of_eq_of_ne {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t)
    (hne : yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0) :
    velocity ρ₀ u₀ ρ_b u_b x t =
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η) /
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η) := by
  rw [velocity_def, ite_eq_right hx, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_left hne]

theorem velocity_of_eq_of_zero {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t)
    (hy : yMax ρ₀ u₀ x t = 0) (hτ : tauMax ρ_b u_b x t = 0) :
    velocity ρ₀ u₀ ρ_b u_b x t = x / t := by
  rw [velocity_def, ite_eq_right hx, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by simp [hy, hτ])]

end VelocityBranches

section VelocityInitialSqueeze

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

/-- Strict initial-shock squeeze for `velocity` when `x ≠ 0`, `0 < t`, `F(x, t) < G(x, t)`, and
`yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t`. -/
theorem velocity_lt_squeeze_of_init_lt {ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t)
    (hshock : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t) :
    (x - yMax ρ₀ u₀ x t) / t < velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t < (x - yMin ρ₀ u₀ x t) / t := by
  rw [velocity_of_init_lt_of_yMin_lt hx hlt hshock]
  exact initShock_ratio_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd ht hshock

/-- Non-strict initial-regime velocity squeeze: when `x ≠ 0`, `0 < t`, and `F(x, t) < G(x, t)`,
`(x - yMax ρ₀ u₀ x t) / t ≤ velocity ρ₀ u₀ ρ_b u_b x t` and
`velocity ρ₀ u₀ ρ_b u_b x t ≤ (x - yMin ρ₀ u₀ x t) / t`. -/
theorem velocity_squeeze_of_init_lt {ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : x ≠ 0) (ht : 0 < t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    (x - yMax ρ₀ u₀ x t) / t ≤ velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t ≤ (x - yMin ρ₀ u₀ x t) / t := by
  by_cases hshock : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t
  · exact ⟨(velocity_lt_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx ht hlt
      hshock).1.le, (velocity_lt_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx
      ht hlt hshock).2.le⟩
  · rw [velocity_of_init_lt_of_not_yMin_lt hx hlt hshock, le_antisymm
      (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) (not_lt.mp hshock)]
    exact ⟨le_rfl, le_rfl⟩

end VelocityInitialSqueeze

section VelocityBoundarySqueeze

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- At `x = 0` and `t > 0` with `initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t`, since
`tauMax ρ_b u_b 0 t = t > 0`, the weighted-average branch of `velocity` always applies. -/
theorem velocity_zero_of_eq {ρ₀ u₀ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t) :
    velocity ρ₀ u₀ ρ_b u_b 0 t =
      ((∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) /
      ((∫ η in (0 : ℝ)..t, ρ_b η * u_b η) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η) := by
  have hτ := tauMax_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  have hne : tauMax ρ_b u_b 0 t ≠ 0 := by linarith
  rw [velocity_zero_of_eq_of_ne heq (Or.inr hne), hτ]

/-- Strict boundary-shock squeeze for `velocity` when `0 < x`, `0 < t`, `G(x, t) < F(x, t)`, and
`tauMin ρ_b u_b x t < tauMax ρ_b u_b x t`. -/
theorem velocity_lt_squeeze_of_bdry_lt {ρ₀ u₀ : ℝ → ℝ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t)
    (hshock : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t) :
    x / (t - tauMin ρ_b u_b x t) < velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t < x / (t - tauMax ρ_b u_b x t) := by
  rw [velocity_of_bdry_lt_of_tauMin_lt hx.ne' hlt hshock]
  exact bdryShock_ratio_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hshock

/-- Non-strict boundary-regime velocity squeeze: when `0 < x`, `0 < t`, and `G(x, t) < F(x, t)`,
`x / (t - tauMin ρ_b u_b x t) ≤ velocity ρ₀ u₀ ρ_b u_b x t` and
`velocity ρ₀ u₀ ρ_b u_b x t ≤ x / (t - tauMax ρ_b u_b x t)`. -/
theorem velocity_squeeze_of_bdry_lt {ρ₀ u₀ : ℝ → ℝ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    x / (t - tauMin ρ_b u_b x t) ≤ velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t ≤ x / (t - tauMax ρ_b u_b x t) := by
  by_cases hshock : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t
  · exact ⟨(velocity_lt_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx
      ht hlt hshock).1.le, (velocity_lt_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos
      hρb_bdd hub_bdd hx ht hlt hshock).2.le⟩
  · rw [velocity_of_bdry_lt_of_not_tauMin_lt hx.ne' hlt hshock, le_antisymm
      (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t)
      (not_lt.mp hshock)]
    exact ⟨le_rfl, le_rfl⟩

/-- Strict positivity `0 < velocity ρ₀ u₀ ρ_b u_b x t` whenever `0 < x`, `0 < t`, and
`bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t`. -/
theorem velocity_pos_of_bdry_lt {ρ₀ u₀ : ℝ → ℝ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    0 < velocity ρ₀ u₀ ρ_b u_b x t :=
  (div_pos hx (sub_tauMin_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht)).trans_le
    (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt).1

end VelocityBoundarySqueeze

section VelocityCombined

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

lemma nhdsLT_dichotomy_of_initPotential_eq_bdryPotential {x : ℝ} (hx : 0 < x) (t : ℝ)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t) :
    (tauMax ρ_b u_b x t = 0 ∧
      ∀ᶠ z in 𝓝[<] x, 0 < z ∧ initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t ∧
        yMin ρ₀ u₀ z t = 0) ∨
    (∀ᶠ z in 𝓝[<] x, 0 < z ∧ bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t) := by
  have hanti := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
  have hmono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  by_cases hex : ∃ z₀ ∈ Set.Ioo 0 x, initPotential ρ₀ u₀ z₀ t ≤ bdryPotential ρ_b u_b z₀ t
  · rcases hex with ⟨z₀, hz₀, hle₀⟩
    left
    have hGz₀ : bdryPotential ρ_b u_b z₀ t = bdryPotential ρ_b u_b x t := by
      have h1 := hmono hz₀.1.le hx.le hz₀.2.le
      have h2 : initPotential ρ₀ u₀ x t ≤ initPotential ρ₀ u₀ z₀ t := hanti hz₀.2.le
      linarith
    refine ⟨(tauMin_tauMax_eq_zero_on_Ioc_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hz₀.1.le hGz₀ x ⟨hz₀.2, le_rfl⟩).2, ?_⟩
    have hGzero := bdryPotential_eq_zero_on_Icc_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hz₀.1.le hz₀.2 hGz₀
    filter_upwards [Ioo_mem_nhdsLT hz₀.2] with z hz
    have hGz : bdryPotential ρ_b u_b z t = 0 := hGzero z ⟨hz.1.le, hz.2.le⟩
    have hFz : initPotential ρ₀ u₀ z t = 0 :=
      le_antisymm (initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t)
        ((heq.trans (hGzero x ⟨hz₀.2.le, le_rfl⟩)) ▸ hanti hz.2.le)
    exact ⟨hz₀.1.trans hz.1, by rw [hFz, hGz], le_antisymm
      (yMin_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        ⟨le_rfl, (initPotentialFun_zero ρ₀ u₀ z t).trans hFz.symm⟩)
      (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t)⟩
  · right
    push Not at hex
    filter_upwards [Ioo_mem_nhdsLT hx] with z hz using ⟨hz.1, hex z hz⟩

/-- Strict positivity of the combined mass denominator in the equal-potential regime whenever
`x ≥ 0` and `yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0`. -/
theorem equalPotential_denom_pos {x t : ℝ} (hx : 0 ≤ x)
    (hne : yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0) :
    0 < (∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η) +
      ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η := by
  have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
  have h1_nn := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl hτ0
  have h2_nn : 0 ≤ ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η :=
    intervalIntegral.integral_nonneg hy0 fun η hη ↦ (hρ₀_pos η hη.1).le
  rcases hne with hy_ne | hτ_ne
  · linarith [intervalIntegral_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd le_rfl
      (lt_of_le_of_ne hy0 hy_ne.symm)]
  · linarith [integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      le_rfl (lt_of_le_of_ne hτ0 hτ_ne.symm)]

/-- Strict positivity of the denominator in `velocity_zero_of_eq` for `t > 0`. -/
theorem velocity_zero_eq_denom_pos {t : ℝ} (ht : 0 < t) :
    0 < (∫ η in (0 : ℝ)..t, ρ_b η * u_b η) +
      ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η := by
  have hτ := tauMax_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  have hne : tauMax ρ_b u_b 0 t ≠ 0 := by linarith
  have hpos := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl (Or.inr hne)
  rwa [hτ] at hpos

/-- Uniform $L^\infty$ bound on `velocity`: if `|u₀| ≤ M₀` (`0 ≤ M₀`) and `u_b ≤ M_b` (`0 < M_b`)
on `[0, ∞)`, then `|velocity ρ₀ u₀ ρ_b u_b x t| ≤ max M₀ M_b` for all `x ≥ 0` and `t > 0`. -/
theorem abs_velocity_le_max {M₀ M_b x t : ℝ} (hM₀ : 0 ≤ M₀) (hM_b : 0 < M_b)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) (hub_le : ∀ η ≥ 0, u_b η ≤ M_b)
    (hx : 0 ≤ x) (ht : 0 < t) :
    |velocity ρ₀ u₀ ρ_b u_b x t| ≤ max M₀ M_b := by
  set M := max M₀ M_b
  have hM0_le : M₀ ≤ M := le_max_left M₀ M_b
  have hMb_le : M_b ≤ M := le_max_right M₀ M_b
  have hM_nn : 0 ≤ M := hM₀.trans hM0_le
  have hcomb : ∀ z ≥ 0, yMax ρ₀ u₀ z t ≠ 0 ∨ tauMax ρ_b u_b z t ≠ 0 →
      |((∫ η in (0 : ℝ)..tauMax ρ_b u_b z t, ρ_b η * u_b η ^ 2) +
          ∫ η in (0 : ℝ)..yMax ρ₀ u₀ z t, u₀ η * ρ₀ η) /
        ((∫ η in (0 : ℝ)..tauMax ρ_b u_b z t, ρ_b η * u_b η) +
          ∫ η in (0 : ℝ)..yMax ρ₀ u₀ z t, ρ₀ η)| ≤ M := by
    intro z hz hne
    have hden := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz hne
    have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t
    have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz t
    have hb1 := abs_integral_rhob_mul_ub_sq_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      le_rfl hτ0 hub_le
    have hb2 := abs_integral_u₀_mul_ρ₀_le hρ₀_meas hρ₀_pos hρ₀_bdd le_rfl hy0 hu₀_bound
    have h1_nn := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      le_rfl hτ0
    have h2_nn : 0 ≤ ∫ η in (0 : ℝ)..yMax ρ₀ u₀ z t, ρ₀ η :=
      intervalIntegral.integral_nonneg hy0 fun η hη ↦ (hρ₀_pos η hη.1).le
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    linarith [abs_add_le (∫ η in (0 : ℝ)..tauMax ρ_b u_b z t, ρ_b η * u_b η ^ 2)
      (∫ η in (0 : ℝ)..yMax ρ₀ u₀ z t, u₀ η * ρ₀ η),
      mul_le_mul_of_nonneg_right hMb_le h1_nn, mul_le_mul_of_nonneg_right hM0_le h2_nn]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [velocity_def, ite_eq_left rfl]
    split_ifs with h1 h2 h3
    · rw [abs_of_pos (hub_pos t ht.le)]; exact (hub_le t ht.le).trans hMb_le
    · simp [hM_nn]
    · exact hcomb 0 le_rfl h3
    · simp [hM_nn]
  · rw [velocity_def, ite_eq_right hx_pos.ne']
    split_ifs with h1 h2 h3 h4 h5
    · have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
      have hden := initShock_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd h2
      rw [abs_div, abs_of_pos hden]
      exact ((div_le_iff₀ hden).mpr (abs_integral_u₀_mul_ρ₀_le hρ₀_meas hρ₀_pos hρ₀_bdd hy1
        h2.le hu₀_bound)).trans hM0_le
    · exact (abs_sub_div_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hM₀ hx
        ht hu₀_bound (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).trans
        hM0_le
    · have hτ1 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
      have hden := bdryShock_denom_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx h4
      rw [abs_div, abs_of_pos hden]
      exact ((div_le_iff₀ hden).mpr (abs_integral_rhob_mul_ub_sq_le hρb_meas hub_meas hρb_pos
        hub_pos hρb_bdd hub_bdd hτ1 h4.le hub_le)).trans hMb_le
    · have hsub_pos := sub_tauMin_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos ht
      have hτ_le := (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t).trans
        (tauMax_le_sub_div_of_bdryPotential_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hM_b hub_le hx ht.le
          (h3.trans_le (initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)))
      rw [abs_div, abs_of_pos hx_pos, abs_of_pos hsub_pos]
      refine ((div_le_iff₀ hsub_pos).mpr ?_).trans hMb_le
      calc
        x = M_b * (x / M_b) := (mul_div_cancel₀ x hM_b.ne').symm
        _ ≤ M_b * (t - tauMin ρ_b u_b x t) := mul_le_mul_of_nonneg_left (by linarith) hM_b.le
    · exact hcomb x hx h5
    · push Not at h5
      have hy_min0 : yMin ρ₀ u₀ x t = 0 :=
        le_antisymm ((yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans_eq h5.1)
          (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
      have hF0 : initPotential ρ₀ u₀ x t = 0 := by
        rw [← initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t, hy_min0,
          initPotentialFun_zero]
      have hx_le := space_le_mul_of_initPotential_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd ht.le hu₀_bound hF0
      rw [abs_div, abs_of_pos hx_pos, abs_of_pos ht]
      exact ((div_le_iff₀ ht).mpr (by linarith)).trans hM0_le

/-- Uniform positive bound on `velocity` over all `x ≥ 0` and `t > 0`. -/
theorem exists_pos_abs_velocity_le :
    ∃ M > 0, ∀ x ≥ 0, ∀ t > 0, |velocity ρ₀ u₀ ρ_b u_b x t| ≤ M := by
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M₀, hM₀, hu₀_bound⟩
  rcases exists_pos_ub_le hub_bdd with ⟨M_b, hM_b, hub_le⟩
  exact ⟨max M₀ M_b, hM_b.trans_le (le_max_right M₀ M_b), fun x hx t ht ↦
    abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hM₀ hM_b hu₀_bound hub_le hx ht⟩

private lemma measurable_velocity_clamped :
    Measurable (fun p : ℝ × ℝ ↦
      if p.1 = 0 then
        if bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) < initPotential ρ₀ u₀ p.1 p.2 then
          u_b p.2
        else if initPotential ρ₀ u₀ p.1 p.2 < bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) then
          0
        else if yMax ρ₀ u₀ p.1 p.2 ≠ 0 ∨ tauMax ρ_b u_b (max 0 p.1) (max 0 p.2) ≠ 0 then
          ((∫ η in (0 : ℝ)..tauMax ρ_b u_b (max 0 p.1) (max 0 p.2), ρ_b η * u_b η ^ 2) +
            ∫ η in (0 : ℝ)..yMax ρ₀ u₀ p.1 p.2, u₀ η * ρ₀ η) /
          ((∫ η in (0 : ℝ)..tauMax ρ_b u_b (max 0 p.1) (max 0 p.2), ρ_b η * u_b η) +
            ∫ η in (0 : ℝ)..yMax ρ₀ u₀ p.1 p.2, ρ₀ η)
        else 0
      else
        if initPotential ρ₀ u₀ p.1 p.2 < bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) then
          if yMin ρ₀ u₀ p.1 p.2 < yMax ρ₀ u₀ p.1 p.2 then
            (∫ η in yMin ρ₀ u₀ p.1 p.2..yMax ρ₀ u₀ p.1 p.2, u₀ η * ρ₀ η) /
              (∫ η in yMin ρ₀ u₀ p.1 p.2..yMax ρ₀ u₀ p.1 p.2, ρ₀ η)
          else (p.1 - yMin ρ₀ u₀ p.1 p.2) / p.2
        else if bdryPotential ρ_b u_b (max 0 p.1) (max 0 p.2) < initPotential ρ₀ u₀ p.1 p.2 then
          if tauMin ρ_b u_b (max 0 p.1) (max 0 p.2) < tauMax ρ_b u_b (max 0 p.1) (max 0 p.2) then
            (∫ η in tauMin ρ_b u_b (max 0 p.1) (max 0 p.2)..
                tauMax ρ_b u_b (max 0 p.1) (max 0 p.2), ρ_b η * u_b η ^ 2) /
              (∫ η in tauMin ρ_b u_b (max 0 p.1) (max 0 p.2)..
                tauMax ρ_b u_b (max 0 p.1) (max 0 p.2), ρ_b η * u_b η)
          else p.1 / (p.2 - tauMin ρ_b u_b (max 0 p.1) (max 0 p.2))
        else
          if yMax ρ₀ u₀ p.1 p.2 ≠ 0 ∨ tauMax ρ_b u_b (max 0 p.1) (max 0 p.2) ≠ 0 then
            ((∫ η in (0 : ℝ)..tauMax ρ_b u_b (max 0 p.1) (max 0 p.2), ρ_b η * u_b η ^ 2) +
              ∫ η in (0 : ℝ)..yMax ρ₀ u₀ p.1 p.2, u₀ η * ρ₀ η) /
            ((∫ η in (0 : ℝ)..tauMax ρ_b u_b (max 0 p.1) (max 0 p.2), ρ_b η * u_b η) +
              ∫ η in (0 : ℝ)..yMax ρ₀ u₀ p.1 p.2, ρ₀ η)
          else p.1 / p.2) := by
  have hm_ym := (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable
  have hm_yM := (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable
  have hm_τm := measurable_tauMin_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_τM := measurable_tauMax_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_F := (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable
  have hm_G := measurable_bdryPotential_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hi_ρ₀ : ∀ y ≥ 0, IntervalIntegrable ρ₀ volume 0 y :=
    fun _ hy ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy
  have hi_uρ₀ : ∀ y ≥ 0, IntervalIntegrable (fun η ↦ u₀ η * ρ₀ η) volume 0 y :=
    fun _ hy ↦ intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy
  have hi_ρbub : ∀ τ ≥ 0, IntervalIntegrable (fun η ↦ ρ_b η * u_b η) volume 0 τ :=
    fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have hi_ρbub2 : ∀ τ ≥ 0, IntervalIntegrable (fun η ↦ ρ_b η * u_b η ^ 2) volume 0 τ :=
    fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have hym0 : ∀ p : ℝ × ℝ, 0 ≤ yMin ρ₀ u₀ p.1 p.2 := fun p ↦
    yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2
  have hyM0 : ∀ p : ℝ × ℝ, 0 ≤ yMax ρ₀ u₀ p.1 p.2 := fun p ↦
    yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2
  have hτm0 : ∀ p : ℝ × ℝ, 0 ≤ tauMin ρ_b u_b (max 0 p.1) (max 0 p.2) := fun p ↦
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 p.1) (max 0 p.2)
  have hτM0 : ∀ p : ℝ × ℝ, 0 ≤ tauMax ρ_b u_b (max 0 p.1) (max 0 p.2) := fun p ↦
    tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 p.1) (max 0 p.2)
  have hz0 : ∀ _ : ℝ × ℝ, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl
  have hm_comb :=
    ((measurable_intervalIntegral_comp hi_ρbub2 measurable_const hm_τM hz0 hτM0).add
      (measurable_intervalIntegral_comp hi_uρ₀ measurable_const hm_yM hz0 hyM0)).div
    ((measurable_intervalIntegral_comp hi_ρbub measurable_const hm_τM hz0 hτM0).add
      (measurable_intervalIntegral_comp hi_ρ₀ measurable_const hm_yM hz0 hyM0))
  have hs_ne : MeasurableSet {p : ℝ × ℝ |
      yMax ρ₀ u₀ p.1 p.2 ≠ 0 ∨ tauMax ρ_b u_b (max 0 p.1) (max 0 p.2) ≠ 0} :=
    (measurableSet_eq_fun hm_yM (measurable_const (a := (0 : ℝ)))).compl.union
      (measurableSet_eq_fun hm_τM (measurable_const (a := (0 : ℝ)))).compl
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (Measurable.ite (measurableSet_lt hm_G hm_F) (hub_meas.comp measurable_snd)
      (Measurable.ite (measurableSet_lt hm_F hm_G) measurable_const
        (Measurable.ite hs_ne hm_comb measurable_const)))
    (Measurable.ite (measurableSet_lt hm_F hm_G)
      (Measurable.ite (measurableSet_lt hm_ym hm_yM)
        ((measurable_intervalIntegral_comp hi_uρ₀ hm_ym hm_yM hym0 hyM0).div
          (measurable_intervalIntegral_comp hi_ρ₀ hm_ym hm_yM hym0 hyM0))
        ((measurable_fst.sub hm_ym).div measurable_snd))
      (Measurable.ite (measurableSet_lt hm_G hm_F)
        (Measurable.ite (measurableSet_lt hm_τm hm_τM)
          ((measurable_intervalIntegral_comp hi_ρbub2 hm_τm hm_τM hτm0 hτM0).div
            (measurable_intervalIntegral_comp hi_ρbub hm_τm hm_τM hτm0 hτM0))
          (measurable_fst.div (measurable_snd.sub hm_τm)))
        (Measurable.ite hs_ne hm_comb (measurable_fst.div measurable_snd))))

private lemma measurable_velocity_quadrant :
    Measurable (fun p : ↥(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦
      velocity ρ₀ u₀ ρ_b u_b p.1.1 p.1.2) := by
  convert (measurable_velocity_clamped hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
    (measurable_subtype_coe (p := fun q : ℝ × ℝ ↦ q ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) using 1
  ext ⟨⟨x, t⟩, hx, ht⟩
  dsimp only [Function.comp_apply]
  rw [velocity_def]
  simp only [max_eq_right hx, max_eq_right ht]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · simp [ite_eq_right hx0]

/-- Joint Borel measurability of `velocity` restricted to `[0, ∞) × (0, ∞)`. -/
theorem measurable_velocity_Ici_prod_Ioi :
    Measurable (fun p : ↥(Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦
      velocity ρ₀ u₀ ρ_b u_b p.1.1 p.1.2) :=
  (measurable_velocity_quadrant hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
    (continuous_subtype_val.subtype_mk fun p ↦ ⟨p.2.1, p.2.2.le⟩).measurable

/-- Joint Borel measurability of `velocity` extended by `0` outside `[0, ∞) × (0, ∞)`. -/
theorem measurable_ite_velocity :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 ∧ 0 < p.2 then velocity ρ₀ u₀ ρ_b u_b p.1 p.2 else 0) := by
  have heq : (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 ∧ 0 < p.2 then velocity ρ₀ u₀ ρ_b u_b p.1 p.2 else 0) =
      fun p : ℝ × ℝ ↦ if p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) then
        velocity ρ₀ u₀ ρ_b u_b (clampQuadrant p).1.1 (clampQuadrant p).1.2 else 0 := by
    ext p
    by_cases hp : 0 ≤ p.1 ∧ 0 < p.2
    · have hmem : p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := hp
      simp [hp, hmem, clampQuadrant, max_eq_right hp.2.le]
    · have hnot : p ∉ Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := hp
      simp [hp, hnot]
  rw [heq]
  exact Measurable.ite (measurableSet_Ici.prod measurableSet_Ioi)
    ((measurable_velocity_quadrant hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp continuous_clampQuadrant.measurable)
    measurable_const

/-- Spatial Borel measurability of `x ↦ if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0` for
every `t ≥ 0`. -/
theorem measurable_ite_velocity_space {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun x : ℝ ↦ if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) := by
  have heq : (fun x : ℝ ↦ if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) =
      fun x : ℝ ↦ if x ∈ Set.Ici (0 : ℝ) then
        velocity ρ₀ u₀ ρ_b u_b (clampQuadrant (x, t)).1.1 (clampQuadrant (x, t)).1.2 else 0 := by
    ext x
    by_cases hx : 0 ≤ x
    · simp [Set.mem_Ici, hx, clampQuadrant, max_eq_right ht]
    · simp [Set.mem_Ici, hx]
  rw [heq]
  exact Measurable.ite measurableSet_Ici
    ((measurable_velocity_quadrant hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_clampQuadrant.comp (continuous_id.prodMk continuous_const)).measurable)
    measurable_const

end VelocityCombined

/-! ### 3. Generalized Mass Potential `massPotential` -/

/-- Generalized mass potential `m(x, t)` for `x ∈ ℝ` and `t ∈ ℝ`, clamped on `(-∞, 0]` to
`-∫ η in 0..(tauMin ρ_b u_b 0 t), ρ_b η * u_b η` so that `x ↦ m(x, t)` is globally monotone on `ℝ`
for every `t ≥ 0`. -/
noncomputable def massPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < x ∧ initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
    ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η
  else
    -∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x) t, ρ_b η * u_b η

/-- Unfolding equation for `massPotential`. -/
theorem massPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    massPotential ρ₀ u₀ ρ_b u_b x t =
      if 0 < x ∧ initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
        ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η
      else
        -∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x) t, ρ_b η * u_b η := rfl

section MassPotentialBranches

theorem massPotential_of_pos_of_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : 0 < x)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    massPotential ρ₀ u₀ ρ_b u_b x t = ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η := by
  rw [massPotential_def, ite_eq_left ⟨hx, hle⟩]

theorem massPotential_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : 0 ≤ x)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    massPotential ρ₀ u₀ ρ_b u_b x t = -∫ η in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b η * u_b η := by
  rw [massPotential_def, ite_eq_right (fun h ↦ (not_le_of_gt hlt) h.2), max_eq_right hx]

@[simp, grind =]
theorem massPotential_of_nonpos {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    massPotential ρ₀ u₀ ρ_b u_b x t = -∫ η in (0 : ℝ)..tauMin ρ_b u_b 0 t, ρ_b η * u_b η := by
  rw [massPotential_def, ite_eq_right (fun h ↦ (not_lt_of_ge hx) h.1), max_eq_left hx]

@[grind =]
theorem massPotential_zero (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) :
    massPotential ρ₀ u₀ ρ_b u_b 0 t = -∫ η in (0 : ℝ)..tauMin ρ_b u_b 0 t, ρ_b η * u_b η :=
  massPotential_of_nonpos le_rfl t

end MassPotentialBranches

section MassPotentialProperties

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
/-- Exact boundary evaluation `m(0, t) = -∫ η in 0..t, ρ_b η * u_b η` for `t ≥ 0`. -/
theorem massPotential_zero_eq {t : ℝ} (ht : 0 ≤ t)
    (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
    (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) :
    massPotential ρ₀ u₀ ρ_b u_b 0 t = -∫ η in (0 : ℝ)..t, ρ_b η * u_b η := by
  rw [massPotential_zero, tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
/-- Global spatial monotonicity of `x ↦ massPotential ρ₀ u₀ ρ_b u_b x t` on `ℝ` for every `t`. -/
theorem monotone_massPotential_space (t : ℝ) :
    Monotone (fun x ↦ massPotential ρ₀ u₀ ρ_b u_b x t) := by
  intro x₁ x₂ hx
  dsimp only
  rcases le_or_gt x₂ 0 with hx₂0 | hx₂_pos
  · rw [massPotential_of_nonpos (hx.trans hx₂0), massPotential_of_nonpos hx₂0]
  · have hm_nonneg : ∀ z > 0, initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t →
        0 ≤ massPotential ρ₀ u₀ ρ_b u_b z t := fun z hz hle ↦ by
      rw [massPotential_of_pos_of_le hz hle]
      exact intervalIntegral.integral_nonneg
        (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t)
        fun η hη ↦ (hρ₀_pos η hη.1).le
    have hm_nonpos : ∀ z, ¬ (0 < z ∧ initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t) →
        massPotential ρ₀ u₀ ρ_b u_b z t ≤ 0 := fun z hnot ↦ by
      rw [massPotential_def, ite_eq_right hnot, neg_nonpos]
      exact integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl
        (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 z) t)
    by_cases h1 : 0 < x₁ ∧ initPotential ρ₀ u₀ x₁ t ≤ bdryPotential ρ_b u_b x₁ t
    · have h2 : initPotential ρ₀ u₀ x₂ t ≤ bdryPotential ρ_b u_b x₂ t :=
        ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx).trans h1.2
          ).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
            hub_bdd t h1.1.le hx₂_pos.le hx)
      rw [massPotential_of_pos_of_le h1.1 h1.2, massPotential_of_pos_of_le hx₂_pos h2]
      have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
      have hy12 := monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy1)
        (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy1 (hy1.trans hy12))
      have hnn : 0 ≤ ∫ η in yMin ρ₀ u₀ x₁ t..yMin ρ₀ u₀ x₂ t, ρ₀ η :=
        intervalIntegral.integral_nonneg hy12 fun η hη ↦ (hρ₀_pos η (hy1.trans hη.1)).le
      linarith
    · by_cases h2 : 0 < x₂ ∧ initPotential ρ₀ u₀ x₂ t ≤ bdryPotential ρ_b u_b x₂ t
      · exact (hm_nonpos x₁ h1).trans (hm_nonneg x₂ h2.1 h2.2)
      · rw [massPotential_def, ite_eq_right h1, massPotential_def, ite_eq_right h2, neg_le_neg_iff]
        have hτ2 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (le_max_left 0 x₂) t
        have hτ_le := antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
          (le_max_left 0 x₁) (le_max_left 0 x₂) (max_le_max_left 0 hx)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ2)
          (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ2 (hτ2.trans hτ_le))
        linarith [integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hτ2 hτ_le]

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
/-- Two-sided mass bound on `(-∞, X] × [0, T]` (`0 ≤ T`). -/
theorem massPotential_mem_Icc_of_mem_box {X T x t : ℝ} (hT : 0 ≤ T)
    (hx : x ≤ X) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    massPotential ρ₀ u₀ ρ_b u_b x t ∈
      Set.Icc (-∫ η in (0 : ℝ)..T, ρ_b η * u_b η)
        (∫ η in (0 : ℝ)..yMax ρ₀ u₀ X t, ρ₀ η) := by
  have hmono := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  refine ⟨?_, ?_⟩
  · rcases le_or_gt x 0 with hx0 | hx_pos
    · rw [massPotential_of_nonpos hx0, tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos
        hρb_bdd hub_bdd ht0, neg_le_neg_iff]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ht0)
        (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ht0 hT)
      linarith [integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        ht0 htT]
    · have h0 : massPotential ρ₀ u₀ ρ_b u_b 0 t ≤ massPotential ρ₀ u₀ ρ_b u_b x t :=
        hmono hx_pos.le
      rw [massPotential_zero_eq ht0 hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd] at h0
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ht0)
        (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ht0 hT)
      linarith [integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        ht0 htT]
  · refine (hmono hx).trans ?_
    dsimp only
    by_cases hcond : 0 < X ∧ initPotential ρ₀ u₀ X t ≤ bdryPotential ρ_b u_b X t
    · rw [massPotential_of_pos_of_le hcond.1 hcond.2]
      have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd X t
      have hy12 := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd X t
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy1)
        (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy1 (hy1.trans hy12))
      have hnn : 0 ≤ ∫ η in yMin ρ₀ u₀ X t..yMax ρ₀ u₀ X t, ρ₀ η :=
        intervalIntegral.integral_nonneg hy12 fun η hη ↦ (hρ₀_pos η (hy1.trans hη.1)).le
      linarith
    · rw [massPotential_def, ite_eq_right hcond]
      have hle0 : -(∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 X) t, ρ_b η * u_b η) ≤ 0 :=
        neg_nonpos.mpr (integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd le_rfl (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
            (le_max_left 0 X) t))
      exact hle0.trans (intervalIntegral.integral_nonneg
        (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd X t)
        fun η hη ↦ (hρ₀_pos η hη.1).le)

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Joint Borel measurability of `massPotential` on `ℝ × [0, ∞)`. -/
theorem measurable_massPotential_prod_Ici :
    Measurable (fun p : ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦
      massPotential ρ₀ u₀ ρ_b u_b p.1.1 p.1.2) := by
  let S := ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ))
  have hm_x : Measurable (fun p : S ↦ p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hm_ym : Measurable (fun p : S ↦ yMin ρ₀ u₀ p.1.1 p.1.2) :=
    (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable.comp
      measurable_subtype_coe
  have hm_τm : Measurable (fun p : S ↦ tauMin ρ_b u_b (max 0 p.1.1) p.1.2) := by
    convert (measurable_tauMin_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (measurable_subtype_coe (p := fun q : ℝ × ℝ ↦ q ∈ Set.univ ×ˢ Set.Ici 0)) using 1
    ext p; simp [Function.comp_apply, max_eq_right p.2.2]
  have hm_F : Measurable (fun p : S ↦ initPotential ρ₀ u₀ p.1.1 p.1.2) :=
    (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable.comp
      measurable_subtype_coe
  have hm_G : Measurable (fun p : S ↦ bdryPotential ρ_b u_b (max 0 p.1.1) p.1.2) := by
    convert (measurable_bdryPotential_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd).comp (measurable_subtype_coe (p := fun q : ℝ × ℝ ↦ q ∈ Set.univ ×ˢ Set.Ici 0))
      using 1
    ext p; simp [Function.comp_apply, max_eq_right p.2.2]
  have hz0 : ∀ _ : S, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl
  have hym0 : ∀ p : S, 0 ≤ yMin ρ₀ u₀ p.1.1 p.1.2 := fun p ↦
    yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1.1 p.1.2
  have hτm0 : ∀ p : S, 0 ≤ tauMin ρ_b u_b (max 0 p.1.1) p.1.2 := fun p ↦
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 p.1.1) p.1.2
  have hs : MeasurableSet {p : S | 0 < p.1.1 ∧
      initPotential ρ₀ u₀ p.1.1 p.1.2 ≤ bdryPotential ρ_b u_b (max 0 p.1.1) p.1.2} :=
    (measurableSet_lt measurable_const hm_x).inter (measurableSet_le hm_F hm_G)
  classical
  have hm : Measurable (fun p : S ↦
      if 0 < p.1.1 ∧ initPotential ρ₀ u₀ p.1.1 p.1.2 ≤ bdryPotential ρ_b u_b (max 0 p.1.1) p.1.2
      then ∫ η in (0 : ℝ)..yMin ρ₀ u₀ p.1.1 p.1.2, ρ₀ η
      else -∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 p.1.1) p.1.2, ρ_b η * u_b η) :=
    Measurable.ite hs
      (measurable_intervalIntegral_comp
        (fun _ hy ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy)
        measurable_const hm_ym hz0 hym0)
      (measurable_intervalIntegral_comp
        (fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ)
        measurable_const hm_τm hz0 hτm0).neg
  convert hm using 1
  ext p
  by_cases hx : 0 < p.1.1
  · simp [massPotential_def, hx, max_eq_right hx.le]
  · simp [massPotential_def, hx]

/-- Spatial right limit of `massPotential` when `x ≥ 0` and `F(x, t) ≤ G(x, t)`. -/
theorem tendsto_massPotential_nhdsGT_of_le {x t : ℝ} (hx : 0 ≤ x)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η)) := by
  have hc := continuousOn_primitive_Ici fun _ hy ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy
  have hy_lim := tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hcomp : Tendsto (fun z ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ z t, ρ₀ η) (𝓝[>] x)
      (𝓝 (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η)) :=
    (hc (yMax ρ₀ u₀ x t) (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall fun z ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_pos : 0 < z := hx.trans_lt hz
  have hz_le : initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t :=
    ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.le).trans hle
      ).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hx hz_pos.le hz.le)
  exact (massPotential_of_pos_of_le hz_pos hz_le).symm

/-- Spatial right limit of `massPotential` when `x ≥ 0`, `t ≥ 0`, and `G(x, t) < F(x, t)`
(so `z ↦ massPotential z t` is right-continuous at `x`). -/
theorem tendsto_massPotential_nhdsGT_of_bdry_lt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (massPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [massPotential_of_bdry_lt hx hlt]
  have hc := continuousOn_primitive_Ici
    fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have hτ_lim := tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hcomp : Tendsto (fun z ↦ -∫ η in (0 : ℝ)..tauMin ρ_b u_b z t, ρ_b η * u_b η) (𝓝[>] x)
      (𝓝 (-∫ η in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b η * u_b η)) := by
    have hmem : ∀ᶠ z in 𝓝[>] x, tauMin ρ_b u_b z t ∈ Set.Ici 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hx.trans hz.le) t
    exact ((hc (tauMin ρ_b u_b x t) (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim hmem)).neg
  have hcont_FG : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) x :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, ht⟩) x hx)
  have hev_pos : ∀ᶠ z in 𝓝[≥] x, 0 < initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t :=
    (hcont_FG.mono (Set.Ici_subset_Ici.mpr hx)).eventually (lt_mem_nhds (sub_pos.mpr hlt))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x Set.Ioi_subset_Ici_self hev_pos] with z hz
    hdiff
  exact (massPotential_of_bdry_lt (hx.trans hz.le) (sub_pos.mp hdiff)).symm

/-- Spatial left limit of `massPotential` when `x > 0` and `F(x, t) < G(x, t)`
(so `z ↦ massPotential z t` is left-continuous at `x`). -/
theorem tendsto_massPotential_nhdsLT_of_init_lt {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (massPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [massPotential_of_pos_of_le hx hlt.le]
  have hc := continuousOn_primitive_Ici fun _ hy ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy
  have hy_lim := tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hcomp : Tendsto (fun z ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ z t, ρ₀ η) (𝓝[<] x)
      (𝓝 (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η)) :=
    (hc (yMin ρ₀ u₀ x t) (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall fun z ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t))
  have hcont_GF : ContinuousWithinAt
      (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) (Set.Ici 0) x :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz ↦ ⟨hz, ht⟩) x hx.le).sub
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
  have hev : ∀ᶠ z in 𝓝[<] x, 0 < z ∧ initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t := by
    have hcontAt : ContinuousAt (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x :=
      hcont_GF.continuousAt (Ici_mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsLT hx, nhdsWithin_le_nhds (hcontAt.eventually
      (lt_mem_nhds (sub_pos.mpr hlt)))] with z hz hdiff
    exact ⟨hz.1, sub_pos.mp hdiff⟩
  refine hcomp.congr' ?_
  filter_upwards [hev] with z hz using (massPotential_of_pos_of_le hz.1 hz.2.le).symm

/-- Spatial left limit of `massPotential` when `x > 0`, `t ≥ 0`, and `G(x, t) ≤ F(x, t)`:
in both `G < F` and `F = G` cases, `m(x⁻, t) = -∫ η in 0..(tauMax ρ_b u_b x t), ρ_b η * u_b η`. -/
theorem tendsto_massPotential_nhdsLT_of_bdry_le {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (-∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η)) := by
  have hbranch_gt : (∀ᶠ z in 𝓝[<] x, 0 < z ∧ bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t) →
      Tendsto (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
        (𝓝 (-∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η)) := fun hev ↦ by
    have hc := continuousOn_primitive_Ici
      fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ
    have hτ_lim := tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    have hτ_nn : ∀ᶠ z in 𝓝[<] x, tauMin ρ_b u_b z t ∈ Set.Ici 0 := by
      filter_upwards [Ioo_mem_nhdsLT hx] with z hz
      exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz.1.le t
    have hcomp : Tendsto (fun z ↦ -∫ η in (0 : ℝ)..tauMin ρ_b u_b z t, ρ_b η * u_b η) (𝓝[<] x)
        (𝓝 (-∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η)) :=
      ((hc (tauMax ρ_b u_b x t) (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx.le t)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim hτ_nn)).neg
    refine hcomp.congr' ?_
    filter_upwards [hev] with z hz using (massPotential_of_bdry_lt hz.1.le hz.2).symm
  rcases hle.eq_or_lt with heq | hlt
  · rcases nhdsLT_dichotomy_of_initPotential_eq_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t heq.symm with
      ⟨hτ0, hev0⟩ | hev_gt
    · rw [hτ0, intervalIntegral.integral_same, neg_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev0] with z hz
      rw [massPotential_of_pos_of_le hz.1 hz.2.1, hz.2.2, intervalIntegral.integral_same]
    · exact hbranch_gt hev_gt
  · refine hbranch_gt ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with z hz
    refine ⟨hz.1, ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd t hz.1.le hx.le hz.2.le).trans_lt hlt).trans_le
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.2.le)⟩

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
/-- Spatial left limit at `x ≤ 0`: since `massPotential` is constant on `(-∞, 0]`,
`Tendsto (massPotential · t) (𝓝[<] x) (𝓝 (massPotential x t))` holds for all `x ≤ 0`. -/
theorem tendsto_massPotential_nhdsLT_of_nonpos {x t : ℝ} (hx : x ≤ 0) :
    Tendsto (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (massPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [massPotential_of_nonpos hx]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (massPotential_of_nonpos (hz.le.trans hx) t).symm

/-- When `ρ₀` is integrable on `(0, ∞)`, `massPotential x t → ∫ η in Ioi 0, ρ₀ η` as `x → +∞`
for every `t ≥ 0`. -/
theorem tendsto_massPotential_atTop {t : ℝ} (ht : 0 ≤ t)
    (hρ₀_int : IntegrableOn ρ₀ (Set.Ioi 0) volume) :
    Tendsto (fun x ↦ massPotential ρ₀ u₀ ρ_b u_b x t) atTop
      (𝓝 (∫ η in Set.Ioi (0 : ℝ), ρ₀ η)) := by
  rcases exists_pos_ub_le hub_bdd with ⟨M_b, hM_b, hub_le⟩
  have hlim_prim : Tendsto (fun y ↦ ∫ η in (0 : ℝ)..y, ρ₀ η) atTop
      (𝓝 (∫ η in Set.Ioi (0 : ℝ), ρ₀ η)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hρ₀_int tendsto_id
  have hcomp := hlim_prim.comp (tendsto_yMin_atTop hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t)
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 (t * M_b))] with x hx
  have hx_pos : 0 < x := (le_max_left 0 (t * M_b)).trans_lt hx
  have hG0 := (bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hM_b hub_le ht ((le_max_right 0 (t * M_b)).trans hx.le)).1
  have hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t :=
    hG0 ▸ initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  exact (massPotential_of_pos_of_le hx_pos hle).symm

end MassPotentialProperties

end Papers.arxiv_2104_10537
