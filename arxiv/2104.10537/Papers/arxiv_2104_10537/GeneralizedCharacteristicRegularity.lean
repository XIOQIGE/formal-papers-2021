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

public import Papers.arxiv_2104_10537.GeneralizedCharacteristicDefs

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Regularity of Generalized Characteristic Curves

Proves unconditional global `velocitySupBound u₀ u_b`-Lipschitz continuity in time on `ℝ` for
`initCharCurve` (all `η : ℝ`) and `bdryCharCurve` (all `ξ ≥ 0`), spatial coercivity/growth bounds,
joint Borel measurability on `ℝ × ℝ`, and measurability of `velocity` composed with the
generalized characteristic curves (`arXiv:2104.10537v1`, Lemma ``) under
standard Lean axioms.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Potential Comparison Helpers Across Characteristic Speed Bounds -/

section CharacteristicRegularity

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

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd in
private lemma initPotential_shift_right {x₁ t₁ x₂ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hstep : velocitySupBound u₀ u_b * (t₂ - t₁) ≤ x₂ - x₁) :
    initPotential ρ₀ u₀ x₂ t₂ ≤ initPotential ρ₀ u₀ x₁ t₁ ∧
      (velocitySupBound u₀ u_b * (t₂ - t₁) < x₂ - x₁ → yMin ρ₀ u₀ x₁ t₁ ≤ yMin ρ₀ u₀ x₂ t₂) := by
  have hu₀_le := (velocitySupBound_spec hu₀_bdd hub_bdd).2.1
  let y₁ := yMin ρ₀ u₀ x₁ t₁
  let y₂ := yMin ρ₀ u₀ x₂ t₂
  have hy₁0 : 0 ≤ y₁ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁
  have hy₂0 : 0 ≤ y₂ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
  have hF_le : initPotential ρ₀ u₀ x₂ t₂ ≤ initPotential ρ₀ u₀ x₁ t₁ := by
    have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁0 x₂ t₂
    have h2 := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁
    have hsub : initPotentialFun ρ₀ u₀ y₁ x₂ t₂ - initPotentialFun ρ₀ u₀ y₁ x₁ t₁ =
        (t₂ - t₁) * (∫ η in (0 : ℝ)..y₁, u₀ η * ρ₀ η) -
          (x₂ - x₁) * ∫ η in (0 : ℝ)..y₁, ρ₀ η := by
      have hs := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁0 x₂ x₁ t₂
      have htt := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁0 x₁ t₂ t₁
      linarith
    have hint_le : (t₂ - t₁) * (∫ η in (0 : ℝ)..y₁, u₀ η * ρ₀ η) ≤
        (x₂ - x₁) * ∫ η in (0 : ℝ)..y₁, ρ₀ η := by
      have hV := intervalIntegral.integral_mono_on hy₁0
        ((intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁0).const_mul
          (t₂ - t₁))
        ((intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₁0).const_mul (x₂ - x₁))
        fun η hη ↦ by
          have hu_le : u₀ η ≤ velocitySupBound u₀ u_b := (abs_le.mp (hu₀_le η hη.1)).2
          have h1' : (t₂ - t₁) * u₀ η ≤ x₂ - x₁ := by
            nlinarith [mul_le_mul_of_nonneg_left hu_le (sub_nonneg.mpr ht)]
          simpa [Pi.mul_apply, mul_assoc] using mul_le_mul_of_nonneg_right h1' (hρ₀_pos η hη.1).le
      simpa [intervalIntegral.integral_const_mul, mul_assoc] using hV
    linarith
  refine ⟨hF_le, fun hstrict ↦ ?_⟩
  by_contra! hy_lt
  have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁0 x₂ t₂
  have h2 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂0 x₁ t₁
  have hF1 := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t₁
  have hF2 := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
  have hd₁ : initPotentialFun ρ₀ u₀ y₁ x₁ t₁ - initPotentialFun ρ₀ u₀ y₂ x₁ t₁ =
      ∫ η in y₂..y₁, (t₁ * u₀ η + η - x₁) * ρ₀ η :=
    initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂0 hy₁0 x₁ t₁
  have hd₂ : initPotentialFun ρ₀ u₀ y₁ x₂ t₂ - initPotentialFun ρ₀ u₀ y₂ x₂ t₂ =
      ∫ η in y₂..y₁, (t₂ * u₀ η + η - x₂) * ρ₀ η :=
    initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂0 hy₁0 x₂ t₂
  have hi_neg : ∫ η in y₂..y₁, ((t₂ - t₁) * u₀ η - (x₂ - x₁)) * ρ₀ η < 0 := by
    rw [intervalIntegral.integral_of_le hy_lt.le]
    have hε : 0 < (x₂ - x₁) - velocitySupBound u₀ u_b * (t₂ - t₁) := sub_pos.mpr hstrict
    have hneg_fn : ∀ η ∈ Set.Icc y₂ y₁,
        ((t₂ - t₁) * u₀ η - (x₂ - x₁)) * ρ₀ η < 0 := fun η hη ↦ by
      have hu_le : u₀ η ≤ velocitySupBound u₀ u_b :=
        (abs_le.mp (hu₀_le η (hy₂0.trans hη.1))).2
      have hlin : (t₂ - t₁) * u₀ η - (x₂ - x₁) < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hu_le (sub_nonneg.mpr ht)]
      exact mul_neg_of_neg_of_pos hlin (hρ₀_pos η (hy₂0.trans hη.1))
    rw [← neg_pos, ← MeasureTheory.integral_neg,
      MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hs : Set.Ioo y₂ y₁ ⊆
          Function.support (fun η ↦ -(((t₂ - t₁) * u₀ η - (x₂ - x₁)) * ρ₀ η)) ∩
          Set.Ioc y₂ y₁ := fun η hη ↦
        ⟨neg_ne_zero.mpr (hneg_fn η ⟨hη.1.le, hη.2.le⟩).ne, hη.1, hη.2.le⟩
      exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using hy_lt) (measure_mono hs)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact neg_nonneg.mpr (hneg_fn η ⟨hη.1.le, hη.2⟩).le
    · have hi1 := ((intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
          x₂ t₂ hy₂0 hy₁0).sub
          (intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
            x₁ t₁ hy₂0 hy₁0)).neg
      refine hi1.1.congr_fun (fun η _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioc
  have heq_sub : ∫ η in y₂..y₁, ((t₂ - t₁) * u₀ η - (x₂ - x₁)) * ρ₀ η =
      (initPotentialFun ρ₀ u₀ y₁ x₂ t₂ - initPotentialFun ρ₀ u₀ y₂ x₂ t₂) -
        (initPotentialFun ρ₀ u₀ y₁ x₁ t₁ - initPotentialFun ρ₀ u₀ y₂ x₁ t₁) := by
    rw [hd₂, hd₁, ← intervalIntegral.integral_sub
      (intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x₂ t₂ hy₂0 hy₁0)
      (intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x₁ t₁ hy₂0 hy₁0)]
    exact intervalIntegral.integral_congr fun η _ ↦ by ring
  linarith

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd in
private lemma bdryPotential_shift_right {x₁ t₁ x₂ t₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht : t₁ ≤ t₂) (hstep : velocitySupBound u₀ u_b * (t₂ - t₁) ≤ x₂ - x₁) :
    bdryPotential ρ_b u_b x₁ t₁ ≤ bdryPotential ρ_b u_b x₂ t₂ ∧
      (velocitySupBound u₀ u_b * (t₂ - t₁) < x₂ - x₁ →
        tauMin ρ_b u_b x₂ t₂ ≤ tauMin ρ_b u_b x₁ t₁) := by
  have hub_le := (velocitySupBound_spec hu₀_bdd hub_bdd).2.2
  let τ₁ := tauMin ρ_b u_b x₁ t₁
  let τ₂ := tauMin ρ_b u_b x₂ t₂
  have hτ₁0 : 0 ≤ τ₁ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁
  have hτ₂0 : 0 ≤ τ₂ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
  have hG_le : bdryPotential ρ_b u_b x₁ t₁ ≤ bdryPotential ρ_b u_b x₂ t₂ := by
    have h1 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hτ₂0 t₁
    have h2 := bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
    have hsub : bdryPotentialFun ρ_b u_b τ₂ x₂ t₂ - bdryPotentialFun ρ_b u_b τ₂ x₁ t₁ =
        (x₂ - x₁) * (∫ η in (0 : ℝ)..τ₂, ρ_b η * u_b η) -
          (t₂ - t₁) * ∫ η in (0 : ℝ)..τ₂, ρ_b η * u_b η ^ 2 := by
      have hs := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0 x₂ x₁ t₂
      have htt := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0 x₁ t₂ t₁
      linarith
    have hint_ge : (t₂ - t₁) * (∫ η in (0 : ℝ)..τ₂, ρ_b η * u_b η ^ 2) ≤
        (x₂ - x₁) * ∫ η in (0 : ℝ)..τ₂, ρ_b η * u_b η := by
      have hV := intervalIntegral.integral_mono_on hτ₂0
        ((intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0).const_mul
          (t₂ - t₁))
        ((intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0).const_mul
          (x₂ - x₁))
        fun η hη ↦ by
          have hub := hub_le η hη.1
          have h1' : (t₂ - t₁) * u_b η ≤ x₂ - x₁ := by
            nlinarith [mul_le_mul_of_nonneg_left hub (sub_nonneg.mpr ht)]
          have h2' := mul_le_mul_of_nonneg_right h1'
            (mul_pos (hρb_pos η hη.1) (hub_pos η hη.1)).le
          linarith
      simpa [intervalIntegral.integral_const_mul, mul_assoc] using hV
    linarith
  refine ⟨hG_le, fun hstrict ↦ ?_⟩
  by_contra! hτ_lt
  have h1 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hτ₂0 t₁
  have h2 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ₁0 t₂
  have hG1 := bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ t₁
  have hG2 := bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
  have hd₁ : bdryPotentialFun ρ_b u_b τ₂ x₁ t₁ - bdryPotentialFun ρ_b u_b τ₁ x₁ t₁ =
      ∫ η in τ₁..τ₂, (x₁ - u_b η * (t₁ - η)) * ρ_b η * u_b η :=
    bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0 hτ₂0 x₁ t₁
  have hd₂ : bdryPotentialFun ρ_b u_b τ₂ x₂ t₂ - bdryPotentialFun ρ_b u_b τ₁ x₂ t₂ =
      ∫ η in τ₁..τ₂, (x₂ - u_b η * (t₂ - η)) * ρ_b η * u_b η :=
    bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0 hτ₂0 x₂ t₂
  have hi_pos : 0 < ∫ η in τ₁..τ₂, ((x₂ - x₁) - (t₂ - t₁) * u_b η) * (ρ_b η * u_b η) := by
    rw [intervalIntegral.integral_of_le hτ_lt.le]
    have hpos_fn : ∀ η ∈ Set.Icc τ₁ τ₂,
        0 < ((x₂ - x₁) - (t₂ - t₁) * u_b η) * (ρ_b η * u_b η) := fun η hη ↦ by
      have hub := hub_le η (hτ₁0.trans hη.1)
      have hlin : 0 < (x₂ - x₁) - (t₂ - t₁) * u_b η := by
        nlinarith [mul_le_mul_of_nonneg_left hub (sub_nonneg.mpr ht)]
      exact mul_pos hlin (mul_pos (hρb_pos η (hτ₁0.trans hη.1)) (hub_pos η (hτ₁0.trans hη.1)))
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hs : Set.Ioo τ₁ τ₂ ⊆ Function.support
          (fun η ↦ ((x₂ - x₁) - (t₂ - t₁) * u_b η) * (ρ_b η * u_b η)) ∩ Set.Ioc τ₁ τ₂ :=
        fun η hη ↦ ⟨(hpos_fn η ⟨hη.1.le, hη.2.le⟩).ne', hη.1, hη.2.le⟩
      exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using hτ_lt) (measure_mono hs)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact (hpos_fn η ⟨hη.1.le, hη.2⟩).le
    · have hi1 := (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd
          x₂ t₂ hτ₁0 hτ₂0).sub
          (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd
            x₁ t₁ hτ₁0 hτ₂0)
      refine hi1.1.congr_fun (fun η _ ↦ by ring) measurableSet_Ioc
  have heq_sub : ∫ η in τ₁..τ₂, ((x₂ - x₁) - (t₂ - t₁) * u_b η) * (ρ_b η * u_b η) =
      (bdryPotentialFun ρ_b u_b τ₂ x₂ t₂ - bdryPotentialFun ρ_b u_b τ₁ x₂ t₂) -
        (bdryPotentialFun ρ_b u_b τ₂ x₁ t₁ - bdryPotentialFun ρ_b u_b τ₁ x₁ t₁) := by
    rw [hd₂, hd₁, ← intervalIntegral.integral_sub
      (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x₂ t₂ hτ₁0 hτ₂0)
      (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x₁ t₁ hτ₁0 hτ₂0)]
    exact intervalIntegral.integral_congr fun η _ ↦ by ring
  linarith

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd in
private lemma initPotential_shift_left {x₁ t₁ x₂ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hstep : velocitySupBound u₀ u_b * (t₂ - t₁) ≤ x₁ - x₂) :
    initPotential ρ₀ u₀ x₁ t₁ ≤ initPotential ρ₀ u₀ x₂ t₂ := by
  have hu₀_le := (velocitySupBound_spec hu₀_bdd hub_bdd).2.1
  let y₂ := yMin ρ₀ u₀ x₂ t₂
  have hy₂0 : 0 ≤ y₂ := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
  have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂0 x₁ t₁
  have h2 := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
  have hsub : initPotentialFun ρ₀ u₀ y₂ x₂ t₂ - initPotentialFun ρ₀ u₀ y₂ x₁ t₁ =
      (t₂ - t₁) * (∫ η in (0 : ℝ)..y₂, u₀ η * ρ₀ η) +
        (x₁ - x₂) * ∫ η in (0 : ℝ)..y₂, ρ₀ η := by
    have hs := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂0 x₂ x₁ t₂
    have htt := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂0 x₁ t₂ t₁
    linarith
  have hint_nn : 0 ≤ (t₂ - t₁) * (∫ η in (0 : ℝ)..y₂, u₀ η * ρ₀ η) +
      (x₁ - x₂) * ∫ η in (0 : ℝ)..y₂, ρ₀ η := by
    have hV : 0 ≤ ∫ η in (0 : ℝ)..y₂, ((t₂ - t₁) * u₀ η + (x₁ - x₂)) * ρ₀ η := by
      refine intervalIntegral.integral_nonneg hy₂0 fun η hη ↦ ?_
      have hu_lo : -(velocitySupBound u₀ u_b) ≤ u₀ η := (abs_le.mp (hu₀_le η hη.1)).1
      have hlin : 0 ≤ (t₂ - t₁) * u₀ η + (x₁ - x₂) := by
        nlinarith [mul_le_mul_of_nonneg_left hu_lo (sub_nonneg.mpr ht)]
      exact mul_nonneg hlin (hρ₀_pos η hη.1).le
    have heq : (∫ η in (0 : ℝ)..y₂, ((t₂ - t₁) * u₀ η + (x₁ - x₂)) * ρ₀ η) =
        (t₂ - t₁) * (∫ η in (0 : ℝ)..y₂, u₀ η * ρ₀ η) +
          (x₁ - x₂) * ∫ η in (0 : ℝ)..y₂, ρ₀ η := by
      have hi1 := (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
        hy₂0).const_mul (t₂ - t₁)
      have hi2 := (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₂0).const_mul (x₁ - x₂)
      have hcongr : (fun η ↦ ((t₂ - t₁) * u₀ η + (x₁ - x₂)) * ρ₀ η) =
          fun η ↦ (t₂ - t₁) * (u₀ * ρ₀) η + (x₁ - x₂) * ρ₀ η := by
        ext η; dsimp only [Pi.mul_apply]; ring
      rw [hcongr, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    linarith
  linarith

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
private lemma bdryPotential_shift_left {x₁ t₁ x₂ t₂ : ℝ} (hx₂ : 0 ≤ x₂) (hxx : x₂ ≤ x₁)
    (ht : t₁ ≤ t₂) :
    bdryPotential ρ_b u_b x₂ t₂ ≤ bdryPotential ρ_b u_b x₁ t₁ := by
  let τ₁ := tauMin ρ_b u_b x₁ t₁
  have hτ₁0 : 0 ≤ τ₁ :=
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hx₂.trans hxx) t₁
  have h1 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ₁0 t₂
  have h2 := bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (hx₂.trans hxx) t₁
  have hsub : bdryPotentialFun ρ_b u_b τ₁ x₂ t₂ - bdryPotentialFun ρ_b u_b τ₁ x₁ t₁ =
      -((x₁ - x₂) * (∫ η in (0 : ℝ)..τ₁, ρ_b η * u_b η) +
        (t₂ - t₁) * ∫ η in (0 : ℝ)..τ₁, ρ_b η * u_b η ^ 2) := by
    have hs := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0 x₂ x₁ t₂
    have htt := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0 x₁ t₂ t₁
    linarith
  have hnn1 := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl hτ₁0
  have hnn2 : 0 ≤ ∫ η in (0 : ℝ)..τ₁, ρ_b η * u_b η ^ 2 :=
    intervalIntegral.integral_nonneg hτ₁0 fun η hη ↦
      mul_nonneg (hρb_pos η hη.1).le (sq_nonneg _)
  nlinarith

private lemma initPotential_le_bdryPotential_ray_nonneg {x₂ t₂ y x' t' : ℝ}
    (hx₂ : 0 ≤ x₂) (hy : y ∈ initArgmin ρ₀ u₀ x₂ t₂)
    (hFG : initPotential ρ₀ u₀ x₂ t₂ ≤ bdryPotential ρ_b u_b x₂ t₂)
    (hseg : (x', t') ∈ segment ℝ (y, (0 : ℝ)) (x₂, t₂)) :
    initPotential ρ₀ u₀ x' t' ≤ bdryPotential ρ_b u_b x' t' := by
  have hy0 : 0 ≤ y := hy.1
  rcases hseg with ⟨a, b, ha, hb, hab, hq⟩
  have hx'_eq : x' = a * y + b * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht'_eq : t' = b * t₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have hy_zero : initPotentialFun ρ₀ u₀ y y 0 ≤ 0 := by
    have hy0_eq := yMin_zero_time (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd hy0
    have hval := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd y 0
    rw [hy0_eq] at hval
    exact hval.trans_le (initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd y 0)
  have hF_le : initPotential ρ₀ u₀ x' t' ≤
      a * initPotentialFun ρ₀ u₀ y y 0 + b * initPotential ρ₀ u₀ x₂ t₂ := by
    have h1 := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy0 x' t'
    have haff : initPotentialFun ρ₀ u₀ y x' t' =
        a * initPotentialFun ρ₀ u₀ y y 0 + b * initPotential ρ₀ u₀ x₂ t₂ := by
      rw [← hy.2, initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 x' t',
        initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 y 0,
        initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 x₂ t₂, hx'_eq, ht'_eq]
      linarith [congrArg (· * ∫ η in (0 : ℝ)..y, η * ρ₀ η) hab]
    exact h1.trans_eq haff
  have hx'0 : 0 ≤ x' := by rw [hx'_eq]; positivity
  obtain ⟨τ', hτ'_def⟩ : ∃ τ', tauMin ρ_b u_b x' t' = τ' := ⟨_, rfl⟩
  have hτ'_mem : τ' ∈ bdryArgmin ρ_b u_b x' t' :=
    hτ'_def ▸ tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'0 t'
  have hG_aff : bdryPotential ρ_b u_b x' t' =
      a * bdryPotentialFun ρ_b u_b τ' y 0 + b * bdryPotentialFun ρ_b u_b τ' x₂ t₂ := by
    rw [← hτ'_mem.2, bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x' t',
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 y 0,
      bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ'_mem.1 x₂ t₂, hx'_eq, ht'_eq]
    linarith [congrArg (· * ∫ η in (0 : ℝ)..τ', η * ρ_b η * u_b η ^ 2) hab]
  have hG0 : 0 ≤ bdryPotentialFun ρ_b u_b τ' y 0 := by
    have hle := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy0 hτ'_mem.1 0
    rwa [bdryPotential_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hy0] at hle
  have hG2 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ'_mem.1 t₂
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hy_zero, mul_nonneg ha hG0,
    mul_le_mul_of_nonneg_left hFG hb, mul_le_mul_of_nonneg_left hG2 hb]

/-! ### 2. Unconditional Time-Lipschitz Continuity and Spatial Growth Bounds -/

/-- Unconditional upper spatial bound for `initCharCurve` (`t ≥ 0`):
`X(η, t) ≤ max 0 η + velocitySupBound u₀ u_b * t`. -/
theorem initCharCurve_le_max_add_mul (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t ≤ max 0 η + velocitySupBound u₀ u_b * t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  rw [initCharCurve_of_pos η ht_pos]
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_pos : 0 < velocitySupBound u₀ u_b :=
    zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1
  let V := velocitySupBound u₀ u_b
  have hx_mem : ∀ ε > 0, max 0 η + V * t + ε ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t := fun ε hε ↦ by
    let x := max 0 η + V * t + ε
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hMb : t * V ≤ x := by dsimp only [x, V]; linarith [le_max_left 0 η]
    have hG0 := (bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hV_pos hub_le ht_pos.le hMb).1
    have hF_le : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t :=
      hG0 ▸ initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hy_gt : η < yMin ρ₀ u₀ x t := by
      have hb := abs_sub_div_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hV_pos.le hx_pos.le ht_pos hu₀_le
        (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
      rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos] at hb
      have hy_lo : x - V * t ≤ yMin ρ₀ u₀ x t := by linarith [(abs_le.mp hb).2]
      dsimp only [x, V] at hy_lo ⊢
      linarith [le_max_right 0 η]
    exact mem_initUpperSet_iff.mpr ⟨hx_pos, hF_le, hy_gt⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hinf := csInf_le (bddBelow_initUpperSet η t) (hx_mem ε hε)
  rw [← initCharRight_def] at hinf
  dsimp only [V] at hinf
  linarith

/-- Unconditional lower spatial bound for `initCharCurve` (`t ≥ 0`):
`η - velocitySupBound u₀ u_b * t ≤ X(η, t)`. -/
theorem sub_mul_le_initCharCurve (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    η - velocitySupBound u₀ u_b * t ≤ initCharCurve ρ₀ u₀ ρ_b u_b η t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [initCharCurve_zero, mul_zero, sub_zero]; exact le_max_right 0 η
  rw [initCharCurve_of_pos η ht_pos, initCharRight_def]
  obtain ⟨_, hu₀_le, _⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_pos : 0 < velocitySupBound u₀ u_b :=
    zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1
  refine le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd η ht_pos.le) fun x hx ↦ ?_
  have hx' := mem_initUpperSet_iff.mp hx
  have hb := abs_sub_div_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hV_pos.le hx'.1.le ht_pos hu₀_le
    (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
  rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos] at hb
  linarith [(abs_le.mp hb).1, hx'.2.2]

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd in
/-- Unconditional upper spatial bound for `bdryCharCurve` (`0 ≤ ξ ≤ t`):
`Y(ξ, t) ≤ velocitySupBound u₀ u_b * (t - ξ)`. -/
theorem bdryCharCurve_le_mul_sub {ξ t : ℝ} (hξ : 0 ≤ ξ) (hξt : ξ ≤ t) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ≤ velocitySupBound u₀ u_b * (t - ξ) := by
  rcases hξt.eq_or_lt with rfl | hlt
  · simp
  rw [bdryCharCurve_of_lt hlt, bdryCharLeft_def]
  have hV_pos : 0 < velocitySupBound u₀ u_b :=
    zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hub_le := (velocitySupBound_spec hu₀_bdd hub_bdd).2.2
  let V := velocitySupBound u₀ u_b
  rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact mul_nonneg hV_pos.le (sub_nonneg.mpr hlt.le)
  refine csSup_le hne fun x hx ↦ ?_
  have hx' := mem_bdryLowerSet_iff.mp hx
  have hτ_pos : 0 < tauMax ρ_b u_b x t :=
    hξ.trans_lt (hx'.2.2.trans_le (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx'.1 t))
  have hτ_le_div : tauMax ρ_b u_b x t ≤ t - x / V := by
    by_contra! hgt
    have h1 := bdryPotentialFun_max_sub_div_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hV_pos hub_le hx'.1 (max_lt hτ_pos hgt)
    have h2 := bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'.1 t
    have h3 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'.1
      (le_max_left 0 (t - x / V)) t
    linarith
  have hx_le : x ≤ V * (t - tauMax ρ_b u_b x t) := by
    have hdiv := (div_le_iff₀ hV_pos).mp (by linarith : x / V ≤ t - tauMax ρ_b u_b x t)
    linarith
  have hτ_gt : ξ < tauMax ρ_b u_b x t :=
    hx'.2.2.trans_le (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'.1 t)
  nlinarith

/-- Unconditional global `velocitySupBound u₀ u_b`-Lipschitz continuity in time of
`initCharCurve ρ₀ u₀ ρ_b u_b η` on `ℝ` for every `η : ℝ`. -/
theorem lipschitzWith_initCharCurve_time (η : ℝ) :
    LipschitzWith (Real.toNNReal (velocitySupBound u₀ u_b))
      (initCharCurve ρ₀ u₀ ρ_b u_b η) := by
  have hV_nn : 0 ≤ velocitySupBound u₀ u_b :=
    zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hV_pos : 0 < velocitySupBound u₀ u_b :=
    zero_lt_one.trans_le (velocitySupBound_spec hu₀_bdd hub_bdd).1
  let V := velocitySupBound u₀ u_b
  have hmono_bound : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      |initCharCurve ρ₀ u₀ ρ_b u_b η t₂ - initCharCurve ρ₀ u₀ ρ_b u_b η t₁| ≤
        V * (t₂ - t₁) := fun {t₁ t₂} ht₁ h12 ↦ by
    rcases h12.eq_or_lt with rfl | ht_lt; · simp
    have hup : initCharCurve ρ₀ u₀ ρ_b u_b η t₂ ≤
        initCharCurve ρ₀ u₀ ρ_b u_b η t₁ + V * (t₂ - t₁) := by
      have ht₂_pos : 0 < t₂ := ht₁.trans_lt ht_lt
      rcases ht₁.eq_or_lt with rfl | ht₁_pos
      · have hle := initCharCurve_le_max_add_mul hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht₂_pos.le
        rw [initCharCurve_zero, sub_zero]
        exact hle
      · rw [initCharCurve_of_pos η ht₂_pos, initCharCurve_of_pos η ht₁_pos]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨x₁, hx₁_mem, hx₁_lt⟩ := (csInf_lt_iff (bddBelow_initUpperSet η t₁)
          (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
            hρb_pos hub_pos hρb_bdd hub_bdd η ht₁)).mp
          (lt_add_of_pos_right _ (half_pos hε))
        have hx₁' := mem_initUpperSet_iff.mp hx₁_mem
        let x₂ := x₁ + V * (t₂ - t₁) + ε / 2
        have hx₂_pos : 0 < x₂ := by
          dsimp only [x₂, V]
          linarith [hx₁'.1, mul_pos hV_pos (sub_pos.mpr ht_lt), half_pos hε]
        have hshift := initPotential_shift_right hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hub_bdd (x₁ := x₁) (x₂ := x₂) ht_lt.le (by dsimp only [x₂, V]; linarith)
        have hGshift := bdryPotential_shift_right hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd hx₁'.1.le hx₂_pos.le ht_lt.le (by dsimp only [x₂, V]; linarith)
        have hx₂_mem : x₂ ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t₂ := mem_initUpperSet_iff.mpr
          ⟨hx₂_pos, hshift.1.trans (hx₁'.2.1.trans hGshift.1),
            hx₁'.2.2.trans_le (hshift.2 (by dsimp only [x₂, V]; linarith))⟩
        have hinf := csInf_le (bddBelow_initUpperSet η t₂) hx₂_mem
        rw [← initCharRight_def] at hinf hx₁_lt
        dsimp only [x₂] at hinf
        linarith
    have hlo : initCharCurve ρ₀ u₀ ρ_b u_b η t₁ ≤
        initCharCurve ρ₀ u₀ ρ_b u_b η t₂ + V * (t₂ - t₁) := by
      have ht₂_pos : 0 < t₂ := ht₁.trans_lt ht_lt
      rcases ht₁.eq_or_lt with rfl | ht₁_pos
      · have hsub := sub_mul_le_initCharCurve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η ht₂_pos.le
        have hnn := initCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) η t₂
        rw [initCharCurve_zero, sub_zero, max_le_iff]
        exact ⟨add_nonneg hnn (mul_nonneg hV_nn ht₂_pos.le), by linarith⟩
      · rw [initCharCurve_of_pos η ht₂_pos, initCharCurve_of_pos η ht₁_pos]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨x₂, hx₂_mem, hx₂_lt⟩ := (csInf_lt_iff (bddBelow_initUpperSet η t₂)
          (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
            hρb_pos hub_pos hρb_bdd hub_bdd η ht₂_pos.le)).mp
          (lt_add_of_pos_right _ hε)
        have hx₂' := mem_initUpperSet_iff.mp hx₂_mem
        let c := t₁ / t₂
        have hc_pos : 0 < c := div_pos ht₁_pos ht₂_pos
        have hc1 : 0 < 1 - c := sub_pos.mpr ((div_lt_one ht₂_pos).mpr ht_lt)
        have hct : c * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
        let y₂ := yMin ρ₀ u₀ x₂ t₂
        have hy₂_mem := yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂
        have hy₂0 : 0 ≤ y₂ := hy₂_mem.1
        let x₁' := (1 - c) * y₂ + c * x₂
        have hx₁'_pos : 0 < x₁' := by
          dsimp only [x₁']
          nlinarith [mul_nonneg hc1.le hy₂0, mul_pos hc_pos hx₂'.1]
        have hseg : (x₁', t₁) ∈ segment ℝ (y₂, (0 : ℝ)) (x₂, t₂) :=
          ⟨1 - c, c, hc1.le, hc_pos.le, sub_add_cancel 1 c, by
            ext <;> simp [Prod.smul_mk, smul_eq_mul, x₁', hct]⟩
        have hym := yMin_eq_along_segment hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂_mem hseg
          (fun h ↦ ht_lt.ne (Prod.ext_iff.mp h).2)
        have hFG := initPotential_le_bdryPotential_ray_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂'.1.le hy₂_mem
          hx₂'.2.1 hseg
        have hx₁'_mem : x₁' ∈ initUpperSet ρ₀ u₀ ρ_b u_b η t₁ :=
          mem_initUpperSet_iff.mpr ⟨hx₁'_pos, hFG, hym.symm ▸ hx₂'.2.2⟩
        have hy_diff : y₂ - x₂ ≤ V * t₂ := by
          have hb := abs_sub_div_le_of_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hV_pos.le hx₂'.1.le ht₂_pos (velocitySupBound_spec hu₀_bdd hub_bdd).2.1 hy₂_mem
          rw [abs_div, abs_of_pos ht₂_pos, div_le_iff₀ ht₂_pos] at hb
          exact (abs_le.mp (abs_sub_comm x₂ y₂ ▸ hb)).2
        have hx₁'_le : x₁' ≤ x₂ + V * (t₂ - t₁) := by
          dsimp only [x₁']
          have hid : (1 - c) * y₂ + c * x₂ - x₂ = (1 - c) * (y₂ - x₂) := by ring
          have hc_eq : (1 - c) * (V * t₂) = V * (t₂ - t₁) := by
            dsimp only [c]; field_simp [ht₂_pos.ne']
          nlinarith [mul_le_mul_of_nonneg_left hy_diff hc1.le]
        have hinf := csInf_le (bddBelow_initUpperSet η t₁) hx₁'_mem
        rw [← initCharRight_def] at hinf hx₂_lt
        linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rw [Real.coe_toNNReal _ hV_nn, Real.dist_eq, Real.dist_eq]
  rcases le_total t₁ t₂ with hle | hge
  · rw [abs_sub_comm (initCharCurve ρ₀ u₀ ρ_b u_b η t₁), abs_sub_comm t₁ t₂,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    rcases le_total t₂ 0 with ht₂ | ht₂
    · rw [initCharCurve_of_nonpos η (hle.trans ht₂), initCharCurve_of_nonpos η ht₂, sub_self,
        abs_zero]
      exact mul_nonneg hV_nn (sub_nonneg.mpr hle)
    · rcases le_total t₁ 0 with ht₁ | ht₁
      · rw [initCharCurve_of_nonpos η ht₁, ← initCharCurve_zero (ρ₀ := ρ₀) (u₀ := u₀)
          (ρ_b := ρ_b) (u_b := u_b) η]
        exact (hmono_bound le_rfl ht₂).trans
          (mul_le_mul_of_nonneg_left (by linarith) hV_nn)
      · exact hmono_bound ht₁ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    rcases le_total t₁ 0 with ht₁ | ht₁
    · rw [initCharCurve_of_nonpos η (hge.trans ht₁), initCharCurve_of_nonpos η ht₁, sub_self,
        abs_zero]
      exact mul_nonneg hV_nn (sub_nonneg.mpr hge)
    · rcases le_total t₂ 0 with ht₂ | ht₂
      · rw [initCharCurve_of_nonpos η ht₂, ← initCharCurve_zero (ρ₀ := ρ₀) (u₀ := u₀)
          (ρ_b := ρ_b) (u_b := u_b) η]
        exact (hmono_bound le_rfl ht₁).trans
          (mul_le_mul_of_nonneg_left (by linarith) hV_nn)
      · exact hmono_bound ht₂ hge

/-- Unconditional global `velocitySupBound u₀ u_b`-Lipschitz continuity in time of
`bdryCharCurve ρ₀ u₀ ρ_b u_b ξ` on `ℝ` for every `ξ ≥ 0`. -/
theorem lipschitzWith_bdryCharCurve_time {ξ : ℝ} (hξ : 0 ≤ ξ) :
    LipschitzWith (Real.toNNReal (velocitySupBound u₀ u_b))
      (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ) := by
  have hV_nn : 0 ≤ velocitySupBound u₀ u_b :=
    zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  let V := velocitySupBound u₀ u_b
  have hmono_bound : ∀ {t₁ t₂ : ℝ}, ξ ≤ t₁ → t₁ ≤ t₂ →
      |bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₂ - bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₁| ≤
        V * (t₂ - t₁) := fun {t₁ t₂} ht₁ h12 ↦ by
    rcases h12.eq_or_lt with rfl | ht_lt; · simp
    have ht₂_gt : ξ < t₂ := ht₁.trans_lt ht_lt
    have hup : bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₂ ≤
        bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₁ + V * (t₂ - t₁) := by
      rcases ht₁.eq_or_lt with rfl | ht₁_gt
      · rw [bdryCharCurve_self]
        simpa [zero_add] using bdryCharCurve_le_mul_sub hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos
          hρb_bdd hub_bdd hξ ht₂_gt.le
      · rw [bdryCharCurve_of_lt ht₁_gt, bdryCharCurve_of_lt ht₂_gt]
        rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t₂).eq_empty_or_nonempty with hemp | hne
        · rw [bdryCharLeft_def, hemp, Real.sSup_empty]
          linarith [bdryCharLeft_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t₁,
            mul_nonneg hV_nn (sub_nonneg.mpr ht_lt.le)]
        conv_lhs => rw [bdryCharLeft_def]
        refine csSup_le hne fun x₂ hx₂ ↦ ?_
        have hx₂' := mem_bdryLowerSet_iff.mp hx₂
        rcases le_or_gt x₂ (V * (t₂ - t₁)) with hx₂_le | hx₂_gt
        · exact hx₂_le.trans (le_add_of_nonneg_left (bdryCharLeft_nonneg ξ t₁))
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let x₁ := x₂ - V * (t₂ - t₁) - min (ε / 2) ((x₂ - V * (t₂ - t₁)) / 2)
          have hδ_pos : 0 < min (ε / 2) ((x₂ - V * (t₂ - t₁)) / 2) :=
            lt_min (half_pos hε) (half_pos (sub_pos.mpr hx₂_gt))
          have hx₁_nn : 0 ≤ x₁ := by
            dsimp only [x₁]; linarith [min_le_right (ε / 2) ((x₂ - V * (t₂ - t₁)) / 2)]
          have hstep : V * (t₂ - t₁) < x₂ - x₁ := by dsimp only [x₁]; linarith
          have hF := initPotential_shift_right hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hub_bdd (x₁ := x₁) (x₂ := x₂) ht_lt.le hstep.le
          have hG := bdryPotential_shift_right hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
            hub_bdd hx₁_nn hx₂'.1 ht_lt.le hstep.le
          have hx₁_mem : x₁ ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t₁ := mem_bdryLowerSet_iff.mpr
            ⟨hx₁_nn, hG.1.trans (hx₂'.2.1.trans hF.1), hx₂'.2.2.trans_le (hG.2 hstep)⟩
          have hsup := le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ (hξ.trans ht₁_gt.le)) hx₁_mem
          rw [← bdryCharLeft_def] at hsup
          have hmin_le : min (ε / 2) ((x₂ - V * (t₂ - t₁)) / 2) ≤ ε :=
            (min_le_left _ _).trans (half_le_self hε.le)
          dsimp only [x₁] at hsup
          linarith
    have hlo : bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₁ ≤
        bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₂ + V * (t₂ - t₁) := by
      rcases ht₁.eq_or_lt with rfl | ht₁_gt
      · rw [bdryCharCurve_self]
        linarith [bdryCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t₂,
          mul_nonneg hV_nn (sub_nonneg.mpr ht_lt.le)]
      · rw [bdryCharCurve_of_lt ht₁_gt, bdryCharCurve_of_lt ht₂_gt, bdryCharLeft_def]
        rcases (bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t₁).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Real.sSup_empty]
          linarith [bdryCharLeft_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t₂,
            mul_nonneg hV_nn (sub_nonneg.mpr ht_lt.le)]
        refine csSup_le hne fun x₁ hx₁ ↦ ?_
        have hx₁' := mem_bdryLowerSet_iff.mp hx₁
        rcases le_or_gt x₁ (V * (t₂ - t₁)) with hx₁_le | hx₁_gt
        · exact hx₁_le.trans (le_add_of_nonneg_left (bdryCharLeft_nonneg ξ t₂))
        · let x₂ := x₁ - V * (t₂ - t₁)
          have hx₂_nn : 0 ≤ x₂ := sub_nonneg.mpr hx₁_gt.le
          have hF := initPotential_shift_left hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hub_bdd (x₁ := x₁) (x₂ := x₂) ht_lt.le (by dsimp only [x₂, V]; linarith)
          have hG := bdryPotential_shift_left hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
            (x₁ := x₁) (x₂ := x₂) hx₂_nn
            (by dsimp only [x₂]; linarith [mul_nonneg hV_nn (sub_nonneg.mpr ht_lt.le)])
            ht_lt.le
          have hτ := (hx₁'.2.2.trans_le (antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos
            hρb_bdd hub_bdd t₁ hx₂_nn hx₁'.1
            (by dsimp only [x₂]; linarith [mul_nonneg hV_nn (sub_nonneg.mpr ht_lt.le)]))).trans_le
            (monotone_tauMin_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_nn
              ht_lt.le)
          have hx₂_mem : x₂ ∈ bdryLowerSet ρ₀ u₀ ρ_b u_b ξ t₂ := mem_bdryLowerSet_iff.mpr
            ⟨hx₂_nn, hG.trans (hx₁'.2.1.trans hF), hτ⟩
          have hsup := le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ (hξ.trans ht₂_gt.le)) hx₂_mem
          rw [← bdryCharLeft_def] at hsup
          dsimp only [x₂] at hsup
          linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rw [Real.coe_toNNReal _ hV_nn, Real.dist_eq, Real.dist_eq]
  rcases le_total t₁ t₂ with hle | hge
  · rw [abs_sub_comm (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t₁), abs_sub_comm t₁ t₂,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    rcases le_total t₂ ξ with ht₂ | ht₂
    · rw [bdryCharCurve_of_le ξ (hle.trans ht₂), bdryCharCurve_of_le ξ ht₂, sub_self, abs_zero]
      exact mul_nonneg hV_nn (sub_nonneg.mpr hle)
    · rcases le_total t₁ ξ with ht₁ | ht₁
      · rw [bdryCharCurve_of_le ξ ht₁, ← bdryCharCurve_self ρ₀ u₀ ρ_b u_b ξ]
        exact (hmono_bound le_rfl ht₂).trans
          (mul_le_mul_of_nonneg_left (by linarith) hV_nn)
      · exact hmono_bound ht₁ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    rcases le_total t₁ ξ with ht₁ | ht₁
    · rw [bdryCharCurve_of_le ξ (hge.trans ht₁), bdryCharCurve_of_le ξ ht₁, sub_self, abs_zero]
      exact mul_nonneg hV_nn (sub_nonneg.mpr hge)
    · rcases le_total t₂ ξ with ht₂ | ht₂
      · rw [bdryCharCurve_of_le ξ ht₂, ← bdryCharCurve_self ρ₀ u₀ ρ_b u_b ξ]
        exact (hmono_bound le_rfl ht₁).trans
          (mul_le_mul_of_nonneg_left (by linarith) hV_nn)
      · exact hmono_bound ht₂ hge

/-! ### 3. Joint Borel Measurability of Generalized Characteristics and Composed Velocity -/

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd in
private lemma measurable_of_monotone_in_fst_continuous_in_snd (f : ℝ → ℝ → ℝ)
    (hmono : ∀ t : ℝ, Monotone fun x ↦ f x t)
    (hcont : ∀ x : ℝ, Continuous fun t ↦ f x t) :
    Measurable fun p : ℝ × ℝ ↦ f p.1 p.2 := by
  let dyad : ℕ → ℝ → ℝ := fun n t ↦ (⌊t * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n
  let fn : ℕ → ℝ × ℝ → ℝ := fun n p ↦ f p.1 (dyad n p.2)
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦ by
    have hpiece : ∀ k : ℤ, Measurable (fun p : ℝ × ℝ ↦ f p.1 ((k : ℝ) / (2 : ℝ) ^ n)) :=
      fun k ↦ (hmono ((k : ℝ) / (2 : ℝ) ^ n)).measurable.comp measurable_fst
    let S : ℤ → Set (ℝ × ℝ) := fun k ↦
      {p : ℝ × ℝ | (k : ℝ) ≤ p.2 * (2 : ℝ) ^ n ∧ p.2 * (2 : ℝ) ^ n < (k + 1 : ℝ)}
    have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k ↦
      (measurableSet_le measurable_const (measurable_snd.mul_const _)).inter
        (measurableSet_lt (measurable_snd.mul_const _) measurable_const)
    intro U hU
    have hpre : fn n ⁻¹' U =
        ⋃ k : ℤ, S k ∩ (fun p : ℝ × ℝ ↦ f p.1 ((k : ℝ) / (2 : ℝ) ^ n)) ⁻¹' U := by
      ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hp ↦ ⟨⌊p.2 * (2 : ℝ) ^ n⌋, ?_, ?_⟩, fun ⟨k, hkS, hkU⟩ ↦ ?_⟩
      · exact ⟨Int.floor_le _, Int.lt_floor_add_one (p.2 * (2 : ℝ) ^ n)⟩
      · exact hp
      · have hfl : ⌊p.2 * (2 : ℝ) ^ n⌋ = k :=
          Int.floor_eq_iff.mpr ⟨hkS.1, by simpa only [Int.cast_add, Int.cast_one] using hkS.2⟩
        simpa [fn, dyad, hfl] using hkU
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hS_meas k).inter (hpiece k hU)
  have hdyad_lim : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ dyad n t) atTop (𝓝 t) := fun t ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ t - ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((2 : ℝ)⁻¹)) (by norm_num) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards with n
      have hlt : t * (2 : ℝ) ^ n - 1 < (⌊t * (2 : ℝ) ^ n⌋ : ℝ) := Int.sub_one_lt_floor _
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      dsimp only [dyad]
      rw [le_div_iff₀ hpow, sub_mul, inv_pow, inv_mul_cancel₀ hpow.ne']
      exact hlt.le
    · filter_upwards with n
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      dsimp only [dyad]
      rw [div_le_iff₀ hpow]
      exact Int.floor_le _
  exact measurable_of_tendsto_metrizable hfn_meas
    (tendsto_pi_nhds.mpr fun p ↦ (hcont p.1).tendsto p.2 |>.comp (hdyad_lim p.2))

/-- Joint Borel measurability of `(η, t) ↦ initCharCurve ρ₀ u₀ ρ_b u_b η t` on `ℝ × ℝ`. -/
theorem measurable_initCharCurve_prod :
    Measurable fun p : ℝ × ℝ ↦ initCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2 := by
  refine measurable_of_monotone_in_fst_continuous_in_snd _ (fun t ↦ ?_) (fun η ↦ ?_)
  · rcases le_or_gt 0 t with ht | ht
    · exact monotone_initCharCurve_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
    · intro η₁ η₂ hη
      dsimp only
      rw [initCharCurve_of_nonpos η₁ ht.le, initCharCurve_of_nonpos η₂ ht.le]
      exact max_le_max_left 0 hη
  · exact (lipschitzWith_initCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η).continuous

/-- Joint Borel measurability on `ℝ × ℝ` of `(ξ, t) ↦ if 0 ≤ ξ then bdryCharCurve ξ t else 0`. -/
theorem measurable_ite_bdryCharCurve_prod :
    Measurable fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then bdryCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2 else 0 := by
  have h1 : Measurable fun p : ℝ × ℝ ↦
      -bdryCharCurve ρ₀ u₀ ρ_b u_b (max 0 p.1) (max 0 p.2) := by
    refine measurable_of_monotone_in_fst_continuous_in_snd
      (fun ξ t ↦ -bdryCharCurve ρ₀ u₀ ρ_b u_b (max 0 ξ) (max 0 t))
      (fun t ξ₁ ξ₂ hξ ↦ ?_) (fun ξ ↦ ?_)
    · dsimp only
      rw [neg_le_neg_iff]
      exact antitone_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 t) (max_le_max_left 0 hξ)
    · exact ((lipschitzWith_bdryCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 ξ)).continuous.comp
        (continuous_const.max continuous_id)).neg
  have heq : (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then bdryCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2 else 0) =
      fun p : ℝ × ℝ ↦
        if 0 ≤ p.1 ∧ 0 ≤ p.2 then
          -(-bdryCharCurve ρ₀ u₀ ρ_b u_b (max 0 p.1) (max 0 p.2))
        else 0 := by
    ext ⟨ξ, t⟩
    by_cases hξ : 0 ≤ ξ <;> by_cases ht : 0 ≤ t
    · simp [hξ, ht]
    · simp only [hξ, ht, and_false, ↓reduceIte]
      exact bdryCharCurve_of_le ξ ((not_le.mp ht).le.trans hξ)
    · simp [hξ, ht]
    · simp [hξ, ht]
  rw [heq]
  exact Measurable.ite
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd))
    h1.neg measurable_const

/-- Measurability of `η ↦ initCharCurve ρ₀ u₀ ρ_b u_b η t` for every `t : ℝ`. -/
theorem measurable_initCharCurve_space (t : ℝ) :
    Measurable fun η ↦ initCharCurve ρ₀ u₀ ρ_b u_b η t :=
  (measurable_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `ξ ↦ if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t else 0`
for every `t : ℝ`. -/
theorem measurable_ite_bdryCharCurve_param (t : ℝ) :
    Measurable fun ξ ↦ if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t else 0 :=
  (measurable_ite_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd).comp (measurable_id.prodMk measurable_const)

/-- Joint Borel measurability of
`(η, t) ↦ if 0 < t then velocity (initCharCurve η t) t else 0` on `ℝ × ℝ`. -/
theorem measurable_ite_velocity_comp_initCharCurve_prod :
    Measurable fun p : ℝ × ℝ ↦
      if 0 < p.2 then velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2) p.2 else 0 := by
  have hm := (measurable_ite_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd).comp
    ((measurable_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd).prodMk measurable_snd)
  have heq : (fun p : ℝ × ℝ ↦
      if 0 < p.2 then velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2) p.2 else 0) =
      (fun q : ℝ × ℝ ↦ if 0 ≤ q.1 ∧ 0 < q.2 then velocity ρ₀ u₀ ρ_b u_b q.1 q.2 else 0) ∘
        fun p : ℝ × ℝ ↦ (initCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2, p.2) := by
    ext p
    have hnn : 0 ≤ initCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2 := initCharCurve_nonneg p.1 p.2
    by_cases ht : 0 < p.2 <;> simp [hnn, ht]
  rw [heq]
  exact hm

/-- Joint Borel measurability of
`(ξ, t) ↦ if 0 ≤ ξ ∧ ξ < t then velocity (bdryCharCurve ξ t) t else 0` on `ℝ × ℝ`. -/
theorem measurable_ite_velocity_comp_bdryCharCurve_prod :
    Measurable fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 ∧ p.1 < p.2 then
        velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2) p.2
      else 0 := by
  have hm := (measurable_ite_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd).comp
    ((measurable_ite_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd).prodMk measurable_snd)
  have heq : (fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 ∧ p.1 < p.2 then
        velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2) p.2
      else 0) =
      fun p : ℝ × ℝ ↦
        if 0 ≤ p.1 ∧ p.1 < p.2 then
          ((fun q : ℝ × ℝ ↦ if 0 ≤ q.1 ∧ 0 < q.2 then velocity ρ₀ u₀ ρ_b u_b q.1 q.2 else 0) ∘
            fun a : ℝ × ℝ ↦
              (if 0 ≤ a.1 then bdryCharCurve ρ₀ u₀ ρ_b u_b a.1 a.2 else 0, a.2)) p
        else 0 := by
    ext p
    by_cases hp : 0 ≤ p.1 ∧ p.1 < p.2
    · have hnn : 0 ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b p.1 p.2 := bdryCharCurve_nonneg p.1 p.2
      have ht : 0 < p.2 := hp.1.trans_lt hp.2
      simp [hp, hnn, ht]
    · simp [hp]
  rw [heq]
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)) hm measurable_const

end CharacteristicRegularity

end Papers.arxiv_2104_10537
