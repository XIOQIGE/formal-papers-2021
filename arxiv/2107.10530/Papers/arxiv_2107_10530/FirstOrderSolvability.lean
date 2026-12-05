module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.Reduction
public import Papers.arxiv_2107_10530.FirstOrderThresholds

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Solvability of the First-Order Reduction Problems for `α < γ` and Speed Bounds

Solvability classification and `(0, β(c)]` family parameterization for the singular first-order
reduction problems `(3.6)` and `(3.7)` in the subcase `α < γ` (Lemmas 4.3–4.4, Proposition 4.3,
and Remarks 4.3–4.4), together with the necessary speed bounds for `α ≤ γ` (Remark 5.2), for
Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530v1`, Sections 4–5).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Subcase `α < γ`**: `IsProblem3Sol`, `IsProblem6LeftSol`, `IsProblem6RightSol`, `betaLeft`,
  `betaRight`, `betaThreshold`, `lem_c6_left`, `lem_c6_right`, `lem_c6`, `lem_c6final_of_mem`,
  `lem_c6final_necessity`, `lem_c6final`, `prop3_finite`, `prop3_of_mem`, `prop3_exists_of_lt`,
  `prop3_necessity`, `prop3`, `rem_bounded_interval`,
  `IsFirstOrderRedSolPrime.to_redSol_of_ne_zero`, `rem_problem0prime_zero_gamma`,
  `rem_problem0prime`.
* **Necessary speed bounds (`α ≤ γ`)**: `nec_bounds`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Section 4 (``, ``, ``, ``,
  ``, ``, ``):
  `IsProblem3Sol`..`rem_problem0prime`.
* Section 5 (``): `nec_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 5. Subcase `α < γ`: Decomposition, Families `(0, β(c)]`, and Weakened Problem -/

section SubcaseAlphaLtGamma

/-- Sub-problem `(4.14)` on `(α, 1)`: `z ∈ C⁰([α, 1]) ∩ C¹(α, 1)`, `z > 0` on `(α, 1)`,
`z α = z 1 = 0`, and `z'(φ) = h(φ) - c - D(φ) g(φ) / z(φ)` on `(α, 1)`. -/
def IsProblem3Sol (f D g : ℝ → ℝ) (α c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc α 1) ∧ (∀ φ ∈ Ioo α 1, 0 < z φ) ∧ z α = 0 ∧ z 1 = 0 ∧
    ∀ φ ∈ Ioo α 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem isProblem3Sol_def (f D g : ℝ → ℝ) (α c : ℝ) : IsProblem3Sol f D g α c = fun z ↦
    ContinuousOn z (Icc α 1) ∧ (∀ φ ∈ Ioo α 1, 0 < z φ) ∧ z α = 0 ∧ z 1 = 0 ∧
      ∀ φ ∈ Ioo α 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by rfl

@[simp, grind =]
theorem isProblem3Sol_iff {f D g : ℝ → ℝ} {α c : ℝ} {z : ℝ → ℝ} : IsProblem3Sol f D g α c z ↔
    ContinuousOn z (Icc α 1) ∧ (∀ φ ∈ Ioo α 1, 0 < z φ) ∧ z α = 0 ∧ z 1 = 0 ∧
      ∀ φ ∈ Ioo α 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by rfl

/-- Left sub-problem `(4.15)_1` on `(α, γ)`: `z ∈ C⁰([α, γ]) ∩ C¹(α, γ)`, `z > 0` on `(α, γ)`,
`z α = 0`, and `z'(φ) = h(φ) - c - D(φ) g(φ) / z(φ)` on `(α, γ)`. -/
def IsProblem6LeftSol (f D g : ℝ → ℝ) (α γ c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc α γ) ∧ (∀ φ ∈ Ioo α γ, 0 < z φ) ∧ z α = 0 ∧
    ∀ φ ∈ Ioo α γ, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem isProblem6LeftSol_def (f D g : ℝ → ℝ) (α γ c : ℝ) :
    IsProblem6LeftSol f D g α γ c = fun z ↦ ContinuousOn z (Icc α γ) ∧
      (∀ φ ∈ Ioo α γ, 0 < z φ) ∧ z α = 0 ∧
      ∀ φ ∈ Ioo α γ, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by rfl

@[simp, grind =]
theorem isProblem6LeftSol_iff {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ} :
    IsProblem6LeftSol f D g α γ c z ↔ ContinuousOn z (Icc α γ) ∧
      (∀ φ ∈ Ioo α γ, 0 < z φ) ∧ z α = 0 ∧
      ∀ φ ∈ Ioo α γ, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by rfl

/-- Right sub-problem `(4.15)_2` on `(γ, 1)`: `z ∈ C⁰([γ, 1]) ∩ C¹(γ, 1)`, `z > 0` on `(γ, 1)`,
`z 1 = 0`, and `z'(φ) = h(φ) - c - D(φ) g(φ) / z(φ)` on `(γ, 1)`. -/
def IsProblem6RightSol (f D g : ℝ → ℝ) (γ c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc γ 1) ∧ (∀ φ ∈ Ioo γ 1, 0 < z φ) ∧ z 1 = 0 ∧
    ∀ φ ∈ Ioo γ 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem isProblem6RightSol_def (f D g : ℝ → ℝ) (γ c : ℝ) :
    IsProblem6RightSol f D g γ c = fun z ↦ ContinuousOn z (Icc γ 1) ∧
      (∀ φ ∈ Ioo γ 1, 0 < z φ) ∧ z 1 = 0 ∧
      ∀ φ ∈ Ioo γ 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by rfl

@[simp, grind =]
theorem isProblem6RightSol_iff {f D g : ℝ → ℝ} {γ c : ℝ} {z : ℝ → ℝ} :
    IsProblem6RightSol f D g γ c z ↔ ContinuousOn z (Icc γ 1) ∧
      (∀ φ ∈ Ioo γ 1, 0 < z φ) ∧ z 1 = 0 ∧
      ∀ φ ∈ Ioo γ 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by rfl

/-- Upper threshold `β₁(c)` at `φ = γ` for positive solutions on `(α, γ)`. -/
def betaLeft (f D g : ℝ → ℝ) (α γ c : ℝ) : ℝ :=
  -ODE.lowerRightNegThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ (-c)

theorem betaLeft_def (f D g : ℝ → ℝ) (α γ : ℝ) : betaLeft f D g α γ = fun c ↦
    -ODE.lowerRightNegThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ (-c) := by rfl

@[simp, grind =]
theorem betaLeft_apply (f D g : ℝ → ℝ) (α γ c : ℝ) : betaLeft f D g α γ c =
    -ODE.lowerRightNegThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ (-c) := by rfl

/-- Upper threshold `β₂(c)` at `φ = γ` for positive solutions on `(γ, 1)`. -/
def betaRight (f D g : ℝ → ℝ) (α γ c : ℝ) : ℝ :=
  -ODE.lowerRightNegThreshold (negReflFun fun φ ↦ D φ * g φ)
    (reflFun (derivWithin f (Icc 0 1))) 0 (min (reflPt α) (reflPt γ)) c

theorem betaRight_def (f D g : ℝ → ℝ) (α γ : ℝ) :
    betaRight f D g α γ = fun c ↦ -ODE.lowerRightNegThreshold (negReflFun fun φ ↦ D φ * g φ)
      (reflFun (derivWithin f (Icc 0 1))) 0 (min (reflPt α) (reflPt γ)) c := by rfl

@[simp, grind =]
theorem betaRight_apply (f D g : ℝ → ℝ) (α γ c : ℝ) :
    betaRight f D g α γ c = -ODE.lowerRightNegThreshold (negReflFun fun φ ↦ D φ * g φ)
      (reflFun (derivWithin f (Icc 0 1))) 0 (min (reflPt α) (reflPt γ)) c := by rfl

/-- Simplification of `betaRight` when `α ≤ γ`. -/
theorem betaRight_eq_of_le (f D g : ℝ → ℝ) {α γ : ℝ} (hαγ : α ≤ γ) (c : ℝ) :
    betaRight f D g α γ c = -ODE.lowerRightNegThreshold (negReflFun fun φ ↦ D φ * g φ)
      (reflFun (derivWithin f (Icc 0 1))) 0 (1 - γ) c := by
  rw [betaRight_apply, min_reflPt_of_le hαγ]

/-- Combined upper threshold `β(c) := min (β₁(c)) (β₂(c))` at `φ = γ` on `(α, 1)`. -/
def betaThreshold (f D g : ℝ → ℝ) (α γ c : ℝ) : ℝ :=
  min (betaLeft f D g α γ c) (betaRight f D g α γ c)

theorem betaThreshold_def (f D g : ℝ → ℝ) (α γ : ℝ) : betaThreshold f D g α γ =
    fun c ↦ min (betaLeft f D g α γ c) (betaRight f D g α γ c) := by rfl

@[simp, grind =]
theorem betaThreshold_apply (f D g : ℝ → ℝ) (α γ c : ℝ) :
    betaThreshold f D g α γ c = min (betaLeft f D g α γ c) (betaRight f D g α γ c) := by rfl

private lemma midLtData {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    α < γ ∧ ContinuousOn (-derivWithin f (Icc 0 1)) (Icc α γ) ∧
      ContinuousOn (fun φ ↦ D φ * g φ) (Icc α γ) ∧ ∀ φ ∈ Ioo α γ, 0 < D φ * g φ :=
  let hsub := Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le
  ⟨hαγ, (hs.convection.continuousOn_derivWithin.mono hsub).neg,
    (continuousOn_mul_Dg hs).mono hsub, Dg_pos_mid_lt hs⟩

private lemma problem6Left_eqOn {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsProblem6LeftSol f D g α γ c z₁) (hz₂ : IsProblem6LeftSol f D g α γ c z₂)
    (heq : z₁ γ = z₂ γ) : EqOn z₁ z₂ (Icc α γ) := by
  obtain ⟨_, _, _, hq₁p⟩ := midLtData hs hαγ; rw [isProblem6LeftSol_iff] at hz₁ hz₂
  have h := ODE.eqOn_Icc_of_right_eq ((neg_negSol_iff hαγ).mpr ⟨hz₁.1, hz₁.2.1, hz₁.2.2.2⟩)
    ((neg_negSol_iff hαγ).mpr ⟨hz₂.1, hz₂.2.1, hz₂.2.2.2⟩)
    (fun φ h ↦ (hq₁p φ h).le) (by simp [heq])
  exact fun φ hφ ↦ by have hpt := h hφ; dsimp at hpt; linarith

private lemma problem6Right_eqOn {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsProblem6RightSol f D g γ c z₁) (hz₂ : IsProblem6RightSol f D g γ c z₂)
    (heq : z₁ γ = z₂ γ) : EqOn z₁ z₂ (Icc γ 1) := by
  obtain ⟨_, _, _, hq₂p⟩ := rightGammaData hs hαγ.le; rw [isProblem6RightSol_iff] at hz₁ hz₂
  have h := ODE.eqOn_Icc_of_right_eq
    ((negReflFun_negSol_iff hs.reaction.gamma_mem).mpr ⟨hz₁.1, hz₁.2.1, hz₁.2.2.2⟩)
    ((negReflFun_negSol_iff hs.reaction.gamma_mem).mpr ⟨hz₂.1, hz₂.2.1, hz₂.2.2.2⟩)
    (fun ψ h ↦ (hq₂p ψ h).le) (by simp [negReflFun_apply, heq])
  intro φ hφ; have hpt := h (x := 1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  simp only [negReflFun_apply, sub_sub_cancel] at hpt; linarith

private lemma problem3_to_left {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hz : IsProblem3Sol f D g α c z) :
    IsProblem6LeftSol f D g α γ c z :=
  let h := isProblem3Sol_iff.mp hz
  isProblem6LeftSol_iff.mpr ⟨h.1.mono (Icc_subset_Icc_right hs.reaction.gamma_lt_one.le),
    fun φ hφ ↦ h.2.1 φ ⟨hφ.1, hφ.2.trans hs.reaction.gamma_lt_one⟩, h.2.2.1,
    fun φ hφ ↦ h.2.2.2.2 φ ⟨hφ.1, hφ.2.trans hs.reaction.gamma_lt_one⟩⟩

private lemma problem3_to_right {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hαγ : α < γ) (hz : IsProblem3Sol f D g α c z) : IsProblem6RightSol f D g γ c z :=
  let h := isProblem3Sol_iff.mp hz
  isProblem6RightSol_iff.mpr ⟨h.1.mono (Icc_subset_Icc_left hαγ.le),
    fun φ hφ ↦ h.2.1 φ ⟨hαγ.trans hφ.1, hφ.2⟩, h.2.2.2.1,
    fun φ hφ ↦ h.2.2.2.2 φ ⟨hαγ.trans hφ.1, hφ.2⟩⟩

private lemma negSol_family_iff {q h : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hqp : ∀ x ∈ Ioo a b, 0 < q x) (hc : ODE.shootingThreshold q h a b < (c : EReal)) :
    ODE.lowerRightNegThreshold q h a b c < 0 ∧ ∀ r : ℝ, r < 0 →
      ((∃ w : ℝ → ℝ, ODE.IsSingularFirstOrderNegSol q h a b c w ∧ w a = 0 ∧ w b = r ∧
          ∀ u : ℝ → ℝ, ODE.IsSingularFirstOrderNegSol q h a b c u → u a = 0 → u b = r →
            EqOn u w (Icc a b)) ↔ ODE.lowerRightNegThreshold q h a b c ≤ r) :=
  ⟨ODE.lowerRightNegThreshold_neg hab hh hq hqp hc, fun _ hr ↦
    ⟨fun ⟨w, hw, hwa, hwb, _⟩ ↦
        (ODE.existsUnique_negSol_left_zero_right_eq_iff hab hh hq hqp hc hr).mp
          ⟨w, hw, hwa, hwb, fun _ hu hub ↦ ODE.eqOn_Icc_of_right_eq hu hw
            (fun x hx ↦ (hqp x hx).le) (hub.trans hwb.symm)⟩,
      fun hle ↦ let ⟨w, hw, hwa, hwb, hu⟩ :=
        (ODE.existsUnique_negSol_left_zero_right_eq_iff hab hh hq hqp hc hr).mpr hle
        ⟨w, hw, hwa, hwb, fun u hu' _ hub ↦ hu u hu' hub⟩⟩⟩

/-- Solvability and `(0, β₁(c)]` parameterization of `(4.15)_1` on `(α, γ)` when `α < γ`. -/
theorem lem_c6_left {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    ((∃ z : ℝ → ℝ, IsProblem6LeftSol f D g α γ c z) ↔
        (c : EReal) ≤ critSpeedC31 f D g α γ) ∧
      ((c : EReal) < critSpeedC31 f D g α γ → 0 < betaLeft f D g α γ c ∧ ∀ s : ℝ, 0 < s →
        ((∃ z : ℝ → ℝ, IsProblem6LeftSol f D g α γ c z ∧ z γ = s ∧
            ∀ w : ℝ → ℝ, IsProblem6LeftSol f D g α γ c w → w γ = s → EqOn w z (Icc α γ)) ↔
          s ≤ betaLeft f D g α γ c)) := by
  obtain ⟨_, hh₁, hq₁, hq₁p⟩ := midLtData hs hαγ; constructor
  · rw [coe_le_critSpeedC31_iff]; constructor
    · rintro ⟨z, hz⟩; have h := isProblem6LeftSol_iff.mp hz
      exact (ODE.exists_negSol_left_zero_iff hαγ hh₁ hq₁ hq₁p).mp
        ⟨fun φ ↦ -z φ, (neg_negSol_iff hαγ).mpr ⟨h.1, h.2.1, h.2.2.2⟩, by simp [h.2.2.1]⟩
    · intro hth; obtain ⟨w, hw, hwα⟩ := (ODE.exists_negSol_left_zero_iff hαγ hh₁ hq₁ hq₁p).mpr hth
      have hz := (isSingularFirstOrderNegSol_neg_iff hαγ).mp hw
      exact ⟨fun φ ↦ -w φ, isProblem6LeftSol_iff.mpr ⟨hz.1, hz.2.1, by simp [hwα], hz.2.2⟩⟩
  · intro hc_lt; rw [coe_lt_critSpeedC31_iff] at hc_lt; rw [betaLeft_apply]
    obtain ⟨hneg, hfam⟩ := negSol_family_iff hαγ hh₁ hq₁ hq₁p hc_lt
    refine ⟨neg_pos.mpr hneg, fun s hs_pos ↦ ?_⟩
    rw [le_neg, ← hfam (-s) (neg_lt_zero.mpr hs_pos)]; constructor
    · rintro ⟨z, hz, hzγ, _⟩; have h := isProblem6LeftSol_iff.mp hz
      exact ⟨fun φ ↦ -z φ, (neg_negSol_iff hαγ).mpr ⟨h.1, h.2.1, h.2.2.2⟩,
        by simp [h.2.2.1], by simp [hzγ], fun u hu _ huγ ↦
          ODE.eqOn_Icc_of_right_eq hu ((neg_negSol_iff hαγ).mpr ⟨h.1, h.2.1, h.2.2.2⟩)
            (fun φ hφ ↦ (hq₁p φ hφ).le) (by simp [hzγ, huγ])⟩
    · rintro ⟨w, hw, hwα, hwγ, _⟩
      have hz := (isSingularFirstOrderNegSol_neg_iff hαγ).mp hw
      have hz_sol := isProblem6LeftSol_iff.mpr ⟨hz.1, hz.2.1, by simp [hwα], hz.2.2⟩
      exact ⟨fun φ ↦ -w φ, hz_sol, by simp [hwγ],
        fun u hu huγ ↦ problem6Left_eqOn hs hαγ hu hz_sol (by simp [huγ, hwγ])⟩

/-- Solvability and `(0, β₂(c)]` parameterization of `(4.15)_2` on `(γ, 1)` when `α < γ`. -/
theorem lem_c6_right {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    ((∃ z : ℝ → ℝ, IsProblem6RightSol f D g γ c z) ↔
        critSpeedC32 f D g α γ ≤ (c : EReal)) ∧
      (critSpeedC32 f D g α γ < (c : EReal) → 0 < betaRight f D g α γ c ∧ ∀ s : ℝ, 0 < s →
        ((∃ z : ℝ → ℝ, IsProblem6RightSol f D g γ c z ∧ z γ = s ∧
            ∀ w : ℝ → ℝ, IsProblem6RightSol f D g γ c w → w γ = s → EqOn w z (Icc γ 1)) ↔
          s ≤ betaRight f D g α γ c)) := by
  obtain ⟨h1γ_pos, hh₂, hq₂, hq₂p⟩ := rightGammaData hs hαγ.le
  have hmin := min_reflPt_of_le hαγ.le; constructor
  · rw [critSpeedC32_apply, hmin]; constructor
    · rintro ⟨z, hz⟩; have h := isProblem6RightSol_iff.mp hz
      exact (ODE.exists_negSol_left_zero_iff h1γ_pos hh₂ hq₂ hq₂p).mp ⟨negReflFun z,
        (negReflFun_negSol_iff hs.reaction.gamma_mem).mpr ⟨h.1, h.2.1, h.2.2.2⟩,
        by simp [negReflFun_apply, h.2.2.1]⟩
    · intro hle
      obtain ⟨w, hw, hw0⟩ := (ODE.exists_negSol_left_zero_iff h1γ_pos hh₂ hq₂ hq₂p).mpr hle
      have hz := (isSingularFirstOrderNegSol_negReflFun_iff hs.reaction.gamma_mem).mp hw
      exact ⟨negReflFun w, isProblem6RightSol_iff.mpr
        ⟨hz.1, hz.2.1, by simp [negReflFun_apply, hw0], hz.2.2⟩⟩
  · intro hc_gt; rw [critSpeedC32_apply, hmin] at hc_gt; rw [betaRight_eq_of_le f D g hαγ.le c]
    obtain ⟨hneg, hfam⟩ := negSol_family_iff h1γ_pos hh₂ hq₂ hq₂p hc_gt
    refine ⟨neg_pos.mpr hneg, fun s hs_pos ↦ ?_⟩
    rw [le_neg, ← hfam (-s) (neg_lt_zero.mpr hs_pos)]; constructor
    · rintro ⟨z, hz, hzγ, _⟩; have h := isProblem6RightSol_iff.mp hz
      have hw := (negReflFun_negSol_iff hs.reaction.gamma_mem).mpr ⟨h.1, h.2.1, h.2.2.2⟩
      exact ⟨negReflFun z, hw, by simp [negReflFun_apply, h.2.2.1],
        by simp [negReflFun_apply, sub_sub_cancel, hzγ], fun u hu _ huγ ↦
          ODE.eqOn_Icc_of_right_eq hu hw (fun ψ hψ ↦ (hq₂p ψ hψ).le)
            (by simp [negReflFun_apply, sub_sub_cancel, hzγ, huγ])⟩
    · rintro ⟨w, hw, hw0, hw1γ, _⟩
      have hz := (isSingularFirstOrderNegSol_negReflFun_iff hs.reaction.gamma_mem).mp hw
      have hz_sol := isProblem6RightSol_iff.mpr
        ⟨hz.1, hz.2.1, by simp [negReflFun_apply, hw0], hz.2.2⟩
      exact ⟨negReflFun w, hz_sol, by simp [negReflFun_apply, hw1γ], fun u hu huγ ↦
        problem6Right_eqOn hs hαγ hu hz_sol (by simp [huγ, negReflFun_apply, hw1γ])⟩

/-- Combined statement of the decomposition of `(4.14)` into `(4.15)_1` and `(4.15)_2`
when `α < γ`. -/
theorem lem_c6 {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    (((∃ z : ℝ → ℝ, IsProblem6LeftSol f D g α γ c z) ↔
        (c : EReal) ≤ critSpeedC31 f D g α γ) ∧
      ((c : EReal) < critSpeedC31 f D g α γ → 0 < betaLeft f D g α γ c ∧
        ∀ s ∈ Ioc 0 (betaLeft f D g α γ c), ∃ z : ℝ → ℝ, IsProblem6LeftSol f D g α γ c z ∧
          z γ = s ∧
          ∀ w : ℝ → ℝ, IsProblem6LeftSol f D g α γ c w → w γ = s → EqOn w z (Icc α γ))) ∧
    (((∃ z : ℝ → ℝ, IsProblem6RightSol f D g γ c z) ↔
        critSpeedC32 f D g α γ ≤ (c : EReal)) ∧
      (critSpeedC32 f D g α γ < (c : EReal) → 0 < betaRight f D g α γ c ∧
        ∀ s ∈ Ioc 0 (betaRight f D g α γ c), ∃ z : ℝ → ℝ, IsProblem6RightSol f D g γ c z ∧
          z γ = s ∧
          ∀ w : ℝ → ℝ, IsProblem6RightSol f D g γ c w → w γ = s → EqOn w z (Icc γ 1))) :=
  let ⟨hL1, hL2⟩ := lem_c6_left hs hαγ; let ⟨hR1, hR2⟩ := lem_c6_right hs hαγ
  ⟨⟨hL1, fun hlt ↦ let ⟨hp, hf⟩ := hL2 hlt; ⟨hp, fun s hm ↦ (hf s hm.1).mpr hm.2⟩⟩,
    ⟨hR1, fun hgt ↦ let ⟨hp, hf⟩ := hR2 hgt; ⟨hp, fun s hm ↦ (hf s hm.1).mpr hm.2⟩⟩⟩

/-- One-parameter `(0, β(c)]` family of solutions to `(4.14)` when `c_{3.2}^* < c < c_{3.1}^*`. -/
theorem lem_c6final_of_mem {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hc_lo : critSpeedC32 f D g α γ < (c : EReal))
    (hc_hi : (c : EReal) < critSpeedC31 f D g α γ) :
    0 < betaThreshold f D g α γ c ∧ ∀ s : ℝ, 0 < s →
      ((∃ z : ℝ → ℝ, IsProblem3Sol f D g α c z ∧ z γ = s ∧
          ∀ w : ℝ → ℝ, IsProblem3Sol f D g α c w → w γ = s → EqOn w z (Icc α 1)) ↔
        s ≤ betaThreshold f D g α γ c) := by
  obtain ⟨hLpos, hLfam⟩ := (lem_c6_left hs hαγ).2 hc_hi
  obtain ⟨hRpos, hRfam⟩ := (lem_c6_right hs hαγ).2 hc_lo
  refine ⟨lt_min hLpos hRpos, fun s hs_pos ↦ ?_⟩
  rw [betaThreshold_apply, le_min_iff]; constructor
  · rintro ⟨z, hz, hzγ, _⟩; have hL := problem3_to_left hs hz; have hR := problem3_to_right hαγ hz
    exact ⟨(hLfam s hs_pos).mp ⟨z, hL, hzγ,
        fun w hw hwγ ↦ problem6Left_eqOn hs hαγ hw hL (hwγ.trans hzγ.symm)⟩,
      (hRfam s hs_pos).mp ⟨z, hR, hzγ,
        fun w hw hwγ ↦ problem6Right_eqOn hs hαγ hw hR (hwγ.trans hzγ.symm)⟩⟩
  · rintro ⟨hsL, hsR⟩
    obtain ⟨z₁, hz₁, hz₁γ, hz₁_u⟩ := (hLfam s hs_pos).mpr hsL
    obtain ⟨z₂, hz₂, hz₂γ, hz₂_u⟩ := (hRfam s hs_pos).mpr hsR
    rw [isProblem6LeftSol_iff] at hz₁; rw [isProblem6RightSol_iff] at hz₂
    have hsub : Icc α 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.diffusivity.alpha_pos.le
    have hgl := hasDerivAt_glued_interior hαγ hs.reaction.gamma_lt_one
      (hs.convection.continuousOn_derivWithin.mono hsub) ((continuousOn_mul_Dg hs).mono hsub)
      hz₁.1 hz₂.1 (hz₁γ.trans hz₂γ.symm) (by rw [hz₁γ]; exact hs_pos.ne') hz₁.2.2.2 hz₂.2.2.2
    let z : ℝ → ℝ := fun φ ↦ if φ ≤ γ then z₁ φ else z₂ φ
    refine ⟨z, isProblem3Sol_iff.mpr ⟨hgl.1, fun φ hφ ↦ ?_, by simp [z, hαγ.le, hz₁.2.2.1],
      by simp [z, not_le.mpr hs.reaction.gamma_lt_one, hz₂.2.2.1], hgl.2⟩,
      by simp [z, hz₁γ], fun w hw hwγ φ hφ ↦ ?_⟩
    · rcases lt_trichotomy φ γ with h | rfl | h
      exacts [by simpa [z, h.le] using hz₁.2.1 φ ⟨hφ.1, h⟩, by simpa [z, hz₁γ] using hs_pos,
        by simpa [z, not_le.mpr h] using hz₂.2.1 φ ⟨h, hφ.2⟩]
    · rcases le_or_gt φ γ with h | h
      · simp only [z, h, ↓reduceIte]; exact hz₁_u w (problem3_to_left hs hw) hwγ ⟨hφ.1, h⟩
      · simp only [z, not_le.mpr h, ↓reduceIte]
        exact hz₂_u w (problem3_to_right hαγ hw) hwγ ⟨h.le, hφ.2⟩

/-- Necessity of `c_{3.2}^* ≤ c ≤ c_{3.1}^*` and `c_{3.2}^* ≤ c_{3.1}^*` for `(4.14)`. -/
theorem lem_c6final_necessity {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hz : IsProblem3Sol f D g α c z) :
    critSpeedC32 f D g α γ ≤ (c : EReal) ∧ (c : EReal) ≤ critSpeedC31 f D g α γ ∧
      critSpeedC32 f D g α γ ≤ critSpeedC31 f D g α γ :=
  let hcL := (lem_c6_left hs hαγ).1.mp ⟨z, problem3_to_left hs hz⟩
  let hcR := (lem_c6_right hs hαγ).1.mp ⟨z, problem3_to_right hαγ hz⟩
  ⟨hcR, hcL, hcR.trans hcL⟩

/-- Solvability family and necessity for problem `(4.14)` when `α < γ`. -/
theorem lem_c6final {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    (∀ c : ℝ, critSpeedC32 f D g α γ < (c : EReal) → (c : EReal) < critSpeedC31 f D g α γ →
      0 < betaThreshold f D g α γ c ∧ ∀ s ∈ Ioc 0 (betaThreshold f D g α γ c),
        ∃ z : ℝ → ℝ, IsProblem3Sol f D g α c z ∧ z γ = s ∧
          ∀ w : ℝ → ℝ, IsProblem3Sol f D g α c w → w γ = s → EqOn w z (Icc α 1)) ∧
    (∀ c : ℝ, (∃ z : ℝ → ℝ, IsProblem3Sol f D g α c z) →
      critSpeedC32 f D g α γ ≤ (c : EReal) ∧ (c : EReal) ≤ critSpeedC31 f D g α γ ∧
        critSpeedC32 f D g α γ ≤ critSpeedC31 f D g α γ) :=
  ⟨fun _ hlo hhi ↦ let h := lem_c6final_of_mem hs hαγ hlo hhi
      ⟨h.1, fun s hm ↦ (h.2 s hm.1).mpr hm.2⟩,
    fun _ ⟨_, hz⟩ ↦ lem_c6final_necessity hs hαγ hz⟩

/-- When `α < γ`, both `critSpeedC11` and `critSpeedC31` are finite (`≠ ⊥` and `≠ ⊤`). -/
theorem prop3_finite {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    (critSpeedC11 f D g α γ ≠ ⊥ ∧ critSpeedC11 f D g α γ ≠ ⊤) ∧
      (critSpeedC31 f D g α γ ≠ ⊥ ∧ critSpeedC31 f D g α γ ≠ ⊤) :=
  ⟨critSpeedC11_finite_of_le hs hαγ.le, critSpeedC31_finite_of_lt hs hαγ⟩

/-- One-parameter `(0, β(c)]` family of solutions to `(3.6)` when `α < γ`,
`critSpeedC32 < c < critSpeedC31`, and `c ≤ critSpeedC11`. -/
theorem prop3_of_mem {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hc32 : critSpeedC32 f D g α γ < (c : EReal)) (hc31 : (c : EReal) < critSpeedC31 f D g α γ)
    (hc11 : (c : EReal) ≤ critSpeedC11 f D g α γ) :
    0 < betaThreshold f D g α γ c ∧ ∀ s : ℝ, 0 < s →
      ((∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z ∧ z γ = s ∧
          ∀ w : ℝ → ℝ, IsFirstOrderRedSol f D g α c w → w γ = s → EqOn w z (Icc 0 1)) ↔
        s ≤ betaThreshold f D g α γ c) := by
  obtain ⟨hβ_pos, hfam3⟩ := lem_c6final_of_mem hs hαγ hc32 hc31
  refine ⟨hβ_pos, fun s hs_pos ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hzγ, _⟩
    have hz3 := isProblem3Sol_iff.mpr (redSol_extract_right hs hz)
    refine (hfam3 s hs_pos).mp ⟨z, hz3, hzγ, fun w hw hwγ φ hφ ↦ ?_⟩
    rcases le_or_gt φ γ with h | h
    exacts [problem6Left_eqOn hs hαγ (problem3_to_left hs hw) (problem3_to_left hs hz3)
        (hwγ.trans hzγ.symm) ⟨hφ.1, h⟩,
      problem6Right_eqOn hs hαγ (problem3_to_right hαγ hw) (problem3_to_right hαγ hz3)
        (hwγ.trans hzγ.symm) ⟨h.le, hφ.2⟩]
  · intro hs_le; obtain ⟨z₁, hz₁⟩ := (redSol_left_branch_iff hs hαγ.le).mpr hc11
    obtain ⟨z₃, hz₃, hz₃γ, hz₃_u⟩ := (hfam3 s hs_pos).mpr hs_le
    let z : ℝ → ℝ := fun φ ↦ if φ ≤ α then z₁ φ else z₃ φ
    refine ⟨z, redSol_of_glue_alpha hs.diffusivity.alpha_mem hz₁ (isProblem3Sol_iff.mp hz₃),
      by simp [z, not_le.mpr hαγ, hz₃γ], fun w hw hwγ φ hφ ↦ ?_⟩
    rcases le_or_gt φ α with h | h
    · simp only [z, h, ↓reduceIte]
      exact leftBranch_eqOn_of_le hs hαγ.le (redSol_extract_left hs hw) hz₁ ⟨hφ.1, h⟩
    · simp only [z, not_le.mpr h, ↓reduceIte]
      exact hz₃_u w (isProblem3Sol_iff.mpr (redSol_extract_right hs hw)) hwγ ⟨h.le, hφ.2⟩

/-- When `α < γ` and `critSpeedC32 < min critSpeedC11 critSpeedC31`, `(3.6)` admits solutions. -/
theorem prop3_exists_of_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hlt : critSpeedC32 f D g α γ < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)) :
    ∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z := by
  obtain ⟨⟨h11_bot, h11_top⟩, _⟩ := prop3_finite hs hαγ
  obtain ⟨c, hc32, hc31, hc11⟩ : ∃ c : ℝ, critSpeedC32 f D g α γ < (c : EReal) ∧
      (c : EReal) < critSpeedC31 f D g α γ ∧ (c : EReal) ≤ critSpeedC11 f D g α γ := by
    by_cases h : critSpeedC11 f D g α γ < critSpeedC31 f D g α γ
    · lift critSpeedC11 f D g α γ to ℝ using ⟨h11_top, h11_bot⟩ with c₁₁ hc₁₁
      exact ⟨c₁₁, hlt.trans_le (min_le_left _ _), h, hc₁₁ ▸ le_rfl⟩
    · obtain ⟨c, hc_lo, hc_hi⟩ := exists_coe_between_of_lt (hlt.trans_le (min_le_right _ _))
      exact ⟨c, hc_lo, hc_hi, hc_hi.le.trans (not_lt.mp h)⟩
  obtain ⟨hβ_pos, hfam⟩ := prop3_of_mem hs hαγ hc32 hc31 hc11
  obtain ⟨z, hz, _⟩ := (hfam (betaThreshold f D g α γ c) hβ_pos).mpr le_rfl; exact ⟨c, z, hz⟩

/-- Necessity of `critSpeedC32 ≤ c ≤ min critSpeedC11 critSpeedC31` for `(3.6)` when `α < γ`. -/
theorem prop3_necessity {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hz : IsFirstOrderRedSol f D g α c z) :
    critSpeedC32 f D g α γ ≤ (c : EReal) ∧
      (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) :=
  ⟨(lem_c6final_necessity hs hαγ (isProblem3Sol_iff.mpr (redSol_extract_right hs hz))).1,
    le_min ((redSol_left_branch_iff hs hαγ.le).mp ⟨z, redSol_extract_left hs hz⟩)
      (lem_c6final_necessity hs hαγ (isProblem3Sol_iff.mpr (redSol_extract_right hs hz))).2.1⟩

/-- Full statement for `(3.6)` when `α < γ`. -/
theorem prop3 {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    (critSpeedC11 f D g α γ ≠ ⊥ ∧ critSpeedC11 f D g α γ ≠ ⊤) ∧
      (critSpeedC31 f D g α γ ≠ ⊥ ∧ critSpeedC31 f D g α γ ≠ ⊤) ∧
      (critSpeedC32 f D g α γ < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) →
        (∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z) ∧
        ∀ c : ℝ, critSpeedC32 f D g α γ < (c : EReal) → (c : EReal) < critSpeedC31 f D g α γ →
          (c : EReal) ≤ critSpeedC11 f D g α γ → 0 < betaThreshold f D g α γ c ∧
          ∀ s ∈ Ioc 0 (betaThreshold f D g α γ c), ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z ∧
            z γ = s ∧ ∀ w : ℝ → ℝ, IsFirstOrderRedSol f D g α c w → w γ = s →
              EqOn w z (Icc 0 1)) ∧
      (min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) < critSpeedC32 f D g α γ →
        ¬ ∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z) ∧
      (∀ c : ℝ, ∀ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z →
        critSpeedC32 f D g α γ ≤ (c : EReal) ∧
          (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)) :=
  let ⟨hf11, hf31⟩ := prop3_finite hs hαγ
  ⟨hf11, hf31, fun hlt ↦ ⟨prop3_exists_of_lt hs hαγ hlt, fun _ hlo hhi hle ↦
      let ⟨hβ, hf⟩ := prop3_of_mem hs hαγ hlo hhi hle; ⟨hβ, fun s hm ↦ (hf s hm.1).mpr hm.2⟩⟩,
    fun hgt ⟨_, _, hz⟩ ↦ let ⟨h1, h2⟩ := prop3_necessity hs hαγ hz; hgt.not_ge (h1.trans h2),
    fun _ _ hz ↦ prop3_necessity hs hαγ hz⟩

/-- When `α < γ`, the set of speeds admitting solutions to `(3.6)` is bounded above and below. -/
theorem rem_bounded_interval {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    critSpeedC32 f D g α γ ≠ ⊥ ∧
      (critSpeedC11 f D g α γ ≠ ⊥ ∧ critSpeedC11 f D g α γ ≠ ⊤) ∧
      (critSpeedC31 f D g α γ ≠ ⊥ ∧ critSpeedC31 f D g α γ ≠ ⊤) ∧
      BddBelow {c : ℝ | ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z} ∧
      BddAbove {c : ℝ | ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z} := by
  obtain ⟨hf11, hf31⟩ := prop3_finite hs hαγ
  refine ⟨critSpeedC32_ne_bot hs, hf11, hf31, ?_⟩
  by_cases htop : critSpeedC32 f D g α γ = ⊤
  · have h0 : {c : ℝ | ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z} = ∅ :=
      eq_empty_of_forall_notMem fun c ⟨z, hz⟩ ↦
        EReal.coe_ne_top c (top_le_iff.mp (htop ▸ (prop3_necessity hs hαγ hz).1))
    rw [h0]; exact ⟨bddBelow_empty, bddAbove_empty⟩
  · lift critSpeedC32 f D g α γ to ℝ using ⟨htop, critSpeedC32_ne_bot hs⟩ with c₃₂ hc₃₂
    lift critSpeedC11 f D g α γ to ℝ using ⟨hf11.2, hf11.1⟩ with c₁₁ hc₁₁
    lift critSpeedC31 f D g α γ to ℝ using ⟨hf31.2, hf31.1⟩ with c₃₁ hc₃₁
    refine ⟨⟨c₃₂, fun _ ⟨z, hz⟩ ↦ EReal.coe_le_coe_iff.mp
        (hc₃₂ ▸ (prop3_necessity hs hαγ hz).1)⟩, ⟨min c₁₁ c₃₁, fun c ⟨z, hz⟩ ↦ ?_⟩⟩
    have h2 := (prop3_necessity hs hαγ hz).2; rw [← hc₁₁, ← hc₃₁, le_min_iff] at h2
    exact le_min (EReal.coe_le_coe_iff.mp h2.1) (EReal.coe_le_coe_iff.mp h2.2)

private lemma prime_ode_on {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hz : IsFirstOrderRedSolPrime f D g α γ c z) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hα : α ∉ Ioo a b) (hγ : γ ∉ Ioo a b) :
    ∀ φ ∈ Ioo a b, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ :=
  fun φ hφ ↦ (isFirstOrderRedSolPrime_iff.mp hz).2.2.2.2.2.2 φ ⟨⟨ha.trans_lt hφ.1,
    hφ.2.trans_le hb⟩, fun h ↦ h.elim (fun e ↦ hα (e ▸ hφ)) (fun e ↦ hγ (e ▸ hφ))⟩

/-- Any solution of `(3.7)` with `z γ ≠ 0` when `α < γ` satisfies `0 < z γ` and solves `(3.6)`. -/
theorem IsFirstOrderRedSolPrime.to_redSol_of_ne_zero {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z) (hzγ : z γ ≠ 0) :
    0 < z γ ∧ IsFirstOrderRedSol f D g α c z := by
  obtain ⟨hz_c, hz_neg, hz_pos, hz0, hzα, hz1, hz_ode⟩ := isFirstOrderRedSolPrime_iff.mp hz
  have hzγ_nn : 0 ≤ z γ := by
    have := right_nhdsWithin_Ioo_neBot hαγ
    exact ge_of_tendsto ((hz_c.continuousAt
      (Icc_mem_nhds hs.reaction.gamma_pos hs.reaction.gamma_lt_one)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo α γ)))
      (eventually_of_mem self_mem_nhdsWithin fun _ hφ ↦ (hz_pos _ (Or.inl hφ)).le)
  have hzγ_pos := lt_of_le_of_ne hzγ_nn (Ne.symm hzγ)
  have hsub : Icc α 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.diffusivity.alpha_pos.le
  have hgl := hasDerivAt_glued_interior hαγ hs.reaction.gamma_lt_one
    (hs.convection.continuousOn_derivWithin.mono hsub) ((continuousOn_mul_Dg hs).mono hsub)
    (hz_c.mono (Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le))
    (hz_c.mono (Icc_subset_Icc_left hs.reaction.gamma_pos.le)) rfl hzγ
    (prime_ode_on hz hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le
      (fun h ↦ h.1.ne rfl) (fun h ↦ h.2.ne rfl))
    (prime_ode_on hz hs.reaction.gamma_pos.le le_rfl
      (fun h ↦ hαγ.not_gt h.1) (fun h ↦ h.1.ne rfl))
  refine ⟨hzγ_pos, isFirstOrderRedSol_iff.mpr ⟨hz_c, hz_neg, fun φ hφ ↦ ?_, hz0, hzα, hz1, ?_⟩⟩
  · rcases lt_trichotomy φ γ with hlt | rfl | hgt
    exacts [hz_pos φ (Or.inl ⟨hφ.1, hlt⟩), hzγ_pos, hz_pos φ (Or.inr ⟨hgt, hφ.2⟩)]
  · intro φ hφ; rcases lt_or_gt_of_ne hφ.2 with _ | hgt
    · exact hz_ode φ ⟨hφ.1, fun h ↦ by rcases h with rfl | rfl <;> linarith⟩
    · simpa only [ite_self] using hgl.2 φ ⟨hgt, hφ.1.2⟩

private lemma redSolPrime_necessity {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z) :
    critSpeedC32 f D g α γ ≤ (c : EReal) ∧
      (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) := by
  obtain ⟨hz_c, hz_neg, hz_pos, hz0, hzα, hz1, _⟩ := isFirstOrderRedSolPrime_iff.mp hz
  have hc11 := (redSol_left_branch_iff hs hαγ.le).mp
    ⟨z, hz_c.mono (Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le), hz_neg, hz0, hzα,
      prime_ode_on hz le_rfl hs.diffusivity.alpha_lt_one.le (fun h ↦ h.2.ne rfl)
        (fun h ↦ hαγ.not_gt h.2)⟩
  have hL : IsProblem6LeftSol f D g α γ c z := isProblem6LeftSol_iff.mpr
    ⟨hz_c.mono (Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le),
      fun _ h ↦ hz_pos _ (Or.inl h), hzα, prime_ode_on hz hs.diffusivity.alpha_pos.le
        hs.reaction.gamma_lt_one.le (fun h ↦ h.1.ne rfl) (fun h ↦ h.2.ne rfl)⟩
  have hR : IsProblem6RightSol f D g γ c z := isProblem6RightSol_iff.mpr
    ⟨hz_c.mono (Icc_subset_Icc_left hs.reaction.gamma_pos.le), fun _ h ↦ hz_pos _ (Or.inr h), hz1,
      prime_ode_on hz hs.reaction.gamma_pos.le le_rfl (fun h ↦ hαγ.not_gt h.1)
        (fun h ↦ h.1.ne rfl)⟩
  exact ⟨(lem_c6_right hs hαγ).1.mp ⟨z, hR⟩, le_min hc11 ((lem_c6_left hs hαγ).1.mp ⟨z, hL⟩)⟩

/-- Existence of a solution to `(3.7)` vanishing at `γ` iff
`c ∈ [c_{3.2}^*, min{c_{1.1}^*, c_{3.1}^*}]`. -/
theorem rem_problem0prime_zero_gamma {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    (∃ z : ℝ → ℝ, IsFirstOrderRedSolPrime f D g α γ c z ∧ z γ = 0) ↔
      critSpeedC32 f D g α γ ≤ (c : EReal) ∧
        (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) := by
  refine ⟨fun ⟨_, hz, _⟩ ↦ redSolPrime_necessity hs hαγ hz, fun ⟨hc32, hcm⟩ ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := (redSol_left_branch_iff hs hαγ.le).mpr (hcm.trans (min_le_left _ _))
  obtain ⟨_, hh₁, hq₁, hq₁p⟩ := midLtData hs hαγ
  obtain ⟨h1γ_pos, hh₂, hq₂, hq₂p⟩ := rightGammaData hs hαγ.le
  obtain ⟨w₁, hw₁, hw₁α, hw₁γ⟩ :=
    (ODE.exists_negSol_left_zero_right_zero_iff hαγ hh₁ hq₁ hq₁p).mpr
      ((coe_le_critSpeedC31_iff f D g α γ c).mp (hcm.trans (min_le_right _ _)))
  have hz₁ := (isSingularFirstOrderNegSol_neg_iff hαγ).mp hw₁
  obtain ⟨w₂, hw₂, hw₂_0, hw₂_1γ⟩ :=
    (ODE.exists_negSol_left_zero_right_zero_iff h1γ_pos hh₂ hq₂ hq₂p).mpr
      (by rwa [critSpeedC32_apply, min_reflPt_of_le hαγ.le] at hc32)
  have hz₂ := (isSingularFirstOrderNegSol_negReflFun_iff hs.reaction.gamma_mem).mp hw₂
  let zMid : ℝ → ℝ := fun φ ↦ if φ ≤ γ then -w₁ φ else negReflFun w₂ φ
  have hzMid_c := continuousOn_Icc_glue hαγ.le hs.reaction.gamma_lt_one.le hz₁.1 hz₂.1
    (by simp [hw₁γ, negReflFun_apply, hw₂_1γ])
  let z : ℝ → ℝ := fun φ ↦ if φ ≤ α then z₀ φ else zMid φ
  refine ⟨z, isFirstOrderRedSolPrime_iff.mpr ⟨continuousOn_Icc_glue
      hs.diffusivity.alpha_pos.le hs.diffusivity.alpha_lt_one.le hz₀.1 hzMid_c
      (by simp [zMid, hαγ.le, hz₀.2.2.2.1, hw₁α]),
    fun φ h ↦ by simpa [z, h.2.le] using hz₀.2.1 φ h, fun φ h ↦ h.elim
      (fun h' ↦ by simpa [z, not_le.mpr h'.1, zMid, h'.2.le] using hz₁.2.1 φ h')
      (fun h' ↦ by simpa [z, not_le.mpr (hαγ.trans h'.1), zMid, not_le.mpr h'.1]
        using hz₂.2.1 φ h'),
    by simp [z, hs.diffusivity.alpha_pos.le, hz₀.2.2.1], by simp [z, hz₀.2.2.2.1],
    by simp [z, not_le.mpr hs.diffusivity.alpha_lt_one, zMid,
      not_le.mpr hs.reaction.gamma_lt_one, negReflFun_apply, hw₂_0],
    fun φ hφ ↦ ?_⟩, by simp [z, not_le.mpr hαγ, zMid, hw₁γ]⟩
  rcases lt_or_gt_of_ne (fun h ↦ hφ.2 (Or.inl h)) with hltα | hgtα
  · exact ((hz₀.2.2.2.2 φ ⟨hφ.1.1, hltα⟩).congr_of_eventuallyEq (eventually_of_mem
      (Iio_mem_nhds hltα) fun _ ht ↦ by simp [z, ht.le])).congr_deriv (by simp [z, hltα.le])
  · rcases lt_or_gt_of_ne (fun h ↦ hφ.2 (Or.inr h)) with hltγ | hgtγ
    · exact ((hz₁.2.2 φ ⟨hgtα, hltγ⟩).congr_of_eventuallyEq (eventually_of_mem
        (Ioo_mem_nhds hgtα hltγ) fun _ ht ↦ by simp [z, not_le.mpr ht.1, zMid, ht.2.le])
        ).congr_deriv (by simp [z, not_le.mpr hgtα, zMid, hltγ.le])
    · exact ((hz₂.2.2 φ ⟨hgtγ, hφ.1.2⟩).congr_of_eventuallyEq (eventually_of_mem
        (Ioi_mem_nhds hgtγ) fun _ ht ↦ by simp [z, not_le.mpr (hαγ.trans ht), zMid,
        not_le.mpr ht])).congr_deriv (by simp [z, not_le.mpr (hαγ.trans hgtγ), zMid,
        not_le.mpr hgtγ])

/-- Full solvability characterization for the weakened problem `(3.7)` when `α < γ`. -/
theorem rem_problem0prime {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    (∀ c : ℝ, (∃ z : ℝ → ℝ, IsFirstOrderRedSolPrime f D g α γ c z) ↔
        critSpeedC32 f D g α γ ≤ (c : EReal) ∧
          (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)) ∧
      ((∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSolPrime f D g α γ c z) ↔
        critSpeedC32 f D g α γ ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ)) := by
  have hfixed : ∀ c : ℝ, (∃ z : ℝ → ℝ, IsFirstOrderRedSolPrime f D g α γ c z) ↔
      critSpeedC32 f D g α γ ≤ (c : EReal) ∧
        (c : EReal) ≤ min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) := fun c ↦
    ⟨fun ⟨_, hz⟩ ↦ redSolPrime_necessity hs hαγ hz,
      fun hc ↦ let ⟨z, hz, _⟩ := (rem_problem0prime_zero_gamma hs hαγ).mpr hc; ⟨z, hz⟩⟩
  refine ⟨hfixed, ⟨fun ⟨c, z, hz⟩ ↦ let ⟨h1, h2⟩ := (hfixed c).mp ⟨z, hz⟩; h1.trans h2,
    fun hle ↦ ?_⟩⟩
  obtain ⟨⟨h11_bot, h11_top⟩, ⟨h31_bot, h31_top⟩⟩ := prop3_finite hs hαγ
  lift critSpeedC11 f D g α γ to ℝ using ⟨h11_top, h11_bot⟩ with c₁₁ hc₁₁
  lift critSpeedC31 f D g α γ to ℝ using ⟨h31_top, h31_bot⟩ with c₃₁ hc₃₁
  have hmin_eq : min (c₁₁ : EReal) (c₃₁ : EReal) = ((min c₁₁ c₃₁ : ℝ) : EReal) := by
    rcases le_total c₁₁ c₃₁ with h | h <;> simp [h]
  rw [hmin_eq] at hle; obtain ⟨z, hz⟩ := (hfixed (min c₁₁ c₃₁)).mpr ⟨hle, hmin_eq.ge⟩
  exact ⟨min c₁₁ c₃₁, z, hz⟩

end SubcaseAlphaLtGamma

/-! ### 6. Necessary Speed Bounds from Wavefronts When `α ≤ γ` -/

section NecessaryBounds

/-- Necessary speed bounds for wavefronts when `α ≤ γ`:
`c_{3.2}^* ≤ c ≤ c_{1.1}^*` and `h(1) ≤ c ≤ h(α)`. -/
theorem nec_bounds {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) (hwf : IsWavefront f D g c φ) :
    critSpeedC32 f D g α γ ≤ (c : EReal) ∧ (c : EReal) ≤ critSpeedC11 f D g α γ ∧
      derivWithin f (Icc 0 1) 1 ≤ c ∧ c ≤ derivWithin f (Icc 0 1) α := by
  have hc_thresh : critSpeedC32 f D g α γ ≤ (c : EReal) ∧
      (c : EReal) ≤ critSpeedC11 f D g α γ := by
    rcases eq_or_lt_of_le hαγ with rfl | hlt
    · obtain ⟨z, hz, _⟩ := exists_firstOrderRedSol_of_wavefront_ge hs le_rfl hwf
      exact ((prop2_iff_of_speed hs rfl).1).mp ⟨z, hz⟩
    · obtain ⟨z, hz, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hlt hwf
      have hbd := ((rem_problem0prime hs hlt).1 c).mp ⟨z, hz⟩
      exact ⟨hbd.1, hbd.2.trans (min_le_left _ _)⟩
  obtain ⟨h1γ, hhR, hqR, hqRp⟩ := rightGammaData hs hαγ
  obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ
  have h32 : ((derivWithin f (Icc 0 1) 1 : ℝ) : EReal) ≤ critSpeedC32 f D g α γ := by
    rw [critSpeedC32_apply, min_reflPt_of_le hαγ]
    simpa [reflFun_apply] using ODE.coe_apply_left_le_shootingThreshold h1γ hhR hqR hqRp
  have h11 : critSpeedC11 f D g α γ ≤ ((derivWithin f (Icc 0 1) α : ℝ) : EReal) := by
    rw [critSpeedC11_apply, max_reflPt_of_le hαγ, EReal.neg_le]
    have h := ODE.coe_apply_left_le_shootingThreshold h1α hhL hqL hqLp
    rwa [negReflFun_apply, sub_sub_cancel, EReal.coe_neg] at h
  exact ⟨hc_thresh.1, hc_thresh.2, EReal.coe_le_coe_iff.mp (h32.trans hc_thresh.1),
    EReal.coe_le_coe_iff.mp (hc_thresh.2.trans h11)⟩

end NecessaryBounds

end Papers.arxiv_2107_10530

end
