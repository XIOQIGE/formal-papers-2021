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
public import PaperLib.Analysis.ODE.SingularFirstOrder.Estimates

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Speed Thresholds and First-Order Solvability for `α ≥ γ`

Critical speed thresholds `(4.8)`, reflection-ODE bridges, and solvability classifications of the
singular first-order reduction problem `(3.6)` in the subcases `α > γ` (Lemma 4.2 and
Proposition 4.1) and `α = γ` (Proposition 4.2, finiteness criteria, and the `c_{3.2}^* = ⊤`
counterexample) for Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction
equations with sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530v1`,
Section 4).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **General threshold ODE (``, ``, ``)**:
  `lem_0101`, `cor_estimates`, `rem_marcelli_papalini`.
* **Thresholds (`(4.8)`) & bridges**: `critSpeedC11`, `critSpeedC12`, `critSpeedC31`,
  `critSpeedC32`, `LeftBranchSol`, `RightBranchSol`, and finiteness/sign bounds.
* **Subcase `α > γ`**: `IsProblem1Sol`, `critSpeedC1`, `lem_problem1_iff`, `critSpeedC1_between`,
  `exists_isProblem1Sol_critSpeedC1`, `isProblem1Sol_unique`, `lem_problem1`,
  `critSpeedC1_bounds_remark`, `prop1_iff_of_speed`, `prop1_iff`, `prop1_unique`.
* **Subcase `α = γ`**: `prop2_c11_finite`, `prop2_c32_finite_of_hasDerivWithinAt`,
  `prop2_c32_finite_of_bddAbove`, `prop2_iff_of_speed`, `prop2_iff`,
  `prop2_c32_eq_top_counterexample`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Section 4 (``, ``, ``,
  ``, ``, ``, ``,
  ``): `lem_0101`..`prop2_c32_eq_top_counterexample`.

## Formalization Notes

Under only `(f)`, `(D)`, `(g)` when `α = γ`, the preprint claims unconditionally `c_{3.2}^* ∈ ℝ`.
Because `g` is only `C⁰([0, 1])` and need not be differentiable at `1`, `c_{3.2}^* = ⊤` can occur;
`prop2_iff` holds in `EReal`, `prop2_c32_finite_of_*` isolate finiteness criteria, and
`prop2_c32_eq_top_counterexample` exhibits an explicit witness at `α = γ = 1 / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 0. General Singular First-Order Problem on `(σ₁, σ₂)` (Lemma 4.1 & Corollary 4.1) -/

section GeneralFirstOrderThreshold

/-- **Lemma 4.1 (``)**: existence, uniqueness, strict comparison, asymptotic
vanishing, and supercritical `[β(c), 0)` family characterization for the singular first-order
problem `z' = h - c - q / z` on `(σ₁, σ₂)`. -/
theorem lem_0101 {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (_hq1 : q σ₁ = 0) (_hq2 : q σ₂ = 0) :
    (∀ c : ℝ, ODE.IsSingularFirstOrderNegSol q h σ₁ σ₂ c (ODE.rightZeroSol q h σ₁ σ₂ c) ∧
      ODE.rightZeroSol q h σ₁ σ₂ c σ₂ = 0 ∧
      ∀ z : ℝ → ℝ, ODE.IsSingularFirstOrderNegSol q h σ₁ σ₂ c z → z σ₂ = 0 →
        EqOn z (ODE.rightZeroSol q h σ₁ σ₂ c) (Icc σ₁ σ₂)) ∧
    (∀ c₁ c₂ : ℝ, c₁ < c₂ →
      (∀ φ ∈ Ioo σ₁ σ₂,
        ODE.rightZeroSol q h σ₁ σ₂ c₁ φ < ODE.rightZeroSol q h σ₁ σ₂ c₂ φ) ∧
      (ODE.rightZeroSol q h σ₁ σ₂ c₁ σ₁ < 0 →
        ∀ φ ∈ Ico σ₁ σ₂,
          ODE.rightZeroSol q h σ₁ σ₂ c₁ φ < ODE.rightZeroSol q h σ₁ σ₂ c₂ φ)) ∧
    Tendsto (fun c ↦ ODE.rightZeroSol q h σ₁ σ₂ c σ₁) atTop (𝓝 0) ∧
    ODE.shootingThreshold q h σ₁ σ₂ ≠ ⊥ ∧
    ∀ c : ℝ, ODE.shootingThreshold q h σ₁ σ₂ < (c : EReal) →
      ODE.lowerRightNegThreshold q h σ₁ σ₂ c < 0 ∧
      ∀ s : ℝ, s < 0 →
        ((∃ z : ℝ → ℝ, ODE.IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧
            z σ₁ = 0 ∧ z σ₂ = s ∧
            ∀ w : ℝ → ℝ, ODE.IsSingularFirstOrderNegSol q h σ₁ σ₂ c w →
              w σ₂ = s → EqOn w z (Icc σ₁ σ₂)) ↔
          ODE.lowerRightNegThreshold q h σ₁ σ₂ c ≤ s) :=
  ⟨fun c ↦ ⟨ODE.isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c,
      ODE.rightZeroSol_right q h σ₁ σ₂ c,
      fun _ hz hz2 ↦ ODE.eqOn_rightZeroSol_of_right_zero hh hq hq_pos hz hz2⟩,
    fun _ _ hc ↦ ⟨ODE.rightZeroSol_lt_of_lt hσ hh hq hq_pos hc,
      ODE.rightZeroSol_lt_on_Ico_of_lt hσ hh hq hq_pos hc⟩,
    ODE.tendsto_rightZeroSol_left_atTop hσ hh hq hq_pos,
    ODE.shootingThreshold_ne_bot hσ hh hq hq_pos,
    fun _ hc ↦ ⟨ODE.lowerRightNegThreshold_neg hσ hh hq hq_pos hc,
      fun _ hs ↦ ODE.existsUnique_negSol_left_zero_right_eq_iff hσ hh hq hq_pos hc hs⟩⟩

/-- **Corollary 4.1 (``)**: lower bounds `(4.3)`–`(4.4)`, pointwise-slope
upper bound `(4.5)`, and finiteness under `Real.upperRightDini q σ₁ < ⊤` for `c*(q; h; σ₁, σ₂)`. -/
theorem cor_estimates {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq1 : q σ₁ = 0) (_hq2 : q σ₂ = 0) :
    (h σ₁ : EReal) ≤ ODE.shootingThreshold q h σ₁ σ₂ ∧
    (∀ φ ∈ Ioc σ₁ σ₂,
      (((∫ t in σ₁..φ, h t) / (φ - σ₁) : ℝ) : EReal) ≤ ODE.shootingThreshold q h σ₁ σ₂) ∧
    (∀ a : ℝ, 0 ≤ a → (a : EReal) ≤ Real.lowerRightDini q σ₁ →
      ((h σ₁ + 2 * Real.sqrt a : ℝ) : EReal) ≤ ODE.shootingThreshold q h σ₁ σ₂) ∧
    ((∃ δ > 0, ∀ φ ∈ Ioo σ₁ (σ₁ + δ), h σ₁ ≤ h φ) →
      (h σ₁ : EReal) < ODE.shootingThreshold q h σ₁ σ₂) ∧
    (∀ S_f S_q : ℝ, (∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f) →
      0 ≤ S_q → (∀ φ ∈ Ioc σ₁ σ₂, q φ / (φ - σ₁) ≤ S_q) →
      ODE.shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal)) ∧
    (Real.upperRightDini q σ₁ < ⊤ →
      ODE.shootingThreshold q h σ₁ σ₂ ≠ ⊥ ∧ ODE.shootingThreshold q h σ₁ σ₂ ≠ ⊤) := by
  refine ⟨ODE.coe_apply_left_le_shootingThreshold hσ hh hq hq_pos,
    fun _ hφ ↦ ODE.integral_div_le_shootingThreshold hσ hh hq hq_pos hφ,
    fun _ ha hd ↦ ODE.dini_lower_bound_le_shootingThreshold hσ hh hq hq_pos hhq1 ha hd,
    ODE.coe_apply_left_lt_shootingThreshold_of_ge hσ hh hq hq_pos,
    fun _ _ hf hnn hq_le ↦ ODE.shootingThreshold_le_of_slope_le hσ hh hq hq_pos hf hnn hq_le,
    fun hdini ↦ ⟨ODE.shootingThreshold_ne_bot hσ hh hq hq_pos, ?_⟩⟩
  · have hq0 := hq1
    rw [Real.upperRightDini_def] at hdini
    have hbot : Filter.limsup (fun x ↦ (slope q σ₁ x : EReal)) (𝓝[>] σ₁) ≠ ⊥ := by
      intro hb
      have hmid : (σ₁ + σ₂) / 2 ∈ Ioo σ₁ σ₂ := ⟨by linarith, by linarith⟩
      have hev := Filter.eventually_lt_of_limsup_lt (hb ▸ EReal.bot_lt_coe 0)
      obtain ⟨φ, hφ_lt, hφ_oo⟩ := (hev.and (Ioo_mem_nhdsGT hσ)).exists
      have hpos : 0 < slope q σ₁ φ := by
        rw [slope_def_field, hq0, sub_zero]; exact div_pos (hq_pos φ hφ_oo) (sub_pos.mpr hφ_oo.1)
      exact hpos.not_ge (EReal.coe_lt_coe_iff.mp hφ_lt).le
    lift Filter.limsup (fun x ↦ (slope q σ₁ x : EReal)) (𝓝[>] σ₁) to ℝ using ⟨hdini.ne, hbot⟩
      with M hM
    have hev := Filter.eventually_lt_of_limsup_lt
      (hM ▸ EReal.coe_lt_coe_iff.mpr (lt_add_one M))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let b := min (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)
    have hb_gt : σ₁ < b := lt_min (by linarith) (by linarith)
    have hb_lt : b ≤ σ₂ := (min_le_right _ _).trans (by linarith)
    have hcont_r : ContinuousOn (fun φ ↦ q φ / (φ - σ₁)) (Icc b σ₂) :=
      (hq.mono (Icc_subset_Icc hb_gt.le le_rfl)).div (continuousOn_id.sub continuousOn_const)
        fun φ hφ ↦ (sub_pos.mpr (hb_gt.trans_le hφ.1)).ne'
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_r
    refine ODE.shootingThreshold_ne_top_of_slope_bddAbove hσ hh hq hq_pos ⟨max (M + 1) C, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rcases lt_or_ge φ b with hlt | hge
    · have hm : φ ∈ Metric.ball σ₁ δ ∩ Ioi σ₁ := ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hφ.1)]
        linarith [hlt, min_le_left (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)], hφ.1⟩
      have hsl := EReal.coe_lt_coe_iff.mp (hδ_sub hm)
      rw [slope_def_field, hq0, sub_zero] at hsl
      exact hsl.le.trans (le_max_left _ _)
    · exact ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC φ ⟨hge, hφ.2⟩)).trans
        (le_max_right _ _)
where
  hhq1 := hq1

/-- **Remark 4.1 (``)**: Marcelli–Papalini integral-slope upper bound `(4.6)` and
finiteness when `q` is right-differentiable at `σ₁`. -/
theorem rem_marcelli_papalini {q h : ℝ → ℝ} {σ₁ σ₂ a S_f S_q : ℝ} (hσ : σ₁ < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq1 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hf_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ S_f) (hq_nn : 0 ≤ S_q)
    (hq_le : ∀ φ ∈ Ioc σ₁ σ₂, (∫ σ in σ₁..φ, q σ / (σ - σ₁)) / (φ - σ₁) ≤ S_q) :
    ODE.shootingThreshold q h σ₁ σ₂ ≠ ⊤ ∧
      ODE.shootingThreshold q h σ₁ σ₂ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal) :=
  ⟨ODE.shootingThreshold_ne_top_of_hasDerivWithinAt hσ hh hq hq_pos hq1 hq_deriv,
    ODE.shootingThreshold_le_of_integral_slope_le hσ hh hq hq_pos hq1 hq_deriv hf_le hq_nn hq_le⟩

end GeneralFirstOrderThreshold

/-! ### 1. Critical Speed Thresholds and Standing-Hypotheses Regularity -/

section Thresholds

/-- Left-interval critical speed threshold `c_{1.1}^* := -c^*(tilde q; tilde h; max ᾱ γ̄, 1)`. -/
def critSpeedC11 (f D g : ℝ → ℝ) (α γ : ℝ) : EReal :=
  -ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
    (negReflFun (derivWithin f (Icc 0 1))) (max (reflPt α) (reflPt γ)) 1

theorem critSpeedC11_def (f D g : ℝ → ℝ) (α : ℝ) : critSpeedC11 f D g α = fun γ ↦
    -ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
      (negReflFun (derivWithin f (Icc 0 1))) (max (reflPt α) (reflPt γ)) 1 := by rfl

@[simp, grind =]
theorem critSpeedC11_apply (f D g : ℝ → ℝ) (α γ : ℝ) : critSpeedC11 f D g α γ =
    -ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
      (negReflFun (derivWithin f (Icc 0 1))) (max (reflPt α) (reflPt γ)) 1 := by rfl

/-- Middle-left critical speed threshold `c_{1.2}^* := c^*(q; h; γ, α)` for `γ < α`. -/
def critSpeedC12 (f D g : ℝ → ℝ) (α γ : ℝ) : EReal :=
  ODE.shootingThreshold (fun φ ↦ D φ * g φ) (derivWithin f (Icc 0 1)) γ α

theorem critSpeedC12_def (f D g : ℝ → ℝ) (α : ℝ) : critSpeedC12 f D g α =
    fun γ ↦ ODE.shootingThreshold (fun φ ↦ D φ * g φ) (derivWithin f (Icc 0 1)) γ α := by rfl

@[simp, grind =]
theorem critSpeedC12_apply (f D g : ℝ → ℝ) (α γ : ℝ) : critSpeedC12 f D g α γ =
    ODE.shootingThreshold (fun φ ↦ D φ * g φ) (derivWithin f (Icc 0 1)) γ α := by rfl

/-- Middle-right critical speed threshold `c_{3.1}^* := -c^*(q; -h; α, γ)` for `α < γ`. -/
def critSpeedC31 (f D g : ℝ → ℝ) (α γ : ℝ) : EReal :=
  -ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ

theorem critSpeedC31_def (f D g : ℝ → ℝ) (α : ℝ) : critSpeedC31 f D g α =
    fun γ ↦ -ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ := by rfl

@[simp, grind =]
theorem critSpeedC31_apply (f D g : ℝ → ℝ) (α γ : ℝ) : critSpeedC31 f D g α γ =
    -ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ := by rfl

/-- Right-interval critical speed threshold `c_{3.2}^* := c^*(tilde q; bar h; 0, min ᾱ γ̄)`. -/
def critSpeedC32 (f D g : ℝ → ℝ) (α γ : ℝ) : EReal :=
  ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
    (reflFun (derivWithin f (Icc 0 1))) 0 (min (reflPt α) (reflPt γ))

theorem critSpeedC32_def (f D g : ℝ → ℝ) (α : ℝ) : critSpeedC32 f D g α = fun γ ↦
    ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
      (reflFun (derivWithin f (Icc 0 1))) 0 (min (reflPt α) (reflPt γ)) := by rfl

@[simp, grind =]
theorem critSpeedC32_apply (f D g : ℝ → ℝ) (α γ : ℝ) : critSpeedC32 f D g α γ =
    ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
      (reflFun (derivWithin f (Icc 0 1))) 0 (min (reflPt α) (reflPt γ)) := by rfl

theorem max_reflPt_of_ge {α γ : ℝ} (h : γ ≤ α) : max (reflPt α) (reflPt γ) = 1 - γ := by
  simp only [reflPt_eq]; exact max_eq_right (by linarith)

theorem max_reflPt_of_le {α γ : ℝ} (h : α ≤ γ) : max (reflPt α) (reflPt γ) = 1 - α := by
  simp only [reflPt_eq]; exact max_eq_left (by linarith)

theorem min_reflPt_of_ge {α γ : ℝ} (h : γ ≤ α) : min (reflPt α) (reflPt γ) = 1 - α := by
  simp only [reflPt_eq]; exact min_eq_left (by linarith)

theorem min_reflPt_of_le {α γ : ℝ} (h : α ≤ γ) : min (reflPt α) (reflPt γ) = 1 - γ := by
  simp only [reflPt_eq]; exact min_eq_right (by linarith)

theorem coe_le_critSpeedC11_iff (f D g : ℝ → ℝ) (α γ c : ℝ) :
    (c : EReal) ≤ critSpeedC11 f D g α γ ↔
      ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ) (negReflFun (derivWithin f (Icc 0 1)))
        (max (reflPt α) (reflPt γ)) 1 ≤ ((-c : ℝ) : EReal) := by
  rw [critSpeedC11_apply, EReal.le_neg, EReal.coe_neg]

theorem critSpeedC11_lt_coe_iff (f D g : ℝ → ℝ) (α γ c : ℝ) :
    critSpeedC11 f D g α γ < (c : EReal) ↔
      ((-c : ℝ) : EReal) < ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
        (negReflFun (derivWithin f (Icc 0 1))) (max (reflPt α) (reflPt γ)) 1 := by
  rw [critSpeedC11_apply, show (c : EReal) = -((-c : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff]

theorem coe_le_critSpeedC31_iff (f D g : ℝ → ℝ) (α γ c : ℝ) :
    (c : EReal) ≤ critSpeedC31 f D g α γ ↔
      ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ ≤
        ((-c : ℝ) : EReal) := by rw [critSpeedC31_apply, EReal.le_neg, EReal.coe_neg]

theorem coe_lt_critSpeedC31_iff (f D g : ℝ → ℝ) (α γ c : ℝ) :
    (c : EReal) < critSpeedC31 f D g α γ ↔
      ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ <
        ((-c : ℝ) : EReal) := by
  rw [critSpeedC31_apply, show (c : EReal) = -((-c : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff]

private lemma reflFun_continuousOn_of_sub {F : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hF : ContinuousOn F (Icc 0 1)) :
    ContinuousOn (reflFun F) (Icc a b) :=
  hF.comp (continuous_sub_left 1).continuousOn fun _ hx ↦
    ⟨by linarith [hx.2, hb], by linarith [hx.1, ha]⟩

private lemma negReflFun_continuousOn_of_sub {F : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hF : ContinuousOn F (Icc 0 1)) :
    ContinuousOn (negReflFun F) (Icc a b) := (reflFun_continuousOn_of_sub ha hb hF).neg

theorem continuousOn_mul_Dg {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) :
    ContinuousOn (fun φ ↦ D φ * g φ) (Icc 0 1) :=
  hs.diffusivity.continuousOn.mul hs.reaction.continuousOn

theorem leftMaxData {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) :
    max (reflPt α) (reflPt γ) < 1 ∧
      ContinuousOn (negReflFun (derivWithin f (Icc 0 1))) (Icc (max (reflPt α) (reflPt γ)) 1) ∧
      ContinuousOn (negReflFun fun φ ↦ D φ * g φ) (Icc (max (reflPt α) (reflPt γ)) 1) ∧
      ∀ ψ ∈ Ioo (max (reflPt α) (reflPt γ)) 1, 0 < negReflFun (fun φ ↦ D φ * g φ) ψ := by
  have h0 : 0 ≤ max (reflPt α) (reflPt γ) := by
    simp only [reflPt_eq]; exact le_max_of_le_left (by linarith [hs.diffusivity.alpha_lt_one])
  have h1 : max (reflPt α) (reflPt γ) < 1 := by
    simp only [reflPt_eq]
    exact max_lt (by linarith [hs.diffusivity.alpha_pos]) (by linarith [hs.reaction.gamma_pos])
  refine ⟨h1, negReflFun_continuousOn_of_sub h0 le_rfl hs.convection.continuousOn_derivWithin,
    negReflFun_continuousOn_of_sub h0 le_rfl (continuousOn_mul_Dg hs), fun _ hψ ↦ ?_⟩
  simp only [mem_Ioo, reflPt_eq, max_lt_iff] at hψ; rw [negReflFun_apply, neg_pos]
  exact mul_neg_of_pos_of_neg (hs.diffusivity.pos_left ⟨by linarith, by linarith⟩)
    (hs.reaction.neg_left ⟨by linarith, by linarith⟩)

theorem rightMinData {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) :
    0 < min (reflPt α) (reflPt γ) ∧
      ContinuousOn (reflFun (derivWithin f (Icc 0 1))) (Icc 0 (min (reflPt α) (reflPt γ))) ∧
      ContinuousOn (negReflFun fun φ ↦ D φ * g φ) (Icc 0 (min (reflPt α) (reflPt γ))) ∧
      ∀ ψ ∈ Ioo 0 (min (reflPt α) (reflPt γ)), 0 < negReflFun (fun φ ↦ D φ * g φ) ψ := by
  have h1 : min (reflPt α) (reflPt γ) ≤ 1 := by
    simp only [reflPt_eq]; exact (min_le_left _ _).trans (by linarith [hs.diffusivity.alpha_pos])
  have h0 : 0 < min (reflPt α) (reflPt γ) := by
    simp only [reflPt_eq]
    exact lt_min (by linarith [hs.diffusivity.alpha_lt_one])
      (by linarith [hs.reaction.gamma_lt_one])
  refine ⟨h0, reflFun_continuousOn_of_sub le_rfl h1 hs.convection.continuousOn_derivWithin,
    negReflFun_continuousOn_of_sub le_rfl h1 (continuousOn_mul_Dg hs), fun _ hψ ↦ ?_⟩
  simp only [mem_Ioo, reflPt_eq, lt_min_iff] at hψ; rw [negReflFun_apply, neg_pos]
  exact mul_neg_of_neg_of_pos (hs.diffusivity.neg_right ⟨by linarith, by linarith⟩)
    (hs.reaction.pos_right ⟨by linarith, by linarith⟩)

theorem Dg_pos_mid_gt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : ∀ φ ∈ Ioo γ α, 0 < D φ * g φ := fun _ hφ ↦
  mul_pos (hs.diffusivity.pos_left ⟨hs.reaction.gamma_pos.trans hφ.1, hφ.2⟩)
    (hs.reaction.pos_right ⟨hφ.1, hφ.2.trans hs.diffusivity.alpha_lt_one⟩)

theorem Dg_pos_mid_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : ∀ φ ∈ Ioo α γ, 0 < D φ * g φ := fun _ hφ ↦
  mul_pos_of_neg_of_neg (hs.diffusivity.neg_right ⟨hφ.1, hφ.2.trans hs.reaction.gamma_lt_one⟩)
    (hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos.trans hφ.1, hφ.2⟩)

theorem hasDerivAt_Dg_alpha {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) :
    HasDerivAt (fun φ ↦ D φ * g φ) (deriv D α * g α) α := by
  have hmem := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hD := ((hs.diffusivity.contDiffOn.differentiableOn one_ne_zero α
    (Ioo_subset_Icc_self hs.diffusivity.alpha_mem)).differentiableAt hmem).hasDerivAt
  refine hasDerivAt_iff_tendsto_slope.mpr (((hasDerivAt_iff_tendsto_slope.mp hD).mul
    ((hs.reaction.continuousOn.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by
      simp only [slope_def_field, hs.diffusivity.apply_alpha, zero_mul, sub_zero]; ring))

/-- `critSpeedC32 ≠ ⊥` holds unconditionally under the standing assumptions. -/
theorem critSpeedC32_ne_bot {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : critSpeedC32 f D g α γ ≠ ⊥ := by
  obtain ⟨h0, hh, hq, hqp⟩ := rightMinData hs
  rw [critSpeedC32_apply]; exact ODE.shootingThreshold_ne_bot h0 hh hq hqp

/-- `⊥ < critSpeedC32` holds unconditionally under the standing assumptions. -/
theorem bot_lt_critSpeedC32 {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : ⊥ < critSpeedC32 f D g α γ :=
  bot_lt_iff_ne_bot.mpr (critSpeedC32_ne_bot hs)

/-- `critSpeedC11 ≠ ⊤` holds unconditionally under the standing assumptions. -/
theorem critSpeedC11_ne_top {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : critSpeedC11 f D g α γ ≠ ⊤ := by
  obtain ⟨h1, hh, hq, hqp⟩ := leftMaxData hs
  rw [critSpeedC11_apply, ne_eq, EReal.neg_eq_top_iff]
  exact ODE.shootingThreshold_ne_bot h1 hh hq hqp

/-- `critSpeedC11 < ⊤` holds unconditionally under the standing assumptions. -/
theorem critSpeedC11_lt_top {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) : critSpeedC11 f D g α γ < ⊤ :=
  lt_top_iff_ne_top.mpr (critSpeedC11_ne_top hs)

/-- When `γ < α`, `⊥ < critSpeedC12`. -/
theorem bot_lt_critSpeedC12_of_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) : ⊥ < critSpeedC12 f D g α γ := by
  rw [critSpeedC12_apply]
  have hsub := Icc_subset_Icc hs.reaction.gamma_pos.le hs.diffusivity.alpha_lt_one.le
  exact ODE.bot_lt_shootingThreshold hαγ (hs.convection.continuousOn_derivWithin.mono hsub)
    ((continuousOn_mul_Dg hs).mono hsub) (Dg_pos_mid_gt hs)

/-- When `γ < α`, `critSpeedC12 ≠ ⊥`. -/
theorem critSpeedC12_ne_bot_of_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) : critSpeedC12 f D g α γ ≠ ⊥ :=
  (bot_lt_critSpeedC12_of_lt hs hαγ).ne'

/-- When `α ≤ γ`, `critSpeedC11 ≠ ⊥` (since `D` is `C¹` at `α`). -/
theorem critSpeedC11_ne_bot_of_le {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) : critSpeedC11 f D g α γ ≠ ⊥ := by
  obtain ⟨h1, hh, hq, hqp⟩ := leftMaxData hs; rw [max_reflPt_of_le hαγ] at h1 hh hq hqp
  rw [critSpeedC11_apply, ne_eq, EReal.neg_eq_bot_iff, max_reflPt_of_le hαγ]
  have hderiv : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ)
      (deriv D α * g α) (Ici (1 - α)) (1 - α) :=
    (((hasDerivAt_Dg_alpha hs).comp_of_eq (1 - α) ((hasDerivAt_id' (1 - α)).const_sub 1)
      (sub_sub_cancel 1 α).symm).neg.congr_deriv (by ring)).hasDerivWithinAt.congr
      (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
  exact ODE.shootingThreshold_ne_top_of_hasDerivWithinAt h1 hh hq hqp
    (by simp [negReflFun_apply, hs.diffusivity.apply_alpha]) hderiv

/-- When `α ≤ γ`, `critSpeedC11` is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem critSpeedC11_finite_of_le {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    critSpeedC11 f D g α γ ≠ ⊥ ∧ critSpeedC11 f D g α γ ≠ ⊤ :=
  ⟨critSpeedC11_ne_bot_of_le hs hαγ, critSpeedC11_ne_top hs⟩

/-- When `α < γ`, `critSpeedC31` is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem critSpeedC31_finite_of_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) :
    critSpeedC31 f D g α γ ≠ ⊥ ∧ critSpeedC31 f D g α γ ≠ ⊤ := by
  have hsub := Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le
  have hh := (hs.convection.continuousOn_derivWithin.mono hsub).neg
  have hq := (continuousOn_mul_Dg hs).mono hsub
  rw [critSpeedC31_apply, ne_eq, EReal.neg_eq_bot_iff, ne_eq, EReal.neg_eq_top_iff]
  exact ⟨ODE.shootingThreshold_ne_top_of_hasDerivWithinAt hαγ hh hq (Dg_pos_mid_lt hs)
      (by rw [hs.diffusivity.apply_alpha, zero_mul]) (hasDerivAt_Dg_alpha hs).hasDerivWithinAt,
    ODE.shootingThreshold_ne_bot hαγ hh hq (Dg_pos_mid_lt hs)⟩

end Thresholds

/-! ### 2. Reflection-ODE Bridges, Gluing, and Shared Branch Helpers -/

section Bridges

/-- Left-branch solution of `(3.6)` on `[0, α]`. -/
abbrev LeftBranchSol (f D g : ℝ → ℝ) (α c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc 0 α) ∧ (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧ z 0 = 0 ∧ z α = 0 ∧
    ∀ φ ∈ Ioo (0 : ℝ) α, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

/-- Right-branch solution of `(3.6)` on `[α, 1]`. -/
abbrev RightBranchSol (f D g : ℝ → ℝ) (α c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc α 1) ∧ (∀ φ ∈ Ioo α 1, 0 < z φ) ∧ z α = 0 ∧ z 1 = 0 ∧
    ∀ φ ∈ Ioo α 1, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem exists_coe_between_of_lt {x y : EReal} (h : x < y) :
    ∃ r : ℝ, x < (r : EReal) ∧ (r : EReal) < y := by
  induction x using EReal.rec with
  | bot => induction y using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe b => exact ⟨b - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe a => induction y using EReal.rec with
    | bot => exact absurd h (not_lt_of_gt (EReal.bot_lt_coe a))
    | coe b => have := EReal.coe_lt_coe_iff.mp h; exact ⟨(a + b) / 2,
        EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨a + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact absurd h (not_lt_of_ge le_top)

theorem reflFun_negSol_iff {q h z : ℝ → ℝ} {m c : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    ODE.IsSingularFirstOrderNegSol (negReflFun q) (negReflFun h) (1 - m) 1 (-c) (reflFun z) ↔
      ContinuousOn z (Icc 0 m) ∧ (∀ φ ∈ Ioo (0 : ℝ) m, z φ < 0) ∧
        ∀ φ ∈ Ioo (0 : ℝ) m, HasDerivAt z (h φ - c - q φ / z φ) φ := by
  have hcs : Continuous (fun x : ℝ ↦ 1 - x) := continuous_sub_left 1
  rw [ODE.isSingularFirstOrderNegSol_iff]
  refine ⟨fun ⟨_, hc, hn, hd⟩ ↦ ⟨(hc.comp hcs.continuousOn fun _ h ↦ ⟨by linarith [h.2],
      by linarith [h.1]⟩).congr fun _ _ ↦ by simp [reflFun_apply],
    fun φ h ↦ by simpa [reflFun_apply] using hn (1 - φ) ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun φ h ↦ (((hd (1 - φ) ⟨by linarith [h.2], by linarith [h.1]⟩).comp φ
      ((hasDerivAt_id' φ).const_sub 1)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        by simp [reflFun_apply])).congr_deriv (by simp [negReflFun_apply, reflFun_apply]; ring)⟩,
    fun ⟨hc, hn, hd⟩ ↦ ⟨by linarith [hm.1], hc.comp hcs.continuousOn fun _ h ↦ ⟨by linarith [h.2],
        by linarith [h.1]⟩, fun ψ h ↦ hn (1 - ψ) ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun ψ h ↦ ((hd (1 - ψ) ⟨by linarith [h.2], by linarith [h.1]⟩).comp ψ
        ((hasDerivAt_id' ψ).const_sub 1)).congr_deriv
        (by simp [negReflFun_apply, reflFun_apply]; ring)⟩⟩

theorem isSingularFirstOrderNegSol_reflFun_iff {q h w : ℝ → ℝ} {m c : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) :
    ODE.IsSingularFirstOrderNegSol (negReflFun q) (negReflFun h) (1 - m) 1 (-c) w ↔
      ContinuousOn (reflFun w) (Icc 0 m) ∧ (∀ φ ∈ Ioo (0 : ℝ) m, reflFun w φ < 0) ∧
        ∀ φ ∈ Ioo (0 : ℝ) m, HasDerivAt (reflFun w) (h φ - c - q φ / reflFun w φ) φ := by
  simpa only [show reflFun (reflFun w) = w from funext (reflFun_reflFun w)] using
    reflFun_negSol_iff (q := q) (h := h) (z := reflFun w) (c := c) hm

theorem negReflFun_negSol_iff {q h z : ℝ → ℝ} {M c : ℝ} (hM : M ∈ Ioo (0 : ℝ) 1) :
    ODE.IsSingularFirstOrderNegSol (negReflFun q) (reflFun h) 0 (1 - M) c (negReflFun z) ↔
      ContinuousOn z (Icc M 1) ∧ (∀ φ ∈ Ioo M 1, 0 < z φ) ∧
        ∀ φ ∈ Ioo M 1, HasDerivAt z (h φ - c - q φ / z φ) φ := by
  have hcs : Continuous (fun x : ℝ ↦ 1 - x) := continuous_sub_left 1
  rw [ODE.isSingularFirstOrderNegSol_iff]
  refine ⟨fun ⟨_, hc, hn, hd⟩ ↦ ⟨((hc.comp hcs.continuousOn fun _ h ↦ ⟨by linarith [h.2],
      by linarith [h.1]⟩).neg).congr fun _ _ ↦ by simp [negReflFun_apply],
    fun φ h ↦ by simpa [negReflFun_apply] using hn (1 - φ) ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun φ h ↦ (((((hd (1 - φ) ⟨by linarith [h.2], by linarith [h.1]⟩).comp φ
      ((hasDerivAt_id' φ).const_sub 1)).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        by simp [negReflFun_apply])).congr_deriv (by simp [negReflFun_apply, reflFun_apply]))⟩,
    fun ⟨hc, hp, hd⟩ ↦ ⟨by linarith [hM.2], (hc.comp hcs.continuousOn fun _ h ↦
        ⟨by linarith [h.2], by linarith [h.1]⟩).neg,
      fun ψ h ↦ neg_lt_zero.mpr (hp (1 - ψ) ⟨by linarith [h.2], by linarith [h.1]⟩),
      fun ψ h ↦ (((hd (1 - ψ) ⟨by linarith [h.2], by linarith [h.1]⟩).comp ψ
        ((hasDerivAt_id' ψ).const_sub 1)).neg).congr_deriv
        (by simp [negReflFun_apply, reflFun_apply])⟩⟩

theorem isSingularFirstOrderNegSol_negReflFun_iff {q h w : ℝ → ℝ} {M c : ℝ}
    (hM : M ∈ Ioo (0 : ℝ) 1) :
    ODE.IsSingularFirstOrderNegSol (negReflFun q) (reflFun h) 0 (1 - M) c w ↔
      ContinuousOn (negReflFun w) (Icc M 1) ∧ (∀ φ ∈ Ioo M 1, 0 < negReflFun w φ) ∧
        ∀ φ ∈ Ioo M 1, HasDerivAt (negReflFun w) (h φ - c - q φ / negReflFun w φ) φ := by
  simpa only [show negReflFun (negReflFun w) = w from funext (negReflFun_negReflFun w)] using
    negReflFun_negSol_iff (q := q) (h := h) (z := negReflFun w) (c := c) hM

theorem neg_negSol_iff {q h z : ℝ → ℝ} {a b c : ℝ} (hab : a < b) :
    ODE.IsSingularFirstOrderNegSol q (-h) a b (-c) (fun φ ↦ -z φ) ↔
      ContinuousOn z (Icc a b) ∧ (∀ φ ∈ Ioo a b, 0 < z φ) ∧
        ∀ φ ∈ Ioo a b, HasDerivAt z (h φ - c - q φ / z φ) φ := by
  rw [ODE.isSingularFirstOrderNegSol_iff]
  exact ⟨fun ⟨_, hc, hn, hd⟩ ↦ ⟨hc.neg.congr fun _ _ ↦ by simp, fun φ h ↦ by linarith [hn φ h],
      fun φ h ↦ ((hd φ h).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        by simp)).congr_deriv (by simp; ring)⟩,
    fun ⟨hc, hp, hd⟩ ↦ ⟨hab, hc.neg, fun φ h ↦ neg_lt_zero.mpr (hp φ h),
      fun φ h ↦ (hd φ h).neg.congr_deriv (by simp; ring)⟩⟩

theorem isSingularFirstOrderNegSol_neg_iff {q h w : ℝ → ℝ} {a b c : ℝ} (hab : a < b) :
    ODE.IsSingularFirstOrderNegSol q (-h) a b (-c) w ↔
      ContinuousOn (fun φ ↦ -w φ) (Icc a b) ∧ (∀ φ ∈ Ioo a b, 0 < -w φ) ∧
        ∀ φ ∈ Ioo a b, HasDerivAt (fun φ ↦ -w φ) (h φ - c - q φ / (-w φ)) φ := by
  simpa only [neg_neg] using neg_negSol_iff (q := q) (h := h) (z := fun φ ↦ -w φ) (c := c) hab

theorem continuousOn_Icc_glue {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {z₁ z₂ : ℝ → ℝ}
    (h1 : ContinuousOn z₁ (Icc a m)) (h2 : ContinuousOn z₂ (Icc m b)) (hm : z₁ m = z₂ m) :
    ContinuousOn (fun φ ↦ if φ ≤ m then z₁ φ else z₂ φ) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  exact (h1.congr fun _ hφ ↦ by simp [hφ.2]).union_of_isClosed (h2.congr fun φ hφ ↦ by
    by_cases hle : φ ≤ m
    · rw [ite_eq_left hle, le_antisymm hle hφ.1, hm]
    · rw [ite_eq_right hle]) isClosed_Icc isClosed_Icc

private lemma hasDerivAt_punctured {φ φ' : ℝ → ℝ} {a x₀ b L : ℝ}
    (ha : a < x₀) (hb : x₀ < b) (hφ_c : ContinuousOn φ (Icc a b))
    (hφ_d : ∀ x ∈ Ioo a x₀ ∪ Ioo x₀ b, HasDerivAt φ (φ' x) x)
    (hL : Tendsto φ' (𝓝[≠] x₀) (𝓝 L)) : HasDerivAt φ L x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL ε hε
  let δ := min δ₀ (min (x₀ - a) (b - x₀))
  have hδ : δ ≤ δ₀ ∧ δ ≤ x₀ - a ∧ δ ≤ b - x₀ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, lt_min hδ₀ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)), fun x hne hd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hd; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hφ_c.mono (Icc_subset_Icc
      (by linarith [hd.1, hδ.2.1]) hb.le)) fun y hy ↦
      hφ_d y (Or.inl ⟨by linarith [hy.1, hd.1, hδ.2.1], hy.2⟩)
    rw [slope_comm, slope_def_field, ← hs]; exact hδ_sub hc.2.ne
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]; linarith [hc.1, hd.1, hδ.1])
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope φ φ' hgt (hφ_c.mono (Icc_subset_Icc ha.le
      (by linarith [hd.2, hδ.2.2]))) fun y hy ↦
      hφ_d y (Or.inr ⟨hy.1, by linarith [hy.2, hd.2, hδ.2.2]⟩)
    rw [slope_def_field, ← hs]; exact hδ_sub hc.1.ne'
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]; linarith [hc.2, hd.2, hδ.1])

theorem hasDerivAt_glued_interior {q h z₁ z₂ : ℝ → ℝ} {a x₀ b c : ℝ}
    (ha : a < x₀) (hb : x₀ < b) (hh : ContinuousOn h (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hz₁_c : ContinuousOn z₁ (Icc a x₀)) (hz₂_c : ContinuousOn z₂ (Icc x₀ b))
    (hmatch : z₁ x₀ = z₂ x₀) (hz₀_ne : z₁ x₀ ≠ 0)
    (hz₁_d : ∀ φ ∈ Ioo a x₀, HasDerivAt z₁ (h φ - c - q φ / z₁ φ) φ)
    (hz₂_d : ∀ φ ∈ Ioo x₀ b, HasDerivAt z₂ (h φ - c - q φ / z₂ φ) φ) :
    let z : ℝ → ℝ := fun φ ↦ if φ ≤ x₀ then z₁ φ else z₂ φ
    ContinuousOn z (Icc a b) ∧ ∀ φ ∈ Ioo a b, HasDerivAt z (h φ - c - q φ / z φ) φ := by
  intro z; have hz_c := continuousOn_Icc_glue ha.le hb.le hz₁_c hz₂_c hmatch
  have hz_d : ∀ φ ∈ Ioo a x₀ ∪ Ioo x₀ b, HasDerivAt z (h φ - c - q φ / z φ) φ := fun φ hφ ↦
    hφ.elim (fun h ↦ ((hz₁_d φ h).congr_of_eventuallyEq (eventually_of_mem
      (Iio_mem_nhds h.2) fun _ ht ↦ ite_eq_left ht.le)).congr_deriv (by simp [z, h.2.le]))
      (fun h ↦ ((hz₂_d φ h).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds h.1)
        fun _ ht ↦ ite_eq_right (not_le.mpr ht))).congr_deriv (by simp [z, not_le.mpr h.1]))
  refine ⟨hz_c, fun φ hφ ↦ ?_⟩; rcases lt_trichotomy φ x₀ with h | rfl | h
  · exact hz_d φ (Or.inl ⟨hφ.1, h⟩)
  · have hm := Icc_mem_nhds ha hb
    exact hasDerivAt_punctured ha hb hz_c hz_d ((((hh.continuousAt hm).sub
      continuousAt_const).sub ((hq.continuousAt hm).div (hz_c.continuousAt hm)
      (by simpa [z] using hz₀_ne))).tendsto.mono_left nhdsWithin_le_nhds)
  · exact hz_d φ (Or.inr ⟨h, hφ.2⟩)

theorem leftBranchData {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    1 - α < 1 ∧ ContinuousOn (negReflFun (derivWithin f (Icc 0 1))) (Icc (1 - α) 1) ∧
      ContinuousOn (negReflFun fun φ ↦ D φ * g φ) (Icc (1 - α) 1) ∧
      ∀ ψ ∈ Ioo (1 - α) 1, 0 < negReflFun (fun φ ↦ D φ * g φ) ψ :=
  max_reflPt_of_le hαγ ▸ leftMaxData hs

theorem rightBranchData {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ ≤ α) :
    0 < 1 - α ∧ ContinuousOn (reflFun (derivWithin f (Icc 0 1))) (Icc 0 (1 - α)) ∧
      ContinuousOn (negReflFun fun φ ↦ D φ * g φ) (Icc 0 (1 - α)) ∧
      ∀ ψ ∈ Ioo 0 (1 - α), 0 < negReflFun (fun φ ↦ D φ * g φ) ψ :=
  min_reflPt_of_ge hαγ ▸ rightMinData hs

theorem rightGammaData {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    0 < 1 - γ ∧ ContinuousOn (reflFun (derivWithin f (Icc 0 1))) (Icc 0 (1 - γ)) ∧
      ContinuousOn (negReflFun fun φ ↦ D φ * g φ) (Icc 0 (1 - γ)) ∧
      ∀ ψ ∈ Ioo 0 (1 - γ), 0 < negReflFun (fun φ ↦ D φ * g φ) ψ :=
  min_reflPt_of_le hαγ ▸ rightMinData hs

theorem redSol_of_glue_alpha {f D g : ℝ → ℝ} {α c : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hz₁ : LeftBranchSol f D g α c z₁)
    (hz₂ : RightBranchSol f D g α c z₂) :
    IsFirstOrderRedSol f D g α c (fun φ ↦ if φ ≤ α then z₁ φ else z₂ φ) := by
  refine (isFirstOrderRedSol_iff).mpr ⟨continuousOn_Icc_glue hα.1.le hα.2.le hz₁.1 hz₂.1
      (hz₁.2.2.2.1.trans hz₂.2.2.1.symm),
    fun φ h ↦ by simp only [h.2.le, ↓reduceIte]; exact hz₁.2.1 φ h,
    fun φ h ↦ by simp only [not_le.mpr h.1, ↓reduceIte]; exact hz₂.2.1 φ h,
    by simp [hα.1.le, hz₁.2.2.1], by simp [hz₁.2.2.2.1],
    by simp [not_le.mpr hα.2, hz₂.2.2.2.1], fun φ hφ ↦ ?_⟩
  rcases lt_or_gt_of_ne hφ.2 with h | h
  · rw [ite_eq_left h.le]; exact (hz₁.2.2.2.2 φ ⟨hφ.1.1, h⟩).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun _ ht ↦ ite_eq_left ht.le)
  · rw [ite_eq_right (not_le.mpr h)]; exact (hz₂.2.2.2.2 φ ⟨h, hφ.1.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h) fun _ ht ↦ ite_eq_right (not_le.mpr ht))

theorem redSol_left_branch_iff {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    (∃ z₁ : ℝ → ℝ, LeftBranchSol f D g α c z₁) ↔ (c : EReal) ≤ critSpeedC11 f D g α γ := by
  obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ
  rw [coe_le_critSpeedC11_iff, max_reflPt_of_le hαγ]; constructor
  · rintro ⟨z₁, c1, n1, z01, zα1, d1⟩
    exact (ODE.exists_negSol_left_zero_right_zero_iff h1α hhL hqL hqLp).mp ⟨reflFun z₁,
      (reflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨c1, n1, d1⟩,
      by simp [reflFun_apply, zα1], by simp [reflFun_apply, z01]⟩
  · intro hc11; obtain ⟨w, hw, hw1α, hw1⟩ :=
      (ODE.exists_negSol_left_zero_right_zero_iff h1α hhL hqL hqLp).mpr hc11
    have hz := (isSingularFirstOrderNegSol_reflFun_iff hs.diffusivity.alpha_mem).mp hw
    exact ⟨reflFun w, hz.1, hz.2.1, by simp [reflFun_apply, hw1], by simp [reflFun_apply, hw1α],
      hz.2.2⟩

theorem leftBranch_eqOn_of_le {f D g : ℝ → ℝ} {α γ c : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hz₁ : LeftBranchSol f D g α c z₁) (hz₂ : LeftBranchSol f D g α c z₂) :
    EqOn z₁ z₂ (Icc 0 α) := by
  obtain ⟨_, _, _, hqLp⟩ := leftBranchData hs hαγ
  have heq := ODE.eqOn_Icc_of_right_zero
    ((reflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨hz₁.1, hz₁.2.1, hz₁.2.2.2.2⟩)
    ((reflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨hz₂.1, hz₂.2.1, hz₂.2.2.2.2⟩)
    (fun ψ hψ ↦ (hqLp ψ hψ).le)
    (by simp [reflFun_apply, hz₁.2.2.1]) (by simp [reflFun_apply, hz₂.2.2.1])
  intro φ hφ
  simpa [reflFun_apply] using heq (x := 1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩

theorem rightBranch_iff_of_ge {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ ≤ α) :
    (∃ z₂ : ℝ → ℝ, RightBranchSol f D g α c z₂) ↔ critSpeedC32 f D g α γ ≤ (c : EReal) := by
  obtain ⟨h1α, hhR, hqR, hqRp⟩ := rightBranchData hs hαγ
  rw [critSpeedC32_apply, min_reflPt_of_ge hαγ]; constructor
  · rintro ⟨z₂, c2, p2, zα2, z12, d2⟩
    exact (ODE.exists_negSol_left_zero_right_zero_iff h1α hhR hqR hqRp).mp ⟨negReflFun z₂,
      (negReflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨c2, p2, d2⟩,
      by simp [negReflFun_apply, z12], by simp [negReflFun_apply, zα2]⟩
  · intro hc32; obtain ⟨w, hw, hw0, hw1α⟩ :=
      (ODE.exists_negSol_left_zero_right_zero_iff h1α hhR hqR hqRp).mpr hc32
    have hz := (isSingularFirstOrderNegSol_negReflFun_iff hs.diffusivity.alpha_mem).mp hw
    exact ⟨negReflFun w, hz.1, hz.2.1, by simp [negReflFun_apply, hw1α],
      by simp [negReflFun_apply, hw0], hz.2.2⟩

theorem rightBranch_eqOn_of_ge {f D g : ℝ → ℝ} {α γ c : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ ≤ α)
    (hz₁ : RightBranchSol f D g α c z₁) (hz₂ : RightBranchSol f D g α c z₂) :
    EqOn z₁ z₂ (Icc α 1) := by
  obtain ⟨_, _, _, hqRp⟩ := rightBranchData hs hαγ
  have heq := ODE.eqOn_Icc_of_right_zero
    ((negReflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨hz₁.1, hz₁.2.1, hz₁.2.2.2.2⟩)
    ((negReflFun_negSol_iff hs.diffusivity.alpha_mem).mpr ⟨hz₂.1, hz₂.2.1, hz₂.2.2.2.2⟩)
    (fun ψ hψ ↦ (hqRp ψ hψ).le)
    (by simp [negReflFun_apply, hz₁.2.2.1]) (by simp [negReflFun_apply, hz₂.2.2.1])
  intro φ hφ; have hpt := heq (x := 1 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  simp only [negReflFun_apply, sub_sub_cancel] at hpt; linarith

theorem redSol_extract_left {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hz : IsFirstOrderRedSol f D g α c z) :
    LeftBranchSol f D g α c z :=
  ⟨hz.1.mono (Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le), hz.2.1, hz.2.2.2.1,
    hz.2.2.2.2.1, fun φ hφ ↦ hz.2.2.2.2.2.2 φ
      ⟨⟨hφ.1, hφ.2.trans hs.diffusivity.alpha_lt_one⟩, hφ.2.ne⟩⟩

theorem redSol_extract_right {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hz : IsFirstOrderRedSol f D g α c z) :
    RightBranchSol f D g α c z :=
  ⟨hz.1.mono (Icc_subset_Icc_left hs.diffusivity.alpha_pos.le), hz.2.2.1, hz.2.2.2.2.1,
    hz.2.2.2.2.2.1, fun φ hφ ↦ hz.2.2.2.2.2.2 φ
      ⟨⟨hs.diffusivity.alpha_pos.trans hφ.1, hφ.2⟩, hφ.1.ne'⟩⟩

end Bridges

/-! ### 3. Subcase `α > γ`: Problem `(4.10)`, `c_1^*`, and Solvability -/

section SubcaseAlphaGtGamma

/-- Sub-problem on `(0, α)` (`(4.10)`): `z ∈ C⁰([0, α]) ∩ C¹(0, α)`, `z < 0` on `(0, α)`,
`z 0 = z α = 0`, and `z'(φ) = h(φ) - c - D(φ) g(φ) / z(φ)` on `(0, α)`. -/
def IsProblem1Sol (f D g : ℝ → ℝ) (α c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc 0 α) ∧ (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧ z 0 = 0 ∧ z α = 0 ∧
    ∀ φ ∈ Ioo (0 : ℝ) α, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ

theorem isProblem1Sol_def (f D g : ℝ → ℝ) (α c : ℝ) : IsProblem1Sol f D g α c = fun z ↦
    ContinuousOn z (Icc 0 α) ∧ (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧ z 0 = 0 ∧ z α = 0 ∧
      ∀ φ ∈ Ioo (0 : ℝ) α, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by
  rfl

@[simp, grind =]
theorem isProblem1Sol_iff {f D g : ℝ → ℝ} {α c : ℝ} {z : ℝ → ℝ} : IsProblem1Sol f D g α c z ↔
    ContinuousOn z (Icc 0 α) ∧ (∀ φ ∈ Ioo (0 : ℝ) α, z φ < 0) ∧ z 0 = 0 ∧ z α = 0 ∧
      ∀ φ ∈ Ioo (0 : ℝ) α, HasDerivAt z (derivWithin f (Icc 0 1) φ - c - D φ * g φ / z φ) φ := by
  rfl

/-- Unique critical speed `c_1^*` solving the sub-problem on `(0, α)` when `γ < α` and
`critSpeedC11 < critSpeedC12`, defaulting to `0` outside that range. -/
def critSpeedC1 (f D g : ℝ → ℝ) (α γ : ℝ) : ℝ :=
  @dite ℝ (critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
      ∃ c : ℝ, ∃ z : ℝ → ℝ, IsProblem1Sol f D g α c z)
    (Classical.propDecidable _) (fun h ↦ h.2.choose) (fun _ ↦ 0)

theorem critSpeedC1_def (f D g : ℝ → ℝ) (α : ℝ) : critSpeedC1 f D g α = fun γ ↦
    @dite ℝ (critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
        ∃ c : ℝ, ∃ z : ℝ → ℝ, IsProblem1Sol f D g α c z)
      (Classical.propDecidable _) (fun h ↦ h.2.choose) (fun _ ↦ 0) := by rfl

private lemma problem1_branch_data {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    (1 - γ < 1 ∧ ContinuousOn (negReflFun (derivWithin f (Icc 0 1))) (Icc (1 - γ) 1) ∧
      ContinuousOn (negReflFun fun φ ↦ D φ * g φ) (Icc (1 - γ) 1) ∧
      ∀ ψ ∈ Ioo (1 - γ) 1, 0 < negReflFun (fun φ ↦ D φ * g φ) ψ) ∧
    (γ < α ∧ ContinuousOn (derivWithin f (Icc 0 1)) (Icc γ α) ∧
      ContinuousOn (fun φ ↦ D φ * g φ) (Icc γ α) ∧ ∀ φ ∈ Ioo γ α, 0 < D φ * g φ) :=
  let hsub := Icc_subset_Icc hs.reaction.gamma_pos.le hs.diffusivity.alpha_lt_one.le
  ⟨max_reflPt_of_ge hαγ.le ▸ leftMaxData hs,
    ⟨hαγ, hs.convection.continuousOn_derivWithin.mono hsub,
      (continuousOn_mul_Dg hs).mono hsub, Dg_pos_mid_gt hs⟩⟩

private lemma isProblem1Sol_necessity {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) (hz : IsProblem1Sol f D g α c z) :
    critSpeedC11 f D g α γ < (c : EReal) ∧ (c : EReal) < critSpeedC12 f D g α γ ∧
      EqOn z (fun φ ↦ ODE.rightZeroSol (negReflFun fun t ↦ D t * g t)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - γ) 1 (-c) (1 - φ)) (Icc 0 γ) ∧
      EqOn z
        (ODE.rightZeroSol (fun t ↦ D t * g t) (derivWithin f (Icc 0 1)) γ α c) (Icc γ α) := by
  obtain ⟨hz_c, hz_neg, hz0, hzα, hz_ode⟩ := isProblem1Sol_iff.mp hz
  obtain ⟨⟨h1γ, hh₁, hq₁, hq₁p⟩, ⟨_, hh₂, hq₂, hq₂p⟩⟩ := problem1_branch_data hs hαγ
  have heq1 := ODE.eqOn_rightZeroSol_of_right_zero hh₁ hq₁ hq₁p
    ((reflFun_negSol_iff hs.reaction.gamma_mem).mpr
      ⟨hz_c.mono (Icc_subset_Icc_right hαγ.le), fun φ h ↦ hz_neg φ ⟨h.1, h.2.trans hαγ⟩,
        fun φ h ↦ hz_ode φ ⟨h.1, h.2.trans hαγ⟩⟩) (by simp [reflFun_apply, hz0])
  have heq2 := ODE.eqOn_rightZeroSol_of_right_zero hh₂ hq₂ hq₂p
    (ODE.isSingularFirstOrderNegSol_iff.mpr ⟨hαγ, hz_c.mono (Icc_subset_Icc_left
      hs.reaction.gamma_pos.le), fun φ h ↦ hz_neg φ ⟨hs.reaction.gamma_pos.trans h.1, h.2⟩,
      fun φ h ↦ hz_ode φ ⟨hs.reaction.gamma_pos.trans h.1, h.2⟩⟩) hzα
  refine ⟨?_, ?_, fun φ h ↦ ?_, heq2⟩
  · rw [critSpeedC11_lt_coe_iff, max_reflPt_of_ge hαγ.le]
    have hval := heq1 (left_mem_Icc.mpr h1γ.le); simp only [reflFun_apply, sub_sub_cancel] at hval
    exact (ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold h1γ hh₁ hq₁ hq₁p).mp
      (hval ▸ hz_neg γ ⟨hs.reaction.gamma_pos, hαγ⟩)
  · rw [critSpeedC12_apply]; exact (ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold
      hαγ hh₂ hq₂ hq₂p).mp ((heq2 (left_mem_Icc.mpr hαγ.le)).symm ▸
        hz_neg γ ⟨hs.reaction.gamma_pos, hαγ⟩)
  · simpa [reflFun_apply] using heq1 (x := 1 - φ) ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma isProblem1Sol_unique_c_z {f D g : ℝ → ℝ} {α γ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hz₁ : IsProblem1Sol f D g α c₁ z₁) (hz₂ : IsProblem1Sol f D g α c₂ z₂) :
    c₁ = c₂ ∧ EqOn z₁ z₂ (Icc 0 α) := by
  obtain ⟨⟨h1γ, hh₁, hq₁, hq₁p⟩, ⟨_, hh₂, hq₂, hq₂p⟩⟩ := problem1_branch_data hs hαγ
  have hcontra : ∀ {a b : ℝ} {u v : ℝ → ℝ}, IsProblem1Sol f D g α a u →
      IsProblem1Sol f D g α b v → a < b → False := fun {a b u v} hu hv hlt ↦ by
    obtain ⟨_, _, huL, huR⟩ := isProblem1Sol_necessity hs hαγ hu
    obtain ⟨_, _, hvL, hvR⟩ := isProblem1Sol_necessity hs hαγ hv
    have hvLγ := hvL (right_mem_Icc.mpr hs.reaction.gamma_pos.le); dsimp only at hvLγ
    have hL := ODE.rightZeroSol_left_lt_of_lt h1γ hh₁ hq₁ hq₁p (neg_lt_neg hlt)
      (hvLγ ▸ (isProblem1Sol_iff.mp hv).2.1 γ ⟨hs.reaction.gamma_pos, hαγ⟩)
    have hR := ODE.rightZeroSol_left_lt_of_lt hαγ hh₂ hq₂ hq₂p hlt
      ((huR (left_mem_Icc.mpr hαγ.le)).symm ▸
        (isProblem1Sol_iff.mp hu).2.1 γ ⟨hs.reaction.gamma_pos, hαγ⟩)
    have huLγ := huL (right_mem_Icc.mpr hs.reaction.gamma_pos.le); dsimp only at huLγ
    linarith [huR (left_mem_Icc.mpr hαγ.le), hvR (left_mem_Icc.mpr hαγ.le)]
  have hc_eq : c₁ = c₂ := by
    rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
    exacts [absurd hlt (hcontra hz₁ hz₂), rfl, absurd hgt (hcontra hz₂ hz₁)]
  subst hc_eq; obtain ⟨_, _, h1L, h1R⟩ := isProblem1Sol_necessity hs hαγ hz₁
  obtain ⟨_, _, h2L, h2R⟩ := isProblem1Sol_necessity hs hαγ hz₂
  refine ⟨rfl, fun φ hφ ↦ ?_⟩; rcases le_or_gt φ γ with h | h
  exacts [(h1L ⟨hφ.1, h⟩).trans (h2L ⟨hφ.1, h⟩).symm,
    (h1R ⟨h.le, hφ.2⟩).trans (h2R ⟨h.le, hφ.2⟩).symm]

private lemma isProblem1Sol_existence {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hlt : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ) :
    ∃ c : ℝ, ∃ z : ℝ → ℝ, IsProblem1Sol f D g α c z := by
  obtain ⟨⟨h1γ, hh₁, hq₁, hq₁p⟩, ⟨_, hh₂, hq₂, hq₂p⟩⟩ := problem1_branch_data hs hαγ
  let q₁ := negReflFun fun t ↦ D t * g t; let h₁ := negReflFun (derivWithin f (Icc 0 1))
  let q₂ := fun t ↦ D t * g t; let h₂ := derivWithin f (Icc 0 1)
  let z₁v : ℝ → ℝ := fun c ↦ ODE.rightZeroSol q₁ h₁ (1 - γ) 1 (-c) (1 - γ)
  let z₂v : ℝ → ℝ := fun c ↦ ODE.rightZeroSol q₂ h₂ γ α c γ
  obtain ⟨c₀, hc₀_1, hc₀_2⟩ := exists_coe_between_of_lt hlt
  have hc₀_n1 : z₁v c₀ < 0 := (ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold
    h1γ hh₁ hq₁ hq₁p).mpr (by rwa [critSpeedC11_lt_coe_iff, max_reflPt_of_ge hαγ.le] at hc₀_1)
  have hc₀_n2 : z₂v c₀ < 0 := (ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold
    hαγ hh₂ hq₂ hq₂p).mpr (by rwa [← critSpeedC12_apply])
  obtain ⟨a, ha_lt, ha_gt⟩ := ((eventually_lt_atBot c₀).and (((ODE.tendsto_rightZeroSol_left_atTop
    h1γ hh₁ hq₁ hq₁p).comp tendsto_neg_atBot_atTop).eventually (Ioi_mem_nhds hc₀_n2))).exists
  obtain ⟨b, hb_gt, hb_gt2⟩ := ((eventually_gt_atTop c₀).and ((ODE.tendsto_rightZeroSol_left_atTop
    hαγ hh₂ hq₂ hq₂p).eventually (Ioi_mem_nhds hc₀_n1))).exists
  have hFa : 0 < z₁v a - z₂v a := by
    have := ODE.rightZeroSol_mono_c q₂ h₂ γ α ha_lt.le (left_mem_Icc.mpr hαγ.le)
    dsimp [z₁v, z₂v] at *; linarith
  have hFb : z₁v b - z₂v b < 0 := by
    have := ODE.rightZeroSol_mono_c q₁ h₁ (1 - γ) 1 (neg_le_neg hb_gt.le)
      (left_mem_Icc.mpr h1γ.le); dsimp [z₁v, z₂v] at *; linarith
  obtain ⟨c, _, hFc⟩ := intermediate_value_Icc' (ha_lt.trans hb_gt).le
    (((ODE.continuous_rightZeroSol_left h1γ hh₁ hq₁ hq₁p).comp continuous_neg).sub
      (ODE.continuous_rightZeroSol_left hαγ hh₂ hq₂ hq₂p)).continuousOn ⟨hFb.le, hFa.le⟩
  have hc_lt1 : critSpeedC11 f D g α γ < (c : EReal) := by
    by_contra hnot; have hle := not_lt.mp hnot
    rw [coe_le_critSpeedC11_iff, max_reflPt_of_ge hαγ.le] at hle
    have hz1 := (ODE.rightZeroSol_left_eq_zero_iff_shootingThreshold_le h1γ hh₁ hq₁ hq₁p).mpr hle
    have hz2 := (ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold hαγ hh₂ hq₂ hq₂p).mpr
      ((not_lt.mp hnot).trans_lt hlt); dsimp [z₁v, z₂v] at hFc hz1 hz2; linarith
  have hc_n1 : z₁v c < 0 := (ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold
    h1γ hh₁ hq₁ hq₁p).mpr (by rwa [critSpeedC11_lt_coe_iff, max_reflPt_of_ge hαγ.le] at hc_lt1)
  have hw₂ := ODE.isSingularFirstOrderNegSol_rightZeroSol hαγ hh₂ hq₂ hq₂p c
  have hz₁ := (isSingularFirstOrderNegSol_reflFun_iff hs.reaction.gamma_mem).mp
    (ODE.isSingularFirstOrderNegSol_rightZeroSol h1γ hh₁ hq₁ hq₁p (-c))
  let z : ℝ → ℝ := fun φ ↦ if φ ≤ γ then reflFun (ODE.rightZeroSol q₁ h₁ (1 - γ) 1 (-c)) φ
    else ODE.rightZeroSol q₂ h₂ γ α c φ
  have hsub : Icc (0 : ℝ) α ⊆ Icc 0 1 := Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le
  have hgl := hasDerivAt_glued_interior hs.reaction.gamma_pos hαγ
    (hs.convection.continuousOn_derivWithin.mono hsub) ((continuousOn_mul_Dg hs).mono hsub)
    hz₁.1 hw₂.continuousOn (by simpa [reflFun_apply] using sub_eq_zero.mp hFc)
    (by simpa [reflFun_apply] using hc_n1.ne) hz₁.2.2 (fun _ hφ ↦ hw₂.hasDerivAt hφ)
  refine ⟨c, z, hgl.1, fun φ hφ ↦ ?_, by simp [z, hs.reaction.gamma_pos.le, reflFun_apply],
    by simp [z, not_le.mpr hαγ], hgl.2⟩
  rcases lt_trichotomy φ γ with h | rfl | h
  exacts [by simpa [z, h.le] using hz₁.2.1 φ ⟨hφ.1, h⟩, by simpa [z] using hc_n1,
    by simpa [z, not_le.mpr h] using hw₂.neg_on_Ioo ⟨h, hφ.2⟩]

/-- Problem `(4.10)` admits a solution if and only if `critSpeedC11 < critSpeedC12`. -/
theorem lem_problem1_iff {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    (∃ c : ℝ, ∃ z : ℝ → ℝ, IsProblem1Sol f D g α c z) ↔
      critSpeedC11 f D g α γ < critSpeedC12 f D g α γ :=
  ⟨fun ⟨_, _, hz⟩ ↦ let h := isProblem1Sol_necessity hs hαγ hz; h.1.trans h.2.1,
    isProblem1Sol_existence hs hαγ⟩

/-- When `γ < α` and `critSpeedC11 < critSpeedC12`, `critSpeedC1` admits a solution of
problem `(4.10)`. -/
theorem exists_isProblem1Sol_critSpeedC1 {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hlt : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ) :
    ∃ z : ℝ → ℝ, IsProblem1Sol f D g α (critSpeedC1 f D g α γ) z := by
  have hex : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
      ∃ c : ℝ, ∃ z : ℝ → ℝ, IsProblem1Sol f D g α c z := ⟨hlt, isProblem1Sol_existence hs hαγ hlt⟩
  rw [congrFun (critSpeedC1_def f D g α) γ, dite_eq_left hex]; exact hex.2.choose_spec

/-- Every solution `(c, z)` of problem `(4.10)` when `γ < α` has speed `c = critSpeedC1` and
is uniquely determined on `[0, α]`. -/
theorem isProblem1Sol_unique {f D g : ℝ → ℝ} {α γ c : ℝ} {z : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) (hz : IsProblem1Sol f D g α c z) :
    c = critSpeedC1 f D g α γ ∧
      ∀ w : ℝ → ℝ, IsProblem1Sol f D g α c w → EqOn w z (Icc 0 α) :=
  let ⟨_, hz₀⟩ :=
    exists_isProblem1Sol_critSpeedC1 hs hαγ ((lem_problem1_iff hs hαγ).mp ⟨c, z, hz⟩)
  ⟨(isProblem1Sol_unique_c_z hs hαγ hz hz₀).1,
    fun _ hw ↦ (isProblem1Sol_unique_c_z hs hαγ hw hz).2⟩

/-- When `γ < α` and `critSpeedC11 < critSpeedC12`, `critSpeedC1` lies strictly between
`critSpeedC11` and `critSpeedC12`. -/
theorem critSpeedC1_between {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hlt : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ) :
    critSpeedC11 f D g α γ < (critSpeedC1 f D g α γ : EReal) ∧
      (critSpeedC1 f D g α γ : EReal) < critSpeedC12 f D g α γ :=
  let ⟨_, hz⟩ := exists_isProblem1Sol_critSpeedC1 hs hαγ hlt
  let h := isProblem1Sol_necessity hs hαγ hz; ⟨h.1, h.2.1⟩

/-- Solvability, uniqueness, and speed localization for problem `(4.10)` when `γ < α`. -/
theorem lem_problem1 {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    ((∃ c : ℝ, ∃ z : ℝ → ℝ, IsProblem1Sol f D g α c z) ↔
        critSpeedC11 f D g α γ < critSpeedC12 f D g α γ) ∧
      (critSpeedC11 f D g α γ < critSpeedC12 f D g α γ →
        critSpeedC11 f D g α γ < (critSpeedC1 f D g α γ : EReal) ∧
        (critSpeedC1 f D g α γ : EReal) < critSpeedC12 f D g α γ ∧
        (∃ z : ℝ → ℝ, IsProblem1Sol f D g α (critSpeedC1 f D g α γ) z ∧
          ∀ w : ℝ → ℝ, IsProblem1Sol f D g α (critSpeedC1 f D g α γ) w → EqOn w z (Icc 0 α)) ∧
        ∀ c : ℝ, ∀ z : ℝ → ℝ, IsProblem1Sol f D g α c z → c = critSpeedC1 f D g α γ) :=
  ⟨lem_problem1_iff hs hαγ, fun hlt ↦
    let ⟨z, hz⟩ := exists_isProblem1Sol_critSpeedC1 hs hαγ hlt
    let ⟨h1, h2⟩ := critSpeedC1_between hs hαγ hlt
    ⟨h1, h2, ⟨z, hz, (isProblem1Sol_unique hs hαγ hz).2⟩,
      fun _ _ hw ↦ (isProblem1Sol_unique hs hαγ hw).1⟩⟩

private lemma integral_derivWithin_f_eq {f D g : ℝ → ℝ} {α γ a b : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, derivWithin f (Icc 0 1) t = f b - f a := by
  have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hs.convection.continuousOn.mono hsub)
    (fun t ht ↦ ?_) ((hs.convection.continuousOn_derivWithin.mono hsub).intervalIntegrable)
  rw [min_eq_left hab, max_eq_right hab] at ht
  exact (hs.convection.hasDerivAt ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).hasDerivWithinAt

/-- Difference-quotient lower and upper bounds for `c_1^*` when `γ < α`. -/
theorem critSpeedC1_bounds_remark {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hlt : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ) :
    (∀ s_f s_q : ℝ, 0 ≤ s_q → (∀ φ ∈ Ico (0 : ℝ) γ, s_f ≤ diffQuotient f γ φ) →
      (∀ φ ∈ Ico (0 : ℝ) γ, diffQuotient (fun t ↦ D t * g t) γ φ ≤ s_q) →
      s_f - 2 * Real.sqrt s_q < critSpeedC1 f D g α γ) ∧
    (∀ S_f S_q : ℝ, 0 ≤ S_q → (∀ φ ∈ Ioc γ α, diffQuotient f γ φ ≤ S_f) →
      (∀ φ ∈ Ioc γ α, diffQuotient (fun t ↦ D t * g t) γ φ ≤ S_q) →
      critSpeedC1 f D g α γ < S_f + 2 * Real.sqrt S_q) := by
  obtain ⟨⟨h1γ, hh₁, hq₁, hq₁p⟩, ⟨_, hh₂, hq₂, hq₂p⟩⟩ := problem1_branch_data hs hαγ
  obtain ⟨h11_lt, h12_gt⟩ := critSpeedC1_between hs hαγ hlt
  refine ⟨fun s_f s_q hsq hf_ge hq_le ↦ ?_, fun S_f S_q hSq hf_le hq_le ↦ ?_⟩
  · have hupp : ODE.shootingThreshold (negReflFun fun t ↦ D t * g t)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - γ) 1 ≤
        ((-(s_f - 2 * Real.sqrt s_q) : ℝ) : EReal) := by
      rw [show -(s_f - 2 * Real.sqrt s_q) = -s_f + 2 * Real.sqrt s_q by ring]
      refine ODE.shootingThreshold_le_of_slope_le h1γ hh₁ hq₁ hq₁p
        (fun ψ hψ ↦ ?_) hsq fun ψ hψ ↦ ?_
      · have hφ : 1 - ψ ∈ Ico (0 : ℝ) γ := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
        have hint : ∫ t in (1 - γ)..ψ, negReflFun (derivWithin f (Icc 0 1)) t =
            f (1 - ψ) - f γ := by
          rw [show (fun t ↦ negReflFun (derivWithin f (Icc 0 1)) t) =
              fun t ↦ -derivWithin f (Icc 0 1) (1 - t) from rfl, intervalIntegral.integral_neg,
            show ∫ t in (1 - γ)..ψ, derivWithin f (Icc 0 1) (1 - t) =
              ∫ s in (1 - ψ)..γ, derivWithin f (Icc 0 1) s by
              simpa only [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
                (derivWithin f (Icc 0 1)) (1 : ℝ) (a := 1 - γ) (b := ψ),
            integral_derivWithin_f_eq hs hφ.1 hφ.2.le hs.reaction.gamma_lt_one.le, neg_sub]
        have hdiff := hf_ge (1 - ψ) hφ; rw [diffQuotient_apply] at hdiff
        rw [hint, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg]; exact neg_le_neg hdiff
      · have hq := hq_le (1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
        rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero] at hq
        rwa [negReflFun_apply, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg, neg_div, neg_neg]
    exact EReal.coe_lt_coe_iff.mp ((by rwa [coe_le_critSpeedC11_iff,
      max_reflPt_of_ge hαγ.le] : ((s_f - 2 * Real.sqrt s_q : ℝ) : EReal) ≤
      critSpeedC11 f D g α γ).trans_lt h11_lt)
  · have hupp : critSpeedC12 f D g α γ ≤ ((S_f + 2 * Real.sqrt S_q : ℝ) : EReal) := by
      rw [critSpeedC12_apply]
      refine ODE.shootingThreshold_le_of_slope_le hαγ hh₂ hq₂ hq₂p
        (fun φ hφ ↦ ?_) hSq fun φ hφ ↦ ?_
      · rw [integral_derivWithin_f_eq hs hs.reaction.gamma_pos.le hφ.1.le
          (hφ.2.trans hs.diffusivity.alpha_lt_one.le)]; exact hf_le φ hφ
      · have hq := hq_le φ hφ
        rwa [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero] at hq
    exact EReal.coe_lt_coe_iff.mp (h12_gt.trans_le hupp)

/-- Fixed-speed solvability characterization for `(3.6)` when `γ < α`. -/
theorem prop1_iff_of_speed {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    (∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z) ↔
      critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
        critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) ∧
        c = critSpeedC1 f D g α γ := by
  constructor
  · rintro ⟨z, hz⟩; have hz1 := isProblem1Sol_iff.mpr (redSol_extract_left hs hz)
    obtain ⟨hc_eq, _⟩ := isProblem1Sol_unique hs hαγ hz1
    exact ⟨(lem_problem1_iff hs hαγ).mp ⟨c, z, hz1⟩,
      hc_eq ▸ (rightBranch_iff_of_ge hs hαγ.le).mp ⟨z, redSol_extract_right hs hz⟩, hc_eq⟩
  · rintro ⟨hlt, hc32, rfl⟩
    obtain ⟨z₁, hz₁⟩ := exists_isProblem1Sol_critSpeedC1 hs hαγ hlt
    obtain ⟨z₂, hz₂⟩ := (rightBranch_iff_of_ge hs hαγ.le).mpr hc32
    exact ⟨_, redSol_of_glue_alpha hs.diffusivity.alpha_mem (isProblem1Sol_iff.mp hz₁) hz₂⟩

/-- Existence characterization for `(3.6)` when `γ < α`. -/
theorem prop1_iff {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α) :
    (∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z) ↔
      critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
        critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) :=
  ⟨fun ⟨_, z, hz⟩ ↦ let h := (prop1_iff_of_speed hs hαγ).mp ⟨z, hz⟩; ⟨h.1, h.2.1⟩,
    fun h ↦ let ⟨z, hz⟩ := (prop1_iff_of_speed hs hαγ).mpr ⟨h.1, h.2, rfl⟩; ⟨_, z, hz⟩⟩

/-- Uniqueness of speed and profile on `[0, 1]` for `(3.6)` when `γ < α`. -/
theorem prop1_unique {f D g : ℝ → ℝ} {α γ c₁ c₂ : ℝ} {z₁ z₂ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ < α)
    (hz₁ : IsFirstOrderRedSol f D g α c₁ z₁) (hz₂ : IsFirstOrderRedSol f D g α c₂ z₂) :
    c₁ = critSpeedC1 f D g α γ ∧ c₂ = critSpeedC1 f D g α γ ∧ EqOn z₁ z₂ (Icc 0 1) := by
  have hc₁ := ((prop1_iff_of_speed hs hαγ).mp ⟨z₁, hz₁⟩).2.2
  have hc₂ := ((prop1_iff_of_speed hs hαγ).mp ⟨z₂, hz₂⟩).2.2
  subst hc₁ hc₂; refine ⟨rfl, rfl, fun φ hφ ↦ ?_⟩
  rcases le_or_gt φ α with h | h
  exacts [(isProblem1Sol_unique hs hαγ (isProblem1Sol_iff.mpr (redSol_extract_left hs hz₂))).2
      z₁ (isProblem1Sol_iff.mpr (redSol_extract_left hs hz₁)) ⟨hφ.1, h⟩,
    rightBranch_eqOn_of_ge hs hαγ.le (redSol_extract_right hs hz₁)
      (redSol_extract_right hs hz₂) ⟨h.le, hφ.2⟩]

end SubcaseAlphaGtGamma

/-! ### 4. Subcase `α = γ`: Solvability, Finiteness Criteria, and `c_{3.2}^* = ⊤` Witness -/

section SubcaseAlphaEqGamma

/-- When `α = γ`, `critSpeedC11` is always finite (`≠ ⊥` and `≠ ⊤`). -/
theorem prop2_c11_finite {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ) :
    critSpeedC11 f D g α γ ≠ ⊥ ∧ critSpeedC11 f D g α γ ≠ ⊤ :=
  critSpeedC11_finite_of_le hs hαγ.le

/-- When `α ≤ γ` and `D * g` has a finite left derivative at `1`, `critSpeedC32` is finite. -/
theorem prop2_c32_finite_of_hasDerivWithinAt {f D g : ℝ → ℝ} {α γ a : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hd : HasDerivWithinAt (fun φ ↦ D φ * g φ) a (Iic 1) 1) :
    critSpeedC32 f D g α γ ≠ ⊥ ∧ critSpeedC32 f D g α γ ≠ ⊤ := by
  refine ⟨critSpeedC32_ne_bot hs, ?_⟩
  obtain ⟨h1γ, hhR, hqR, hqRp⟩ := rightGammaData hs hαγ
  have hderiv : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ) a (Ici 0) 0 :=
    ((hd.comp_of_eq (0 : ℝ) (((hasDerivAt_id' 0).const_sub 1).hasDerivWithinAt (s := Ici 0))
      (fun _ hψ ↦ sub_le_self 1 hψ) (sub_zero 1).symm).neg.congr_deriv
      (by ring)).congr (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
  rw [critSpeedC32_apply, min_reflPt_of_le hαγ]
  exact ODE.shootingThreshold_ne_top_of_hasDerivWithinAt h1γ hhR hqR hqRp
    (by simp [negReflFun_apply, hs.reaction.map_one]) hderiv

/-- When `α ≤ γ` and `diffQuotient (D * g) 1` is bounded above on `[γ, 1)`, `critSpeedC32`
is finite. -/
theorem prop2_c32_finite_of_bddAbove {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ)
    (hbdd : BddAbove ((diffQuotient (fun φ ↦ D φ * g φ) 1) '' Ico γ 1)) :
    critSpeedC32 f D g α γ ≠ ⊥ ∧ critSpeedC32 f D g α γ ≠ ⊤ := by
  refine ⟨critSpeedC32_ne_bot hs, ?_⟩
  obtain ⟨h1γ, hhR, hqR, hqRp⟩ := rightGammaData hs hαγ; obtain ⟨M, hM⟩ := hbdd
  rw [critSpeedC32_apply, min_reflPt_of_le hαγ]
  refine ODE.shootingThreshold_ne_top_of_slope_bddAbove h1γ hhR hqR hqRp ⟨M, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hm := hM (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
  rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero,
    show 1 - ψ - 1 = -ψ by ring, div_neg] at hm
  simpa [negReflFun_apply, neg_div] using hm

/-- Unconditional fixed-speed solvability and uniqueness for `(3.6)` when `α = γ`. -/
theorem prop2_iff_of_speed {f D g : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ) :
    ((∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z) ↔
        critSpeedC32 f D g α γ ≤ (c : EReal) ∧ (c : EReal) ≤ critSpeedC11 f D g α γ) ∧
      (∀ z₁ z₂ : ℝ → ℝ, IsFirstOrderRedSol f D g α c z₁ → IsFirstOrderRedSol f D g α c z₂ →
        EqOn z₁ z₂ (Icc 0 1)) := by
  refine ⟨⟨fun ⟨z, hz⟩ ↦ ⟨(rightBranch_iff_of_ge hs hαγ.ge).mp ⟨z, redSol_extract_right hs hz⟩,
      (redSol_left_branch_iff hs hαγ.le).mp ⟨z, redSol_extract_left hs hz⟩⟩,
    fun ⟨hc32, hc11⟩ ↦ ?_⟩, fun z₁ z₂ hz₁ hz₂ φ hφ ↦ ?_⟩
  · obtain ⟨z₁, hz₁⟩ := (redSol_left_branch_iff hs hαγ.le).mpr hc11
    obtain ⟨z₂, hz₂⟩ := (rightBranch_iff_of_ge hs hαγ.ge).mpr hc32
    exact ⟨_, redSol_of_glue_alpha hs.diffusivity.alpha_mem hz₁ hz₂⟩
  · rcases le_or_gt φ α with h | h
    exacts [leftBranch_eqOn_of_le hs hαγ.le (redSol_extract_left hs hz₁)
        (redSol_extract_left hs hz₂) ⟨hφ.1, h⟩,
      rightBranch_eqOn_of_ge hs hαγ.ge (redSol_extract_right hs hz₁)
        (redSol_extract_right hs hz₂) ⟨h.le, hφ.2⟩]

/-- Unconditional extended-real solvability characterization for `(3.6)` when `α = γ`. -/
theorem prop2_iff {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ) :
    (∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g α c z) ↔
      critSpeedC32 f D g α γ ≤ critSpeedC11 f D g α γ := by
  refine ⟨fun ⟨c, z, hz⟩ ↦
      let h := (prop2_iff_of_speed hs hαγ (c := c)).1.mp ⟨z, hz⟩; h.1.trans h.2, fun hle ↦ ?_⟩
  obtain ⟨h11_bot, h11_top⟩ := prop2_c11_finite hs hαγ
  lift critSpeedC11 f D g α γ to ℝ using ⟨h11_top, h11_bot⟩ with c₁₁ hc₁₁
  obtain ⟨z, hz⟩ := ((prop2_iff_of_speed hs hαγ (c := c₁₁)).1).mpr ⟨hle, hc₁₁.le⟩
  exact ⟨c₁₁, z, hz⟩

/-- Counterexample demonstrating that `critSpeedC32 = ⊤` can occur under the standing assumptions
when `α = γ = 1 / 2` and `g` fails left differentiability at `ρ = 1`. -/
theorem prop2_c32_eq_top_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let D : ℝ → ℝ := fun φ ↦ 1 / 2 - φ
    let g : ℝ → ℝ := fun φ ↦ φ * (φ - 1 / 2) * Real.sqrt (1 - φ)
    IsSignChangingBistableSystem f D g (1 / 2) (1 / 2) ∧
      critSpeedC32 f D g (1 / 2) (1 / 2) = ⊤ ∧
      ¬ ∃ c : ℝ, ∃ z : ℝ → ℝ, IsFirstOrderRedSol f D g (1 / 2) c z := by
  intro f D g
  have hs : IsSignChangingBistableSystem f D g (1 / 2) (1 / 2) :=
    ⟨isConvectionFlux_iff.mpr ⟨contDiffOn_const, rfl⟩,
      isSignChangingDiffusivity_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
        (contDiff_const.sub contDiff_id).contDiffOn,
        fun _ h ↦ by dsimp [D]; linarith [h.2], fun _ h ↦ by dsimp [D]; linarith [h.1]⟩,
      isBistableReaction_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
        ((continuous_id.mul (continuous_id.sub continuous_const)).mul
          (continuous_sub_left 1).sqrt).continuousOn,
        fun _ h ↦ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.1 (by linarith [h.2]))
          (Real.sqrt_pos.mpr (by linarith [h.2])),
        fun _ h ↦ mul_pos (mul_pos (by linarith [h.1]) (by linarith [h.1]))
          (Real.sqrt_pos.mpr (by linarith [h.2])),
        by dsimp [g]; ring, by dsimp [g]; ring, by dsimp [g]; simp⟩⟩
  obtain ⟨_, hhR, hqR, hqRp⟩ := rightGammaData hs le_rfl
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hhR hqR hqRp
  have hq0 : negReflFun (fun φ ↦ D φ * g φ) 0 = 0 := by simp [negReflFun_apply, g]
  have hdini : Real.lowerRightDini (negReflFun fun φ ↦ D φ * g φ) 0 = ⊤ := by
    rw [Real.lowerRightDini_def]
    refine Filter.Tendsto.liminf_eq (EReal.tendsto_coe_atTop.comp (tendsto_atTop.mpr fun M ↦ ?_))
    let K := max M 0 + 1
    filter_upwards [Ioc_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
      (by positivity : 0 < 1 / (K * 32) ^ 2))] with ψ hψ
    have hψ4 : ψ ≤ 1 / 4 := hψ.2.trans (min_le_left _ _)
    have hsq : Real.sqrt ψ ≤ 1 / (K * 32) := by
      have h1 := Real.sqrt_le_sqrt (hψ.2.trans (min_le_right _ _))
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)] at h1
    have hsl : slope (negReflFun fun φ ↦ D φ * g φ) 0 ψ =
        (1 - ψ) * (1 / 2 - ψ) ^ 2 / Real.sqrt ψ := by
      rw [slope_def_field, hq0, sub_zero, sub_zero, show negReflFun (fun φ ↦ D φ * g φ) ψ =
          (1 - ψ) * (1 / 2 - ψ) ^ 2 * Real.sqrt ψ by
          simp only [negReflFun_apply, D, g, show 1 - (1 - ψ) = ψ by ring]; ring,
        div_eq_div_iff hψ.1.ne' (Real.sqrt_pos.mpr hψ.1).ne', mul_assoc,
        Real.mul_self_sqrt hψ.1.le]
    rw [hsl, le_div_iff₀ (Real.sqrt_pos.mpr hψ.1)]; have hK0 : K ≠ 0 := by positivity
    have hK : K * Real.sqrt ψ ≤ 1 / 32 :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp)
    have hM : M * Real.sqrt ψ ≤ K * Real.sqrt ψ :=
      mul_le_mul_of_nonneg_right ((le_max_left M 0).trans (by linarith)) (Real.sqrt_nonneg ψ)
    nlinarith [sq_nonneg (1 / 2 - ψ)]
  have hc32_top : critSpeedC32 f D g (1 / 2) (1 / 2) = ⊤ := by
    rw [critSpeedC32_apply, min_reflPt_of_le le_rfl, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact ODE.shootingThreshold_eq_top_of_lowerRightDini_eq_top
      (by norm_num) hhR hqR hqRp hq0 hdini
  exact ⟨hs, hc32_top, fun hex ↦
    (critSpeedC11_lt_top hs).not_ge (hc32_top ▸ (prop2_iff hs rfl).mp hex)⟩

end SubcaseAlphaEqGamma

end Papers.arxiv_2107_10530

end
