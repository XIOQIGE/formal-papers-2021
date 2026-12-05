module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dorothy, Dipankar Maity, Daigo
   Shishika, Alexander Von Moll, "One Apollonius Circle is Enough for Many Pursuit-Evasion
   Games", arXiv:2111.09205, https://arxiv.org/abs/2111.09205. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2111_09205.Apollonius
public import Papers.arxiv_2111_09205.Examples
public import Papers.arxiv_2111_09205.Kinematics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Motivating Example 2: Two-Target Singular Surface and Golden-Ratio Separation Threshold

Formalizes Motivating Example 2 and the singular-surface separation-rate analysis from
`arXiv:2111.09205` (Section 1.2 and Appendix A):

For symmetric vertical targets at `x = ±(R_A + g)` with `x_{P,0} = (0, 0)` and
`x_{E,0} = (0, r₀)` (`r₀ > 0`), we verify `I₁, I₂ ∈ apCircle`, symmetry-axis distances
`d₁ = d₂ = g`, pursuit angle `cos ψ = 1 / √(ν² + 1)`, the exact separation-rate derivative
`d/dt ‖x_E - x_P‖ = ⟪r̂, v_E - v_P⟫` (repairing the missing `‖r‖⁻¹` factor in Appendix A),
the golden-ratio threshold `ν - 1 / √(ν² + 1) > 0 ↔ ν > √((√5 - 1) / 2) ∈ (0.786, 0.787)`,
evader distance growth for all `ν ∈ (goldenSeparationThreshold, 1)` (`evader_escapes_symm_twoGoal`)
and its benchmark specialization at `ν = 4 / 5` (`evader_escapes_symm_twoGoal_at_four_fifths`),
together with the counterexample `erratum_appendix_separation_rate_formula`.

## Main declarations

* `twoGoalPursuer`, `twoGoalEvader`, `twoGoalLeftCrit`, `twoGoalRightCrit`,
  `twoGoalLeftLine`, `twoGoalRightLine`, `twoGoalLeftTarget`, `twoGoalRightTarget`,
  `twoGoal_critPts_mem_apCircle`, `twoGoal_apDisk_disjoint_targets`,
  `twoGoal_symmetry_distances`, `twoGoal_cos_psi`
* `hasDerivWithinAt_norm_separation`, `hasDerivAt_norm_separation`,
  `hasDerivWithinAt_half_norm_sq_separation`, `hasDerivAt_half_norm_sq_separation`,
  `twoGoal_separation_rate`, `goldenSeparationThreshold`, `goldenSeparationThreshold_bounds`,
  `twoGoal_positive_separation_iff`, `twoGoal_negative_separation_iff`,
  `evader_escapes_symm_twoGoal`, `evader_escapes_symm_twoGoal_at_four_fifths`,
  `erratum_appendix_separation_rate_formula`

## Source correspondence

* `Sections/Introduction.tex` (``).
* `Sections/appendix.tex` (``,
  ``, ``).

## Formalization Notes

* `Sections/appendix.tex` (lines 91 and 96, `arXiv:2111.09205`):
  the time derivative of `r = ‖𝐫‖` is written as `ṙ = 𝐫 · (𝐯_E - 𝐯_P)` and
  `ṙ ≈ r (ν - 1 / √(ν² + 1))`, omitting `‖𝐫‖⁻¹`. The true derivative is
  `ṙ = ⟪𝐫̂, 𝐯_E - 𝐯_P⟫ = ν - 1 / √(ν² + 1)` (`hasDerivWithinAt_norm_separation`,
  `twoGoal_separation_rate`), while `⟪𝐫, 𝐯_E - 𝐯_P⟫` is the derivative of `(1 / 2) ‖𝐫‖²`
  (`hasDerivWithinAt_half_norm_sq_separation`). The sign and threshold
  `ν > √((√5 - 1) / 2) ≈ 0.786` are unaffected since `‖𝐫‖ > 0`; a concrete counterexample at
  `r₀ = 2, ν = 4 / 5` is given in `erratum_appendix_separation_rate_formula`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09205

section TwoTargetSingularSurface

/-- Symmetric initial pursuer position `x_{P,0} = (0, 0)` on the vertical dispersal axis. -/
def twoGoalPursuer : EuclideanSpace ℝ (Fin 2) := vec2 0 0

/-- Symmetric initial evader position `x_{E,0} = (0, r₀)` on the vertical dispersal axis. -/
def twoGoalEvader (r₀ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 0 r₀

/-- Left Apollonius critical point `I₁ = (-γ(ν) r₀, α(ν) r₀)` closest to the left target. -/
def twoGoalLeftCrit (ν r₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-(apGamma ν * r₀)) (apAlpha ν * r₀)

/-- Right Apollonius critical point `I₂ = (γ(ν) r₀, α(ν) r₀)` closest to the right target. -/
def twoGoalRightCrit (ν r₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (apGamma ν * r₀) (apAlpha ν * r₀)

/-- Full vertical left target line `{p | p 0 = -(γ(ν) r₀ + g)}`. -/
def twoGoalLeftLine (ν r₀ g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = -(apGamma ν * r₀ + g)}

/-- Full vertical right target line `{p | p 0 = γ(ν) r₀ + g}`. -/
def twoGoalRightLine (ν r₀ g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = apGamma ν * r₀ + g}

/-- Bounded vertical left target segment `{p | p 0 = -(γ(ν) r₀ + g) ∧ p 1 ∈ [0, y_C + R_A]}`. -/
def twoGoalLeftTarget (ν r₀ g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = -(apGamma ν * r₀ + g) ∧ p 1 ∈ Icc 0 (apAlpha ν * r₀ + apGamma ν * r₀)}

/-- Bounded vertical right target segment `{p | p 0 = γ(ν) r₀ + g ∧ p 1 ∈ [0, y_C + R_A]}`. -/
def twoGoalRightTarget (ν r₀ g : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 = apGamma ν * r₀ + g ∧ p 1 ∈ Icc 0 (apAlpha ν * r₀ + apGamma ν * r₀)}

/-- Definitional unfolding of `twoGoalPursuer`. -/
theorem twoGoalPursuer_def : twoGoalPursuer = vec2 0 0 := rfl

/-- Definitional unfolding of `twoGoalEvader`. -/
theorem twoGoalEvader_def (r₀ : ℝ) : twoGoalEvader r₀ = vec2 0 r₀ := rfl

/-- Definitional unfolding of `twoGoalLeftCrit`. -/
theorem twoGoalLeftCrit_def (ν r₀ : ℝ) :
    twoGoalLeftCrit ν r₀ = vec2 (-(apGamma ν * r₀)) (apAlpha ν * r₀) := rfl

/-- Definitional unfolding of `twoGoalRightCrit`. -/
theorem twoGoalRightCrit_def (ν r₀ : ℝ) :
    twoGoalRightCrit ν r₀ = vec2 (apGamma ν * r₀) (apAlpha ν * r₀) := rfl

/-- Apollonius center `(0, α(ν) r₀)` of the symmetric two-target initial configuration. -/
theorem twoGoal_apCenter (ν r₀ : ℝ) :
    apCenter ν (twoGoalEvader r₀) twoGoalPursuer = vec2 0 (apAlpha ν * r₀) := by
  rw [apCenter_def, twoGoalEvader_def, twoGoalPursuer_def, vec2_zero_zero, smul_zero, sub_zero,
    vec2_smul, mul_zero]

/-- Apollonius radius `γ(ν) r₀` of the symmetric two-target initial configuration for `r₀ ≥ 0`. -/
theorem twoGoal_apRadius (ν : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    apRadius ν (twoGoalEvader r₀) twoGoalPursuer = apGamma ν * r₀ := by
  rw [apRadius_def, twoGoalEvader_def, twoGoalPursuer_def, vec2_zero_zero, sub_zero, norm_vec2,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr₀]

/-- Both symmetric critical points `I₁` and `I₂` lie on the initial Apollonius circle. -/
theorem twoGoal_critPts_mem_apCircle {ν r₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hr₀ : 0 ≤ r₀) :
    twoGoalLeftCrit ν r₀ ∈ apCircle ν (twoGoalEvader r₀) twoGoalPursuer ∧
    twoGoalRightCrit ν r₀ ∈ apCircle ν (twoGoalEvader r₀) twoGoalPursuer := by
  have hR : 0 ≤ apGamma ν * r₀ := mul_nonneg (apGamma_nonneg hν₀ hν₁) hr₀
  constructor
  · rw [mem_apCircle_iff, twoGoal_apCenter, twoGoal_apRadius ν hr₀, twoGoalLeftCrit_def,
      vec2_sub, sub_self, sub_zero, norm_vec2, zero_pow two_ne_zero, add_zero, neg_sq,
      Real.sqrt_sq hR]
  · rw [mem_apCircle_iff, twoGoal_apCenter, twoGoal_apRadius ν hr₀, twoGoalRightCrit_def,
      vec2_sub, sub_self, sub_zero, norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR]

private lemma abs_coord0_le_of_mem_apDisk_twoGoal {ν r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ apDisk ν (twoGoalEvader r₀) twoGoalPursuer) :
    |p 0| ≤ apGamma ν * r₀ := by
  rw [mem_apDisk_iff, twoGoal_apCenter, twoGoal_apRadius ν hr₀] at hp
  have hsub0 : p 0 = (p - vec2 0 (apAlpha ν * r₀)) 0 := by simp
  refine (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩).trans' (by rw [hsub0, ← Real.sqrt_sq_eq_abs])
    |>.trans hp
  rw [norm_sq_fin2]; linarith [sq_nonneg ((p - vec2 0 (apAlpha ν * r₀)) 1)]

/-- For `g > 0`, the initial Apollonius disk is disjoint from both vertical target lines (and
hence from both target segments). -/
theorem twoGoal_apDisk_disjoint_targets {ν r₀ g : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hr₀ : 0 ≤ r₀) (hg : 0 < g) :
    Disjoint (apDisk ν (twoGoalEvader r₀) twoGoalPursuer) (twoGoalLeftLine ν r₀ g) ∧
    Disjoint (apDisk ν (twoGoalEvader r₀) twoGoalPursuer) (twoGoalRightLine ν r₀ g) := by
  have hR : 0 ≤ apGamma ν * r₀ := mul_nonneg (apGamma_nonneg hν₀ hν₁) hr₀
  refine ⟨Set.disjoint_left.mpr fun p hp hL ↦ ?_, Set.disjoint_left.mpr fun p hp hR' ↦ ?_⟩
  · have h0 := abs_coord0_le_of_mem_apDisk_twoGoal hr₀ hp
    rw [show p 0 = -(apGamma ν * r₀ + g) from hL, abs_neg, abs_of_nonneg (by linarith)] at h0
    linarith
  · have h0 := abs_coord0_le_of_mem_apDisk_twoGoal hr₀ hp
    rw [show p 0 = apGamma ν * r₀ + g from hR', abs_of_nonneg (by linarith)] at h0
    linarith

/-- On the vertical symmetry axis (`x_E 0 = 0` and `x_P 0 = 0`), `apCenter ν x_E x_P 0 = 0`,
and at the initial symmetric configuration both left and right target distances equal `g`,
realized at `I₁` and `I₂`. -/
theorem twoGoal_symmetry_distances {ν r₀ g : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hr₀ : 0 ≤ r₀) (hg : 0 < g) :
    (∀ xE xP : EuclideanSpace ℝ (Fin 2), xE 0 = 0 → xP 0 = 0 →
      apCenter ν xE xP 0 = 0) ∧
    (∀ p ∈ apDisk ν (twoGoalEvader r₀) twoGoalPursuer,
      (∀ q ∈ twoGoalLeftLine ν r₀ g, g ≤ dist p q) ∧
      (∀ q ∈ twoGoalRightLine ν r₀ g, g ≤ dist p q)) ∧
    Metric.infDist (twoGoalLeftCrit ν r₀) (twoGoalLeftTarget ν r₀ g) = g ∧
    Metric.infDist (twoGoalRightCrit ν r₀) (twoGoalRightTarget ν r₀ g) = g := by
  have haxis : ∀ xE xP : EuclideanSpace ℝ (Fin 2), xE 0 = 0 → xP 0 = 0 →
      apCenter ν xE xP 0 = 0 := fun xE xP hxE hxP ↦ by simp [apCenter_def, hxE, hxP]
  have hcoord_le : ∀ a b : EuclideanSpace ℝ (Fin 2), |a 0 - b 0| ≤ dist a b := fun a b ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [norm_sq_fin2]; simp only [PiLp.sub_apply]; linarith [sq_nonneg (a 1 - b 1)]
  have hlow : ∀ p ∈ apDisk ν (twoGoalEvader r₀) twoGoalPursuer,
      (∀ q ∈ twoGoalLeftLine ν r₀ g, g ≤ dist p q) ∧
      (∀ q ∈ twoGoalRightLine ν r₀ g, g ≤ dist p q) := by
    intro p hp
    have h0 := abs_coord0_le_of_mem_apDisk_twoGoal hr₀ hp
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · have hq' : q 0 = -(apGamma ν * r₀ + g) := hq
      have h1 : g ≤ p 0 - q 0 := by linarith [(abs_le.mp h0).1]
      exact h1.trans ((le_abs_self _).trans (hcoord_le p q))
    · have hq' : q 0 = apGamma ν * r₀ + g := hq
      have h1 : g ≤ q 0 - p 0 := by linarith [(abs_le.mp h0).2]
      exact h1.trans ((le_abs_self _).trans (by rw [dist_comm]; exact hcoord_le q p))
  have hy_mem : apAlpha ν * r₀ ∈ Icc 0 (apAlpha ν * r₀ + apGamma ν * r₀) :=
    ⟨mul_nonneg (apAlpha_pos hν₀ hν₁).le hr₀, by linarith [mul_nonneg (apGamma_nonneg hν₀ hν₁) hr₀]⟩
  let qL : EuclideanSpace ℝ (Fin 2) := vec2 (-(apGamma ν * r₀ + g)) (apAlpha ν * r₀)
  let qR : EuclideanSpace ℝ (Fin 2) := vec2 (apGamma ν * r₀ + g) (apAlpha ν * r₀)
  have hqL_mem : qL ∈ twoGoalLeftTarget ν r₀ g := ⟨rfl, hy_mem⟩
  have hqR_mem : qR ∈ twoGoalRightTarget ν r₀ g := ⟨rfl, hy_mem⟩
  have hcrit := twoGoal_critPts_mem_apCircle hν₀ hν₁ hr₀
  have hdistL : dist (twoGoalLeftCrit ν r₀) qL = g := by
    rw [dist_eq_norm, twoGoalLeftCrit_def, vec2_sub, sub_self,
      show -(apGamma ν * r₀) - -(apGamma ν * r₀ + g) = g by ring, norm_vec2,
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq hg.le]
  have hdistR : dist (twoGoalRightCrit ν r₀) qR = g := by
    rw [dist_eq_norm, twoGoalRightCrit_def, vec2_sub, sub_self,
      show apGamma ν * r₀ - (apGamma ν * r₀ + g) = -g by ring, norm_vec2,
      zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq hg.le]
  refine ⟨haxis, hlow, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · calc Metric.infDist (twoGoalLeftCrit ν r₀) (twoGoalLeftTarget ν r₀ g)
        ≤ dist (twoGoalLeftCrit ν r₀) qL := Metric.infDist_le_dist_of_mem hqL_mem
      _ = g := hdistL
  · exact (Metric.le_infDist ⟨qL, hqL_mem⟩).mpr fun q hq ↦
      (hlow _ (Metric.sphere_subset_closedBall hcrit.1)).1 q hq.1
  · calc Metric.infDist (twoGoalRightCrit ν r₀) (twoGoalRightTarget ν r₀ g)
        ≤ dist (twoGoalRightCrit ν r₀) qR := Metric.infDist_le_dist_of_mem hqR_mem
      _ = g := hdistR
  · exact (Metric.le_infDist ⟨qR, hqR_mem⟩).mpr fun q hq ↦
      (hlow _ (Metric.sphere_subset_closedBall hcrit.2)).2 q hq.1

/-- Explicit normalized critical direction vector `vec2 (s * ν) 1 / √(ν² + 1)` when `s² = 1`. -/
theorem twoGoal_unitVec_crit {ν r₀ s : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hr₀ : 0 < r₀)
    (hs : s ^ 2 = 1) :
    unitVec (vec2 (s * (apGamma ν * r₀)) (apAlpha ν * r₀)) =
      (Real.sqrt (ν ^ 2 + 1))⁻¹ • vec2 (s * ν) 1 := by
  have hα_pos : 0 < apAlpha ν := apAlpha_pos hν₀ hν₁
  have hα : 0 < apAlpha ν * r₀ := mul_pos hα_pos hr₀
  have hsqrt_ne : Real.sqrt (ν ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnorm : ‖vec2 (s * (apGamma ν * r₀)) (apAlpha ν * r₀)‖ =
      (apAlpha ν * r₀) * Real.sqrt (ν ^ 2 + 1) := by
    rw [norm_vec2, apGamma_def, show (s * (ν * apAlpha ν * r₀)) ^ 2 + (apAlpha ν * r₀) ^ 2 =
        (apAlpha ν * r₀) ^ 2 * (s ^ 2 * ν ^ 2 + 1) by ring,
      hs, one_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]
  rw [unitVec_def, hnorm, apGamma_def, vec2_smul, vec2_smul, vec2_ext_iff]
  constructor <;> field_simp [hα.ne', hα_pos.ne', hsqrt_ne]

/-- **Pursuit angle identity**: at the symmetric two-target configuration, the angle `ψ` between
`𝐫 = x_{E,0} - x_{P,0}` and `I₂ - x_{P,0}` (or `I₁ - x_{P,0}`) satisfies
`cos ψ = 1 / √(ν² + 1)`. -/
theorem twoGoal_cos_psi {ν r₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hr₀ : 0 < r₀) :
    ⟪unitVec (twoGoalEvader r₀ - twoGoalPursuer),
        unitVec (twoGoalRightCrit ν r₀ - twoGoalPursuer)⟫ = 1 / Real.sqrt (ν ^ 2 + 1) ∧
    ⟪unitVec (twoGoalEvader r₀ - twoGoalPursuer),
        unitVec (twoGoalLeftCrit ν r₀ - twoGoalPursuer)⟫ = 1 / Real.sqrt (ν ^ 2 + 1) := by
  have hr_unit : unitVec (twoGoalEvader r₀ - twoGoalPursuer) = vec2 0 1 := by
    rw [twoGoalEvader_def, twoGoalPursuer_def, vec2_zero_zero, sub_zero, unitVec_vec2_zero_pos hr₀]
  have hR : unitVec (twoGoalRightCrit ν r₀ - twoGoalPursuer) =
      (Real.sqrt (ν ^ 2 + 1))⁻¹ • vec2 ν 1 := by
    simpa [twoGoalRightCrit_def, twoGoalPursuer_def] using
      twoGoal_unitVec_crit hν₀ hν₁ hr₀ (s := 1) (one_pow 2)
  have hL : unitVec (twoGoalLeftCrit ν r₀ - twoGoalPursuer) =
      (Real.sqrt (ν ^ 2 + 1))⁻¹ • vec2 (-ν) 1 := by
    simpa [twoGoalLeftCrit_def, twoGoalPursuer_def] using
      twoGoal_unitVec_crit hν₀ hν₁ hr₀ (s := -1) (by norm_num)
  rw [hr_unit, hR, hL, real_inner_smul_right, real_inner_smul_right, inner_vec2, inner_vec2]
  constructor <;> ring_nf

section SeparationRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Repaired exact separation rate** (within `s : Set ℝ`): along differentiable trajectories
`x_E, x_P` with `x_E(t) ≠ x_P(t)`, `‖x_E - x_P‖` has derivative
`⟪unitVec (x_E t - x_P t), v_E - v_P⟫`. -/
theorem hasDerivWithinAt_norm_separation {xE xP : ℝ → E} {vE vP : E} {s : Set ℝ} {t : ℝ}
    (hxE : HasDerivWithinAt xE vE s t) (hxP : HasDerivWithinAt xP vP s t)
    (hne : xE t ≠ xP t) :
    HasDerivWithinAt (fun u ↦ ‖xE u - xP u‖) ⟪unitVec (xE t - xP t), vE - vP⟫ s t := by
  have hfd := (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hne)).comp_hasDerivWithinAt t
    (hxE.sub hxP)
  refine hfd.congr_deriv ?_
  simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, ← real_inner_smul_left, ← unitVec_def]

/-- **Repaired exact two-sided separation rate**: when `HasDerivAt xE vE t`, `HasDerivAt xP vP t`,
and `xE t ≠ xP t`, `HasDerivAt (fun u ↦ ‖xE u - xP u‖) ⟪unitVec (xE t - xP t), vE - vP⟫ t`. -/
theorem hasDerivAt_norm_separation {xE xP : ℝ → E} {vE vP : E} {t : ℝ}
    (hxE : HasDerivAt xE vE t) (hxP : HasDerivAt xP vP t) (hne : xE t ≠ xP t) :
    HasDerivAt (fun u ↦ ‖xE u - xP u‖) ⟪unitVec (xE t - xP t), vE - vP⟫ t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_norm_separation hxE.hasDerivWithinAt hxP.hasDerivWithinAt hne)

/-- The unnormalized inner product `⟪x_E(t) - x_P(t), v_E - v_P⟫` equals the derivative of
`(1 / 2) ‖x_E - x_P‖²`, not of `‖x_E - x_P‖`. -/
theorem hasDerivWithinAt_half_norm_sq_separation {xE xP : ℝ → E} {vE vP : E} {s : Set ℝ} {t : ℝ}
    (hxE : HasDerivWithinAt xE vE s t) (hxP : HasDerivWithinAt xP vP s t) :
    HasDerivWithinAt (fun u ↦ ‖xE u - xP u‖ ^ 2 / 2) ⟪xE t - xP t, vE - vP⟫ s t :=
  (((hxE.sub hxP).norm_sq).div_const 2).congr_deriv
    (by change 2 * ⟪xE t - xP t, vE - vP⟫ / 2 = ⟪xE t - xP t, vE - vP⟫; ring)

/-- Two-sided derivative of `(1 / 2) ‖x_E - x_P‖²`. -/
theorem hasDerivAt_half_norm_sq_separation {xE xP : ℝ → E} {vE vP : E} {t : ℝ}
    (hxE : HasDerivAt xE vE t) (hxP : HasDerivAt xP vP t) :
    HasDerivAt (fun u ↦ ‖xE u - xP u‖ ^ 2 / 2) ⟪xE t - xP t, vE - vP⟫ t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_half_norm_sq_separation hxE.hasDerivWithinAt hxP.hasDerivWithinAt)

end SeparationRate

/-- **Exact two-target separation rate** for straight-up evader `v_E = ν r̂` and pursuer aiming
at `I₂` or `I₁`: `⟪r̂, v_E - v_P⟫ = ν - 1 / √(ν² + 1)`, while
`⟪r, v_E - v_P⟫ = r₀ (ν - 1 / √(ν² + 1))`. -/
theorem twoGoal_separation_rate {ν r₀ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hr₀ : 0 < r₀) :
    let r₀Vec := twoGoalEvader r₀ - twoGoalPursuer
    let vE := ν • unitVec r₀Vec
    let vPR := unitVec (twoGoalRightCrit ν r₀ - twoGoalPursuer)
    let vPL := unitVec (twoGoalLeftCrit ν r₀ - twoGoalPursuer)
    ⟪unitVec r₀Vec, vE - vPR⟫ = ν - 1 / Real.sqrt (ν ^ 2 + 1) ∧
    ⟪unitVec r₀Vec, vE - vPL⟫ = ν - 1 / Real.sqrt (ν ^ 2 + 1) ∧
    ⟪r₀Vec, vE - vPR⟫ = r₀ * (ν - 1 / Real.sqrt (ν ^ 2 + 1)) ∧
    ⟪r₀Vec, vE - vPL⟫ = r₀ * (ν - 1 / Real.sqrt (ν ^ 2 + 1)) := by
  intro r₀Vec vE vPR vPL
  have hne : r₀Vec ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [r₀Vec, twoGoalEvader_def, twoGoalPursuer_def] at h1; linarith
  have hnorm : ‖r₀Vec‖ = r₀ := by
    rw [show r₀Vec = vec2 0 r₀ by simp [r₀Vec, twoGoalEvader_def, twoGoalPursuer_def], norm_vec2,
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr₀.le]
  obtain ⟨hcosR, hcosL⟩ := twoGoal_cos_psi hν₀ hν₁ hr₀
  have hidR : ⟪unitVec r₀Vec, vE - vPR⟫ = ν - 1 / Real.sqrt (ν ^ 2 + 1) := by
    rw [inner_sub_right, real_inner_smul_right, inner_unitVec_self hne, mul_one, hcosR]
  have hidL : ⟪unitVec r₀Vec, vE - vPL⟫ = ν - 1 / Real.sqrt (ν ^ 2 + 1) := by
    rw [inner_sub_right, real_inner_smul_right, inner_unitVec_self hne, mul_one, hcosL]
  refine ⟨hidR, hidL, ?_, ?_⟩
  · conv_lhs => rw [← norm_smul_unitVec r₀Vec, real_inner_smul_left, hnorm, hidR]
  · conv_lhs => rw [← norm_smul_unitVec r₀Vec, real_inner_smul_left, hnorm, hidL]

/-- Golden-ratio speed threshold `√((√5 - 1) / 2)`. -/
def goldenSeparationThreshold : ℝ := Real.sqrt ((Real.sqrt 5 - 1) / 2)

/-- Definitional unfolding of `goldenSeparationThreshold`. -/
theorem goldenSeparationThreshold_def :
    goldenSeparationThreshold = Real.sqrt ((Real.sqrt 5 - 1) / 2) := rfl

/-- Squared identity for `goldenSeparationThreshold`. -/
theorem goldenSeparationThreshold_sq :
    goldenSeparationThreshold ^ 2 = (Real.sqrt 5 - 1) / 2 := by
  rw [goldenSeparationThreshold_def, Real.sq_sqrt]
  linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 5)]

/-- Positivity of `goldenSeparationThreshold`. -/
theorem goldenSeparationThreshold_pos : 0 < goldenSeparationThreshold := by
  rw [goldenSeparationThreshold_def, Real.sqrt_pos]
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 5)]

/-- Numerical enclosure `786 / 1000 < √((√5 - 1) / 2) < 787 / 1000`. -/
theorem goldenSeparationThreshold_bounds :
    (786 / 1000 : ℝ) < goldenSeparationThreshold ∧
    goldenSeparationThreshold < (787 / 1000 : ℝ) := by
  have h5_low : 2 * (786 / 1000 : ℝ) ^ 2 + 1 < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5_high : Real.sqrt 5 < 2 * (787 / 1000 : ℝ) ^ 2 + 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor
  · refine (sq_lt_sq₀ (by norm_num) goldenSeparationThreshold_pos.le).mp ?_
    rw [goldenSeparationThreshold_sq]; linarith
  · refine (sq_lt_sq₀ goldenSeparationThreshold_pos.le (by norm_num)).mp ?_
    rw [goldenSeparationThreshold_sq]; linarith

private lemma golden_sq_factor (ν : ℝ) :
    ν ^ 2 * (ν ^ 2 + 1) - 1 =
      (ν ^ 2 + 1 / 2 - Real.sqrt 5 / 2) * (ν ^ 2 + 1 / 2 + Real.sqrt 5 / 2) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Golden-ratio speed threshold equivalence**: for `ν > 0`,
`0 < ν - 1 / √(ν² + 1) ↔ √((√5 - 1) / 2) < ν`. -/
theorem twoGoal_positive_separation_iff {ν : ℝ} (hν : 0 < ν) :
    0 < ν - 1 / Real.sqrt (ν ^ 2 + 1) ↔ goldenSeparationThreshold < ν := by
  have hrad : 0 < Real.sqrt (ν ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < ν ^ 2 + 1 / 2 + Real.sqrt 5 / 2 := by positivity
  rw [sub_pos, div_lt_iff₀ hrad, ← sq_lt_sq₀ zero_le_one (mul_pos hν hrad).le, one_pow,
    mul_pow, Real.sq_sqrt (by positivity), ← sq_lt_sq₀ goldenSeparationThreshold_pos.le hν.le,
    goldenSeparationThreshold_sq, ← sub_pos (b := 1), golden_sq_factor,
    mul_pos_iff_of_pos_right hsum]
  constructor <;> intro h <;> linarith

private lemma twoGoal_zero_separation_iff {ν : ℝ} (hν : 0 < ν) :
    ν - 1 / Real.sqrt (ν ^ 2 + 1) = 0 ↔ ν = goldenSeparationThreshold := by
  have hrad : 0 < Real.sqrt (ν ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsum : ν ^ 2 + 1 / 2 + Real.sqrt 5 / 2 ≠ 0 := by positivity
  rw [sub_eq_zero, eq_div_iff hrad.ne', ← sq_eq_sq₀ (mul_pos hν hrad).le zero_le_one, one_pow,
    mul_pow, Real.sq_sqrt (by positivity), ← sq_eq_sq₀ hν.le goldenSeparationThreshold_pos.le,
    goldenSeparationThreshold_sq, ← sub_eq_zero (b := 1), golden_sq_factor, mul_eq_zero,
    or_iff_left hsum]
  constructor <;> intro h <;> linarith

/-- Negative threshold equivalence: for `ν > 0`, `ν - 1 / √(ν² + 1) < 0 ↔ ν < √((√5 - 1) / 2)`. -/
theorem twoGoal_negative_separation_iff {ν : ℝ} (hν : 0 < ν) :
    ν - 1 / Real.sqrt (ν ^ 2 + 1) < 0 ↔ ν < goldenSeparationThreshold := by
  rcases lt_trichotomy ν goldenSeparationThreshold with hlt | heq | hgt
  · have hpos := (twoGoal_positive_separation_iff hν).not.mpr hlt.not_gt
    have hzer := (twoGoal_zero_separation_iff hν).not.mpr hlt.ne
    exact ⟨fun _ ↦ hlt, fun _ ↦ lt_of_le_of_ne (not_lt.mp hpos) hzer⟩
  · have hzer := (twoGoal_zero_separation_iff hν).mpr heq
    exact ⟨fun h ↦ absurd hzer h.ne, fun h ↦ absurd heq h.ne⟩
  · have hpos := (twoGoal_positive_separation_iff hν).mpr hgt
    exact ⟨fun h ↦ absurd (hpos.trans h) (lt_irrefl 0), fun h ↦ absurd hgt h.not_gt⟩

/-- **General evader separation growth above the golden-ratio threshold**:
in the symmetric two-target configuration with `r₀ > 0` and any `ν ∈ (√((√5 - 1)/2), 1)`, if the
evader moves straight up at speed `ν` and the pursuer moves toward `I₂` (or symmetrically `I₁`) at
unit speed, the separation rate at `t = 0` is strictly positive and `r₀ < ‖x_E(t) - x_P(t)‖` for
all `t > 0`. -/
theorem evader_escapes_symm_twoGoal {ν r₀ : ℝ} (hν_gt : goldenSeparationThreshold < ν)
    (hν₁ : ν < 1) (hr₀ : 0 < r₀) :
    let xP₀ := twoGoalPursuer
    let xE₀ := twoGoalEvader r₀
    let uE := unitVec (xE₀ - xP₀)
    let vP := unitVec (twoGoalRightCrit ν r₀ - xP₀)
    let xE := constHeadingEvader xE₀ ν uE
    let xP := constHeadingEvader xP₀ 1 vP
    IsSimpleMotionCurve xE₀ 0 ν xE ∧ IsSimpleMotionCurve xP₀ 0 1 xP ∧
    0 < ν - 1 / Real.sqrt (ν ^ 2 + 1) ∧
    HasDerivAt (fun t ↦ ‖xE t - xP t‖) (ν - 1 / Real.sqrt (ν ^ 2 + 1)) 0 ∧
    ∀ t : ℝ, 0 < t → r₀ < ‖xE t - xP t‖ := by
  intro xP₀ xE₀ uE vP xE xP
  have hν₀ : 0 < ν := goldenSeparationThreshold_pos.trans hν_gt
  have hpos_rate : 0 < ν - 1 / Real.sqrt (ν ^ 2 + 1) :=
    (twoGoal_positive_separation_iff hν₀).mpr hν_gt
  have hr₀_ne : xE₀ - xP₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [xE₀, xP₀, twoGoalEvader_def, twoGoalPursuer_def] at h1; linarith
  have hI₂_ne : twoGoalRightCrit ν r₀ - xP₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [xP₀, twoGoalRightCrit_def, twoGoalPursuer_def, vec2_zero_zero, sub_zero, vec2_one,
      PiLp.zero_apply] at h1
    linarith [mul_pos (apAlpha_pos hν₀.le hν₁) hr₀]
  have hxE_der := hasDerivAt_constHeadingEvader xE₀ ν uE 0
  have hxP_der : HasDerivAt xP vP 0 := by
    simpa only [one_smul] using hasDerivAt_constHeadingEvader xP₀ 1 vP 0
  have hsep_der : HasDerivAt (fun t ↦ ‖xE t - xP t‖) (ν - 1 / Real.sqrt (ν ^ 2 + 1)) 0 := by
    have h0 := hasDerivAt_norm_separation hxE_der hxP_der
      (sub_ne_zero.mp (by simpa [xE, xP] using hr₀_ne))
    simpa [xE, xP, uE, vP, xE₀, xP₀, (twoGoal_separation_rate hν₀.le hν₁ hr₀).1] using h0
  have hnorm_init : ‖xE₀ - xP₀‖ = r₀ := by
    rw [show xE₀ - xP₀ = vec2 0 r₀ by simp [xE₀, xP₀, twoGoalEvader_def, twoGoalPursuer_def],
      norm_vec2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr₀.le]
  refine ⟨isSimpleMotionCurve_constHeadingEvader xE₀ hν₀.le (norm_unitVec hr₀_ne).le,
    isSimpleMotionCurve_constHeadingEvader xP₀ zero_le_one (norm_unitVec hI₂_ne).le,
    hpos_rate, hsep_der, fun t ht ↦ (sq_lt_sq₀ hr₀.le (norm_nonneg _)).mp ?_⟩
  rw [show xE t - xP t = (xE₀ - xP₀) + t • (ν • uE - vP) by
      simp only [xE, xP, constHeadingEvader_def]; module,
    norm_add_sq_real, hnorm_init, real_inner_smul_right,
    (twoGoal_separation_rate hν₀.le hν₁ hr₀).2.2.1]
  nlinarith [sq_nonneg ‖t • (ν • uE - vP)‖, mul_pos ht (mul_pos hr₀ hpos_rate)]

/-- **Evader escape witness at `ν = 4 / 5`**: specialization of `evader_escapes_symm_twoGoal` at
`ν = 4 / 5 > 0.787 > √((√5 - 1) / 2)`. -/
theorem evader_escapes_symm_twoGoal_at_four_fifths {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let ν : ℝ := 4 / 5
    let xP₀ := twoGoalPursuer
    let xE₀ := twoGoalEvader r₀
    let uE := unitVec (xE₀ - xP₀)
    let vP := unitVec (twoGoalRightCrit ν r₀ - xP₀)
    let xE := constHeadingEvader xE₀ ν uE
    let xP := constHeadingEvader xP₀ 1 vP
    IsSimpleMotionCurve xE₀ 0 ν xE ∧ IsSimpleMotionCurve xP₀ 0 1 xP ∧
    0 < ν - 1 / Real.sqrt (ν ^ 2 + 1) ∧
    HasDerivAt (fun t ↦ ‖xE t - xP t‖) (ν - 1 / Real.sqrt (ν ^ 2 + 1)) 0 ∧
    ∀ t : ℝ, 0 < t → r₀ < ‖xE t - xP t‖ :=
  evader_escapes_symm_twoGoal (goldenSeparationThreshold_bounds.2.trans (by norm_num))
    (by norm_num) hr₀

/-- **Counterexample for the unnormalized separation-rate formula**: at `r₀ = 2` and `ν = 4 / 5`,
all standing hypotheses hold, yet `deriv (fun t ↦ ‖xE t - xP t‖) 0 = ν - 1 / √(ν² + 1)`
strictly differs from both `⟪r₀, vE - vP⟫` and `r₀ * (ν - 1 / √(ν² + 1))` (off by factor
`r₀ = 2`), while `deriv (fun t ↦ ‖xE t - xP t‖ ^ 2 / 2) 0 = ⟪r₀, vE - vP⟫`. -/
theorem erratum_appendix_separation_rate_formula :
    let ν : ℝ := 4 / 5
    let r₀ : ℝ := 2
    let xP₀ := twoGoalPursuer
    let xE₀ := twoGoalEvader r₀
    let uE := unitVec (xE₀ - xP₀)
    let vE := ν • uE
    let vP := unitVec (twoGoalRightCrit ν r₀ - xP₀)
    let xE := constHeadingEvader xE₀ ν uE
    let xP := constHeadingEvader xP₀ 1 vP
    0 < ν ∧ ν < 1 ∧ 0 < r₀ ∧
    IsSimpleMotionCurve xE₀ 0 ν xE ∧ IsSimpleMotionCurve xP₀ 0 1 xP ∧
    deriv (fun t ↦ ‖xE t - xP t‖) 0 = ν - 1 / Real.sqrt (ν ^ 2 + 1) ∧
    deriv (fun t ↦ ‖xE t - xP t‖) 0 ≠ ⟪xE₀ - xP₀, vE - vP⟫ ∧
    deriv (fun t ↦ ‖xE t - xP t‖) 0 ≠ r₀ * (ν - 1 / Real.sqrt (ν ^ 2 + 1)) ∧
    deriv (fun t ↦ ‖xE t - xP t‖ ^ 2 / 2) 0 = ⟪xE₀ - xP₀, vE - vP⟫ := by
  intro ν r₀ xP₀ xE₀ uE vE vP xE xP
  have hν₀ : (0 : ℝ) < ν := by norm_num [ν]
  have hν₁ : ν < 1 := by norm_num [ν]
  have hr₀ : (0 : ℝ) < r₀ := by norm_num [r₀]
  obtain ⟨hxE_smc, hxP_smc, _, hsep_der, _⟩ := evader_escapes_symm_twoGoal_at_four_fifths hr₀
  have hderiv_eq := hsep_der.deriv
  have hinner := (twoGoal_separation_rate hν₀.le hν₁ hr₀).2.2.1
  have hne_mul : ν - 1 / Real.sqrt (ν ^ 2 + 1) ≠ r₀ * (ν - 1 / Real.sqrt (ν ^ 2 + 1)) := by
    dsimp only [r₀]; linarith
  have hxE_der := hasDerivAt_constHeadingEvader xE₀ ν uE 0
  have hxP_der : HasDerivAt xP vP 0 := by
    simpa only [one_smul] using hasDerivAt_constHeadingEvader xP₀ 1 vP 0
  have hhalf : deriv (fun t ↦ ‖xE t - xP t‖ ^ 2 / 2) 0 = ⟪xE₀ - xP₀, vE - vP⟫ := by
    simpa [xE, xP] using (hasDerivAt_half_norm_sq_separation hxE_der hxP_der).deriv
  exact ⟨hν₀, hν₁, hr₀, hxE_smc, hxP_smc, hderiv_eq, hderiv_eq.symm ▸ hinner ▸ hne_mul,
    hderiv_eq.symm ▸ hne_mul, hhalf⟩

end TwoTargetSingularSurface

end Papers.arxiv_2111_09205

end
