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

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2104_10537.MassConservation

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Spatial Variation Decomposition of Momentum Potential and Interior Radon--Nikodym Law

This module establishes universal one-sided spatial limits for `momentumPotential`, constructs its
monotone Stieltjes variation decomposition $q(\cdot, t) = f_+(\cdot, t) - f_-(\cdot, t)$ with
associated Radon measures on $(0, \infty)$, proves symmetric ball-ratio convergence
$(q^+(x+r, t) - q^-(x-r, t)) / (m^+(x+r, t) - m^-(x-r, t)) \to u(x, t)$ on the support of
`interiorMassMeasure`, and derives the Radon--Nikodym identity $dq = u \, dm$ on sub-intervals
$(a, b] \subseteq (0, \infty)$ (`arXiv:2104.10537v1`) under standard Lean axioms.

## Main declarations

- `velocitySupBound`, `velocitySupBound_def`, `velocitySupBound_spec`: uniform positive velocity
  bound $\max(1, \sup_{[0, \infty)} |u_0|, \sup_{[0, \infty)} u_b)$.
- `tendsto_momentumPotential_nhdsGT`, `tendsto_momentumPotential_nhdsLT`,
  `ae_eq_rightLim_momentumPotential`: universal one-sided spatial limits and Lebesgue a.e.
  agreement of `rightLim (momentumPotential · t)` with `momentumPotential · t`.
- `momentumPosStieltjes`, `momentumNegStieltjes`, `momentumPosStieltjes_apply`,
  `momentumNegStieltjes_apply`, `momentumPosStieltjes_add_momentumNegStieltjes`,
  `momentumPosStieltjes_sub_momentumNegStieltjes`, `momentumPosMeasure`, `momentumNegMeasure`,
  `momentumPosMeasure_def`, `momentumNegMeasure_def`, `momentumPosMeasure_Ioc`,
  `momentumNegMeasure_Ioc`, `momentumPosMeasure_add_momentumNegMeasure`: positive and negative
  monotone Stieltjes parts of $q(\cdot, t)$ and their Radon measures restricted to $(0, \infty)$.
- `tendsto_momentum_mass_ball_ratio`, `rnDeriv_momentumPos_sub_momentumNeg_ae_eq`,
  `rightLim_momentumPotential_sub_eq_setIntegral_velocity`: symmetric ball-ratio derivative,
  a.e. difference of Radon--Nikodym derivatives, and the fundamental integral law
  $q^+(b, t) - q^+(a, t) = \int_{(a, b]} u(x, t) \, dm(dx, t)$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma `` part (i) (lines 928--983): `tendsto_momentum_mass_ball_ratio`,
    `rnDeriv_momentumPos_sub_momentumNeg_ae_eq`,
    `rightLim_momentumPotential_sub_eq_setIntegral_velocity`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Monotone Variation Helpers and One-Sided Limits of `momentumPotential` -/

section MeasureAndStieltjesHelpers

private lemma tendsto_leftLim_nhdsLT_of_monotone {g : ℝ → ℝ} (hg : Monotone g) (x : ℝ) :
    Tendsto (Function.leftLim g) (𝓝[<] x) (𝓝 (Function.leftLim g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := (Metric.tendsto_nhds.mp (hg.tendsto_leftLim x)) ε hε
  obtain ⟨δ, hδ, hIoo⟩ := Metric.mem_nhdsWithin_iff.mp hlim
  set y := x - δ / 2
  have hyx : y < x := by dsimp only [y]; linarith
  have hy : dist (g y) (Function.leftLim g x) < ε := by
    refine hIoo ⟨?_, hyx⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : |y - x| = δ / 2 := by
      rw [show y - x = -(δ / 2) by dsimp only [y]; ring, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  filter_upwards [Ioo_mem_nhdsLT hyx] with z hz
  have h1 : g y ≤ Function.leftLim g z := hg.le_leftLim hz.1
  have h2 : Function.leftLim g z ≤ Function.leftLim g x :=
    (hg.leftLim_le le_rfl).trans (hg.le_leftLim hz.2)
  rw [Real.dist_eq] at hy ⊢
  rw [abs_lt] at hy ⊢
  exact ⟨by linarith, by linarith⟩

private lemma stieltjesFunction_smul_apply (c : ℝ≥0) (f : StieltjesFunction ℝ) (x : ℝ) :
    (c • f) x = (c : ℝ) * f x := rfl

/-- Uniform positive velocity bound $\max(1, \sup_{[0, \infty)} |u_0|, \sup_{[0, \infty)} u_b)$
used in the monotone variation decomposition of `momentumPotential`. -/
noncomputable def velocitySupBound (u₀ u_b : ℝ → ℝ) : ℝ :=
  max 1 (max (sSup ((fun η ↦ |u₀ η|) '' Set.Ici 0)) (sSup (u_b '' Set.Ici 0)))

/-- Unfolding equation for `velocitySupBound`. -/
theorem velocitySupBound_def (u₀ u_b : ℝ → ℝ) :
    velocitySupBound u₀ u_b =
      max 1 (max (sSup ((fun η ↦ |u₀ η|) '' Set.Ici 0)) (sSup (u_b '' Set.Ici 0))) := by rfl

/-- Bounds satisfied by `velocitySupBound`: `1 ≤ velocitySupBound u₀ u_b`,
`|u₀ η| ≤ velocitySupBound u₀ u_b`, and `u_b η ≤ velocitySupBound u₀ u_b` for all `η ≥ 0`. -/
theorem velocitySupBound_spec {u₀ u_b : ℝ → ℝ}
    (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) :
    1 ≤ velocitySupBound u₀ u_b ∧
      (∀ η ≥ 0, |u₀ η| ≤ velocitySupBound u₀ u_b) ∧
      (∀ η ≥ 0, u_b η ≤ velocitySupBound u₀ u_b) := by
  rw [velocitySupBound_def]
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M₀, _, hM₀⟩
  rcases exists_pos_ub_le hub_bdd with ⟨M_b, _, hMb⟩
  have hbdd₀ : BddAbove ((fun η ↦ |u₀ η|) '' Set.Ici 0) :=
    ⟨M₀, by rintro _ ⟨η, hη, rfl⟩; exact hM₀ η hη⟩
  have hbdd_b : BddAbove (u_b '' Set.Ici 0) :=
    ⟨M_b, by rintro _ ⟨η, hη, rfl⟩; exact hMb η hη⟩
  refine ⟨le_max_left _ _, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · exact (le_csSup hbdd₀ ⟨η, hη, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right 1 _))
  · exact (le_csSup hbdd_b ⟨η, hη, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right 1 _))

end MeasureAndStieltjesHelpers

section MomentumVariationAndLimits

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Universal spatial right-limit convergence of `momentumPotential` for every `x : ℝ` and
`t ≥ 0`. -/
theorem tendsto_momentumPotential_nhdsGT {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
  rcases lt_or_ge x 0 with hx_neg | hx_nn
  · have hlim : Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
        (𝓝 (momentumPotential ρ₀ u₀ ρ_b u_b 0 t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx_neg] with z hz
      rw [momentumPotential_of_nonpos hz.2.le, momentumPotential_zero]
    rwa [rightLim_eq_of_tendsto hlim]
  · rcases le_or_gt (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hle | hgt
    · have hlim := tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_nn hle
      rwa [rightLim_eq_of_tendsto hlim]
    · have hlim := tendsto_momentumPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_nn ht hgt
      rwa [rightLim_eq_of_tendsto hlim]

/-- Universal spatial left-limit convergence of `momentumPotential` for every `x > 0` and
`t ≥ 0`. -/
theorem tendsto_momentumPotential_nhdsLT {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
  rcases lt_or_ge (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hlt | hge
  · have hlim := tendsto_momentumPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt
    rwa [leftLim_eq_of_tendsto hlim]
  · have hlim := tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hge
    rwa [leftLim_eq_of_tendsto hlim]

private noncomputable def momentumPosFun (t x : ℝ) : ℝ :=
  (velocitySupBound u₀ u_b * massPotential ρ₀ u₀ ρ_b u_b x t +
    momentumPotential ρ₀ u₀ ρ_b u_b x t) / 2

private noncomputable def momentumNegFun (t x : ℝ) : ℝ :=
  (velocitySupBound u₀ u_b * massPotential ρ₀ u₀ ρ_b u_b x t -
    momentumPotential ρ₀ u₀ ρ_b u_b x t) / 2

private lemma monotone_momentumPosFun (t : ℝ) :
    Monotone (momentumPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) := by
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  intro x₁ x₂ hx
  have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le hx (t := t)
  rw [max_self] at hb
  dsimp only [momentumPosFun]
  linarith [(abs_le.mp hb).1]

private lemma monotone_momentumNegFun (t : ℝ) :
    Monotone (momentumNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) := by
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  intro x₁ x₂ hx
  have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le hx (t := t)
  rw [max_self] at hb
  dsimp only [momentumNegFun]
  linarith [(abs_le.mp hb).2]

/-- Positive monotone Stieltjes variation component `(V * m + q)⁺ / 2` of `momentumPotential` at
fixed time `t`. -/
noncomputable def momentumPosStieltjes (t : ℝ) : StieltjesFunction ℝ :=
  (monotone_momentumPosFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).stieltjesFunction

/-- Negative monotone Stieltjes variation component `(V * m - q)⁺ / 2` of `momentumPotential` at
fixed time `t`. -/
noncomputable def momentumNegStieltjes (t : ℝ) : StieltjesFunction ℝ :=
  (monotone_momentumNegFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).stieltjesFunction

/-- Pointwise evaluation of `momentumPosStieltjes` for `t ≥ 0` in terms of right limits of
`massPotential` and `momentumPotential`. -/
theorem momentumPosStieltjes_apply {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      (velocitySupBound u₀ u_b *
          Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x +
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_rightLim x
  have hq := tendsto_momentumPotential_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  exact rightLim_eq_of_tendsto (((hm.const_mul _).add hq).div_const 2)

/-- Pointwise evaluation of `momentumNegStieltjes` for `t ≥ 0` in terms of right limits of
`massPotential` and `momentumPotential`. -/
theorem momentumNegStieltjes_apply {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      (velocitySupBound u₀ u_b *
          Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_rightLim x
  have hq := tendsto_momentumPotential_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  exact rightLim_eq_of_tendsto (((hm.const_mul _).sub hq).div_const 2)

private lemma leftLim_momentumPosStieltjes_of_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Function.leftLim (momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x =
      (velocitySupBound u₀ u_b *
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x +
        Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hmono_p := monotone_momentumPosFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  rw [show Function.leftLim (momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x =
      Function.leftLim (momentumPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) x from
    leftLim_rightLim (hmono_p.tendsto_leftLim x)]
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_leftLim x
  have hq := tendsto_momentumPotential_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  exact leftLim_eq_of_tendsto (((hm.const_mul _).add hq).div_const 2)

private lemma leftLim_momentumNegStieltjes_of_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Function.leftLim (momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x =
      (velocitySupBound u₀ u_b *
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
        Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x) / 2 := by
  have hmono_n := monotone_momentumNegFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  rw [show Function.leftLim (momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x =
      Function.leftLim (momentumNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) x from
    leftLim_rightLim (hmono_n.tendsto_leftLim x)]
  have hm := (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_leftLim x
  have hq := tendsto_momentumPotential_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  exact leftLim_eq_of_tendsto (((hm.const_mul _).sub hq).div_const 2)

/-- At fixed `t ≥ 0`, `x ↦ rightLim (momentumPotential · t) x` agrees with `momentumPotential · t`
outside a countable set, hence almost everywhere with respect to Lebesgue measure. -/
theorem ae_eq_rightLim_momentumPotential {t : ℝ} (ht : 0 ≤ t) :
    (fun x ↦ Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x) =ᵐ[volume]
      fun x ↦ momentumPotential ρ₀ u₀ ρ_b u_b x t := by
  have hmono_p := monotone_momentumPosFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hmono_n := monotone_momentumNegFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hp : (fun x ↦ hmono_p.stieltjesFunction x) =ᵐ[volume]
      momentumPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t := by
    have hsub : {z | hmono_p.stieltjesFunction z ≠
        momentumPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t z} ⊆
        {z | ¬ ContinuousAt (momentumPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) z} :=
      fun z hneq hcont ↦ hneq (hmono_p.continuousWithinAt_Ioi_iff_rightLim_eq.mp
        hcont.continuousWithinAt)
    exact MeasureTheory.ae_iff.mpr ((hmono_p.countable_not_continuousAt.mono hsub).measure_zero _)
  have hn : (fun x ↦ hmono_n.stieltjesFunction x) =ᵐ[volume]
      momentumNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t := by
    have hsub : {z | hmono_n.stieltjesFunction z ≠
        momentumNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t z} ⊆
        {z | ¬ ContinuousAt (momentumNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t) z} :=
      fun z hneq hcont ↦ hneq (hmono_n.continuousWithinAt_Ioi_iff_rightLim_eq.mp
        hcont.continuousWithinAt)
    exact MeasureTheory.ae_iff.mpr ((hmono_n.countable_not_continuousAt.mono hsub).measure_zero _)
  filter_upwards [hp, hn] with x hxp hxn
  have hap_p := momentumPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  have hap_n := momentumNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x
  have hxp' : momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      momentumPosFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t x := hxp
  have hxn' : momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      momentumNegFun (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) t x := hxn
  dsimp only [momentumPosFun, momentumNegFun] at hxp' hxn'
  linarith

/-- Sum identity for the positive and negative Stieltjes functions:
`momentumPosStieltjes t + momentumNegStieltjes t =
  (velocitySupBound u₀ u_b).toNNReal • massStieltjes t`. -/
theorem momentumPosStieltjes_add_momentumNegStieltjes {t : ℝ} (ht : 0 ≤ t) :
    momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t +
      momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      Real.toNNReal (velocitySupBound u₀ u_b) •
        massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  have hV0 : 0 ≤ velocitySupBound u₀ u_b :=
    zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  ext x
  rw [StieltjesFunction.add_apply, stieltjesFunction_smul_apply,
    Real.coe_toNNReal _ hV0, massStieltjes_apply,
    momentumPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x,
    momentumNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x]
  ring

/-- Difference identity for the positive and negative Stieltjes functions:
`momentumPosStieltjes t x - momentumNegStieltjes t x = rightLim (momentumPotential · t) x`. -/
theorem momentumPosStieltjes_sub_momentumNegStieltjes {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x -
      momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x := by
  rw [momentumPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x,
    momentumNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht x]
  ring

end MomentumVariationAndLimits

/-! ### 2. Symmetric Ball Ratio, Radon Decomposition, and `dq = u dm` Integral Identity -/

section InitialIncrementSqueeze

variable {ρ₀ u₀ : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

private lemma init_increment_squeeze {x₁ x₂ t y₁ y₂ : ℝ} (ht : 0 < t)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (hmin₁ : y₁ ∈ initArgmin ρ₀ u₀ x₁ t) (hmin₂ : y₂ ∈ initArgmin ρ₀ u₀ x₂ t) :
    ((x₁ - y₂) / t) * (∫ η in y₁..y₂, ρ₀ η) ≤ (∫ η in y₁..y₂, ρ₀ η * u₀ η) ∧
      (∫ η in y₁..y₂, ρ₀ η * u₀ η) ≤ ((x₂ - y₁) / t) * (∫ η in y₁..y₂, ρ₀ η) := by
  have hy₂ : 0 ≤ y₂ := hy₁.trans hy
  have hle₁ : initPotentialFun ρ₀ u₀ y₁ x₁ t ≤ initPotentialFun ρ₀ u₀ y₂ x₁ t :=
    hmin₁.2.le.trans (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂ x₁ t)
  have hle₂ : initPotentialFun ρ₀ u₀ y₂ x₂ t ≤ initPotentialFun ρ₀ u₀ y₁ x₂ t :=
    hmin₂.2.le.trans (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁ x₂ t)
  have hsub₁ := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hy₁ hy₂ x₁ t
  have hsub₂ := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
    hy₁ hy₂ x₂ t
  have hint_ρ := intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hy₁ hy₂
  have hint_uρ := intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁ hy₂
  have hcomm : (∫ η in y₁..y₂, ρ₀ η * u₀ η) = ∫ η in y₁..y₂, u₀ η * ρ₀ η :=
    intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
  rw [hcomm]
  have hmono_up : (∫ η in y₁..y₂, (t * u₀ η + η - x₁) * ρ₀ η) ≤
      ∫ η in y₁..y₂, (t * u₀ η + y₂ - x₁) * ρ₀ η := by
    refine intervalIntegral.integral_mono_on hy
      (intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x₁ t hy₁ hy₂)
      ((hint_uρ.const_mul t).add (hint_ρ.const_mul (y₂ - x₁)) |>.congr
        fun η _ ↦ by simp only [Pi.mul_apply]; ring) fun η hη ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hη.2]) (hρ₀_pos η (hy₁.trans hη.1)).le
  have hmono_low : (∫ η in y₁..y₂, (t * u₀ η + y₁ - x₂) * ρ₀ η) ≤
      ∫ η in y₁..y₂, (t * u₀ η + η - x₂) * ρ₀ η := by
    refine intervalIntegral.integral_mono_on hy
      ((hint_uρ.const_mul t).add (hint_ρ.const_mul (y₁ - x₂)) |>.congr
        fun η _ ↦ by simp only [Pi.mul_apply]; ring)
      (intervalIntegrable_initPotentialIntegrand hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd x₂ t hy₁ hy₂)
      fun η hη ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hη.1]) (hρ₀_pos η (hy₁.trans hη.1)).le
  have hsplit₁ : (∫ η in y₁..y₂, (t * u₀ η + y₂ - x₁) * ρ₀ η) =
      t * (∫ η in y₁..y₂, u₀ η * ρ₀ η) + (y₂ - x₁) * ∫ η in y₁..y₂, ρ₀ η := by
    rw [show (fun η ↦ (t * u₀ η + y₂ - x₁) * ρ₀ η) =
        fun η ↦ t * (u₀ * ρ₀) η + (y₂ - x₁) * ρ₀ η by
          ext η; simp only [Pi.mul_apply]; ring,
      intervalIntegral.integral_add (hint_uρ.const_mul t) (hint_ρ.const_mul (y₂ - x₁)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hsplit₂ : (∫ η in y₁..y₂, (t * u₀ η + y₁ - x₂) * ρ₀ η) =
      t * (∫ η in y₁..y₂, u₀ η * ρ₀ η) + (y₁ - x₂) * ∫ η in y₁..y₂, ρ₀ η := by
    rw [show (fun η ↦ (t * u₀ η + y₁ - x₂) * ρ₀ η) =
        fun η ↦ t * (u₀ * ρ₀) η + (y₁ - x₂) * ρ₀ η by
          ext η; simp only [Pi.mul_apply]; ring,
      intervalIntegral.integral_add (hint_uρ.const_mul t) (hint_ρ.const_mul (y₁ - x₂)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ ht]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith

end InitialIncrementSqueeze

section BdryIncrementSqueeze

variable {ρ_b u_b : ℝ → ℝ}
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

private lemma bdry_increment_squeeze {x₁ x₂ t τ₁ τ₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hτ₂ : 0 ≤ τ₂) (hτ : τ₂ ≤ τ₁) (hτ₁_lt : τ₁ < t)
    (hmin₁ : τ₁ ∈ bdryArgmin ρ_b u_b x₁ t) (hmin₂ : τ₂ ∈ bdryArgmin ρ_b u_b x₂ t) :
    (x₁ / (t - τ₂)) * (∫ η in τ₂..τ₁, ρ_b η * u_b η) ≤
        (∫ η in τ₂..τ₁, ρ_b η * u_b η ^ 2) ∧
      (∫ η in τ₂..τ₁, ρ_b η * u_b η ^ 2) ≤
        (x₂ / (t - τ₁)) * (∫ η in τ₂..τ₁, ρ_b η * u_b η) := by
  have hτ₁ : 0 ≤ τ₁ := hτ₂.trans hτ
  have hle₁ : bdryPotentialFun ρ_b u_b τ₁ x₁ t ≤ bdryPotentialFun ρ_b u_b τ₂ x₁ t :=
    hmin₁.2.le.trans (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hτ₂ t)
  have hle₂ : bdryPotentialFun ρ_b u_b τ₂ x₂ t ≤ bdryPotentialFun ρ_b u_b τ₁ x₂ t :=
    hmin₂.2.le.trans (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ₁ t)
  have hsub₁ := bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd
    hτ₂ hτ₁ x₁ t
  have hsub₂ := bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd
    hτ₂ hτ₁ x₂ t
  have hint_m := intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₂ hτ₁
  have hint_q := intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₂ hτ₁
  have hmono₁ : (∫ η in τ₂..τ₁, (x₁ - u_b η * (t - τ₂)) * ρ_b η * u_b η) ≤
      ∫ η in τ₂..τ₁, (x₁ - u_b η * (t - η)) * ρ_b η * u_b η := by
    refine intervalIntegral.integral_mono_on hτ
      ((hint_m.const_mul x₁).sub (hint_q.const_mul (t - τ₂)) |>.congr fun η _ ↦ by ring)
      (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x₁ t hτ₂ hτ₁)
      fun η hη ↦ ?_
    have hpos : 0 ≤ ρ_b η * u_b η ^ 2 :=
      mul_nonneg (hρb_pos η (hτ₂.trans hη.1)).le (sq_nonneg _)
    nlinarith [hη.1]
  have hmono₂ : (∫ η in τ₂..τ₁, (x₂ - u_b η * (t - η)) * ρ_b η * u_b η) ≤
      ∫ η in τ₂..τ₁, (x₂ - u_b η * (t - τ₁)) * ρ_b η * u_b η := by
    refine intervalIntegral.integral_mono_on hτ
      (intervalIntegrable_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x₂ t hτ₂ hτ₁)
      ((hint_m.const_mul x₂).sub (hint_q.const_mul (t - τ₁)) |>.congr fun η _ ↦ by ring)
      fun η hη ↦ ?_
    have hpos : 0 ≤ ρ_b η * u_b η ^ 2 :=
      mul_nonneg (hρb_pos η (hτ₂.trans hη.1)).le (sq_nonneg _)
    nlinarith [hη.2]
  have hsplit₁ : (∫ η in τ₂..τ₁, (x₁ - u_b η * (t - τ₂)) * ρ_b η * u_b η) =
      x₁ * (∫ η in τ₂..τ₁, ρ_b η * u_b η) - (t - τ₂) * ∫ η in τ₂..τ₁, ρ_b η * u_b η ^ 2 := by
    rw [show (fun η ↦ (x₁ - u_b η * (t - τ₂)) * ρ_b η * u_b η) =
        fun η ↦ x₁ * (ρ_b η * u_b η) - (t - τ₂) * (ρ_b η * u_b η ^ 2) by ext η; ring,
      intervalIntegral.integral_sub (hint_m.const_mul x₁) (hint_q.const_mul (t - τ₂)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsplit₂ : (∫ η in τ₂..τ₁, (x₂ - u_b η * (t - τ₁)) * ρ_b η * u_b η) =
      x₂ * (∫ η in τ₂..τ₁, ρ_b η * u_b η) - (t - τ₁) * ∫ η in τ₂..τ₁, ρ_b η * u_b η ^ 2 := by
    rw [show (fun η ↦ (x₂ - u_b η * (t - τ₁)) * ρ_b η * u_b η) =
        fun η ↦ x₂ * (ρ_b η * u_b η) - (t - τ₁) * (ρ_b η * u_b η ^ 2) by ext η; ring,
      intervalIntegral.integral_sub (hint_m.const_mul x₂) (hint_q.const_mul (t - τ₁)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < t - τ₂)]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < t - τ₁)]; linarith

end BdryIncrementSqueeze

section MomentumRadonDecomposition

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Pointwise symmetric ball-ratio derivative at every point `x > 0` (`t > 0`) in the support of
`interiorMassMeasure`: the ratio of momentum increment to mass increment across `[x - r, x + r]`
converges to `velocity ρ₀ u₀ ρ_b u_b x t` as `r → 0⁺`. -/
theorem tendsto_momentum_mass_ball_ratio {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hx_supp : x ∈ (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).support) :
    Tendsto (fun r ↦
      (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
      (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)))
      (𝓝[>] 0) (𝓝 (velocity ρ₀ u₀ ρ_b u_b x t)) := by
  let f_m := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hΔm_pos : ∀ r ∈ Set.Ioo 0 x,
      0 < Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r) := fun r hr ↦ by
    have hpos_ball : 0 < interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Metric.closedBall x r) :=
      (Measure.mem_support_iff_forall x).mp hx_supp _ (Metric.closedBall_mem_nhds x hr.1)
    have hsub_Ioi : Set.Icc (x - r) (x + r) ⊆ Set.Ioi 0 :=
      fun z hz ↦ (sub_pos.mpr hr.2).trans_le hz.1
    rw [Real.closedBall_eq_Icc, interiorMassMeasure_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left hsub_Ioi,
      densityMeasure_def, StieltjesFunction.measure_Icc,
      leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (x - r), massStieltjes_apply,
      ENNReal.ofReal_pos] at hpos_ball
    exact hpos_ball
  have hjump_nn : 0 ≤ Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
      Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x :=
    sub_nonneg.mpr ((monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).leftLim_le_rightLim le_rfl)
  rcases hjump_nn.eq_or_lt with hjump_zero | hjump_pos
  · have hjump_eq : Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x =
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x := by linarith
    have hadd_gt : Tendsto (fun r : ℝ ↦ x + r) (𝓝[>] 0) (𝓝[>] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact Set.mem_Ioi.mpr (lt_add_of_pos_right x (Set.mem_Ioi.mp hr)))
    have hsub_lt : Tendsto (fun r : ℝ ↦ x - r) (𝓝[>] 0) (𝓝[<] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact Set.mem_Iio.mpr (sub_lt_self x (Set.mem_Ioi.mp hr)))
    rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with
      hlt | heq | hgt
    · have hy_eq : yMin ρ₀ u₀ x t = yMax ρ₀ u₀ x t := by
        by_contra hne
        have hlt_y : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t :=
          lt_of_le_of_ne (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) hne
        have hpos_m := initShock_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hlt_y
        have hd := densityMeasure_singleton_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le hlt
        rw [densityMeasure_singleton, hjump_eq, sub_self, ENNReal.ofReal_zero] at hd
        exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hd.symm
      rw [velocity_of_init_lt_of_not_yMin_lt hx.ne' hlt (by simp [hy_eq])]
      have hcont_GF : ContinuousAt
          (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x :=
        ((((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).continuousAt (Ici_mem_nhds hx)).sub
          ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
            (continuous_id.prodMk continuous_const)).continuousAt
      have hev_lt : ∀ᶠ z in 𝓝 x, initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t :=
        (hcont_GF.eventually (lt_mem_nhds (sub_pos.mpr hlt))).mono fun _ hz ↦ sub_pos.mp hz
      have hlow_lim : Tendsto (fun r : ℝ ↦ ((x - r) - yMax ρ₀ u₀ (x + r) t) / t) (𝓝[>] 0)
          (𝓝 ((x - yMin ρ₀ u₀ x t) / t)) := by
        rw [hy_eq]
        exact ((hsub_lt.mono_right nhdsWithin_le_nhds).sub
          ((tendsto_yMax_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).comp hadd_gt)
          ).div_const t
      have hhigh_lim : Tendsto (fun r : ℝ ↦ ((x + r) - yMin ρ₀ u₀ (x - r) t) / t) (𝓝[>] 0)
          (𝓝 ((x - yMin ρ₀ u₀ x t) / t)) :=
        ((hadd_gt.mono_right nhdsWithin_le_nhds).sub
          ((tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).comp hsub_lt)
          ).div_const t
      have hev_bounds : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ((x - r) - yMax ρ₀ u₀ (x + r) t) / t ≤
            (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) ∧
          (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) ≤
            ((x + r) - yMin ρ₀ u₀ (x - r) t) / t := by
        filter_upwards [Ioo_mem_nhdsGT hx,
          (hadd_gt.mono_right nhdsWithin_le_nhds).eventually hev_lt,
          (hsub_lt.mono_right nhdsWithin_le_nhds).eventually hev_lt] with r hr hlt_p hlt_m
        have hpos_m : 0 < x - r := sub_pos.mpr hr.2
        have hpos_p : 0 < x + r := by linarith [hr.1]
        have hΔm := hΔm_pos r hr
        rw [rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_p.le hlt_p.le),
            leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_m ht.le hlt_m),
            massPotential_of_pos_of_le hpos_m hlt_m.le] at hΔm ⊢
        rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_p.le hlt_p.le),
            leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_m ht.le hlt_m),
            momentumPotential_of_pos_of_le hpos_m hlt_m.le]
        set y₁ := yMin ρ₀ u₀ (x - r) t
        set y₂ := yMax ρ₀ u₀ (x + r) t
        have hy₁0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x - r) t
        have hy₂0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t
        have hy_le : y₁ ≤ y₂ :=
          ((monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
            (by linarith [hr.1] : x - r ≤ x + r)).trans
            (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t))
        rw [intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₂0)
              (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₁0)] at hΔm ⊢
        rw [intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂0 |>.congr
                fun η _ ↦ mul_comm _ _)
              (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁0 |>.congr
                fun η _ ↦ mul_comm _ _)]
        have hsq := init_increment_squeeze hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd ht hy₁0 hy_le
          (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x - r) t)
          (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t)
        exact ⟨(le_div_iff₀ hΔm).mpr hsq.1, (div_le_iff₀ hΔm).mpr hsq.2⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
        (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)
    · have hboth_zero : yMax ρ₀ u₀ x t = 0 ∧ tauMax ρ_b u_b x t = 0 := by
        by_contra hne
        have hne' : yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0 := by tauto
        have hpos_m := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hne'
        have hd := densityMeasure_singleton_of_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le heq
        rw [densityMeasure_singleton, hjump_eq, sub_self, ENNReal.ofReal_zero] at hd
        rw [add_comm] at hpos_m
        exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hd.symm
      rw [velocity_of_eq_of_zero hx.ne' heq hboth_zero.1 hboth_zero.2]
      have hy0_mem : (0 : ℝ) ∈ initArgmin ρ₀ u₀ x t := by
        rw [← hboth_zero.1]
        exact yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
      have hτ0_mem : (0 : ℝ) ∈ bdryArgmin ρ_b u_b x t := by
        rw [← hboth_zero.2]
        exact tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
      have hlow_lim : Tendsto
          (fun r : ℝ ↦ min ((x - yMax ρ₀ u₀ (x + r) t) / t) ((x - r) / t))
          (𝓝[>] 0) (𝓝 (x / t)) := by
        have h1 : Tendsto (fun r : ℝ ↦ (x - yMax ρ₀ u₀ (x + r) t) / t) (𝓝[>] 0) (𝓝 (x / t)) := by
          have := ((tendsto_const_nhds (x := x)).sub
            ((tendsto_yMax_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).comp hadd_gt)
            ).div_const t
          simpa [hboth_zero.1] using this
        have h2 : Tendsto (fun r : ℝ ↦ (x - r) / t) (𝓝[>] 0) (𝓝 (x / t)) :=
          (hsub_lt.mono_right nhdsWithin_le_nhds).div_const t
        simpa using h1.min h2
      have hhigh_lim : Tendsto
          (fun r : ℝ ↦ max ((x + r) / t) (x / (t - tauMax ρ_b u_b (x - r) t)))
          (𝓝[>] 0) (𝓝 (x / t)) := by
        have h1 : Tendsto (fun r : ℝ ↦ (x + r) / t) (𝓝[>] 0) (𝓝 (x / t)) :=
          (hadd_gt.mono_right nhdsWithin_le_nhds).div_const t
        have h2 : Tendsto (fun r : ℝ ↦ x / (t - tauMax ρ_b u_b (x - r) t)) (𝓝[>] 0)
            (𝓝 (x / t)) := by
          have hsub_t : Tendsto (fun r : ℝ ↦ t - tauMax ρ_b u_b (x - r) t) (𝓝[>] 0) (𝓝 t) := by
            have := (tendsto_const_nhds (x := t)).sub
              ((tendsto_tauMax_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
                ).comp hsub_lt)
            simpa [hboth_zero.2] using this
          exact tendsto_const_nhds.div hsub_t ht.ne'
        simpa using h1.max h2
      have hev_bounds : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          min ((x - yMax ρ₀ u₀ (x + r) t) / t) ((x - r) / t) ≤
            (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) ∧
          (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) ≤
            max ((x + r) / t) (x / (t - tauMax ρ_b u_b (x - r) t)) := by
        filter_upwards [Ioo_mem_nhdsGT hx] with r hr
        have hpos_m : 0 < x - r := sub_pos.mpr hr.2
        have hpos_p : 0 < x + r := by linarith [hr.1]
        have hle_p : initPotential ρ₀ u₀ (x + r) t ≤ bdryPotential ρ_b u_b (x + r) t :=
          ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
            (by linarith [hr.1] : x ≤ x + r)).trans heq.le).trans
            (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
              hx.le hpos_p.le (by linarith [hr.1]))
        have hle_m : bdryPotential ρ_b u_b (x - r) t ≤ initPotential ρ₀ u₀ (x - r) t :=
          ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
            hpos_m.le hx.le (by linarith [hr.1])).trans heq.symm.le).trans
            (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
              (by linarith [hr.1]))
        have hΔm := hΔm_pos r hr
        rw [rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_p.le hle_p),
            leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_m ht.le hle_m),
            sub_neg_eq_add] at hΔm ⊢
        rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_p.le hle_p),
            leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_m ht.le hle_m),
            sub_neg_eq_add]
        set y₂ := yMax ρ₀ u₀ (x + r) t
        set τ₁ := tauMax ρ_b u_b (x - r) t
        have hy₂0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t
        have hτ₁0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le t
        have hτ₁_lt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m ht
        have hsq_i := init_increment_squeeze hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd ht le_rfl
          hy₂0 hy0_mem (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x + r) t)
        have hsq_b := bdry_increment_squeeze hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hpos_m.le hx.le le_rfl hτ₁0 hτ₁_lt
          (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le t)
          hτ0_mem
        rw [sub_zero] at hsq_i hsq_b
        have hA_nn : 0 ≤ ∫ η in (0 : ℝ)..y₂, ρ₀ η :=
          intervalIntegral.integral_nonneg hy₂0 fun η hη ↦ (hρ₀_pos η hη.1).le
        have hB_nn := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd le_rfl hτ₁0
        refine ⟨(le_div_iff₀ hΔm).mpr ?_, (div_le_iff₀ hΔm).mpr ?_⟩
        · linarith [mul_le_mul_of_nonneg_right (min_le_left ((x - y₂) / t) ((x - r) / t)) hA_nn,
            mul_le_mul_of_nonneg_right (min_le_right ((x - y₂) / t) ((x - r) / t)) hB_nn, hsq_i.1,
            hsq_b.1]
        · linarith [mul_le_mul_of_nonneg_right (le_max_left ((x + r) / t) (x / (t - τ₁))) hA_nn,
            mul_le_mul_of_nonneg_right (le_max_right ((x + r) / t) (x / (t - τ₁))) hB_nn,
            hsq_i.2, hsq_b.2]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
        (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)
    · have hτ_eq : tauMin ρ_b u_b x t = tauMax ρ_b u_b x t := by
        by_contra hne
        have hlt_τ : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t :=
          lt_of_le_of_ne
            (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t) hne
        have hpos_m := bdryShock_denom_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hx.le hlt_τ
        have hd := densityMeasure_singleton_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le hgt
        rw [densityMeasure_singleton, hjump_eq, sub_self, ENNReal.ofReal_zero] at hd
        exact (ENNReal.ofReal_pos.mpr hpos_m).ne' hd.symm
      rw [velocity_of_bdry_lt_of_not_tauMin_lt hx.ne' hgt (by simp [hτ_eq])]
      have hsub_pos : 0 < t - tauMin ρ_b u_b x t := by
        have := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
        linarith
      have hcont_FG : ContinuousAt
          (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) x :=
        ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
          (continuous_id.prodMk continuous_const)).continuousAt.sub
          ((((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).continuousAt (Ici_mem_nhds hx))
      have hev_gt : ∀ᶠ z in 𝓝 x, bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t :=
        (hcont_FG.eventually (lt_mem_nhds (sub_pos.mpr hgt))).mono fun _ hz ↦ sub_pos.mp hz
      have hlow_lim : Tendsto (fun r : ℝ ↦ (x - r) / (t - tauMin ρ_b u_b (x + r) t)) (𝓝[>] 0)
          (𝓝 (x / (t - tauMin ρ_b u_b x t))) :=
        (hsub_lt.mono_right nhdsWithin_le_nhds).div
          ((tendsto_const_nhds (x := t)).sub
            ((tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le
              ).comp hadd_gt)) hsub_pos.ne'
      have hhigh_lim : Tendsto (fun r : ℝ ↦ (x + r) / (t - tauMax ρ_b u_b (x - r) t)) (𝓝[>] 0)
          (𝓝 (x / (t - tauMin ρ_b u_b x t))) := by
        rw [hτ_eq]
        have hpos_max : t - tauMax ρ_b u_b x t ≠ 0 := by rw [← hτ_eq]; exact hsub_pos.ne'
        exact (hadd_gt.mono_right nhdsWithin_le_nhds).div
          ((tendsto_const_nhds (x := t)).sub
            ((tendsto_tauMax_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
              ).comp hsub_lt)) hpos_max
      have hev_bounds : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (x - r) / (t - tauMin ρ_b u_b (x + r) t) ≤
            (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) ∧
          (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) /
            (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
              Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) ≤
            (x + r) / (t - tauMax ρ_b u_b (x - r) t) := by
        filter_upwards [Ioo_mem_nhdsGT hx,
          (hadd_gt.mono_right nhdsWithin_le_nhds).eventually hev_gt,
          (hsub_lt.mono_right nhdsWithin_le_nhds).eventually hev_gt] with r hr hgt_p hgt_m
        have hpos_m : 0 < x - r := sub_pos.mpr hr.2
        have hpos_p : 0 < x + r := by linarith [hr.1]
        have hΔm := hΔm_pos r hr
        rw [rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_p.le ht.le hgt_p),
            leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_m ht.le hgt_m.le),
            massPotential_of_bdry_lt hpos_p.le hgt_p, neg_sub_neg] at hΔm ⊢
        rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_p.le ht.le hgt_p),
            leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas
              hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
              hpos_m ht.le hgt_m.le),
            momentumPotential_of_bdry_lt hpos_p.le hgt_p, neg_sub_neg]
        set τ₂ := tauMin ρ_b u_b (x + r) t
        set τ₁ := tauMax ρ_b u_b (x - r) t
        have hτ₂0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_p.le t
        have hτ₁0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le t
        have hτ_le : τ₂ ≤ τ₁ :=
          (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_p.le t).trans
            (antitoneOn_tauMax_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
              hpos_m.le hpos_p.le (by linarith [hr.1]))
        have hτ₁_lt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m ht
        rw [intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0)
              (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0)]
          at hΔm ⊢
        rw [intervalIntegral.integral_interval_sub_left
              (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁0)
              (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₂0)]
        have hsq := bdry_increment_squeeze hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hpos_m.le hpos_p.le hτ₂0 hτ_le hτ₁_lt
          (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m.le t)
          (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_p.le t)
        exact ⟨(le_div_iff₀ hΔm).mpr hsq.1, (div_le_iff₀ hΔm).mpr hsq.2⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
        (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)
  · have hadd_gt : Tendsto (fun r : ℝ ↦ x + r) (𝓝[>] 0) (𝓝[≥] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact Set.mem_Ici.mpr (le_add_of_nonneg_right (Set.mem_Ioi.mp hr).le))
    have hsub_lt : Tendsto (fun r : ℝ ↦ x - r) (𝓝[>] 0) (𝓝[<] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact Set.mem_Iio.mpr (sub_lt_self x (Set.mem_Ioi.mp hr)))
    let f_p := momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    let f_n := momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    have hq_right : Tendsto
        (fun r ↦ Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x + r))
        (𝓝[>] 0)
        (𝓝 (Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
      have heq_fn : ∀ z, Function.rightLim (fun w ↦ momentumPotential ρ₀ u₀ ρ_b u_b w t) z =
          f_p z - f_n z := fun z ↦
        (momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le z).symm
      simp_rw [heq_fn]
      exact ((f_p.right_continuous x).tendsto.comp hadd_gt).sub
        ((f_n.right_continuous x).tendsto.comp hadd_gt)
    have hq_left : Tendsto
        (fun r ↦ Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (x - r))
        (𝓝[>] 0)
        (𝓝 (Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
      have hlim_sub : Tendsto (fun r ↦ Function.leftLim f_p (x - r) - Function.leftLim f_n (x - r))
          (𝓝[>] 0) (𝓝 (Function.leftLim f_p x - Function.leftLim f_n x)) :=
        ((tendsto_leftLim_nhdsLT_of_monotone f_p.mono x).comp hsub_lt).sub
          ((tendsto_leftLim_nhdsLT_of_monotone f_n.mono x).comp hsub_lt)
      have hgoal_eq : Function.leftLim f_p x - Function.leftLim f_n x =
          Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x := by
        have hp := leftLim_momentumPosStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
        have hn := leftLim_momentumNegStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
        change Function.leftLim f_p x = _ at hp
        change Function.leftLim f_n x = _ at hn
        linarith
      rw [← hgoal_eq]
      refine hlim_sub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with r hr
      have hp := leftLim_momentumPosStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (sub_pos.mpr hr.2) ht.le
      have hn := leftLim_momentumNegStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (sub_pos.mpr hr.2) ht.le
      change Function.leftLim f_p (x - r) = _ at hp
      change Function.leftLim f_n (x - r) = _ at hn
      linarith
    have hm_right : Tendsto
        (fun r ↦ Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r))
        (𝓝[>] 0)
        (𝓝 (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x)) :=
      (f_m.right_continuous x).tendsto.comp hadd_gt
    have hm_left : Tendsto
        (fun r ↦ Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r))
        (𝓝[>] 0)
        (𝓝 (Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x)) := by
      have hcomp := (tendsto_leftLim_nhdsLT_of_monotone f_m.mono x).comp hsub_lt
      rw [show Function.leftLim f_m x =
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x from
        leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x] at hcomp
      refine hcomp.congr' ?_
      filter_upwards with r
      exact leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (x - r)
    have hrh := rightLim_momentumPotential_sub_leftLim hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
    have hlim_div := (hq_right.sub hq_left).div (hm_right.sub hm_left) hjump_pos.ne'
    rwa [hrh, mul_div_cancel_right₀ _ hjump_pos.ne'] at hlim_div

/-- Positive Borel measure part of the Stieltjes momentum variation restricted to `(0, ∞)`. -/
noncomputable def momentumPosMeasure (t : ℝ) : Measure ℝ :=
  (momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).measure.restrict (Set.Ioi 0)

/-- Negative Borel measure part of the Stieltjes momentum variation restricted to `(0, ∞)`. -/
noncomputable def momentumNegMeasure (t : ℝ) : Measure ℝ :=
  (momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).measure.restrict (Set.Ioi 0)

/-- Unfolding equation for `momentumPosMeasure`. -/
theorem momentumPosMeasure_def (t : ℝ) :
    momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      (momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).measure.restrict (Set.Ioi 0) := by rfl

/-- Unfolding equation for `momentumNegMeasure`. -/
theorem momentumNegMeasure_def (t : ℝ) :
    momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      (momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).measure.restrict (Set.Ioi 0) := by rfl

/-- Measure of `(a, b] ⊆ (0, ∞)` under `momentumPosMeasure`. -/
theorem momentumPosMeasure_Ioc {t a b : ℝ} (ha : 0 ≤ a) :
    momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Set.Ioc a b) =
      ENNReal.ofReal
        (momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t b -
          momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t a) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun z hz ↦ ha.trans_lt hz.1
  rw [momentumPosMeasure_def, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub, StieltjesFunction.measure_Ioc]

/-- Measure of `(a, b] ⊆ (0, ∞)` under `momentumNegMeasure`. -/
theorem momentumNegMeasure_Ioc {t a b : ℝ} (ha : 0 ≤ a) :
    momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Set.Ioc a b) =
      ENNReal.ofReal
        (momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t b -
          momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t a) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun z hz ↦ ha.trans_lt hz.1
  rw [momentumNegMeasure_def, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub, StieltjesFunction.measure_Ioc]

/-- Total variation domination on `(0, ∞)`:
`momentumPosMeasure t + momentumNegMeasure t =
  (velocitySupBound u₀ u_b).toNNReal • interiorMassMeasure t`. -/
theorem momentumPosMeasure_add_momentumNegMeasure {t : ℝ} (ht : 0 ≤ t) :
    momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t +
      momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      Real.toNNReal (velocitySupBound u₀ u_b) •
        interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  rw [momentumPosMeasure_def, momentumNegMeasure_def, ← Measure.restrict_add,
    ← StieltjesFunction.measure_add,
    momentumPosStieltjes_add_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht,
    StieltjesFunction.measure_smul, Measure.restrict_smul, ← densityMeasure_def,
    ← interiorMassMeasure_def]

/-- Almost-everywhere Radon--Nikodym identity for the positive and negative parts of `dq`:
`(ν₊.rnDeriv μ_m).toReal - (ν₋.rnDeriv μ_m).toReal =ᵐ[μ_m] velocity · t` for `t > 0`. -/
theorem rnDeriv_momentumPos_sub_momentumNeg_ae_eq {t : ℝ} (ht : 0 < t) :
    (fun x ↦
      ((momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).rnDeriv
        (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x).toReal -
      ((momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).rnDeriv
        (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x).toReal) =ᵐ[
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t]
      fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_p := momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_n := momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hloc_m : IsLocallyFiniteMeasure μ_m := by
    have := isLocallyFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hsum := momentumPosMeasure_add_momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  set c : ℝ≥0 := Real.toNNReal (velocitySupBound u₀ u_b)
  have hloc_c : IsLocallyFiniteMeasure ((c : ℝ≥0∞) • μ_m) :=
    Measure.isLocallyFiniteMeasure_smul μ_m ENNReal.coe_ne_top
  have hle_p : ν_p ≤ (c : ℝ≥0∞) • μ_m :=
    (Measure.le_add_right le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hle_n : ν_n ≤ (c : ℝ≥0∞) • μ_m :=
    (Measure.le_add_left le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hloc_p : IsLocallyFiniteMeasure ν_p := Measure.isLocallyFiniteMeasure_of_le hle_p
  have hloc_n : IsLocallyFiniteMeasure ν_n := Measure.isLocallyFiniteMeasure_of_le hle_n
  have hae_pos : ∀ᵐ x ∂μ_m, x ∈ Set.Ioi (0 : ℝ) := by
    dsimp only [μ_m]; rw [interiorMassMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hae_pos, μ_m.support_mem_ae, Besicovitch.ae_tendsto_rnDeriv ν_p μ_m,
    Besicovitch.ae_tendsto_rnDeriv ν_n μ_m, ν_p.rnDeriv_lt_top μ_m, ν_n.rnDeriv_lt_top μ_m] with
    x hx hx_supp hlim_p hlim_n hfin_p hfin_n
  have hlim_diff : Tendsto
      (fun r ↦ (ν_p (Metric.closedBall x r) / μ_m (Metric.closedBall x r)).toReal -
        (ν_n (Metric.closedBall x r) / μ_m (Metric.closedBall x r)).toReal) (𝓝[>] 0)
      (𝓝 ((ν_p.rnDeriv μ_m x).toReal - (ν_n.rnDeriv μ_m x).toReal)) :=
    ((ENNReal.tendsto_toReal hfin_p.ne).comp hlim_p).sub
      ((ENNReal.tendsto_toReal hfin_n.ne).comp hlim_n)
  have hlim_u := tendsto_momentum_mass_ball_ratio hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hx_supp
  refine tendsto_nhds_unique hlim_diff (hlim_u.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hx] with r hr
  have hpos_m : 0 < x - r := sub_pos.mpr hr.2
  have hsub_Ioi : Metric.closedBall x r ⊆ Set.Ioi 0 := by
    rw [Real.closedBall_eq_Icc]; exact fun z hz ↦ hpos_m.trans_le hz.1
  let f_p := momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_n := momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hball_pos : 0 < μ_m (Metric.closedBall x r) :=
    (Measure.mem_support_iff_forall x).mp hx_supp _ (Metric.closedBall_mem_nhds x hr.1)
  have hμ_eq : μ_m (Metric.closedBall x r) =
      ENNReal.ofReal (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
        Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r)) := by
    dsimp only [μ_m]
    rw [interiorMassMeasure_def, Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hsub_Ioi, Real.closedBall_eq_Icc, densityMeasure_def,
      StieltjesFunction.measure_Icc,
      leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (x - r), massStieltjes_apply]
  have hΔm_pos : 0 < Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x + r) -
      Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) (x - r) := by
    rwa [hμ_eq, ENNReal.ofReal_pos] at hball_pos
  have hνp_eq : ν_p (Metric.closedBall x r) =
      ENNReal.ofReal (f_p (x + r) - Function.leftLim f_p (x - r)) := by
    dsimp only [ν_p]
    rw [momentumPosMeasure_def, Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hsub_Ioi, Real.closedBall_eq_Icc,
      StieltjesFunction.measure_Icc]
  have hνn_eq : ν_n (Metric.closedBall x r) =
      ENNReal.ofReal (f_n (x + r) - Function.leftLim f_n (x - r)) := by
    dsimp only [ν_n]
    rw [momentumNegMeasure_def, Measure.restrict_apply measurableSet_closedBall,
      Set.inter_eq_self_of_subset_left hsub_Ioi, Real.closedBall_eq_Icc,
      StieltjesFunction.measure_Icc]
  have hfp_nn : 0 ≤ f_p (x + r) - Function.leftLim f_p (x - r) :=
    sub_nonneg.mpr ((f_p.mono.leftLim_le le_rfl).trans (f_p.mono (by linarith [hr.1])))
  have hfn_nn : 0 ≤ f_n (x + r) - Function.leftLim f_n (x - r) :=
    sub_nonneg.mpr ((f_n.mono.leftLim_le le_rfl).trans (f_n.mono (by linarith [hr.1])))
  rw [hμ_eq, hνp_eq, hνn_eq,
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hfp_nn,
    ENNReal.toReal_ofReal hfn_nn, ENNReal.toReal_ofReal hΔm_pos.le, ← sub_div]
  congr 1
  have hp_r := momentumPosStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le (x + r)
  have hn_r := momentumNegStieltjes_apply hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le (x + r)
  have hp_l := leftLim_momentumPosStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m ht.le
  have hn_l := leftLim_momentumNegStieltjes_of_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hpos_m ht.le
  change f_p (x + r) = _ at hp_r; change f_n (x + r) = _ at hn_r
  change Function.leftLim f_p (x - r) = _ at hp_l; change Function.leftLim f_n (x - r) = _ at hn_l
  linarith

/-- Fundamental integral identity for $dq = u \, dm$ on $(0, \infty)$: for every `t > 0` and
`0 ≤ a ≤ b`, `q⁺(b, t) - q⁺(a, t) = ∫ x in Set.Ioc a b, velocity x t ∂(interiorMassMeasure t)`. -/
theorem rightLim_momentumPotential_sub_eq_setIntegral_velocity {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) b -
      Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) a =
      ∫ x in Set.Ioc a b, velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_p := momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let ν_n := momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hloc_m : IsLocallyFiniteMeasure μ_m := by
    have := isLocallyFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hsum := momentumPosMeasure_add_momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  set c : ℝ≥0 := Real.toNNReal (velocitySupBound u₀ u_b)
  have hloc_c : IsLocallyFiniteMeasure ((c : ℝ≥0∞) • μ_m) :=
    Measure.isLocallyFiniteMeasure_smul μ_m ENNReal.coe_ne_top
  have hle_p : ν_p ≤ (c : ℝ≥0∞) • μ_m :=
    (Measure.le_add_right le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hle_n : ν_n ≤ (c : ℝ≥0∞) • μ_m :=
    (Measure.le_add_left le_rfl).trans (by simpa [NNReal.smul_def] using hsum.le)
  have hloc_p : IsLocallyFiniteMeasure ν_p := Measure.isLocallyFiniteMeasure_of_le hle_p
  have hloc_n : IsLocallyFiniteMeasure ν_n := Measure.isLocallyFiniteMeasure_of_le hle_n
  have hνp_ne : ν_p (Set.Ioc a b) ≠ ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hνn_ne : ν_n (Set.Ioc a b) ≠ ⊤ :=
    (measure_mono Set.Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have hint_p : IntegrableOn (fun x ↦ (ν_p.rnDeriv μ_m x).toReal) (Set.Ioc a b) μ_m :=
    ⟨(ν_p.measurable_rnDeriv μ_m).ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top
        (ν_p.lintegral_rnDeriv_lt_top_of_measure_ne_top μ_m hνp_ne).ne⟩
  have hint_n : IntegrableOn (fun x ↦ (ν_n.rnDeriv μ_m x).toReal) (Set.Ioc a b) μ_m :=
    ⟨(ν_n.measurable_rnDeriv μ_m).ennreal_toReal.aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top
        (ν_n.lintegral_rnDeriv_lt_top_of_measure_ne_top μ_m hνn_ne).ne⟩
  have hp_int := MeasureTheory.setIntegral_rnDeriv_smul
    (hle_p.absolutelyContinuous.trans Measure.smul_absolutelyContinuous)
    (s := Set.Ioc a b) measurableSet_Ioc (f := fun _ : ℝ ↦ (1 : ℝ))
  have hn_int := MeasureTheory.setIntegral_rnDeriv_smul
    (hle_n.absolutelyContinuous.trans Measure.smul_absolutelyContinuous)
    (s := Set.Ioc a b) measurableSet_Ioc (f := fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, MeasureTheory.setIntegral_const, Measure.real_def]
    at hp_int hn_int
  have hae := rnDeriv_momentumPos_sub_momentumNeg_ae_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  rw [← MeasureTheory.integral_congr_ae (ae_restrict_of_ae hae),
    MeasureTheory.integral_sub hint_p hint_n, hp_int, hn_int]
  let f_p := momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_n := momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hνp_val : (ν_p (Set.Ioc a b)).toReal = f_p b - f_p a := by
    rw [show ν_p = momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t from rfl,
      momentumPosMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (f_p.mono hab))]
  have hνn_val : (ν_n (Set.Ioc a b)).toReal = f_n b - f_n a := by
    rw [show ν_n = momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t from rfl,
      momentumNegMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (f_n.mono hab))]
  rw [hνp_val, hνn_val, sub_sub_sub_comm,
    momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le b,
    momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le a]

end MomentumRadonDecomposition

end Papers.arxiv_2104_10537
