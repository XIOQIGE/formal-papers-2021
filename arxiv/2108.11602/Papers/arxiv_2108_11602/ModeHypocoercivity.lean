module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.ModeSemigroup
public import Papers.arxiv_2108_11602.HypocoercivityAlgebra

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Mode-by-Mode Time-Dependent Hypocoercivity and Enhanced Dissipation

Orbit time-differentiation of the time-weighted hypocoercivity functional `modeHypoFunctional`,
repaired functional monotonicity and dissipation inequalities on `domainPow 2`, density extension
to all of `ModeL2` yielding polynomial decay and stream-gradient decay, and dyadic iteration for
modewise enhanced dissipation under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Orbit derivative and monotonicity on `domainPow 2`:
  `hasDerivWithinAt_modeHypoFunctional`, `continuousOn_modeHypoFunctional`,
  `continuousOn_modeHypoDerivRHS`, `modeHypoFunctional_realOperator_sub_eq_integral`,
  `modeHypoFunctional_realOperator_add_integral_le`, `modeHypoFunctional_realOperator_le_half`,
  `modeHypoFunctional_realOperator_anti`, `norm_modePoiseuilleSemigroup_sq_add_integral_le`
- Density extension to all of `ModeL2`:
  `norm_modePoiseuilleSemigroup_anti`, `norm_modePoiseuilleSemigroup_sq_le_one_div`,
  `modeStreamGradDxNormSq_modePoiseuilleSemigroup_le`,
  `mul_modeStreamGradDxNormSq_modePoiseuilleSemigroup_le`,
  `norm_modeStreamGrad_sq_modePoiseuilleSemigroup_le`
- Dyadic iteration and modewise enhanced dissipation:
  `hypoDecayRate`, `hypoDecayRate_pos`, `norm_modePoiseuilleSemigroup_le_enhanced_exp`,
  `modeHypoConstC0`, `modeHypoConstC0_pos`, `modeHypoConstc0`, `modeHypoConstc0_pos`,
  `norm_modePoiseuilleSemigroup_le_enhanced_exp_const`,
  `exists_modePoiseuilleSemigroup_enhanced_exp`

## Source correspondence

- Repaired Theorem 2.1 (`\label{thm hypo}`, `(200)`, `(204)` with missing $\nu$ factor restored
  as `(234)`, ll. 193–207, 285–345): `hasDerivWithinAt_modeHypoFunctional`,
  `modeHypoFunctional_realOperator_le_half`, `modeHypoFunctional_realOperator_anti`,
  `norm_modePoiseuilleSemigroup_sq_add_integral_le`
- Proof of Theorem 2.2: polynomial decay `(238)`–`(245)` (`\eqref{norm bound}`), dyadic iteration
  `(247)`–`(258)` giving modewise enhanced dissipation `(212)`, and stream-gradient / velocity
  decay `(261)` (`\eqref{stima psi}`) and `(221)` (`\eqref{stima velocità}`) (ll. 209–266):
  `norm_modePoiseuilleSemigroup_sq_le_one_div`,
  `modeStreamGradDxNormSq_modePoiseuilleSemigroup_le`,
  `norm_modeStreamGrad_sq_modePoiseuilleSemigroup_le`,
  `norm_modePoiseuilleSemigroup_le_enhanced_exp`,
  `norm_modePoiseuilleSemigroup_le_enhanced_exp_const`

## Formalization Notes

- Equation `(204)` omits a factor of $\nu$ relative to `(234)` and `(311)`; the sharp bound with
  $\nu^2$ (`modeHypoDerivRHS_le`) is used here, matching `(234)`–`(245)`.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-! ### 1. Orbit Time-Derivative of `modeHypoFunctional` -/

private lemma hasDerivWithinAt_norm_sq_modeL2 {f : ℝ → ModeL2} {f' : ModeL2} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s : ℝ ↦ ‖f s‖ ^ 2) (2 * (⟪f', f t⟫_ℂ).re) (Set.Ici 0) t := by
  have hfn : (fun s : ℝ ↦ ‖f s‖ ^ 2) = fun s : ℝ ↦ ⟪f s, f s⟫_ℝ := by
    ext s; exact (real_inner_self_eq_norm_sq _).symm
  rw [hfn]
  convert hf.inner ℝ hf using 1
  rw [real_inner_comm f' (f t), L2.real_inner_eq_re_inner]; ring

private lemma hasDerivWithinAt_re_inner_modeL2 {f g : ℝ → ModeL2} {f' g' : ModeL2} {t : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici 0) t) (hg : HasDerivWithinAt g g' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s : ℝ ↦ (⟪f s, g s⟫_ℂ).re)
      ((⟪f', g t⟫_ℂ).re + (⟪f t, g'⟫_ℂ).re) (Set.Ici 0) t := by
  have hfn : (fun s : ℝ ↦ (⟪f s, g s⟫_ℂ).re) = fun s : ℝ ↦ ⟪f s, g s⟫_ℝ := by
    ext s; exact (L2.real_inner_eq_re_inner _ _).symm
  rw [hfn]
  convert hf.inner ℝ hg using 1
  rw [L2.real_inner_eq_re_inner, L2.real_inner_eq_re_inner, add_comm]

private lemma hasDerivWithinAt_modeGradNormSq (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeGradNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (2 * ((j : ℝ) ^ 2 *
          (⟪modePoiseuilleApply ν j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀),
            (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              t w₀⟫_ℂ).re +
        (⟪modeDerivY (modePoiseuilleApply ν j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)),
          modeDerivY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              t w₀)⟫_ℂ).re))
      (Set.Ici 0) t := by
  have hd1 := hasDerivWithinAt_norm_sq_modeL2
    (hasDerivWithinAt_modePoiseuilleSemigroup ν hν j hw₀ ht)
  have hd2 := hasDerivWithinAt_norm_sq_modeL2
    (hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup ν hν j hw₀ ht)
  have hfn : (fun s : ℝ ↦ modeGradNormSq j
      ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) =
      fun s : ℝ ↦ (j : ℝ) ^ 2 *
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀‖ ^ 2 +
        ‖modeDerivY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)‖ ^ 2 :=
    funext fun _ ↦ modeGradNormSq_def j _
  rw [hfn]
  convert (hd1.const_mul ((j : ℝ) ^ 2)).add hd2 using 1
  ring

private lemma hasDerivWithinAt_modeCrossInner (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeCrossInner j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      ((⟪modeDerivY (modePoiseuilleApply ν j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)),
          (Complex.I * (j : ℂ)) • modeMulY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              t w₀)⟫_ℂ).re +
        (⟪modeDerivY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀),
          (Complex.I * (j : ℂ)) • modeMulY (modePoiseuilleApply ν j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              t w₀))⟫_ℂ).re)
      (Set.Ici 0) t := by
  by_cases hj : j = 0
  · subst hj
    simp only [modeCrossInner_zero_mode, Int.cast_zero, mul_zero, zero_smul, inner_zero_right,
      Complex.zero_re, add_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  · have hdy := hasDerivWithinAt_modeDerivY_modePoiseuilleSemigroup ν hν j hw₀ ht
    have hmy := (hasDerivWithinAt_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀ ht).const_smul
      (Complex.I * (j : ℂ))
    have hfn : (fun s : ℝ ↦ modeCrossInner j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) =
        fun s : ℝ ↦ (⟪modeDerivY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀),
          (Complex.I * (j : ℂ)) • modeMulY
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)⟫_ℂ).re :=
      funext fun _ ↦ modeCrossInner_def j _
    rw [hfn]
    exact hasDerivWithinAt_re_inner_modeL2 hdy hmy

private lemma hasDerivWithinAt_modeWeightStream (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖modeMulY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)‖ ^ 2 +
        2 * modeStreamGradDxNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (2 * ((j : ℝ) ^ 2 *
          (⟪modeMulY (modePoiseuilleApply ν j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)),
            modeMulY
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                t w₀)⟫_ℂ).re +
        2 * (j : ℝ) ^ 2 *
          ((⟪modeStreamDx j (modePoiseuilleApply ν j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)),
            modeStreamDx j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                t w₀)⟫_ℂ).re +
          (⟪modeStreamDy j (modePoiseuilleApply ν j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)),
            modeStreamDy j
              ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                t w₀)⟫_ℂ).re)))
      (Set.Ici 0) t := by
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      modeStreamGradDxNormSq_zero_mode, mul_zero, add_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
  · have hmy := hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀ ht)
    have hdx := hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modeStreamDx_modePoiseuilleSemigroup ν hν j hw₀ ht)
    have hdy := hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modeStreamDy_modePoiseuilleSemigroup ν hν j hw₀ ht)
    have hfn : (fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖modeMulY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)‖ ^ 2 +
        2 * modeStreamGradDxNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) =
        fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖modeMulY
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)‖ ^ 2 +
        (2 * (j : ℝ) ^ 2) *
          (‖modeStreamDx j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)‖ ^ 2 +
           ‖modeStreamDy j
            ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
              s w₀)‖ ^ 2) := by
      ext s; rw [modeStreamGradDxNormSq_def]; ring
    rw [hfn]
    convert (hmy.const_mul ((j : ℝ) ^ 2)).add ((hdx.add hdy).const_mul (2 * (j : ℝ) ^ 2)) using 1
    ring

/-- Time derivative of `modeHypoFunctional` along a `domainPow 2` semigroup orbit on
`Set.Ici 0`. -/
theorem hasDerivWithinAt_modeHypoFunctional (α β γ ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ modeHypoFunctional α β γ ν s j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (modeHypoDerivRHS α β γ ν t j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀))
      (Set.Ici 0) t := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  obtain ⟨hwt, hdotwt⟩ := (mem_modePoiseuillePMap_domainPow_two_iff ν j).mp
    (mem_modePoiseuillePMap_domainPow_two_realOperator ν hν j t hw₀)
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2) * ‖S.realOperator s w₀‖ ^ 2)
      ((⟪modePoiseuilleApply ν j (S.realOperator t w₀), S.realOperator t w₀⟫_ℂ).re)
      (Set.Ici 0) t := by
    convert (hasDerivWithinAt_norm_sq_modeL2
      (hasDerivWithinAt_modePoiseuilleSemigroup ν hν j hw₀ ht)).const_mul (1 / 2 : ℝ) using 1
    ring
  have ht1 : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2) * α * ν * s)
      ((1 / 2) * α * ν) (Set.Ici 0) t :=
    (((hasDerivAt_id' t).hasDerivWithinAt.const_mul ((1 / 2) * α * ν)).congr_deriv (by ring))
  have h2 := ht1.mul (hasDerivWithinAt_modeGradNormSq ν hν j hw₀ ht)
  have ht2 : HasDerivWithinAt (fun s : ℝ ↦ 2 * β * ν * s ^ 2)
      (4 * β * ν * t) (Set.Ici 0) t :=
    ((((hasDerivAt_id' t).hasDerivWithinAt.pow 2).const_mul (2 * β * ν)).congr_deriv
      (by norm_num; ring))
  have h3 := ht2.mul (hasDerivWithinAt_modeCrossInner ν hν j hw₀ ht)
  have ht3 : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2) * γ * ν * s ^ 3)
      ((3 / 2) * γ * ν * t ^ 2) (Set.Ici 0) t :=
    ((((hasDerivAt_id' t).hasDerivWithinAt.pow 3).const_mul ((1 / 2) * γ * ν)).congr_deriv
      (by norm_num; ring))
  have h4 := ht3.mul (hasDerivWithinAt_modeWeightStream ν hν j hw₀ ht)
  have hfn : (fun s : ℝ ↦ modeHypoFunctional α β γ ν s j (S.realOperator s w₀)) =
      fun s : ℝ ↦ (1 / 2) * ‖S.realOperator s w₀‖ ^ 2 +
        (1 / 2) * α * ν * s * modeGradNormSq j (S.realOperator s w₀) +
        2 * β * ν * s ^ 2 * modeCrossInner j (S.realOperator s w₀) +
        (1 / 2) * γ * ν * s ^ 3 *
          ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator s w₀)‖ ^ 2 +
            2 * modeStreamGradDxNormSq j (S.realOperator s w₀)) :=
    funext fun s ↦ modeHypoFunctional_def α β γ ν s j (S.realOperator s w₀)
  change HasDerivWithinAt (fun s : ℝ ↦ modeHypoFunctional α β γ ν s j (S.realOperator s w₀))
    (modeHypoDerivRHS α β γ ν t j (S.realOperator t w₀)) (Set.Ici 0) t
  rw [hfn, ← static_deriv_modeHypoFunctional α β γ ν t hwt hdotwt]
  convert ((h1.add h2).add h3).add h4 using 1
  ring

/-- Continuity of `modeHypoFunctional` along a `domainPow 2` semigroup orbit on `Set.Ici 0`. -/
theorem continuousOn_modeHypoFunctional (α β γ ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeHypoFunctional α β γ ν s j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) :=
  DifferentiableOn.continuousOn fun _ ht ↦
    (hasDerivWithinAt_modeHypoFunctional α β γ ν hν j hw₀ ht).differentiableWithinAt

/-- Continuity of `modeHypoDerivRHS` along a `domainPow 2` semigroup orbit on `Set.Ici 0`. -/
theorem continuousOn_modeHypoDerivRHS (α β γ ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) :
    ContinuousOn
      (fun s : ℝ ↦ modeHypoDerivRHS α β γ ν s j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ici 0) := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hcw := continuousOn_modePoiseuilleSemigroup ν hν j w₀
  have hcdy := continuousOn_modeDerivY_modePoiseuilleSemigroup ν hν j hw₀
  have hclap := continuousOn_modeLaplacian_modePoiseuilleSemigroup ν hν j hw₀
  have hcdx := continuousOn_modeStreamDx_modePoiseuilleSemigroup ν hν j w₀
  have hcsdy := continuousOn_modeStreamDy_modePoiseuilleSemigroup ν hν j w₀
  have hc_grad : ContinuousOn (fun s : ℝ ↦ modeGradNormSq j (S.realOperator s w₀)) (Set.Ici 0) := by
    have hfn : (fun s : ℝ ↦ modeGradNormSq j (S.realOperator s w₀)) =
        fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2 +
          ‖modeDerivY (S.realOperator s w₀)‖ ^ 2 :=
      funext fun _ ↦ modeGradNormSq_def j _
    rw [hfn]
    exact (continuousOn_const.mul (hcw.norm.pow 2)).add (hcdy.norm.pow 2)
  have hc_str : ContinuousOn
      (fun s : ℝ ↦ modeStreamGradDxNormSq j (S.realOperator s w₀)) (Set.Ici 0) := by
    have hfn : (fun s : ℝ ↦ modeStreamGradDxNormSq j (S.realOperator s w₀)) =
        fun s : ℝ ↦ (j : ℝ) ^ 2 *
          (‖modeStreamDx j (S.realOperator s w₀)‖ ^ 2 +
            ‖modeStreamDy j (S.realOperator s w₀)‖ ^ 2) :=
      funext fun _ ↦ modeStreamGradDxNormSq_def j _
    rw [hfn]
    exact continuousOn_const.mul ((hcdx.norm.pow 2).add (hcsdy.norm.pow 2))
  have hc_cross : ContinuousOn (fun s : ℝ ↦ modeCrossInner j (S.realOperator s w₀))
      (Set.Ici 0) := by
    by_cases hj : j = 0
    · subst hj
      simp only [modeCrossInner_zero_mode]
      exact continuousOn_const
    · have hcmy := continuousOn_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀
      have hfn : (fun s : ℝ ↦ modeCrossInner j (S.realOperator s w₀)) =
          fun s : ℝ ↦ (⟪modeDerivY (S.realOperator s w₀),
            (Complex.I * (j : ℂ)) • modeMulY (S.realOperator s w₀)⟫_ℂ).re :=
        funext fun _ ↦ modeCrossInner_def j _
      rw [hfn]
      exact Complex.continuous_re.comp_continuousOn
        (hcdy.inner (hcmy.const_smul (Complex.I * (j : ℂ))))
  have hc_lap_mydy : ContinuousOn
      (fun s : ℝ ↦ (⟪modeLaplacian j (S.realOperator s w₀),
        (Complex.I * (j : ℂ)) • modeMulY (modeDerivY (S.realOperator s w₀))⟫_ℂ).re)
      (Set.Ici 0) := by
    by_cases hj : j = 0
    · subst hj
      simp only [Int.cast_zero, mul_zero, zero_smul, inner_zero_right, Complex.zero_re]
      exact continuousOn_const
    · have hcmydy := continuousOn_modeMulY_modeDerivY_modePoiseuilleSemigroup ν hν j hj hw₀
      exact Complex.continuous_re.comp_continuousOn
        (hclap.inner (hcmydy.const_smul (Complex.I * (j : ℂ))))
  have hc_jmy : ContinuousOn
      (fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖modeMulY (S.realOperator s w₀)‖ ^ 2) (Set.Ici 0) := by
    by_cases hj : j = 0
    · subst hj; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]; exact continuousOn_const
    · exact continuousOn_const.mul
        ((continuousOn_modeMulY_modePoiseuilleSemigroup ν hν j hj hw₀).norm.pow 2)
  have hc_jmydy : ContinuousOn
      (fun s : ℝ ↦ (j : ℝ) ^ 2 *
        ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator s w₀)‖ ^ 2 +
          ‖modeMulY (modeDerivY (S.realOperator s w₀))‖ ^ 2)) (Set.Ici 0) := by
    by_cases hj : j = 0
    · subst hj; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]; exact continuousOn_const
    · have hcmydy := continuousOn_modeMulY_modeDerivY_modePoiseuilleSemigroup ν hν j hj hw₀
      exact continuousOn_const.mul (hc_jmy.add (hcmydy.norm.pow 2))
  have hfn : (fun s : ℝ ↦ modeHypoDerivRHS α β γ ν s j (S.realOperator s w₀)) =
      fun s : ℝ ↦ -ν * modeGradNormSq j (S.realOperator s w₀) +
        (α * ν / 2) * modeGradNormSq j (S.realOperator s w₀) +
        α * ν * s * (-ν * ‖modeLaplacian j (S.realOperator s w₀)‖ ^ 2 -
          2 * modeCrossInner j (S.realOperator s w₀)) +
        4 * β * s * ν * modeCrossInner j (S.realOperator s w₀) +
        2 * β * ν * s ^ 2 *
          (-2 * ν * (⟪modeLaplacian j (S.realOperator s w₀),
              (Complex.I * (j : ℂ)) • modeMulY (modeDerivY (S.realOperator s w₀))⟫_ℂ).re -
            2 * ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator s w₀)‖ ^ 2) -
            4 * ((j : ℝ) ^ 2 * ‖modeStreamDy j (S.realOperator s w₀)‖ ^ 2)) +
        (3 / 2) * γ * s ^ 2 * ν *
          ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator s w₀)‖ ^ 2 +
            2 * modeStreamGradDxNormSq j (S.realOperator s w₀)) +
        γ * ν * s ^ 3 *
          (-ν * ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator s w₀)‖ ^ 2 +
              ‖modeMulY (modeDerivY (S.realOperator s w₀))‖ ^ 2)) -
            ν * ((j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2)) := by
    ext s; rw [modeHypoDerivRHS_def]; ring
  change ContinuousOn (fun s : ℝ ↦ modeHypoDerivRHS α β γ ν s j (S.realOperator s w₀)) (Set.Ici 0)
  rw [hfn]
  have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Ici 0) := continuousOn_id
  exact ((((((continuousOn_const.mul hc_grad).add (continuousOn_const.mul hc_grad)).add
      ((continuousOn_const.mul hid).mul
        ((continuousOn_const.mul (hclap.norm.pow 2)).sub (continuousOn_const.mul hc_cross)))).add
      (((continuousOn_const.mul hid).mul continuousOn_const).mul hc_cross)).add
      ((continuousOn_const.mul (hid.pow 2)).mul
        (((continuousOn_const.mul hc_lap_mydy).sub (continuousOn_const.mul hc_jmy)).sub
          (continuousOn_const.mul (continuousOn_const.mul (hcsdy.norm.pow 2)))))).add
      (((continuousOn_const.mul (hid.pow 2)).mul continuousOn_const).mul
        (hc_jmy.add (continuousOn_const.mul hc_str)))).add
      ((continuousOn_const.mul (hid.pow 3)).mul
        ((continuousOn_const.mul hc_jmydy).sub
          (continuousOn_const.mul (continuousOn_const.mul (hcw.norm.pow 2)))))

/-! ### 2. Functional Monotonicity and Integral Dissipation Inequality on `domainPow 2` -/

/-- Fundamental theorem of calculus for `modeHypoFunctional` along a `domainPow 2` orbit on
$[t_1, t_2] \subset [0, \infty)$. -/
theorem modeHypoFunctional_realOperator_sub_eq_integral (α β γ ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, modeHypoDerivRHS α β γ ν s j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) =
      modeHypoFunctional α β γ ν t₂ j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t₂ w₀) -
        modeHypoFunctional α β γ ν t₁ j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t₁ w₀) := by
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ici 0 := fun _ hs ↦ ht₁.trans hs.1
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real h12
    ((continuousOn_modeHypoFunctional α β γ ν hν j hw₀).mono hsub)
    (fun s hs ↦ (hasDerivWithinAt_modeHypoFunctional α β γ ν hν j hw₀
      (ht₁.trans hs.1.le)).mono (Ioi_subset_Ici (ht₁.trans hs.1.le)))
    ((continuousOn_modeHypoDerivRHS α β γ ν hν j hw₀).mono hsub).integrableOn_Icc

/-- Integral dissipation inequality for `modeHypoFunctional` on `domainPow 2`. -/
theorem modeHypoFunctional_realOperator_add_integral_le {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    modeHypoFunctional α β γ ν t j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀) +
      γ * ν ^ 2 * (j : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t,
        s ^ 3 * ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
          s w₀‖ ^ 2 ≤
      (1 / 2) * ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hftc := modeHypoFunctional_realOperator_sub_eq_integral α β γ ν hν j hw₀ le_rfl ht
  rw [modeHypoFunctional_zero_time, S.realOperator_zero_apply] at hftc
  have hcont_rhs : ContinuousOn (fun s : ℝ ↦ -γ * ν ^ 2 * s ^ 3 *
      ((j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2)) (Set.Icc 0 t) :=
    ((continuousOn_const.mul (continuousOn_id.pow 3)).mul
      (continuousOn_const.mul ((S.realOperator_continuousOn_Ici w₀).norm.pow 2))).mono
      Icc_subset_Ici_self
  have hmono : ∫ s in (0 : ℝ)..t, modeHypoDerivRHS α β γ ν s j (S.realOperator s w₀) ≤
      ∫ s in (0 : ℝ)..t, -γ * ν ^ 2 * s ^ 3 * ((j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2) :=
    intervalIntegral.integral_mono_on ht
      (((continuousOn_modeHypoDerivRHS α β γ ν hν j hw₀).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
      (hcont_rhs.intervalIntegrable_of_Icc ht) fun s hs ↦
        modeHypoDerivRHS_le hcond hν.le hs.1
          ((mem_modePoiseuilleDomainSubmodule j).mp
            (mem_modePoiseuilleDomain_realOperator ν hν j s
              (by rw [← modePoiseuillePMap_domain ν j]
                  exact LinearPMap.domainPow_succ_le_domain _ 1 hw₀)))
  have hpull : ∫ s in (0 : ℝ)..t, -γ * ν ^ 2 * s ^ 3 * ((j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2) =
      -(γ * ν ^ 2 * (j : ℝ) ^ 2) * ∫ s in (0 : ℝ)..t, s ^ 3 * ‖S.realOperator s w₀‖ ^ 2 := by
    have hfn : (fun s : ℝ ↦ -γ * ν ^ 2 * s ^ 3 * ((j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2)) =
        fun s : ℝ ↦ -(γ * ν ^ 2 * (j : ℝ) ^ 2) * (s ^ 3 * ‖S.realOperator s w₀‖ ^ 2) := by
      ext s; ring
    rw [hfn, intervalIntegral.integral_const_mul]
  change modeHypoFunctional α β γ ν t j (S.realOperator t w₀) +
      γ * ν ^ 2 * (j : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t, s ^ 3 * ‖S.realOperator s w₀‖ ^ 2 ≤
    (1 / 2) * ‖w₀‖ ^ 2
  linarith

/-- Non-increasing monotonicity of `modeHypoFunctional` along a `domainPow 2` orbit. -/
theorem modeHypoFunctional_realOperator_anti {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    modeHypoFunctional α β γ ν t₂ j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t₂ w₀) ≤
      modeHypoFunctional α β γ ν t₁ j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t₁ w₀) := by
  have hftc := modeHypoFunctional_realOperator_sub_eq_integral α β γ ν hν j hw₀ ht₁ h12
  have hγ : 0 < γ := (satisfiesHypoParamConds_iff α β γ).mp hcond |>.2.2.1
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ici 0 := fun _ hs ↦ ht₁.trans hs.1
  have hnonpos : ∫ s in t₁..t₂, modeHypoDerivRHS α β γ ν s j
      ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) ≤ 0 := by
    have h0 : ∫ s in t₁..t₂, modeHypoDerivRHS α β γ ν s j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) ≤
        ∫ _ in t₁..t₂, (0 : ℝ) :=
      intervalIntegral.integral_mono_on h12
        (((continuousOn_modeHypoDerivRHS α β γ ν hν j hw₀).mono hsub).intervalIntegrable_of_Icc h12)
        intervalIntegrable_const fun s hs ↦ by
          have h1 := modeHypoDerivRHS_le hcond hν.le (ht₁.trans hs.1)
            ((mem_modePoiseuilleDomainSubmodule j).mp
              (mem_modePoiseuilleDomain_realOperator ν hν j s
                (by rw [← modePoiseuillePMap_domain ν j]
                    exact LinearPMap.domainPow_succ_le_domain _ 1 hw₀)))
          have hs0 : 0 ≤ s := ht₁.trans hs.1
          have hneg : -γ * ν ^ 2 * s ^ 3 * ((j : ℝ) ^ 2 *
              ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                s w₀‖ ^ 2) ≤ 0 := by
            linarith [show 0 ≤ γ * ν ^ 2 * s ^ 3 * ((j : ℝ) ^ 2 *
              ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
                s w₀‖ ^ 2) by positivity]
          exact h1.trans hneg
    simpa only [intervalIntegral.integral_zero] using h0
  linarith

/-- Upper bound $\Phi_j(t) \le \frac{1}{2} \|w_0\|^2$ along a `domainPow 2` orbit. -/
theorem modeHypoFunctional_realOperator_le_half {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    modeHypoFunctional α β γ ν t j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀) ≤
      (1 / 2) * ‖w₀‖ ^ 2 := by
  have hanti := modeHypoFunctional_realOperator_anti hcond hν j hw₀ le_rfl ht
  rwa [modeHypoFunctional_zero_time,
    (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator_zero_apply] at hanti

/-- Repaired integral energy-time bound along a `domainPow 2` orbit:
$\frac{1}{2}\|w(t)\|^2 + \gamma \nu^2 j^2 \int_0^t s^3 \|w(s)\|^2\,ds \le \frac{1}{2}\|w_0\|^2$. -/
theorem norm_modePoiseuilleSemigroup_sq_add_integral_le {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {w₀ : ModeL2} (hw₀ : w₀ ∈ (modePoiseuillePMap ν j).domainPow 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2) * ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
        t w₀‖ ^ 2 +
      γ * ν ^ 2 * (j : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t,
        s ^ 3 * ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
          s w₀‖ ^ 2 ≤
      (1 / 2) * ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hadd := modeHypoFunctional_realOperator_add_integral_le hcond hν j hw₀ ht
  have hcoerc := modeHypoFunctional_ge_coercive hcond hν.le ht j (S.realOperator t w₀)
  obtain ⟨hα, _, hγ, _, _, _, _, _⟩ := (satisfiesHypoParamConds_iff α β γ).mp hcond
  have hgrad_nn : 0 ≤ (1 / 4) * α * ν * t * modeGradNormSq j (S.realOperator t w₀) :=
    mul_nonneg (by positivity) (modeGradNormSq_nonneg j _)
  have hstr_nn : 0 ≤ (1 / 4) * γ * ν * t ^ 3 *
      ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator t w₀)‖ ^ 2 +
        2 * modeStreamGradDxNormSq j (S.realOperator t w₀)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg zero_le_two (modeStreamGradDxNormSq_nonneg j _)))
  change (1 / 2) * ‖S.realOperator t w₀‖ ^ 2 +
      γ * ν ^ 2 * (j : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t, s ^ 3 * ‖S.realOperator s w₀‖ ^ 2 ≤
    (1 / 2) * ‖w₀‖ ^ 2
  linarith

/-! ### 3. Density Extension to All `ModeL2`: Polynomial Decay and Stream-Gradient Decay -/

/-- Monotonicity of the $L^2$ norm along `modePoiseuilleSemigroup` for $0 \le s \le t$. -/
theorem norm_modePoiseuilleSemigroup_anti (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ≤
      ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀‖ := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsplit : S.realOperator t w₀ = S.realOperator (t - s) (S.realOperator s w₀) := by
    have h := S.realOperator_add_apply (t - s) s hts hs w₀
    rwa [sub_add_cancel] at h
  change ‖S.realOperator t w₀‖ ≤ ‖S.realOperator s w₀‖
  rw [hsplit]
  exact norm_modePoiseuilleSemigroup_le ν hν j (t - s) (S.realOperator s w₀)

/-- Modewise polynomial $L^2$ decay for all $w_0 \in L^2(\mathbb{R})$ and $t \ge 0$:
$\|e^{\mathcal{L}_{\nu, j} t} w_0\|^2 \le
(1 + \frac{\gamma}{2} \nu^2 j^2 t^4)^{-1} \|w_0\|^2$. -/
theorem norm_modePoiseuilleSemigroup_sq_le_one_div {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ^ 2 ≤
      (1 / (1 + (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2 * t ^ 4)) * ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hγ : 0 < γ := (satisfiesHypoParamConds_iff α β γ).mp hcond |>.2.2.1
  have hden : 0 < 1 + (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2 * t ^ 4 := by positivity
  have hclosed : IsClosed {w : ModeL2 |
      ‖S.realOperator t w‖ ^ 2 ≤
        (1 / (1 + (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2 * t ^ 4)) * ‖w‖ ^ 2} :=
    isClosed_le ((S.realOperator t).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))
  have hdense : Dense ((modePoiseuillePMap ν j).domainPow 2 : Set ModeL2) := by
    have h := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.dense_domainPow 2
    rwa [modePoiseuilleSemigroup_generator] at h
  refine hclosed.closure_subset_iff.mpr (fun w hw ↦ ?_) (hdense w₀)
  change ‖S.realOperator t w‖ ^ 2 ≤
    (1 / (1 + (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2 * t ^ 4)) * ‖w‖ ^ 2
  have hbd := norm_modePoiseuilleSemigroup_sq_add_integral_le hcond hν j hw ht
  have hint_mono : ∫ s in (0 : ℝ)..t, s ^ 3 * ‖S.realOperator t w‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t, s ^ 3 * ‖S.realOperator s w‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on ht
      (((continuousOn_id.pow 3).mul continuousOn_const).intervalIntegrable_of_Icc ht)
      ((((continuousOn_id.pow 3).mul
        ((S.realOperator_continuousOn_Ici w).norm.pow 2)).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht) fun s hs ↦ ?_
    have hnorm := norm_modePoiseuilleSemigroup_anti ν hν j hs.1 hs.2 w
    have hsq : ‖S.realOperator t w‖ ^ 2 ≤ ‖S.realOperator s w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hs.1 3)
  have hint_eval : ∫ s in (0 : ℝ)..t, s ^ 3 * ‖S.realOperator t w‖ ^ 2 =
      (t ^ 4 / 4) * ‖S.realOperator t w‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  have hmul : (1 + (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2 * t ^ 4) * ‖S.realOperator t w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hcoeff : 0 ≤ γ * ν ^ 2 * (j : ℝ) ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left (hint_eval ▸ hint_mono) hcoeff
    linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hden]
  exact hmul

/-- Modewise stream-gradient bound for all $w_0 \in L^2(\mathbb{R})$ and $t \ge 0$:
$\frac{1}{2} \gamma \nu t^3 \|\nabla_j \partial_x \psi_j(t)\|^2 \le \frac{1}{2} \|w_0\|^2$. -/
theorem modeStreamGradDxNormSq_modePoiseuilleSemigroup_le {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (w₀ : ModeL2) :
    (1 / 2) * γ * ν * t ^ 3 * modeStreamGradDxNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀) ≤
      (1 / 2) * ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hcont_str : Continuous (fun w : ModeL2 ↦
      modeStreamGradDxNormSq j (S.realOperator t w)) := by
    have hfn : (fun w : ModeL2 ↦ modeStreamGradDxNormSq j (S.realOperator t w)) =
        fun w : ModeL2 ↦ (j : ℝ) ^ 2 *
          (‖modeStreamDx j (S.realOperator t w)‖ ^ 2 +
            ‖modeStreamDy j (S.realOperator t w)‖ ^ 2) :=
      funext fun _ ↦ modeStreamGradDxNormSq_def j _
    rw [hfn]
    exact continuous_const.mul
      ((((modeStreamDx j).continuous.comp (S.realOperator t).continuous).norm.pow 2).add
        (((modeStreamDy j).continuous.comp (S.realOperator t).continuous).norm.pow 2))
  have hclosed : IsClosed {w : ModeL2 |
      (1 / 2) * γ * ν * t ^ 3 * modeStreamGradDxNormSq j (S.realOperator t w) ≤
        (1 / 2) * ‖w‖ ^ 2} :=
    isClosed_le (continuous_const.mul hcont_str) (continuous_const.mul (continuous_norm.pow 2))
  have hdense : Dense ((modePoiseuillePMap ν j).domainPow 2 : Set ModeL2) := by
    have h := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.dense_domainPow 2
    rwa [modePoiseuilleSemigroup_generator] at h
  refine hclosed.closure_subset_iff.mpr (fun w hw ↦ ?_) (hdense w₀)
  change (1 / 2) * γ * ν * t ^ 3 * modeStreamGradDxNormSq j (S.realOperator t w) ≤
    (1 / 2) * ‖w‖ ^ 2
  have hle := modeHypoFunctional_realOperator_le_half hcond hν j hw ht
  have hcoerc := modeHypoFunctional_ge_coercive hcond hν.le ht j (S.realOperator t w)
  obtain ⟨hα, _, hγ, _, _, _, _, _⟩ := (satisfiesHypoParamConds_iff α β γ).mp hcond
  have h1 : 0 ≤ (1 / 2) * ‖S.realOperator t w‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 4) * α * ν * t * modeGradNormSq j (S.realOperator t w) :=
    mul_nonneg (by positivity) (modeGradNormSq_nonneg j _)
  have h3 : 0 ≤ (1 / 4) * γ * ν * t ^ 3 * ((j : ℝ) ^ 2 * ‖modeMulY (S.realOperator t w)‖ ^ 2) :=
    by positivity
  linarith

/-- Rescaled modewise stream-gradient bound:
$\gamma \nu t^3 \|\nabla_j \partial_x \psi_j(t)\|^2 \le \|w_0\|^2$. -/
theorem mul_modeStreamGradDxNormSq_modePoiseuilleSemigroup_le {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (w₀ : ModeL2) :
    γ * ν * t ^ 3 * modeStreamGradDxNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀) ≤
      ‖w₀‖ ^ 2 := by
  linarith [modeStreamGradDxNormSq_modePoiseuilleSemigroup_le hcond hν j ht w₀]

/-- Modewise velocity decay for nonzero modes $j \ne 0$ and $t > 0$:
$\|\partial_x \Delta_j^{-1} w(t)\|^2 + \|\partial_y \Delta_j^{-1} w(t)\|^2 \le
\frac{2}{\gamma \nu j^2 t^3} \|w_0\|^2$. -/
theorem norm_modeStreamGrad_sq_modePoiseuilleSemigroup_le {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) {j : ℤ} (hj : j ≠ 0)
    {t : ℝ} (ht : 0 < t) (w₀ : ModeL2) :
    ‖modeStreamDx j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)‖ ^ 2 +
      ‖modeStreamDy j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀)‖ ^ 2 ≤
      (2 / (γ * ν * (j : ℝ) ^ 2 * t ^ 3)) * ‖w₀‖ ^ 2 := by
  have hγ : 0 < γ := (satisfiesHypoParamConds_iff α β γ).mp hcond |>.2.2.1
  have hj2 : 0 < (j : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)
  have hden : 0 < γ * ν * (j : ℝ) ^ 2 * t ^ 3 := by positivity
  have hbd := mul_modeStreamGradDxNormSq_modePoiseuilleSemigroup_le hcond hν j ht.le w₀
  rw [modeStreamGradDxNormSq_def] at hbd
  rw [div_mul_eq_mul_div, le_div_iff₀' hden]
  linarith [sq_nonneg ‖w₀‖]

/-! ### 4. Dyadic Iteration and Modewise Enhanced Dissipation -/

/-- Modewise enhanced dissipation exponential rate constant
$c(\gamma) = \frac{\ln 2}{2} (\gamma / 2)^{1/4}$. -/
def hypoDecayRate (γ : ℝ) : ℝ :=
  (Real.log 2 / 2) * (γ / 2) ^ ((1 : ℝ) / 4)

lemma hypoDecayRate_def (γ : ℝ) :
    hypoDecayRate γ = (Real.log 2 / 2) * (γ / 2) ^ ((1 : ℝ) / 4) := by rfl

/-- Positivity of `hypoDecayRate γ` for $\gamma > 0$. -/
theorem hypoDecayRate_pos {γ : ℝ} (hγ : 0 < γ) : 0 < hypoDecayRate γ := by
  rw [hypoDecayRate_def]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : 0 < (γ / 2) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
  positivity

private lemma norm_modePoiseuilleSemigroup_iter_sq_le {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) {j : ℤ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀_eq : (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2 * t₀ ^ 4 = 1)
    (n : ℕ) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator
        ((n : ℝ) * t₀) w₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ n * ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul]
    change ‖S.realOperator 0 w₀‖ ^ 2 ≤ ‖w₀‖ ^ 2
    rw [S.realOperator_zero_apply]
  | succ k ih =>
    have hsplit : S.realOperator (((k + 1 : ℕ) : ℝ) * t₀) w₀ =
        S.realOperator t₀ (S.realOperator ((k : ℝ) * t₀) w₀) := by
      rw [show ((k + 1 : ℕ) : ℝ) * t₀ = t₀ + (k : ℝ) * t₀ by push_cast; ring,
        S.realOperator_add_apply t₀ ((k : ℝ) * t₀) ht₀ (by positivity) w₀]
    change ‖S.realOperator (((k + 1 : ℕ) : ℝ) * t₀) w₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖w₀‖ ^ 2
    rw [hsplit]
    have hstep := norm_modePoiseuilleSemigroup_sq_le_one_div hcond hν j ht₀
      (S.realOperator ((k : ℝ) * t₀) w₀)
    rw [ht₀_eq, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at hstep
    calc ‖S.realOperator t₀ (S.realOperator ((k : ℝ) * t₀) w₀)‖ ^ 2
        ≤ (1 / 2 : ℝ) * ‖S.realOperator ((k : ℝ) * t₀) w₀‖ ^ 2 := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖w₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * ‖w₀‖ ^ 2 := by rw [pow_succ']; ring

/-- Modewise enhanced dissipation estimate for all $w_0 \in L^2(\mathbb{R})$, $j \in \mathbb{Z}$,
$\nu > 0$, and $t \ge 0$:
$\|e^{\mathcal{L}_{\nu, j} t} w_0\| \le
\sqrt{2}\, e^{-c(\gamma) \nu^{1/2} |j|^{1/2} t} \|w_0\|$. -/
theorem norm_modePoiseuilleSemigroup_le_enhanced_exp {α β γ ν : ℝ}
    (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 < ν) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ≤
      Real.sqrt 2 *
        Real.exp (-hypoDecayRate γ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t) * ‖w₀‖ := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, abs_zero, Real.sqrt_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
    calc ‖S.realOperator t w₀‖
        ≤ ‖w₀‖ := norm_modePoiseuilleSemigroup_le ν hν 0 t w₀
      _ = 1 * ‖w₀‖ := (one_mul _).symm
      _ ≤ Real.sqrt 2 * ‖w₀‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w₀)
  · have hγ : 0 < γ := (satisfiesHypoParamConds_iff α β γ).mp hcond |>.2.2.1
    have hj_pos : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
    have hj2_pos : 0 < (j : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)
    set A : ℝ := (γ / 2) * ν ^ 2 * (j : ℝ) ^ 2
    have hA : 0 < A := by positivity
    set t₀ : ℝ := A ^ (-(1 : ℝ) / 4)
    have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos hA _
    have ht₀_pow4 : A * t₀ ^ 4 = 1 := by
      have h4 : t₀ ^ 4 = A⁻¹ := by
        dsimp only [t₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
        norm_num
        exact Real.rpow_neg_one A
      rw [h4, mul_inv_cancel₀ hA.ne']
    have ht₀_inv : t₀⁻¹ = (γ / 2) ^ ((1 : ℝ) / 4) * Real.sqrt ν * Real.sqrt |(j : ℝ)| := by
      have h1 : t₀⁻¹ = A ^ ((1 : ℝ) / 4) := by
        dsimp only [t₀]
        rw [← Real.rpow_neg hA.le]
        congr 1; ring
      have hA_eq : A = (γ / 2) * (ν ^ 2 * |(j : ℝ)| ^ 2) := by
        dsimp only [A]; rw [sq_abs]; ring
      have hν_pow : (ν ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt ν := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      have hj_pow : (|(j : ℝ)| ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt |(j : ℝ)| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [h1, hA_eq, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), hν_pow, hj_pow, mul_assoc]
    set n : ℕ := Nat.floor (t / t₀)
    have hn_le : (n : ℝ) * t₀ ≤ t :=
      (le_div_iff₀ ht₀).mp (Nat.floor_le (div_nonneg ht ht₀.le))
    have hn_gt : t / t₀ - 1 < (n : ℝ) := by
      linarith [Nat.lt_floor_add_one (t / t₀)]
    have hnorm_le : ‖S.realOperator t w₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ n * ‖w₀‖ ^ 2 := by
      have hanti := norm_modePoiseuilleSemigroup_anti ν hν j (by positivity) hn_le w₀
      exact (pow_le_pow_left₀ (norm_nonneg _) hanti 2).trans
        (norm_modePoiseuilleSemigroup_iter_sq_le hcond hν ht₀.le ht₀_pow4 n w₀)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hhalf_pow : (1 / 2 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
      rw [show -(n : ℝ) * Real.log 2 = (n : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul,
        Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have hexp_le : (1 / 2 : ℝ) ^ n ≤
        (Real.sqrt 2 *
          Real.exp (-hypoDecayRate γ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t)) ^ 2 := by
      rw [hhalf_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.exp_nat_mul]
      have hrate : (2 : ℕ) * (-hypoDecayRate γ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t) =
          -(t / t₀) * Real.log 2 := by
        rw [hypoDecayRate_def, show t / t₀ = t * t₀⁻¹ from div_eq_mul_inv t t₀, ht₀_inv]
        push_cast; ring
      have h2exp : (2 : ℝ) * Real.exp (-(t / t₀) * Real.log 2) =
          Real.exp (Real.log 2 - (t / t₀) * Real.log 2) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log zero_lt_two,
          show -((t / t₀) * Real.log 2) = -(t / t₀) * Real.log 2 by ring]
      rw [hrate, h2exp]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsq : ‖S.realOperator t w₀‖ ^ 2 ≤
        (Real.sqrt 2 *
          Real.exp (-hypoDecayRate γ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t) * ‖w₀‖) ^ 2 := by
      calc ‖S.realOperator t w₀‖ ^ 2
          ≤ (1 / 2 : ℝ) ^ n * ‖w₀‖ ^ 2 := hnorm_le
        _ ≤ (Real.sqrt 2 *
              Real.exp (-hypoDecayRate γ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t)) ^ 2 *
              ‖w₀‖ ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ = (Real.sqrt 2 *
              Real.exp (-hypoDecayRate γ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t) * ‖w₀‖) ^ 2 :=
            by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Explicit modewise enhanced dissipation prefactor $C_0 = \sqrt{2}$. -/
def modeHypoConstC0 : ℝ := Real.sqrt 2

lemma modeHypoConstC0_def : modeHypoConstC0 = Real.sqrt 2 := by rfl

/-- Positivity of `modeHypoConstC0`. -/
theorem modeHypoConstC0_pos : 0 < modeHypoConstC0 := by
  rw [modeHypoConstC0_def]
  exact Real.sqrt_pos.mpr zero_lt_two

/-- Explicit modewise enhanced dissipation exponent constant obtained at $\varepsilon = 1/40$. -/
def modeHypoConstc0 : ℝ := hypoDecayRate (hypoGamma (1 / 40))

lemma modeHypoConstc0_def : modeHypoConstc0 = hypoDecayRate (hypoGamma (1 / 40)) := by rfl

/-- Positivity of `modeHypoConstc0`. -/
theorem modeHypoConstc0_pos : 0 < modeHypoConstc0 := by
  rw [modeHypoConstc0_def]
  refine hypoDecayRate_pos ?_
  rw [hypoGamma_apply]
  norm_num

/-- Modewise enhanced dissipation with explicit parameter-independent constants `modeHypoConstC0`
and `modeHypoConstc0`. -/
theorem norm_modePoiseuilleSemigroup_le_enhanced_exp_const (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ≤
      modeHypoConstC0 *
        Real.exp (-modeHypoConstc0 * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t) * ‖w₀‖ := by
  rw [modeHypoConstC0_def, modeHypoConstc0_def]
  exact norm_modePoiseuilleSemigroup_le_enhanced_exp
    (satisfiesHypoParamConds_of_lt (by norm_num : (0 : ℝ) < 1 / 40)
      (by norm_num : (1 / 40 : ℝ) < 1 / 36)) hν j ht w₀

/-- Existential modewise enhanced dissipation statement with constants independent of
$\nu$, $j$, $t$, and $w_0$. -/
theorem exists_modePoiseuilleSemigroup_enhanced_exp :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      ∀ (ν : ℝ) (hν : 0 < ν) (j : ℤ) {t : ℝ}, 0 ≤ t → ∀ w₀ : ModeL2,
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t w₀‖ ≤
          C₀ * Real.exp (-c₀ * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t) * ‖w₀‖ :=
  ⟨modeHypoConstC0, modeHypoConstc0, modeHypoConstC0_pos, modeHypoConstc0_pos,
    fun ν hν j _ ht w₀ ↦ norm_modePoiseuilleSemigroup_le_enhanced_exp_const ν hν j ht w₀⟩

end Papers.arxiv_2108_11602
