module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Krunić, Marko Nedeljkov, "Shadow wave
   solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit",
   arXiv:2105.14297 (v1), https://arxiv.org/abs/2105.14297. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2105_14297.Overcompressive
public import Papers.arxiv_2105_14297.Rarefaction
public import Papers.arxiv_2105_14297.RoeGodunov

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Composite Riemann Shadow-Rarefaction Solutions and Four-Subcase Classification

This module develops, under standard Lean axioms, the general Riemann problem for the scalar
two-flux conservation law
$$\partial_t u + \partial_x\bigl(H(x) f_r(u) + (1 - H(x)) f_l(u)\bigr) = 0$$
on positive-time spacetime $\mathbb{R} \times (0, \infty)$ for arbitrary initial states
$(u_l, u_r) \in \mathbb{R}^2$.

Splicing the centered backward rarefaction fan $\overleftarrow{R}(u_l, \theta_l)$ on
$x < -\varepsilon t$, the stationary shadow wave $SDW^0(u_0, u_1)$ on $[-\varepsilon t,
\varepsilon t)$, and the centered forward rarefaction fan $\overrightarrow{R}(\theta_r, u_r)$ on
$x \ge \varepsilon t$, we prove general distributional existence and convergence to
`riemannBackgroundProfile` plus $\kappa t \delta_0$, establish all four subcases (i)--(iv) of
Table 2, and construct a non-degenerate smooth joint witness realizing every subcase.

## Main declarations

* `Papers.arxiv_2105_14297.riemannBackgroundProfile`,
  `Papers.arxiv_2105_14297.riemannCompositeNet`,
  `Papers.arxiv_2105_14297.abs_riemannBackgroundProfile_le`,
  `Papers.arxiv_2105_14297.locallyIntegrableOn_riemannBackgroundProfile`,
  `Papers.arxiv_2105_14297.exists_riemann_shadow_rarefaction_solution`,
  `Papers.arxiv_2105_14297.riemann_table2_subcase_i`,
  `Papers.arxiv_2105_14297.riemann_table2_subcase_ii`,
  `Papers.arxiv_2105_14297.riemann_table2_subcase_iii`,
  `Papers.arxiv_2105_14297.riemann_table2_subcase_iv`,
  `Papers.arxiv_2105_14297.riemannWitnessLeftFlux`,
  `Papers.arxiv_2105_14297.riemannWitnessRightFlux`,
  `Papers.arxiv_2105_14297.riemannWitness_isUniformlySeparated`,
  `Papers.arxiv_2105_14297.riemannWitness_hasGrowth`,
  `Papers.arxiv_2105_14297.riemannWitness_satisfies_all_subcases`: composite shadow-rarefaction
  nets, general Riemann existence, four-subcase classification, and non-degenerate joint witness.

## Source correspondence

Source file: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`):
* Section 2.2 (lines 658--760): Figure 3 and Table 2.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_14297

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
/-! ### 3. Composite Riemann Shadow-Rarefaction Solutions and Four-Subcase Theorem -/

/-- Self-similar rarefaction background profile matching the backward rarefaction
$\overleftarrow{R}(u_l, \theta_l)(x/t)$ on $\{x < 0\}$ and the forward rarefaction
$\overrightarrow{R}(\theta_r, u_r)(x/t)$ on $\{x \ge 0\}$. -/
def riemannBackgroundProfile (fₗ fᵣ : ℝ → ℝ) (uₗ uᵣ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < 0 then
    backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)
  else
    forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2)

/-- Unfolding identity for `riemannBackgroundProfile`. -/
theorem riemannBackgroundProfile_def (fₗ fᵣ : ℝ → ℝ) (uₗ uᵣ : ℝ) (p : ℝ × ℝ) :
    riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p =
      if p.1 < 0 then backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)
      else forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2) := by rfl

/-- Evaluation of `riemannBackgroundProfile` in the left half-plane $\{x < 0\}$. -/
@[simp, grind =]
theorem riemannBackgroundProfile_of_lt {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ} {p : ℝ × ℝ} (hp : p.1 < 0) :
    riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p =
      backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2) :=
  ite_eq_left hp

/-- Evaluation of `riemannBackgroundProfile` in the right half-plane $\{x \ge 0\}$. -/
@[simp, grind =]
theorem riemannBackgroundProfile_of_ge {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p =
      forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2) :=
  ite_eq_right (not_lt.mpr hp)

/-- Composite shadow-rarefaction solution net on $\mathbb{R} \times (0, \infty)$ splicing
`backwardRarefaction` on $x < -\varepsilon t$, the stationary shadow wave intermediate states
`W.u₀ε ε` and `W.u₁ε ε` on $[-\varepsilon t, \varepsilon t)$, and `forwardRarefaction` on
$x \ge \varepsilon t$. -/
def riemannCompositeNet (fₗ fᵣ : ℝ → ℝ) (uₗ uᵣ : ℝ) (W : ShadowWaveNet) (ε : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  if p.1 < -ε * p.2 then backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)
  else if p.1 < 0 then W.u₀ε ε
  else if p.1 < ε * p.2 then W.u₁ε ε
  else forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2)

/-- Unfolding identity for `riemannCompositeNet`. -/
theorem riemannCompositeNet_def (fₗ fᵣ : ℝ → ℝ) (uₗ uᵣ : ℝ) (W : ShadowWaveNet) (ε : ℝ)
    (p : ℝ × ℝ) :
    riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p =
      if p.1 < -ε * p.2 then backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)
      else if p.1 < 0 then W.u₀ε ε
      else if p.1 < ε * p.2 then W.u₁ε ε
      else forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2) := by rfl

private lemma measurable_backwardRarefaction_comp (fₗ : ℝ → ℝ) (uₗ θₗ : ℝ) (hc : Continuous
    (backwardRarefaction fₗ uₗ θₗ)) :
    Measurable fun p : ℝ × ℝ ↦ backwardRarefaction fₗ uₗ θₗ (p.1 / p.2) :=
  hc.measurable.comp (measurable_fst.div measurable_snd)

private lemma measurable_forwardRarefaction_comp (fᵣ : ℝ → ℝ) (θᵣ uᵣ : ℝ) (hc : Continuous
    (forwardRarefaction fᵣ θᵣ uᵣ)) :
    Measurable fun p : ℝ × ℝ ↦ forwardRarefaction fᵣ θᵣ uᵣ (p.1 / p.2) :=
  hc.measurable.comp (measurable_fst.div measurable_snd)

private lemma abs_mem_Icc_bound {x a b : ℝ} (hx : x ∈ Set.Icc (min a b) (max a b)) :
    |x| ≤ max |a| |b| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩
    · have := hx.1; rw [h] at this; linarith [neg_abs_le a, le_max_left |a| |b|]
    · have := hx.1; rw [h] at this; linarith [neg_abs_le b, le_max_right |a| |b|]
  · rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
    · have := hx.2; rw [h] at this; linarith [le_abs_self a, le_max_left |a| |b|]
    · have := hx.2; rw [h] at this; linarith [le_abs_self b, le_max_right |a| |b|]

private lemma abs_backwardRarefaction_le {fₗ : ℝ → ℝ} (hf : ContDiff ℝ 1 fₗ)
    (hθ : deriv fₗ (convexFluxMin fₗ) = 0) {uₗ : ℝ}
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (ξ : ℝ) :
    |backwardRarefaction fₗ uₗ (convexFluxMin fₗ) ξ| ≤ max |uₗ| |convexFluxMin fₗ| :=
  abs_mem_Icc_bound (backwardRarefaction_mem_Icc hf hθ hmono ξ)

private lemma abs_forwardRarefaction_le {fᵣ : ℝ → ℝ} (hf : ContDiff ℝ 1 fᵣ)
    (hθ : deriv fᵣ (concaveFluxMax fᵣ) = 0) {uᵣ : ℝ}
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    (ξ : ℝ) :
    |forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ ξ| ≤ max |uᵣ| |concaveFluxMax fᵣ| :=
  abs_mem_Icc_bound (forwardRarefaction_mem_Icc hf hθ hanti ξ)

private lemma locallyIntegrableOn_bdd {ω : Opens (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {C : ℝ}
    (hg : Measurable g) (hC : ∀ p : ℝ × ℝ, |g p| ≤ C) : LocallyIntegrableOn g ω volume := by
  refine (locallyIntegrableOn_const (max C 0)).mono hg.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
  exact (hC p).trans (le_max_left C 0)

/-- Uniform pointwise bound on `riemannBackgroundProfile` when $f_l$ and $f_r$ have strictly
monotone/antitone derivatives on their respective rarefaction ranges. -/
theorem abs_riemannBackgroundProfile_le {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ}
    (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    (p : ℝ × ℝ) :
    |riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p| ≤
      max (max |uₗ| |convexFluxMin fₗ|) (max |uᵣ| |concaveFluxMax fᵣ|) := by
  rw [riemannBackgroundProfile_def]; split_ifs
  · exact (abs_backwardRarefaction_le hl.contDiff hl.deriv_convexFluxMin
      hmono (p.1 / p.2)).trans (le_max_left _ _)
  · exact (abs_forwardRarefaction_le hr.contDiff hr.deriv_concaveFluxMax
      hanti (p.1 / p.2)).trans (le_max_right _ _)

/-- Local integrability of `riemannBackgroundProfile` on any open set $\omega$. -/
theorem locallyIntegrableOn_riemannBackgroundProfile (ω : Opens (ℝ × ℝ)) {fₗ fᵣ : ℝ → ℝ}
    {uₗ uᵣ : ℝ} (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ))) :
    LocallyIntegrableOn (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ) ω volume :=
  locallyIntegrableOn_bdd
    (Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
      (measurable_backwardRarefaction_comp fₗ uₗ (convexFluxMin fₗ)
        (continuous_backwardRarefaction hl.contDiff hl.deriv_convexFluxMin hmono))
      (measurable_forwardRarefaction_comp fᵣ (concaveFluxMax fᵣ) uᵣ
        (continuous_forwardRarefaction hr.contDiff hr.deriv_concaveFluxMax hanti)))
    (abs_riemannBackgroundProfile_le hl hr hmono hanti)

private lemma locallyIntegrableOn_riemannCompositeNet_and_flux (ω : Opens (ℝ × ℝ))
    {fₗ fᵣ : ℝ → ℝ} {uₗ uᵣ : ℝ} (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    (W : ShadowWaveNet) (ε : ℝ) :
    LocallyIntegrableOn (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) ω volume ∧
      LocallyIntegrableOn
        (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p)) ω volume := by
  have hcb := continuous_backwardRarefaction hl.contDiff hl.deriv_convexFluxMin hmono
  have hcf := continuous_forwardRarefaction hr.contDiff hr.deriv_concaveFluxMax hanti
  set R := max (max |uₗ| |convexFluxMin fₗ|) (max |uᵣ| |concaveFluxMax fᵣ|)
  have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 < -ε * p.2} :=
    (isOpen_lt continuous_fst (continuous_const.mul continuous_snd)).measurableSet
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 < 0} :=
    (isOpen_lt continuous_fst continuous_const).measurableSet
  have hm3 : MeasurableSet {p : ℝ × ℝ | p.1 < ε * p.2} :=
    (isOpen_lt continuous_fst (continuous_const.mul continuous_snd)).measurableSet
  have hmeas_u : Measurable (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) :=
    Measurable.ite hm1 (measurable_backwardRarefaction_comp fₗ uₗ (convexFluxMin fₗ) hcb)
      (Measurable.ite hm2 measurable_const
        (Measurable.ite hm3 measurable_const
          (measurable_forwardRarefaction_comp fᵣ (concaveFluxMax fᵣ) uᵣ hcf)))
  have hb_R : ∀ ξ, |backwardRarefaction fₗ uₗ (convexFluxMin fₗ) ξ| ≤ R := fun ξ ↦
    (abs_backwardRarefaction_le hl.contDiff hl.deriv_convexFluxMin hmono ξ).trans (le_max_left _ _)
  have hf_R : ∀ ξ, |forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ ξ| ≤ R := fun ξ ↦
    (abs_forwardRarefaction_le hr.contDiff hr.deriv_concaveFluxMax hanti ξ).trans
      (le_max_right _ _)
  have hloc_u : LocallyIntegrableOn (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) ω volume := by
    refine locallyIntegrableOn_bdd (C := max R (max |W.u₀ε ε| |W.u₁ε ε|)) hmeas_u fun p ↦ ?_
    rw [riemannCompositeNet_def]; split_ifs
    · exact (hb_R _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hf_R _).trans (le_max_left _ _)
  obtain ⟨Mₗ, hMₗ⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
    (hl.contDiff.continuous.abs.continuousOn)
  obtain ⟨Mᵣ, hMᵣ⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
    (hr.contDiff.continuous.abs.continuousOn)
  set Cf := max (max (max Mₗ Mᵣ) (max |fₗ (W.u₀ε ε)| |fₗ (W.u₁ε ε)|))
    (max |fᵣ (W.u₀ε ε)| |fᵣ (W.u₁ε ε)|)
  have hmeas_f : Measurable
      (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p)) := by
    have heq : (fun p : ℝ × ℝ ↦ twoFlux fₗ fᵣ p.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p)) =
        fun p : ℝ × ℝ ↦ if p.1 < 0 then fₗ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p)
          else fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p) :=
      funext fun p ↦ twoFlux_eq_ite fₗ fᵣ p.1 _
    rw [heq]
    exact Measurable.ite hm2 (hl.contDiff.continuous.measurable.comp hmeas_u)
      (hr.contDiff.continuous.measurable.comp hmeas_u)
  refine ⟨hloc_u, locallyIntegrableOn_bdd (C := Cf) hmeas_f fun p ↦ ?_⟩
  rw [twoFlux_eq_ite, riemannCompositeNet_def]
  have hfl_R : ∀ y, |y| ≤ R → |fₗ y| ≤ Cf := fun y hy ↦
    (hMₗ (mem_image_of_mem _ (abs_le.mp hy))).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hfr_R : ∀ y, |y| ≤ R → |fᵣ y| ≤ Cf := fun y hy ↦
    (hMᵣ (mem_image_of_mem _ (abs_le.mp hy))).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hfl_0 : |fₗ (W.u₀ε ε)| ≤ Cf :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hfl_1 : |fₗ (W.u₁ε ε)| ≤ Cf :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hfr_0 : |fᵣ (W.u₀ε ε)| ≤ Cf := (le_max_left _ _).trans (le_max_right _ _)
  have hfr_1 : |fᵣ (W.u₁ε ε)| ≤ Cf := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hp0 : p.1 < 0
  · rw [ite_eq_left hp0]
    by_cases h1 : p.1 < -ε * p.2
    · rw [ite_eq_left h1]; exact hfl_R _ (hb_R _)
    · rw [ite_eq_right h1]
      by_cases h2 : p.1 < 0
      · rw [ite_eq_left h2]; exact hfl_0
      · rw [ite_eq_right h2]
        by_cases h3 : p.1 < ε * p.2
        · rw [ite_eq_left h3]; exact hfl_1
        · rw [ite_eq_right h3]; exact hfl_R _ (hf_R _)
  · rw [ite_eq_right hp0]
    by_cases h1 : p.1 < -ε * p.2
    · rw [ite_eq_left h1]; exact hfr_R _ (hb_R _)
    · rw [ite_eq_right h1]
      by_cases h2 : p.1 < 0
      · rw [ite_eq_left h2]; exact hfr_0
      · rw [ite_eq_right h2]
        by_cases h3 : p.1 < ε * p.2
        · rw [ite_eq_left h3]; exact hfr_1
        · rw [ite_eq_right h3]; exact hfr_R _ (hf_R _)

private lemma riemannCompositeNet_sub_shadow_eq {fₗ fᵣ : ℝ → ℝ}
    {uₗ uᵣ : ℝ} {W : ShadowWaveNet} (hc : W.IsStationary)
    (hu₀ : W.u₀ = effectiveLeftState fₗ uₗ) (hu₁ : W.u₁ = effectiveRightState fᵣ uᵣ)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (ht : 0 < t) (hx_ne : x ≠ -(ε * t)) :
    (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε (x, t) - W.eval ε (x, t) =
      if |x| < ε * t then 0
      else if x < 0 then
        backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (x / t) - effectiveLeftState fₗ uₗ
      else forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (x / t) - effectiveRightState fᵣ uᵣ) ∧
    (twoFlux fₗ fᵣ x (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε (x, t)) -
        twoFlux fₗ fᵣ x (W.eval ε (x, t)) =
      if |x| < ε * t then 0
      else if x < 0 then
        fₗ (backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (x / t)) - fₗ (effectiveLeftState fₗ uₗ)
      else
        fᵣ (forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (x / t)) -
          fᵣ (effectiveRightState fᵣ uᵣ)) := by
  have hc0 : W.c = 0 := ShadowWaveNet.isStationary_iff.mp hc
  rw [riemannCompositeNet_def, ShadowWaveNet.eval_def, hc0, shadowProfile_def, hu₀, hu₁]
  simp only [zero_sub, zero_add, zero_mul]
  have hεt : 0 < ε * t := mul_pos hε ht
  by_cases h1 : x < -(ε * t)
  · have hx0 : x < 0 := h1.trans (by linarith)
    have hn : ¬ (|x| < ε * t) := by rw [not_lt, abs_of_neg hx0]; linarith
    simp [h1, hn, hx0]
  · by_cases h2 : x < ε * t
    · have hlt : |x| < ε * t := abs_lt.mpr ⟨lt_of_le_of_ne (not_lt.mp h1) hx_ne.symm, h2⟩
      simp [h1, h2, hlt]
    · have hnot0 : ¬ (x < 0) := by linarith
      have hn : ¬ (|x| < ε * t) := by rw [not_lt]; exact (not_lt.mp h2).trans (le_abs_self x)
      simp [h1, h2, hn, hnot0, twoFlux_of_ge (not_lt.mp hnot0)]

private lemma abs_integral_band_tendsto_zero {G : ℝ × ℝ → ℝ} {R t₀ K : ℝ}
    (hR_pos : 0 < R) (hK_nn : 0 ≤ K) (hG_meas : Measurable G)
    (hG_bound : ∀ p, |G p| ≤ K)
    (hG_out : ∀ x t : ℝ, (R < |x| ∨ R < t ∨ t < t₀) → G (x, t) = 0) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
      if |x| < ε * t then G (x, t) else 0) (𝓝[>] 0) (𝓝 0) := by
  have hslice_int : ∀ ε t : ℝ, Integrable (fun x : ℝ ↦ if |x| < ε * t then G (x, t) else 0) :=
    fun ε t ↦ by
      refine ((integrableOn_const (s := Set.Icc (-R) R) (C := (1 : ℝ))
        (by simp [Real.volume_Icc])).integrable_indicator
        measurableSet_Icc |>.const_mul K).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((Measurable.ite (isOpen_lt (continuous_abs.comp continuous_fst)
          (continuous_const.mul continuous_snd)).measurableSet hG_meas measurable_const).comp
          (continuous_id.prodMk continuous_const).measurable).aestronglyMeasurable
      · by_cases hx : x ∈ Set.Icc (-R) R
        · rw [Real.norm_eq_abs, indicator_of_mem hx, mul_one]
          split_ifs <;> [exact hG_bound _; simpa using hK_nn]
        · have hgt : R < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hl | hr
            · rw [abs_of_neg (hl.trans_le (neg_nonpos.mpr hR_pos.le))]; linarith
            · exact hr.trans_le (le_abs_self x)
          rw [Real.norm_eq_abs, indicator_of_notMem hx, mul_zero]
          split_ifs <;> simp [hG_out x t (Or.inl hgt)]
  have hbox_int : IntegrableOn (fun _ : ℝ × ℝ ↦ K) (Set.Icc (-R) R ×ˢ Set.Icc t₀ R)
      (volume.prod volume) := by
    refine integrableOn_const ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hF_band : ∀ ε : ℝ, Integrable (fun q : ℝ × ℝ ↦
      if |q.1| < ε * q.2 ∧ 0 < q.2 then G q else 0) (volume.prod volume) := fun ε ↦ by
    refine (hbox_int.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)).mono' ?_
      (ae_of_all _ fun q ↦ ?_)
    · exact (Measurable.ite
        ((isOpen_lt (continuous_abs.comp continuous_fst)
          (continuous_const.mul continuous_snd)).measurableSet.inter
          (isOpen_lt continuous_const continuous_snd).measurableSet)
        hG_meas measurable_const).aestronglyMeasurable
    · by_cases hmem : q ∈ Set.Icc (-R) R ×ˢ Set.Icc t₀ R
      · rw [Real.norm_eq_abs, indicator_of_mem hmem]
        split_ifs <;> [exact hG_bound q; simpa using hK_nn]
      · have hgt : R < |q.1| ∨ R < q.2 ∨ q.2 < t₀ := by
          rw [mem_prod, mem_Icc, mem_Icc, not_and_or, not_and_or, not_and_or,
            not_le, not_le, not_le, not_le] at hmem
          rcases hmem with (h1 | h2) | (h3 | h4)
          · exact Or.inl (by rw [abs_of_neg (h1.trans_le (neg_nonpos.mpr hR_pos.le))]; linarith)
          · exact Or.inl (h2.trans_le (le_abs_self q.1))
          · exact Or.inr (Or.inr h3)
          · exact Or.inr (Or.inl h4)
        rw [Real.norm_eq_abs, indicator_of_notMem hmem]
        split_ifs <;> simp [hG_out q.1 q.2 hgt]
  have hbound : ∀ ε > (0 : ℝ),
      |∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, if |x| < ε * t then G (x, t) else 0| ≤
        2 * K * R ^ 2 * ε := fun ε hε ↦ by
    have hband_dom : IntegrableOn (fun t : ℝ ↦ (Set.Icc 0 R).indicator (fun _ ↦ 2 * K * R * ε) t)
        (Set.Ioi 0) :=
      ((integrableOn_const (s := Set.Icc 0 R) (by simp [Real.volume_Icc])).integrable_indicator
        measurableSet_Icc).integrableOn
    have h_outer : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, if |x| < ε * t then G (x, t) else 0)
        (Set.Ioi 0) :=
      (hF_band ε).integral_prod_right.integrableOn.congr_fun
        (fun t ht ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
          by_cases hlt : |x| < ε * t <;> simp [hlt, mem_Ioi.mp ht]))
        measurableSet_Ioi
    have h_slice_le : ∀ t ∈ Set.Ioi (0 : ℝ),
        |∫ x : ℝ, if |x| < ε * t then G (x, t) else 0| ≤
          (Set.Icc 0 R).indicator (fun _ ↦ 2 * K * R * ε) t := fun t ht ↦ by
      have ht_pos : 0 < t := mem_Ioi.mp ht
      by_cases htR : t ≤ R
      · rw [indicator_of_mem (Set.mem_Icc.mpr ⟨ht_pos.le, htR⟩)]
        have h_box : Integrable
            (fun x : ℝ ↦ (Set.Icc (-(ε * t)) (ε * t)).indicator (fun _ ↦ K) x) :=
          (integrableOn_const (s := Set.Icc (-(ε * t)) (ε * t))
            (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
        calc |∫ x : ℝ, if |x| < ε * t then G (x, t) else 0|
            ≤ ∫ x : ℝ, |if |x| < ε * t then G (x, t) else 0| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun x : ℝ ↦ if |x| < ε * t then G (x, t) else 0)
          _ ≤ ∫ x : ℝ, (Set.Icc (-(ε * t)) (ε * t)).indicator (fun _ ↦ K) x := by
              refine integral_mono (hslice_int ε t).abs h_box fun x ↦ ?_
              by_cases hlt : |x| < ε * t
              · rw [ite_eq_left hlt, indicator_of_mem (abs_le.mp hlt.le)]; exact hG_bound (x, t)
              · rw [ite_eq_right hlt, abs_zero]
                by_cases hmem : x ∈ Set.Icc (-(ε * t)) (ε * t)
                · rw [indicator_of_mem hmem]; exact hK_nn
                · rw [indicator_of_notMem hmem]
          _ = K * (2 * (ε * t)) := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                Measure.real_def, Real.volume_Icc, sub_neg_eq_add, two_mul,
                ENNReal.toReal_ofReal (by positivity), mul_comm]
          _ ≤ 2 * K * R * ε := by
              have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htR hε.le) zero_le_two) hK_nn
              linarith
      · push Not at htR
        rw [indicator_of_notMem (fun hm ↦ not_le_of_gt htR (Set.mem_Icc.mp hm).2)]
        have hz : ∀ x : ℝ, (if |x| < ε * t then G (x, t) else 0) = 0 := fun x ↦ by
          split_ifs <;> simp [hG_out x t (Or.inr (Or.inl htR))]
        simp [hz]
    calc |∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, if |x| < ε * t then G (x, t) else 0|
        ≤ ∫ t in Set.Ioi (0 : ℝ), |∫ x : ℝ, if |x| < ε * t then G (x, t) else 0| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun t : ℝ ↦ ∫ x : ℝ, if |x| < ε * t then G (x, t) else 0)
            (μ := volume.restrict (Set.Ioi 0))
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (Set.Icc 0 R).indicator (fun _ ↦ 2 * K * R * ε) t :=
          setIntegral_mono_on h_outer.abs hband_dom measurableSet_Ioi h_slice_le
      _ ≤ ∫ t : ℝ, (Set.Icc 0 R).indicator (fun _ ↦ 2 * K * R * ε) t :=
          setIntegral_le_integral
            ((integrableOn_const (s := Set.Icc 0 R)
              (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc)
            (ae_of_all _ fun t ↦ by
              by_cases ht : t ∈ Set.Icc 0 R <;>
                [rw [indicator_of_mem ht]; rw [indicator_of_notMem ht]] <;> positivity)
      _ = 2 * K * R ^ 2 * ε := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hR_pos.le]; ring
  have hlin : Tendsto (fun ε : ℝ ↦ 2 * K * R ^ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul
      (2 * K * R ^ 2)
  refine squeeze_zero_norm' ?_ hlin
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]; exact hbound ε hε

private lemma exists_support_box_upperHalfPlane (φ : TestFunction upperHalfPlane ℝ ⊤) :
    ∃ R t₀ : ℝ, 0 < R ∧ 0 < t₀ ∧
      ∀ x t : ℝ, (R < |x| ∨ R < t ∨ t < t₀) → φ (x, t) = 0 := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hout : ∀ x t : ℝ, (R < |x| ∨ R < t) → φ (x, t) = 0 := by
    intro x t hxt
    by_contra hne
    have hle := Metric.mem_closedBall.mp (hR₀ (subset_tsupport φ (Function.mem_support.mpr hne)))
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle
    have hle' : max |x| |t| ≤ R := hle.trans (le_max_left _ _)
    rcases hxt with hx | ht
    · exact not_lt_of_ge ((le_max_left _ _).trans hle') hx
    · exact not_lt_of_ge ((le_abs_self t).trans ((le_max_right _ _).trans hle')) ht
  by_cases hne_supp : (tsupport φ).Nonempty
  · obtain ⟨q, hq_mem, hq_min⟩ :=
      φ.hasCompactSupport.isCompact.exists_isMinOn hne_supp continuous_snd.continuousOn
    have hq_pos : 0 < q.2 := φ.tsupport_subset' hq_mem
    refine ⟨R, q.2, hR_pos, hq_pos, fun x t hxt ↦ ?_⟩
    rcases hxt with hx | ht | ht₀
    · exact hout x t (Or.inl hx)
    · exact hout x t (Or.inr ht)
    · refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      exact not_le_of_gt ht₀ (hq_min hm)
  · rw [Set.not_nonempty_iff_eq_empty] at hne_supp
    refine ⟨R, 1, hR_pos, zero_lt_one, fun x t _ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by simp [hne_supp])

private lemma sub_ofFun_upperHalfPlane_eq_iterated {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : LocallyIntegrableOn g₁ upperHalfPlane volume)
    (hg₂ : LocallyIntegrableOn g₂ upperHalfPlane volume)
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    (∫ p : ℝ × ℝ, φ p * g₁ p) - (∫ p : ℝ × ℝ, φ p * g₂ p) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (g₁ (x, t) - g₂ (x, t)) * φ (x, t) := by
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ φ p * g₁ p) volume := by
    simpa [smul_eq_mul] using φ.integrable_smul hg₁
  have hi2 : Integrable (fun p : ℝ × ℝ ↦ φ p * g₂ p) volume := by
    simpa [smul_eq_mul] using φ.integrable_smul hg₂
  rw [← integral_sub hi1 hi2]
  have heq : (fun p : ℝ × ℝ ↦ φ p * g₁ p - φ p * g₂ p) =
      fun p : ℝ × ℝ ↦ (g₁ p - g₂ p) * φ p := funext fun _ ↦ by ring
  rw [heq, Measure.volume_eq_prod]
  have hi12 : Integrable (fun p : ℝ × ℝ ↦ (g₁ p - g₂ p) * φ p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← heq]; exact hi1.sub hi2
  rw [integral_prod_symm _ hi12]
  symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ ?_)
  have hzero : ∀ x : ℝ, (g₁ (x, t) - g₂ (x, t)) * φ (x, t) = 0 := fun x ↦ by
    have hnot : (x, t) ∉ (upperHalfPlane : Set (ℝ × ℝ)) := by simpa [mem_upperHalfPlane] using ht
    simp [φ.zero_on_compl hnot]
  simp [hzero]

private lemma conservationResidual_riemannCompositeNet_eq_shadowWave {fₗ fᵣ : ℝ → ℝ}
    {uₗ uᵣ : ℝ} (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    {W : ShadowWaveNet} (hc : W.IsStationary) (hu₀ : W.u₀ = effectiveLeftState fₗ uₗ)
    (hu₁ : W.u₁ = effectiveRightState fᵣ uᵣ)
    (φ : TestFunction upperHalfPlane ℝ ⊤) :
    Tendsto (fun ε ↦ conservationResidual upperHalfPlane fₗ fᵣ
        (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) φ -
      conservationResidual upperHalfPlane fₗ fᵣ (W.eval ε) φ) (𝓝[>] 0) (𝓝 0) := by
  set u₀ := effectiveLeftState fₗ uₗ
  set u₁ := effectiveRightState fᵣ uᵣ
  set φ_t : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ (0, 1) φ
  set φ_x : TestFunction upperHalfPlane ℝ ⊤ := TestFunction.lineDerivCLM ℝ (1, 0) φ
  have h_rare_l := integral_backwardRarefaction_weak_eq_zero hl.contDiff hl.deriv_convexFluxMin
    hmono φ
  have h_rare_r := integral_forwardRarefaction_weak_eq_zero hr.contDiff hr.deriv_concaveFluxMax
    hanti φ
  obtain ⟨Rₜ, t₀ₜ, hRₜ_pos, ht₀ₜ_pos, hφt_out⟩ := exists_support_box_upperHalfPlane φ_t
  obtain ⟨Rₓ, t₀ₓ, _, ht₀ₓ_pos, hφx_out⟩ := exists_support_box_upperHalfPlane φ_x
  set Rm : ℝ := max Rₜ Rₓ
  set tm : ℝ := min t₀ₜ t₀ₓ
  have hRm_pos : 0 < Rm := hRₜ_pos.trans_le (le_max_left _ _)
  have hout : ∀ x t : ℝ, (Rm < |x| ∨ Rm < t ∨ t < tm) →
      φ_t (x, t) = 0 ∧ φ_x (x, t) = 0 := fun x t h ↦ by
    have h1 : Rₜ < |x| ∨ Rₜ < t ∨ t < t₀ₜ := h.elim (Or.inl ∘ (le_max_left Rₜ Rₓ).trans_lt)
      (fun ht ↦ ht.elim (Or.inr ∘ Or.inl ∘ (le_max_left Rₜ Rₓ).trans_lt)
        (Or.inr ∘ Or.inr ∘ fun hlt ↦ hlt.trans_le (min_le_left _ _)))
    have h2 : Rₓ < |x| ∨ Rₓ < t ∨ t < t₀ₓ := h.elim (Or.inl ∘ (le_max_right Rₜ Rₓ).trans_lt)
      (fun ht ↦ ht.elim (Or.inr ∘ Or.inl ∘ (le_max_right Rₜ Rₓ).trans_lt)
        (Or.inr ∘ Or.inr ∘ fun hlt ↦ hlt.trans_le (min_le_right _ _)))
    exact ⟨hφt_out x t h1, hφx_out x t h2⟩
  obtain ⟨Mt, hMt⟩ := φ_t.continuous.bounded_above_of_compact_support φ_t.hasCompactSupport
  obtain ⟨Mx, hMx⟩ := φ_x.continuous.bounded_above_of_compact_support φ_x.hasCompactSupport
  set Mφ : ℝ := max (max Mt 0) (max Mx 0)
  have hMφ_t : ∀ p, |φ_t p| ≤ Mφ := fun p ↦
    (by simpa [Real.norm_eq_abs] using hMt p : |φ_t p| ≤ Mt).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hMφ_x : ∀ p, |φ_x p| ≤ Mφ := fun p ↦
    (by simpa [Real.norm_eq_abs] using hMx p : |φ_x p| ≤ Mx).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  set B := max (max |uₗ| |convexFluxMin fₗ|) (max |uᵣ| |concaveFluxMax fᵣ|)
  have hu₀_B : |u₀| ≤ B := (abs_mem_Icc_bound ⟨min_le_max, le_rfl⟩).trans (le_max_left _ _)
  have hu₁_B : |u₁| ≤ B := (abs_mem_Icc_bound ⟨min_le_max, le_rfl⟩).trans (le_max_right _ _)
  obtain ⟨Mₗ, hMₗ⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
    (hl.contDiff.continuous.abs.continuousOn)
  obtain ⟨Mᵣ, hMᵣ⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
    (hr.contDiff.continuous.abs.continuousOn)
  set Mf : ℝ := max (max Mₗ 0) (max Mᵣ 0)
  have hMf_nn : 0 ≤ Mf := (le_max_right Mₗ 0).trans (le_max_left _ _)
  have hfl_B : ∀ y, |y| ≤ B → |fₗ y| ≤ Mf := fun y hy ↦
    (hMₗ (mem_image_of_mem _ (abs_le.mp hy))).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hfr_B : ∀ y, |y| ≤ B → |fᵣ y| ≤ Mf := fun y hy ↦
    (hMᵣ (mem_image_of_mem _ (abs_le.mp hy))).trans ((le_max_left _ _).trans (le_max_right _ _))
  set K : ℝ := (2 * B + 2 * Mf) * Mφ
  have hK_nn : 0 ≤ K := by
    have hB0 : 0 ≤ B := (abs_nonneg u₀).trans hu₀_B
    have hMφ0 : 0 ≤ Mφ := (le_max_right Mt 0).trans (le_max_left _ _)
    positivity
  let G_rare : ℝ × ℝ → ℝ := fun p ↦
    if p.1 < 0 then
      (backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2) - u₀) * φ_t p +
        (fₗ (backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)) - fₗ u₀) * φ_x p
    else
      (forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2) - u₁) * φ_t p +
        (fᵣ (forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2)) - fᵣ u₁) * φ_x p
  have hG_bound : ∀ p : ℝ × ℝ, |G_rare p| ≤ K := fun p ↦ by
    dsimp [G_rare]; split_ifs
    · have hb : |backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)| ≤ B :=
        (abs_backwardRarefaction_le hl.contDiff hl.deriv_convexFluxMin hmono
          (p.1 / p.2)).trans (le_max_left _ _)
      have ha1 := (abs_sub _ _).trans (add_le_add hb hu₀_B)
      have ha2 := (abs_sub _ _).trans (add_le_add (hfl_B _ hb) (hfl_B _ hu₀_B))
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      calc |backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2) - u₀| * |φ_t p| +
              |fₗ (backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2)) - fₗ u₀| * |φ_x p|
          ≤ (B + B) * Mφ + (Mf + Mf) * Mφ :=
            add_le_add (mul_le_mul ha1 (hMφ_t p) (abs_nonneg _)
                (by linarith [abs_nonneg u₀, hu₀_B]))
              (mul_le_mul ha2 (hMφ_x p) (abs_nonneg _) (by linarith [hMf_nn]))
        _ = K := by dsimp [K]; ring
    · have hf : |forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2)| ≤ B :=
        (abs_forwardRarefaction_le hr.contDiff hr.deriv_concaveFluxMax hanti
          (p.1 / p.2)).trans (le_max_right _ _)
      have ha1 := (abs_sub _ _).trans (add_le_add hf hu₁_B)
      have ha2 := (abs_sub _ _).trans (add_le_add (hfr_B _ hf) (hfr_B _ hu₁_B))
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      calc |forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2) - u₁| * |φ_t p| +
              |fᵣ (forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2)) - fᵣ u₁| * |φ_x p|
          ≤ (B + B) * Mφ + (Mf + Mf) * Mφ :=
            add_le_add (mul_le_mul ha1 (hMφ_t p) (abs_nonneg _)
                (by linarith [abs_nonneg u₁, hu₁_B]))
              (mul_le_mul ha2 (hMφ_x p) (abs_nonneg _) (by linarith [hMf_nn]))
        _ = K := by dsimp [K]; ring
  have hcb := continuous_backwardRarefaction hl.contDiff hl.deriv_convexFluxMin hmono
  have hcf := continuous_forwardRarefaction hr.contDiff hr.deriv_concaveFluxMax hanti
  have hG_meas : Measurable G_rare := by
    refine Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet ?_ ?_
    · exact ((measurable_backwardRarefaction_comp fₗ uₗ (convexFluxMin fₗ) hcb).sub_const u₀ |>.mul
        φ_t.continuous.measurable).add
        (((hl.contDiff.continuous.measurable.comp
          (measurable_backwardRarefaction_comp fₗ uₗ (convexFluxMin fₗ) hcb)).sub_const
          (fₗ u₀)).mul φ_x.continuous.measurable)
    · exact ((measurable_forwardRarefaction_comp fᵣ (concaveFluxMax fᵣ) uᵣ hcf).sub_const u₁ |>.mul
        φ_t.continuous.measurable).add
        (((hr.contDiff.continuous.measurable.comp
          (measurable_forwardRarefaction_comp fᵣ (concaveFluxMax fᵣ) uᵣ hcf)).sub_const
          (fᵣ u₁)).mul φ_x.continuous.measurable)
  have hG_out : ∀ x t : ℝ, (Rm < |x| ∨ Rm < t ∨ t < tm) → G_rare (x, t) = 0 := fun x t h ↦ by
    rcases hout x t h with ⟨hz1, hz2⟩; dsimp [G_rare]; split_ifs <;> simp [hz1, hz2]
  have hbox_int : IntegrableOn (fun _ : ℝ × ℝ ↦ K) (Set.Icc (-Rm) Rm ×ˢ Set.Icc tm Rm)
      (volume.prod volume) := by
    refine integrableOn_const ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hF_dom : ∀ {P : ℝ × ℝ → Prop} [DecidablePred P],
      MeasurableSet {q : ℝ × ℝ | P q} →
      Integrable (fun q : ℝ × ℝ ↦ if P q then G_rare q else 0) (volume.prod volume) := by
    intro P _ hP
    refine (hbox_int.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)).mono' ?_
      (ae_of_all _ fun q ↦ ?_)
    · exact (Measurable.ite hP hG_meas measurable_const).aestronglyMeasurable
    · by_cases hmem : q ∈ Set.Icc (-Rm) Rm ×ˢ Set.Icc tm Rm
      · rw [Real.norm_eq_abs, indicator_of_mem hmem]
        split_ifs <;> [exact hG_bound q; simpa using hK_nn]
      · have hout_q : Rm < |q.1| ∨ Rm < q.2 ∨ q.2 < tm := by
          rw [mem_prod, mem_Icc, mem_Icc, not_and_or, not_and_or, not_and_or,
            not_le, not_le, not_le, not_le] at hmem
          rcases hmem with (h1 | h2) | (h3 | h4)
          · exact Or.inl (by rw [abs_of_neg (h1.trans_le (neg_nonpos.mpr hRm_pos.le))]; linarith)
          · exact Or.inl (h2.trans_le (le_abs_self q.1))
          · exact Or.inr (Or.inr h3)
          · exact Or.inr (Or.inl h4)
        rw [Real.norm_eq_abs, indicator_of_notMem hmem]
        split_ifs <;> simp [hG_out q.1 q.2 hout_q]
  have hG_slice : ∀ t : ℝ, Integrable (fun x : ℝ ↦ G_rare (x, t)) := fun t ↦ by
    refine ((integrableOn_const (s := Set.Icc (-Rm) Rm) (C := (1 : ℝ))
      (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc |>.const_mul K).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hG_meas.comp (continuous_id.prodMk continuous_const).measurable).aestronglyMeasurable
    · by_cases hx : x ∈ Set.Icc (-Rm) Rm
      · rw [Real.norm_eq_abs, indicator_of_mem hx, mul_one]; exact hG_bound (x, t)
      · have hgt : Rm < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hl | hr
          · rw [abs_of_neg (hl.trans_le (neg_nonpos.mpr hRm_pos.le))]; linarith
          · exact hr.trans_le (le_abs_self x)
        rw [Real.norm_eq_abs, indicator_of_notMem hx, mul_zero]
        exact (abs_eq_zero.mpr (hG_out x t (Or.inl hgt))).le
  have hG_zero : ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, G_rare (x, t) = 0 := by
    have hsplit : ∀ t : ℝ, ∫ x : ℝ, G_rare (x, t) =
        (∫ x in Set.Iio (0 : ℝ), G_rare (x, t)) + ∫ x in Set.Ioi (0 : ℝ), G_rare (x, t) := by
      intro t
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_add ((hG_slice t).indicator measurableSet_Iio)
          ((hG_slice t).indicator measurableSet_Ioi)]
      refine integral_congr_ae ?_
      filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx0
      by_cases hx : x < 0
      · have hnot : ¬ (0 < x) := by linarith
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hnot]
      · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx) (Ne.symm hx0)
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hpos]
    have hF1 := hF_dom (P := fun q : ℝ × ℝ ↦ q.1 < 0 ∧ 0 < q.2)
      ((isOpen_lt continuous_fst continuous_const).measurableSet.inter
        (isOpen_lt continuous_const continuous_snd).measurableSet)
    have hF2 := hF_dom (P := fun q : ℝ × ℝ ↦ 0 < q.1 ∧ 0 < q.2)
      ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (isOpen_lt continuous_const continuous_snd).measurableSet)
    have ho1 : IntegrableOn (fun t : ℝ ↦ ∫ x in Set.Iio (0 : ℝ), G_rare (x, t)) (Set.Ioi 0) :=
      hF1.integral_prod_right.integrableOn.congr_fun (fun t ht ↦ by
        rw [← integral_indicator measurableSet_Iio]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          by_cases hx : x < 0 <;> simp [hx, mem_Ioi.mp ht])) measurableSet_Ioi
    have ho2 : IntegrableOn (fun t : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), G_rare (x, t)) (Set.Ioi 0) :=
      hF2.integral_prod_right.integrableOn.congr_fun (fun t ht ↦ by
        rw [← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          by_cases hx : 0 < x <;> simp [hx, mem_Ioi.mp ht])) measurableSet_Ioi
    have hI1 : ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Iio (0 : ℝ), G_rare (x, t) = 0 := by
      have heq1 : ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Iio (0 : ℝ), G_rare (x, t) =
          ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Iio (0 : ℝ),
            ((backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (x / t) -
                effectiveLeftState fₗ uₗ) * φ_t (x, t) +
              (fₗ (backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (x / t)) -
                fₗ (effectiveLeftState fₗ uₗ)) * φ_x (x, t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
          setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
        simp only [G_rare, u₀, ite_eq_left (mem_Iio.mp hx)]
      rw [heq1]; exact h_rare_l
    have hI2 : ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), G_rare (x, t) = 0 := by
      have heq2 : ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), G_rare (x, t) =
          ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ),
            ((forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (x / t) -
                effectiveRightState fᵣ uᵣ) * φ_t (x, t) +
              (fᵣ (forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (x / t)) -
                fᵣ (effectiveRightState fᵣ uᵣ)) * φ_x (x, t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        simp only [G_rare, u₁, ite_eq_right (not_lt.mpr (mem_Ioi.mp hx).le)]
      rw [heq2]; exact h_rare_r
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hsplit t, integral_add ho1 ho2,
      hI1, hI2, add_zero]
  have hF_all : Integrable (fun q : ℝ × ℝ ↦ if 0 < q.2 then G_rare q else 0)
      (volume.prod volume) :=
    hF_dom (P := fun q : ℝ × ℝ ↦ 0 < q.2) (isOpen_lt continuous_const continuous_snd).measurableSet
  have h_all_outer : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, G_rare (x, t)) (Set.Ioi 0) :=
    hF_all.integral_prod_right.integrableOn.congr_fun
      (fun t ht ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [ite_eq_left (mem_Ioi.mp ht)]))
      measurableSet_Ioi
  have h_band := abs_integral_band_tendsto_zero hRm_pos hK_nn hG_meas hG_bound hG_out
  refine h_band.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  dsimp only
  obtain ⟨hu_loc, hfu_loc⟩ :=
    locallyIntegrableOn_riemannCompositeNet_and_flux upperHalfPlane hl hr hmono hanti W ε
  have hw_loc := W.locallyIntegrableOn_eval upperHalfPlane ε
  have hfw_loc := W.locallyIntegrableOn_twoFlux_eval upperHalfPlane fₗ fᵣ ε
  rw [conservationResidual_apply hu_loc hfu_loc φ, conservationResidual_apply hw_loc hfw_loc φ]
  have hdiff_split : (-(∫ p : ℝ × ℝ, φ_t p * riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p) -
      ∫ p : ℝ × ℝ, φ_x p * twoFlux fₗ fᵣ p.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p)) -
      (-(∫ p : ℝ × ℝ, φ_t p * W.eval ε p) -
        ∫ p : ℝ × ℝ, φ_x p * twoFlux fₗ fᵣ p.1 (W.eval ε p)) =
      -((∫ p : ℝ × ℝ, φ_t p * riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p) -
          ∫ p : ℝ × ℝ, φ_t p * W.eval ε p) -
        ((∫ p : ℝ × ℝ, φ_x p * twoFlux fₗ fᵣ p.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p)) -
          ∫ p : ℝ × ℝ, φ_x p * twoFlux fₗ fᵣ p.1 (W.eval ε p)) := by ring
  rw [hdiff_split, sub_ofFun_upperHalfPlane_eq_iterated hu_loc hw_loc φ_t,
    sub_ofFun_upperHalfPlane_eq_iterated hfu_loc hfw_loc φ_x]
  have hF_band : Integrable
      (fun q : ℝ × ℝ ↦ if |q.1| < ε * q.2 ∧ 0 < q.2 then G_rare q else 0) (volume.prod volume) :=
    hF_dom (P := fun q : ℝ × ℝ ↦ |q.1| < ε * q.2 ∧ 0 < q.2)
      ((isOpen_lt (continuous_abs.comp continuous_fst)
        (continuous_const.mul continuous_snd)).measurableSet.inter
        (isOpen_lt continuous_const continuous_snd).measurableSet)
  have h_band_outer : IntegrableOn
      (fun t : ℝ ↦ ∫ x : ℝ, if |x| < ε * t then G_rare (x, t) else 0) (Set.Ioi 0) :=
    hF_band.integral_prod_right.integrableOn.congr_fun
      (fun t ht ↦ integral_congr_ae (ae_of_all _ fun x ↦ by
        by_cases hlt : |x| < ε * t <;> simp [hlt, mem_Ioi.mp ht]))
      measurableSet_Ioi
  have h_not_band_eq : ∀ {q : ℝ × ℝ}, 0 < q.2 → q.1 ≠ -(ε * q.2) →
      (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε q - W.eval ε q) * φ_t q +
        (twoFlux fₗ fᵣ q.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε q) -
          twoFlux fₗ fᵣ q.1 (W.eval ε q)) * φ_x q =
        if |q.1| < ε * q.2 then 0 else G_rare q := fun {q} hq hx_ne ↦ by
    obtain ⟨h1, h2⟩ := riemannCompositeNet_sub_shadow_eq hc hu₀ hu₁ hε hq hx_ne
    rw [h1, h2]; by_cases hb : |q.1| < ε * q.2
    · simp [hb]
    · by_cases hq0 : q.1 < 0 <;> simp [hb, G_rare, hq0, u₀, u₁]
  have hp1 : Integrable (fun p : ℝ × ℝ ↦
      (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p - W.eval ε p) * φ_t p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((φ_t.integrable_smul hu_loc).sub (φ_t.integrable_smul hw_loc)).congr
      (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
  have hp2 : Integrable (fun p : ℝ × ℝ ↦
      (twoFlux fₗ fᵣ p.1 (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p) -
        twoFlux fₗ fᵣ p.1 (W.eval ε p)) * φ_x p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((φ_x.integrable_smul hfu_loc).sub (φ_x.integrable_smul hfw_loc)).congr
      (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
  rw [sub_eq_add_neg, ← neg_add,
    ← integral_add hp1.integral_prod_right.integrableOn hp2.integral_prod_right.integrableOn]
  have hcongr_outer : (∫ t in Set.Ioi (0 : ℝ),
      ((∫ x : ℝ, (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε (x, t) - W.eval ε (x, t)) * φ_t (x, t)) +
        ∫ x : ℝ, (twoFlux fₗ fᵣ x (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε (x, t)) -
          twoFlux fₗ fᵣ x (W.eval ε (x, t))) * φ_x (x, t))) =
      ∫ t in Set.Ioi (0 : ℝ),
        ((∫ x : ℝ, G_rare (x, t)) - ∫ x : ℝ, if |x| < ε * t then G_rare (x, t) else 0) := by
    have hpt_not : ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
        (if |x| < ε * t then 0 else G_rare (x, t)) =
        ∫ t in Set.Ioi (0 : ℝ),
          ((∫ x : ℝ, G_rare (x, t)) - ∫ x : ℝ, if |x| < ε * t then G_rare (x, t) else 0) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hb_int : Integrable (fun x : ℝ ↦ if |x| < ε * t then G_rare (x, t) else 0) :=
        (hG_slice t).norm.mono'
          ((Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet
            (hG_meas.comp (continuous_id.prodMk continuous_const).measurable)
            measurable_const).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            split_ifs <;> [exact le_rfl; simp [abs_nonneg _]])
      rw [← integral_sub (hG_slice t) hb_int]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : |x| < ε * t <;> simp [hx])
    rw [← hpt_not]
    refine setIntegral_congr_ae (measurableSet_Ioi (α := ℝ)) ?_
    filter_upwards [hp1.prod_left_ae, hp2.prod_left_ae] with t ht1 ht2 ht_mem
    rw [← integral_add ht1 ht2]
    refine integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (-(ε * t))).ae_notMem volume] with x hx_ne
    exact h_not_band_eq (mem_Ioi.mp ht_mem) hx_ne
  rw [hcongr_outer, integral_sub h_all_outer h_band_outer, hG_zero]; ring

private lemma tendsto_riemannCompositeNet_sub_background_eq_delta {fₗ fᵣ : ℝ → ℝ}
    {uₗ uᵣ : ℝ} (hl : IsConvexTypeFlux fₗ) (hr : IsConcaveTypeFlux fᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    {W : ShadowWaveNet} (hc : W.IsStationary) (hu₀ : W.u₀ = effectiveLeftState fₗ uₗ)
    (hu₁ : W.u₁ = effectiveRightState fᵣ uᵣ)
    (hstr : W.HasDeltaLimit (fun t ↦ rhDeficit fₗ fᵣ (effectiveLeftState fₗ uₗ)
      (effectiveRightState fᵣ uᵣ) * t)) :
    TendstoDist
      (fun ε ↦ Distribution.ofFun upperHalfPlane (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) volume ⊤)
      (Distribution.ofFun upperHalfPlane (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ) volume ⊤ +
        rayDirac upperHalfPlane 0 (fun t ↦ rhDeficit fₗ fᵣ (effectiveLeftState fₗ uₗ)
          (effectiveRightState fᵣ uᵣ) * t)) := by
  set u₀ := effectiveLeftState fₗ uₗ
  set u₁ := effectiveRightState fᵣ uᵣ
  have hc0 : W.c = 0 := ShadowWaveNet.isStationary_iff.mp hc
  rw [ShadowWaveNet.hasDeltaLimit_def] at hstr
  have h_bg_loc := locallyIntegrableOn_riemannBackgroundProfile upperHalfPlane hl hr hmono hanti
  let bg0 : ℝ × ℝ → ℝ := fun p ↦ if p.1 < 0 then u₀ else u₁
  have h_bg0_loc : LocallyIntegrableOn bg0 upperHalfPlane volume :=
    locallyIntegrableOn_bdd (C := max |u₀| |u₁|)
      (Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
        measurable_const measurable_const)
      fun p ↦ by dsimp [bg0]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [tendstoDist_iff]; intro φ
  have hlim_W := (tendstoDist_iff.mp hstr) φ
  obtain ⟨R, t₀, hR_pos, _, hφ_out⟩ := exists_support_box_upperHalfPlane φ
  obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set M : ℝ := max Mφ 0
  have hφM : ∀ p, |φ p| ≤ M := fun p ↦
    (by simpa [Real.norm_eq_abs] using hMφ p : |φ p| ≤ Mφ).trans (le_max_left _ _)
  set B := max (max |uₗ| |convexFluxMin fₗ|) (max |uᵣ| |concaveFluxMax fᵣ|)
  have hu₀_B : |u₀| ≤ B := (abs_mem_Icc_bound (by simp [u₀, effectiveLeftState_def] :
    u₀ ∈ Set.Icc (min uₗ (convexFluxMin fₗ)) (max uₗ (convexFluxMin fₗ)))).trans
    (le_max_left _ _)
  have hu₁_B : |u₁| ≤ B := (abs_mem_Icc_bound (by simp [u₁, effectiveRightState_def] :
    u₁ ∈ Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (max uᵣ (concaveFluxMax fᵣ)))).trans
    (le_max_right _ _)
  have hbg_B : ∀ p : ℝ × ℝ, |riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p - bg0 p| ≤ 2 * B := fun p ↦ by
    have h1 := abs_riemannBackgroundProfile_le hl hr hmono hanti p
    have h2 : |bg0 p| ≤ B := by dsimp [bg0]; split_ifs <;> [exact hu₀_B; exact hu₁_B]
    exact (abs_sub _ _).trans (by linarith)
  set G_bg : ℝ × ℝ → ℝ := fun p ↦ (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p - bg0 p) * φ p
  have hcb := continuous_backwardRarefaction hl.contDiff hl.deriv_convexFluxMin hmono
  have hcf := continuous_forwardRarefaction hr.contDiff hr.deriv_concaveFluxMax hanti
  have hG_meas : Measurable G_bg :=
    ((Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
      (measurable_backwardRarefaction_comp fₗ uₗ (convexFluxMin fₗ) hcb)
      (measurable_forwardRarefaction_comp fᵣ (concaveFluxMax fᵣ) uᵣ hcf)).sub
      (Measurable.ite (isOpen_lt continuous_fst continuous_const).measurableSet
        measurable_const measurable_const)).mul φ.continuous.measurable
  have hK_nn : 0 ≤ 2 * B * M :=
    mul_nonneg (mul_nonneg zero_le_two ((abs_nonneg u₀).trans hu₀_B)) (le_max_right _ _)
  have hG_bound : ∀ p, |G_bg p| ≤ 2 * B * M := fun p ↦ by
    dsimp [G_bg]; rw [abs_mul]
    exact mul_le_mul (hbg_B p) (hφM p) (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg u₀).trans hu₀_B))
  have hG_out : ∀ x t : ℝ, (R < |x| ∨ R < t ∨ t < t₀) → G_bg (x, t) = 0 := fun x t h ↦ by
    dsimp [G_bg]; rw [hφ_out x t h, mul_zero]
  have h_band_lim : Tendsto (fun ε : ℝ ↦
      (Distribution.ofFun upperHalfPlane (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) volume ⊤ -
        Distribution.ofFun upperHalfPlane (W.eval ε) volume ⊤ -
        (Distribution.ofFun upperHalfPlane (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ) volume ⊤ -
          Distribution.ofFun upperHalfPlane bg0 volume ⊤)) φ) (𝓝[>] 0) (𝓝 0) := by
    have hband := (abs_integral_band_tendsto_zero hR_pos hK_nn hG_meas hG_bound hG_out).neg
    rw [neg_zero] at hband
    refine hband.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only
    obtain ⟨hu_loc, _⟩ :=
      locallyIntegrableOn_riemannCompositeNet_and_flux upperHalfPlane hl hr hmono hanti W ε
    have hw_loc := W.locallyIntegrableOn_eval upperHalfPlane ε
    simp only [sub_apply]
    rw [Distribution.ofFun_apply hu_loc, Distribution.ofFun_apply hw_loc,
      Distribution.ofFun_apply h_bg_loc, Distribution.ofFun_apply h_bg0_loc]
    simp_rw [smul_eq_mul]
    rw [sub_ofFun_upperHalfPlane_eq_iterated hu_loc hw_loc φ,
      sub_ofFun_upperHalfPlane_eq_iterated h_bg_loc h_bg0_loc φ]
    have hp_c : Integrable (fun p : ℝ × ℝ ↦
        (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε p - W.eval ε p) * φ p) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((φ.integrable_smul hu_loc).sub (φ.integrable_smul hw_loc)).congr
        (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
    have hp_b : Integrable (fun p : ℝ × ℝ ↦
        (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p - bg0 p) * φ p) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((φ.integrable_smul h_bg_loc).sub (φ.integrable_smul h_bg0_loc)).congr
        (ae_of_all _ fun p ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
    rw [← integral_sub hp_c.integral_prod_right.integrableOn hp_b.integral_prod_right.integrableOn,
      ← neg_neg (∫ t in Set.Ioi (0 : ℝ), _), ← integral_neg, neg_neg]
    refine setIntegral_congr_ae (measurableSet_Ioi (α := ℝ)) ?_
    filter_upwards [hp_c.prod_left_ae, hp_b.prod_left_ae] with (t : ℝ) htc htb ht_mem
    have ht_pos : 0 < t := mem_Ioi.mp ht_mem
    rw [← integral_sub htc htb, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton (-(ε * t))).ae_notMem volume] with x hx_ne
    have hpt : riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε (x, t) - W.eval ε (x, t) =
        if |x| < ε * t then 0 else riemannBackgroundProfile fₗ fᵣ uₗ uᵣ (x, t) - bg0 (x, t) := by
      have h1 := (riemannCompositeNet_sub_shadow_eq hc hu₀ hu₁ hε ht_pos hx_ne).1
      rw [h1, riemannBackgroundProfile_def]; dsimp [bg0]
      by_cases hlt : |x| < ε * t <;> by_cases hx0 : x < 0 <;> simp [hlt, hx0, u₀, u₁]
    dsimp [G_bg]
    rw [hpt]
    by_cases hlt : |x| < ε * t <;> simp [hlt]
  set B_d := Distribution.ofFun upperHalfPlane (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ) volume ⊤ φ
  set B0_d := Distribution.ofFun upperHalfPlane bg0 volume ⊤ φ
  have hcomb := ((h_band_lim.add hlim_W).add_const (B_d - B0_d)).congr fun ε ↦ by
    simp only [B_d, B0_d, sub_apply]; ring
  have hc_eq : Distribution.ofFun upperHalfPlane
      (fun p ↦ riemannInitial W.u₀ W.u₁ (p.1 - W.c * p.2)) volume ⊤ φ = B0_d := by
    have h1 := locallyIntegrableOn_riemannInitial_sub upperHalfPlane W.u₀ W.u₁ W.c
    dsimp [B0_d]
    rw [Distribution.ofFun_apply h1, Distribution.ofFun_apply h_bg0_loc]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp [bg0]
    simp only [riemannInitial_def, ConservationLaw.heavisideStep_def, hu₀, hu₁, hc0, zero_mul,
      sub_zero]
  convert hcomb using 2
  have h_goal : (Distribution.ofFun upperHalfPlane
        (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ) volume ⊤ +
      rayDirac upperHalfPlane 0 fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) φ =
    0 + (Distribution.ofFun upperHalfPlane
        (fun p ↦ riemannInitial W.u₀ W.u₁ (p.1 - W.c * p.2)) volume ⊤ +
      rayDirac upperHalfPlane W.c fun t ↦ rhDeficit fₗ fᵣ u₀ u₁ * t) φ + (B_d - B0_d) := by
    rw [hc0] at hc_eq
    simp only [add_apply, hc0, B_d, B0_d]
    linarith [hc_eq]
  exact h_goal

/-- General Riemann existence theorem for arbitrary $(u_l, u_r) \in \mathbb{R}^2$: when
$(f_l, f_r)$ is a uniformly separated convex/concave-type $C^1$ flux pair whose derivatives are
strictly monotone on $[\min(u_l, \theta_l), \theta_l]$ and strictly antitone on
$[\min(u_r, \theta_r), \theta_r]$ (governing the centered rarefaction fans) with subquadratic
minimum power-growth exponents ($\chi = 1$ with $\min(\nu_1, \nu_2) < 1$, or $\chi = -1$ with
$\min(\nu_1, \nu_2) < 2$), `riemannCompositeNet fₗ fᵣ uₗ uᵣ W` solves the two-flux conservation
law distributionally and converges to the sum of `riemannBackgroundProfile fₗ fᵣ uₗ uᵣ` and the
stationary delta measure $\kappa t \delta_0$ at $x = 0$ with exact strength
$\kappa = f_l(\max(u_l, \theta_l)) - f_r(\max(u_r, \theta_r))$. -/
theorem exists_riemann_shadow_rarefaction_solution {fₗ fᵣ : ℝ → ℝ}
    (hsep : IsUniformlySeparatedFluxPair fₗ fᵣ) {uₗ uᵣ : ℝ}
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    {χ ν₁ ν₂ : ℝ} (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ min ν₁ ν₂ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧
      W.u₀ = effectiveLeftState fₗ uₗ ∧
      W.u₁ = effectiveRightState fᵣ uᵣ ∧
      IsOvercompressive fₗ fᵣ W.u₀ W.u₁ ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W) ∧
      TendstoDist
        (fun ε ↦ Distribution.ofFun upperHalfPlane (riemannCompositeNet fₗ fᵣ uₗ uᵣ W ε) volume ⊤)
        (Distribution.ofFun upperHalfPlane (riemannBackgroundProfile fₗ fᵣ uₗ uᵣ) volume ⊤ +
          rayDirac upperHalfPlane 0
            (fun t ↦ rhDeficit fₗ fᵣ (effectiveLeftState fₗ uₗ)
              (effectiveRightState fᵣ uᵣ) * t)) ∧
      (W.IsDeltaShockWave
        (fun t ↦ rhDeficit fₗ fᵣ (effectiveLeftState fₗ uₗ) (effectiveRightState fᵣ uᵣ) * t) ∨
        W.IsSingularShockWave) := by
  set u₀ := effectiveLeftState fₗ uₗ
  set u₁ := effectiveRightState fᵣ uᵣ
  obtain ⟨W, hc, hu₀, hu₁, hsol, hdl, hclass⟩ := exists_stationary_shadowWave_full_classification
    hsep.1.contDiff.continuous hsep.2.1.contDiff.continuous (hsep.rhDeficit_pos u₀ u₁)
    hfₗ hfᵣ hexp
  have hover : IsOvercompressive fₗ fᵣ W.u₀ W.u₁ := by
    rw [hu₀, hu₁]
    exact isOvercompressive_effectiveStates hsep.1 hsep.2.1 uₗ uᵣ
  have hcomp_sol :
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W) := by
    refine isDistributionalNetSolution_iff.mpr fun φ ↦ ?_
    have hdiff := conservationResidual_riemannCompositeNet_eq_shadowWave
      hsep.1 hsep.2.1 hmono hanti hc hu₀ hu₁ φ
    have hw := (isDistributionalNetSolution_iff.mp hsol) φ
    simpa using (hdiff.add hw).congr (fun ε ↦ by ring)
  have hlim := tendsto_riemannCompositeNet_sub_background_eq_delta hsep.1 hsep.2.1 hmono hanti
    hc hu₀ hu₁ (by simpa [hu₀, hu₁] using hdl)
  exact ⟨W, hc, hu₀, hu₁, hover, hcomp_sol, hlim, hclass⟩

/-- Table 2 Subcase (i) ($\theta_l \le u_l$, $\theta_r \le u_r$): purely overcompressive Riemann
data with $(u_0, u_1) = (u_l, u_r)$ and no rarefaction fans (`riemannBackgroundProfile` reduces
to the step function $(u_l, u_r)$). -/
theorem riemann_table2_subcase_i {fₗ fᵣ : ℝ → ℝ}
    (hsep : IsUniformlySeparatedFluxPair fₗ fᵣ) {χ ν₁ ν₂ : ℝ}
    (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ min ν₁ ν₂ < 2))
    {uₗ uᵣ : ℝ} (hl : convexFluxMin fₗ ≤ uₗ) (hr : concaveFluxMax fᵣ ≤ uᵣ) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = uₗ ∧ W.u₁ = uᵣ ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W) ∧
      (∀ p : ℝ × ℝ, riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p = if p.1 < 0 then uₗ else uᵣ) ∧
      (W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ uₗ uᵣ * t) ∨ W.IsSingularShockWave) := by
  have hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)) :=
    fun a ha b hb hab ↦ by
      rw [min_eq_right hl] at ha hb; linarith [ha.1, ha.2, hb.1, hb.2]
  have hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)) :=
    fun a ha b hb hab ↦ by
      rw [min_eq_right hr] at ha hb; linarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨W, hc, hu₀, hu₁, _, hsol, _, hclass⟩ :=
    exists_riemann_shadow_rarefaction_solution hsep hmono hanti hfₗ hfᵣ hexp
  rw [effectiveLeftState_of_ge hl] at hu₀ hclass
  rw [effectiveRightState_of_ge hr] at hu₁ hclass
  refine ⟨W, hc, hu₀, hu₁, hsol, fun p ↦ ?_, hclass⟩
  rw [riemannBackgroundProfile_def, backwardRarefaction_of_ge hl, forwardRarefaction_of_ge hr]

/-- Table 2 Subcase (ii) ($\theta_l \le u_l$, $u_r < \theta_r$): stationary shadow wave
$SDW^0(u_l, \theta_r)$ joined on $\{x > 0\}$ to the centered forward rarefaction
$\overrightarrow{R}(\theta_r, u_r)$, with `riemannBackgroundProfile` constant $u_l$ on
$\{x < 0\}$ and $\overrightarrow{R}(\theta_r, u_r)$ on $\{x \ge 0\}$. -/
theorem riemann_table2_subcase_ii {fₗ fᵣ : ℝ → ℝ}
    (hsep : IsUniformlySeparatedFluxPair fₗ fᵣ) {uₗ uᵣ : ℝ}
    (hl : convexFluxMin fₗ ≤ uₗ) (hr : uᵣ < concaveFluxMax fᵣ)
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    {χ ν₁ ν₂ : ℝ} (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ min ν₁ ν₂ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = uₗ ∧ W.u₁ = concaveFluxMax fᵣ ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W) ∧
      (∀ p : ℝ × ℝ, riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p =
        if p.1 < 0 then uₗ else forwardRarefaction fᵣ (concaveFluxMax fᵣ) uᵣ (p.1 / p.2)) ∧
      (W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ uₗ (concaveFluxMax fᵣ) * t) ∨
        W.IsSingularShockWave) := by
  have hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)) :=
    fun a ha b hb hab ↦ by
      rw [min_eq_right hl] at ha hb; linarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨W, hc, hu₀, hu₁, _, hsol, _, hclass⟩ :=
    exists_riemann_shadow_rarefaction_solution hsep hmono hanti hfₗ hfᵣ hexp
  rw [effectiveLeftState_of_ge hl] at hu₀ hclass
  rw [effectiveRightState_of_lt hr] at hu₁ hclass
  refine ⟨W, hc, hu₀, hu₁, hsol, fun p ↦ ?_, hclass⟩
  rw [riemannBackgroundProfile_def, backwardRarefaction_of_ge hl]

/-- Table 2 Subcase (iii) ($u_l < \theta_l$, $\theta_r \le u_r$): centered backward rarefaction
$\overleftarrow{R}(u_l, \theta_l)$ on $\{x < 0\}$ joined to the stationary shadow wave
$SDW^0(\theta_l, u_r)$, with `riemannBackgroundProfile` equal to $\overleftarrow{R}(u_l,
\theta_l)$ on $\{x < 0\}$ and constant $u_r$ on $\{x \ge 0\}$. -/
theorem riemann_table2_subcase_iii {fₗ fᵣ : ℝ → ℝ}
    (hsep : IsUniformlySeparatedFluxPair fₗ fᵣ) {uₗ uᵣ : ℝ}
    (hl : uₗ < convexFluxMin fₗ) (hr : concaveFluxMax fᵣ ≤ uᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    {χ ν₁ ν₂ : ℝ} (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ min ν₁ ν₂ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = convexFluxMin fₗ ∧ W.u₁ = uᵣ ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W) ∧
      (∀ p : ℝ × ℝ, riemannBackgroundProfile fₗ fᵣ uₗ uᵣ p =
        if p.1 < 0 then backwardRarefaction fₗ uₗ (convexFluxMin fₗ) (p.1 / p.2) else uᵣ) ∧
      (W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ (convexFluxMin fₗ) uᵣ * t) ∨
        W.IsSingularShockWave) := by
  have hanti : StrictAntiOn (deriv fᵣ)
      (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)) := fun a ha b hb hab ↦ by
    rw [min_eq_right hr] at ha hb; linarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨W, hc, hu₀, hu₁, _, hsol, _, hclass⟩ :=
    exists_riemann_shadow_rarefaction_solution hsep hmono hanti hfₗ hfᵣ hexp
  rw [effectiveLeftState_of_lt hl] at hu₀ hclass
  rw [effectiveRightState_of_ge hr] at hu₁ hclass
  refine ⟨W, hc, hu₀, hu₁, hsol, fun p ↦ ?_, hclass⟩
  rw [riemannBackgroundProfile_def, forwardRarefaction_of_ge hr]

/-- Table 2 Subcase (iv) ($u_l < \theta_l$, $u_r < \theta_r$): double rarefaction--shadow wave
$\overleftarrow{R}(u_l, \theta_l) + SDW^0(\theta_l, \theta_r) + \overrightarrow{R}(\theta_r, u_r)$
with delta-shock strength $f_l(\theta_l) - f_r(\theta_r)$. -/
theorem riemann_table2_subcase_iv {fₗ fᵣ : ℝ → ℝ}
    (hsep : IsUniformlySeparatedFluxPair fₗ fᵣ) {uₗ uᵣ : ℝ}
    (hl : uₗ < convexFluxMin fₗ) (hr : uᵣ < concaveFluxMax fᵣ)
    (hmono : StrictMonoOn (deriv fₗ) (Set.Icc (min uₗ (convexFluxMin fₗ)) (convexFluxMin fₗ)))
    (hanti : StrictAntiOn (deriv fᵣ) (Set.Icc (min uᵣ (concaveFluxMax fᵣ)) (concaveFluxMax fᵣ)))
    {χ ν₁ ν₂ : ℝ} (hfₗ : HasPowerGrowthAtTop fₗ ν₁) (hfᵣ : HasSignedPowerGrowthAtTop fᵣ χ ν₂)
    (hexp : (χ = 1 ∧ min ν₁ ν₂ < 1) ∨ (χ = -1 ∧ min ν₁ ν₂ < 2)) :
    ∃ W : ShadowWaveNet, W.IsStationary ∧
      W.u₀ = convexFluxMin fₗ ∧ W.u₁ = concaveFluxMax fᵣ ∧
      IsDistributionalNetSolution upperHalfPlane fₗ fᵣ (riemannCompositeNet fₗ fᵣ uₗ uᵣ W) ∧
      (W.IsDeltaShockWave (fun t ↦ rhDeficit fₗ fᵣ (convexFluxMin fₗ) (concaveFluxMax fᵣ) * t) ∨
        W.IsSingularShockWave) := by
  obtain ⟨W, hc, hu₀, hu₁, _, hsol, _, hclass⟩ :=
    exists_riemann_shadow_rarefaction_solution hsep hmono hanti hfₗ hfᵣ hexp
  rw [effectiveLeftState_of_lt hl] at hu₀ hclass
  rw [effectiveRightState_of_lt hr] at hu₁ hclass
  exact ⟨W, hc, hu₀, hu₁, hsol, hclass⟩

/-- Joint intended-domain non-vacuity witness for the general Riemann problem: the smooth
uniformly separated convex/concave flux pair $f_l(u) = \sqrt{1 + u^2}$ and
$f_r(u) = -\sqrt{1 + u^2}$ satisfies every hypothesis of
`exists_riemann_shadow_rarefaction_solution` across all $(u_l, u_r) \in \mathbb{R}^2$
(realizing all four Table 2 subcases (i)--(iv)). -/
def riemannWitnessLeftFlux (u : ℝ) : ℝ := Real.sqrt (1 + u ^ 2)

/-- Right flux $f_r(u) = -\sqrt{1 + u^2}$ for the joint Riemann problem witness. -/
def riemannWitnessRightFlux (u : ℝ) : ℝ := -Real.sqrt (1 + u ^ 2)

private lemma contDiff_riemannWitnessLeftFlux : ContDiff ℝ 1 riemannWitnessLeftFlux :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ ↦ by positivity

private lemma hasDerivAt_riemannWitnessLeftFlux (u : ℝ) :
    HasDerivAt riemannWitnessLeftFlux (u / Real.sqrt (1 + u ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add (1 : ℝ)
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have hpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

private lemma strictMono_deriv_riemannWitnessLeftFlux :
    StrictMono (deriv riemannWitnessLeftFlux) := by
  have hd : ∀ u, deriv riemannWitnessLeftFlux u = u / Real.sqrt (1 + u ^ 2) := fun u ↦
    (hasDerivAt_riemannWitnessLeftFlux u).deriv
  have hdiff : ∀ u, HasDerivAt (deriv riemannWitnessLeftFlux)
      ((1 + u ^ 2)⁻¹ * (Real.sqrt (1 + u ^ 2))⁻¹) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2))
        ((1 * Real.sqrt (1 + u ^ 2) - u * ((2 * u) / (2 * Real.sqrt (1 + u ^ 2)))) /
          (Real.sqrt (1 + u ^ 2)) ^ 2) u := by
      refine (hasDerivAt_id u).div ?_ (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
        simpa using ((hasDerivAt_id u).pow 2).const_add (1 : ℝ)
      exact hsq.sqrt (by positivity)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hd x)).congr_deriv ?_
    have hpos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hpos.ne']; rw [hsq]; ring
  exact strictMono_of_deriv_pos fun u ↦ by
    rw [(hdiff u).deriv]; exact mul_pos (inv_pos.mpr (by positivity))
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

theorem riemannWitness_isUniformlySeparated :
    IsUniformlySeparatedFluxPair riemannWitnessLeftFlux riemannWitnessRightFlux := by
  have hcd_l := contDiff_riemannWitnessLeftFlux
  have hcd_r : ContDiff ℝ 1 riemannWitnessRightFlux := hcd_l.neg
  have hd_l : ∀ u, deriv riemannWitnessLeftFlux u = u / Real.sqrt (1 + u ^ 2) := fun u ↦
    (hasDerivAt_riemannWitnessLeftFlux u).deriv
  have hd_r : ∀ u, deriv riemannWitnessRightFlux u = -(u / Real.sqrt (1 + u ^ 2)) := fun u ↦
    ((hasDerivAt_riemannWitnessLeftFlux u).neg).deriv
  have hconv : IsConvexTypeFlux riemannWitnessLeftFlux :=
    isConvexTypeFlux_of_deriv_sign hcd_l 0
      (fun u hu ↦ by rw [hd_l]; exact div_neg_of_neg_of_pos hu (Real.sqrt_pos.mpr (by positivity)))
      (fun u hu ↦ by rw [hd_l]; exact div_pos hu (Real.sqrt_pos.mpr (by positivity)))
  have hconc : IsConcaveTypeFlux riemannWitnessRightFlux :=
    isConcaveTypeFlux_of_deriv_sign hcd_r 0
      (fun u hu ↦ by
        rw [hd_r, neg_pos]; exact div_neg_of_neg_of_pos hu (Real.sqrt_pos.mpr (by positivity)))
      (fun u hu ↦ by
        rw [hd_r, neg_lt_zero]; exact div_pos hu (Real.sqrt_pos.mpr (by positivity)))
  have hmin : convexFluxMin riemannWitnessLeftFlux = 0 :=
    convexFluxMin_eq_of_deriv_sign hcd_l 0
      (fun u hu ↦ by rw [hd_l]; exact div_neg_of_neg_of_pos hu (Real.sqrt_pos.mpr (by positivity)))
      (fun u hu ↦ by rw [hd_l]; exact div_pos hu (Real.sqrt_pos.mpr (by positivity)))
  have hmax : concaveFluxMax riemannWitnessRightFlux = 0 :=
    concaveFluxMax_eq_of_deriv_sign hcd_r 0
      (fun u hu ↦ by
        rw [hd_r, neg_pos]; exact div_neg_of_neg_of_pos hu (Real.sqrt_pos.mpr (by positivity)))
      (fun u hu ↦ by
        rw [hd_r, neg_lt_zero]; exact div_pos hu (Real.sqrt_pos.mpr (by positivity)))
  refine isUniformlySeparatedFluxPair_iff.mpr ⟨hconv, hconc, ?_⟩
  rw [hmin, hmax]
  norm_num [riemannWitnessLeftFlux, riemannWitnessRightFlux]

theorem riemannWitness_hasGrowth :
    HasPowerGrowthAtTop riemannWitnessLeftFlux 1 ∧
      HasSignedPowerGrowthAtTop riemannWitnessRightFlux (-1) 1 := by
  have hl : Tendsto (fun u : ℝ ↦ riemannWitnessLeftFlux u / Real.rpow u 1) atTop (𝓝 1) := by
    have hsq : Tendsto (fun u : ℝ ↦ Real.sqrt (1 / u ^ 2 + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun u : ℝ ↦ 1 / u ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add_const 1
      simpa using h0.sqrt
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    have hr1 : u.rpow 1 = u := Real.rpow_one u
    rw [hr1, riemannWitnessLeftFlux, eq_div_iff hu.ne']
    calc Real.sqrt (1 / u ^ 2 + 1) * u
        = Real.sqrt (1 / u ^ 2 + 1) * Real.sqrt (u ^ 2) := by rw [Real.sqrt_sq hu.le]
      _ = Real.sqrt ((1 / u ^ 2 + 1) * u ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (1 + u ^ 2) := by congr 1; field_simp [hu.ne']
  refine ⟨hasPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, hl⟩,
    hasSignedPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, ?_⟩⟩
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
  rw [riemannWitnessRightFlux, neg_one_mul, neg_div_neg_eq]; rfl

/-- Every pair $(u_l, u_r) \in \mathbb{R}^2$ (including all four Table 2 subcases
$(1, 1)$, $(1, -1)$, $(-1, 1)$, $(-1, -1)$) is realized by a genuine non-degenerate
`riemannCompositeNet` solution for `(riemannWitnessLeftFlux, riemannWitnessRightFlux)`. -/
theorem riemannWitness_satisfies_all_subcases (uₗ uᵣ : ℝ) :
    convexFluxMin riemannWitnessLeftFlux = 0 ∧
    concaveFluxMax riemannWitnessRightFlux = 0 ∧
    ∃ W : ShadowWaveNet, W.IsStationary ∧
      W.u₀ = max uₗ 0 ∧ W.u₁ = max uᵣ 0 ∧
      IsOvercompressive riemannWitnessLeftFlux riemannWitnessRightFlux W.u₀ W.u₁ ∧
      IsDistributionalNetSolution upperHalfPlane
        riemannWitnessLeftFlux riemannWitnessRightFlux
        (riemannCompositeNet riemannWitnessLeftFlux riemannWitnessRightFlux uₗ uᵣ W) ∧
      W.IsDeltaShockWave
        (fun t ↦ rhDeficit riemannWitnessLeftFlux riemannWitnessRightFlux
          (max uₗ 0) (max uᵣ 0) * t) := by
  have hsep := riemannWitness_isUniformlySeparated
  have hd_l : ∀ u, deriv riemannWitnessLeftFlux u = u / Real.sqrt (1 + u ^ 2) := fun u ↦
    (hasDerivAt_riemannWitnessLeftFlux u).deriv
  have hmin : convexFluxMin riemannWitnessLeftFlux = 0 :=
    convexFluxMin_eq_of_deriv_sign contDiff_riemannWitnessLeftFlux 0
      (fun u hu ↦ by rw [hd_l]; exact div_neg_of_neg_of_pos hu (Real.sqrt_pos.mpr (by positivity)))
      (fun u hu ↦ by rw [hd_l]; exact div_pos hu (Real.sqrt_pos.mpr (by positivity)))
  have hd_r : ∀ u, deriv riemannWitnessRightFlux u = -(u / Real.sqrt (1 + u ^ 2)) := fun u ↦
    ((hasDerivAt_riemannWitnessLeftFlux u).neg).deriv
  have hmax : concaveFluxMax riemannWitnessRightFlux = 0 :=
    concaveFluxMax_eq_of_deriv_sign contDiff_riemannWitnessLeftFlux.neg 0
      (fun u hu ↦ by
        change 0 < deriv riemannWitnessRightFlux u
        rw [hd_r, neg_pos]; exact div_neg_of_neg_of_pos hu (Real.sqrt_pos.mpr (by positivity)))
      (fun u hu ↦ by
        change deriv riemannWitnessRightFlux u < 0
        rw [hd_r, neg_lt_zero]; exact div_pos hu (Real.sqrt_pos.mpr (by positivity)))
  have hmono : StrictMonoOn (deriv riemannWitnessLeftFlux)
      (Set.Icc (min uₗ (convexFluxMin riemannWitnessLeftFlux))
        (convexFluxMin riemannWitnessLeftFlux)) :=
    strictMono_deriv_riemannWitnessLeftFlux.strictMonoOn _
  have hanti : StrictAntiOn (deriv riemannWitnessRightFlux)
      (Set.Icc (min uᵣ (concaveFluxMax riemannWitnessRightFlux))
        (concaveFluxMax riemannWitnessRightFlux)) := by
    have heq : riemannWitnessRightFlux = -riemannWitnessLeftFlux := by rfl
    rw [heq]
    exact fun a _ b _ hab ↦ by
      change deriv (-riemannWitnessLeftFlux) b < deriv (-riemannWitnessLeftFlux) a
      rw [deriv.neg, deriv.neg]
      exact neg_lt_neg_iff.mpr (strictMono_deriv_riemannWitnessLeftFlux hab)
  obtain ⟨hl_g, hr_g⟩ := riemannWitness_hasGrowth
  obtain ⟨c₁, hc₁, hf₁⟩ := hasPowerGrowthAtTop_iff.mp hl_g
  obtain ⟨c₂, hc₂, hf₂⟩ := hasSignedPowerGrowthAtTop_iff.mp hr_g
  set u₀ := effectiveLeftState riemannWitnessLeftFlux uₗ
  set u₁ := effectiveRightState riemannWitnessRightFlux uᵣ
  obtain ⟨W, hc, hu₀, hu₁, _, _, hsol, hdelta, _, _⟩ :=
    exists_deltaShockWave_of_eq_exponent_lt_two hsep.1.contDiff.continuous
      hsep.2.1.contDiff.continuous (hsep.rhDeficit_pos u₀ u₁) hc₁ hc₂ hf₁ hf₂ zero_lt_one
      one_lt_two
  have hover : IsOvercompressive riemannWitnessLeftFlux riemannWitnessRightFlux W.u₀ W.u₁ := by
    rw [hu₀, hu₁]
    exact isOvercompressive_effectiveStates hsep.1 hsep.2.1 uₗ uᵣ
  have hcomp_sol : IsDistributionalNetSolution upperHalfPlane
      riemannWitnessLeftFlux riemannWitnessRightFlux
      (riemannCompositeNet riemannWitnessLeftFlux riemannWitnessRightFlux uₗ uᵣ W) := by
    refine isDistributionalNetSolution_iff.mpr fun φ ↦ ?_
    have hdiff := conservationResidual_riemannCompositeNet_eq_shadowWave
      hsep.1 hsep.2.1 hmono hanti hc hu₀ hu₁ φ
    have hw := (isDistributionalNetSolution_iff.mp hsol) φ
    simpa using (hdiff.add hw).congr (fun ε ↦ by ring)
  simp only [u₀, u₁, effectiveLeftState_def, effectiveRightState_def, hmin, hmax] at hu₀ hu₁ hdelta
  exact ⟨hmin, hmax, W, hc, hu₀, hu₁, hover, hcomp_sol, hdelta⟩
end Papers.arxiv_2105_14297

end
