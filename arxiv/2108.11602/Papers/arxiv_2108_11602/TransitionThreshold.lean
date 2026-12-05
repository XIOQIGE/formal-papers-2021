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

public import Papers.arxiv_2108_11602.LinearEstimates
public import Papers.arxiv_2108_11602.NonlinearBridge

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Enhanced Dissipation and Transition Threshold

Classical-to-Duhamel bridge, mild-energy solution and shear Reynolds-stress energy predicates,
nonlinear bootstrap functionals `functionalA` and `functionalB`, shifted bootstrap estimates,
sharp repairs of Theorem 4.1 and Theorem 1.2 (both under a uniform shear-$L^\infty$ bound and
under initial-data-only velocity-plus-vorticity smallness via an Intermediate Value Theorem
bootstrap), and explicit nontrivial global solution witnesses under standard Lean axioms
(`arXiv:2108.11602`).

## Main declarations

- Classical-to-Duhamel bridge:
  `eq_duhamelMild_of_mode_hasDerivWithinAt`
- Solution predicates and bootstrap functionals:
  `IsPoiseuilleMildEnergySolution`, `isPoiseuilleMildEnergySolution_iff`,
  `SatisfiesShearReynoldsEnergy`, `satisfiesShearReynoldsEnergy_iff`,
  `IsPoiseuilleMildEnergySolution.shifted_duhamel`,
  `IsPoiseuilleMildEnergySolution.norm_le_init`,
  `IsPoiseuilleMildEnergySolution.eLpNorm_u_s_top_ne_top`,
  `IsPoiseuilleMildEnergySolution.eLpNorm_u_s_top_sq_le`,
  `functionalB`, `functionalB_def`, `functionalA`, `functionalA_def`, `functionalA_zero`,
  `functionalB_nonneg`, `functionalA_mono`, `continuousOn_functionalA`
- Universal constants and shifted bootstrap estimates:
  `transitionEps0`, `transitionEps0_def`, `transitionEps0_pos`, `transitionEps0_lt_one`,
  `transitionConstC1`, `transitionConstC1_def`, `transitionConstC1_pos`,
  `transitionConstc1`, `transitionConstc1_def`, `transitionConstc1_pos`,
  `transitionThreshold`, `transitionThreshold_def`, `transitionThreshold_pos`,
  `transitionThreshold_le`,
  `functionalB_le_stima_A`, `integral_nonlinearForcing_shifted_le`, `functionalB_le`,
  `integral_nonlinearForcing_shifted_le_third`, `norm_projNonzeroL2_shifted_le`,
  `norm_projNonzeroL2_step_half`, `norm_projNonzeroL2_step_bound`
- A priori bootstrap and enhanced dissipation estimates and non-vacuity witnesses:
  `norm_projNonzeroL2_le_exp_of_uniform_shear`, `uniform_shear_of_reynolds_stress`,
  `apriori_enhancedDissipation_of_reynolds_stress`,
  `isPoiseuilleMildEnergySolution_shearHeat`, `satisfiesShearReynoldsEnergy_shearHeat`,
  `exists_nontrivial_transitionThreshold_solution`

## Source correspondence

- Duhamel representation `(478)`, `(525)`, `(602)`:
  `eq_duhamelMild_of_mode_hasDerivWithinAt`, `IsPoiseuilleMildEnergySolution.shifted_duhamel`
- Bootstrap functionals `\eqref{def A(t)}` `(537)` and `(619)`: `functionalA`, `functionalB`
- Bootstrap inequalities `(541)`, `(548)`–`(564)`, `(571)`/`(623)`, `(575)`, `(627)`,
  `\eqref{est1}` `(588)`, `\eqref{est2}` `(592)`:
  `functionalB_le_stima_A`, `integral_nonlinearForcing_shifted_le`, `functionalB_le`,
  `integral_nonlinearForcing_shifted_le_third`, `norm_projNonzeroL2_shifted_le`,
  `norm_projNonzeroL2_step_half`, `norm_projNonzeroL2_step_bound`
- A priori bootstrap core for Theorem 4.1 `\label{transition thm}` (ll. 515–630) and Theorem 1.2
  (ll. 142–144): `uniform_shear_of_reynolds_stress`,
  `apriori_enhancedDissipation_of_reynolds_stress` (promoted to full global-in-time existence +
  decay theorems `theorem_4_1` / `theorem_1_2` in `NonlinearExistence.lean` and classical
  theorems `theorem_4_1_classical` / `theorem_1_2_classical` in `ClassicalMildBridge.lean`)

## Source notes

- On the unbounded periodic strip $\mathbb{T} \times \mathbb{R}$, the shear Poincaré inequality
  $\|u_s\|_{L^2} \le C \|\omega_s\|_{L^2}$ used in `(610)` fails (see `ErrataCounterexamples.lean`).
  Here we prove the a priori Reynolds-stress IVT bootstrap `uniform_shear_of_reynolds_stress` and
  `apriori_enhancedDissipation_of_reynolds_stress` under initial-data control
  $\|u_s(0)\|_{L^2} + \|\omega(0)\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$;
  downstream modules derive `SatisfiesShearReynoldsEnergy` and construct global-in-time solutions
  from initial data alone.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-! ### 1. Classical-to-Duhamel Bridge -/

private lemma linearPMap_congr_apply {A B : ModeL2 →ₗ.[ℝ] ModeL2} (hAB : A = B) {x : ModeL2}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma continuous_poiseuilleSemigroup_uncurry (ν : ℝ) (hν : 0 < ν) :
    Continuous (fun p : ℝ × StripL2 ↦
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator p.1 p.2) := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  rw [Metric.continuous_iff]
  intro ⟨τ₀, x₀⟩ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuous_iff.mp (S.continuous_realOperator_apply x₀) τ₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun ⟨τ, x⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 := hδ₁ τ (lt_of_lt_of_le hdist.1 (min_le_left _ _))
  have h2 : ‖S.realOperator τ x - S.realOperator τ x₀‖ ≤ ‖x - x₀‖ := by
    rw [← map_sub]; exact norm_poiseuilleSemigroup_le ν hν τ (x - x₀)
  have h3 : ‖x - x₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hdist.2 (min_le_right _ _)
  rw [dist_eq_norm] at h1 ⊢
  calc ‖S.realOperator τ x - S.realOperator τ₀ x₀‖
      ≤ ‖S.realOperator τ x - S.realOperator τ x₀‖ +
          ‖S.realOperator τ x₀ - S.realOperator τ₀ x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h2 h3) h1
    _ = ε := add_halves ε

/-- Modewise classical-to-Duhamel bridge on `StripL2`: any orbit whose horizontal Fourier modes
stay in the mode Poiseuille operator domain and solve the inhomogeneous linear mode ODE with
locally continuous forcing equals the mild Duhamel formula `duhamelMild`. -/
theorem eq_duhamelMild_of_mode_hasDerivWithinAt (ν : ℝ) (hν : 0 < ν) {ω f : ℝ → StripL2}
    (hdom : ∀ j : ℤ, ∀ t : ℝ, 0 ≤ t → stripModeCLM j (ω t) ∈ modePoiseuilleDomainSubmodule j)
    (hderiv : ∀ j : ℤ, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ ↦ stripModeCLM j (ω s))
        (modePoiseuilleApply ν j (stripModeCLM j (ω t)) + stripModeCLM j (f t)) (Set.Ici 0) t)
    (hf : ∀ T : ℝ, 0 ≤ T → ContinuousOn f (Set.Icc 0 T))
    {t : ℝ} (ht : 0 ≤ t) :
    ω t = duhamelMild ν hν (ω 0) f t := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  have hS_cont : ContinuousOn (fun u : ℝ ↦ S.realOperator (t - u) (f u)) (Set.Icc 0 t) :=
    (continuous_poiseuilleSemigroup_uncurry ν hν).comp_continuousOn
      ((continuous_sub_left t).continuousOn.prodMk (hf t ht))
  have hS_int : IntegrableOn (fun u : ℝ ↦ S.realOperator (t - u) (f u)) (Set.Ioc 0 t) volume :=
    hS_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine stripL2_ext_modes fun j ↦ ?_
  let Sj := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  let w : ℝ → ModeL2 := fun s ↦ stripModeCLM j (ω s)
  let fj : ℝ → ModeL2 := fun s ↦ stripModeCLM j (f s)
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    (DifferentiableOn.continuousOn fun s hs ↦ (hderiv j s hs).differentiableWithinAt).mono
      Set.Icc_subset_Ici_self
  have hfj_cont : ContinuousOn fj (Set.Icc 0 t) :=
    (stripModeCLM j).continuous.comp_continuousOn (hf t ht)
  have hg_cont : ContinuousOn (fun u : ℝ ↦ Sj.realOperator (t - u) (w u)) (Set.Icc 0 t) := by
    intro u hu
    exact Sj.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds) (hw_cont u hu)
  have hh_cont : ContinuousOn (fun u : ℝ ↦ Sj.realOperator (t - u) (fj u)) (Set.Icc 0 t) := by
    intro u hu
    exact Sj.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds) (hfj_cont u hu)
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun v : ℝ ↦ Sj.realOperator (t - v) (w v))
        (Sj.realOperator (t - u) (fj u)) u := by
    intro u hu
    have hrpos : 0 < t - u := sub_pos.mpr hu.2
    have hwu : w u ∈ Sj.domain := by
      rw [modePoiseuilleSemigroup_domain]; exact hdom j u hu.1.le
    have hgen_eq : Sj.generator ⟨w u, by rwa [Sj.generator_domain]⟩ =
        modePoiseuilleApply ν j (w u) := by
      have hdom' : w u ∈ (modePoiseuillePMap ν j).domain := by
        rw [modePoiseuillePMap_domain]; exact hdom j u hu.1.le
      have h := linearPMap_congr_apply (modePoiseuilleSemigroup_generator ν hν j)
        (by rw [Sj.generator_domain]; exact hwu) hdom'
      rw [h, modePoiseuillePMap_apply]
    have hback : HasDerivAt (fun v : ℝ ↦ Sj.realOperator (t - v) (w u))
        (-(Sj.realOperator (t - u) (modePoiseuilleApply ν j (w u)))) u := by
      have hpsi := Sj.realOperator_hasDerivWithinAt_Ici ⟨w u, hwu⟩ hrpos.le
      rw [Sj.realOperator_generator_map ⟨w u, hwu⟩] at hpsi
      change HasDerivWithinAt (fun v : ℝ ↦ Sj.realOperator v (w u))
        (Sj.realOperator (t - u) (Sj.generator ⟨w u, by rwa [Sj.generator_domain]⟩))
        (Set.Ici 0) (t - u) at hpsi
      rw [hgen_eq] at hpsi
      exact (hpsi.hasDerivAt (Ici_mem_nhds hrpos)).comp_const_sub t u
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_w : Tendsto (slope w u) (𝓝[≠] u)
        (𝓝 (modePoiseuilleApply ν j (w u) + fj u)) :=
      hasDerivAt_iff_tendsto_slope.mp ((hderiv j u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1))
    have htime : Tendsto (fun v : ℝ ↦ t - v) (𝓝[≠] u) (𝓝 (t - u)) :=
      ((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun v : ℝ ↦ Sj.realOperator (t - v) (slope w u v))
        (𝓝[≠] u) (𝓝 (Sj.realOperator (t - u) (modePoiseuilleApply ν j (w u) + fj u))) :=
      Sj.tendsto_realOperator_apply htime hslope_w
    have hterm2 : Tendsto (slope (fun v : ℝ ↦ Sj.realOperator (t - v) (w u)) u)
        (𝓝[≠] u) (𝓝 (-(Sj.realOperator (t - u) (modePoiseuilleApply ν j (w u))))) :=
      hasDerivAt_iff_tendsto_slope.mp hback
    have hlim : Sj.realOperator (t - u) (modePoiseuilleApply ν j (w u) + fj u) +
        -(Sj.realOperator (t - u) (modePoiseuilleApply ν j (w u))) =
        Sj.realOperator (t - u) (fj u) := by
      rw [map_add, add_neg_cancel_comm]
    have hsum : Tendsto
        (fun v : ℝ ↦ Sj.realOperator (t - v) (slope w u v) +
          slope (fun v : ℝ ↦ Sj.realOperator (t - v) (w u)) u v)
        (𝓝[≠] u) (𝓝 (Sj.realOperator (t - u) (fj u))) := by
      simpa only [hlim] using hterm1.add hterm2
    refine hsum.congr fun v ↦ ?_
    simp only [slope_def_module, map_smul, map_sub]
    rw [← smul_add, sub_add_sub_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (hh_cont.intervalIntegrable_of_Icc ht)
  simp only [sub_self, sub_zero, Sj.realOperator_zero_apply] at hftc
  rw [duhamelMild_def, map_add, stripModeCLM_poiseuilleSemigroup,
    ← (stripModeCLM j).integral_comp_comm hS_int]
  have hint_eq : ∫ u in Set.Ioc 0 t, stripModeCLM j (S.realOperator (t - u) (f u)) =
      ∫ u in (0 : ℝ)..t, Sj.realOperator (t - u) (fj u) := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
      stripModeCLM_poiseuilleSemigroup ν hν (t - u) j (f u)
  rw [hint_eq, hftc, add_sub_cancel]

/-! ### 2. Mild-Energy Solution Predicate and Bootstrap Functionals -/

/-- Mild-energy solution predicate for the nonlinear Poiseuille perturbation problem on `StripL2`,
coupling the shear velocity relation $\partial_y u_s = -\mathbb{P}_0 \omega$, local integrability
and Duhamel representation of the non-shear vorticity, and the enstrophy dissipation inequality. -/
def IsPoiseuilleMildEnergySolution (ν : ℝ) (hν : 0 < ν) (ω u_s : ℝ → StripL2) : Prop :=
  (∀ t : ℝ, 0 ≤ t → projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧
    stripPartialY (u_s t) = -projZeroL2 (ω t)) ∧
  (∀ T : ℝ, 0 ≤ T → IntegrableOn (fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ))
    (Set.Ioc 0 T) volume) ∧
  (∀ t : ℝ, 0 ≤ t → projNonzeroL2 (ω t) =
    duhamelMild ν hν (projNonzeroL2 (ω 0)) (fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ)) t) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t →
    IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc s t) volume ∧
    ‖ω t‖ ^ 2 + (ν / 2) * ∫ τ in s..t, stripGradNormSq (ω τ) ≤ ‖ω s‖ ^ 2)

/-- Characterization of `IsPoiseuilleMildEnergySolution`. -/
@[simp, grind =] lemma isPoiseuilleMildEnergySolution_iff (ν : ℝ) (hν : 0 < ν)
    (ω u_s : ℝ → StripL2) :
    IsPoiseuilleMildEnergySolution ν hν ω u_s ↔
      (∀ t : ℝ, 0 ≤ t → projNonzeroL2 (u_s t) = 0 ∧ MemStripH1 (u_s t) ∧
        stripPartialY (u_s t) = -projZeroL2 (ω t)) ∧
      (∀ T : ℝ, 0 ≤ T → IntegrableOn (fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ))
        (Set.Ioc 0 T) volume) ∧
      (∀ t : ℝ, 0 ≤ t → projNonzeroL2 (ω t) =
        duhamelMild ν hν (projNonzeroL2 (ω 0)) (fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ)) t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        IntegrableOn (fun τ ↦ stripGradNormSq (ω τ)) (Set.Ioc s t) volume ∧
        ‖ω t‖ ^ 2 + (ν / 2) * ∫ τ in s..t, stripGradNormSq (ω τ) ≤ ‖ω s‖ ^ 2) := by rfl

/-- Shear Reynolds-stress energy inequality controlling $\|u_s(t)\|_{L^2}^2$ by $\|u_s(0)\|_{L^2}^2$
and the time-integrated Reynolds stress forcing from the non-shear modes. -/
def SatisfiesShearReynoldsEnergy (ν : ℝ) (ω u_s : ℝ → StripL2) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ‖u_s t‖ ^ 2 ≤ ‖u_s 0‖ ^ 2 +
      (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
          ‖projNonzeroL2 (ω τ)‖ ^ 2

/-- Characterization of `SatisfiesShearReynoldsEnergy`. -/
@[simp, grind =] lemma satisfiesShearReynoldsEnergy_iff (ν : ℝ) (ω u_s : ℝ → StripL2) :
    SatisfiesShearReynoldsEnergy ν ω u_s ↔
      ∀ t : ℝ, 0 ≤ t →
        ‖u_s t‖ ^ 2 ≤ ‖u_s 0‖ ^ 2 +
          (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t,
            (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal ^ 2 *
              ‖projNonzeroL2 (ω τ)‖ ^ 2 := by rfl

/-- Shifted Duhamel identity for a mild-energy solution at arbitrary base time $s \ge 0$. -/
theorem IsPoiseuilleMildEnergySolution.shifted_duhamel {ν : ℝ} {hν : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν ω u_s) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    projNonzeroL2 (ω (s + t)) =
      duhamelMild ν hν (projNonzeroL2 (ω s))
        (fun τ ↦ stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))) t := by
  have hst : 0 ≤ s + t := add_nonneg hs ht
  rw [hsol.2.2.1 (s + t) hst, duhamelMild_add ν hν _ hs ht (hsol.2.1 (s + t) hst),
    ← hsol.2.2.1 s hs]

/-- Monotonicity of the $L^2$ vorticity norm relative to its initial value. -/
theorem IsPoiseuilleMildEnergySolution.norm_le_init {ν : ℝ} {hν : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν ω u_s) {t : ℝ} (ht : 0 ≤ t) :
    ‖ω t‖ ≤ ‖ω 0‖ := by
  have h := (hsol.2.2.2 0 t le_rfl ht).2
  have hint : 0 ≤ ∫ τ in (0 : ℝ)..t, stripGradNormSq (ω τ) :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦ stripGradNormSq_nonneg (ω τ)
  have hsq : ‖ω t‖ ^ 2 ≤ ‖ω 0‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Essential boundedness of the shear velocity $u_s(t)$ for a mild-energy solution. -/
theorem IsPoiseuilleMildEnergySolution.eLpNorm_u_s_top_ne_top {ν : ℝ} {hν : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν ω u_s) {t : ℝ}
    (ht : 0 ≤ t) :
    eLpNorm (u_s t) ⊤ volume ≠ ⊤ :=
  eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hsol.1 t ht).1 (hsol.1 t ht).2.1

/-- One-dimensional shear Agmon inequality for a mild-energy solution:
$\|u_s(t)\|_{L^\infty}^2 \le (2\pi)^{-1} \|u_s(t)\|_{L^2} \|\omega(0)\|_{L^2}$. -/
theorem IsPoiseuilleMildEnergySolution.eLpNorm_u_s_top_sq_le {ν : ℝ} {hν : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν ω u_s) {t : ℝ}
    (ht : 0 ≤ t) :
    (eLpNorm (u_s t) ⊤ volume).toReal ^ 2 ≤ (2 * Real.pi)⁻¹ * ‖u_s t‖ * ‖ω 0‖ := by
  have h1 := eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero (hsol.1 t ht).1 (hsol.1 t ht).2.1
  have h2 : ‖stripPartialY (u_s t)‖ ≤ ‖ω 0‖ := by
    rw [(hsol.1 t ht).2.2, norm_neg]
    exact (norm_projZeroL2_apply_le (ω t)).trans (hsol.norm_le_init ht)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Shifted nonlinear bootstrap functional combining the $\nu^{2/3} L^1_t L^2$ horizontal derivative
integral and the $\nu^{1/6} (|\log \nu| + 1)^{-1/2} L^2_t L^\infty$ Biot–Savart velocity norm. -/
def functionalB (ν : ℝ) (ω : ℝ → StripL2) (t s : ℝ) : ℝ :=
  (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) +
    ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
      Real.sqrt (∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripVelNonzeroX (ω (τ + s)))
          (stripVelNonzeroY (ω (τ + s)))).toReal ^ 2)

/-- Definitional formula for `functionalB`. -/
lemma functionalB_def (ν : ℝ) (ω : ℝ → StripL2) (t s : ℝ) :
    functionalB ν ω t s =
      (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) +
        ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..t,
            (stripPairLinfty (stripVelNonzeroX (ω (τ + s)))
              (stripVelNonzeroY (ω (τ + s)))).toReal ^ 2) := by rfl

/-- Unshifted nonlinear bootstrap functional $A(t) = B(t; 0)$. -/
def functionalA (ν : ℝ) (ω : ℝ → StripL2) (t : ℝ) : ℝ := functionalB ν ω t 0

/-- Definitional formula for `functionalA`. -/
lemma functionalA_def (ν : ℝ) (ω : ℝ → StripL2) (t : ℝ) :
    functionalA ν ω t = functionalB ν ω t 0 := by rfl

/-- Initial value of `functionalA` at $t = 0$. -/
@[simp] theorem functionalA_zero (ν : ℝ) (ω : ℝ → StripL2) : functionalA ν ω 0 = 0 := by
  rw [functionalA_def, functionalB_def]
  simp

/-- Nonnegativity of `functionalB` for $\nu > 0$ and $t \ge 0$. -/
theorem functionalB_nonneg {ν : ℝ} (hν : 0 < ν) (ω : ℝ → StripL2) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    0 ≤ functionalB ν ω t s := by
  rw [functionalB_def]
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖ :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
  have hlog : 0 ≤ |Real.log ν| + 1 := by positivity
  positivity

private lemma integrableOn_shifted_forcing {ν : ℝ} {hν : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν ω u_s) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntegrableOn (fun τ ↦ stripNonlinearForcing (u_s (τ + s)) (ω (τ + s)))
      (Set.Ioc 0 t) volume := by
  have h1 : IntegrableOn (fun τ ↦ stripNonlinearForcing (u_s τ) (ω τ))
      (Set.Ioc s (s + t)) volume :=
    (hsol.2.1 (s + t) (add_nonneg hs ht)).mono_set (Set.Ioc_subset_Ioc_left hs)
  have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : s ≤ s + t)).mpr
    h1).comp_add_right s
  rw [add_sub_cancel_left, sub_self] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h2

private lemma stripPairLinfty_stripVelNonzero_shifted_eq {ν : ℝ} {hν : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν ω u_s)
    {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    stripPairLinfty (stripVelNonzeroX (ω (τ + s))) (stripVelNonzeroY (ω (τ + s))) =
      stripPairLinfty
        (stripStreamDx (duhamelMild ν hν (projNonzeroL2 (ω s))
          (fun r ↦ stripNonlinearForcing (u_s (r + s)) (ω (r + s))) τ))
        (stripStreamDy (duhamelMild ν hν (projNonzeroL2 (ω s))
          (fun r ↦ stripNonlinearForcing (u_s (r + s)) (ω (r + s))) τ)) := by
  rw [stripPairLinfty_stripVelNonzero, ← stripStreamDx_projNonzeroL2,
    ← stripStreamDy_projNonzeroL2, add_comm τ s, hsol.shifted_duhamel hs hτ]

private lemma functionalB_integrands_intervalIntegrable {ν : ℝ} {hν0 : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s)
    {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) :
    IntervalIntegrable (fun τ ↦ ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) volume 0 T ∧
    IntervalIntegrable (fun τ ↦
      (stripPairLinfty (stripVelNonzeroX (ω (τ + s)))
        (stripVelNonzeroY (ω (τ + s)))).toReal ^ 2) volume 0 T := by
  have hFs := integrableOn_shifted_forcing hsol hs hT
  have hdx := (duhamelMild_dx_L1_le ν hν0 hT (projNonzeroL2 (ω s)) hFs).2.1
  have hlinf := (duhamelMild_streamGrad_L2_Linfty_le ν hν0 hT (projNonzeroL2 (ω s)) hFs).2.1
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hdx).congr_fun ?_
      measurableSet_Ioc
    intro τ hτ
    dsimp only
    rw [add_comm τ s, hsol.shifted_duhamel hs hτ.1.le]
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hlinf).congr_fun ?_
      measurableSet_Ioc
    intro τ hτ
    dsimp only
    rw [stripPairLinfty_stripVelNonzero_shifted_eq hsol hs hτ.1.le]

/-- Monotonicity of `functionalA` in time for a mild-energy solution with $\nu > 0$. -/
theorem functionalA_mono {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) :
    functionalA ν ω t₁ ≤ functionalA ν ω t₂ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hmem : t₁ ∈ Set.uIcc 0 t₂ := Set.mem_uIcc.mpr (Or.inl ⟨ht₁, ht₁₂⟩)
  obtain ⟨hint1, hint2⟩ := functionalB_integrands_intervalIntegrable hsol le_rfl ht₂
  have hmono1 : ∫ τ in (0 : ℝ)..t₁, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖ ≤
      ∫ τ in (0 : ℝ)..t₂, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint1.mono_set (Set.uIcc_subset_uIcc_left hmem))
      (hint1.mono_set (Set.uIcc_subset_uIcc_right hmem))]
    have hnn : 0 ≤ ∫ τ in t₁..t₂, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖ :=
      intervalIntegral.integral_nonneg ht₁₂ fun _ _ ↦ norm_nonneg _
    linarith
  have hmono2 : ∫ τ in (0 : ℝ)..t₁,
        (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
          (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2 ≤
      ∫ τ in (0 : ℝ)..t₂,
        (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
          (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint2.mono_set (Set.uIcc_subset_uIcc_left hmem))
      (hint2.mono_set (Set.uIcc_subset_uIcc_right hmem))]
    have hnn : 0 ≤ ∫ τ in t₁..t₂,
        (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
          (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2 :=
      intervalIntegral.integral_nonneg ht₁₂ fun _ _ ↦ sq_nonneg _
    linarith
  rw [functionalA_def, functionalB_def, functionalA_def, functionalB_def]
  have hlog : 0 ≤ |Real.log ν| + 1 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hmono1 (by positivity))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono2) (by positivity))

/-- Continuity of $t \mapsto \mathrm{functionalA}\;\nu\;\omega\;t$ on $[0, T]$ for every $T \ge 0$
under `IsPoiseuilleMildEnergySolution` and $\nu > 0$. -/
theorem continuousOn_functionalA {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (functionalA ν ω) (Set.Icc 0 T) := by
  obtain ⟨hint1, hint2⟩ := functionalB_integrands_intervalIntegrable hsol le_rfl hT
  have hc1 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t,
      ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint1 (Set.left_mem_uIcc)
  have hc2 : ContinuousOn (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t,
      (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
        (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint2 (Set.left_mem_uIcc)
  have heq : functionalA ν ω = fun t ↦
      (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖) +
        ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..t,
            (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
              (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) :=
    funext fun t ↦ by rw [functionalA_def, functionalB_def]
  rw [heq]
  exact (continuousOn_const.mul hc1).add
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hc2))

/-! ### 3. Universal Constants and Shifted Bootstrap Estimates -/

/-- Explicit universal smallness constant $\varepsilon_0 \in (0, 1)$ for the transition
threshold. -/
def transitionEps0 : ℝ := min (1 / 2) (1 / (8 * Real.sqrt 2 * duhamelConstK))

/-- Definitional formula for `transitionEps0`. -/
lemma transitionEps0_def :
    transitionEps0 = min (1 / 2) (1 / (8 * Real.sqrt 2 * duhamelConstK)) := by rfl

/-- Positivity of `transitionEps0`. -/
theorem transitionEps0_pos : 0 < transitionEps0 := by
  rw [transitionEps0_def]
  have hK := duhamelConstK_pos
  exact lt_min (by norm_num) (by positivity)

/-- Upper bound `transitionEps0 < 1`. -/
theorem transitionEps0_lt_one : transitionEps0 < 1 := by
  rw [transitionEps0_def]
  exact (min_le_left _ _).trans_lt (by norm_num)

private lemma transitionEps0_le_inv_eight_sqrt_two_K :
    transitionEps0 ≤ 1 / (8 * Real.sqrt 2 * duhamelConstK) := by
  rw [transitionEps0_def]; exact min_le_right _ _

private lemma transitionEps0_le_inv_eight_K :
    transitionEps0 ≤ 1 / (8 * duhamelConstK) := by
  have hK := duhamelConstK_pos
  have hsq : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  refine transitionEps0_le_inv_eight_sqrt_two_K.trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma transitionEps0_mul_K_le_one : transitionEps0 * duhamelConstK ≤ 1 := by
  have hK := duhamelConstK_pos
  have h := mul_le_mul_of_nonneg_right transitionEps0_le_inv_eight_K hK.le
  have h1 : 1 / (8 * duhamelConstK) * duhamelConstK = 1 / 8 := by field_simp [hK.ne']
  linarith

/-- Explicit universal prefactor $C_1 > 0$ in the nonlinear enhanced dissipation decay bound. -/
def transitionConstC1 : ℝ := 2 * (modeHypoConstC0 + 1 / 3)

/-- Definitional formula for `transitionConstC1`. -/
lemma transitionConstC1_def : transitionConstC1 = 2 * (modeHypoConstC0 + 1 / 3) := by rfl

/-- Positivity of `transitionConstC1`. -/
theorem transitionConstC1_pos : 0 < transitionConstC1 := by
  rw [transitionConstC1_def]; have h := modeHypoConstC0_pos; positivity

/-- Explicit universal decay rate $c_1 > 0$ in the nonlinear enhanced dissipation bound. -/
def transitionConstc1 : ℝ :=
  modeHypoConstc0 * Real.log 2 / Real.log (6 * modeHypoConstC0)

/-- Definitional formula for `transitionConstc1`. -/
lemma transitionConstc1_def :
    transitionConstc1 = modeHypoConstc0 * Real.log 2 / Real.log (6 * modeHypoConstC0) := by rfl

private lemma one_lt_six_mul_modeHypoConstC0 : (1 : ℝ) < 6 * modeHypoConstC0 := by
  have h1 : (1 : ℝ) ≤ modeHypoConstC0 := by
    rw [modeHypoConstC0_def]; exact Real.one_le_sqrt.mpr one_le_two
  linarith

/-- Positivity of `transitionConstc1`. -/
theorem transitionConstc1_pos : 0 < transitionConstc1 := by
  rw [transitionConstc1_def]
  have hc0 := modeHypoConstc0_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog6 : 0 < Real.log (6 * modeHypoConstC0) := Real.log_pos one_lt_six_mul_modeHypoConstC0
  positivity

/-- Transition threshold amplitude $\varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$. -/
def transitionThreshold (ε₀ ν : ℝ) : ℝ :=
  ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3)

/-- Definitional formula for `transitionThreshold`. -/
lemma transitionThreshold_def (ε₀ ν : ℝ) :
    transitionThreshold ε₀ ν = ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) := by rfl

/-- Positivity of `transitionThreshold` for $\varepsilon_0 > 0$ and $\nu > 0$. -/
theorem transitionThreshold_pos {ε₀ ν : ℝ} (hε : 0 < ε₀) (hν : 0 < ν) :
    0 < transitionThreshold ε₀ ν := by
  rw [transitionThreshold_def]
  have hden : 0 < 1 + Real.sqrt |Real.log ν| := by positivity
  positivity

/-- Upper bound $\mathrm{transitionThreshold}\;\varepsilon_0\;\nu \le \varepsilon_0 \nu^{2/3}$
for $\varepsilon_0 \ge 0$ and $\nu > 0$. -/
theorem transitionThreshold_le {ε₀ ν : ℝ} (hε : 0 ≤ ε₀) (hν : 0 < ν) :
    transitionThreshold ε₀ ν ≤ ε₀ * ν ^ ((2 : ℝ) / 3) := by
  rw [transitionThreshold_def]
  have hinv : (1 + Real.sqrt |Real.log ν|)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.sqrt_nonneg |Real.log ν|])
  calc ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3)
      ≤ ε₀ * 1 * ν ^ ((2 : ℝ) / 3) := by
        gcongr
    _ = ε₀ * ν ^ ((2 : ℝ) / 3) := by ring

private lemma abs_log_add_one_le_sq (ν : ℝ) :
    |Real.log ν| + 1 ≤ (1 + Real.sqrt |Real.log ν|) ^ 2 := by
  have hsq : Real.sqrt |Real.log ν| ^ 2 = |Real.log ν| := Real.sq_sqrt (abs_nonneg _)
  have hnn : 0 ≤ Real.sqrt |Real.log ν| := Real.sqrt_nonneg _
  nlinarith

private lemma inv_one_add_sqrt_abs_log_le (ν : ℝ) :
    (1 + Real.sqrt |Real.log ν|)⁻¹ ≤ (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) := by
  have hpos1 : 0 < |Real.log ν| + 1 := by positivity
  have hsqrt : Real.sqrt (|Real.log ν| + 1) ≤ 1 + Real.sqrt |Real.log ν| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, abs_log_add_one_le_sq ν⟩
  have hinv : (1 + Real.sqrt |Real.log ν|)⁻¹ ≤ (Real.sqrt (|Real.log ν| + 1))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hpos1) hsqrt
  refine hinv.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos1.le]
  congr 1; ring

/-- Linear Duhamel bound for the shifted bootstrap functional `functionalB`. -/
theorem functionalB_le_stima_A {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    functionalB ν ω t s ≤
      duhamelConstK *
        (‖projNonzeroL2 (ω s)‖ +
          ∫ τ in (0 : ℝ)..t, ‖stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))‖) := by
  let Fs : ℝ → StripL2 := fun τ ↦ stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))
  have hFs : IntegrableOn Fs (Set.Ioc 0 t) volume := integrableOn_shifted_forcing hsol hs ht
  have hineq := duhamelMild_ineq_nonlinear ν hν0 ht (projNonzeroL2 (ω s)) hFs
  have hdx_eq : ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖ =
      ∫ τ in (0 : ℝ)..t, ‖stripPartialX (duhamelMild ν hν0 (projNonzeroL2 (ω s)) Fs τ)‖ := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      rw [add_comm τ s, hsol.shifted_duhamel hs hτ.1.le]
  have hlinf_eq : ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty (stripVelNonzeroX (ω (τ + s)))
          (stripVelNonzeroY (ω (τ + s)))).toReal ^ 2 =
      ∫ τ in (0 : ℝ)..t,
        (stripPairLinfty
          (stripStreamDx (duhamelMild ν hν0 (projNonzeroL2 (ω s)) Fs τ))
          (stripStreamDy (duhamelMild ν hν0 (projNonzeroL2 (ω s)) Fs τ))).toReal ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      rw [stripPairLinfty_stripVelNonzero_shifted_eq hsol hs hτ.1.le]
  have hforce_eq : ∫ τ in (0 : ℝ)..t, ‖projNonzeroL2 (Fs τ)‖ =
      ∫ τ in (0 : ℝ)..t, ‖Fs τ‖ := by
    congr 1; ext τ; rw [projNonzeroL2_stripNonlinearForcing]
  rw [functionalB_def, hdx_eq, hlinf_eq]
  rw [projNonzeroL2_projNonzeroL2, hforce_eq] at hineq
  have hcomm : ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) =
      (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * ν ^ ((1 : ℝ) / 6) := mul_comm _ _
  rw [hcomm]
  exact hineq

private lemma integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ a, 0 ≤ v a)
    (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun a ↦ Real.sqrt (u a) * Real.sqrt (v a)) μ ∧
    ∫ a, Real.sqrt (u a) * Real.sqrt (v a) ∂μ ≤
      Real.sqrt (∫ a, u a ∂μ) * Real.sqrt (∫ a, v a ∂μ) := by
  have hu_s : AEStronglyMeasurable (fun a ↦ Real.sqrt (u a)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hu.1
  have hv_s : AEStronglyMeasurable (fun a ↦ Real.sqrt (v a)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hv.1
  have hint : Integrable (fun a ↦ Real.sqrt (u a) * Real.sqrt (v a)) μ :=
    (hu.add hv).mono' (hu_s.mul hv_s) (Eventually.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), Pi.add_apply]
      nlinarith [sq_nonneg (Real.sqrt (u a) - Real.sqrt (v a)), Real.sq_sqrt (hu_nn a),
        Real.sq_sqrt (hv_nn a)])
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ a, u a ∂μ
  set B : ℝ := ∫ a, v a ∂μ
  set I : ℝ := ∫ a, Real.sqrt (u a) * Real.sqrt (v a) ∂μ
  have hA : 0 ≤ A := integral_nonneg hu_nn
  have hB : 0 ≤ B := integral_nonneg hv_nn
  have hI : 0 ≤ I := integral_nonneg fun a ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := fun t ↦ by
    have hfun : (fun a ↦ (t * Real.sqrt (u a) - Real.sqrt (v a)) ^ 2) =
        fun a ↦ t ^ 2 * u a - 2 * t * (Real.sqrt (u a) * Real.sqrt (v a)) + v a :=
      funext fun a ↦ by
        rw [sub_sq, mul_pow, Real.sq_sqrt (hu_nn a), Real.sq_sqrt (hv_nn a)]; ring
    have hsub_int : Integrable
        (fun a ↦ t ^ 2 * u a - 2 * t * (Real.sqrt (u a) * Real.sqrt (v a))) μ :=
      (hu.const_mul (t ^ 2)).sub (hint.const_mul (2 * t))
    have hnn : 0 ≤ ∫ a, (t * Real.sqrt (u a) - Real.sqrt (v a)) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hfun, integral_add hsub_int hv,
      integral_sub (hu.const_mul (t ^ 2)) (hint.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : I ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push Not at hgt
      have hIpos : 0 < I := by nlinarith [sq_nonneg I]
      have hq := hquad ((B + 1) / (2 * I))
      rw [hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((B + 1) / (2 * I)) * I = B + 1 := by field_simp [hIpos.ne']
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (I / A)
      have hsimp : (I / A) ^ 2 * A - 2 * (I / A) * I + B = (A * B - I ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp] at hq
      have hnum : 0 ≤ A * B - I ^ 2 := by
        have := mul_nonneg hq hApos.le
        rwa [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hsq

/-- Shifted nonlinear forcing estimate controlled by `(4 * duhamelConstK)⁻¹ * functionalB`. -/
theorem integral_nonlinearForcing_shifted_le {ν : ℝ} {hν0 : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ τ ∈ Set.Icc 0 t,
      (eLpNorm (u_s (τ + s)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    ∫ τ in (0 : ℝ)..t, ‖stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))‖ ≤
      (1 / (4 * duhamelConstK)) * functionalB ν ω t s := by
  let Fs : ℝ → StripL2 := fun τ ↦ stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))
  let uInf : ℝ → ℝ := fun τ ↦
    (stripPairLinfty (stripVelNonzeroX (ω (τ + s))) (stripVelNonzeroY (ω (τ + s)))).toReal
  have hFs : IntegrableOn Fs (Set.Ioc 0 t) volume := integrableOn_shifted_forcing hsol hs ht
  obtain ⟨hdx_int, huInf_int⟩ := functionalB_integrands_intervalIntegrable hsol hs ht
  have hgrad_int : IntegrableOn (fun τ ↦ stripGradNormSq (ω (τ + s))) (Set.Ioc 0 t) volume := by
    have h1 := (hsol.2.2.2 s (s + t) hs (by linarith)).1
    have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : s ≤ s + t)).mpr
      h1).comp_add_right s
    rw [add_sub_cancel_left, sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h2
  have hcs := integral_sqrt_mul_sqrt_le (u := fun τ ↦ uInf τ ^ 2)
    (v := fun τ ↦ stripGradNormSq (ω (τ + s))) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ stripGradNormSq_nonneg _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp huInf_int) hgrad_int
  have hcs_simp : (fun τ ↦ Real.sqrt (uInf τ ^ 2) * Real.sqrt (stripGradNormSq (ω (τ + s)))) =
      fun τ ↦ uInf τ * Real.sqrt (stripGradNormSq (ω (τ + s))) := funext fun τ ↦ by
    rw [Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [hcs_simp] at hcs
  have hfin_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 t),
      stripPairLinfty (stripVelNonzeroX (ω (τ + s))) (stripVelNonzeroY (ω (τ + s))) ≠ ⊤ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (duhamelMild_streamGrad_L2_Linfty_le ν hν0 ht (projNonzeroL2 (ω s)) hFs).1]
      with τ hτ hfin
    rwa [stripPairLinfty_stripVelNonzero_shifted_eq hsol hs hτ.1.le]
  have hpt_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc 0 t),
      ‖Fs τ‖ ≤ (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
          ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖ +
        uInf τ * Real.sqrt (stripGradNormSq (ω (τ + s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_ae] with τ hτ hfin
    have hbd := norm_stripNonlinearForcing_le
      (hsol.eLpNorm_u_s_top_ne_top (t := τ + s) (by linarith [hτ.1])) hfin
    have hu_bd := hu_s τ ⟨hτ.1.le, hτ.2⟩
    exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right hu_bd (norm_nonneg _)) le_rfl)
  have hg1_int : IntegrableOn (fun τ ↦ (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
      ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) (Set.Ioc 0 t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hdx_int).const_mul _
  have hsum_bd : ∫ τ in (0 : ℝ)..t, ‖Fs τ‖ ≤
      (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
          (∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) +
        Real.sqrt (∫ τ in (0 : ℝ)..t, uInf τ ^ 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..t, stripGradNormSq (ω (τ + s))) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    have h1 := integral_mono_ae hFs.norm (hg1_int.add hcs.1) hpt_ae
    dsimp only [Pi.add_apply] at h1
    rw [integral_add hg1_int hcs.1, integral_const_mul] at h1
    exact h1.trans (add_le_add le_rfl hcs.2)
  have hgrad_bd : Real.sqrt (∫ τ in (0 : ℝ)..t, stripGradNormSq (ω (τ + s))) ≤
      Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω 0‖ := by
    have hshift : ∫ τ in (0 : ℝ)..t, stripGradNormSq (ω (τ + s)) =
        ∫ τ in s..(s + t), stripGradNormSq (ω τ) := by
      simpa only [zero_add, add_comm t s] using
        intervalIntegral.integral_comp_add_right (fun τ ↦ stripGradNormSq (ω τ)) s (a := 0) (b := t)
    have hen := (hsol.2.2.2 s (s + t) hs (by linarith)).2
    have hωs : ‖ω s‖ ^ 2 ≤ ‖ω 0‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hsol.norm_le_init hs) 2
    have hmul : ∫ τ in (0 : ℝ)..t, stripGradNormSq (ω (τ + s)) ≤ 2 * ν⁻¹ * ‖ω 0‖ ^ 2 := by
      rw [hshift]
      have hhalf : (ν / 2) * ∫ τ in s..(s + t), stripGradNormSq (ω τ) ≤ ‖ω 0‖ ^ 2 := by
        nlinarith [sq_nonneg ‖ω (s + t)‖]
      calc ∫ τ in s..(s + t), stripGradNormSq (ω τ)
          = (2 * ν⁻¹) * ((ν / 2) * ∫ τ in s..(s + t), stripGradNormSq (ω τ)) := by
            field_simp [hν0.ne']
        _ ≤ (2 * ν⁻¹) * ‖ω 0‖ ^ 2 := mul_le_mul_of_nonneg_left hhalf (by positivity)
    refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_eq_rpow (ν⁻¹), ← Real.rpow_neg_one ν, ← Real.rpow_mul hν0.le]
    congr 2; norm_num
  have hK := duhamelConstK_pos
  have hterm1 : (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
        (∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) ≤
      (1 / (8 * duhamelConstK)) *
        (ν ^ ((2 : ℝ) / 3) * ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) := by
    have hnn : 0 ≤ ν ^ ((2 : ℝ) / 3) *
        ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖ :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _)
    calc (transitionEps0 * ν ^ ((2 : ℝ) / 3)) *
          (∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖)
        = transitionEps0 * (ν ^ ((2 : ℝ) / 3) *
            ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) := by ring
      _ ≤ (1 / (8 * duhamelConstK)) * (ν ^ ((2 : ℝ) / 3) *
            ∫ τ in (0 : ℝ)..t, ‖stripPartialX (projNonzeroL2 (ω (τ + s)))‖) :=
          mul_le_mul_of_nonneg_right transitionEps0_le_inv_eight_K hnn
  have hterm2 : Real.sqrt (∫ τ in (0 : ℝ)..t, uInf τ ^ 2) *
        Real.sqrt (∫ τ in (0 : ℝ)..t, stripGradNormSq (ω (τ + s))) ≤
      (1 / (8 * duhamelConstK)) *
        (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..t, uInf τ ^ 2)) := by
    have hcoef : Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω 0‖ ≤
        (1 / (8 * duhamelConstK)) * (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2)) := by
      have hν_exp : ν ^ (-(1 : ℝ) / 2) * ν ^ ((2 : ℝ) / 3) = ν ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hν0]; norm_num
      have heps_bd : Real.sqrt 2 * transitionEps0 ≤ 1 / (8 * duhamelConstK) := by
        have h := mul_le_mul_of_nonneg_left transitionEps0_le_inv_eight_sqrt_two_K
          (Real.sqrt_nonneg 2)
        refine h.trans_eq ?_
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hsq2, hK.ne']
      calc Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω 0‖
          ≤ Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * transitionThreshold transitionEps0 ν :=
            mul_le_mul_of_nonneg_left hω0 (by positivity)
        _ = (Real.sqrt 2 * transitionEps0) * (ν ^ (-(1 : ℝ) / 2) * ν ^ ((2 : ℝ) / 3)) *
              (1 + Real.sqrt |Real.log ν|)⁻¹ := by rw [transitionThreshold_def]; ring
        _ = (Real.sqrt 2 * transitionEps0) * ν ^ ((1 : ℝ) / 6) *
              (1 + Real.sqrt |Real.log ν|)⁻¹ := by rw [hν_exp]
        _ ≤ (1 / (8 * duhamelConstK)) * ν ^ ((1 : ℝ) / 6) *
              (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) := by
            have h1 : (Real.sqrt 2 * transitionEps0) * ν ^ ((1 : ℝ) / 6) ≤
                (1 / (8 * duhamelConstK)) * ν ^ ((1 : ℝ) / 6) :=
              mul_le_mul_of_nonneg_right heps_bd (by positivity)
            exact mul_le_mul h1 (inv_one_add_sqrt_abs_log_le ν) (by positivity) (by positivity)
        _ = _ := by ring
    calc Real.sqrt (∫ τ in (0 : ℝ)..t, uInf τ ^ 2) *
          Real.sqrt (∫ τ in (0 : ℝ)..t, stripGradNormSq (ω (τ + s)))
        ≤ Real.sqrt (∫ τ in (0 : ℝ)..t, uInf τ ^ 2) *
            (Real.sqrt 2 * ν ^ (-(1 : ℝ) / 2) * ‖ω 0‖) :=
          mul_le_mul_of_nonneg_left hgrad_bd (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (∫ τ in (0 : ℝ)..t, uInf τ ^ 2) *
            ((1 / (8 * duhamelConstK)) *
              (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hBnn := functionalB_nonneg hν0 ω ht s
  calc ∫ τ in (0 : ℝ)..t, ‖Fs τ‖
      ≤ (1 / (8 * duhamelConstK)) * functionalB ν ω t s := by
        rw [functionalB_def]; linarith
    _ ≤ (1 / (4 * duhamelConstK)) * functionalB ν ω t s := by
        refine mul_le_mul_of_nonneg_right ?_ hBnn
        exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Closed bootstrap bound
`functionalB ν ω t s ≤ (4 / 3) * duhamelConstK * ‖projNonzeroL2 (ω s)‖`. -/
theorem functionalB_le {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ τ ∈ Set.Icc 0 t,
      (eLpNorm (u_s (τ + s)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    functionalB ν ω t s ≤ (4 / 3) * duhamelConstK * ‖projNonzeroL2 (ω s)‖ := by
  have hK := duhamelConstK_pos
  have h1 := functionalB_le_stima_A hsol hs ht
  have h2 := integral_nonlinearForcing_shifted_le hsol hs ht hω0 hu_s
  have h3 : duhamelConstK * (1 / (4 * duhamelConstK) * functionalB ν ω t s) =
      (1 / 4) * functionalB ν ω t s := by
    field_simp [hK.ne']
  have h4 : functionalB ν ω t s ≤ duhamelConstK * ‖projNonzeroL2 (ω s)‖ +
      (1 / 4) * functionalB ν ω t s := by
    have := mul_le_mul_of_nonneg_left h2 hK.le
    linarith
  linarith

/-- One-third bound on the shifted time-integrated nonlinear forcing. -/
theorem integral_nonlinearForcing_shifted_le_third {ν : ℝ} {hν0 : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ τ ∈ Set.Icc 0 t,
      (eLpNorm (u_s (τ + s)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    ∫ τ in (0 : ℝ)..t, ‖stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))‖ ≤
      (1 / 3) * ‖projNonzeroL2 (ω s)‖ := by
  have hK := duhamelConstK_pos
  have h1 := integral_nonlinearForcing_shifted_le hsol hs ht hω0 hu_s
  have h2 := functionalB_le hsol hs ht hω0 hu_s
  calc ∫ τ in (0 : ℝ)..t, ‖stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))‖
      ≤ (1 / (4 * duhamelConstK)) * ((4 / 3) * duhamelConstK * ‖projNonzeroL2 (ω s)‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (1 / 3) * ‖projNonzeroL2 (ω s)‖ := by field_simp [hK.ne']

/-- Shifted non-shear $L^2$ norm estimate combining linear enhanced dissipation with the one-third
nonlinear forcing bound. -/
theorem norm_projNonzeroL2_shifted_le {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ τ ∈ Set.Icc 0 t,
      (eLpNorm (u_s (τ + s)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    ‖projNonzeroL2 (ω (s + t))‖ ≤
      modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) * ‖projNonzeroL2 (ω s)‖ +
        (1 / 3) * ‖projNonzeroL2 (ω s)‖ := by
  let Fs : ℝ → StripL2 := fun τ ↦ stripNonlinearForcing (u_s (τ + s)) (ω (τ + s))
  have hFs : IntegrableOn Fs (Set.Ioc 0 t) volume := integrableOn_shifted_forcing hsol hs ht
  have hd := norm_duhamelMild_projNonzeroL2_le ν hν0 (projNonzeroL2 (ω s)) ht hFs
  rw [← hsol.shifted_duhamel hs ht, projNonzeroL2_projNonzeroL2, projNonzeroL2_projNonzeroL2] at hd
  have hforce : ∫ τ in (0 : ℝ)..t, ‖projNonzeroL2 (Fs τ)‖ = ∫ τ in (0 : ℝ)..t, ‖Fs τ‖ := by
    congr 1; ext τ; rw [projNonzeroL2_stripNonlinearForcing]
  rw [hforce] at hd
  exact hd.trans (add_le_add le_rfl
    (integral_nonlinearForcing_shifted_le_third hsol hs ht hω0 hu_s))

/-- Half-contraction step at time increment $t_0 = \log(6 C_0) / (c_0 \sqrt{\nu})$. -/
theorem norm_projNonzeroL2_step_half {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s : ℝ} (hs : 0 ≤ s)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ τ ∈ Set.Icc 0 (Real.log (6 * modeHypoConstC0) / (modeHypoConstc0 * Real.sqrt ν)),
      (eLpNorm (u_s (τ + s)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    ‖projNonzeroL2 (ω (s + Real.log (6 * modeHypoConstC0) / (modeHypoConstc0 * Real.sqrt ν)))‖ ≤
      (1 / 2) * ‖projNonzeroL2 (ω s)‖ := by
  set t₀ : ℝ := Real.log (6 * modeHypoConstC0) / (modeHypoConstc0 * Real.sqrt ν)
  have hc0 := modeHypoConstc0_pos
  have hC0 := modeHypoConstC0_pos
  have hlog6 : 0 < Real.log (6 * modeHypoConstC0) := Real.log_pos one_lt_six_mul_modeHypoConstC0
  have ht₀ : 0 ≤ t₀ := by positivity
  have hbd := norm_projNonzeroL2_shifted_le hsol hs ht₀ hω0 hu_s
  have hexp : modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t₀) = 1 / 6 := by
    have harg : -modeHypoConstc0 * Real.sqrt ν * t₀ = -Real.log (6 * modeHypoConstC0) := by
      dsimp only [t₀]
      have hden : modeHypoConstc0 * Real.sqrt ν ≠ 0 := by positivity
      field_simp [hden]
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hC0.ne']
  have heq : s + Real.log (6 * modeHypoConstC0) / (modeHypoConstc0 * Real.sqrt ν) = s + t₀ := rfl
  rw [heq]
  calc ‖projNonzeroL2 (ω (s + t₀))‖
      ≤ modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t₀) * ‖projNonzeroL2 (ω s)‖ +
          (1 / 3) * ‖projNonzeroL2 (ω s)‖ := hbd
    _ = (1 / 6) * ‖projNonzeroL2 (ω s)‖ + (1 / 3) * ‖projNonzeroL2 (ω s)‖ := by rw [hexp]
    _ = (1 / 2) * ‖projNonzeroL2 (ω s)‖ := by ring

/-- Uniform step bound on any shifted interval $[s, s + t]$ with $t \ge 0$. -/
theorem norm_projNonzeroL2_step_bound {ν : ℝ} {hν0 : 0 < ν} {ω u_s : ℝ → StripL2}
    (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ τ ∈ Set.Icc 0 t,
      (eLpNorm (u_s (τ + s)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3)) :
    ‖projNonzeroL2 (ω (s + t))‖ ≤ (modeHypoConstC0 + 1 / 3) * ‖projNonzeroL2 (ω s)‖ := by
  have hc0 := modeHypoConstc0_pos
  have hC0 := modeHypoConstC0_pos
  have hbd := norm_projNonzeroL2_shifted_le hsol hs ht hω0 hu_s
  have harg : -modeHypoConstc0 * Real.sqrt ν * t ≤ 0 := by
    have hnn : 0 ≤ modeHypoConstc0 * Real.sqrt ν * t := by positivity
    linarith
  have hexp : Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) ≤ 1 := Real.exp_le_one_iff.mpr harg
  have h1 : modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) *
      ‖projNonzeroL2 (ω s)‖ ≤ modeHypoConstC0 * ‖projNonzeroL2 (ω s)‖ := by
    calc modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) * ‖projNonzeroL2 (ω s)‖
        ≤ modeHypoConstC0 * 1 * ‖projNonzeroL2 (ω s)‖ := by gcongr
      _ = modeHypoConstC0 * ‖projNonzeroL2 (ω s)‖ := by ring
  linarith

/-! ### 4. Sharp Repairs of the Transition Threshold Theorem and Non-Vacuity Witnesses -/

/-- Nonlinear enhanced dissipation under a uniform shear $L^\infty$ bound with explicit constants
`transitionEps0`, `transitionConstC1`, and `transitionConstc1`. -/
theorem norm_projNonzeroL2_le_exp_of_uniform_shear {ν : ℝ} {hν0 : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s)
    (hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    (hu_s : ∀ t : ℝ, 0 ≤ t →
      (eLpNorm (u_s t) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖projNonzeroL2 (ω t)‖ ≤
      transitionConstC1 * Real.exp (-transitionConstc1 * Real.sqrt ν * t) *
        ‖projNonzeroL2 (ω 0)‖ := by
  set t₀ : ℝ := Real.log (6 * modeHypoConstC0) / (modeHypoConstc0 * Real.sqrt ν)
  have hc0 := modeHypoConstc0_pos
  have hC0 := modeHypoConstC0_pos
  have hlog6 : 0 < Real.log (6 * modeHypoConstC0) := Real.log_pos one_lt_six_mul_modeHypoConstC0
  have ht₀_pos : 0 < t₀ := by positivity
  have hiter : ∀ n : ℕ, ‖projNonzeroL2 (ω ((n : ℝ) * t₀))‖ ≤
      ((1 : ℝ) / 2) ^ n * ‖projNonzeroL2 (ω 0)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * t₀ := by positivity
      have hstep := norm_projNonzeroL2_step_half hsol hk hω0
        (fun τ hτ ↦ hu_s (τ + (k : ℝ) * t₀) (add_nonneg hτ.1 hk))
      have heq : ((k + 1 : ℕ) : ℝ) * t₀ = (k : ℝ) * t₀ + t₀ := by push_cast; ring
      rw [heq]
      calc ‖projNonzeroL2 (ω ((k : ℝ) * t₀ + t₀))‖
          ≤ (1 / 2) * ‖projNonzeroL2 (ω ((k : ℝ) * t₀))‖ := hstep
        _ ≤ (1 / 2) * (((1 : ℝ) / 2) ^ k * ‖projNonzeroL2 (ω 0)‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((1 : ℝ) / 2) ^ (k + 1) * ‖projNonzeroL2 (ω 0)‖ := by rw [pow_succ']; ring
  let n : ℕ := ⌊t / t₀⌋₊
  have hn_le : (n : ℝ) ≤ t / t₀ := Nat.floor_le (by positivity)
  have hlt_n1 : t / t₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / t₀)
  set r : ℝ := t - (n : ℝ) * t₀
  have hr_nn : 0 ≤ r := by
    have hmul : (n : ℝ) * t₀ ≤ t := (le_div_iff₀ ht₀_pos).mp hn_le
    linarith
  have ht_eq : t = (n : ℝ) * t₀ + r := by ring
  have hstep_r := norm_projNonzeroL2_step_bound hsol (by positivity : 0 ≤ (n : ℝ) * t₀) hr_nn
    hω0 (fun τ hτ ↦ hu_s (τ + (n : ℝ) * t₀) (add_nonneg hτ.1 (by positivity)))
  have hpow_exp : ((1 : ℝ) / 2) ^ n ≤ 2 * Real.exp (-transitionConstc1 * Real.sqrt ν * t) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow_eq : ((1 : ℝ) / 2) ^ n = 2 * Real.exp (-((n : ℝ) + 1) * Real.log 2) := by
      have hhalf : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
      calc ((1 : ℝ) / 2) ^ n
          = Real.exp (-Real.log 2) ^ n := by rw [hhalf]
        _ = Real.exp ((n : ℝ) * -Real.log 2) := (Real.exp_nat_mul (-Real.log 2) n).symm
        _ = Real.exp (Real.log 2 + -((n : ℝ) + 1) * Real.log 2) := by congr 1; ring
        _ = 2 * Real.exp (-((n : ℝ) + 1) * Real.log 2) := by
            rw [Real.exp_add, Real.exp_log zero_lt_two]
    rw [hpow_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hc1_eq : transitionConstc1 * Real.sqrt ν * t = (t / t₀) * Real.log 2 := by
      rw [transitionConstc1_def]
      dsimp only [t₀]
      have hden : modeHypoConstc0 * Real.sqrt ν ≠ 0 := by positivity
      field_simp [hden, hlog6.ne']
    have hneg_eq : -transitionConstc1 * Real.sqrt ν * t = -(transitionConstc1 * Real.sqrt ν * t) :=
      by ring
    rw [hneg_eq, hc1_eq]
    nlinarith
  rw [ht_eq, transitionConstC1_def]
  calc ‖projNonzeroL2 (ω ((n : ℝ) * t₀ + r))‖
      ≤ (modeHypoConstC0 + 1 / 3) * ‖projNonzeroL2 (ω ((n : ℝ) * t₀))‖ := hstep_r
    _ ≤ (modeHypoConstC0 + 1 / 3) * (((1 : ℝ) / 2) ^ n * ‖projNonzeroL2 (ω 0)‖) :=
        mul_le_mul_of_nonneg_left (hiter n) (by positivity)
    _ ≤ (modeHypoConstC0 + 1 / 3) *
          ((2 * Real.exp (-transitionConstc1 * Real.sqrt ν * ((n : ℝ) * t₀ + r))) *
            ‖projNonzeroL2 (ω 0)‖) := by
        rw [← ht_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_exp (norm_nonneg _)) (by positivity)
    _ = _ := by ring

private lemma aestronglyMeasurable_duhamelMild_Ioc (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2)
    {f : ℝ → StripL2} {T : ℝ} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    AEStronglyMeasurable (fun t : ℝ ↦ duhamelMild ν hν ω₀ f t)
      (volume.restrict (Set.Ioc 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  let G : ℝ × ℝ → StripL2 :=
    Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p ↦ S.realOperator (p.1 - p.2) (f p.2))
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    ((continuous_poiseuilleSemigroup_uncurry ν hν).comp_aestronglyMeasurable
      ((continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hf.1.comp_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hint_meas : AEStronglyMeasurable (fun t : ℝ ↦ ∫ s in Set.Ioc 0 t,
      S.realOperator (t - s) (f s)) μ := by
    refine hG_meas.integral_prod_right'.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    dsimp only
    have hind : ∀ y : ℝ, G (t, y) =
        Set.indicator {s : ℝ | s < t} (fun s ↦ S.realOperator (t - s) (f s)) y := fun y ↦ by
      simp [G, Set.indicator]
    have hmeas_lt : MeasurableSet {s : ℝ | s < t} := measurableSet_lt measurable_id measurable_const
    simp_rw [hind]
    rw [integral_indicator hmeas_lt]
    dsimp only [μ]
    rw [Measure.restrict_restrict hmeas_lt]
    have hset : {s : ℝ | s < t} ∩ Set.Ioc 0 T = Set.Ioo 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_Ioo]
      exact ⟨fun ⟨hst, ⟨h0, _⟩⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨hst, ⟨h0, hst.le.trans ht.2⟩⟩⟩
    rw [hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hhom : AEStronglyMeasurable (fun t : ℝ ↦ S.realOperator t ω₀) μ :=
    ((continuous_poiseuilleSemigroup_uncurry ν hν).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  exact (hhom.add hint_meas).congr (Eventually.of_forall fun t ↦ (duhamelMild_def ν hν ω₀ f t).symm)

private lemma shear_bounds_of_functionalA_le {ν : ℝ} {hν0 : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s)
    (hrey : SatisfiesShearReynoldsEnergy ν ω u_s)
    (hinit : ‖u_s 0‖ + ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν)
    {T : ℝ} (hT : 0 ≤ T)
    (hAT : functionalA ν ω T ≤ 2 * duhamelConstK * transitionThreshold transitionEps0 ν) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u_s t‖ ≤ 2 * transitionThreshold transitionEps0 ν ∧
      (eLpNorm (u_s t) ⊤ volume).toReal ≤ transitionThreshold transitionEps0 ν := by
  set E₀ : ℝ := transitionThreshold transitionEps0 ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos transitionEps0_pos hν0
  have hK := duhamelConstK_pos
  have hu0 : ‖u_s 0‖ ≤ E₀ := by linarith [norm_nonneg (ω 0)]
  have hω0 : ‖ω 0‖ ≤ E₀ := by linarith [norm_nonneg (u_s 0)]
  let uInf : ℝ → ℝ := fun τ ↦
    (stripPairLinfty (stripVelNonzeroX (ω τ)) (stripVelNonzeroY (ω τ))).toReal
  have huInf_int : IntervalIntegrable (fun τ ↦ uInf τ ^ 2) volume 0 T := by
    simpa only [add_zero] using (functionalB_integrands_intervalIntegrable hsol le_rfl hT).2
  have hlog_pos : 0 < |Real.log ν| + 1 := by positivity
  have huInf_int_le : ∫ τ in (0 : ℝ)..T, uInf τ ^ 2 ≤
      4 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(1 : ℝ) / 3) * (|Real.log ν| + 1) := by
    have hA_term : ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
        Real.sqrt (∫ τ in (0 : ℝ)..T, uInf τ ^ 2) ≤ 2 * duhamelConstK * E₀ := by
      have h1 : 0 ≤ ν ^ ((2 : ℝ) / 3) *
          ∫ τ in (0 : ℝ)..T, ‖stripPartialX (projNonzeroL2 (ω (τ + 0)))‖ :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
      rw [functionalA_def, functionalB_def] at hAT
      have heq : (∫ τ in (0 : ℝ)..T,
          (stripPairLinfty (stripVelNonzeroX (ω (τ + 0)))
            (stripVelNonzeroY (ω (τ + 0)))).toReal ^ 2) = ∫ τ in (0 : ℝ)..T, uInf τ ^ 2 := by
        simp only [add_zero, uInf]
      rw [heq] at hAT
      linarith
    have hsqrt_le : Real.sqrt (∫ τ in (0 : ℝ)..T, uInf τ ^ 2) ≤
        2 * duhamelConstK * E₀ * ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hA_term
        (show 0 ≤ ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) by positivity)
      have hνc : ν ^ (-(1 : ℝ) / 6) * ν ^ ((1 : ℝ) / 6) = 1 := by
        rw [← Real.rpow_add hν0]; norm_num
      have hlc : (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have hlhs : (ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) *
            (ν ^ ((1 : ℝ) / 6) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, uInf τ ^ 2)) =
          Real.sqrt (∫ τ in (0 : ℝ)..T, uInf τ ^ 2) := by
        calc _ = (ν ^ (-(1 : ℝ) / 6) * ν ^ ((1 : ℝ) / 6)) *
              ((|Real.log ν| + 1) ^ ((1 : ℝ) / 2) * (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2)) *
              Real.sqrt (∫ τ in (0 : ℝ)..T, uInf τ ^ 2) := by ring
          _ = _ := by rw [hνc, hlc, one_mul, one_mul]
      rw [hlhs] at hmul
      exact hmul.trans_eq (by ring)
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)] at hsq_le
    refine hsq_le.trans_eq ?_
    have hν2 : (ν ^ (-(1 : ℝ) / 6)) ^ 2 = ν ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν0.le]; norm_num
    have hl2 : ((|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) ^ 2 = |Real.log ν| + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    calc (2 * duhamelConstK * E₀ * ν ^ (-(1 : ℝ) / 6) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) ^ 2
        = 4 * duhamelConstK ^ 2 * E₀ ^ 2 * (ν ^ (-(1 : ℝ) / 6)) ^ 2 *
            ((|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = _ := by rw [hν2, hl2]
  have hmeas_pnz : AEStronglyMeasurable (fun τ ↦ ‖projNonzeroL2 (ω τ)‖ ^ 2)
      (volume.restrict (Set.Ioc 0 T)) := by
    have h1 := aestronglyMeasurable_duhamelMild_Ioc ν hν0 (projNonzeroL2 (ω 0)) (hsol.2.1 T hT)
    have h2 : AEStronglyMeasurable (fun τ ↦ projNonzeroL2 (ω τ))
        (volume.restrict (Set.Ioc 0 T)) :=
      h1.congr ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ (hsol.2.2.1 τ hτ.1.le).symm)
    exact h2.norm.pow 2
  have hdom_int : IntegrableOn (fun τ ↦ uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2)
      (Set.Ioc 0 T) volume := by
    have hu_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp huInf_int
    refine (hu_on.mul_const (E₀ ^ 2)).mono' (hu_on.1.mul hmeas_pnz)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hbd : ‖projNonzeroL2 (ω τ)‖ ≤ E₀ :=
      (norm_projNonzeroL2_apply_le _).trans ((hsol.norm_le_init hτ.1.le).trans hω0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _)
  intro t ht
  have hmem_u : t ∈ Set.uIcc 0 T := Set.mem_uIcc.mpr (Or.inl ht)
  have hrey_int : ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 ≤
      E₀ ^ 2 * ∫ τ in (0 : ℝ)..T, uInf τ ^ 2 := by
    have h1 : ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 ≤
        ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * E₀ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      have hsub : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
      exact setIntegral_mono_on (hdom_int.mono_set hsub)
        ((((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp huInf_int).mono_set hsub).mul_const
          _) measurableSet_Ioc fun τ hτ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_projNonzeroL2_apply_le _).trans ((hsol.norm_le_init hτ.1.le).trans hω0)) 2)
          (sq_nonneg _)
    have h2 : ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 ≤ ∫ τ in (0 : ℝ)..T, uInf τ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (huInf_int.mono_set (Set.uIcc_subset_uIcc_left hmem_u))
        (huInf_int.mono_set (Set.uIcc_subset_uIcc_right hmem_u))]
      have hnn : 0 ≤ ∫ τ in t..T, uInf τ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ sq_nonneg (uInf τ)
      linarith
    rw [intervalIntegral.integral_mul_const] at h1
    nlinarith [sq_nonneg E₀]
  have hfactor :
      2 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(4 : ℝ) / 3) * (|Real.log ν| + 1) ≤ 1 := by
    have hEsq : E₀ ^ 2 = transitionEps0 ^ 2 * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹ *
        ν ^ ((4 : ℝ) / 3) := by
      dsimp only [E₀]; rw [transitionThreshold_def]
      have hν4 : (ν ^ ((2 : ℝ) / 3)) ^ 2 = ν ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hν0.le]; norm_num
      rw [mul_pow, mul_pow, inv_pow, hν4]
    have hν_cancel : ν ^ ((4 : ℝ) / 3) * ν ^ (-(4 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hν0]; norm_num
    have hlog_ratio : (|Real.log ν| + 1) * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact abs_log_add_one_le_sq ν
    have hKeps : 2 * (duhamelConstK * transitionEps0) ^ 2 ≤ 1 := by
      have h1 : duhamelConstK * transitionEps0 ≤ 1 / (8 * Real.sqrt 2) := by
        have h := mul_le_mul_of_nonneg_left transitionEps0_le_inv_eight_sqrt_two_K hK.le
        refine h.trans_eq ?_
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hK.ne', hsq2]
      have hnn : 0 ≤ duhamelConstK * transitionEps0 := by
        have := transitionEps0_pos; positivity
      have hsq1 : (duhamelConstK * transitionEps0) ^ 2 ≤ (1 / (8 * Real.sqrt 2)) ^ 2 :=
        pow_le_pow_left₀ hnn h1 2
      have hsq2 : (1 / (8 * Real.sqrt 2)) ^ 2 = 1 / 128 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      linarith
    calc 2 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(4 : ℝ) / 3) * (|Real.log ν| + 1)
        = (2 * (duhamelConstK * transitionEps0) ^ 2) *
            ((|Real.log ν| + 1) * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹) *
            (ν ^ ((4 : ℝ) / 3) * ν ^ (-(4 : ℝ) / 3)) := by rw [hEsq]; ring
      _ = (2 * (duhamelConstK * transitionEps0) ^ 2) *
            ((|Real.log ν| + 1) * ((1 + Real.sqrt |Real.log ν|) ^ 2)⁻¹) := by
          rw [hν_cancel, mul_one]
      _ ≤ 1 * 1 := mul_le_mul hKeps hlog_ratio (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hu_sq : ‖u_s t‖ ^ 2 ≤ 2 * E₀ ^ 2 := by
    have hν_pow : ν⁻¹ * ν ^ (-(1 : ℝ) / 3) = ν ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one ν, ← Real.rpow_add hν0]; norm_num
    have hrey_t := hrey t ht.1
    have hcomb : (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2 ≤
        E₀ ^ 2 := by
      calc (2 * ν)⁻¹ * ∫ τ in (0 : ℝ)..t, uInf τ ^ 2 * ‖projNonzeroL2 (ω τ)‖ ^ 2
          ≤ (2 * ν)⁻¹ * (E₀ ^ 2 * (4 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(1 : ℝ) / 3) *
              (|Real.log ν| + 1))) :=
            mul_le_mul_of_nonneg_left
              (hrey_int.trans (mul_le_mul_of_nonneg_left huInf_int_le (sq_nonneg _)))
              (by positivity)
        _ = E₀ ^ 2 * (2 * duhamelConstK ^ 2 * E₀ ^ 2 * (ν⁻¹ * ν ^ (-(1 : ℝ) / 3)) *
              (|Real.log ν| + 1)) := by field_simp [hν0.ne']; ring
        _ = E₀ ^ 2 * (2 * duhamelConstK ^ 2 * E₀ ^ 2 * ν ^ (-(4 : ℝ) / 3) *
              (|Real.log ν| + 1)) := by rw [hν_pow]
        _ ≤ E₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left hfactor (sq_nonneg _)
        _ = E₀ ^ 2 := mul_one _
    have hu0_sq : ‖u_s 0‖ ^ 2 ≤ E₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu0 2
    linarith
  have hu_norm : ‖u_s t‖ ≤ 2 * E₀ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)
  have hu_inf : (eLpNorm (u_s t) ⊤ volume).toReal ≤ E₀ := by
    have hag := hsol.eLpNorm_u_s_top_sq_le ht.1
    have hpi : (2 * Real.pi)⁻¹ * (2 * E₀) * E₀ ≤ E₀ ^ 2 := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have hinv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi1
      calc (2 * Real.pi)⁻¹ * (2 * E₀) * E₀
          = Real.pi⁻¹ * E₀ ^ 2 := by field_simp [Real.pi_ne_zero]
        _ ≤ 1 * E₀ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = E₀ ^ 2 := one_mul _
    have hsq : (eLpNorm (u_s t) ⊤ volume).toReal ^ 2 ≤ E₀ ^ 2 :=
      hag.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hu_norm (by positivity)) hω0
        (norm_nonneg _) (by positivity)).trans hpi)
    exact (sq_le_sq₀ ENNReal.toReal_nonneg hE₀_pos.le).mp hsq
  exact ⟨hu_norm, hu_inf⟩

/-- Initial-data-only Reynolds-stress bootstrap via the Intermediate Value Theorem: smallness of
$\|u_s(0)\|_{L^2} + \|\omega(0)\|_{L^2}$ yields global bounds on `functionalA`, $\|u_s(t)\|_{L^2}$,
and $\|u_s(t)\|_{L^\infty}$ for all $t \ge 0$. -/
theorem uniform_shear_of_reynolds_stress {ν : ℝ} {hν0 : 0 < ν}
    {ω u_s : ℝ → StripL2} (hsol : IsPoiseuilleMildEnergySolution ν hν0 ω u_s)
    (hrey : SatisfiesShearReynoldsEnergy ν ω u_s)
    (hinit : ‖u_s 0‖ + ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν) :
    (∀ T : ℝ, 0 ≤ T →
      functionalA ν ω T ≤ 2 * duhamelConstK * transitionThreshold transitionEps0 ν) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u_s t‖ ≤ 2 * transitionThreshold transitionEps0 ν) ∧
    (∀ t : ℝ, 0 ≤ t →
      (eLpNorm (u_s t) ⊤ volume).toReal ≤ transitionThreshold transitionEps0 ν) := by
  set E₀ : ℝ := transitionThreshold transitionEps0 ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos transitionEps0_pos hν0
  have hK := duhamelConstK_pos
  have hω0 : ‖ω 0‖ ≤ E₀ := by linarith [norm_nonneg (u_s 0)]
  have hA_global : ∀ T : ℝ, 0 ≤ T → functionalA ν ω T ≤ 2 * duhamelConstK * E₀ := by
    intro T₁ hT₁
    by_contra hgt
    push Not at hgt
    have hmem : 2 * duhamelConstK * E₀ ∈ Set.Icc (functionalA ν ω 0) (functionalA ν ω T₁) := by
      rw [functionalA_zero]
      exact ⟨by positivity, hgt.le⟩
    obtain ⟨T, hT_mem, hT_eq⟩ :=
      intermediate_value_Icc hT₁ (continuousOn_functionalA hsol hT₁) hmem
    have hshears := shear_bounds_of_functionalA_le hsol hrey hinit hT_mem.1 hT_eq.le
    have hu_s_bd : ∀ τ ∈ Set.Icc 0 T,
        (eLpNorm (u_s (τ + 0)) ⊤ volume).toReal ≤ transitionEps0 * ν ^ ((2 : ℝ) / 3) :=
      fun τ hτ ↦ by
        rw [add_zero]
        exact (hshears τ hτ).2.trans (transitionThreshold_le transitionEps0_pos.le hν0)
    have hB_bd := functionalB_le hsol le_rfl hT_mem.1 hω0 hu_s_bd
    have hA_le : functionalA ν ω T ≤ (4 / 3) * duhamelConstK * E₀ := by
      rw [functionalA_def]
      exact hB_bd.trans (mul_le_mul_of_nonneg_left
        ((norm_projNonzeroL2_apply_le _).trans hω0) (by positivity))
    have hpos : 0 < duhamelConstK * E₀ := by positivity
    linarith
  refine ⟨hA_global, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (shear_bounds_of_functionalA_le hsol hrey hinit ht (hA_global t ht) t
      ⟨ht, le_rfl⟩).1
  · exact (shear_bounds_of_functionalA_le hsol hrey hinit ht (hA_global t ht) t
      ⟨ht, le_rfl⟩).2

/-- A priori enhanced dissipation estimate under `IsPoiseuilleMildEnergySolution`,
`SatisfiesShearReynoldsEnergy`, and initial smallness
$\|u_s(0)\|_{L^2} + \|\omega(0)\|_{L^2} \le \varepsilon_0 (1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$,
valid for all $\nu > 0$. -/
theorem apriori_enhancedDissipation_of_reynolds_stress :
    ∃ ε₀ C₁ c₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (ν : ℝ) (hν0 : 0 < ν),
        ∀ (ω u_s : ℝ → StripL2),
          IsPoiseuilleMildEnergySolution ν hν0 ω u_s →
          SatisfiesShearReynoldsEnergy ν ω u_s →
          ‖u_s 0‖ + ‖ω 0‖ ≤ ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) →
          ∀ t : ℝ, 0 ≤ t →
            ‖projNonzeroL2 (ω t)‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt ν * t) *
              ‖projNonzeroL2 (ω 0)‖ := by
  refine ⟨transitionEps0, transitionConstC1, transitionConstc1, transitionEps0_pos,
    transitionEps0_lt_one, transitionConstC1_pos, transitionConstc1_pos,
    fun ν hν0 ω u_s hsol hrey hinit t ht ↦ ?_⟩
  have hω0 : ‖ω 0‖ ≤ transitionThreshold transitionEps0 ν := by
    rw [transitionThreshold_def]; linarith [norm_nonneg (u_s 0)]
  have hboot := (uniform_shear_of_reynolds_stress hsol hrey hinit).2.2
  exact norm_projNonzeroL2_le_exp_of_uniform_shear hsol hω0
    (fun τ hτ ↦ (hboot τ hτ).trans (transitionThreshold_le transitionEps0_pos.le hν0)) ht

/-- The explicit pure-shear Gaussian heat solution satisfies `IsPoiseuilleMildEnergySolution`. -/
theorem isPoiseuilleMildEnergySolution_shearHeat {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    IsPoiseuilleMildEnergySolution ν hν (shearHeatVortL2 hν δ) (shearHeatVel1L2 hν δ) := by
  have hforce : ∀ τ : ℝ,
      stripNonlinearForcing (shearHeatVel1L2 hν δ τ) (shearHeatVortL2 hν δ τ) = 0 := fun τ ↦
    stripNonlinearForcing_of_projNonzeroL2_eq_zero (projNonzeroL2_shearHeatVortL2 hν δ τ)
  refine ⟨fun t _ ↦ ⟨projNonzeroL2_shearHeatVel1L2 hν δ t, memStripH1_shearHeatVel1L2 hν δ t, ?_⟩,
    fun T _ ↦ ?_, fun t _ ↦ ?_, fun s t hs hst ↦ ?_⟩
  · have hzero : projZeroL2 (shearHeatVortL2 hν δ t) = shearHeatVortL2 hν δ t := by
      have h := projZeroL2_add_projNonzeroL2 (shearHeatVortL2 hν δ t)
      rwa [projNonzeroL2_shearHeatVortL2, add_zero] at h
    rw [hzero, stripPartialY_shearHeatVel1L2_eq_neg_vort]
  · simp_rw [hforce]; exact integrableOn_zero
  · rw [projNonzeroL2_shearHeatVortL2, projNonzeroL2_shearHeatVortL2, duhamelMild_def]
    simp_rw [hforce, map_zero, integral_zero, add_zero]
  · refine ⟨(integrableOn_stripGradNormSq_shearHeatVortL2 hν δ s t).mono_set
      Set.Ioc_subset_Icc_self, ?_⟩
    have heq := norm_shearHeatVortL2_sq_add_two_nu_integral_grad_eq hν δ hs hst
    have hnn : 0 ≤ ∫ τ in s..t, stripGradNormSq (shearHeatVortL2 hν δ τ) :=
      intervalIntegral.integral_nonneg hst fun τ _ ↦ stripGradNormSq_nonneg _
    nlinarith

/-- The explicit pure-shear Gaussian heat solution satisfies `SatisfiesShearReynoldsEnergy`. -/
theorem satisfiesShearReynoldsEnergy_shearHeat {ν : ℝ} (hν : 0 < ν) (δ : ℝ) :
    SatisfiesShearReynoldsEnergy ν (shearHeatVortL2 hν δ) (shearHeatVel1L2 hν δ) := by
  intro t ht
  have hzero : ∫ τ in (0 : ℝ)..t,
      (stripPairLinfty (stripVelNonzeroX (shearHeatVortL2 hν δ τ))
        (stripVelNonzeroY (shearHeatVortL2 hν δ τ))).toReal ^ 2 *
        ‖projNonzeroL2 (shearHeatVortL2 hν δ τ)‖ ^ 2 = 0 := by
    simp only [projNonzeroL2_shearHeatVortL2, norm_zero, zero_pow two_ne_zero, mul_zero,
      intervalIntegral.integral_zero]
  rw [hzero, mul_zero, add_zero]
  exact norm_shearHeatVel1L2_sq_le hν δ ht

/-- Joint non-vacuity witness: for every $\nu \in (0, 1)$ and $\varepsilon_0 > 0$, there exists a
nontrivial classical global solution of the Poiseuille perturbation problem whose `StripL2` lifts
simultaneously satisfy `IsPoiseuilleMildEnergySolution`, `SatisfiesShearReynoldsEnergy`, the
initial smallness condition, and the uniform shear $L^\infty$ threshold bound. -/
theorem exists_nontrivial_transitionThreshold_solution {ν : ℝ} (hν0 : 0 < ν) (_hν1 : ν < 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ω ψ : ℝ → PeriodicStrip → ℝ) (u : ℝ → PeriodicStrip → ℝ × ℝ) (ωL2 u_sL2 : ℝ → StripL2),
      IsPoiseuillePerturbationSolution ν ω ψ u ∧
      (∀ t : ℝ, (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t) ∧
      (∀ t : ℝ, (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (u t z).1) ∧
      ωL2 0 ≠ 0 ∧ u_sL2 0 ≠ 0 ∧
      IsPoiseuilleMildEnergySolution ν hν0 ωL2 u_sL2 ∧
      SatisfiesShearReynoldsEnergy ν ωL2 u_sL2 ∧
      ‖u_sL2 0‖ + ‖ωL2 0‖ ≤ transitionThreshold ε₀ ν ∧
      ∀ t : ℝ, 0 ≤ t → (eLpNorm (u_sL2 t) ⊤ volume).toReal ≤ transitionThreshold ε₀ ν := by
  set c : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt (Real.pi / 2))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    exact Real.sqrt_pos.mpr (by positivity)
  set E₀ : ℝ := transitionThreshold ε₀ ν
  have hE₀_pos : 0 < E₀ := transitionThreshold_pos hε₀ hν0
  set δ : ℝ := E₀ / (2 * c)
  have hδ_pos : 0 < δ := by positivity
  have hu0_norm : ‖shearHeatVel1L2 hν0 δ 0‖ = E₀ / 2 := by
    have hsq : ‖shearHeatVel1L2 hν0 δ 0‖ ^ 2 = (E₀ / 2) ^ 2 := by
      rw [norm_shearHeatVel1L2_sq, heatScale_of_nonneg ν le_rfl]
      simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
      have hc2 : c ^ 2 = 2 * Real.pi * Real.sqrt (Real.pi / 2) :=
        Real.sq_sqrt (by positivity)
      dsimp only [δ]
      field_simp [hc_pos.ne']
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hω0_norm : ‖shearHeatVortL2 hν0 δ 0‖ = E₀ / 2 := by
    have hsq : ‖shearHeatVortL2 hν0 δ 0‖ ^ 2 = (E₀ / 2) ^ 2 := by
      rw [norm_shearHeatVortL2_sq, heatScale_of_nonneg ν le_rfl]
      simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
      have hc2 : c ^ 2 = 2 * Real.pi * Real.sqrt (Real.pi / 2) :=
        Real.sq_sqrt (by positivity)
      dsimp only [δ]
      field_simp [hc_pos.ne']
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsol := isPoiseuilleMildEnergySolution_shearHeat hν0 δ
  refine ⟨shearHeatVort ν δ, shearHeatStream ν δ, shearHeatVel ν δ,
    shearHeatVortL2 hν0 δ, shearHeatVel1L2 hν0 δ,
    isPoiseuillePerturbationSolution_shearHeat hν0 δ,
    fun t ↦ by rw [shearHeatVortL2_def]; exact (memLp_shearHeatVort hν0 δ t).coeFn_toLp,
    fun t ↦ by
      rw [shearHeatVel1L2_def]
      simpa only [shearHeatVel_def] using (memLp_shearHeatVel1 hν0 δ t).coeFn_toLp,
    norm_pos_iff.mp (norm_shearHeatVortL2_zero_pos hν0 hδ_pos.ne'),
    norm_pos_iff.mp (norm_shearHeatVel1L2_zero_pos hν0 hδ_pos.ne'),
    hsol, satisfiesShearReynoldsEnergy_shearHeat hν0 δ,
    by rw [hu0_norm, hω0_norm]; linarith,
    fun t ht ↦ ?_⟩
  have hut : ‖shearHeatVel1L2 hν0 δ t‖ ≤ E₀ / 2 := by
    rw [← hu0_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_shearHeatVel1L2_sq_le hν0 δ ht)
  have hag := hsol.eLpNorm_u_s_top_sq_le ht
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hsq : (eLpNorm (shearHeatVel1L2 hν0 δ t) ⊤ volume).toReal ^ 2 ≤ E₀ ^ 2 := by
    calc (eLpNorm (shearHeatVel1L2 hν0 δ t) ⊤ volume).toReal ^ 2
        ≤ (2 * Real.pi)⁻¹ * ‖shearHeatVel1L2 hν0 δ t‖ * ‖shearHeatVortL2 hν0 δ 0‖ := hag
      _ ≤ 1 * (E₀ / 2) * (E₀ / 2) := by
          rw [hω0_norm]
          have h1 : (2 * Real.pi)⁻¹ * ‖shearHeatVel1L2 hν0 δ t‖ ≤ 1 * (E₀ / 2) :=
            mul_le_mul hpi hut (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ E₀ ^ 2 := by nlinarith
  exact (sq_le_sq₀ ENNReal.toReal_nonneg hE₀_pos.le).mp hsq

end Papers.arxiv_2108_11602
