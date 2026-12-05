module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04992.KolmogorovSemigroup
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Laplace Resolvent `F_{λ,θ_s}`, Lemma 3.4, and Lemma 3.5

Formalization of the Laplace resolvent $F_{\lambda, \theta_s} \in \mathcal{C}$, Lemma 3.4, and
Lemma 3.5 in Jasińska–Kozitsky (`arXiv:2112.04992v1`, Section 3.3,
lines 1567–1663):

- **Laplace resolvent**:
  `resolventEvolvedObsC`, `resolventEvolvedObs`, `resolventEvolvedObs_mem_kolmogorovBanachSpace`,
  `resolventEvolvedObs_apply_integral`, `resolventEvolvedObs_pos`, `resolventEvolvedObs_le_inv`,
  `resolventEvolvedObs_lt_inv_of_lt_one`, `resolventEvolvedObs_empty_zero_measure_eq_inv`, and
  continuous age differentiability (`hasDerivWithinAt_resolventEvolvedObs_age`,
  `continuous_ageDeriv_resolventEvolvedObs`).
- **Lemma 3.4**:
  `kolmogorovL₁_resolventEvolvedObs`, `kolmogorovL₂_resolventEvolvedObs`,
  `kolmogorovL₃_resolventEvolvedObs`, `kolmogorovOp_resolventEvolvedObs`, and
  `kolmogorovOpResolventEvolvedObsBorel`.
- **Lemma 3.5**:
  `norm_smul_resolventEvolvedObs_sub_le`, `tendsto_smul_resolventEvolvedObs_atTop`,
  `tendsto_smul_kolmogorovOp_resolventEvolvedObs_eps`,
  `tendsto_smul_kolmogorovOp_resolventEvolvedObs_atTop`.

## Formalization Notes

- In `\label{Do8a}` (`arXiv:2112.04992v1`, line 1595), the authors assert
  $F_{\lambda, \theta_s}(\hat{\gamma}) < 1 / \lambda$ for all $\hat{\gamma} \in \widehat{\Gamma}$.
  Under Assumption `\label{Jass}` alone (`χ` locally finite), when `χ = 0` (or `χ(K) = 0` for the
  compact spatial support `K` of `θ`), $F_t^{\theta_s}(\varnothing) = 1$ for all $t \ge 0$, so
  $F_{\lambda, \theta_s}(\varnothing) = 1 / \lambda$
  (`resolventEvolvedObs_empty_zero_measure_eq_inv`).
  Sharp strict inequality `< 1 / λ` holds whenever `shiftedEvolvedObs ... 0 γ < 1`
  (`resolventEvolvedObs_lt_inv_of_lt_one`).
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction NNReal Topology

section LaplaceResolvent

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Resolvent element $F_{\lambda, \theta_s} = (\lambda - S_{\mathrm{obs}})^{-1} F^{\theta_s}$
inside the separable Banach space $\mathcal{C}$. -/
def resolventEvolvedObsC (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    ↥(kolmogorovBanachSpace V σ hm χ) :=
  (markovObsSemigroup V σ hm χ).resolvent lam hlam
    ⟨shiftedEvolvedObs V σ hm χ θ s 0, shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩

/-- Definitional unfolding of `resolventEvolvedObsC`. -/
theorem resolventEvolvedObsC_def (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    resolventEvolvedObsC V σ hm χ θ s hlam =
      (markovObsSemigroup V σ hm χ).resolvent lam hlam
        ⟨shiftedEvolvedObs V σ hm χ θ s 0,
          shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ := by rfl

/-- Laplace resolvent observable $F_{\lambda, \theta_s}$ inside
`BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    BoundedBorelMap (MarkedConfig V σ) ℝ :=
  (resolventEvolvedObsC V σ hm χ θ s hlam : BoundedBorelMap (MarkedConfig V σ) ℝ)

/-- Definitional unfolding of `resolventEvolvedObs`. -/
theorem resolventEvolvedObs_def (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    resolventEvolvedObs V σ hm χ θ s hlam =
      (resolventEvolvedObsC V σ hm χ θ s hlam : BoundedBorelMap (MarkedConfig V σ) ℝ) := by rfl

/-- Resolvent inclusion $F_{\lambda, \theta_s} \in \mathcal{C}$. -/
theorem resolventEvolvedObs_mem_kolmogorovBanachSpace (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    resolventEvolvedObs V σ hm χ θ s hlam ∈ kolmogorovBanachSpace V σ hm χ :=
  (resolventEvolvedObsC V σ hm χ θ s hlam).2

/-- Domain membership of $F_{\lambda, \theta_s}$ for the generator of `markovObsSemigroup`. -/
theorem resolventEvolvedObs_mem_generator_domain (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    resolventEvolvedObsC V σ hm χ θ s hlam ∈
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.domain :=
  (markovObsSemigroup V σ hm χ).resolvent_mem_domain lam hlam _

/-- Action of the generator of `markovObsSemigroup` on `resolventEvolvedObsC`. -/
theorem markovObsSemigroup_generator_resolventEvolvedObs_eq (θ : TestPotentialIdx) (s : ℝ≥0)
    {lam : ℝ} (hlam : 0 < lam) :
    (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator
        ⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact resolventEvolvedObs_mem_generator_domain V σ hm χ θ s hlam⟩ =
      lam • resolventEvolvedObsC V σ hm χ θ s hlam -
        ⟨shiftedEvolvedObs V σ hm χ θ s 0,
          shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ := by
  have hright :
      lam • resolventEvolvedObsC V σ hm χ θ s hlam -
        ((markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator
          ⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
            rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
            exact resolventEvolvedObs_mem_generator_domain V σ hm χ θ s hlam⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) =
      ⟨shiftedEvolvedObs V σ hm χ θ s 0,
        shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ :=
    (markovObsSemigroup V σ hm χ).resolventRightInv lam hlam _
  rw [← hright, sub_sub_cancel]

private lemma markovObsSemigroup_realOperator_shiftedEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0)
    (t : ℝ) :
    (((markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.realOperator t
        ⟨shiftedEvolvedObs V σ hm χ θ s 0,
          shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ :
        ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) =
      shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change (markovObsSemigroup V σ hm χ (Real.toNNReal t) _ : BoundedBorelMap (MarkedConfig V σ) ℝ) =
    _
  rw [markovObsSemigroup_apply, markovBorelOp_shiftedEvolvedObs_zero]

private lemma integrableOn_exp_smul_shiftedEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦
        Real.exp (-(lam * t)) • shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t))
      (Set.Ioi 0) := by
  let x : ↥(kolmogorovBanachSpace V σ hm χ) :=
    ⟨shiftedEvolvedObs V σ hm χ θ s 0, shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩
  have h0 :=
    (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      (markovObsSemigroup V σ hm χ).hasGrowthBound lam (by simpa using hlam) x
  have h1 := ((kolmogorovBanachSpace V σ hm χ).subtypeL).integrable_comp h0
  refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.map_smul, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [markovObsSemigroup_realOperator_shiftedEvolvedObs]

/-- Bochner integral representation of $F_{\lambda, \theta_s}$ in
`BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
theorem resolventEvolvedObs_eq_integral (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    resolventEvolvedObs V σ hm χ θ s hlam =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) • shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) := by
  let x : ↥(kolmogorovBanachSpace V σ hm χ) :=
    ⟨shiftedEvolvedObs V σ hm χ θ s 0, shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩
  have hint :=
    (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      (markovObsSemigroup V σ hm χ).hasGrowthBound lam (by simpa using hlam) x
  have hcomm := ((kolmogorovBanachSpace V σ hm χ).subtypeL).integral_comp_comm hint
  rw [resolventEvolvedObs_def, resolventEvolvedObsC_def,
    TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
  change (kolmogorovBanachSpace V σ hm χ).subtypeL _ = _
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [ContinuousLinearMap.map_smul, Submodule.coe_subtypeL, Submodule.coe_subtype]
  rw [markovObsSemigroup_realOperator_shiftedEvolvedObs V σ hm χ θ s t]

/-- Integrability on `(0, ∞)` of `t ↦ exp(-(λ t)) * F_t^{θ_s}(γ)`. -/
theorem integrableOn_exp_mul_shiftedEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    IntegrableOn (fun t : ℝ ↦
        Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ)
      (Set.Ioi 0) := by
  have h := (BoundedBorelMap.evalCLM (X := MarkedConfig V σ) (E := ℝ) γ).integrable_comp
    (integrableOn_exp_smul_shiftedEvolvedObs V σ hm χ θ s hlam)
  refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [BoundedBorelMap.evalCLM_apply, smul_eq_mul]

/-- Pointwise Laplace-integral formula for $F_{\lambda, \theta_s}(\hat{\gamma})$.
-/
theorem resolventEvolvedObs_apply_integral (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    resolventEvolvedObs V σ hm χ θ s hlam γ =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ := by
  have hint := integrableOn_exp_smul_shiftedEvolvedObs V σ hm χ θ s hlam
  have hcomm := (BoundedBorelMap.evalCLM (X := MarkedConfig V σ) (E := ℝ) γ).integral_comp_comm hint
  rw [resolventEvolvedObs_eq_integral, ← BoundedBorelMap.evalCLM_apply γ, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [BoundedBorelMap.evalCLM_apply, smul_eq_mul]

/-- Resolvent operator-norm bound $\|F_{\lambda, \theta_s}\| \le 1 / \lambda$. -/
theorem norm_resolventEvolvedObs_le (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventEvolvedObs V σ hm χ θ s hlam‖ ≤ 1 / lam := by
  let x : ↥(kolmogorovBanachSpace V σ hm χ) :=
    ⟨shiftedEvolvedObs V σ hm χ θ s 0, shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩
  have hx_norm : ‖x‖ ≤ 1 := by
    change ‖shiftedEvolvedObs V σ hm χ θ s 0‖ ≤ 1
    refine (BoundedBorelMap.norm_le zero_le_one).mpr fun γ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ s 0 γ)]
    exact shiftedEvolvedObs_le_one V σ hm χ θ s 0 γ
  have hres := ((markovObsSemigroup V σ hm χ).resolvent lam hlam).le_opNorm x
  have hop := (markovObsSemigroup V σ hm χ).resolvent_norm_le lam hlam
  change ‖resolventEvolvedObsC V σ hm χ θ s hlam‖ ≤ 1 / lam
  calc ‖(markovObsSemigroup V σ hm χ).resolvent lam hlam x‖
      ≤ ‖(markovObsSemigroup V σ hm χ).resolvent lam hlam‖ * ‖x‖ := hres
    _ ≤ (1 / lam) * 1 := mul_le_mul hop hx_norm (norm_nonneg _) (by positivity)
    _ = 1 / lam := mul_one _

/-- Strict positivity $0 < F_{\lambda, \theta_s}(\hat{\gamma})$. -/
theorem resolventEvolvedObs_pos (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam)
    (γ : MarkedConfig V σ) :
    0 < resolventEvolvedObs V σ hm χ θ s hlam γ := by
  rw [resolventEvolvedObs_apply_integral]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)).mpr ?_
  · exact Filter.Eventually.of_forall fun t ↦
      mul_nonneg (Real.exp_pos _).le (shiftedEvolvedObs_pos V σ hm χ θ s _ γ).le
  · have hsup : Function.support (fun t : ℝ ↦
        Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ) =
        Set.univ := by
      ext t; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (mul_pos (Real.exp_pos _) (shiftedEvolvedObs_pos V σ hm χ θ s _ γ)).ne'
    rw [hsup, Set.univ_inter, Real.volume_Ioi]; simp

/-- Upper bound $F_{\lambda, \theta_s}(\hat{\gamma}) \le 1 / \lambda$ (repaired `\label{Do8a}`).
-/
theorem resolventEvolvedObs_le_inv (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam)
    (γ : MarkedConfig V σ) :
    resolventEvolvedObs V σ hm χ θ s hlam γ ≤ 1 / lam := by
  rw [resolventEvolvedObs_apply_integral]
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hmono := setIntegral_mono_on (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)
    hbase measurableSet_Ioi fun t _ ↦
      mul_le_of_le_one_right (Real.exp_pos _).le (shiftedEvolvedObs_le_one V σ hm χ θ s _ γ)
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam
  exact hmono.trans_eq hval

/-- Conditional strict upper bound $F_{\lambda, \theta_s}(\hat{\gamma}) < 1 / \lambda$ whenever
$F^{\theta_s}(\hat{\gamma}) < 1$. -/
theorem resolventEvolvedObs_lt_inv_of_lt_one (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) {γ : MarkedConfig V σ}
    (hlt : shiftedEvolvedObs V σ hm χ θ s 0 γ < 1) :
    resolventEvolvedObs V σ hm χ θ s hlam γ < 1 / lam := by
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam
  let d : ℝ → ℝ := fun t ↦
    Real.exp (-(lam * t)) * (1 - shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ)
  have hd_eq : d = fun t ↦ Real.exp (-(lam * t)) -
      Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ := by
    ext t; ring
  have hd_int : IntegrableOn d (Set.Ioi 0) := by
    rw [hd_eq]; exact hbase.sub (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)
  have hd_cont : Continuous d :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (continuous_const.sub (((BoundedBorelMap.evalCLM γ).continuous.comp
        ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
          fun t ↦ BoundedBorelMap.evalCLM_apply γ _))
  have hd_pos0 : 0 < d 0 := by
    dsimp [d]; rw [Real.toNNReal_zero]; exact mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hd_cont.continuousAt (d 0 / 2)
    (half_pos hd_pos0)
  have hsub_sup : Set.Ioo (0 : ℝ) δ ⊆ Function.support d ∩ Set.Ioi 0 := fun t ht ↦ by
    have hlt_ball : |d t - d 0| < d 0 / 2 := by
      simpa [Real.dist_eq, sub_zero, abs_of_pos ht.1] using hδ_spec (by
        simpa [Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2)
    have hgt : d 0 / 2 < d t := by linarith [(abs_lt.mp hlt_ball).1]
    exact ⟨Function.mem_support.mpr (by linarith), ht.1⟩
  have hvol_pos : 0 < volume (Function.support d ∩ Set.Ioi 0) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub_sup)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  have hd_pos_int : 0 < ∫ t in Set.Ioi (0 : ℝ), d t :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (shiftedEvolvedObs_le_one V σ hm χ θ s _ γ)))
      hd_int).mpr hvol_pos
  have hsub_int : ∫ t in Set.Ioi (0 : ℝ), d t =
      1 / lam - resolventEvolvedObs V σ hm χ θ s hlam γ := by
    rw [hd_eq, integral_sub hbase (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ),
      hval, resolventEvolvedObs_apply_integral]
  linarith

/-- Erratum counterexample to strict upper bound `< 1 / λ` in `\label{Do8a}`: when `χ = 0` and
`γ = ∅`, `F_{\lambda, \theta_s}(\varnothing) = 1 / \lambda`. -/
theorem resolventEvolvedObs_empty_zero_measure_eq_inv (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    resolventEvolvedObs V σ hm (0 : Measure X) θ s hlam (∅ : MarkedConfig V σ) = 1 / lam := by
  rw [resolventEvolvedObs_apply_integral]
  have h1 : ∀ t : ℝ, shiftedEvolvedObs V σ hm (0 : Measure X) θ s (Real.toNNReal t)
      (∅ : MarkedConfig V σ) = 1 := fun t ↦ by
    rw [shiftedEvolvedObs_eval, markedSum_empty, neg_zero, Real.exp_zero, mul_one]
    simp
  simp_rw [h1, mul_one]
  simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam

end LaplaceResolvent

/-! ### Age-differentiability of `F_{λ,θ_s}` and Lemma 3.4 -/

section PotentialHelpers

variable {X : Type*} [TopologicalSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ}

private lemma exists_isCompact_support_evolvedPotential_uniform (hm : IsDepartureRate m)
    (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α : ℝ≥0,
      evolvedPotential V.toSpatialTestSeq σ m θ r x α = 0 := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  exact ⟨K, hK, fun r x hx α ↦ le_antisymm
    ((evolvedPotential_le_testPotentialG_zero V.toSpatialTestSeq σ hm θ r x α).trans
      (le_of_eq (hsupp x hx 0)))
    (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ r x α)⟩

private lemma abs_ageDeriv_evolvedPotential_le_const (hm : IsDepartureRate m)
    (θ : TestPotentialIdx) (r : ℝ≥0) (x : X) (α : ℝ≥0) :
    |ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ r x) α| ≤
      (potentialTermCount θ : ℝ) * Real.exp (potentialTermCount θ) *
        (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) := by
  have h1 : 0 ≤ σ.upper * markTestUDerivConst + 2 * departureUpperBound hm := by
    have := upper_pos σ; have := markTestUDerivConst_pos; have := departureUpperBound_pos hm
    positivity
  have h2 := mul_le_mul_of_nonneg_right
    (evolvedPotential_le_potentialTermCount V.toSpatialTestSeq σ hm θ r x α)
    (Real.exp_pos (potentialTermCount θ)).le
  exact (abs_ageDeriv_evolvedPotential_le V.toSpatialTestSeq σ hm θ r x α).trans
    (mul_le_mul_of_nonneg_right h2 h1)

private lemma continuous_ageDeriv_evolvedPotential_local (hm : IsDepartureRate m)
    (θ : TestPotentialIdx) :
    Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦
      ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ q.1 q.2.1) q.2.2 := by
  rw [show (fun q : ℝ≥0 × X × ℝ≥0 ↦
        ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ q.1 q.2.1) q.2.2) =
      fun q ↦ -(ageDeriv (testPotentialTheta V.toSpatialTestSeq σ θ q.2.1) (q.2.2 + q.1) *
          survivalFactor m q.1 q.2.1 q.2.2 +
          (m q.2.1 q.2.2 - m q.2.1 (q.2.2 + q.1)) *
            evolvedTheta V.toSpatialTestSeq σ m θ q.1 q.2.1 q.2.2) /
        (1 + evolvedTheta V.toSpatialTestSeq σ m θ q.1 q.2.1 q.2.2) by
    ext q; rw [ageDeriv_evolvedPotential V.toSpatialTestSeq σ hm θ,
      ageDeriv_evolvedTheta V.toSpatialTestSeq σ hm θ]]
  let q1 : ℝ≥0 × X × ℝ≥0 → X × ℝ≥0 := fun q ↦ (q.2.1, q.2.2)
  let q2 : ℝ≥0 × X × ℝ≥0 → X × ℝ≥0 := fun q ↦ (q.2.1, q.2.2 + q.1)
  have hq1 : Continuous q1 := (continuous_fst.comp continuous_snd).prodMk
    (continuous_snd.comp continuous_snd)
  have hq2 : Continuous q2 := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).add continuous_fst)
  have hp1 : Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦
      (q.2.1, CompactAge.ofNNReal (q.2.2 + q.1)) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_ofNNReal_compactAge.comp ((continuous_snd.comp continuous_snd).add
        continuous_fst))
  have h_th' : Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦
      ageDeriv (testPotentialTheta V.toSpatialTestSeq σ θ q.2.1) (q.2.2 + q.1) := by
    simp_rw [ageDeriv_testPotentialTheta]
    exact ((continuous_ageDeriv_testPotentialG_compactAge V.toSpatialTestSeq σ θ).comp hp1).neg.mul
      (Real.continuous_exp.comp
        ((continuous_testPotentialG_compactAge V.toSpatialTestSeq σ θ).comp hp1).neg)
  have h_q : Continuous fun q : ℝ≥0 × X × ℝ≥0 ↦ survivalFactor m q.1 q.2.1 q.2.2 := by
    simp_rw [survivalFactor_def]
    exact Real.continuous_exp.comp (((continuous_cumHazard hm).comp hq1).sub
      ((continuous_cumHazard hm).comp hq2))
  exact (((h_th'.mul h_q).add (((hm.continuous.comp hq1).sub
    (hm.continuous.comp hq2)).mul
      (continuous_evolvedTheta V.toSpatialTestSeq σ hm θ))).neg).div
    (continuous_const.add (continuous_evolvedTheta V.toSpatialTestSeq σ hm θ))
    fun q ↦ (one_add_evolvedTheta_pos V.toSpatialTestSeq σ hm θ q.1 q.2.1 q.2.2).ne'

private lemma continuous_finset_sum_local {α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset α) {ι : Type*} [TopologicalSpace ι] (f : α → ι → β)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrableOn_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {A : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    ∑ i ∈ s, ∫ t in A, f i t = ∫ t in A, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s')
    have hs'_int := integrableOn_finset_sum_local s' f fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), integral_add ha_int hs'_int]

end PotentialHelpers

section Lemma3_4

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)

private lemma shiftedEvolvedObs_markedInsert (θ : TestPotentialIdx) (s r : ℝ≥0) (x : X)
    (β : ℝ≥0) (γ₀ : MarkedConfig V σ) :
    shiftedEvolvedObs V σ hm χ θ s r (markedInsert x β γ₀) =
      shiftedEvolvedObs V σ hm χ θ s r γ₀ *
        Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x β) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential_uniform V σ hm θ
  rw [shiftedEvolvedObs_apply, shiftedEvolvedObs_apply, evolvedObs_apply, evolvedObs_apply,
    evolvedObsFun_def, evolvedObsFun_def,
    markedSum_markedInsert_of_support_subset_compact x β γ₀ hK (hsupp (r + s)),
    neg_add, Real.exp_add]
  ring

private lemma shiftedEvolvedObs_markedErase_of_not_mem (θ : TestPotentialIdx) (s r : ℝ≥0)
    {K : Set X} (hsupp : ∀ q : ℝ≥0, ∀ y ∉ K, ∀ α : ℝ≥0,
      evolvedPotential V.toSpatialTestSeq σ m θ q y α = 0)
    {x : X} (hx : x ∉ K) (α : ℝ≥0) (γ : MarkedConfig V σ) (hK : IsCompact K) :
    shiftedEvolvedObs V σ hm χ θ s r (markedErase x α γ) =
      shiftedEvolvedObs V σ hm χ θ s r γ := by
  rw [shiftedEvolvedObs_apply, shiftedEvolvedObs_apply, evolvedObs_apply, evolvedObs_apply,
    evolvedObsFun_def, evolvedObsFun_def]
  congr 2; congr 1
  by_cases hmem : α ∈ (γ.marks x).ages
  · rw [markedSum_markedErase_of_support_subset_compact hmem hK (hsupp (r + s)),
      hsupp (r + s) x hx α, sub_zero]
  · have her : markedErase x α γ = γ := by
      ext y; by_cases hy : y = x
      · subst hy; simp [Multiset.erase_of_notMem hmem]
      · simp [hy]
    rw [her]

private lemma hasDerivWithinAt_shiftedEvolvedObs_markedInsert (θ : TestPotentialIdx) (s r : ℝ≥0)
    (γ₀ : MarkedConfig V σ) (x : X) (β : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ ↦ shiftedEvolvedObs V σ hm χ θ s r (markedInsert x (Real.toNNReal u) γ₀))
      (shiftedEvolvedObs V σ hm χ θ s r γ₀ *
        (-ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x) β *
          Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x β)))
      (Set.Ici 0) (β : ℝ) := by
  have hpot := hasDerivWithinAt_evolvedPotential_age V.toSpatialTestSeq σ hm θ (r + s) x β
  rw [← ageDeriv_evolvedPotential V.toSpatialTestSeq σ hm θ (r + s) x β] at hpot
  refine ((hpot.neg.exp.const_mul (shiftedEvolvedObs V σ hm χ θ s r γ₀)).congr_of_eventuallyEq
    ?_ ?_).congr_deriv ?_
  · filter_upwards [self_mem_nhdsWithin] with u _
    simp only [Pi.neg_apply, shiftedEvolvedObs_markedInsert]
  · simp only [Pi.neg_apply, Real.toNNReal_coe, shiftedEvolvedObs_markedInsert]
  · simp only [Pi.neg_apply, Real.toNNReal_coe]; ring

private lemma ageDeriv_shiftedEvolvedObs_markedInsert (θ : TestPotentialIdx) (s r : ℝ≥0)
    (γ₀ : MarkedConfig V σ) (x : X) (β : ℝ≥0) :
    ageDeriv (fun α ↦ shiftedEvolvedObs V σ hm χ θ s r (markedInsert x α γ₀)) β =
      shiftedEvolvedObs V σ hm χ θ s r γ₀ *
        (-ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x) β *
          Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x β)) := by
  rw [ageDeriv_def]
  exact (hasDerivWithinAt_shiftedEvolvedObs_markedInsert V σ hm χ θ s r γ₀ x β).derivWithin
    (uniqueDiffOn_Ici 0 (β : ℝ) β.coe_nonneg)

variable [IsFiniteMeasureOnCompacts χ]

private lemma abs_ageDeriv_shiftedEvolvedObs_markedInsert_le (θ : TestPotentialIdx) (s r : ℝ≥0)
    (γ₀ : MarkedConfig V σ) (x : X) (β : ℝ≥0) :
    |ageDeriv (fun α ↦ shiftedEvolvedObs V σ hm χ θ s r (markedInsert x α γ₀)) β| ≤
      (potentialTermCount θ : ℝ) * Real.exp (potentialTermCount θ) *
        (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) := by
  rw [ageDeriv_shiftedEvolvedObs_markedInsert, abs_mul, abs_mul, abs_neg,
    abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ s r γ₀), abs_of_pos (Real.exp_pos _)]
  have hc1 : shiftedEvolvedObs V σ hm χ θ s r γ₀ ≤ 1 :=
    shiftedEvolvedObs_le_one V σ hm χ θ s r γ₀
  have hc2 : Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x β) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (evolvedPotential_nonneg V.toSpatialTestSeq σ hm θ (r + s) x β))
  have hc3 := abs_ageDeriv_evolvedPotential_le_const V σ hm θ (r + s) x β
  calc shiftedEvolvedObs V σ hm χ θ s r γ₀ *
        (|ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x) β| *
          Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x β))
      ≤ 1 * (|ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x) β| * 1) :=
        mul_le_mul hc1 (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)) (by positivity) zero_le_one
    _ = |ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (r + s) x) β| := by ring
    _ ≤ _ := hc3

/-- Continuous age differentiability of `α ↦ F_{λ,θ_s}(γ₀ ∪ (x, α))` on `[0, ∞)`
(right before Lemma 3.4, `arXiv:2112.04992v1`, line 1598). -/
theorem hasDerivWithinAt_resolventEvolvedObs_age (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ₀ : MarkedConfig V σ) (x : X) (α : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ ↦
        resolventEvolvedObs V σ hm χ θ s hlam (markedInsert x (Real.toNNReal u) γ₀))
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ageDeriv (fun β ↦
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x β γ₀)) α)
      (Set.Ici 0) (α : ℝ) := by
  let D : ℝ := (potentialTermCount θ : ℝ) * Real.exp (potentialTermCount θ) *
    (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm)
  have hD_nn : 0 ≤ D := by
    have := upper_pos σ; have := markTestUDerivConst_pos; have := departureUpperBound_pos hm
    dsimp [D]; positivity
  let ψ : ℝ → ℝ → ℝ := fun t u ↦
    shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x (Real.toNNReal u) γ₀)
  have hderiv_ψ : ∀ (t : ℝ) (β : ℝ≥0), HasDerivWithinAt (ψ t)
      (ageDeriv (fun δ ↦
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x δ γ₀)) β)
      (Set.Ici 0) (β : ℝ) := fun t β ↦ by
    rw [ageDeriv_shiftedEvolvedObs_markedInsert]
    exact hasDerivWithinAt_shiftedEvolvedObs_markedInsert V σ hm χ θ s (Real.toNNReal t) γ₀ x β
  have hmvt : ∀ (t u : ℝ), 0 ≤ u → |ψ t u - ψ t (α : ℝ)| ≤ D * |u - (α : ℝ)| := fun t u hu ↦ by
    have hderiv_all : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (ψ t)
        (ageDeriv (fun δ ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
          (markedInsert x δ γ₀)) (Real.toNNReal r)) (Set.Ici 0) r := fun r (hr : 0 ≤ r) ↦ by
      have h := hderiv_ψ t (Real.toNNReal r)
      rwa [Real.coe_toNNReal r hr] at h
    have hbd : ∀ r ∈ Set.Ici (0 : ℝ),
        ‖ageDeriv (fun δ ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
          (markedInsert x δ γ₀)) (Real.toNNReal r)‖ ≤ D := fun r _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ageDeriv_shiftedEvolvedObs_markedInsert_le V σ hm χ θ s (Real.toNNReal t) γ₀ x _
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_all hbd
        α.coe_nonneg hu
  have hres_eq : ∀ u : ℝ,
      resolventEvolvedObs V σ hm χ θ s hlam (markedInsert x (Real.toNNReal u) γ₀) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * ψ t u := fun u ↦
    resolventEvolvedObs_apply_integral V σ hm χ θ s hlam (markedInsert x (Real.toNNReal u) γ₀)
  have hslope_eq : ∀ u : ℝ,
      slope (fun r ↦ resolventEvolvedObs V σ hm χ θ s hlam
          (markedInsert x (Real.toNNReal r) γ₀)) (α : ℝ) u =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * slope (ψ t) (α : ℝ) u := fun u ↦ by
    rw [slope_def_field, hres_eq u, hres_eq (α : ℝ), div_eq_inv_mul]
    have h1 := integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam
      (markedInsert x (Real.toNNReal u) γ₀)
    have h2 := integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam
      (markedInsert x (Real.toNNReal (α : ℝ)) γ₀)
    rw [← integral_sub h1 h2, ← smul_eq_mul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [ψ, slope_def_field, smul_eq_mul]; ring
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcongr : Filter.Tendsto (fun u : ℝ ↦
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * slope (ψ t) (α : ℝ) u)
      (𝓝[(Set.Ici (0 : ℝ)) \ {(α : ℝ)}] (α : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ageDeriv (fun β ↦
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x β γ₀)) α)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * D) ?_ ?_ ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun u _ ↦ ?_
      have h1 := (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam
        (markedInsert x (Real.toNNReal u) γ₀)).aestronglyMeasurable
      have h2 := (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam
        (markedInsert x (Real.toNNReal (α : ℝ)) γ₀)).aestronglyMeasurable
      have hfn : (fun t : ℝ ↦ Real.exp (-(lam * t)) * slope (ψ t) (α : ℝ) u) =
          fun t ↦ (u - (α : ℝ))⁻¹ • (Real.exp (-(lam * t)) * ψ t u -
            Real.exp (-(lam * t)) * ψ t (α : ℝ)) := by
        ext t; simp only [ψ, slope_def_field, smul_eq_mul]; ring
      rw [hfn]
      exact (h1.sub h2).const_smul (u - (α : ℝ))⁻¹
    · refine eventually_nhdsWithin_of_forall fun u hu ↦ Filter.Eventually.of_forall fun t ↦ ?_
      have hne : u - (α : ℝ) ≠ 0 := sub_ne_zero.mpr hu.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), slope_def_field, abs_div]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (div_le_iff₀ (abs_pos.mpr hne)).mpr (hmvt t u hu.1)
    · have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
        simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
      exact hbase.mul_const D
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hlim := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv_ψ t α)
      simpa using tendsto_const_nhds.mul hlim
  exact hcongr.congr fun u ↦ (hslope_eq u).symm

/-- Age-derivative formula for `resolventEvolvedObs`. -/
theorem ageDeriv_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam)
    (γ₀ : MarkedConfig V σ) (x : X) (α : ℝ≥0) :
    ageDeriv (fun β ↦ resolventEvolvedObs V σ hm χ θ s hlam (markedInsert x β γ₀)) α =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ageDeriv (fun β ↦
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x β γ₀)) α := by
  rw [ageDeriv_def]
  exact (hasDerivWithinAt_resolventEvolvedObs_age V σ hm χ θ s hlam γ₀ x α).derivWithin
    (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)

/-- Continuity of the age derivative of `F_{λ,θ_s}(γ₀ ∪ (x, α))` with respect to `α ∈ ℝ≥0`
(continuous differentiability remark before Lemma 3.4, `arXiv:2112.04992v1`, line 1598). -/
theorem continuous_ageDeriv_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ₀ : MarkedConfig V σ) (x : X) :
    Continuous fun α : ℝ≥0 ↦
      ageDeriv (fun β ↦ resolventEvolvedObs V σ hm χ θ s hlam (markedInsert x β γ₀)) α := by
  simp_rw [ageDeriv_resolventEvolvedObs]
  let D : ℝ := (potentialTermCount θ : ℝ) * Real.exp (potentialTermCount θ) *
    (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm)
  refine continuous_of_dominated (bound := fun t : ℝ ↦ Real.exp (-(lam * t)) * D)
    (F := fun α t ↦ Real.exp (-(lam * t)) *
      ageDeriv (fun β ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x β γ₀)) α)
    ?_ ?_ ?_ ?_
  · intro α
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lam * t)) *
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ₀ *
          (-ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x) α *
            Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        ((((BoundedBorelMap.evalCLM γ₀).continuous.comp
          ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
            fun t ↦ BoundedBorelMap.evalCLM_apply γ₀ _).mul
          (((continuous_ageDeriv_evolvedPotential_local V σ hm θ).comp
            ((continuous_real_toNNReal.add continuous_const).prodMk
              (continuous_const.prodMk continuous_const))).neg.mul
            (Real.continuous_exp.comp ((continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
              ((continuous_real_toNNReal.add continuous_const).prodMk
                (continuous_const.prodMk continuous_const))).neg)))
    refine hcont.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [← ageDeriv_shiftedEvolvedObs_markedInsert]
  · intro α; refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (abs_ageDeriv_shiftedEvolvedObs_markedInsert_le V σ hm χ θ s (Real.toNNReal t) γ₀ x α)
      (Real.exp_pos _).le
  · have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
    exact hbase.mul_const D
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp_rw [ageDeriv_shiftedEvolvedObs_markedInsert]
    have hpot_c : Continuous fun α : ℝ≥0 ↦
        evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α :=
      (continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have had_c : Continuous fun α : ℝ≥0 ↦
        ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x) α :=
      (continuous_ageDeriv_evolvedPotential_local V σ hm θ).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact continuous_const.mul (continuous_const.mul
      (had_c.neg.mul (Real.continuous_exp.comp hpot_c.neg)))

private lemma integrableOn_exp_mul_ageDeriv_shifted (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ₀ : MarkedConfig V σ) (x : X) (α : ℝ≥0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        ageDeriv (fun β ↦
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x β γ₀)) α)
      (Set.Ioi 0) := by
  let D : ℝ := (potentialTermCount θ : ℝ) * Real.exp (potentialTermCount θ) *
    (σ.upper * markTestUDerivConst + 2 * departureUpperBound hm)
  have hbase0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hbase := hbase0.mul_const D
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lam * t)) *
      (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ₀ *
        (-ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x) α *
          Real.exp (-evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      ((((BoundedBorelMap.evalCLM γ₀).continuous.comp
        ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
          fun t ↦ BoundedBorelMap.evalCLM_apply γ₀ _).mul
        (((continuous_ageDeriv_evolvedPotential_local V σ hm θ).comp
          ((continuous_real_toNNReal.add continuous_const).prodMk
            (continuous_const.prodMk continuous_const))).neg.mul
          (Real.continuous_exp.comp ((continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
            ((continuous_real_toNNReal.add continuous_const).prodMk
              (continuous_const.prodMk continuous_const))).neg)))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
      ageDeriv (fun β ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x β γ₀)) α)
      (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [← ageDeriv_shiftedEvolvedObs_markedInsert])
  refine hbase.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (abs_ageDeriv_shiftedEvolvedObs_markedInsert_le V σ hm χ θ s (Real.toNNReal t) γ₀ x α)
    (Real.exp_pos _).le

private lemma integrableOn_multiset_exp_mul {c : Multiset ℝ≥0} {h : ℝ → ℝ≥0 → ℝ} {lam : ℝ}
    (hint : ∀ α ∈ c, IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * h t α) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ (c.map fun α ↦ Real.exp (-(lam * t)) * h t α).sum)
      (Set.Ioi 0) := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hint a (Multiset.mem_cons_self a s)).add
      (ih fun α hα ↦ hint α (Multiset.mem_cons_of_mem hα))

private lemma integral_multiset_sum_comm {c : Multiset ℝ≥0} {h : ℝ → ℝ≥0 → ℝ} {lam : ℝ}
    (hint : ∀ α ∈ c, IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * h t α) (Set.Ioi 0)) :
    (c.map fun α ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * h t α).sum =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (c.map (h t)).sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
    have ha := hint a (Multiset.mem_cons_self a s)
    have hs : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * (s.map (h t)).sum) (Set.Ioi 0) := by
      have hsub : (fun t : ℝ ↦ Real.exp (-(lam * t)) * (s.map (h t)).sum) =
          fun t ↦ (s.map fun α ↦ Real.exp (-(lam * t)) * h t α).sum := by
        ext t; exact Multiset.sum_map_mul_left.symm
      rw [hsub]
      exact integrableOn_multiset_exp_mul fun α hα ↦ hint α (Multiset.mem_cons_of_mem hα)
    rw [ih (fun α hα ↦ hint α (Multiset.mem_cons_of_mem hα)), integral_add ha hs]

/-- Commutation of $L_1$ with the Laplace resolvent integral. -/
theorem kolmogorovL₁_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovL₁ (resolventEvolvedObs V σ hm χ θ s hlam) γ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential_uniform V σ hm θ
  have hsupp_res : ∀ x ∉ K, ∀ α : ℝ≥0,
      ageDeriv (fun β ↦ resolventEvolvedObs V σ hm χ θ s hlam
        (markedInsert x β (markedErase x α γ))) α = 0 := fun x hx α ↦ by
    have hconst : ∀ β : ℝ≥0,
        resolventEvolvedObs V σ hm χ θ s hlam (markedInsert x β (markedErase x α γ)) =
          resolventEvolvedObs V σ hm χ θ s hlam γ := fun β ↦ by
      rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [shiftedEvolvedObs_markedInsert, hsupp _ x hx β, neg_zero, Real.exp_zero, mul_one,
        shiftedEvolvedObs_markedErase_of_not_mem V σ hm χ θ s (Real.toNNReal t) hsupp hx α γ hK]
    simp_rw [ageDeriv_def, hconst]; simp
  have hsupp_t : ∀ t : ℝ, ∀ x ∉ K, ∀ α : ℝ≥0,
      ageDeriv (fun β ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
        (markedInsert x β (markedErase x α γ))) α = 0 := fun t x hx α ↦ by
    rw [ageDeriv_shiftedEvolvedObs_markedInsert,
      ageDeriv_evolvedPotential V.toSpatialTestSeq σ hm θ _ x α,
      ageDeriv_evolvedTheta V.toSpatialTestSeq σ hm θ]
    have hx_th : evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α = 0 := by
      have h0 := hsupp (Real.toNNReal t + s) x hx α
      have hexp := exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ (Real.toNNReal t + s) x α
      rw [h0, neg_zero, Real.exp_zero] at hexp; linarith
    have hx_th' : ageDeriv (testPotentialTheta V.toSpatialTestSeq σ θ x)
        (α + (Real.toNNReal t + s)) = 0 := by
      have hconst : ∀ β : ℝ≥0, testPotentialTheta V.toSpatialTestSeq σ θ x β = 0 := fun β ↦ by
        have h0 := hsupp 0 x hx β
        rw [evolvedPotential_zero] at h0
        simp [testPotentialTheta_def, h0]
      simp [ageDeriv_def, hconst]
    simp [hx_th, hx_th']
  rw [kolmogorovL₁_def, markedSum_eq_sum_of_support_subset_compact γ hK hsupp_res]
  simp_rw [ageDeriv_resolventEvolvedObs V σ hm χ θ s hlam]
  have hint : ∀ x ∈ (γ.locallyFinite hK).toFinset,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        ((γ.marks x).ages.map (fun α ↦ ageDeriv (fun β ↦
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
            (markedInsert x β (markedErase x α γ))) α)).sum) (Set.Ioi 0) := fun x _ ↦ by
    have hrew : (fun t : ℝ ↦ Real.exp (-(lam * t)) * ((γ.marks x).ages.map (fun α ↦
          ageDeriv (fun β ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
            (markedInsert x β (markedErase x α γ))) α)).sum) =
        fun t ↦ ((γ.marks x).ages.map fun α ↦ Real.exp (-(lam * t)) *
          ageDeriv (fun β ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
            (markedInsert x β (markedErase x α γ))) α).sum := by
      ext t; exact Multiset.sum_map_mul_left.symm
    rw [hrew]
    exact integrableOn_multiset_exp_mul fun a _ ↦
      integrableOn_exp_mul_ageDeriv_shifted V σ hm χ θ s hlam _ x a
  have h1 : (∑ x ∈ (γ.locallyFinite hK).toFinset,
      ((γ.marks x).ages.map fun α ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ageDeriv (fun β ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
          (markedInsert x β (markedErase x α γ))) α).sum) =
      ∑ x ∈ (γ.locallyFinite hK).toFinset, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ((γ.marks x).ages.map fun α ↦ ageDeriv (fun β ↦
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)
            (markedInsert x β (markedErase x α γ))) α).sum := by
    refine Finset.sum_congr rfl fun x _ ↦ integral_multiset_sum_comm fun α _ ↦
      integrableOn_exp_mul_ageDeriv_shifted V σ hm χ θ s hlam _ x α
  rw [h1, setIntegral_finset_sum_local _ _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [kolmogorovL₁_def, markedSum_eq_sum_of_support_subset_compact γ hK (hsupp_t t), Finset.mul_sum]

private lemma integrableOn_exp_mul_m_sub (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (x : X) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * (m x α *
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ))) (Set.Ioi 0) := by
  have h1 := integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam (markedErase x α γ)
  have h2 := integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ
  have h3 := (h1.sub h2).const_mul (m x α)
  refine h3.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.sub_apply]; ring

/-- Commutation of $L_2$ with the Laplace resolvent integral. -/
theorem kolmogorovL₂_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (resolventEvolvedObs V σ hm χ θ s hlam) γ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential_uniform V σ hm θ
  have hsupp_res : ∀ x ∉ K, ∀ α : ℝ≥0,
      m x α * (resolventEvolvedObs V σ hm χ θ s hlam (markedErase x α γ) -
        resolventEvolvedObs V σ hm χ θ s hlam γ) = 0 := fun x hx α ↦ by
    rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral]
    have heq : ∀ t : ℝ, shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) =
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ := fun t ↦
      shiftedEvolvedObs_markedErase_of_not_mem V σ hm χ θ s (Real.toNNReal t) hsupp hx α γ hK
    simp_rw [heq, sub_self, mul_zero]
  have hsupp_t : ∀ t : ℝ, ∀ x ∉ K, ∀ α : ℝ≥0,
      m x α * (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ) = 0 := fun t x hx α ↦ by
    rw [shiftedEvolvedObs_markedErase_of_not_mem V σ hm χ θ s (Real.toNNReal t) hsupp hx α γ hK,
      sub_self, mul_zero]
  have hterm : ∀ (x : X) (α : ℝ≥0),
      m x α * (resolventEvolvedObs V σ hm χ θ s hlam (markedErase x α γ) -
        resolventEvolvedObs V σ hm χ θ s hlam γ) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (m x α *
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ)) := fun x α ↦ by
    rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral,
      ← integral_sub (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam (markedErase x α γ))
        (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ),
      ← smul_eq_mul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul]; ring
  rw [kolmogorovL₂_def, markedSum_eq_sum_of_support_subset_compact γ hK hsupp_res]
  simp_rw [hterm]
  have hint : ∀ x ∈ (γ.locallyFinite hK).toFinset,
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * ((γ.marks x).ages.map (fun α ↦
        m x α * (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ))).sum) (Set.Ioi 0) :=
    fun x _ ↦ by
      have hrew : (fun t : ℝ ↦ Real.exp (-(lam * t)) * ((γ.marks x).ages.map (fun α ↦
            m x α * (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
              shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ))).sum) =
          fun t ↦ ((γ.marks x).ages.map fun α ↦ Real.exp (-(lam * t)) * (m x α *
            (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
              shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ))).sum := by
        ext t; exact Multiset.sum_map_mul_left.symm
      rw [hrew]
      exact integrableOn_multiset_exp_mul fun a _ ↦
        integrableOn_exp_mul_m_sub V σ hm χ θ s hlam x a γ
  have h1 : (∑ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map fun α ↦
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * (m x α *
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ))).sum) =
      ∑ x ∈ (γ.locallyFinite hK).toFinset, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ((γ.marks x).ages.map fun α ↦ m x α *
          (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedErase x α γ) -
            shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ)).sum := by
    refine Finset.sum_congr rfl fun x _ ↦ integral_multiset_sum_comm fun α _ ↦
      integrableOn_exp_mul_m_sub V σ hm χ θ s hlam x α γ
  rw [h1, setIntegral_finset_sum_local _ _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [kolmogorovL₂_def, markedSum_eq_sum_of_support_subset_compact γ hK (hsupp_t t), Finset.mul_sum]

/-- Commutation of $L_3$ with the Laplace resolvent integral. -/
theorem kolmogorovL₃_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ (resolventEvolvedObs V σ hm χ θ s hlam) γ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ := by
  let Φ : ℝ → X → ℝ := fun t x ↦ Real.exp (-(lam * t)) *
    (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ *
      evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0)
  have hdiff_eq : ∀ t x,
      shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x 0 γ) -
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ =
      shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ *
        evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0 := fun t x ↦ by
    rw [shiftedEvolvedObs_markedInsert,
      exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ (Real.toNNReal t + s) x 0]; ring
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have ht1 : Continuous fun p : ℝ × X ↦ Real.exp (-(lam * p.1)) *
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal p.1) γ :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg)).mul
        (((BoundedBorelMap.evalCLM γ).continuous.comp
          ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp
            (continuous_real_toNNReal.comp continuous_fst))).congr fun p ↦
              BoundedBorelMap.evalCLM_apply γ _)
    have ht2 : Continuous fun p : ℝ × X ↦
        evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal p.1 + s) p.2 0 :=
      (continuous_evolvedTheta V.toSpatialTestSeq σ hm θ).comp
        (((continuous_real_toNNReal.comp continuous_fst).add continuous_const).prodMk
          (continuous_snd.prodMk continuous_const))
    refine (ht1.mul ht2).congr fun p ↦ ?_
    dsimp only [Function.uncurry, Pi.mul_apply, Φ]; rw [mul_assoc]
  have hΦ_int : Integrable (Function.uncurry Φ) ((volume.restrict (Set.Ioi 0)).prod χ) := by
    let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-(lam * t))
    let f₂ : X → ℝ := fun x ↦ testPotentialG V.toSpatialTestSeq σ θ x 0
    have hf₁ : Integrable f₁ (volume.restrict (Set.Ioi 0)) := by
      have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
        simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
      exact h0.congr (Filter.Eventually.of_forall fun t ↦ by simp [f₁])
    have hf₂ : Integrable f₂ χ := integrable_testPotentialG χ V.toSpatialTestSeq σ θ 0
    refine (hf₁.mul_prod hf₂).mono' hΦ_cont.aestronglyMeasurable (Filter.Eventually.of_forall
      fun ⟨t, x⟩ ↦ ?_)
    dsimp only [Function.uncurry, Φ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ s _ γ)]
    have hth : |evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0| ≤
        testPotentialG V.toSpatialTestSeq σ θ x 0 := by
      let p := evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0
      rw [abs_of_nonpos (evolvedTheta_nonpos V.toSpatialTestSeq σ m θ _ x 0),
        show -evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0 =
          1 - Real.exp (-p) by
          linarith [exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ (Real.toNNReal t + s) x 0]]
      exact (show 1 - Real.exp (-p) ≤ p by linarith [Real.add_one_le_exp (-p)]).trans
        (evolvedPotential_le_testPotentialG_zero V.toSpatialTestSeq σ hm θ _ x 0)
    have hF1 : shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ ≤ 1 :=
      shiftedEvolvedObs_le_one V σ hm χ θ s _ γ
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hF1).trans hth)
      (Real.exp_pos _).le
  have hLHS : kolmogorovL₃ χ (resolventEvolvedObs V σ hm χ θ s hlam) γ =
      ∫ x, (∫ t in Set.Ioi (0 : ℝ), Φ t x) ∂χ := by
    rw [kolmogorovL₃_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral,
      ← integral_sub (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam (markedInsert x 0 γ))
        (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← mul_sub, hdiff_eq]
  have hRHS : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x, Φ t x ∂χ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [kolmogorovL₃_def, ← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hdiff_eq]
  rw [hLHS, hRHS, integral_integral_swap hΦ_int]

private lemma integrableOn_exp_mul_kolmogorovL₁_shifted (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) (Set.Ioi 0) := by
  have hbd : ∀ t : ℝ, |kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ| ≤
      Real.exp (-arrivalExponent V σ m χ θ s) *
        ((σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) *
          Real.exp (potentialTermCount θ)) := fun t ↦ by
    rw [show (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) : MarkedConfig V σ → ℝ) =
        Real.exp (-arrivalExponent V σ m χ θ s) •
          evolvedObs V σ hm χ θ (Real.toNNReal t + s) from by
        ext η; simp [shiftedEvolvedObs_apply],
      kolmogorovL₁_smul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_kolmogorovL₁_evolvedObs_le V σ hm χ θ _ γ)
      (Real.exp_pos _).le
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ)
      (volume.restrict (Set.Ioi 0)) := by
    obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential_uniform V σ hm θ
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lam * t)) *
        ((-markedSum γ fun x α ↦ ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ
            (Real.toNNReal t + s) x) α) *
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ) := by
      have hms : Continuous fun t : ℝ ↦ markedSum γ fun x α ↦
          ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x) α := by
        have hrew : (fun t : ℝ ↦ markedSum γ fun x α ↦
              ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x) α) =
            fun t ↦ ∑ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map fun α ↦
              ageDeriv (evolvedPotential V.toSpatialTestSeq σ m θ
                (Real.toNNReal t + s) x) α).sum := funext fun t ↦
          markedSum_eq_sum_of_support_subset_compact γ hK fun x hx α ↦ by
            have hconst : ∀ β : ℝ≥0,
                evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x β = 0 :=
              fun β ↦ hsupp _ x hx β
            simp [ageDeriv_def, hconst]
        rw [hrew]
        refine continuous_finset_sum_local _ _ fun x _ ↦ ?_
        induction (γ.marks x).ages using Multiset.induction_on with
        | empty => simpa using continuous_const
        | cons a s' ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact ((continuous_ageDeriv_evolvedPotential_local V σ hm θ).comp
            ((continuous_real_toNNReal.add continuous_const).prodMk
              (continuous_const.prodMk continuous_const))).add ih
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (hms.neg.mul (((BoundedBorelMap.evalCLM γ).continuous.comp
          ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
            fun t ↦ BoundedBorelMap.evalCLM_apply γ _))
    refine hcont.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [← kolmogorovL₁_shiftedEvolvedObs]
  have hbase0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hbase := hbase0.mul_const (Real.exp (-arrivalExponent V σ m χ θ s) *
    ((σ.upper * markTestUDerivConst + 2 * departureUpperBound hm) *
      Real.exp (potentialTermCount θ)))
  refine hbase.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le

private lemma integrableOn_exp_mul_kolmogorovL₂_shifted (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) (Set.Ioi 0) := by
  have hbd : ∀ t : ℝ, |kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ| ≤
      Real.exp (-arrivalExponent V σ m χ θ s) *
        (departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1)) := fun t ↦ by
    rw [show (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) : MarkedConfig V σ → ℝ) =
        Real.exp (-arrivalExponent V σ m χ θ s) •
          evolvedObs V σ hm χ θ (Real.toNNReal t + s) from by
        ext η; simp [shiftedEvolvedObs_apply],
      kolmogorovL₂_smul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (kolmogorovL₂_evolvedObs_nonneg V σ hm χ θ _ γ)]
    exact mul_le_mul_of_nonneg_left (kolmogorovL₂_evolvedObs_le V σ hm χ θ _ γ)
      (Real.exp_pos _).le
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ)
      (volume.restrict (Set.Ioi 0)) := by
    obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential_uniform V σ hm θ
    have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lam * t)) *
        ((markedSum γ fun x α ↦ m x α * (Real.exp
            (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α) - 1)) *
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ) := by
      have hms : Continuous fun t : ℝ ↦ markedSum γ fun x α ↦ m x α * (Real.exp
            (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α) - 1) := by
        have hrew : (fun t : ℝ ↦ markedSum γ fun x α ↦ m x α * (Real.exp
              (evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x α) - 1)) =
            fun t ↦ ∑ x ∈ (γ.locallyFinite hK).toFinset, ((γ.marks x).ages.map fun α ↦
              m x α * (Real.exp (evolvedPotential V.toSpatialTestSeq σ m θ
                (Real.toNNReal t + s) x α) - 1)).sum := funext fun t ↦
          markedSum_eq_sum_of_support_subset_compact γ hK fun x hx α ↦ by
            simp [hsupp _ x hx α]
        rw [hrew]
        refine continuous_finset_sum_local _ _ fun x _ ↦ ?_
        induction (γ.marks x).ages using Multiset.induction_on with
        | empty => simpa using continuous_const
        | cons a s' ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (continuous_const.mul ((Real.continuous_exp.comp
            ((continuous_evolvedPotential V.toSpatialTestSeq σ hm θ).comp
              ((continuous_real_toNNReal.add continuous_const).prodMk
                (continuous_const.prodMk continuous_const)))).sub continuous_const)).add ih
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (hms.mul (((BoundedBorelMap.evalCLM γ).continuous.comp
          ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
            fun t ↦ BoundedBorelMap.evalCLM_apply γ _))
    refine hcont.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [← kolmogorovL₂_shiftedEvolvedObs]
  have hbase0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hbase := hbase0.mul_const (Real.exp (-arrivalExponent V σ m χ θ s) *
    (departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1)))
  refine hbase.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le

private lemma integrableOn_exp_mul_kolmogorovL₃_shifted (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) (Set.Ioi 0) := by
  have hbd : ∀ t : ℝ, |kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ| ≤
      Real.exp (-arrivalExponent V σ m χ θ s) *
        ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ := fun t ↦ by
    rw [show (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) : MarkedConfig V σ → ℝ) =
        Real.exp (-arrivalExponent V σ m χ θ s) •
          evolvedObs V σ hm χ θ (Real.toNNReal t + s) from by
        ext η; simp [shiftedEvolvedObs_apply],
      kolmogorovL₃_smul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_kolmogorovL₃_evolvedObs_le V σ hm χ θ _ γ)
      (Real.exp_pos _).le
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-(lam * t)) *
      (arrivalRate V σ m χ θ (Real.toNNReal t + s) *
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      ((((continuous_arrivalRate V σ hm χ θ).comp
          (continuous_real_toNNReal.add continuous_const))).mul
        (((BoundedBorelMap.evalCLM γ).continuous.comp
          ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
            fun t ↦ BoundedBorelMap.evalCLM_apply γ _))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ)
      (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [← kolmogorovL₃_shiftedEvolvedObs])
  have hbase0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hbase := hbase0.mul_const (Real.exp (-arrivalExponent V σ m χ θ s) *
    ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ)
  refine hbase.mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hbd t) (Real.exp_pos _).le

private lemma integrableOn_exp_mul_kolmogorovOp_shifted (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) (Set.Ioi 0) := by
  have h := ((integrableOn_exp_mul_kolmogorovL₁_shifted V σ hm χ θ s hlam γ).add
    (integrableOn_exp_mul_kolmogorovL₂_shifted V σ hm χ θ s hlam γ)).add
    (integrableOn_exp_mul_kolmogorovL₃_shifted V σ hm χ θ s hlam γ)
  refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, kolmogorovOp_def]; ring

/-- Commutation of $L$ with the Laplace resolvent integral. -/
theorem kolmogorovOp_resolventEvolvedObs_eq_integral (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (resolventEvolvedObs V σ hm χ θ s hlam) γ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ := by
  have h1 := integrableOn_exp_mul_kolmogorovL₁_shifted V σ hm χ θ s hlam γ
  have h2 := integrableOn_exp_mul_kolmogorovL₂_shifted V σ hm χ θ s hlam γ
  have h3 := integrableOn_exp_mul_kolmogorovL₃_shifted V σ hm χ θ s hlam γ
  have hs12 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ +
        Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ :=
    (integral_add h1 h2).symm
  have hs123 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ +
        Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) +
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(lam * t)) *
        kolmogorovL₁ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ +
        Real.exp (-(lam * t)) *
        kolmogorovL₂ m (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ) +
        Real.exp (-(lam * t)) *
        kolmogorovL₃ χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t)) γ :=
    (integral_add (h1.add h2) h3).symm
  rw [kolmogorovOp_def, kolmogorovL₁_resolventEvolvedObs, kolmogorovL₂_resolventEvolvedObs,
    kolmogorovL₃_resolventEvolvedObs, hs12, hs123]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [kolmogorovOp_def]; ring

/-- Lemma 3.4:
$(L F_{\lambda, \theta_s})(\hat{\gamma}) = \lambda F_{\lambda, \theta_s}(\hat{\gamma}) -
F^{\theta_s}(\hat{\gamma})$. -/
theorem kolmogorovOp_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (resolventEvolvedObs V σ hm χ θ s hlam) γ =
      lam * resolventEvolvedObs V σ hm χ θ s hlam γ - shiftedEvolvedObs V σ hm χ θ s 0 γ := by
  rw [kolmogorovOp_resolventEvolvedObs_eq_integral, resolventEvolvedObs_apply_integral]
  let f : ℝ → ℝ := fun u ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal u) γ
  let f' : ℝ → ℝ := fun u ↦
    kolmogorovOp m χ (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal u)) γ
  have hf_cont : Continuous f :=
    ((BoundedBorelMap.evalCLM γ).continuous.comp
      ((continuous_shiftedEvolvedObs_norm V σ hm χ θ s).comp continuous_real_toNNReal)).congr
      fun u ↦ BoundedBorelMap.evalCLM_apply γ _
  have hf'_cont : Continuous f' := by
    have h1 := ((BoundedBorelMap.evalCLM γ).continuous.comp
      ((continuous_kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s).comp
        continuous_real_toNNReal)).congr fun u ↦ BoundedBorelMap.evalCLM_apply γ _
    simpa only [f', Function.comp_def, kolmogorovOpShiftedEvolvedObsBorel_apply] using h1
  have hibp : ∀ T : ℝ, 0 ≤ T →
      (∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * f' u) -
        lam * (∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * f u) =
      Real.exp (-(lam * T)) * f T - f 0 := fun T hT ↦ by
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt (fun r : ℝ ↦ Real.exp (-(lam * r)) * f r)
          (Real.exp (-(lam * u)) * f' u - lam * (Real.exp (-(lam * u)) * f u)) u := fun u hu ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(lam * r)))
          (-lam * Real.exp (-(lam * u))) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul lam).neg.exp
      have hfu_w := hasDerivWithinAt_shiftedEvolvedObs_eval V σ hm χ θ s (Real.toNNReal u) γ
      rw [Real.coe_toNNReal u hu.1.le] at hfu_w
      have hfu : HasDerivAt f (f' u) u := hfu_w.hasDerivAt (Ici_mem_nhds hu.1)
      exact (hexp.mul hfu).congr_deriv (by simp only [f, f']; ring)
    have hg_cont : ContinuousOn (fun r : ℝ ↦ Real.exp (-(lam * r)) * f r) (Set.Icc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hf_cont).continuousOn
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(lam * u)) * f' u) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        hf'_cont).intervalIntegrable 0 T
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(lam * u)) * f u) volume 0 T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        hf_cont).intervalIntegrable 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hg_cont hderiv
      (hint1.sub (hint2.const_mul lam))
    rw [intervalIntegral.integral_sub hint1 (hint2.const_mul lam),
      intervalIntegral.integral_const_mul] at hftc
    simpa [Real.exp_zero, mul_zero, neg_zero, one_mul] using hftc
  have htend_lhs1 : Filter.Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * f' u)
      Filter.atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam * u)) * f' u)) :=
    intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_mul_kolmogorovOp_shifted V σ hm χ θ s hlam γ) tendsto_id
  have htend_lhs2 :
      Filter.Tendsto (fun T : ℝ ↦ lam * ∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * f u)
      Filter.atTop (𝓝 (lam * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam * u)) * f u)) :=
    tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ) tendsto_id)
  have htend_rhs : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-(lam * T)) * f T - f 0)
      Filter.atTop (𝓝 (0 - f 0)) := by
    have ht0 : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-(lam * T)) * f T) Filter.atTop (𝓝 0) := by
      have hneg : Filter.Tendsto (fun T : ℝ ↦ -(lam * T)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun T ↦ ?_) (Real.tendsto_exp_atBot.comp hneg))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ s _ γ)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (shiftedEvolvedObs_le_one V σ hm χ θ s _ γ)
    exact ht0.sub tendsto_const_nhds
  have hev : (fun T : ℝ ↦ (∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * f' u) -
        lam * (∫ u in (0 : ℝ)..T, Real.exp (-(lam * u)) * f u)) =ᶠ[Filter.atTop]
      fun T : ℝ ↦ Real.exp (-(lam * T)) * f T - f 0 :=
    Filter.eventually_atTop.mpr ⟨0, hibp⟩
  have heq := tendsto_nhds_unique (htend_lhs1.sub htend_lhs2) (htend_rhs.congr' hev.symm)
  dsimp [f, f'] at heq
  rw [Real.toNNReal_zero] at heq
  linarith

/-- `kolmogorovOp m χ (resolventEvolvedObs V σ hm χ θ s hlam)` bundled as a `BoundedBorelMap`. -/
def kolmogorovOpResolventEvolvedObsBorel (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) : BoundedBorelMap (MarkedConfig V σ) ℝ :=
  lam • resolventEvolvedObs V σ hm χ θ s hlam - shiftedEvolvedObs V σ hm χ θ s 0

/-- Definitional unfolding of `kolmogorovOpResolventEvolvedObsBorel`. -/
theorem kolmogorovOpResolventEvolvedObsBorel_def (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam =
      lam • resolventEvolvedObs V σ hm χ θ s hlam - shiftedEvolvedObs V σ hm χ θ s 0 := by rfl

/-- Membership $L F_{\lambda, \theta_s} \in \mathcal{C}$. -/
theorem kolmogorovOpResolventEvolvedObsBorel_mem_kolmogorovBanachSpace (θ : TestPotentialIdx)
    (s : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam ∈ kolmogorovBanachSpace V σ hm χ :=
  (kolmogorovBanachSpace V σ hm χ).sub_mem
    ((kolmogorovBanachSpace V σ hm χ).smul_mem lam
      (resolventEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s hlam))
    (shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0)

/-- Evaluation of `kolmogorovOpResolventEvolvedObsBorel` equals `kolmogorovOp m χ`. -/
@[simp, grind =] theorem kolmogorovOpResolventEvolvedObsBorel_apply (θ : TestPotentialIdx) (s : ℝ≥0)
    {lam : ℝ} (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam γ =
      kolmogorovOp m χ (resolventEvolvedObs V σ hm χ θ s hlam) γ := by
  rw [kolmogorovOpResolventEvolvedObsBorel_def, BoundedBorelMap.sub_apply,
    BoundedBorelMap.smul_apply, smul_eq_mul, kolmogorovOp_resolventEvolvedObs]

/-- Pointwise Laplace-integral representation of $L F_{\lambda, \theta_s}(\hat{\gamma})$. -/
theorem kolmogorovOpResolventEvolvedObsBorel_apply_integral (θ : TestPotentialIdx) (s : ℝ≥0)
    {lam : ℝ} (hlam : 0 < lam) (γ : MarkedConfig V σ) :
    kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam γ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ := by
  rw [kolmogorovOpResolventEvolvedObsBorel_apply, kolmogorovOp_resolventEvolvedObs_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [kolmogorovOpShiftedEvolvedObsBorel_apply]

end Lemma3_4

/-! ### Lemma 3.5: strong Yosida-type limits as `λ → ∞` -/

section Lemma3_5

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Quantitative Lemma 3.5 estimate
$\|\lambda F_{\lambda, \theta_s} - F^{\theta_s}\| \le \ell_\theta e^{-\eta(s)} / \lambda$. -/
theorem norm_smul_resolventEvolvedObs_sub_le (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    ‖lam • resolventEvolvedObs V σ hm χ θ s hlam - shiftedEvolvedObs V σ hm χ θ s 0‖ ≤
      kolmogorovEvolvedOpBound V σ hm χ θ * Real.exp (-arrivalExponent V σ m χ θ s) / lam := by
  have hconst_nn : 0 ≤ kolmogorovEvolvedOpBound V σ hm χ θ *
      Real.exp (-arrivalExponent V σ m χ θ s) / lam := by
    have := kolmogorovEvolvedOpBound_nonneg V σ hm χ θ
    positivity
  refine (BoundedBorelMap.norm_le hconst_nn).mpr fun γ ↦ ?_
  rw [BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
    resolventEvolvedObs_apply_integral, Real.norm_eq_abs]
  have hint0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hbase0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
  have hbase1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(lam * t))) (Set.Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hlam
  have hint1 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * t)) = 1 / lam ^ 2 := by
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hlam
  have hdiff_eq : lam * (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ) -
      shiftedEvolvedObs V σ hm χ θ s 0 γ =
      lam * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ -
          shiftedEvolvedObs V σ hm χ θ s 0 γ) := by
    have h0 : shiftedEvolvedObs V σ hm χ θ s 0 γ =
        lam * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s 0 γ := by
      rw [integral_mul_const, hint0]; field_simp [hlam.ne']
    conv_lhs => rhs; rw [h0]
    rw [← mul_sub,
      ← integral_sub (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)
        (hbase0.mul_const (shiftedEvolvedObs V σ hm χ θ s 0 γ))]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos hlam]
  have hbd : ∀ t : ℝ, t ∈ Set.Ioi 0 →
      |Real.exp (-(lam * t)) * (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ -
          shiftedEvolvedObs V σ hm χ θ s 0 γ)| ≤
        (kolmogorovEvolvedOpBound V σ hm χ θ * Real.exp (-arrivalExponent V σ m χ θ s)) *
          (t * Real.exp (-(lam * t))) := fun t ht ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpt : |shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ -
        shiftedEvolvedObs V σ hm χ θ s 0 γ| ≤
        t * kolmogorovEvolvedOpBound V σ hm χ θ * Real.exp (-arrivalExponent V σ m χ θ s) := by
      have hn := (BoundedBorelMap.norm_coe_le_norm
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) -
          shiftedEvolvedObs V σ hm χ θ s 0) γ).trans
        (norm_shiftedEvolvedObs_sub_le V σ hm χ θ s (Real.toNNReal t))
      rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs,
        Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le] at hn
      exact hn
    calc Real.exp (-(lam * t)) * |shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ -
            shiftedEvolvedObs V σ hm χ θ s 0 γ|
        ≤ Real.exp (-(lam * t)) * (t * kolmogorovEvolvedOpBound V σ hm χ θ *
            Real.exp (-arrivalExponent V σ m χ θ s)) :=
          mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
      _ = (kolmogorovEvolvedOpBound V σ hm χ θ * Real.exp (-arrivalExponent V σ m χ θ s)) *
            (t * Real.exp (-(lam * t))) := by ring
  have hint_diff : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ -
          shiftedEvolvedObs V σ hm χ θ s 0 γ)) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ).sub
      (hbase0.mul_const (shiftedEvolvedObs V σ hm χ θ s 0 γ))).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  have hmono := (abs_integral_le_integral_abs).trans
    (setIntegral_mono_on hint_diff.abs (hbase1.const_mul _) measurableSet_Ioi hbd)
  rw [integral_const_mul, hint1] at hmono
  calc lam * |∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          (shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ -
            shiftedEvolvedObs V σ hm χ θ s 0 γ)|
      ≤ lam * (kolmogorovEvolvedOpBound V σ hm χ θ *
          Real.exp (-arrivalExponent V σ m χ θ s) * (1 / lam ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono hlam.le
    _ = kolmogorovEvolvedOpBound V σ hm χ θ * Real.exp (-arrivalExponent V σ m χ θ s) / lam := by
        field_simp [hlam.ne']

/-- Lemma 3.5 part 1: $\lambda F_{\lambda, \theta_s} \to F^{\theta_s}$ in
`BoundedBorelMap` norm as $\lambda \to +\infty$. -/
theorem tendsto_smul_resolventEvolvedObs_atTop (θ : TestPotentialIdx) (s : ℝ≥0) :
    Filter.Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then
        lam • resolventEvolvedObs V σ hm χ θ s hlam else 0)
      Filter.atTop (𝓝 (shiftedEvolvedObs V σ hm χ θ s 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := kolmogorovEvolvedOpBound V σ hm χ θ * Real.exp (-arrivalExponent V σ m χ θ s)
  have hC_pos : 0 < C := mul_pos (kolmogorovEvolvedOpBound_pos V σ hm χ θ) (Real.exp_pos _)
  refine ⟨max 1 (C / ε + 1), fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hCε : C / ε < lam := by linarith [(le_max_right _ _).trans hlam]
  simp only [hlam_pos, ↓reduceDIte, dist_eq_norm]
  refine (norm_smul_resolventEvolvedObs_sub_le V σ hm χ θ s hlam_pos).trans_lt ?_
  exact (div_lt_iff₀ hlam_pos).mpr ((div_lt_iff₀ hε).mp hCε |>.trans_eq (mul_comm _ _))

/-- Lemma 3.5 part 2 (quantitative ε-δ form):
$\|\lambda L F_{\lambda, \theta_s} - L F^{\theta_s}\| \to 0$ as $\lambda \to +\infty$. -/
theorem tendsto_smul_kolmogorovOp_resolventEvolvedObs_eps (θ : TestPotentialIdx) (s : ℝ≥0) :
    ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, Λ ≤ lam → ∀ (hlam : 0 < lam),
      ‖lam • kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam -
          kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.mem_nhds_iff.mp ((Metric.tendsto_nhds.mp
    (tendsto_kolmogorovOp_shiftedEvolvedObs V σ hm χ θ s)) (ε / 2) (half_pos hε))
  let B : ℝ := 2 * (Real.exp (-arrivalExponent V σ m χ θ s) *
    kolmogorovEvolvedOpBound V σ hm χ θ)
  have hB_nn : 0 ≤ B := by
    have := kolmogorovEvolvedOpBound_nonneg V σ hm χ θ; positivity
  let K_tail : ℝ := B / δ
  have hK_nn : 0 ≤ K_tail := div_nonneg hB_nn hδ_pos.le
  refine ⟨max 1 (2 * (K_tail + 1) / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun lam hlam hlam_pos ↦ ?_⟩
  have hK_lt : K_tail / lam < ε / 2 := by
    have h1 := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlam)
    exact (div_lt_iff₀ hlam_pos).mpr (by linarith)
  have hnorm_le : ‖lam • kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam_pos -
      kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0‖ ≤ ε / 2 + K_tail / lam := by
    refine (BoundedBorelMap.norm_le (add_nonneg (half_pos hε).le
      (div_nonneg hK_nn hlam_pos.le))).mpr fun γ ↦ ?_
    rw [BoundedBorelMap.sub_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
      kolmogorovOpResolventEvolvedObsBorel_apply_integral, Real.norm_eq_abs]
    have hbase0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam_pos
    have hint0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam_pos
    have hbase1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(lam * t))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hlam_pos
    have hint1 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * t)) = 1 / lam ^ 2 := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hlam_pos
    have hLint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
          kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ) (Set.Ioi 0) := by
      simpa only [kolmogorovOpShiftedEvolvedObsBorel_apply] using
        integrableOn_exp_mul_kolmogorovOp_shifted V σ hm χ θ s hlam_pos γ
    have hdiff_eq : lam * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ) -
        kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ =
        lam * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ -
            kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ) := by
      have h0 : kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ =
          lam * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
            kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ := by
        rw [integral_mul_const, hint0]; field_simp [hlam_pos.ne']
      conv_lhs => rhs; rw [h0]
      rw [← mul_sub, ← integral_sub hLint
        (hbase0.mul_const (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ))]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos hlam_pos]
    have hpt_bd : ∀ t : ℝ, t ∈ Set.Ioi 0 →
        |Real.exp (-(lam * t)) *
          (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ -
            kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ)| ≤
          (ε / 2) * Real.exp (-(lam * t)) + K_tail * (t * Real.exp (-(lam * t))) := fun t ht ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hdiff_bd : |kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ -
          kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ| ≤ ε / 2 + K_tail * t := by
        by_cases hlt : t < δ
        · have hdist : Real.toNNReal t ∈ Metric.ball (0 : ℝ≥0) δ := by
            rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
              Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le, abs_of_pos (Set.mem_Ioi.mp ht)]
            exact hlt
          have hdist_lt :
              ‖kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) -
                kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0‖ < ε / 2 := by
            rw [← dist_eq_norm]; exact hδ_spec hdist
          have hn := ((BoundedBorelMap.norm_coe_le_norm _ γ).trans hdist_lt.le).trans
            (le_add_of_nonneg_right (mul_nonneg hK_nn (Set.mem_Ioi.mp ht).le))
          simpa [Real.norm_eq_abs] using hn
        · have hge : δ ≤ t := le_of_not_gt hlt
          have hnorm_each : ∀ r : ℝ≥0,
              |kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s r γ| ≤
                Real.exp (-arrivalExponent V σ m χ θ s) *
                  kolmogorovEvolvedOpBound V σ hm χ θ := fun r ↦ by
            rw [kolmogorovOpShiftedEvolvedObsBorel_apply, kolmogorovOp_shiftedEvolvedObs, abs_mul,
              abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left
              (abs_kolmogorovOp_evolvedObs_le V σ hm χ θ (r + s) γ) (Real.exp_pos _).le
          have htri := (abs_sub _ _).trans
            (add_le_add (hnorm_each (Real.toNNReal t)) (hnorm_each 0))
          have hBt : B ≤ K_tail * t := by
            have h1 : B * δ ≤ B * t := mul_le_mul_of_nonneg_left hge hB_nn
            dsimp [K_tail]; rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
          linarith [le_add_of_nonneg_left (half_pos hε).le (a := K_tail * t)]
      calc Real.exp (-(lam * t)) *
            |kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ -
              kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ|
          ≤ Real.exp (-(lam * t)) * (ε / 2 + K_tail * t) :=
            mul_le_mul_of_nonneg_left hdiff_bd (Real.exp_pos _).le
        _ = (ε / 2) * Real.exp (-(lam * t)) + K_tail * (t * Real.exp (-(lam * t))) := by ring
    have hint_diff : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
          (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ -
            kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ)) (Set.Ioi 0) :=
      (hLint.sub (hbase0.mul_const (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ))).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)
    have hdom : IntegrableOn (fun t : ℝ ↦
        (ε / 2) * Real.exp (-(lam * t)) + K_tail * (t * Real.exp (-(lam * t)))) (Set.Ioi 0) :=
      (hbase0.const_mul _).add (hbase1.const_mul _)
    have hmono := (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on hint_diff.abs hdom measurableSet_Ioi hpt_bd)
    rw [integral_add (hbase0.const_mul _) (hbase1.const_mul _), integral_const_mul,
      integral_const_mul, hint0, hint1] at hmono
    calc lam * |∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
            (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s (Real.toNNReal t) γ -
              kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0 γ)|
        ≤ lam * ((ε / 2) * (1 / lam) + K_tail * (1 / lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono hlam_pos.le
      _ = ε / 2 + K_tail / lam := by field_simp [hlam_pos.ne']
  linarith

/-- Lemma 3.5 part 2: $\lambda L F_{\lambda, \theta_s} \to L F^{\theta_s}$ in
`BoundedBorelMap` norm as $\lambda \to +\infty$. -/
theorem tendsto_smul_kolmogorovOp_resolventEvolvedObs_atTop (θ : TestPotentialIdx) (s : ℝ≥0) :
    Filter.Tendsto (fun lam : ℝ ↦ if hlam : 0 < lam then
        lam • kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam else 0)
      Filter.atTop (𝓝 (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Λ, hΛ_pos, hspec⟩ := tendsto_smul_kolmogorovOp_resolventEvolvedObs_eps V σ hm χ θ s ε hε
  refine ⟨Λ, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ_pos hlam
  simp only [hlam_pos, ↓reduceDIte, dist_eq_norm]
  exact hspec lam hlam hlam_pos

end Lemma3_5

end

end Papers.arxiv_2112_04992
