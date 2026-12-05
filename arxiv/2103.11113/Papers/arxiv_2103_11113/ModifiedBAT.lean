module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok Pui Choi, Enzio Hai Hong Kam,
Tze Leung Lai, Xin T. Tong, and Weng Kee Wong, "Exploration Enhancement of Nature-Inspired
Swarm-based Optimization Algorithms", arXiv:2103.11113 (v1), https://arxiv.org/abs/2103.11113.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2103_11113.BatDynamics
public import Papers.arxiv_2103_11113.TestFunctions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup

/-!
# Global Convergence of Exploration-Enhanced Bat Algorithms (`mBAT` and `hmBAT`)

This module proves conditions `(C1)`–`(C3)` and the almost-sure global convergence theorems for the
Perturbation-Projection Bat Algorithm (`mBAT`, Section III-B, Proposition 3.2) and Heterogeneous
Perturbation-Projection Bat Algorithm (`hmBAT`, Section IV), instantiates both on the multi-modal
Rastrigin benchmark (Section V-A), and proves the genuine-carrier counterexample for unscreened
post-filter ordering of ``, following Choi, Kam, Lai, Tong, and Wong,
*Exploration Enhancement of Nature-Inspired Swarm-based Optimization Algorithms*
(arXiv:2103.11113v1).

## Main declarations

- `Papers.arxiv_2103_11113.hmBAT_isDomainInvariant`,
  `Papers.arxiv_2103_11113.mBAT_isDomainInvariant`,
  `Papers.arxiv_2103_11113.hmBAT_isTimeImproving`,
  `Papers.arxiv_2103_11113.mBAT_isTimeImproving`,
  `Papers.arxiv_2103_11113.hmBAT_isExploratory`,
  `Papers.arxiv_2103_11113.mBAT_isExploratory`: verification of conditions `(C1)`, `(C3)`, and
  `(C2)` (with exploration constant `(1 - rA) * α > 0` for `0 ≤ rA < 1` and `expl.Nonempty`).
- `Papers.arxiv_2103_11113.hmBAT_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.mBAT_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.hmBAT_firstHalf_ae_tendsto_sInf`: almost-sure global convergence of
  `hmBAT`, `mBAT` (Proposition 3.2), and canonical first-half `hmBAT`.
- `Papers.arxiv_2103_11113.mBAT_rastrigin_paper_ae_tendsto_zero`,
  `Papers.arxiv_2103_11113.hmBAT_firstHalf_rastrigin_paper_ae_tendsto_zero`,
  `Papers.arxiv_2103_11113.mBAT_and_hmBAT_from_rastrigin_localMin`: multi-modal Rastrigin
  instantiations under the Section V-A experimental configuration, both from the origin and from a
  strict suboptimal interior local minimum.
- `Papers.arxiv_2103_11113.postFilterMBATStep`,
  `Papers.arxiv_2103_11113.postFilterMBATTrajectory`,
  `Papers.arxiv_2103_11113.postFilterMBAT_not_isTimeImproving`,
  `Papers.arxiv_2103_11113.postStep3PPBATStep`,
  `Papers.arxiv_2103_11113.postStep3PPBATTrajectory`,
  `Papers.arxiv_2103_11113.postStep3PPBAT_not_isTimeImproving`: counterexamples showing that
  applying `` after step 3 (either directly to `x_i(t) + v_i(t+1)` or to the
  output of `batAcceptPos` before step 4) violates `(C3)`.

## Source correspondence

Anchored to `TCYB-mA-arxiv.tex` (arXiv:2103.11113v1):

- Section III-B, Proposition 3.2 (``, lines 834–868): `hmBAT_isDomainInvariant`,
  `mBAT_isDomainInvariant`, `hmBAT_isExploratory`, `mBAT_isExploratory`, `hmBAT_isTimeImproving`,
  `mBAT_isTimeImproving`, `hmBAT_ae_tendsto_sInf`, and `mBAT_ae_tendsto_sInf`.
- Section IV, lines 1018–1032: `hmBAT_firstHalf_ae_tendsto_sInf`.
- Section V-A, lines 1048–1055: `mBAT_rastrigin_paper_ae_tendsto_zero`,
  `hmBAT_firstHalf_rastrigin_paper_ae_tendsto_zero`, and `mBAT_and_hmBAT_from_rastrigin_localMin`.

## Formalization Notes

- Section III-B (`TCYB-mA-arxiv.tex`, lines 825–832 vs. lines 857–867, `arXiv:2103.11113v1`):
  the narrative display `` describes step `3')` as an additional step after
  step `3`, whereas the proof of Proposition 3.2 (``, lines 857–867) applies step
  `3')` to produce candidate `y_i(t)` *before* the step `3` loudness (`r_A`) and greedy objective
  acceptance filter, yielding exploration factor `(1 - r_A) α |B|` (line 863) and step-4 global-best
  monotonicity `f(x^*(t + 1)) ≤ f(x^*(t))` (line 867). Applying `` after step `3`
  without greedy acceptance overwrites all bats with unscreened perturbations before step `4` and
  violates `(C3)` under both literal post-step-3 readings (`postFilterMBAT_not_isTimeImproving` and
  `postStep3PPBAT_not_isTimeImproving`). We follow the candidate-then-filter order used in the
  proof of Proposition 3.2 (`hmBATStep`, `mBATStep` in `BatDynamics.lean`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2103_11113

/-! ### 1. Verification of `(C1)`–`(C3)` and Global Convergence of `hmBAT` and `mBAT` -/

section BATConvergenceTheorems

/-- **Condition `(C1)` for `hmBAT`**: when `D` is compact and `X₀` lies in `D`, every agent in the
`(n + 1)`-agent ensemble of `hmBATTrajectory` stays in `D` at all times `t`. -/
theorem hmBAT_isDomainInvariant {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsDomainInvariantSwarm D
      (fun t ω ↦ batEnsemble (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)) := by
  rw [isDomainInvariantSwarm_iff]
  intro t ω idx
  obtain ⟨hpos, hgbest, _⟩ := hmBATTrajectory_invariants hD expl f r₀ rA hX₀ V₀ t ω
  rcases idx with i | _
  · exact hpos i
  · exact hgbest

/-- **Condition `(C1)` for `mBAT`**. -/
theorem mBAT_isDomainInvariant {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsDomainInvariantSwarm D
      (fun t ω ↦ batEnsemble (mBATTrajectory D f r₀ rA X₀ V₀ t ω)) :=
  hmBAT_isDomainInvariant hD Set.univ f r₀ rA hX₀ V₀

/-- **Condition `(C3)` for `hmBAT`**: when `D` is compact and `X₀` lies in `D`, the ensemble
minimum objective value along `hmBATTrajectory` is non-increasing along every sample path. -/
theorem hmBAT_isTimeImproving {d n : ℕ} [NeZero n]
    (μ : Measure (ℕ → BATInnovation n d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (expl : Set (Fin n))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f
      (fun t ω ↦ batEnsemble (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)) := by
  rw [isTimeImprovingSwarm_iff]
  intro t
  refine Eventually.of_forall fun ω ↦ ?_
  rw [swarmMinVal_batEnsemble_hmBATTrajectory hD expl f r₀ rA hX₀ V₀ (t + 1) ω,
    swarmMinVal_batEnsemble_hmBATTrajectory hD expl f r₀ rA hX₀ V₀ t ω]
  exact f_hmBATTrajectory_gbest_succ_le hD expl f r₀ rA hX₀ V₀ t ω

/-- **Condition `(C3)` for `mBAT`**. -/
theorem mBAT_isTimeImproving {d n : ℕ} [NeZero n]
    (μ : Measure (ℕ → BATInnovation n d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f
      (fun t ω ↦ batEnsemble (mBATTrajectory D f r₀ rA X₀ V₀ t ω)) :=
  hmBAT_isTimeImproving μ hD Set.univ f r₀ rA hX₀ V₀

/-- **Condition `(C2)` for `hmBAT` under Gaussian perturbations**: when `D` is compact, `f` is
continuous on `D`, `expl` is nonempty, `fMin < fMax`, `0 ≤ rA < 1`, `0 < σ`, and `X₀` lies in `D`,
the `(n + 1)`-agent ensemble of `hmBATTrajectory` satisfies `IsExploratorySwarm` under
`mBATMeasure n d fMin fMax σEps σ` with exploration constant `(1 - rA) * α > 0`. -/
theorem hmBAT_isExploratory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ : ℝ)
    {rA : ℝ} (hrA0 : 0 ≤ rA) (hrA1 : rA < 1)
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsExploratorySwarm (mBATMeasure n d fMin fMax σEps σ)
      (innovationFiltration (BATInnovation n d)) D f
      (fun t ω ↦ batEnsemble (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)) := by
  obtain ⟨i₀, hi₀⟩ := hexpl
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  let _ : IsProbabilityMeasure (batProposalMeasure n d fMin fMax σEps) :=
    isProbabilityMeasure_batProposalMeasure n d hfreq σEps
  let _ : IsProbabilityMeasure (batPreNoiseMeasure n d fMin fMax σEps) :=
    isProbabilityMeasure_batPreNoiseMeasure n d hfreq σEps
  let _ : IsProbabilityMeasure (mBATStepMeasure n d fMin fMax σEps σ) :=
    isProbabilityMeasure_mBATStepMeasure n d hfreq σEps σ
  let _ : IsProbabilityMeasure (mBATMeasure n d fMin fMax σEps σ) :=
    isProbabilityMeasure_mBATMeasure n d hfreq σEps σ
  obtain ⟨α, hα, hp⟩ := exists_hasUniformLowerDensityOn_multivariateGaussian hD hσ
  have hχ := CompactProjection.isMeasurableProjectionOn_metricProjection hD hne
  let μ := mBATMeasure n d fMin fMax σEps σ
  let ℱ := innovationFiltration (BATInnovation n d)
  let ℋ : ℕ → MeasurableSpace (ℕ → BATInnovation n d) := fun t ↦
    ℱ t ⊔ MeasurableSpace.comap (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1) inferInstance
  refine ⟨(1 - rA) * α, mul_pos (sub_pos.mpr hrA1) hα, fun t c r hr hBD ↦ ?_⟩
  have hFH : ℱ t ≤ ℋ t := le_sup_left
  have hHm : ℋ t ≤ (inferInstance : MeasurableSpace (ℕ → BATInnovation n d)) :=
    sup_le (ℱ.le t) (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).comap_le
  set B := Metric.closedBall c r
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let X' : (ℕ → BATInnovation n d) → EuclideanSpace ℝ (Fin d) := fun ω ↦
    batProposedPos r₀ (ω t).1.1.2.1 (ω t).1.1.2.2
      (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)
      (batNextVel (ω t).1.1.1 (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω)) i₀
  let Z : (ℕ → BATInnovation n d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ((ω t).1.2 i₀, (ω t).2 i₀)
  have hX'_meas : Measurable[ℋ t] X' := by
    have hpos : Measurable[ℋ t]
        (fun ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).pos i₀) :=
      ((measurable_pi_apply i₀).comp (hmBAT_adapted_pos hD expl hf r₀ rA hX₀ V₀ t)).mono
        hFH le_rfl
    have hvel : Measurable[ℋ t]
        (fun ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).vel i₀) :=
      ((measurable_pi_apply i₀).comp (hmBAT_adapted_vel hD expl hf r₀ rA hX₀ V₀ t)).mono
        hFH le_rfl
    have hgbest : Measurable[ℋ t]
        (fun ω ↦ (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest) :=
      (hmBAT_adapted_gbest hD expl hf r₀ rA hX₀ V₀ t).mono hFH le_rfl
    have hprop : Measurable[ℋ t] (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1) :=
      (comap_measurable _).mono le_sup_right le_rfl
    have huf : Measurable[ℋ t] (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1.1 i₀) :=
      (measurable_pi_apply i₀).comp (measurable_fst.comp hprop)
    have hrp : Measurable[ℋ t] (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1.2.1 i₀) :=
      (measurable_pi_apply i₀).comp (measurable_fst.comp (measurable_snd.comp hprop))
    have heps : Measurable[ℋ t] (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1.2.2 i₀) :=
      (measurable_pi_apply i₀).comp (measurable_snd.comp (measurable_snd.comp hprop))
    have hv' : Measurable[ℋ t] (fun ω ↦
        batNextVel (ω t).1.1.1 (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω) i₀) :=
      hvel.add (huf.smul (hpos.sub hgbest))
    dsimp only [X']
    simp_rw [batProposedPos_apply]
    exact Measurable.ite (measurableSet_lt hrp measurable_const) (hpos.add hv') (hgbest.add heps)
  have hZ_meas : Measurable Z :=
    ((measurable_pi_apply i₀).comp (measurable_snd.comp (measurable_fst.comp
      (measurable_pi_apply t)))).prodMk
      ((measurable_pi_apply i₀).comp (measurable_snd.comp (measurable_pi_apply t)))
  let νA := batProposalMeasure n d fMin fMax σEps
  let νB := batUnif01VecMeasure n
  let νC := batGaussianVecMeasure n d σ
  have hassoc_meas : Measurable
      (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.1, ((ω t).1.2, (ω t).2))) :=
    MeasurableEquiv.prodAssoc.measurable.comp (measurable_pi_apply t)
  have hmap_assoc : μ.map (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.1, ((ω t).1.2, (ω t).2))) =
      νA.prod (νB.prod νC) := by
    have hcomp : (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.1, ((ω t).1.2, (ω t).2))) =
        ⇑MeasurableEquiv.prodAssoc ∘ fun ω ↦ ω t := rfl
    dsimp only [μ]
    rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (measurable_pi_apply t),
      mBATMeasure_def, Measure.infinitePi_map_eval, mBATStepMeasure_def, batPreNoiseMeasure_def,
      Measure.prodAssoc_prod]
  have hmap_pair : μ.map (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2)) =
      νB.prod νC := by
    have hcomp : (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2)) =
        Prod.snd ∘ fun ω ↦ ((ω t).1.1, ((ω t).1.2, (ω t).2)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hassoc_meas,
      hmap_assoc, Measure.map_snd_prod, measure_univ, one_smul]
  have hZ_indep : ProbabilityTheory.Indep (ℋ t) (MeasurableSpace.comap Z inferInstance) μ := by
    have heval : Measurable (fun ω : ℕ → BATInnovation n d ↦ ω t) := measurable_pi_apply t
    set m₁ := ℱ t
    set m₂ := MeasurableSpace.comap (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1) inferInstance
    set m := MeasurableSpace.comap
      (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2)) inferInstance
    let _ : MeasurableSpace (ℕ → BATInnovation n d) := MeasurableSpace.pi
    have hf₁ : Measurable (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1) :=
      measurable_fst.comp (measurable_fst.comp heval)
    have hf₂ : Measurable (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2)) :=
      (measurable_snd.comp (measurable_fst.comp heval)).prodMk (measurable_snd.comp heval)
    have hmap_fst : μ.map (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1) = νA := by
      have hcomp : (fun ω : ℕ → BATInnovation n d ↦ (ω t).1.1) =
          Prod.fst ∘ fun ω ↦ ((ω t).1.1, ((ω t).1.2, (ω t).2)) := rfl
      rw [hcomp, ← Measure.map_map measurable_fst hassoc_meas,
        hmap_assoc, Measure.map_fst_prod, measure_univ, one_smul]
    have hfst_snd : ProbabilityTheory.Indep m₂ m μ := by
      refine (indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable).mpr ?_
      rw [hmap_fst, hmap_pair]
      exact hmap_assoc
    have hpref : ProbabilityTheory.Indep m₁ (m₂ ⊔ m) μ :=
      indep_of_indep_of_le_right
        (indep_innovationFiltration_eval (fun _ : ℕ ↦ mBATStepMeasure n d fMin fMax σEps σ) t)
        (sup_le (measurable_fst.comp (measurable_fst.comp (comap_measurable _))).comap_le
          (((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp
            (comap_measurable _)).comap_le)
    have hsup : ProbabilityTheory.Indep (m₂ ⊔ m₁) m μ :=
      ProbabilityTheory.Indep.sup_left hfst_snd (sup_comm m₂ m ▸ hpref)
        hf₁.comap_le (ℱ.le t) hf₂.comap_le
    have hsup' : ProbabilityTheory.Indep (ℋ t) m μ := by
      change ProbabilityTheory.Indep (m₁ ⊔ m₂) m μ
      rwa [sup_comm]
    have hZ_fac : Z = (Prod.map (fun b : Fin n → ℝ ↦ b i₀)
        (fun c : Fin n → EuclideanSpace ℝ (Fin d) ↦ c i₀)) ∘
        fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2) := rfl
    refine indep_of_indep_of_le_right hsup' ?_
    rw [hZ_fac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le
  let νLoud : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let νW : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hZ_law : μ.map Z = νLoud.prod νW := by
    have hZ_comp : Z = Prod.map (fun b : Fin n → ℝ ↦ b i₀)
        (fun c : Fin n → EuclideanSpace ℝ (Fin d) ↦ c i₀) ∘
        fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2) := rfl
    have hproj_meas : Measurable (Prod.map (fun b : Fin n → ℝ ↦ b i₀)
        (fun c : Fin n → EuclideanSpace ℝ (Fin d) ↦ c i₀)) := by fun_prop
    have hpair_meas : Measurable
        (fun ω : ℕ → BATInnovation n d ↦ ((ω t).1.2, (ω t).2)) :=
      measurable_snd.comp hassoc_meas
    rw [hZ_comp, ← Measure.map_map hproj_meas hpair_meas, hmap_pair,
      ← Measure.map_prod_map _ _ (measurable_pi_apply i₀) (measurable_pi_apply i₀)]
    dsimp only [νB, νC]
    rw [batUnif01VecMeasure_def,
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n ↦ νLoud) i₀).map_eq,
      batGaussianVecMeasure_def,
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n ↦ νW) i₀).map_eq]
  let A_set : Set (EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d))) :=
    {q | rA ≤ q.2.1 ∧ ppUpdate D q.1 q.2.2 ∈ B}
  have hA_meas : MeasurableSet A_set :=
    (measurableSet_Ici.preimage (measurable_fst.comp measurable_snd)).inter
      ((measurable_ppUpdate D).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hB_meas)
  let g : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ :=
    A_set.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hA_meas
  have hint : Integrable (fun ω ↦ g (X' ω, Z ω)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hg_meas.comp ((hX'_meas.mono hHm le_rfl).prodMk hZ_meas)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hq : (X' ω, Z ω) ∈ A_set <;> simp [g, hq]
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hHm hX'_meas hZ_meas hZ_indep.symm hg_meas.stronglyMeasurable hint
  have hW_law : νW = volume.withDensity (fun z ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin d)) (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) z)) :=
    multivariateGaussian_zero_smul_one_eq_withDensity hσ
  have hpt (x' : EuclideanSpace ℝ (Fin d)) :
      (1 - rA) * (α * Measure.real volume B) ≤ ∫ z, g (x', z) ∂(νLoud.prod νW) := by
    have hg_prod_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ g (x', z))
        (νLoud.prod νW) := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hq : (x', z) ∈ A_set <;> simp [g, hq]
    rw [integral_prod _ hg_prod_int]
    have hsplit : ∀ u : ℝ,
        ∫ w : EuclideanSpace ℝ (Fin d), g (x', (u, w)) ∂νW =
          (Set.Ici rA).indicator (fun _ ↦
            ∫ w : EuclideanSpace ℝ (Fin d),
              {w | ppUpdate D x' w ∈ B}.indicator (fun _ ↦ (1 : ℝ)) w ∂νW) u := fun u ↦ by
      by_cases hu : rA ≤ u
      · rw [Set.indicator_of_mem hu]
        congr 1 with w
        by_cases hw : ppUpdate D x' w ∈ B <;> simp [g, A_set, hu, hw]
      · rw [Set.indicator_of_notMem hu]
        have hzero : (fun w : EuclideanSpace ℝ (Fin d) ↦ g (x', (u, w))) = fun _ ↦ 0 := by
          ext w; simp [g, A_set, hu]
        rw [hzero, integral_zero]
    simp_rw [hsplit]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
    have hIci_real : νLoud.real (Set.Ici rA) = 1 - rA := by
      rw [Measure.real, TauCeti.Probability.uniformMeasure_Ici zero_lt_one hrA0, sub_zero, div_one,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hrA1.le)]
    rw [hIci_real]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hrA1.le)
    have hW_id : (νW.map id) = volume.withDensity (fun z ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal
          (0 : EuclideanSpace ℝ (Fin d)) (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) z)) := by
      simpa using hW_law
    have hce := ae_le_condExp_ppUpdateWith_mem (mG := ⊥) bot_le hχ
      (measurable_const : Measurable[⊥] (fun _ : EuclideanSpace ℝ (Fin d) ↦ x'))
      measurable_id (ProbabilityTheory.indep_bot_left _) hW_id hp hB_meas hBD
    let indB : EuclideanSpace ℝ (Fin d) → ℝ :=
      {w | ppUpdate D x' w ∈ B}.indicator (fun _ ↦ (1 : ℝ))
    calc
      α * Measure.real volume B
        = ∫ _ : EuclideanSpace ℝ (Fin d), α * Measure.real volume B ∂νW := by
            rw [integral_const]; simp [Measure.real]
      _ ≤ ∫ w, (νW[indB | ⊥]) w ∂νW :=
            integral_mono_ae (integrable_const _) integrable_condExp hce
      _ = ∫ w, indB w ∂νW := integral_condExp bot_le
  have hH_bound : (fun _ : ℕ → BATInnovation n d ↦ (1 - rA) * (α * Measure.real volume B)) ≤ᵐ[μ]
      μ[fun ω ↦ g (X' ω, Z ω) | ℋ t] := by
    filter_upwards [hfreeze] with ω hω; rw [hω, hZ_law]; exact hpt (X' ω)
  have hF_bound : (fun _ : ℕ → BATInnovation n d ↦ (1 - rA) * (α * Measure.real volume B)) ≤ᵐ[μ]
      μ[fun ω ↦ g (X' ω, Z ω) | ℱ t] := by
    have hmono := condExp_mono (integrable_const _) integrable_condExp hH_bound (m := ℱ t)
    rw [condExp_const (ℱ.le t)] at hmono
    exact hmono.trans_eq (condExp_condExp_of_le hFH hHm)
  let ens := fun s ω' ↦ batEnsemble (hmBATTrajectory D expl f r₀ rA X₀ V₀ s ω')
  have hadapt := hmBAT_adapted_batEnsemble hD expl hf r₀ rA hX₀ V₀
  have hinv := hmBAT_isDomainInvariant hD expl f r₀ rA hX₀ V₀
  have hB_compact : IsCompact B := ProperSpace.isCompact_closedBall c r
  have hB_ne : B.Nonempty := Metric.nonempty_closedBall.mpr hr.le
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := hB_compact.exists_isMaxOn hB_ne (hf.mono hBD)
  let S : Set (ℕ → BATInnovation n d) := {ω' | f y_max ≤ swarmMinVal f (ens t ω')}
  have hS_measF : MeasurableSet[ℱ t] S :=
    measurableSet_le measurable_const (measurable_swarmMinVal hf (hinv.mem t) (hadapt t))
  have hS_meas : MeasurableSet S := ℱ.le t S hS_measF
  let Hi : Set (ℕ → BATInnovation n d) := {ω' | ens (t + 1) ω' (Sum.inl i₀) ∈ B}
  have hHi_meas : MeasurableSet Hi :=
    ((measurable_pi_apply (Sum.inl i₀)).comp
      ((hadapt (t + 1)).mono (ℱ.le (t + 1)) le_rfl)) hB_meas
  have hHi_int : Integrable (Hi.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hHi_meas
  have hind_le : ∀ ω', S.indicator (fun ω'' ↦ g (X' ω'', Z ω'')) ω' ≤
      S.indicator (Hi.indicator (fun _ ↦ (1 : ℝ))) ω' := fun ω' ↦ by
    by_cases hωS : ω' ∈ S
    · rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS]
      dsimp only [g]
      by_cases hcond : (X' ω', Z ω') ∈ A_set
      · rw [Set.indicator_of_mem hcond]
        have hx'_in_D : (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω').pos i₀ ∈ D :=
          (hmBATTrajectory_invariants hD expl f r₀ rA hX₀ V₀ t ω').1 i₀
        have hf_le : f (ppUpdate D (X' ω') (Z ω').2) ≤
            f ((hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω').pos i₀) :=
          (hy_max hcond.2).trans (hωS.trans (swarmMinVal_le f (ens t ω') (Sum.inl i₀)))
        have hmem_Hi : ω' ∈ Hi := by
          change (hmBATTrajectory D expl f r₀ rA X₀ V₀ (t + 1) ω').pos i₀ ∈ B
          rw [hmBATTrajectory_succ, hmBATStep_pos, hmBATCandidate_of_mem D hi₀]
          change batAcceptPos D f rA (Z ω').1
            ((hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω').pos i₀)
            (ppUpdate D (X' ω') (Z ω').2) ∈ B
          rw [batAcceptPos_eq_of_ge_of_le hD f hcond.1 hx'_in_D hf_le]
          exact hcond.2
        rw [Set.indicator_of_mem hmem_Hi]
      · rw [Set.indicator_of_notMem hcond]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω'
    · simp [hωS]
  have h1 := (condExp_indicator hint hS_measF).symm
  have h2 := condExp_mono (hint.indicator hS_meas) (hHi_int.indicator hS_meas)
    (Eventually.of_forall hind_le) (m := ℱ t)
  have h3 := condExp_indicator hHi_int hS_measF
  filter_upwards [hF_bound, h1.trans_le (h2.trans_eq h3)] with ω hω_ge hω_ind hB_imp
  have hωS : ω ∈ S := hB_imp y_max hy_max_mem
  rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS] at hω_ind
  have hle_i₀ : (1 - rA) * α * Measure.real volume B ≤ condProb μ ℱ t Hi ω := by
    rw [mul_assoc]
    exact hω_ge.trans hω_ind
  exact hle_i₀.trans <| Finset.le_sup'
    (fun idx ↦ condProb μ ℱ t {ω' | ens (t + 1) ω' idx ∈ B} ω)
    (Finset.mem_univ (Sum.inl i₀))

/-- **Condition `(C2)` for `mBAT` under Gaussian perturbations**. -/
theorem mBAT_isExploratory {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (r₀ : ℝ)
    {rA : ℝ} (hrA0 : 0 ≤ rA) (hrA1 : rA < 1)
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {X₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ i, X₀ i ∈ D)
    (V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsExploratorySwarm (mBATMeasure n d fMin fMax σEps σ)
      (innovationFiltration (BATInnovation n d)) D f
      (fun t ω ↦ batEnsemble (mBATTrajectory D f r₀ rA X₀ V₀ t ω)) :=
  hmBAT_isExploratory hD Set.univ_nonempty hf r₀ hrA0 hrA1 hfreq σEps hσ hX₀ V₀

/-- **Almost-sure global convergence of Heterogeneous Perturbation-Projection BAT (`hmBAT`,
Section IV)**: if `D` is compact, `f` is continuous on `D` with at least one global minimizer in
`interior D`, `expl` is nonempty, `0 ≤ rA < 1`, `fMin < fMax`, `0 < σ`, and `X₀` lies in `D`, then
`f (gbest)` along `hmBATTrajectory` converges almost surely to `sInf (f '' D)` under
`mBATMeasure n d fMin fMax σEps σ`. -/
theorem hmBAT_ae_tendsto_sInf {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {expl : Set (Fin n)} (hexpl : expl.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (r₀ : ℝ) {rA : ℝ} (hrA0 : 0 ≤ rA) (hrA1 : rA < 1)
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mBATMeasure n d fMin fMax σEps σ,
      Filter.Tendsto (fun t ↦ f (hmBATTrajectory D expl f r₀ rA X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) := by
  let _ : IsProbabilityMeasure (mBATMeasure n d fMin fMax σEps σ) :=
    isProbabilityMeasure_mBATMeasure n d hfreq σEps σ
  have hae := ae_tendsto_swarmMinVal_sInf hD hf hmin
    (hmBAT_adapted_batEnsemble hD expl hf r₀ rA hX₀ V₀)
    (hmBAT_isDomainInvariant hD expl f r₀ rA hX₀ V₀)
    (hmBAT_isExploratory hD hexpl hf r₀ hrA0 hrA1 hfreq σEps hσ hX₀ V₀)
    (hmBAT_isTimeImproving (mBATMeasure n d fMin fMax σEps σ) hD expl f r₀ rA hX₀ V₀)
  filter_upwards [hae] with ω hω
  simpa only [swarmMinVal_batEnsemble_hmBATTrajectory hD expl f r₀ rA hX₀ V₀ _ ω] using hω

/-- **Almost-sure global convergence of `mBAT`**: if `f` is continuous on a compact subset
`D ⊆ EuclideanSpace ℝ (Fin d)` and attains its minimum on `D` at least once in `interior D`, then
for any `0 ≤ rA < 1`, `fMin < fMax`, `0 < σ`, and initial positions `X₀` in `D`, the global-best
value `f (gbest)` of `mBAT` converges almost surely to `sInf (f '' D)`. -/
theorem mBAT_ae_tendsto_sInf {d n : ℕ} [NeZero n]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (r₀ : ℝ) {rA : ℝ} (hrA0 : 0 ≤ rA) (hrA1 : rA < 1)
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mBATMeasure n d fMin fMax σEps σ,
      Filter.Tendsto (fun t ↦ f (mBATTrajectory D f r₀ rA X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmBAT_ae_tendsto_sInf hD Set.univ_nonempty hf hmin r₀ hrA0 hrA1 hfreq σEps hσ X₀ V₀ hX₀

/-- Specialization of `hmBAT_ae_tendsto_sInf` to the canonical first-half exploration split
`batFirstHalf n` whenever `2 ≤ n`. -/
theorem hmBAT_firstHalf_ae_tendsto_sInf {d n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (r₀ : ℝ) {rA : ℝ} (hrA0 : 0 ≤ rA) (hrA1 : rA < 1)
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mBATMeasure n d fMin fMax σEps σ,
      Filter.Tendsto
        (fun t ↦ f (hmBATTrajectory D (batFirstHalf n) f r₀ rA X₀ V₀ t ω).gbest)
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmBAT_ae_tendsto_sInf hD (batFirstHalf_nonempty hn) hf hmin r₀ hrA0 hrA1 hfreq σEps hσ X₀ V₀ hX₀

end BATConvergenceTheorems

/-! ### 2. Rastrigin Benchmark Instantiation and Post-Filter Ordering Counterexample -/

section RastriginAndOrderingCounterexample

/-- **Intended-domain multi-modal instantiation for `mBAT`**: on `hypercubeBox d 5` (`[-5, 5]^d`,
`d ≥ 1`), `rastriginFun d` possesses strict suboptimal interior local minima, yet `mBAT` under the
Section V-A experimental configuration (`n = 32`, `Q_min = 0`, `Q_max = 100`, `r_0 = 0.5`,
`r_A = 0.5`, local-walk variance `0.001 ^ 2`, PP Gaussian variance `0.005 ^ 2`) initialized at the
origin converges almost surely to the global minimum value `0`. -/
theorem mBAT_rastrigin_paper_ae_tendsto_zero (d : ℕ) [NeZero d] :
    (∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧ 0 < rastriginFun d x_loc) ∧
    ∀ᵐ ω ∂mBATMeasure 32 d 0 100 (0.001 ^ 2) (0.005 ^ 2),
      Filter.Tendsto
        (fun t ↦ rastriginFun d
          (mBATTrajectory (hypercubeBox d 5) (rastriginFun d) 0.5 0.5 0 0 t ω).gbest)
        Filter.atTop (nhds 0) := by
  refine ⟨exists_strict_suboptimal_localMin_rastriginFun (by norm_num : (5 / 4 : ℝ) < 5), ?_⟩
  have hconv := mBAT_ae_tendsto_sInf (n := 32)
    (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.5 (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0.5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 100) (0.001 ^ 2) (by norm_num : (0 : ℝ) < 0.005 ^ 2) 0 0
    (fun _ ↦ zero_mem_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5))
  rwa [sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)] at hconv

/-- **Intended-domain multi-modal instantiation for first-half `hmBAT`**: under the Section V-A
experimental configuration (`n = 32`, `Q_min = 0`, `Q_max = 100`, `r_0 = 0.5`, `r_A = 0.5`,
`σ_ε = 0.001 ^ 2`, `σ = 0.005 ^ 2`) on `hypercubeBox d 5`, perturbing only the first `16` bats
(`batFirstHalf 32`) while purely projecting the remaining `16` bats guarantees almost-sure
convergence to the global minimum `0` of `rastriginFun d`. -/
theorem hmBAT_firstHalf_rastrigin_paper_ae_tendsto_zero (d : ℕ) [NeZero d] :
    (∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧ 0 < rastriginFun d x_loc) ∧
    ∀ᵐ ω ∂mBATMeasure 32 d 0 100 (0.001 ^ 2) (0.005 ^ 2),
      Filter.Tendsto
        (fun t ↦ rastriginFun d
          (hmBATTrajectory (hypercubeBox d 5) (batFirstHalf 32) (rastriginFun d)
            0.5 0.5 0 0 t ω).gbest)
        Filter.atTop (nhds 0) := by
  refine ⟨exists_strict_suboptimal_localMin_rastriginFun (by norm_num : (5 / 4 : ℝ) < 5), ?_⟩
  have hconv := hmBAT_firstHalf_ae_tendsto_sInf (n := 32) (by decide : 2 ≤ 32)
    (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.5 (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0.5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 100) (0.001 ^ 2) (by norm_num : (0 : ℝ) < 0.005 ^ 2) 0 0
    (fun _ ↦ zero_mem_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5))
  rwa [sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)] at hconv

/-- **Multi-modal Rastrigin convergence from a strict suboptimal interior local minimum**: in any
positive dimension `d` (`[NeZero d]`), there exists an interior strict suboptimal local minimum
`x_loc` of `rastriginFun d` in `hypercubeBox d 5` (`0 < rastriginFun d x_loc`) such that both
`mBAT` and canonical first-half `hmBAT` initialized at `X₀ = fun _ ↦ x_loc` and `V₀ = 0` under
the Section V-A configuration converge almost surely to the global minimum value `0`. -/
theorem mBAT_and_hmBAT_from_rastrigin_localMin (d : ℕ) [NeZero d] :
    ∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧
      0 < rastriginFun d x_loc ∧
      (∀ᵐ ω ∂mBATMeasure 32 d 0 100 (0.001 ^ 2) (0.005 ^ 2),
        Filter.Tendsto
          (fun t ↦ rastriginFun d
            (mBATTrajectory (hypercubeBox d 5) (rastriginFun d) 0.5 0.5
              (fun _ ↦ x_loc) 0 t ω).gbest)
          Filter.atTop (nhds 0)) ∧
      (∀ᵐ ω ∂mBATMeasure 32 d 0 100 (0.001 ^ 2) (0.005 ^ 2),
        Filter.Tendsto
          (fun t ↦ rastriginFun d
            (hmBATTrajectory (hypercubeBox d 5) (batFirstHalf 32) (rastriginFun d) 0.5 0.5
              (fun _ ↦ x_loc) 0 t ω).gbest)
          Filter.atTop (nhds 0)) := by
  obtain ⟨x_loc, hx_int, hx_locMin, hx_pos⟩ :=
    exists_strict_suboptimal_localMin_rastriginFun (d := d) (by norm_num : (5 / 4 : ℝ) < 5)
  have hx_mem : x_loc ∈ hypercubeBox d 5 := interior_subset hx_int
  have hmBAT := mBAT_ae_tendsto_sInf (n := 32)
    (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.5 (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0.5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 100) (0.001 ^ 2) (by norm_num : (0 : ℝ) < 0.005 ^ 2)
    (fun _ : Fin 32 ↦ x_loc) 0 (fun _ ↦ hx_mem)
  rw [sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)] at hmBAT
  have hhmBAT := hmBAT_firstHalf_ae_tendsto_sInf (n := 32) (by decide : 2 ≤ 32)
    (isCompact_hypercubeBox d 5)
    (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) < 5))
    0.5 (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num : (0.5 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 100) (0.001 ^ 2) (by norm_num : (0 : ℝ) < 0.005 ^ 2)
    (fun _ : Fin 32 ↦ x_loc) 0 (fun _ ↦ hx_mem)
  rw [sInf_rastriginFun_hypercubeBox (by norm_num : (0 : ℝ) ≤ 5)] at hhmBAT
  exact ⟨x_loc, hx_int, hx_locMin, hx_pos, hmBAT, hhmBAT⟩

/-- Literal post-step-3 perturbation-projection step obtained if equation `` is
applied *after* step 3 without greedy acceptance filtering before step 4. -/
def postFilterMBATStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) : BATState n d :=
  let v' := batNextVel ξ.1.1.1 s
  let x' := fun i ↦ ppUpdate D (s.pos i + v' i) (ξ.2 i)
  { pos := x', vel := v', gbest := x' (ParticleSwarm.bestParticleIdx f x') }

/-- Sample-path trajectory generated by `postFilterMBATStep` from `batInit f X₀ V₀`. -/
def postFilterMBATTrajectory {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → BATInnovation n d) → BATState n d
  | 0, _ => batInit f X₀ V₀
  | t + 1, ω => postFilterMBATStep D f (postFilterMBATTrajectory D f X₀ V₀ t ω) (ω t)

/-- Alternative literal post-step-3 perturbation-projection step obtained if equation
`` is applied to the output of `batAcceptPos` (step 3) before step 4. -/
@[expose] def postStep3PPBATStep {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) : BATState n d :=
  let s3 := batStep D f r₀ rA s ξ.1
  let x' := fun i ↦ ppUpdate D (s3.pos i) (ξ.2 i)
  { pos := x', vel := s3.vel, gbest := x' (ParticleSwarm.bestParticleIdx f x') }

/-- Definitional unfolding of `Papers.arxiv_2103_11113.postStep3PPBATStep`. -/
theorem postStep3PPBATStep_def {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) :
    postStep3PPBATStep D f r₀ rA s ξ =
      let s3 := batStep D f r₀ rA s ξ.1
      let x' := fun i ↦ ppUpdate D (s3.pos i) (ξ.2 i)
      { pos := x', vel := s3.vel, gbest := x' (ParticleSwarm.bestParticleIdx f x') } := rfl

@[simp, grind =]
theorem postStep3PPBATStep_pos {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ) (s : BATState n d)
    (ξ : BATInnovation n d) (i : Fin n) :
    (postStep3PPBATStep D f r₀ rA s ξ).pos i =
      ppUpdate D ((batStep D f r₀ rA s ξ.1).pos i) (ξ.2 i) := rfl

/-- Sample-path trajectory generated by `postStep3PPBATStep` from `batInit f X₀ V₀`. -/
@[expose] def postStep3PPBATTrajectory {d n : ℕ} [NeZero n] (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → BATInnovation n d) → BATState n d
  | 0, _ => batInit f X₀ V₀
  | t + 1, ω =>
    postStep3PPBATStep D f r₀ rA (postStep3PPBATTrajectory D f r₀ rA X₀ V₀ t ω) (ω t)

@[simp, grind =]
theorem postStep3PPBATTrajectory_zero {d n : ℕ} [NeZero n]
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ℕ → BATInnovation n d) :
    postStep3PPBATTrajectory D f r₀ rA X₀ V₀ 0 ω = batInit f X₀ V₀ := rfl

@[simp, grind =]
theorem postStep3PPBATTrajectory_succ {d n : ℕ} [NeZero n]
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ rA : ℝ)
    (X₀ V₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → BATInnovation n d) :
    postStep3PPBATTrajectory D f r₀ rA X₀ V₀ (t + 1) ω =
      postStep3PPBATStep D f r₀ rA
        (postStep3PPBATTrajectory D f r₀ rA X₀ V₀ t ω) (ω t) := rfl

private lemma batAcceptPos_sphereFun_zero {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (h0_D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    (rA rLoud : ℝ) (yCand : EuclideanSpace ℝ (Fin d)) :
    batAcceptPos D (sphereFun d) rA rLoud 0 yCand = 0 := by
  classical
  rw [batAcceptPos_def, CompactProjection.metricProjection_eq_self hD h0_D, sphereFun_zero]
  split_ifs with hcond
  · rfl
  · push Not at hcond
    exact (sphereFun_eq_zero_iff d yCand).mp (le_antisymm hcond.2 (sphereFun_nonneg d yCand))

private lemma swarmMinVal_batEnsemble_batInit_sphereFun_zero (d n : ℕ) [NeZero n] :
    swarmMinVal (sphereFun d)
      (batEnsemble (batInit (sphereFun d) (0 : Fin n → EuclideanSpace ℝ (Fin d)) 0)) = 0 := by
  refine le_antisymm ?_ (le_swarmMinVal_iff.mpr fun idx ↦ sphereFun_nonneg d _)
  exact (swarmMinVal_le (sphereFun d) _ (Sum.inl 0)).trans_eq (by simp)

private lemma lt_swarmMinVal_batEnsemble_of_forall_pos {d n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {s : BATState n d}
    (hpos : ∀ i : Fin n, 0 < f (s.pos i))
    (hgbest : s.gbest = s.pos (ParticleSwarm.bestParticleIdx f s.pos)) :
    0 < swarmMinVal f (batEnsemble s) := by
  rw [lt_swarmMinVal_iff]
  rintro (i | _)
  · exact hpos i
  · rw [batEnsemble_inr, hgbest]
    exact hpos _

private lemma exists_pos_measure_sphere_event (d n : ℕ) [NeZero d]
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ E : Set (ℕ → BATInnovation n d),
      0 < mBATMeasure n d fMin fMax σEps σ E ∧
      ∀ ω ∈ E, ∀ i : Fin n,
        (ω 0).2 i ∈ hypercubeBox d 1 ∧ 0 < sphereFun d ((ω 0).2 i) := by
  set D := hypercubeBox d 1
  have hD : IsCompact D := isCompact_hypercubeBox d 1
  have h0_D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D := zero_mem_hypercubeBox zero_le_one
  let _ : IsProbabilityMeasure (batPreNoiseMeasure n d fMin fMax σEps) :=
    isProbabilityMeasure_batPreNoiseMeasure n d hfreq σEps
  let _ : IsProbabilityMeasure (mBATStepMeasure n d fMin fMax σEps σ) :=
    isProbabilityMeasure_mBATStepMeasure n d hfreq σEps σ
  let c₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 / 2 : ℝ)
  set B₀ := Metric.closedBall c₀ (1 / 4 : ℝ)
  have hB₀_meas : MeasurableSet B₀ := Metric.isClosed_closedBall.measurableSet
  have hB₀_sub : B₀ ⊆ D := by
    intro z hz
    rw [mem_hypercubeBox_iff]
    intro j
    have hnorm : ‖z - c₀‖ ≤ 1 / 4 := by simpa [B₀, Metric.mem_closedBall, dist_eq_norm] using hz
    have hcoord_sq : (z j - c₀ j) ^ 2 ≤ ‖z - c₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have hj_eq : (z j - c₀ j) ^ 2 = inner ℝ ((z - c₀) j) ((z - c₀) j) := by simp [sq]
      rw [hj_eq]
      exact Finset.single_le_sum (fun k _ ↦ real_inner_self_nonneg) (Finset.mem_univ j)
    have hbounds : -(1 / 4 : ℝ) ≤ z j - c₀ j ∧ z j - c₀ j ≤ 1 / 4 := by
      have hsq : (z j - c₀ j) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        hcoord_sq.trans (by nlinarith [norm_nonneg (z - c₀)])
      exact abs_le_of_sq_le_sq' hsq (by norm_num)
    by_cases hj0 : j = 0
    · subst hj0
      have hc0 : c₀ 0 = 1 / 2 := by simp [c₀]
      exact ⟨by linarith, by linarith⟩
    · have hcj : c₀ j = 0 := by simp [c₀, hj0]
      exact ⟨by linarith, by linarith⟩
  have hB₀_pos_f : ∀ z ∈ B₀, 0 < sphereFun d z := fun z hz ↦ by
    have hnorm : ‖z - c₀‖ ≤ 1 / 4 := by simpa [B₀, Metric.mem_closedBall, dist_eq_norm] using hz
    have hcoord_sq : (z 0 - c₀ 0) ^ 2 ≤ ‖z - c₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      have h0_eq : (z 0 - c₀ 0) ^ 2 = inner ℝ ((z - c₀) 0) ((z - c₀) 0) := by simp [sq]
      rw [h0_eq]
      exact Finset.single_le_sum (fun k _ ↦ real_inner_self_nonneg) (Finset.mem_univ 0)
    have hbounds : -(1 / 4 : ℝ) ≤ z 0 - 1 / 2 ∧ z 0 - 1 / 2 ≤ 1 / 4 := by
      have hc0 : c₀ 0 = 1 / 2 := by simp [c₀]
      rw [← hc0]
      exact abs_le_of_sq_le_sq' (hcoord_sq.trans (by nlinarith [norm_nonneg (z - c₀)]))
        (by norm_num)
    have hz0 : 1 / 4 ≤ z 0 := by linarith [hbounds.1]
    have h0_le : (z 0) ^ 2 ≤ sphereFun d z := by
      rw [sphereFun_def]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k)) (Finset.mem_univ 0)
    exact lt_of_lt_of_le (by nlinarith) h0_le
  let νW : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))
  obtain ⟨α, hα, hp⟩ := exists_hasUniformLowerDensityOn_multivariateGaussian hD hσ
  have hνW_pos : 0 < νW B₀ := by
    have hvol_pos : 0 < volume B₀ :=
      lt_of_lt_of_le
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
        (measure_mono Metric.ball_subset_closedBall)
    dsimp only [νW]
    rw [multivariateGaussian_zero_smul_one_eq_withDensity hσ, withDensity_apply _ hB₀_meas]
    have hlint : ENNReal.ofReal α * volume B₀ ≤
        ∫⁻ z in B₀, ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal 0
            (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) z) ∂volume := by
      rw [← setLIntegral_const B₀ (ENNReal.ofReal α)]
      refine lintegral_mono_ae <| (ae_restrict_iff' hB₀_meas).mpr <| Eventually.of_forall
        fun z hz ↦ ?_
      have hsub := hp.lt_sub h0_D (hB₀_sub hz)
      simpa using ENNReal.ofReal_le_ofReal hsub.le
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hα).ne' hvol_pos.ne') hlint
  let S0 : Set (BATInnovation n d) :=
    (Set.univ : Set (BATPreNoise n d)) ×ˢ Set.univ.pi (fun _ : Fin n ↦ B₀)
  let E : Set (ℕ → BATInnovation n d) := (fun ω ↦ ω 0) ⁻¹' S0
  refine ⟨E, ?_, fun ω hωE i ↦ ⟨hB₀_sub (hωE.2 i trivial), hB₀_pos_f _ (hωE.2 i trivial)⟩⟩
  have heval0 : Measurable (fun ω : ℕ → BATInnovation n d ↦ ω 0) := measurable_pi_apply 0
  have hS0 : MeasurableSet S0 :=
    MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ ↦ hB₀_meas)
  dsimp only [E]
  rw [← Measure.map_apply heval0 hS0, mBATMeasure_def, Measure.infinitePi_map_eval,
    mBATStepMeasure_def, Measure.prod_prod, measure_univ, one_mul,
    batGaussianVecMeasure_def, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hνW_pos.ne')

/-- **Counterexample to post-filter ordering of ``**: in any positive dimension
`d` (`[NeZero d]`) and cauldron size `n` (`[NeZero n]`), on the compact domain `hypercubeBox d 1`
with the continuous objective `sphereFun d` (whose unique global minimum `0` lies in
`interior (hypercubeBox d 1)`), applying `` after step 3 without greedy
acceptance (`postFilterMBATTrajectory`) violates `IsTimeImprovingSwarm` (`(C3)`) under
`mBATMeasure n d fMin fMax σEps σ` for every `fMin < fMax` and `0 < σ`. -/
theorem postFilterMBAT_not_isTimeImproving {d n : ℕ} [NeZero d] [NeZero n]
    {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsTimeImprovingSwarm (mBATMeasure n d fMin fMax σEps σ) (sphereFun d)
      (fun t ω ↦ batEnsemble
        (postFilterMBATTrajectory (hypercubeBox d 1) (sphereFun d) 0 0 t ω)) := by
  intro hC3
  set D := hypercubeBox d 1
  have hD : IsCompact D := isCompact_hypercubeBox d 1
  have h0_D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D := zero_mem_hypercubeBox zero_le_one
  obtain ⟨E, hμE_pos, hE⟩ := exists_pos_measure_sphere_event d n hfreq σEps hσ
  have hnull : mBATMeasure n d fMin fMax σEps σ E = 0 := by
    refine measure_mono_null (fun ω hωE ↦ ?_) (ae_iff.mp (hC3 0))
    intro hle
    have h0_val : swarmMinVal (sphereFun d)
        (batEnsemble (postFilterMBATTrajectory D (sphereFun d) 0 0 0 ω)) = 0 :=
      swarmMinVal_batEnsemble_batInit_sphereFun_zero d n
    have hpos_i : ∀ i : Fin n,
        (postFilterMBATTrajectory D (sphereFun d) 0 0 1 ω).pos i = (ω 0).2 i := fun i ↦ by
      change ppUpdate D
        ((batInit (sphereFun d) 0 0).pos i + batNextVel (ω 0).1.1.1 (batInit (sphereFun d) 0 0) i)
        ((ω 0).2 i) = (ω 0).2 i
      have hzero_arg :
          (batInit (sphereFun d) 0 0).pos i +
            batNextVel (ω 0).1.1.1 (batInit (sphereFun d) 0 0) i = 0 := by
        simp
      rw [hzero_arg, ppUpdate_def, ppUpdateWith_def,
        CompactProjection.metricProjection_eq_self hD h0_D, zero_add,
        CompactProjection.metricProjection_eq_self hD (hE ω hωE i).1]
    have h1_pos : 0 < swarmMinVal (sphereFun d)
        (batEnsemble (postFilterMBATTrajectory D (sphereFun d) 0 0 1 ω)) :=
      lt_swarmMinVal_batEnsemble_of_forall_pos
        (fun i ↦ (hpos_i i).symm ▸ (hE ω hωE i).2) rfl
    exact not_lt_of_ge (hle.trans_eq h0_val) h1_pos
  exact hμE_pos.ne' hnull

/-- **Counterexample to post-step-3 PP ordering applied to the output of `batAcceptPos`**: in any
positive dimension `d` (`[NeZero d]`) and cauldron size `n` (`[NeZero n]`), on `hypercubeBox d 1`
with `sphereFun d`, applying `` to `(batStep D f r₀ rA s ξ.1).pos` before step 4
(`postStep3PPBATTrajectory`) also violates `IsTimeImprovingSwarm` (`(C3)`) under
`mBATMeasure n d fMin fMax σEps σ` for every `r₀`, `rA`, `fMin < fMax`, `σEps`, and `0 < σ`. -/
theorem postStep3PPBAT_not_isTimeImproving {d n : ℕ} [NeZero d] [NeZero n]
    (r₀ rA : ℝ) {fMin fMax : ℝ} (hfreq : fMin < fMax) (σEps : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsTimeImprovingSwarm (mBATMeasure n d fMin fMax σEps σ) (sphereFun d)
      (fun t ω ↦ batEnsemble
        (postStep3PPBATTrajectory (hypercubeBox d 1) (sphereFun d) r₀ rA 0 0 t ω)) := by
  intro hC3
  set D := hypercubeBox d 1
  have hD : IsCompact D := isCompact_hypercubeBox d 1
  have h0_D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D := zero_mem_hypercubeBox zero_le_one
  obtain ⟨E, hμE_pos, hE⟩ := exists_pos_measure_sphere_event d n hfreq σEps hσ
  have hnull : mBATMeasure n d fMin fMax σEps σ E = 0 := by
    refine measure_mono_null (fun ω hωE ↦ ?_) (ae_iff.mp (hC3 0))
    intro hle
    have h0_val : swarmMinVal (sphereFun d)
        (batEnsemble (postStep3PPBATTrajectory D (sphereFun d) r₀ rA 0 0 0 ω)) = 0 :=
      swarmMinVal_batEnsemble_batInit_sphereFun_zero d n
    have hpos_i : ∀ i : Fin n,
        (postStep3PPBATTrajectory D (sphereFun d) r₀ rA 0 0 1 ω).pos i = (ω 0).2 i := fun i ↦ by
      rw [postStep3PPBATTrajectory_succ, postStep3PPBATTrajectory_zero, postStep3PPBATStep_pos]
      have hs3_zero :
          (batStep D (sphereFun d) r₀ rA (batInit (sphereFun d) 0 0) (ω 0).1).pos i = 0 := by
        change batAcceptPos D (sphereFun d) rA ((ω 0).1.2 i) 0 _ = 0
        exact batAcceptPos_sphereFun_zero hD h0_D rA ((ω 0).1.2 i) _
      rw [hs3_zero, ppUpdate_def, ppUpdateWith_def,
        CompactProjection.metricProjection_eq_self hD h0_D, zero_add,
        CompactProjection.metricProjection_eq_self hD (hE ω hωE i).1]
    have h1_pos : 0 < swarmMinVal (sphereFun d)
        (batEnsemble (postStep3PPBATTrajectory D (sphereFun d) r₀ rA 0 0 1 ω)) :=
      lt_swarmMinVal_batEnsemble_of_forall_pos
        (fun i ↦ (hpos_i i).symm ▸ (hE ω hωE i).2) rfl
    exact not_lt_of_ge (hle.trans_eq h0_val) h1_pos
  exact hμE_pos.ne' hnull

end RastriginAndOrderingCounterexample

end Papers.arxiv_2103_11113
