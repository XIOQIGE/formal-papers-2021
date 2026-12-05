module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmina Djordjevic, Sanja Konjik, Darko
   Mitrović, Andrej Novak, "Global Controllability for Quasilinear Non-negative Definite System
   of ODEs and SDEs", arXiv:2106.07585 (v1), https://arxiv.org/abs/2106.07585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07585.Defs

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoProcess
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.NullMeasurable
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stochastic Control Reduction, Expectation ODE Identity, and Counterexamples

This module formalizes the stochastic Section 4 results and counterexamples for Djordjevic,
Konjik, Mitrović, and Novak, *Global Controllability for Quasilinear Non-negative Definite System
of ODEs and SDEs* (`arXiv:2106.07585v1`):

1. **Usual-augmentation Wiener space witness**:
   `exists_completeFilteredWienerSpace_fin_one` constructs a complete probability space carrying a
   continuous 1-dimensional Brownian motion adapted to a null-augmented right-continuous filtration.
2. **Linearized SDE superposition**:
   `linearStochSde_reduce_zero_init` proves the sound Section 4 reduction splitting a linearized
   averaged-control problem into an uncontrolled nonzero-initial-datum solution and a
   zero-initial-datum controlled solution.
3. **Expectation integral and integrating-factor ODE identities**:
   `stochSde_coord_integral_expectation_eq`, `expectation_exp_ode_identity`, and
   `stochSde_expectation_ode_identity` take expectations of Itô SDE solutions, cancel the
   martingale terms, apply Fubini's theorem, and derive the exact integrating-factor equation.
4. **Refutations of Theorems 4.1 and 4.2 and non-vacuity**:
   `thm_T_control_S_existence_refuted` and `thm_main_S_existence_refuted` show (universally over
   every filtered probability space with continuous filtered Brownian motion) that standing
   Conditions `(i)`, `(ii)`, `(iii)` do not guarantee averaged controllability.
   `thm_T_control_S_uniqueness_refuted`, `thm_main_S_uniqueness_refuted`, and
   `exists_uncontrolled_nonzero_stoch_solution` refute uniqueness of `(y, u, Z)` (even with
   `u = 0` fixed), while `thm_stochastic_nonvacuity` exhibits joint satisfiability on the complete
   augmented Wiener space.

## Source correspondence

* `JOTA-Rev-Arxiv.tex`:
  - Section 4 reduction (`y = y₁ + y₂`) and `S`-problem: `linearStochSde_reduce_zero_init`
  - Theorem 4.1: refuted by `thm_T_control_S_existence_refuted` and
    `thm_T_control_S_uniqueness_refuted`
  - Theorem 4.2: refuted by `thm_main_S_existence_refuted` and
    `thm_main_S_uniqueness_refuted`

## Formalization Notes

Both Theorem 4.1 and Theorem 4.2 fail as stated for
both existence and uniqueness; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2106_07585

section PrivateHelpers

private lemma timeMeasure_eq_nnvolume_restrict (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, nnvolume_def]

private lemma timeMeasure_mono_le {s t : ℝ≥0} (hst : s ≤ t) :
    timeMeasure s ≤ timeMeasure t := by
  have h : timeMeasure s = (timeMeasure t).restrict (Set.Ioc 0 s) := by
    rw [timeMeasure_restrict, min_eq_left hst]
  rw [h]
  exact Measure.restrict_le_self

private lemma nonempty_of_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := IsProbabilityMeasure.measure_univ (μ := P)
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hu
  exact zero_ne_one hu

private lemma ae_fst_mem_Ioc_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T := by
  rw [timeMeasure_def]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

private lemma integrable_of_continuous_timeMeasure {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : Continuous f) : Integrable f (timeMeasure t) := by
  have hbdd : BddAbove ((fun s ↦ ‖f s‖) '' Set.Icc (0 : ℝ≥0) t) :=
    (isCompact_Icc.image hf.norm).bddAbove
  let C : ℝ := max 0 (sSup ((fun s ↦ ‖f s‖) '' Set.Icc (0 : ℝ≥0) t))
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  rw [timeMeasure_def]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  exact (le_csSup hbdd ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_right _ _)

private lemma integrableOn_Ioc_of_continuous {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : Continuous f) : IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  change Integrable f (nnvolume.restrict (Set.Ioc 0 t))
  rw [← timeMeasure_eq_nnvolume_restrict]
  exact integrable_of_continuous_timeMeasure hf

private lemma integral_Ioc_nnvolume_eq_interval {t : ℝ≥0} (f : ℝ → ℝ) :
    (∫ s in Set.Ioc 0 t, f (s : ℝ) ∂nnvolume) = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  rw [← timeMeasure_eq_nnvolume_restrict, integral_timeMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [Real.coe_toNNReal s hs.1.le]

private lemma brownianIntegrable_ite_le_const_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_lp : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then H t ω else 0) := by
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then H t ω else 0) := by
    simpa only [WithTop.coe_le_coe] using
      hH_pred.ite_le (isStoppingTime_const ℱ T)
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hind : Function.uncurry (fun t ω ↦ if t ≤ T then H t ω else 0) =
      (Set.Iic T ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) := by
    ext ⟨t, ω⟩
    by_cases ht : t ≤ T <;> simp [ht]
  rw [hind]
  refine (memLp_indicator_iff_restrict
    (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet).mpr ?_
  rw [← Measure.prod_restrict (Set.Iic T) Set.univ, Measure.restrict_univ]
  have hres : (timeMeasure S).restrict (Set.Iic T) = timeMeasure (min S T) := by
    rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Iic, timeMeasure_def]
    congr 1; ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    tauto
  rw [hres]
  exact hH_lp.mono_measure (Measure.prod_mono (timeMeasure_mono_le (min_le_right S T)) le_rfl)

private lemma isL2ContinuousProcess_add {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d : ℕ} {T : ℝ≥0}
    {y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hy₁ : IsL2ContinuousProcess P T y₁) (hy₂ : IsL2ContinuousProcess P T y₂)
    (ha₁ : StronglyAdapted ℱ y₁) (ha₂ : StronglyAdapted ℱ y₂) :
    IsL2ContinuousProcess P T (y₁ + y₂) := by
  rw [isL2ContinuousProcess_iff] at hy₁ hy₂ ⊢
  refine ⟨fun ω ↦ (hy₁.1 ω).add (hy₂.1 ω), ?_⟩
  let S (ω : Ω) : ℝ := sSup ((fun t ↦ ‖(y₁ + y₂) t ω‖) '' Set.Icc (0 : ℝ≥0) T)
  let S₁ (ω : Ω) : ℝ := sSup ((fun t ↦ ‖y₁ t ω‖) '' Set.Icc (0 : ℝ≥0) T)
  let S₂ (ω : Ω) : ℝ := sSup ((fun t ↦ ‖y₂ t ω‖) '' Set.Icc (0 : ℝ≥0) T)
  have haesm : AEStronglyMeasurable S P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    let _ : Countable D := hDc.to_subtype
    have hY_meas (s : ℝ≥0) : Measurable (fun ω ↦ ‖(y₁ + y₂) s ω‖) :=
      (((ha₁ s).add (ha₂ s)).mono (ℱ.le s)).norm.measurable
    have hsup_meas : Measurable (fun ω ↦ ⨆ q : D, ENNReal.ofReal ‖(y₁ + y₂) q.1.1 ω‖) :=
      Measurable.iSup fun q : D ↦ (hY_meas q.1.1).ennreal_ofReal
    refine hsup_meas.ennreal_toReal.aestronglyMeasurable.congr ?_
    refine .of_forall fun ω ↦ ?_
    have hω : Continuous (fun t ↦ (y₁ + y₂) t ω) := (hy₁.1 ω).add (hy₂.1 ω)
    have hcont : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ ‖(y₁ + y₂) s.1 ω‖) :=
      hω.norm.comp continuous_subtype_val
    have hbdd : BddAbove ((fun s ↦ ‖(y₁ + y₂) s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
      (isCompact_Icc.image hω.norm).bddAbove
    have hS_nn : 0 ≤ S ω :=
      (norm_nonneg ((y₁ + y₂) 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hfin : (⨆ q : D, ENNReal.ofReal ‖(y₁ + y₂) q.1.1 ω‖) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup_le fun q ↦
        ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q.1.1, q.1.2, rfl⟩)) ENNReal.ofReal_lt_top)
    have heq_enn : ENNReal.ofReal (S ω) = ⨆ q : D, ENNReal.ofReal ‖(y₁ + y₂) q.1.1 ω‖ := by
      refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
        (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨q.1.1, q.1.2, rfl⟩))
      refine csSup_le ⟨‖(y₁ + y₂) 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        (hcont.continuousAt (x := ⟨t, ht⟩)) ε hε
      obtain ⟨q, hdist, hqD⟩ := Metric.dense_iff.mp hDd ⟨t, ht⟩ δ hδ
      have hlt : dist ‖(y₁ + y₂) q.1 ω‖ ‖(y₁ + y₂) t ω‖ < ε :=
        hclose (Metric.mem_ball.mp hdist)
      rw [Real.dist_eq] at hlt
      have hle_sup : ‖(y₁ + y₂) q.1 ω‖ ≤
          (⨆ x : D, ENNReal.ofReal ‖(y₁ + y₂) x.1.1 ω‖).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact le_iSup (fun x : D ↦ ENNReal.ofReal ‖(y₁ + y₂) x.1.1 ω‖) ⟨q, hqD⟩
      linarith [(abs_lt.mp hlt).1]
    dsimp only
    rw [← heq_enn, ENNReal.toReal_ofReal hS_nn]
  refine (hy₁.2.add hy₂.2).mono haesm (.of_forall fun ω ↦ ?_)
  have hbdd : BddAbove ((fun s ↦ ‖(y₁ + y₂) s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
    (isCompact_Icc.image ((hy₁.1 ω).add (hy₂.1 ω)).norm).bddAbove
  have hbdd₁ : BddAbove ((fun s ↦ ‖y₁ s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
    (isCompact_Icc.image (hy₁.1 ω).norm).bddAbove
  have hbdd₂ : BddAbove ((fun s ↦ ‖y₂ s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
    (isCompact_Icc.image (hy₂.1 ω).norm).bddAbove
  have hS_nn : 0 ≤ S ω :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hS₁_nn : 0 ≤ S₁ ω :=
    (norm_nonneg _).trans (le_csSup hbdd₁ ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hS₂_nn : 0 ≤ S₂ ω :=
    (norm_nonneg _).trans (le_csSup hbdd₂ ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  change ‖S ω‖ ≤ ‖S₁ ω + S₂ ω‖
  rw [Real.norm_of_nonneg hS_nn, Real.norm_of_nonneg (add_nonneg hS₁_nn hS₂_nn)]
  refine csSup_le ⟨‖(y₁ + y₂) 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (norm_add_le (y₁ t ω) (y₂ t ω)).trans
    (add_le_add (le_csSup hbdd₁ ⟨t, ht, rfl⟩) (le_csSup hbdd₂ ⟨t, ht, rfl⟩))

private lemma integrable_eval_of_isL2ContinuousProcess {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {T : ℝ≥0} {y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : IsL2ContinuousProcess P T y) (ha : StronglyAdapted ℱ y) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (y t) P := by
  rw [isL2ContinuousProcess_iff] at hy
  have hm : AEStronglyMeasurable (y t) P := ((ha t).mono (ℱ.le t)).aestronglyMeasurable
  have hmem : MemLp (y t) 2 P := by
    refine hy.2.mono hm (.of_forall fun ω ↦ ?_)
    have hbdd : BddAbove ((fun s ↦ ‖y s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
      (isCompact_Icc.image (hy.1 ω).norm).bddAbove
    have hS_nn : 0 ≤ sSup ((fun s ↦ ‖y s ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    rw [Real.norm_of_nonneg hS_nn]
    exact le_csSup hbdd ⟨t, ⟨zero_le, ht⟩, rfl⟩
  exact hmem.integrable one_le_two

private lemma integrable_coord_eval_of_isL2ContinuousProcess {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {T : ℝ≥0} {y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : IsL2ContinuousProcess P T y) (ha : StronglyAdapted ℱ y)
    (i : Fin d) {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ (y t ω).ofLp i) P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
    (integrable_eval_of_isL2ContinuousProcess hy ha ht)

private lemma integrable_coord_prod_of_isL2ContinuousProcess {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {T : ℝ≥0} {y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hy : IsL2ContinuousProcess P T y) (ha : StronglyAdapted ℱ y) (i : Fin d) :
    Integrable (Function.uncurry fun s ω ↦ (y s ω).ofLp i) ((timeMeasure T).prod P) := by
  rw [isL2ContinuousProcess_iff] at hy
  have hpred : IsStronglyPredictable ℱ y := ha.isStronglyPredictable_of_continuous hy.1
  have hsm : AEStronglyMeasurable (Function.uncurry y) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hmem_vec : MemLp (Function.uncurry y) 2 ((timeMeasure T).prod P) := by
    refine (hy.2.comp_snd (timeMeasure T)).mono hsm ?_
    refine (ae_fst_mem_Ioc_prod T).mono fun ⟨s, ω⟩ hs ↦ ?_
    have hbdd : BddAbove ((fun u ↦ ‖y u ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
      (isCompact_Icc.image (hy.1 ω).norm).bddAbove
    have hS_nn : 0 ≤ sSup ((fun u ↦ ‖y u ω‖) '' Set.Icc (0 : ℝ≥0) T) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    rw [Real.norm_of_nonneg hS_nn]
    exact le_csSup hbdd ⟨s, ⟨zero_le, hs.2⟩, rfl⟩
  have hmem_coord : MemLp (Function.uncurry fun s ω ↦ (y s ω).ofLp i) 2 ((timeMeasure T).prod P) :=
    (memLp_two_euclidean_iff.mp hmem_vec) i
  exact hmem_coord.integrable one_le_two

private lemma mul_setIntegral_Ioc_eq {f g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : Integrable f (timeMeasure t)) (hg : Integrable g (timeMeasure t)) :
    (∫ s in Set.Ioc 0 t, f s ∂nnvolume) * (∫ u in Set.Ioc 0 t, g u ∂nnvolume) =
      ∫ s in Set.Ioc 0 t,
        ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s +
          (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) ∂nnvolume := by
  let μ := timeMeasure t
  have hprod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2}
  let S₂ : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨u, s⟩; simp [S₁, S₂, le_or_gt]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ⟨u, s⟩ h1 h2 ↦ not_lt.mpr h1 h2
  have hsplit : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) =
      (∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ)) + ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
  have hsec1 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s) ∂μ =
        (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s := fun s hs ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ f u * g s) := by
      ext u; by_cases hus : u ≤ s <;> simp [S₁, hus]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1
    change ∫ u in Set.Iic s, f u ∂(timeMeasure t) = ∫ u in Set.Ioc 0 s, f u ∂nnvolume
    have hIic : Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iic, hIic]
  have hsec2 : ∀ s ∈ Set.Ioc 0 t,
      ∫ u, S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u) ∂μ =
        (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s := fun s hs ↦ by
    have hind : (fun u ↦ S₂.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ f p.1 * g p.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ g u * f s) := by
      ext u; by_cases hus : u < s <;> simp [S₂, hus, mul_comm]
    rw [hind, integral_indicator measurableSet_Iio, integral_mul_const]
    congr 1
    change ∫ u in Set.Iio s, g u ∂(timeMeasure t) = ∫ u in Set.Ioc 0 s, g u ∂nnvolume
    have hIio : Set.Iio s ∩ Set.Ioc 0 t = Set.Ioo 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
    rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Iio, hIio]
    have hdiff : Set.Ioc (0 : ℝ≥0) s \ Set.Ioo 0 s ⊆ {s} := fun u ⟨⟨hu0, hus⟩, hnot⟩ ↦
      le_antisymm hus (le_of_not_gt fun hlt ↦ hnot ⟨hu0, hlt⟩)
    have hsing : nnvolume {s} = 0 := by
      rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
        Set.image_singleton, Real.volume_singleton]
    have hempty : Set.Ioo (0 : ℝ≥0) s \ Set.Ioc 0 s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨hu, hnot⟩ ↦ hnot (Set.Ioo_subset_Ioc_self hu)
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hempty, measure_empty], measure_mono_null hdiff hsing⟩)
  have hae_mem : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 t := by
    change ∀ᵐ s ∂(timeMeasure t), s ∈ Set.Ioc 0 t
    rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc
  have h1 : ∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s ∂μ := by
    rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁)]
    exact integral_congr_ae (hae_mem.mono hsec1)
  have h2 : ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s ∂μ := by
    rw [← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂)]
    exact integral_congr_ae (hae_mem.mono hsec2)
  have hint1 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, f u ∂nnvolume) * g s) μ :=
    (hprod.indicator hS₁).integral_prod_right.congr (hae_mem.mono hsec1)
  have hint2 : Integrable (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * f s) μ :=
    (hprod.indicator hS₂).integral_prod_left.congr (hae_mem.mono hsec2)
  have hprod_mul : (∫ s in Set.Ioc 0 t, f s ∂nnvolume) * (∫ u in Set.Ioc 0 t, g u ∂nnvolume) =
      ∫ p, f p.1 * g p.2 ∂(μ.prod μ) := by
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact (integral_prod_mul (μ := μ) (ν := μ) f g).symm
  rw [hprod_mul, hsplit, h1, h2, ← integral_add hint1 hint2]
  change ∫ s, _ ∂(timeMeasure t) = _
  rw [timeMeasure_eq_nnvolume_restrict]

end PrivateHelpers

section WienerWitness

/-- There exists a complete filtered probability space `(Ω, mΩ, P, ℱ, W)` supporting a
continuous one-dimensional filtered Brownian motion on the null-augmented right-continuous
filtration. -/
theorem exists_completeFilteredWienerSpace_fin_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ),
      P.IsComplete ∧ IsProbabilityMeasure P ∧
        (∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P) ∧
        ∀ k : Fin 1, ∀ ω, Continuous (fun t ↦ W k t ω) := by
  have hprob_std : IsProbabilityMeasure stdWienerInfinitePi :=
    (isFilteredPreBrownianReal_singleGluedWiener.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨NullMeasurableSpace SingleWienerSpace stdWienerInfinitePi, inferInstance,
    stdWienerInfinitePi.completion,
    (singleWienerFiltration.nullAugment stdWienerInfinitePi).rightCont,
    fun _ t ω ↦ gluedWienerProcess t ω, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact ⟨by change stdWienerInfinitePi Set.univ = 1; exact hprob_std.measure_univ⟩
  · intro _
    exact isFilteredPreBrownianReal_singleGluedWiener.rightCont_nullAugment
      fun _ ↦ .of_forall fun ω ↦ (continuous_gluedWienerProcess ω).continuousAt.continuousWithinAt
  · intro _ ω
    exact continuous_gluedWienerProcess ω

end WienerWitness

section ReductionAndExpectationODE

/-- Linearized stochastic SDE superposition: adding a solution `(y₁, 0, 0)` with initial value
`y₀` to a solution `(y₂, u, Z)` with initial value `0` yields a solution `(y₁ + y₂, u, Z)`
whose terminal expectation equals the sum of the terminal expectations. -/
theorem linearStochSde_reduce_zero_init {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin n, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (hA : StochConditionI ℱ A) (hB : StochConditionII ℱ B)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hv : IsL2ContinuousProcess P T v)
    {y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ}
    (h₁ : IsStochLinearSdeSolution hW T A B v y₀ y₁ 0 0)
    (h₂ : IsStochLinearSdeSolution hW T A B v 0 y₂ u Z) :
    IsStochLinearSdeSolution hW T A B v y₀ (y₁ + y₂) u Z ∧
      ∫ ω, (y₁ + y₂) T ω ∂P = (∫ ω, y₁ T ω ∂P) + ∫ ω, y₂ T ω ∂P := by
  rw [isStochLinearSdeSolution_iff, isStochSdeSolution_iff] at h₁ h₂ ⊢
  rw [stochConditionI_iff] at hA
  rw [stochConditionII_iff] at hB
  rw [isL2ContinuousProcess_iff] at hv
  have hy₁_int : Integrable (y₁ T) P :=
    integrable_eval_of_isL2ContinuousProcess h₁.1 h₁.2.1 le_rfl
  have hy₂_int : Integrable (y₂ T) P :=
    integrable_eval_of_isL2ContinuousProcess h₂.1 h₂.2.1 le_rfl
  refine ⟨⟨isL2ContinuousProcess_add h₁.1 h₂.1 h₁.2.1 h₂.2.1, fun t ↦ (h₁.2.1 t).add (h₂.2.1 t),
    h₂.2.2.1, h₂.2.2.2.1, ?_, ?_⟩, ?_⟩
  · filter_upwards [h₁.2.2.2.2.1, h₂.2.2.2.2.1] with ω hω₁ hω₂
    simp [hω₁, hω₂]
  · intro t ht i
    have hu_mem : MemLp (Function.uncurry u) 2 ((timeMeasure T).prod P) :=
      (isL2SpaceTimeAdapted_iff _ _ _ _).mp h₂.2.2.1 |>.2
    have hu_int : Integrable (Function.uncurry u) ((timeMeasure T).prod P) :=
      hu_mem.integrable one_le_two
    have hu_ae : ∀ᵐ ω ∂P, Integrable (fun s ↦ u s ω) (timeMeasure T) :=
      hu_int.prod_left_ae
    have hzero_ito (k : Fin n) :
        (hW k).itoIntegral (fun s ω ↦ if s ≤ T then (0 : ℝ) else 0) t =ᵐ[P] 0 := by
      have hfn : (fun s ω ↦ if s ≤ T then (0 : ℝ) else 0) = (0 : ℝ≥0 → Ω → ℝ) := by
        ext s ω; simp
      rw [hfn]
      exact ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t
    have hA_cont (ω : Ω) :
        Continuous (fun s : ℝ≥0 ↦ A ω (s : ℝ) (v (s : ℝ).toNNReal ω)) := by
      have hcont_entry : ∀ r c : Fin d,
          Continuous (fun s : ℝ≥0 ↦ A ω (s : ℝ) (v (s : ℝ).toNNReal ω) r c) := fun r c ↦ by
        have hcomp : (fun s : ℝ≥0 ↦ A ω (s : ℝ) (v (s : ℝ).toNNReal ω) r c) =
            fun s : ℝ≥0 ↦ A ω (s : ℝ) (v s ω) r c := by
          ext s; rw [Real.toNNReal_coe]
        rw [hcomp]
        exact (hA.1 ω r c).continuous.comp (continuous_subtype_val.prodMk (hv.1 ω))
      exact continuous_matrix fun r c ↦ hcont_entry r c
    have hB_cont (ω : Ω) :
        Continuous (fun s : ℝ≥0 ↦ B ω (s : ℝ) (v (s : ℝ).toNNReal ω)) := by
      have hcont_entry : ∀ r : Fin d, ∀ c : Fin n,
          Continuous (fun s : ℝ≥0 ↦ B ω (s : ℝ) (v (s : ℝ).toNNReal ω) r c) := fun r c ↦ by
        have hcomp : (fun s : ℝ≥0 ↦ B ω (s : ℝ) (v (s : ℝ).toNNReal ω) r c) =
            fun s : ℝ≥0 ↦ B ω (s : ℝ) (v s ω) r c := by
          ext s; rw [Real.toNNReal_coe]
        rw [hcomp]
        exact (hB.1 ω r c).continuous.comp (continuous_subtype_val.prodMk (hv.1 ω))
      exact continuous_matrix fun r c ↦ hcont_entry r c
    obtain ⟨C_B, hCB⟩ := hB.2.1
    have hy1_cont := ((isL2ContinuousProcess_iff _ _ _).mp h₁.1).1
    have hy2_cont := ((isL2ContinuousProcess_iff _ _ _).mp h₂.1).1
    filter_upwards [h₁.2.2.2.2.2 t ht i, h₂.2.2.2.2.2 t ht i,
      ae_all_iff.mpr hzero_ito, hu_ae] with ω hω₁ hω₂ hωz hωu
    have hd1_int : IntegrableOn
        (fun s : ℝ≥0 ↦ -(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₁ s ω).ofLp) i +
          (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (0 : Fin n → ℝ)) i)
        (Set.Ioc 0 t) nnvolume := by
      refine integrableOn_Ioc_of_continuous ?_
      have hmul : Continuous (fun s : ℝ≥0 ↦
          -(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₁ s ω).ofLp) i) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Continuous.neg (continuous_finsetSum _ fun j _ ↦ ?_)
        exact ((continuous_apply j).comp ((continuous_apply i).comp (hA_cont ω))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hy1_cont ω))
      simpa [Matrix.mulVec_zero] using hmul
    have hd2_int : IntegrableOn
        (fun s : ℝ≥0 ↦ -(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₂ s ω).ofLp) i +
          (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (u s ω).ofLp) i)
        (Set.Ioc 0 t) nnvolume := by
      have ha2 : IntegrableOn
          (fun s : ℝ≥0 ↦ -(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₂ s ω).ofLp) i)
          (Set.Ioc 0 t) nnvolume := by
        refine integrableOn_Ioc_of_continuous ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Continuous.neg (continuous_finsetSum _ fun j _ ↦ ?_)
        exact ((continuous_apply j).comp ((continuous_apply i).comp (hA_cont ω))).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hy2_cont ω))
      have hb2 : IntegrableOn
          (fun s : ℝ≥0 ↦ (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (u s ω).ofLp) i)
          (Set.Ioc 0 t) nnvolume := by
        change Integrable _ (nnvolume.restrict (Set.Ioc 0 t))
        rw [← timeMeasure_eq_nnvolume_restrict]
        simp only [Matrix.mulVec, dotProduct]
        refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
        have hBm : AEStronglyMeasurable
            (fun s : ℝ≥0 ↦ B ω (s : ℝ) (v (s : ℝ).toNNReal ω) i k) (timeMeasure t) :=
          ((continuous_apply k).comp ((continuous_apply i).comp (hB_cont ω))).aestronglyMeasurable
        have hu_k : Integrable (fun s ↦ (u s ω).ofLp k) (timeMeasure t) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hωu).mono_measure
            (timeMeasure_mono_le ht)
        exact hu_k.bdd_mul hBm (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; exact hCB ω _ _ i k)
      exact ha2.add hb2
    have hsum_z : ∑ k : Fin n, (hW k).itoIntegral (fun s ω ↦ if s ≤ T then (0 : ℝ) else 0) t ω =
        0 :=
      Finset.sum_eq_zero fun k _ ↦ hωz k
    have hmul_add (s : ℝ≥0) :
        -(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ ((y₁ + y₂) s ω).ofLp) i +
          (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (u s ω).ofLp) i =
        (-(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₁ s ω).ofLp) i +
          (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (0 : Fin n → ℝ)) i) +
        (-(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₂ s ω).ofLp) i +
          (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (u s ω).ofLp) i) := by
      simp only [Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_zero,
        Pi.zero_apply, add_zero]
      ring
    simp only [Pi.zero_apply, WithLp.ofLp_zero, Matrix.zero_apply] at hω₁ hω₂
    rw [Pi.add_apply, Pi.add_apply, PiLp.add_apply, hω₁, hω₂, hsum_z, add_zero, zero_add]
    have hint_eq := integral_add hd1_int hd2_int
    have hint_congr :
        (∫ s : ℝ≥0 in Set.Ioc 0 t,
          (-(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ ((y₁ + y₂) s ω).ofLp) i +
            (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) =
        (∫ s : ℝ≥0 in Set.Ioc 0 t,
          (-(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₁ s ω).ofLp) i +
            (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (0 : Fin n → ℝ)) i) ∂nnvolume) +
        (∫ s : ℝ≥0 in Set.Ioc 0 t,
          (-(A ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (y₂ s ω).ofLp) i +
            (B ω (s : ℝ) (v (s : ℝ).toNNReal ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) := by
      rw [← hint_eq]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hmul_add s
    rw [hint_congr]
    ring
  · simpa [Pi.add_apply] using integral_add hy₁_int hy₂_int

/-- Coordinatewise expectation integral equation for an `IsStochSdeSolution`: under product
`L¹` integrability of the drift component, the Brownian Itô integral terms vanish in expectation
and Fubini exchanges expectation with the time integral. -/
theorem stochSde_coord_integral_expectation_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin n, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0}
    {A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ}
    {y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsol : IsStochSdeSolution hW T A B y₀ y u Z)
    (i : Fin d)
    (hd_int : Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      -(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i +
        (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i) ((timeMeasure T).prod P))
    (hy₀_int : Integrable (fun ω ↦ (y₀ ω).ofLp i) P)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (y t ω).ofLp i ∂P =
      (∫ ω, (y₀ ω).ofLp i ∂P) +
        ∫ s in Set.Ioc 0 t, (∫ ω,
          (-(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i +
            (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i) ∂P) ∂nnvolume := by
  rw [isStochSdeSolution_iff] at hsol
  have hZ := (isL2SpaceTimeMatrixAdapted_iff _ _ _ _).mp hsol.2.2.2.1
  let drift (s : ℝ≥0) (ω : Ω) : ℝ :=
    -(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i + (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i
  have hd_t : Integrable (Function.uncurry drift) ((timeMeasure t).prod P) :=
    hd_int.mono_measure (Measure.prod_mono (timeMeasure_mono_le ht) le_rfl)
  have hD_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, drift s ω ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
      hd_t.integral_prod_right
  have hZk_bi (k : Fin n) :
      BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then Z s ω i k else 0) :=
    brownianIntegrable_ite_le_const_of_memLp (hZ.1 i k) (hZ.2 i k)
  have hM_int : Integrable (fun ω ↦
      ∑ k : Fin n, (hW k).itoIntegral (fun s ω ↦ if s ≤ T then Z s ω i k else 0) t ω) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hZk_bi k) t).integrable one_le_two
  have hM_zero : ∫ ω, (∑ k : Fin n,
      (hW k).itoIntegral (fun s ω ↦ if s ≤ T then Z s ω i k else 0) t ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hZk_bi k) t).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦
      (hW k).integral_itoIntegral_eq_zero (hW_cont k) (hZk_bi k) t
  have hfub : ∫ ω, (∫ s in Set.Ioc 0 t, drift s ω ∂nnvolume) ∂P =
      ∫ s in Set.Ioc 0 t, (∫ ω, drift s ω ∂P) ∂nnvolume := by
    have heq := (integral_prod_symm (Function.uncurry drift) hd_t).symm.trans
      (integral_prod (Function.uncurry drift) hd_t)
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using heq
  have hy0D_int : Integrable
      (fun ω ↦ (y₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, drift s ω ∂nnvolume) P :=
    hy₀_int.add hD_int
  have hadd1 := integral_add hy0D_int hM_int
  have hadd2 := integral_add hy₀_int hD_int
  dsimp only [drift] at hadd1 hadd2
  rw [integral_congr_ae (hsol.2.2.2.2.2 t ht i), hadd1, hadd2, hM_zero, add_zero, hfub]

/-- Purely deterministic integrating-factor identity for Volterra integral equations with linear
damping: if `m(t) = m₀ + ∫_{(0,t]} (-c m(s) + g(s)) ds`, then
`exp(c t) m(t) - m₀ = ∫_{(0,t]} exp(c s) g(s) ds`. -/
theorem expectation_exp_ode_identity {T : ℝ≥0} {m g : ℝ≥0 → ℝ} {m₀ c : ℝ}
    (hm_int : Integrable m (timeMeasure T))
    (hg_int : Integrable g (timeMeasure T))
    (hm_eq : ∀ t ≤ T, m t = m₀ + ∫ s in Set.Ioc 0 t, (-c * m s + g s) ∂nnvolume)
    {t : ℝ≥0} (ht : t ≤ T) :
    Real.exp (c * (t : ℝ)) * m t - m₀ =
      ∫ s in Set.Ioc 0 t, Real.exp (c * (s : ℝ)) * g s ∂nnvolume := by
  let f (s : ℝ≥0) : ℝ := -c * m s + g s
  let e' (s : ℝ≥0) : ℝ := c * Real.exp (c * (s : ℝ))
  have hf_int : Integrable f (timeMeasure t) :=
    ((hm_int.const_mul (-c)).add hg_int).mono_measure (timeMeasure_mono_le ht)
  have he'_cont : Continuous e' :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
  have he'_int : Integrable e' (timeMeasure t) :=
    integrable_of_continuous_timeMeasure he'_cont
  have hexp_int (u : ℝ≥0) :
      ∫ s in Set.Ioc 0 u, e' s ∂nnvolume = Real.exp (c * (u : ℝ)) - 1 := by
    rw [integral_Ioc_nnvolume_eq_interval (fun s : ℝ ↦ c * Real.exp (c * s))]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (u : ℝ),
        HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * x)) x := fun x _ ↦ by
      have hd := ((hasDerivAt_id x).const_mul c).exp
      simpa [mul_comm] using hd
    have hci : IntervalIntegrable (fun r : ℝ ↦ c * Real.exp (c * r)) volume 0 (u : ℝ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci, mul_zero, Real.exp_zero]
  have hmul := mul_setIntegral_Ioc_eq hf_int he'_int
  have hL1 : ∫ s in Set.Ioc 0 t, f s ∂nnvolume = m t - m₀ := by
    have := hm_eq t ht; linarith
  rw [hL1, hexp_int t] at hmul
  have hcongr :
      (∫ s in Set.Ioc 0 t,
        ((∫ u in Set.Ioc 0 s, f u ∂nnvolume) * e' s +
          (∫ u in Set.Ioc 0 s, e' u ∂nnvolume) * f s) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, (Real.exp (c * (s : ℝ)) * g s - m₀ * e' s - f s) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ≤ T := hs.2.trans ht
    have hfs : ∫ u in Set.Ioc 0 s, f u ∂nnvolume = m s - m₀ := by
      have := hm_eq s hsT; linarith
    rw [hfs, hexp_int s]
    dsimp only [f, e']
    ring
  have hexg_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (c * (s : ℝ)) * g s) (timeMeasure t) := by
    have hcont : Continuous (fun s : ℝ≥0 ↦ Real.exp (c * (s : ℝ))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
    have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖Real.exp (c * (s : ℝ))‖) '' Set.Icc 0 t) :=
      (isCompact_Icc.image hcont.norm).bddAbove
    let C : ℝ := max 0 (sSup ((fun s : ℝ≥0 ↦ ‖Real.exp (c * (s : ℝ))‖) '' Set.Icc 0 t))
    refine (hg_int.mono_measure (timeMeasure_mono_le ht)).bdd_mul hcont.aestronglyMeasurable
      (c := C) ?_
    rw [timeMeasure_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      (le_csSup hbdd ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_right _ _)
  have hexg_on : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (c * (s : ℝ)) * g s)
      (Set.Ioc 0 t) nnvolume := by
    change Integrable _ (nnvolume.restrict (Set.Ioc 0 t))
    rwa [← timeMeasure_eq_nnvolume_restrict]
  have hm0e_on : IntegrableOn (fun s : ℝ≥0 ↦ m₀ * e' s) (Set.Ioc 0 t) nnvolume := by
    change Integrable _ (nnvolume.restrict (Set.Ioc 0 t))
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact he'_int.const_mul m₀
  have hf_on : IntegrableOn f (Set.Ioc 0 t) nnvolume := by
    change Integrable _ (nnvolume.restrict (Set.Ioc 0 t))
    rwa [← timeMeasure_eq_nnvolume_restrict]
  have hsplit_int :
      (∫ s in Set.Ioc 0 t, (Real.exp (c * (s : ℝ)) * g s - m₀ * e' s - f s) ∂nnvolume) =
      (∫ s in Set.Ioc 0 t, Real.exp (c * (s : ℝ)) * g s ∂nnvolume) -
        m₀ * (∫ s in Set.Ioc 0 t, e' s ∂nnvolume) - ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
    have hex_sub : IntegrableOn
        (fun s : ℝ≥0 ↦ Real.exp (c * (s : ℝ)) * g s - m₀ * e' s) (Set.Ioc 0 t) nnvolume :=
      hexg_on.sub hm0e_on
    rw [integral_sub hex_sub hf_on, integral_sub hexg_on hm0e_on, integral_const_mul]
  rw [hcongr, hsplit_int, hexp_int t, hL1] at hmul
  linarith

/-- Integrating-factor expectation identity for any `IsStochSdeSolution` whose `i`-th drift
coordinate has the affine form `-c (y_s)_i + g_s`. -/
theorem stochSde_expectation_ode_identity {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin n, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0}
    {A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ}
    {y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ}
    (hsol : IsStochSdeSolution hW T A B y₀ y u Z)
    (i : Fin d) (c : ℝ) (g : ℝ≥0 → Ω → ℝ)
    (hg_int : Integrable (Function.uncurry g) ((timeMeasure T).prod P))
    (hdrift : ∀ s ≤ T, ∀ ω,
      -(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i + (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i =
        -c * (y s ω).ofLp i + g s ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    Real.exp (c * (t : ℝ)) * (∫ ω, (y t ω).ofLp i ∂P) - (∫ ω, (y₀ ω).ofLp i ∂P) =
      ∫ s in Set.Ioc 0 t, Real.exp (c * (s : ℝ)) * (∫ ω, g s ω ∂P) ∂nnvolume := by
  have hsol' := (isStochSdeSolution_iff _ _ _ _ _ _ _ _).mp hsol
  have hy_prod : Integrable (Function.uncurry fun s ω ↦ (y s ω).ofLp i) ((timeMeasure T).prod P) :=
    integrable_coord_prod_of_isL2ContinuousProcess hsol'.1 hsol'.2.1 i
  have hm_int : Integrable (fun s ↦ ∫ ω, (y s ω).ofLp i ∂P) (timeMeasure T) :=
    hy_prod.integral_prod_left
  have hy0_int : Integrable (fun ω ↦ (y₀ ω).ofLp i) P := by
    have hy_zero := integrable_coord_eval_of_isL2ContinuousProcess hsol'.1 hsol'.2.1 i zero_le
    refine hy_zero.congr ?_
    filter_upwards [hsol'.2.2.2.2.1] with ω hω
    change (y 0 ω).ofLp i = (y₀ ω).ofLp i
    rw [hω]
  have hd_int : Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      -(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i +
        (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i) ((timeMeasure T).prod P) := by
    refine ((hy_prod.const_mul (-c)).add hg_int).congr ?_
    exact (ae_fst_mem_Ioc_prod T).mono fun ⟨s, ω⟩ hs ↦ (hdrift s hs.2 ω).symm
  have hg_ae : ∀ᵐ s ∂(timeMeasure T), Integrable (g s) P := hg_int.prod_right_ae
  have hm_eq : ∀ s ≤ T, (∫ ω, (y s ω).ofLp i ∂P) = (∫ ω, (y₀ ω).ofLp i ∂P) +
      ∫ r in Set.Ioc 0 s, (-c * (∫ ω, (y r ω).ofLp i ∂P) + ∫ ω, g r ω ∂P) ∂nnvolume := by
    intro s hsT
    have heq := stochSde_coord_integral_expectation_eq hW hW_cont hsol i hd_int hy0_int hsT
    rw [heq]
    congr 1
    change ∫ r, _ ∂(nnvolume.restrict (Set.Ioc 0 s)) =
      ∫ r, _ ∂(nnvolume.restrict (Set.Ioc 0 s))
    rw [← timeMeasure_eq_nnvolume_restrict]
    refine integral_congr_ae ?_
    have hae_s : ∀ᵐ r ∂(timeMeasure s), r ∈ Set.Ioc 0 s := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    have hg_ae_s : ∀ᵐ r ∂(timeMeasure s), Integrable (g r) P :=
      ae_mono (timeMeasure_mono_le hsT) hg_ae
    filter_upwards [hae_s, hg_ae_s] with r hr hgr
    have hyr_int := integrable_coord_eval_of_isL2ContinuousProcess hsol'.1 hsol'.2.1 i
      (hr.2.trans hsT)
    have hcongr_ω :
        (fun ω ↦ -(A ω (r : ℝ) (y r ω) *ᵥ (y r ω).ofLp) i +
          (B ω (r : ℝ) (y r ω) *ᵥ (u r ω).ofLp) i) =
        fun ω ↦ -c * (y r ω).ofLp i + g r ω :=
      funext fun ω ↦ hdrift r (hr.2.trans hsT) ω
    rw [hcongr_ω, integral_add (hyr_int.const_mul (-c)) hgr, integral_const_mul]
  exact expectation_exp_ode_identity hm_int hg_int.integral_prod_left hm_eq ht

end ReductionAndExpectationODE

section ExistenceCounterexample

private def exA (Ω : Type*) :
    Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ _ _ ↦ Matrix.diagonal ![1, 2]

private def exB (Ω : Type*) :
    Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ t _ ↦ Matrix.of fun i _ ↦
    if i = 0 then -Real.smoothTransition (t + 1)
    else Real.smoothTransition (t + 1) * Real.exp (-t)

private lemma exA_condI {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    StochConditionI ℱ (exA Ω) := by
  rw [stochConditionI_iff]
  refine ⟨fun _ _ _ ↦ contDiff_const, fun _ _ _ ↦ Matrix.isSymm_diagonal _, fun _ _ _ ↦ ?_,
    fun _ _ ↦ stronglyMeasurable_const⟩
  exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma exB_condII {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    StochConditionII ℱ (exB Ω) := by
  rw [stochConditionII_iff]
  refine ⟨fun _ i _ ↦ ?_, ⟨Real.exp 1, fun _ t _ i _ ↦ ?_⟩, fun _ _ ↦ stronglyMeasurable_const⟩
  · have hst : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.smoothTransition (p.1 + 1)) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_fst.add contDiff_const)
    fin_cases i
    · simpa [exB] using hst.neg
    · have hexp : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-p.1)) :=
        (Real.contDiff_exp.of_le le_top).comp contDiff_fst.neg
      simpa [exB] using hst.mul hexp
  · rcases le_or_gt (t + 1) 0 with ht | ht
    · have h0 : Real.smoothTransition (t + 1) = 0 := Real.smoothTransition.zero_of_nonpos ht
      fin_cases i <;> simp [exB, h0, Real.exp_nonneg]
    · have hst0 : 0 ≤ Real.smoothTransition (t + 1) := Real.smoothTransition.nonneg _
      have hst1 : Real.smoothTransition (t + 1) ≤ 1 := Real.smoothTransition.le_one _
      have hexp_le : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [exB, Matrix.of_apply, ↓reduceIte, abs_neg, abs_of_nonneg hst0]
        exact hst1.trans (Real.add_one_le_exp 1 |>.trans' (by norm_num))
      · simp only [exB, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
          abs_of_nonneg (mul_nonneg hst0 (Real.exp_pos _).le)]
        calc Real.smoothTransition (t + 1) * Real.exp (-t)
            ≤ 1 * Real.exp (-t) := mul_le_mul_of_nonneg_right hst1 (Real.exp_pos _).le
          _ = Real.exp (-t) := one_mul _
          _ ≤ Real.exp 1 := hexp_le

private lemma ex_stochGramian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) :
    stochGramian P 1 (exA Ω) (exB Ω) v =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 - Real.exp (-2)) / 2 else -(1 - Real.exp (-4)) / 4)
        else (if j = 0 then -(1 - Real.exp (-4)) / 4 else (1 - Real.exp (-6)) / 6) := by
  have hint_exp (k : ℝ) (hk : k ≠ 0) :
      (∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-(k * t))) = (1 - Real.exp (-k)) / k := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(Real.exp (-k * t) / k)) (Real.exp (-(k * x))) x := fun x _ ↦ by
      have hd := (((hasDerivAt_id x).const_mul (-k)).exp.div_const k).neg
      convert hd using 1
      · ext t; simp
      · simp only [id_eq, ← neg_mul]
        field_simp [hk]
    have hci : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(k * t))) volume 0 1 :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
    simp only [mul_one, mul_zero, Real.exp_zero]
    ring
  have hint_integrand (ω : Ω) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) :
      stochGramianIntegrand (exA Ω) (exB Ω) v ω t i j =
        if i = 0 then (if j = 0 then Real.exp (-2 * t) else -Real.exp (-4 * t))
        else (if j = 0 then -Real.exp (-4 * t) else Real.exp (-6 * t)) := by
    have hE_mat :
        (Matrix.of fun r c : Fin 2 ↦
          ∫ s in (0 : ℝ)..t, -(exA Ω ω s (v s.toNNReal ω) r c)) =
          Matrix.diagonal ![-t, -2 * t] := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [exA, intervalIntegral.integral_const]; ring
    have hE : NormedSpace.exp (Matrix.diagonal ![(-t), -2 * t]) =
        Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)] := by
      rw [Matrix.exp_diagonal]
      congr 1; ext r
      fin_cases r <;> simp [Real.exp_eq_exp_ℝ]
    have hst : Real.smoothTransition (t + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [ht.1])
    simp only [stochGramianIntegrand_apply, detGramianIntegrand_apply]
    have hEB :
        Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)] * exB Ω ω t (v t.toNNReal ω) =
          Matrix.of fun r _ ↦ if r = 0 then -Real.exp (-t) else Real.exp (-3 * t) := by
      ext r c
      obtain rfl := Fin.eq_zero c
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr with rfl | rfl
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, exB, hst, Fin.sum_univ_two]
      · suffices Real.exp (-2 * t) * Real.exp (-t) = Real.exp (-3 * t) by
          simpa [Matrix.mul_apply, Matrix.diagonal_apply, exB, hst, Fin.sum_univ_two] using this
        rw [← Real.exp_add]; congr 1; ring
    rw [hE_mat, hE, hEB]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · suffices Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
      rw [← Real.exp_add]; congr 1; ring
    · suffices -(Real.exp (-t) * Real.exp (-3 * t)) = -Real.exp (-4 * t) by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
      rw [← Real.exp_add]; congr 2; ring
    · suffices -(Real.exp (-3 * t) * Real.exp (-t)) = -Real.exp (-4 * t) by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
      rw [← Real.exp_add]; congr 2; ring
    · suffices Real.exp (-3 * t) * Real.exp (-3 * t) = Real.exp (-6 * t) by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
      rw [← Real.exp_add]; congr 1; ring
  ext i j
  rw [stochGramian_apply]
  have hω_eq (ω : Ω) :
      (∫ t in (0 : ℝ)..((1 : ℝ≥0) : ℝ), stochGramianIntegrand (exA Ω) (exB Ω) v ω t i j) =
        if i = 0 then (if j = 0 then (1 - Real.exp (-2)) / 2 else -(1 - Real.exp (-4)) / 4)
        else (if j = 0 then -(1 - Real.exp (-4)) / 4 else (1 - Real.exp (-6)) / 6) := by
    rw [NNReal.coe_one]
    have hc : EqOn (fun t ↦ stochGramianIntegrand (exA Ω) (exB Ω) v ω t i j)
        (fun t ↦ if i = 0 then (if j = 0 then Real.exp (-2 * t) else -Real.exp (-4 * t))
          else (if j = 0 then -Real.exp (-4 * t) else Real.exp (-6 * t)))
        (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hint_integrand ω t ht i j
    rw [intervalIntegral.integral_congr hc]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [↓reduceIte, neg_mul]
      exact hint_exp 2 (by norm_num)
    · simp only [↓reduceIte, one_ne_zero, neg_mul, intervalIntegral.integral_neg]
      rw [hint_exp 4 (by norm_num)]; ring
    · simp only [one_ne_zero, ↓reduceIte, neg_mul, intervalIntegral.integral_neg]
      rw [hint_exp 4 (by norm_num)]; ring
    · simp only [one_ne_zero, ↓reduceIte, neg_mul]
      exact hint_exp 6 (by norm_num)
  have hP1 : P.real Set.univ = 1 := by
    rw [Measure.real_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
  simp only [hω_eq, integral_const, hP1, smul_eq_mul, one_mul, Matrix.of_apply]

private lemma ex_condIII {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    StochConditionIII P 1 (exA Ω) (exB Ω) := by
  rw [stochConditionIII_iff]
  intro v _
  rw [ex_stochGramian_eq v, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  set q : ℝ := Real.exp (-2)
  have hq4 : Real.exp (-4) = q ^ 2 := by
    rw [show (-4 : ℝ) = (2 : ℕ) * (-2) by norm_num, Real.exp_nat_mul]
  have hq6 : Real.exp (-6) = q ^ 3 := by
    rw [show (-6 : ℝ) = (3 : ℕ) * (-2) by norm_num, Real.exp_nat_mul]
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdet : ((1 - q) / 2 * ((1 - Real.exp (-6)) / 6) -
      -(1 - Real.exp (-4)) / 4 * (-(1 - Real.exp (-4)) / 4)) = (1 - q) ^ 4 / 48 := by
    rw [hq4, hq6]
    ring
  rw [hdet]
  exact ne_of_gt (div_pos (pow_pos (sub_pos.mpr hq_lt) 4) (by norm_num))

private lemma ex_no_target_one_one {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
    (Z : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 1) ℝ)
    (hsol : IsStochSdeSolution hW 1 (exA Ω) (exB Ω) 0 y u Z)
    (hyT : (∫ ω, y 1 ω ∂P) = WithLp.toLp 2 ![(1 : ℝ), 1]) : False := by
  have hsol' := (isStochSdeSolution_iff _ _ _ _ _ _ _ _).mp hsol
  have hu_mem := ((isL2SpaceTimeAdapted_iff _ _ _ _).mp hsol'.2.2.1).2
  have hy1_int : Integrable (y 1) P :=
    integrable_eval_of_isL2ContinuousProcess hsol'.1 hsol'.2.1 le_rfl
  have hm_eval (i : Fin 2) : ∫ ω, (y 1 ω).ofLp i ∂P = 1 := by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hy1_int
    change ∫ ω, (y 1 ω).ofLp i ∂P = (∫ ω, y 1 ω ∂P).ofLp i at hcomm
    rw [hcomm, hyT]
    fin_cases i <;> rfl
  have hu0_int : Integrable (Function.uncurry fun s ω ↦ (u s ω).ofLp 0) ((timeMeasure 1).prod P) :=
    ((memLp_two_euclidean_iff.mp hu_mem) 0).integrable one_le_two
  have hg1_int : Integrable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦
      Real.exp (-(s : ℝ)) * (u s ω).ofLp 0) ((timeMeasure 1).prod P) := by
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦ Real.exp (-(p.1 : ℝ))) :=
      (Real.continuous_exp.comp continuous_subtype_val.neg).measurable.comp measurable_fst
    refine hu0_int.bdd_mul hm.aestronglyMeasurable (c := 1) ?_
    refine (ae_fst_mem_Ioc_prod 1).mono fun ⟨s, _⟩ _ ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.coe_nonneg)
  have hst (s : ℝ≥0) : Real.smoothTransition ((s : ℝ) + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [s.coe_nonneg])
  have hode0 := stochSde_expectation_ode_identity hW hW_cont hsol 0 1
    (fun s ω ↦ -(u s ω).ofLp 0) hu0_int.neg (fun s _ ω ↦ by
      simp [exA, exB, hst s, Matrix.mulVec, dotProduct]) le_rfl
  have hode1 := stochSde_expectation_ode_identity hW hW_cont hsol 1 2
    (fun s ω ↦ Real.exp (-(s : ℝ)) * (u s ω).ofLp 0) hg1_int (fun s _ ω ↦ by
      simp [exA, exB, hst s, Matrix.mulVec, dotProduct]) le_rfl
  simp only [NNReal.coe_one, mul_one, one_mul, Pi.zero_apply, PiLp.zero_apply, integral_zero,
    sub_zero, hm_eval] at hode0 hode1
  have hint_eq0 : (∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * (∫ ω, -(u s ω).ofLp 0 ∂P) ∂nnvolume) =
      -(∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * (∫ ω, (u s ω).ofLp 0 ∂P) ∂nnvolume) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [integral_neg]
    ring
  have hint_eq1 : (∫ s in Set.Ioc 0 1,
      Real.exp (2 * (s : ℝ)) * (∫ ω, Real.exp (-(s : ℝ)) * (u s ω).ofLp 0 ∂P) ∂nnvolume) =
      ∫ s in Set.Ioc 0 1, Real.exp (s : ℝ) * (∫ ω, (u s ω).ofLp 0 ∂P) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [integral_const_mul, ← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hint_eq0] at hode0
  rw [hint_eq1] at hode1
  have hsum : Real.exp 1 + Real.exp 2 = 0 := by linarith
  linarith [Real.exp_pos 1, Real.exp_pos 2]

/-- Refutation of the existence claim in the linearized stochastic control theorem: for every
filtered probability space with a continuous 1D Brownian motion, there exist smooth, uniformly
bounded coefficients `(A, B)` satisfying standing Conditions `(i)`, `(ii)`, `(iii)` and a curve
`v ∈ L²(Ω; C([0, 1]))` for which the linearized problem has no solution reaching expected target
`yT = (1, 1)` at `T = 1` from `y₀ = 0`. -/
theorem thm_T_control_S_existence_refuted {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    ∃ (A : Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      StochConditionI ℱ A ∧ StochConditionII ℱ B ∧ StochConditionIII P 1 A B ∧
        IsL2ContinuousProcess P 1 v ∧
        ∃ yT : EuclideanSpace ℝ (Fin 2),
          ¬ ∃ y u Z, IsStochLinearSdeSolution hW 1 A B v 0 y u Z ∧ (∫ ω, y 1 ω ∂P) = yT := by
  have hv_l2 : IsL2ContinuousProcess P 1 (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) :=
    (isL2ContinuousProcess_iff _ _ _).mpr ⟨fun _ ↦ continuous_const, by simp⟩
  refine ⟨exA Ω, exB Ω, 0, exA_condI ℱ, exB_condII ℱ, ex_condIII P, hv_l2,
    WithLp.toLp 2 ![(1 : ℝ), 1], ?_⟩
  rintro ⟨y, u, Z, hsol, hyT⟩
  have hsol' : IsStochSdeSolution hW 1 (exA Ω) (exB Ω) 0 y u Z := by
    simpa [isStochLinearSdeSolution_iff, exA, exB] using hsol
  exact ex_no_target_one_one hW hW_cont y u Z hsol' hyT

/-- Refutation of the existence claim in the quasilinear stochastic control theorem: for every
filtered probability space with a continuous 1D Brownian motion, there exist deterministic smooth
uniformly bounded coefficients `(A, B)` satisfying standing Conditions `(i)`, `(ii)`, `(iii)`
that are not controllable in average at `(T = 1, y₀ = 0)`. -/
theorem thm_main_S_existence_refuted {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    ∃ (A : Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ),
      StochConditionI ℱ A ∧ StochConditionII ℱ B ∧ StochConditionIII P 1 A B ∧
        ¬ IsStochControllableInAverage hW 1 A B 0 := by
  refine ⟨exA Ω, exB Ω, exA_condI ℱ, exB_condII ℱ, ex_condIII P, fun hctrl ↦ ?_⟩
  rw [isStochControllableInAverage_iff] at hctrl
  obtain ⟨y, u, Z, hsol, hyT⟩ := hctrl (WithLp.toLp 2 ![(1 : ℝ), 1])
  exact ex_no_target_one_one hW hW_cont y u Z hsol hyT

end ExistenceCounterexample

section UniquenessCounterexampleAndNonvacuity

private def uniqA (Ω : Type*) :
    Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ _ ↦ 0

private def uniqB (Ω : Type*) :
    Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ _ ↦ 1

private def uniqY₂ (Ω : Type*) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun t _ ↦ WithLp.toLp 2 ![(t : ℝ) * (1 - (t : ℝ))]

private def uniqU₂ (Ω : Type*) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun t _ ↦ WithLp.toLp 2 ![1 - 2 * (t : ℝ)]

private lemma uniqA_condI {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    StochConditionI ℱ (uniqA Ω) := by
  rw [stochConditionI_iff]
  exact ⟨fun _ _ _ ↦ contDiff_const, fun _ _ _ ↦ Matrix.isSymm_zero,
    fun _ _ _ ↦ Matrix.PosSemidef.zero, fun _ _ ↦ stronglyMeasurable_const⟩

private lemma uniqB_condII {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    StochConditionII ℱ (uniqB Ω) := by
  rw [stochConditionII_iff]
  exact ⟨fun _ _ _ ↦ contDiff_const, ⟨1, fun _ _ _ i j ↦ by
      fin_cases i; fin_cases j; simp [uniqB]⟩, fun _ _ ↦ stronglyMeasurable_const⟩

private lemma uniq_condIII {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    StochConditionIII P 1 (uniqA Ω) (uniqB Ω) := by
  rw [stochConditionIII_iff]
  intro v _
  have hG : stochGramian P 1 (uniqA Ω) (uniqB Ω) v = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    have hzero : (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℝ)) = 0 := rfl
    simp [stochGramian_apply, stochGramianIntegrand_apply, detGramianIntegrand_apply, uniqA,
      uniqB, hzero]
  rw [hG]
  exact isUnit_one

private lemma uniq_sol_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    IsStochSdeSolution hW 1 (uniqA Ω) (uniqB Ω) 0 0 0 0 ∧
      (∫ ω, (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) 1 ω ∂P) = 0 := by
  rw [isStochSdeSolution_iff, isL2ContinuousProcess_iff, isL2SpaceTimeAdapted_iff,
    isL2SpaceTimeMatrixAdapted_iff]
  refine ⟨⟨⟨fun _ ↦ continuous_const, by simp⟩, fun _ ↦ stronglyMeasurable_const,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ MemLp.zero⟩,
    .of_forall fun _ ↦ rfl, fun t _ i ↦ ?_⟩, integral_zero _ _⟩
  obtain rfl := Fin.eq_zero i
  simp only [Pi.zero_apply, Matrix.zero_apply, ite_self, Fin.sum_univ_one]
  have hzero_fn : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := rfl
  rw [hzero_fn]
  filter_upwards [((hW 0).itoIntegral_zero_indist (hW_cont 0)).ae_eq_eval t] with ω hω
  rw [hω]
  simp [uniqA, uniqB]

private lemma uniq_sol_poly {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    IsStochSdeSolution hW 1 (uniqA Ω) (uniqB Ω) 0 (uniqY₂ Ω) (uniqU₂ Ω) 0 ∧
      (∫ ω, uniqY₂ Ω 1 ω ∂P) = 0 := by
  have hy_cont : Continuous (fun t : ℝ≥0 ↦ WithLp.toLp 2 ![(t : ℝ) * (1 - (t : ℝ))]) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      exact continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
  have hy_l2 : IsL2ContinuousProcess P 1 (uniqY₂ Ω) := by
    refine (isL2ContinuousProcess_iff _ _ _).mpr ⟨fun _ ↦ hy_cont, ?_⟩
    have hconst : (fun ω : Ω ↦ sSup ((fun t ↦ ‖uniqY₂ Ω t ω‖) '' Set.Icc 0 1)) =
        fun _ ↦ sSup ((fun t : ℝ≥0 ↦
          ‖WithLp.toLp 2 ![(t : ℝ) * (1 - (t : ℝ))]‖) '' Set.Icc 0 1) := rfl
    rw [hconst]
    exact memLp_const _
  have hu_cont : Continuous (fun t : ℝ≥0 ↦ WithLp.toLp 2 ![1 - 2 * (t : ℝ)]) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      exact continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hu_sa : StronglyAdapted ℱ (uniqU₂ Ω) := fun _ ↦ stronglyMeasurable_const
  have hu_pred : IsStronglyPredictable ℱ (uniqU₂ Ω) :=
    hu_sa.isStronglyPredictable_of_continuous (fun _ ↦ hu_cont)
  have hu_lp : MemLp (Function.uncurry (uniqU₂ Ω)) 2 ((timeMeasure 1).prod P) := by
    have hsm : AEStronglyMeasurable (Function.uncurry (uniqU₂ Ω)) ((timeMeasure 1).prod P) :=
      (hu_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    refine MemLp.of_bound hsm 2 ?_
    refine (ae_fst_mem_Ioc_prod 1).mono fun ⟨s, ω⟩ hs ↦ ?_
    have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
    have hs1 : (s : ℝ) ≤ 1 := hs.2
    have hnorm : ‖uniqU₂ Ω s ω‖ = |1 - 2 * (s : ℝ)| := by
      rw [EuclideanSpace.norm_eq]
      simp [uniqU₂, Real.sqrt_sq_eq_abs]
    rw [Function.uncurry_apply_pair, hnorm]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hyT_zero : uniqY₂ Ω 1 = fun _ ↦ 0 := by
    ext ω i; fin_cases i; simp [uniqY₂]
  rw [isStochSdeSolution_iff, isL2SpaceTimeAdapted_iff, isL2SpaceTimeMatrixAdapted_iff]
  refine ⟨⟨hy_l2, fun _ ↦ stronglyMeasurable_const, ⟨hu_pred, hu_lp⟩,
    ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ MemLp.zero⟩,
    .of_forall fun ω ↦ by ext i; fin_cases i; simp [uniqY₂], fun t _ i ↦ ?_⟩, ?_⟩
  · obtain rfl := Fin.eq_zero i
    simp only [Pi.zero_apply, Matrix.zero_apply, ite_self, Fin.sum_univ_one]
    have hzero_fn : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := rfl
    rw [hzero_fn]
    filter_upwards [((hW 0).itoIntegral_zero_indist (hW_cont 0)).ae_eq_eval t] with ω hω
    have hint : (∫ s in Set.Ioc 0 t, (1 - 2 * (s : ℝ)) ∂nnvolume) =
        (t : ℝ) * (1 - (t : ℝ)) := by
      rw [integral_Ioc_nnvolume_eq_interval (fun s : ℝ ↦ 1 - 2 * s)]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * x) x := fun x _ ↦ by
        have hd := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
        convert hd using 1
        · ext s; simp
        · simp; ring
      have hci : IntervalIntegrable (fun s : ℝ ↦ 1 - 2 * s) volume 0 (t : ℝ) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
      ring
    rw [hω]
    simp [uniqA, uniqB, uniqY₂, uniqU₂, Matrix.mulVec, dotProduct, hint]
  · rw [hyT_zero, integral_zero]

/-- Refutation of uniqueness in the linearized stochastic control theorem: for every filtered
probability space with a continuous 1D Brownian motion, there exist `(A, B)` satisfying Conditions
`(i)`, `(ii)`, `(iii)` and a curve `v ∈ L²(Ω; C([0, 1]))` for which the linearized problem at
`y₀ = 0, yT = 0` admits two distinct solutions `(y₁, u₁, 0)` and `(y₂, u₂, 0)`. -/
theorem thm_T_control_S_uniqueness_refuted {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    ∃ (A : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (B : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      StochConditionI ℱ A ∧ StochConditionII ℱ B ∧ StochConditionIII P 1 A B ∧
        ∃ (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (yT : EuclideanSpace ℝ (Fin 1)),
          IsL2ContinuousProcess P 1 v ∧
            ∃ y₁ u₁ Z₁ y₂ u₂ Z₂,
              IsStochLinearSdeSolution hW 1 A B v 0 y₁ u₁ Z₁ ∧
                (∫ ω, y₁ 1 ω ∂P) = yT ∧
              IsStochLinearSdeSolution hW 1 A B v 0 y₂ u₂ Z₂ ∧
                (∫ ω, y₂ 1 ω ∂P) = yT ∧
              y₁ ≠ y₂ ∧ u₁ ≠ u₂ := by
  have hne : Nonempty Ω := nonempty_of_prob P
  obtain ⟨h0, h0T⟩ := uniq_sol_zero hW hW_cont
  obtain ⟨h2, h2T⟩ := uniq_sol_poly hW hW_cont
  have hv_l2 : IsL2ContinuousProcess P 1 (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) :=
    (isL2ContinuousProcess_iff _ _ _).mpr ⟨fun _ ↦ continuous_const, by simp⟩
  refine ⟨uniqA Ω, uniqB Ω, uniqA_condI ℱ, uniqB_condII ℱ, uniq_condIII P, 0, 0,
    hv_l2, 0, 0, 0, uniqY₂ Ω, uniqU₂ Ω, 0, ?_, h0T, ?_, h2T, ?_, ?_⟩
  · simpa [isStochLinearSdeSolution_iff, uniqA, uniqB] using h0
  · simpa [isStochLinearSdeSolution_iff, uniqA, uniqB] using h2
  · intro heq
    obtain ⟨ω₀⟩ := hne
    have hval := congrArg (fun f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) ↦ (f (1 / 2) ω₀).ofLp 0) heq
    norm_num [uniqY₂] at hval
  · intro heq
    obtain ⟨ω₀⟩ := hne
    have hval := congrArg (fun f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) ↦ (f 0 ω₀).ofLp 0) heq
    norm_num [uniqU₂] at hval

/-- Refutation of uniqueness in the quasilinear stochastic control theorem: for every filtered
probability space with a continuous 1D Brownian motion, there exist `(A, B)` satisfying Conditions
`(i)`, `(ii)`, `(iii)` and an `L¹(P)` initial datum `y₀` (namely `0`) for which the averaged-control
problem at `yT = 0` admits two distinct solutions `(y₁, u₁, 0)` and `(y₂, u₂, 0)`. -/
theorem thm_main_S_uniqueness_refuted {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    ∃ (A : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (B : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      StochConditionI ℱ A ∧ StochConditionII ℱ B ∧ StochConditionIII P 1 A B ∧
        ∃ (y₀ : Ω → EuclideanSpace ℝ (Fin 1)) (yT : EuclideanSpace ℝ (Fin 1)),
          Integrable y₀ P ∧
            ∃ y₁ u₁ Z₁ y₂ u₂ Z₂,
              IsStochSdeSolution hW 1 A B y₀ y₁ u₁ Z₁ ∧ (∫ ω, y₁ 1 ω ∂P) = yT ∧
                IsStochSdeSolution hW 1 A B y₀ y₂ u₂ Z₂ ∧ (∫ ω, y₂ 1 ω ∂P) = yT ∧
                y₁ ≠ y₂ ∧ u₁ ≠ u₂ := by
  have hne : Nonempty Ω := nonempty_of_prob P
  obtain ⟨h0, h0T⟩ := uniq_sol_zero hW hW_cont
  obtain ⟨h2, h2T⟩ := uniq_sol_poly hW hW_cont
  refine ⟨uniqA Ω, uniqB Ω, uniqA_condI ℱ, uniqB_condII ℱ, uniq_condIII P, 0, 0,
    integrable_zero _ _ _, 0, 0, 0, uniqY₂ Ω, uniqU₂ Ω, 0, h0, h0T, h2, h2T, ?_, ?_⟩
  · intro heq
    obtain ⟨ω₀⟩ := hne
    have hval := congrArg (fun f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) ↦ (f (1 / 2) ω₀).ofLp 0) heq
    norm_num [uniqY₂] at hval
  · intro heq
    obtain ⟨ω₀⟩ := hne
    have hval := congrArg (fun f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) ↦ (f 0 ω₀).ofLp 0) heq
    norm_num [uniqU₂] at hval

/-- Non-uniqueness of `(y, Z)` even when the control `u = 0` is fixed: for `A = 0, B = 1` and
every everywhere-continuous 1D filtered Brownian motion `W`, the pure Brownian triple
`(t, ω ↦ WithLp.toLp 2 ![W 0 t ω], 0, 1)` solves the `y₀ = 0, E[y(1)] = 0` problem alongside
`(0, 0, 0)`, with nonzero terminal second moment `E[‖y(1)‖²] = 1`. -/
theorem exists_uncontrolled_nonzero_stoch_solution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_ptcont : ∀ ω, Continuous (fun t ↦ W 0 t ω)) :
    let A : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
    let B : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ WithLp.toLp 2 ![W 0 t ω]
    let Z : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    IsStochSdeSolution hW 1 A B 0 y 0 Z ∧
      IsStochLinearSdeSolution hW 1 A B 0 0 y 0 Z ∧
      (∫ ω, y 1 ω ∂P) = 0 ∧ y ≠ 0 ∧ Z ≠ 0 ∧ ∫ ω, ‖y 1 ω‖ ^ 2 ∂P = 1 := by
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) := fun k ↦ by
    fin_cases k; exact .of_forall hW_ptcont
  let A : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let B : Ω → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  let y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ WithLp.toLp 2 ![W 0 t ω]
  let Z : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  have hbi_one : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hbi_zero : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have hW_ito : W 0 ≡ᵐ[P] (hW 0).itoIntegral 1 :=
    ((hW 0).itoIntegral_one_indist (hW_cont 0)).symm
  have hW_ito_eq (t : ℝ≥0) : W 0 t =ᵐ[P] fun ω ↦
      0 + (∫ s in Set.Ioc 0 t, (0 : ℝ) ∂nnvolume) +
        ∑ k : Fin 1, (hW k).itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω := by
    filter_upwards [hW_ito.ae_eq_eval t] with ω hω
    change W 0 t ω = 0 + (∫ s in Set.Ioc 0 t, (0 : ℝ) ∂nnvolume) +
      ∑ k : Fin 1, (hW k).itoIntegral 1 t ω
    simpa [Fin.sum_univ_one] using hω
  have hW_memLp (t : ℝ≥0) : MemLp (W 0 t) 2 P :=
    ((hW 0).memLp_itoIntegral (hW_cont 0) hbi_one t).ae_eq (hW_ito.ae_eq_eval t).symm
  have hW_pred : IsStronglyPredictable ℱ (W 0) :=
    ((hW 0).adapted.stronglyAdapted).isStronglyPredictable_of_continuous hW_ptcont
  have hW_ito_proc : IsMultiItoProcess ℱ W P hW (W 0) 0 0 (fun _ _ _ ↦ 1) :=
    isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, hW_pred,
      .of_forall hW_ptcont, hW_memLp, hbi_zero, fun _ ↦ hbi_one, hW_ito_eq⟩
  have hy_norm (t : ℝ≥0) (ω : Ω) : ‖y t ω‖ = |W 0 t ω| := by
    rw [EuclideanSpace.norm_eq]
    simp [y, Real.sqrt_sq_eq_abs]
  have hy_cont (ω : Ω) : Continuous (fun t ↦ y t ω) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i; exact hW_ptcont ω)
  have hy_l2 : IsL2ContinuousProcess P 1 y := by
    rw [isL2ContinuousProcess_iff]
    refine ⟨hy_cont, ?_⟩
    simpa only [hy_norm] using hW_ito_proc.memLp_sSup_abs_Icc hW_cont 1
  have hy_adapt : StronglyAdapted ℱ y := fun t ↦
    stronglyMeasurable_euclidean_iff.mpr fun i ↦ by
      fin_cases i; simpa [y] using ((hW 0).adapted t).stronglyMeasurable
  have hZ_l2 : IsL2SpaceTimeMatrixAdapted ℱ P 1 Z :=
    (isL2SpaceTimeMatrixAdapted_iff _ _ _ _).mpr
      ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ memLp_const _⟩
  have hsol : IsStochSdeSolution hW 1 A B 0 y 0 Z := by
    rw [isStochSdeSolution_iff]
    refine ⟨hy_l2, hy_adapt,
      (isL2SpaceTimeAdapted_iff _ _ _ _).mpr ⟨stronglyMeasurable_const, MemLp.zero⟩,
      hZ_l2, ?_, ?_⟩
    · filter_upwards [(hW 0).eval_zero_ae_eq_zero] with ω hω
      ext i; fin_cases i; simpa [y] using hω
    · intro t ht i
      obtain rfl := Fin.eq_zero i
      have hind := ((hW 0).itoIntegral_indicator_Iic_indist (hW_cont 0) hbi_one 1).ae_eq_eval t
      have hone := (hW 0).itoIntegral_one_indist (hW_cont 0)
      filter_upwards [hind, hone.ae_eq_eval (min t 1)] with ω hω₁ hω₂
      have hmin : min t 1 = t := min_eq_left ht
      have h1 : (hW 0).itoIntegral (fun s ω ↦ if s ≤ 1 then Z s ω 0 0 else 0) t ω =
          W 0 t ω := by
        calc (hW 0).itoIntegral (fun s ω ↦ if s ≤ 1 then Z s ω 0 0 else 0) t ω
            = (hW 0).itoIntegral 1 (min t 1) ω := hω₁
          _ = W 0 (min t 1) ω := hω₂
          _ = W 0 t ω := by rw [hmin]
      simp [A, B, y, h1]
  have hy1_int : Integrable (y 1) P :=
    integrable_eval_of_isL2ContinuousProcess hy_l2 hy_adapt le_rfl
  have hy1_exp : (∫ ω, y 1 ω ∂P) = 0 := by
    ext i; obtain rfl := Fin.eq_zero i
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm hy1_int
    change ∫ ω, (y 1 ω).ofLp 0 ∂P = (∫ ω, y 1 ω ∂P).ofLp 0 at hcomm
    rw [← hcomm]
    have hzero_W : ∫ ω, W 0 1 ω ∂P = 0 := by
      rw [integral_congr_ae (hW_ito.ae_eq_eval 1)]
      exact (hW 0).integral_itoIntegral_eq_zero (hW_cont 0) hbi_one 1
    simpa [y] using hzero_W
  have hsq_norm : ∫ ω, ‖y 1 ω‖ ^ 2 ∂P = 1 := by
    have hsq_eq : (fun ω ↦ ‖y 1 ω‖ ^ 2) =ᵐ[P] fun ω ↦ ((hW 0).itoIntegral 1 1 ω) ^ 2 := by
      filter_upwards [hW_ito.ae_eq_eval 1] with ω hω
      rw [hy_norm, sq_abs, hω]
    rw [integral_congr_ae hsq_eq, (hW 0).integral_sq_itoIntegral (hW_cont 0) hbi_one 1]
    simp only [Pi.one_apply, one_pow, integral_const, smul_eq_mul, mul_one]
    rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ,
      IsProbabilityMeasure.measure_univ, ENNReal.coe_one, one_mul, ENNReal.toReal_one]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hzero : ∫ ω, ‖y 1 ω‖ ^ 2 ∂P = 0 := by simp [h0]
    linarith
  have hZ_ne : Z ≠ 0 := by
    intro h0
    obtain ⟨ω₀⟩ := nonempty_of_prob P
    have hval := congrArg (fun f : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ ↦ f 0 ω₀ 0 0) h0
    norm_num [Z] at hval
  refine ⟨hsol, ?_, hy1_exp, hy_ne, hZ_ne, hsq_norm⟩
  rw [isStochLinearSdeSolution_iff]
  exact hsol

/-- Non-vacuity of the stochastic control counterexample hypotheses: there exists a complete
probability space `(Ω, mΩ, P)` with usual-augmented filtration `ℱ`, continuous 1D Brownian motion
`W`, and coefficients `(A, B)` satisfying Conditions `(i)`, `(ii)`, `(iii)` together with a
trivial solution at `(y₀ = 0, yT = 0)`. -/
theorem thm_stochastic_nonvacuity :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ)
      (A : Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Ω → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ),
      P.IsComplete ∧ IsProbabilityMeasure P ∧
        ∃ (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P),
          (∀ k : Fin 1, ∀ ω, Continuous (fun t ↦ W k t ω)) ∧
          StochConditionI ℱ A ∧ StochConditionII ℱ B ∧ StochConditionIII P 1 A B ∧
          ∃ y u Z, IsStochSdeSolution hW 1 A B 0 y u Z ∧ (∫ ω, y 1 ω ∂P) = 0 := by
  obtain ⟨Ω, mΩ, P, ℱ, W, hcomp, hprob, hW, hW_cont⟩ := exists_completeFilteredWienerSpace_fin_one
  refine ⟨Ω, mΩ, P, ℱ, W, exA Ω, exB Ω, hcomp, hprob, hW, hW_cont,
    exA_condI ℱ, exB_condII ℱ, ex_condIII P, 0, 0, 0, ?_, integral_zero _ _⟩
  rw [isStochSdeSolution_iff, isL2ContinuousProcess_iff, isL2SpaceTimeAdapted_iff,
    isL2SpaceTimeMatrixAdapted_iff]
  refine ⟨⟨fun _ ↦ continuous_const, by simp⟩, fun _ ↦ stronglyMeasurable_const,
    ⟨stronglyMeasurable_const, MemLp.zero⟩,
    ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ MemLp.zero⟩,
    .of_forall fun _ ↦ rfl, fun t _ _ ↦ ?_⟩
  simp only [Pi.zero_apply, Matrix.zero_apply, ite_self, Fin.sum_univ_one]
  have hzero_fn : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := rfl
  rw [hzero_fn]
  filter_upwards [((hW 0).itoIntegral_zero_indist (.of_forall (hW_cont 0))).ae_eq_eval t] with ω hω
  rw [hω]
  simp [exA, exB]

end UniquenessCounterexampleAndNonvacuity

end Papers.arxiv_2106_07585

end
end
