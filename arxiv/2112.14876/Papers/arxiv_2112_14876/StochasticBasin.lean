module

public import Papers.arxiv_2112_14876.StochasticUniqueness

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Temporal Shift Invariance and Compensated Poisson Stay Bounds

This module provides the temporal shift invariance, Markov flow concatenation, and uniform
compensated jump stay bounds used in the unconditional proof of almost-sure extinction (`Theorem 6`,
`\label{Exit-thr}`) of `arXiv:2112.14876` (Section 4):

1. **Temporal shift invariance & flow concatenation**: `shiftJumpMeasure`,
   `shiftJumpMeasure_def`, `measurable_shiftJumpMeasure`,
   `IsSimpleJumpMeasure.isSimpleJumpMeasure_shiftJumpMeasure`,
   `isPoissonRandomMeasure_shiftJumpMeasure`, `indepFun_restrict_shiftJumpMeasure`, and
   `IsSimpleJumpMeasure.sirJumpSol_add`.
2. **Uniform compensated jump stay bounds**: `exists_compPoissonInt_stay_bound`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Temporal Shift Invariance and Flow Concatenation -/

section TemporalShift

/-- Shifts a marked point measure `μ` on `ℝ≥0 × Z` forward by time `T₀ : ℝ≥0`, restricting to
`(T₀, ∞) ×ˢ univ` and translating arrival times `t ↦ t - T₀`. -/
def shiftJumpMeasure {Z : Type*} [MeasurableSpace Z] (T₀ : ℝ≥0)
    (μ : Measure (ℝ≥0 × Z)) : Measure (ℝ≥0 × Z) :=
  (μ.restrict (Ioi T₀ ×ˢ Set.univ)).map (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2))

/-- Defining equation for `shiftJumpMeasure`. -/
theorem shiftJumpMeasure_def {Z : Type*} [MeasurableSpace Z] (T₀ : ℝ≥0)
    (μ : Measure (ℝ≥0 × Z)) :
    shiftJumpMeasure T₀ μ =
      (μ.restrict (Ioi T₀ ×ˢ Set.univ)).map (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) := rfl

/-- `shiftJumpMeasure T₀` is measurable on `Measure (ℝ≥0 × Z)`. -/
theorem measurable_shiftJumpMeasure {Z : Type*} [MeasurableSpace Z] (T₀ : ℝ≥0) :
    Measurable (shiftJumpMeasure (Z := Z) T₀) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have heq : (fun μ : Measure (ℝ≥0 × Z) ↦ shiftJumpMeasure T₀ μ E) =
      fun μ ↦ μ ((fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) ⁻¹' E ∩ (Ioi T₀ ×ˢ Set.univ)) := by
    funext μ
    rw [shiftJumpMeasure_def, Measure.map_apply hm_pair hE,
      Measure.restrict_apply (hm_pair hE)]
  rw [heq]
  exact Measure.measurable_coe ((hm_pair hE).inter (measurableSet_Ioi.prod MeasurableSet.univ))

private lemma map_fst_shiftJumpMeasure {Z : Type*} [MeasurableSpace Z] (T₀ : ℝ≥0)
    (μ : Measure (ℝ≥0 × Z)) :
    (shiftJumpMeasure T₀ μ).map Prod.fst =
      ((μ.map Prod.fst).restrict (Ioi T₀)).map (fun t : ℝ≥0 ↦ t - T₀) := by
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hm_sub : Measurable (fun t : ℝ≥0 ↦ t - T₀) := measurable_id.sub measurable_const
  ext B hB
  rw [shiftJumpMeasure_def, Measure.map_apply measurable_fst hB,
    Measure.map_apply hm_pair (measurable_fst hB),
    Measure.restrict_apply (hm_pair (measurable_fst hB)),
    Measure.map_apply hm_sub hB,
    Measure.restrict_apply (hm_sub hB),
    Measure.map_apply measurable_fst ((hm_sub hB).inter measurableSet_Ioi)]
  congr 1
  ext q
  simp [Set.mem_prod]

/-- Shifting a simple marked jump measure forward by `T₀` yields a simple marked jump measure. -/
theorem IsSimpleJumpMeasure.isSimpleJumpMeasure_shiftJumpMeasure {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (T₀ : ℝ≥0) :
    IsSimpleJumpMeasure (shiftJumpMeasure T₀ μ) := by
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hm_sub : Measurable (fun t : ℝ≥0 ↦ t - T₀) := measurable_id.sub measurable_const
  rw [isSimpleJumpMeasure_iff, map_fst_shiftJumpMeasure T₀ μ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [shiftJumpMeasure_def,
      Measure.map_apply hm_pair ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ),
      Measure.restrict_apply
        (hm_pair ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ))]
    have hemp : (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) ⁻¹' ({0} ×ˢ Set.univ) ∩
        (Ioi T₀ ×ˢ Set.univ) = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
      intro hsub hgt
      exact (tsub_eq_zero_iff_le.mp hsub).not_gt hgt
    rw [hemp, measure_empty]
  · refine ⟨fun t ↦ ?_⟩
    refine ⟨Iio (t + 1), isOpen_Iio.mem_nhds (lt_add_one t), ?_⟩
    rw [Measure.map_apply hm_sub measurableSet_Iio,
      Measure.restrict_apply (hm_sub measurableSet_Iio)]
    have hsub_set : (fun s : ℝ≥0 ↦ s - T₀) ⁻¹' Iio (t + 1) ∩ Ioi T₀ ⊆ Iic (T₀ + (t + 1)) := by
      rintro s ⟨hs1, _⟩
      exact (tsub_le_iff_left (a := s) (b := T₀) (c := t + 1)).mp hs1.le
    have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
    exact (measure_mono hsub_set).trans_lt (measure_Iic_lt_top (μ := μ.map Prod.fst))
  · exact (hμ.2.2.1.restrict).map
  · intro t
    rw [Measure.map_apply hm_sub (measurableSet_singleton t),
      Measure.restrict_apply (hm_sub (measurableSet_singleton t))]
    have hsub_sing : (fun s : ℝ≥0 ↦ s - T₀) ⁻¹' {t} ∩ Ioi T₀ ⊆ {T₀ + t} := by
      rintro s ⟨hs1, hs2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi] at hs1 hs2 ⊢
      have hle : T₀ ≤ s := hs2.le
      rw [← hs1, add_tsub_cancel_of_le hle]
    exact (measure_mono hsub_sing).trans (hμ.2.2.2.1 (T₀ + t))
  · exact (hμ.2.2.2.2.restrict).map

private lemma restrict_Ioi_prod_univ_eq {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [SigmaFinite ν] (T₀ : ℝ≥0) :
    (nnvolume.prod ν).restrict (Ioi T₀ ×ˢ Set.univ) = (nnvolume.restrict (Ioi T₀)).prod ν := by
  refine (Measure.prod_eq (μ := nnvolume.restrict (Ioi T₀)) (ν := ν) fun A B hA hB ↦ ?_).symm
  rw [Measure.restrict_apply (hA.prod hB), Set.prod_inter_prod, Set.inter_univ,
    Measure.prod_prod, Measure.restrict_apply hA]

private lemma map_sub_nnvolume_Ioi (T₀ : ℝ≥0) :
    ((nnvolume.restrict (Ioi T₀)).map (fun t : ℝ≥0 ↦ t - T₀)) = nnvolume := by
  have hm_sub : Measurable (fun t : ℝ≥0 ↦ t - T₀) := measurable_id.sub measurable_const
  refine Measure.ext_of_generateFrom_of_iUnion (C := Set.range Iic)
    (fun n : ℕ ↦ Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic
    ?_ (fun n ↦ ⟨n, rfl⟩) ?_ ?_
  · ext t
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge t
  · intro n
    rw [Measure.map_apply hm_sub measurableSet_Iic,
      Measure.restrict_apply (hm_sub measurableSet_Iic)]
    have hsub : (fun t : ℝ≥0 ↦ t - T₀) ⁻¹' Iic (n : ℝ≥0) ∩ Ioi T₀ ⊆ Iic (T₀ + n) := by
      rintro t ⟨h1, _⟩
      exact (tsub_le_iff_left (a := t) (b := T₀) (c := (n : ℝ≥0))).mp h1
    exact ((measure_mono hsub).trans_lt (by simp)).ne
  · rintro _ ⟨b, rfl⟩
    rw [Measure.map_apply hm_sub measurableSet_Iic,
      Measure.restrict_apply (hm_sub measurableSet_Iic)]
    have hpre : (fun t : ℝ≥0 ↦ t - T₀) ⁻¹' Iic b ∩ Ioi T₀ = Ioc T₀ (T₀ + b) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, tsub_le_iff_left.mp h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨tsub_le_iff_left.mpr h2, h1⟩
    rw [hpre, nnvolume_Ioc, add_tsub_cancel_left]
    simp

/-- Stationarity under time shifts: `ω ↦ shiftJumpMeasure T₀ (Prm ω)` is a marked Poisson random
measure with the exact same intensity `nnvolume.prod ν`. -/
theorem isPoissonRandomMeasure_shiftJumpMeasure {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) (T₀ : ℝ≥0) :
    IsPoissonRandomMeasure P (fun ω ↦ shiftJumpMeasure T₀ (Prm ω)) (nnvolume.prod ν) := by
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hm_sub : Measurable (fun t : ℝ≥0 ↦ t - T₀) := measurable_id.sub measurable_const
  have h1 := (hPrm.restrict ((measurableSet_Ioi (a := T₀)).prod MeasurableSet.univ)).map hm_pair
  have hint_eq : ((nnvolume.prod ν).restrict (Ioi T₀ ×ˢ Set.univ)).map
      (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) = nnvolume.prod ν := by
    rw [restrict_Ioi_prod_univ_eq ν T₀]
    refine (Measure.prod_eq (μ := nnvolume) (ν := ν) fun A B hA hB ↦ ?_).symm
    have hpre : (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) ⁻¹' (A ×ˢ B) =
        ((fun t : ℝ≥0 ↦ t - T₀) ⁻¹' A) ×ˢ B := by
      ext q; simp [Set.mem_prod]
    rw [Measure.map_apply hm_pair (hA.prod hB), hpre, Measure.prod_prod,
      ← Measure.map_apply hm_sub hA, map_sub_nnvolume_Ioi T₀]
  exact hint_eq ▸ h1

/-- Independence of past jump configuration on `(0, T₀]` and shifted future jump configuration
`shiftJumpMeasure T₀ (Prm ω)`. -/
theorem indepFun_restrict_shiftJumpMeasure {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) (T₀ : ℝ≥0) :
    IndepFun (fun ω ↦ (Prm ω).restrict (Ioc 0 T₀ ×ˢ Set.univ))
      (fun ω ↦ shiftJumpMeasure T₀ (Prm ω)) P := by
  have hdisj : Disjoint (Ioc 0 T₀ ×ˢ (Set.univ : Set Z)) (Ioi T₀ ×ˢ Set.univ) :=
    Set.disjoint_prod.mpr (Or.inl Ioc_disjoint_Ioi_same)
  have hind := hPrm.indepFun_restrict
    (measurableSet_Ioc.prod MeasurableSet.univ) (measurableSet_Ioi.prod MeasurableSet.univ) hdisj
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  exact hind.comp measurable_id (Measure.measurable_map _ hm_pair)

/-- Pathwise Markov flow concatenation: for every simple jump measure `μ`, `T₀ : ℝ≥0`, and
`t ≥ 0`, `sirJumpSol p ν ε μ x₀ (T₀ + t)` equals `sirJumpSol` driven by `shiftJumpMeasure T₀ μ`
started from `sirJumpSol p ν ε μ x₀ T₀`. -/
theorem IsSimpleJumpMeasure.sirJumpSol_add {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z}
    [IsFiniteMeasure ν] {ε : Z → ℝ} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (T₀ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    sirJumpSol p ν ε μ x₀ ((T₀ : ℝ) + t) =
      sirJumpSol p ν ε (shiftJumpMeasure T₀ μ) (sirJumpSol p ν ε μ x₀ (T₀ : ℝ)) t := by
  let y₀ := sirJumpSol p ν ε μ x₀ (T₀ : ℝ)
  let μ' := shiftJumpMeasure T₀ μ
  let Y : ℝ → Fin 3 → ℝ := fun s ↦ sirJumpSol p ν ε μ x₀ ((T₀ : ℝ) + s)
  have hy₀_mem := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hx₀ hbound T₀.coe_nonneg
  have hM'_le : max (totalPop y₀) (p.θ / p.η) ≤ max (totalPop x₀) (p.θ / p.η) :=
    max_le hy₀_mem.2 (le_max_right _ _)
  have hbound' : HasJumpPositivityBound ε (max (totalPop y₀) (p.θ / p.η)) := by
    obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
    exact ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hM'_le hB_nn).trans_lt hBM, hε_bd⟩
  have hμ' : IsSimpleJumpMeasure μ' := hμ.isSimpleJumpMeasure_shiftJumpMeasure T₀
  have hsol_orig := hμ.isJumpSIRSIntegralSol_sirJumpSol hp ν hx₀ hbound
  obtain ⟨hX0, hX_left, hX_int1, hX_int2, hX_int3, hX_eq⟩ := hsol_orig
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have htoNN (s : ℝ) (hs : 0 ≤ s) : ((T₀ : ℝ) + s).toNNReal = T₀ + s.toNNReal := by
    ext
    simp [Real.coe_toNNReal s hs, Real.coe_toNNReal ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)]
  have hpre_box (s : ℝ) (hs : 0 ≤ s) :
      (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) ⁻¹' (Ioc 0 s.toNNReal ×ˢ Set.univ) ∩
        (Ioi T₀ ×ˢ Set.univ) = Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ := by
    rw [htoNN s hs]
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi,
      Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h2, tsub_le_iff_left.mp h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨tsub_pos_of_lt h1, tsub_le_iff_left.mpr h2⟩, h1⟩
  have hll_shift : ∀ (s : ℝ), 0 ≤ s →
      ∀ q ∈ Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ (Set.univ : Set Z),
      (ε q.2 * Function.leftLim (fun r ↦ Y r 0) ((q.1 - T₀ : ℝ≥0) : ℝ) *
        Function.leftLim (fun r ↦ Y r 1) ((q.1 - T₀ : ℝ≥0) : ℝ)) =
      (ε q.2 * Function.leftLim (fun r ↦ sirJumpSol p ν ε μ x₀ r 0) (q.1 : ℝ) *
        Function.leftLim (fun r ↦ sirJumpSol p ν ε μ x₀ r 1) (q.1 : ℝ)) := by
    rintro s _ q ⟨hq_ioc, _⟩
    have hT0_lt : (T₀ : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq_ioc.1
    have hsub_eq : (T₀ : ℝ) + ((q.1 - T₀ : ℝ≥0) : ℝ) = (q.1 : ℝ) := by
      rw [NNReal.coe_sub hq_ioc.1.le]
      ring
    have hll0 : Function.leftLim (fun r ↦ Y r 0) ((q.1 - T₀ : ℝ≥0) : ℝ) =
        Function.leftLim (fun r ↦ sirJumpSol p ν ε μ x₀ r 0) (q.1 : ℝ) := by
      obtain ⟨l, hl⟩ := hX_left (q.1 : ℝ) (lt_of_le_of_lt T₀.coe_nonneg hT0_lt)
      have hl0 : Tendsto (fun r ↦ sirJumpSol p ν ε μ x₀ r 0) (𝓝[<] (q.1 : ℝ)) (𝓝 (l 0)) :=
        (continuous_apply 0).continuousAt.tendsto.comp hl
      have hlY : Tendsto (fun r ↦ Y r 0) (𝓝[<] ((q.1 - T₀ : ℝ≥0) : ℝ)) (𝓝 (l 0)) := by
        have hmap_t : Tendsto (fun r : ℝ ↦ (T₀ : ℝ) + r)
            (𝓝[<] ((q.1 - T₀ : ℝ≥0) : ℝ)) (𝓝[<] (q.1 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : ContinuousAt (fun r : ℝ ↦ (T₀ : ℝ) + r) ((q.1 - T₀ : ℝ≥0) : ℝ) :=
              (continuous_const.add continuous_id).continuousAt
            simpa [hsub_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            change (T₀ : ℝ) + r < (q.1 : ℝ)
            linarith [show r < ((q.1 - T₀ : ℝ≥0) : ℝ) from hr]
        exact hl0.comp hmap_t
      rw [leftLim_eq_of_tendsto hlY, leftLim_eq_of_tendsto hl0]
    have hll1 : Function.leftLim (fun r ↦ Y r 1) ((q.1 - T₀ : ℝ≥0) : ℝ) =
        Function.leftLim (fun r ↦ sirJumpSol p ν ε μ x₀ r 1) (q.1 : ℝ) := by
      obtain ⟨l, hl⟩ := hX_left (q.1 : ℝ) (lt_of_le_of_lt T₀.coe_nonneg hT0_lt)
      have hl1 : Tendsto (fun r ↦ sirJumpSol p ν ε μ x₀ r 1) (𝓝[<] (q.1 : ℝ)) (𝓝 (l 1)) :=
        (continuous_apply 1).continuousAt.tendsto.comp hl
      have hlY : Tendsto (fun r ↦ Y r 1) (𝓝[<] ((q.1 - T₀ : ℝ≥0) : ℝ)) (𝓝 (l 1)) := by
        have hmap_t : Tendsto (fun r : ℝ ↦ (T₀ : ℝ) + r)
            (𝓝[<] ((q.1 - T₀ : ℝ≥0) : ℝ)) (𝓝[<] (q.1 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : ContinuousAt (fun r : ℝ ↦ (T₀ : ℝ) + r) ((q.1 - T₀ : ℝ≥0) : ℝ) :=
              (continuous_const.add continuous_id).continuousAt
            simpa [hsub_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            change (T₀ : ℝ) + r < (q.1 : ℝ)
            linarith [show r < ((q.1 - T₀ : ℝ≥0) : ℝ) from hr]
        exact hl1.comp hmap_t
      rw [leftLim_eq_of_tendsto hlY, leftLim_eq_of_tendsto hl1]
    rw [hll0, hll1]
  have hY_sol : IsJumpSIRSIntegralSol p ν ε μ' y₀ Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun s hs ↦ ?_⟩
    · simp [Y, y₀]
    · intro s hs
      obtain ⟨l, hl⟩ := hX_left ((T₀ : ℝ) + s) (by linarith [T₀.coe_nonneg])
      refine ⟨l, hl.comp ?_⟩
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun r : ℝ ↦ (T₀ : ℝ) + r) s :=
          (continuous_const.add continuous_id).continuousAt
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        change (T₀ : ℝ) + r < (T₀ : ℝ) + s
        linarith [show r < s from hr]
    · intro s hs
      have h1 := (hX_int1 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr
          (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩)))
      have hcomp := h1.comp_add_left (T₀ : ℝ)
      simpa only [sub_self, add_sub_cancel_left] using hcomp
    · intro s hs
      have h1 := (hX_int2 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr
          (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩)))
      have hcomp := h1.comp_add_left (T₀ : ℝ)
      simpa only [sub_self, add_sub_cancel_left] using hcomp
    · intro s _
      exact (hμ'.integral_Ioc_eq_finset_sum s.toNNReal _).1
    · let fOrig : ℝ≥0 × Z → ℝ := fun q ↦
        ε q.2 * Function.leftLim (fun r ↦ sirJumpSol p ν ε μ x₀ r 0) (q.1 : ℝ) *
          Function.leftLim (fun r ↦ sirJumpSol p ν ε μ x₀ r 1) (q.1 : ℝ)
      let fShift : ℝ≥0 × Z → ℝ := fun q ↦
        ε q.2 * Function.leftLim (fun r ↦ Y r 0) (q.1 : ℝ) *
          Function.leftLim (fun r ↦ Y r 1) (q.1 : ℝ)
      have hres_eq : μ'.restrict (Ioc 0 s.toNNReal ×ˢ Set.univ) =
          (μ.restrict (Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ)).map
            (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2)) := by
        ext E hE
        rw [Measure.restrict_apply hE]
        change shiftJumpMeasure T₀ μ (E ∩ Ioc 0 s.toNNReal ×ˢ Set.univ) = _
        rw [shiftJumpMeasure_def,
          Measure.map_apply hm_pair (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
          Measure.restrict_apply
            (hm_pair (hE.inter (measurableSet_Ioc.prod MeasurableSet.univ))),
          Measure.map_apply hm_pair hE,
          Measure.restrict_apply (hm_pair hE)]
        congr 1
        rw [Set.preimage_inter, Set.inter_assoc, hpre_box s hs]
      have hint_jump_eq :
          (∫ q in Ioc 0 s.toNNReal ×ˢ Set.univ, fShift q ∂μ') =
          (∫ q in Ioc 0 (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ, fOrig q ∂μ) -
            ∫ q in Ioc 0 T₀ ×ˢ Set.univ, fOrig q ∂μ := by
        have hae_m : AEStronglyMeasurable fShift
            ((μ.restrict (Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ)).map
              (fun q : ℝ≥0 × Z ↦ (q.1 - T₀, q.2))) := by
          rw [← hres_eq]
          exact (hμ'.integral_Ioc_eq_finset_sum s.toNNReal fShift).1.aestronglyMeasurable
        have hmap_int : ∫ q in Ioc 0 s.toNNReal ×ˢ Set.univ, fShift q ∂μ' =
            ∫ q in Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ,
              fShift (q.1 - T₀, q.2) ∂μ := by
          rw [hres_eq, integral_map hm_pair.aemeasurable hae_m]
        have hcongr_int :
            ∫ q in Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ, fShift (q.1 - T₀, q.2) ∂μ =
            ∫ q in Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ, fOrig q ∂μ :=
          setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) (hll_shift s hs)
        have hT0_le : T₀ ≤ ((T₀ : ℝ) + s).toNNReal := by
          rw [htoNN s hs]; exact le_self_add
        have hunion : (Ioc 0 T₀ ×ˢ (Set.univ : Set Z)) ∪
            (Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ) =
            Ioc 0 (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ := by
          rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc zero_le hT0_le]
        have hdisj_u : Disjoint (Ioc 0 T₀ ×ˢ (Set.univ : Set Z))
            (Ioc T₀ (((T₀ : ℝ) + s).toNNReal) ×ˢ Set.univ) :=
          Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl))
        have htot_int := hX_int3 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)
        rw [← hunion] at htot_int
        have hsplit_u := setIntegral_union hdisj_u (measurableSet_Ioc.prod MeasurableSet.univ)
          htot_int.left_of_union htot_int.right_of_union
        rw [hunion] at hsplit_u
        linarith
      have hT0_eq := hX_eq (T₀ : ℝ) T₀.coe_nonneg
      have hT0s_eq := hX_eq ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)
      rw [Real.toNNReal_coe] at hT0_eq
      have hsplit_f := intervalIntegral.integral_add_adjacent_intervals
        ((hX_int1 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr
            (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩))))
        ((hX_int1 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr
            (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩))))
      have hshift_f : ∫ r in (0 : ℝ)..s, sirField p (Y r) =
          ∫ r in (T₀ : ℝ)..((T₀ : ℝ) + s), sirField p (sirJumpSol p ν ε μ x₀ r) := by
        have h1 := intervalIntegral.integral_comp_add_left
          (fun r ↦ sirField p (sirJumpSol p ν ε μ x₀ r)) (T₀ : ℝ) (a := 0) (b := s)
        simpa only [add_zero] using h1
      have hsplit_c := intervalIntegral.integral_add_adjacent_intervals
        ((hX_int2 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr
            (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩))))
        ((hX_int2 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr
            (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩))))
      have hshift_c : ∫ r in (0 : ℝ)..s, ∫ u, ε u * Y r 0 * Y r 1 ∂ν =
          ∫ r in (T₀ : ℝ)..((T₀ : ℝ) + s),
            ∫ u, ε u * sirJumpSol p ν ε μ x₀ r 0 * sirJumpSol p ν ε μ x₀ r 1 ∂ν := by
        have h1 := intervalIntegral.integral_comp_add_left
          (fun r ↦ ∫ u, ε u * sirJumpSol p ν ε μ x₀ r 0 * sirJumpSol p ν ε μ x₀ r 1 ∂ν)
          (T₀ : ℝ) (a := 0) (b := s)
        simpa only [add_zero] using h1
      have hproj_int (i : Fin 3) (a b : ℝ)
          (hint : IntervalIntegrable (fun r ↦ sirField p (sirJumpSol p ν ε μ x₀ r)) volume a b) :
          (∫ r in a..b, sirField p (sirJumpSol p ν ε μ x₀ r)) i =
            ∫ r in a..b, sirField p (sirJumpSol p ν ε μ x₀ r) i := by
        let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
        exact (proj.intervalIntegral_comp_comm hint).symm
      have hproj_Y (i : Fin 3) :
          (∫ r in (0 : ℝ)..s, sirField p (Y r)) i = ∫ r in (0 : ℝ)..s, sirField p (Y r) i := by
        let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
        have h1 := (hX_int1 ((T₀ : ℝ) + s) (add_nonneg T₀.coe_nonneg hs)).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr
            (Or.inl ⟨T₀.coe_nonneg, le_add_of_nonneg_right hs⟩)))
        have hcomp : IntervalIntegrable (fun r ↦ sirField p (Y r)) volume 0 s := by
          simpa only [sub_self, add_sub_cancel_left] using h1.comp_add_left (T₀ : ℝ)
        exact (proj.intervalIntegral_comp_comm hcomp).symm
      have hf_coord (i : Fin 3) :
          (∫ r in (0 : ℝ)..((T₀ : ℝ) + s), sirField p (sirJumpSol p ν ε μ x₀ r) i) =
            (∫ r in (0 : ℝ)..(T₀ : ℝ), sirField p (sirJumpSol p ν ε μ x₀ r) i) +
              ∫ r in (0 : ℝ)..s, sirField p (Y r) i := by
        have hvec := congrFun (hsplit_f.symm.trans (congrArg _ hshift_f.symm)) i
        rw [Pi.add_apply,
          hproj_int i 0 ((T₀ : ℝ) + s) (hX_int1 _ (add_nonneg T₀.coe_nonneg hs)),
          hproj_int i 0 (T₀ : ℝ) (hX_int1 _ T₀.coe_nonneg),
          hproj_Y i] at hvec
        exact hvec
      dsimp only [Y, y₀, fOrig, fShift] at hT0_eq hT0s_eq hshift_c hint_jump_eq hf_coord ⊢
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hf_coord 0
        linarith [hT0_eq.1, hT0s_eq.1]
      · have h1 := hf_coord 1
        linarith [hT0_eq.2.1, hT0s_eq.2.1]
      · have h2 := hf_coord 2
        linarith [hT0_eq.2.2, hT0s_eq.2.2]
  exact hμ'.eq_sirJumpSol_of_isJumpSIRSIntegralSol hp hy₀_mem.1 hbound' hY_sol t ht

end TemporalShift

/-! ### 2. Uniform Compensated Jump Stay Bounds -/

section UniformStayBound

private lemma one_add_eps_mul_pos' {Z : Type*} {ε : Z → ℝ} {B M s : ℝ}
    (hB_nn : 0 ≤ B) (hBM : B * M < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (u : Z) :
    0 < 1 + ε u * s ∧ 1 + ε u * s ≤ 1 + B * M := by
  have hεu := abs_le.mp (hε_bd u)
  have hmul_lo : -(B * M) ≤ ε u * s := by nlinarith
  have hmul_hi : ε u * s ≤ B * M := mul_le_mul hεu.2 hsM hs0 hB_nn
  exact ⟨by linarith, by linarith⟩

private lemma jumpCount_eq_self' {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (T : ℝ≥0) :
    (jumpCount μ T : ℝ≥0∞) = (μ.map Prod.fst) (Iic T) := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  obtain ⟨k, hk⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Iic
    (measure_Iic_lt_top (μ := μ.map Prod.fst))
  rw [jumpCount_def, hk]
  simp

private lemma abs_compPoissonInt_sub_nat_le {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z}
    [IsFiniteMeasure ν] {ε : Z → ℝ} {B M₀ : ℝ} (hM₀ : p.θ / p.η ≤ M₀)
    (hε : Measurable ε) (hB_nn : 0 ≤ B) (hBM : B * M₀ < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant3) (hyM : totalPop y ≤ M₀)
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {a b : ℕ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc (a : ℝ) (b : ℝ)) :
    let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' y s 0
    let C := max |Real.log (1 - B * M₀)| |Real.log (1 + B * M₀)|
    |compPoissonInt SProc (logJumpKernel ε) ν μ t -
        compPoissonInt SProc (logJumpKernel ε) ν μ a| ≤
      C * (⌊((μ.map Prod.fst) (Ioc (a : ℝ≥0) (b : ℝ≥0))).toNNReal⌋₊ : ℝ) +
        C * ν.real Set.univ * ((b : ℝ) - (a : ℝ)) := by
  intro SProc C
  have hM₀_nn : 0 ≤ M₀ := (div_nonneg hp.1 hp.2.2.1.le).trans hM₀
  have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM hM₀
  have hbound_y : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)) :=
    ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hMy_le hB_nn).trans_lt hBM, hε_bd⟩
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hν_nn : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  have ht_nn : 0 ≤ t := (Nat.cast_nonneg a).trans ht.1
  let tnn : ℝ≥0 := t.toNNReal
  let ann : ℝ≥0 := (a : ℝ≥0)
  let bnn : ℝ≥0 := (b : ℝ≥0)
  have hann_le : ann ≤ tnn :=
    (Real.le_toNNReal_iff_coe_le ht_nn).mpr ht.1
  have htnn_le : tnn ≤ bnn := Real.toNNReal_le_iff_le_coe.mpr (by exact_mod_cast ht.2)
  have hsplit_j :
      (∫ q in Ioc 0 tnn ×ˢ Set.univ,
          logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2 ∂μ) -
        ∫ q in Ioc 0 ann ×ˢ Set.univ,
          logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2 ∂μ =
        ∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann),
          Option.elim (jumpMark μ m_i) (0 : ℝ)
            (fun u ↦ logJumpKernel ε
              (Function.leftLim (SProc μ) ((jumpTimeNN μ m_i).toNNReal : ℝ)) u) := by
    rw [(hμ.integral_Ioc_eq_finset_sum tnn _).2, (hμ.integral_Ioc_eq_finset_sum ann _).2]
    have hmono_c : jumpCount μ ann ≤ jumpCount μ tnn := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr hann_le)
      rw [← jumpCount_eq_self' hμ, ← jumpCount_eq_self' hμ] at hle_m
      exact_mod_cast hle_m
    exact (Finset.sum_sdiff_eq_sub (Finset.range_mono hmono_c)).symm
  have hint_0t : IntervalIntegrable (fun s ↦ ∫ u, logJumpKernel ε (SProc μ s) u ∂ν) volume 0 t := by
    let safeK : (Fin 3 → ℝ) → ℝ := fun z ↦ ∫ u, logJumpKernel ε (min (max (z 0) 0) M₀) u ∂ν
    have hc_safe : ContinuousOn safeK nonnegOrthant3 := by
      refine continuousOn_of_dominated
        (bound := fun _ ↦ C)
        (fun z _ ↦ ((measurable_const.add
          (hε.mul_const (max (min (max (z 0) 0) M₀) 0))).log).aestronglyMeasurable)
        (fun z _ ↦ ae_of_all _ fun u ↦ ?_)
        (integrable_const C)
        (ae_of_all _ fun u ↦ ?_)
      · have hs0 : 0 ≤ max (min (max (z 0) 0) M₀) 0 := le_max_right _ _
        have hsM : max (min (max (z 0) 0) M₀) 0 ≤ M₀ := max_le (min_le_right _ _) hM₀_nn
        have hpos := one_add_eps_mul_pos' hB_nn hBM hε_bd hs0 hsM u
        have hεu := abs_le.mp (hε_bd u)
        have hmul_lo : -(B * M₀) ≤ ε u * max (min (max (z 0) 0) M₀) 0 := by nlinarith
        have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * max (min (max (z 0) 0) M₀) 0) :=
          Real.log_le_log (by linarith) (by linarith)
        have hlog_hi : Real.log (1 + ε u * max (min (max (z 0) 0) M₀) 0) ≤ Real.log (1 + B * M₀) :=
          Real.log_le_log hpos.1 hpos.2
        rw [Real.norm_eq_abs, logJumpKernel_def, abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
          linarith [neg_abs_le (Real.log (1 - B * M₀))]
        · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
          linarith [le_abs_self (Real.log (1 + B * M₀))]
      · have hcl : ContinuousOn (fun z : Fin 3 → ℝ ↦ max (min (max (z 0) 0) M₀) 0)
            nonnegOrthant3 :=
          ((((continuous_apply 0).max continuous_const).min continuous_const).max
            continuous_const).continuousOn
        have harg : ContinuousOn (fun z : Fin 3 → ℝ ↦ 1 + ε u * max (min (max (z 0) 0) M₀) 0)
            nonnegOrthant3 :=
          continuousOn_const.add (continuousOn_const.mul hcl)
        exact harg.log fun z _ ↦ (one_add_eps_mul_pos' hB_nn hBM hε_bd
          (le_max_right _ _) (max_le (min_le_right _ _) hM₀_nn) u).1.ne'
    have hcongr_k : ∀ s ∈ uIoc 0 t,
        safeK (sirJumpSol p ν ε μ y s) = ∫ u, logJumpKernel ε (SProc μ s) u ∂ν := by
      intro s hs
      rw [uIoc_of_le ht_nn] at hs
      have hYs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy hbound_y hs.1.le
      have hYs0_nn : 0 ≤ SProc μ s := hYs.1 0
      have hYs0_M : SProc μ s ≤ M₀ :=
        ((coord_le_totalPop_of_mem_nonnegOrthant3 hYs.1 0).trans hYs.2).trans hMy_le
      dsimp only [safeK, SProc]
      rw [max_eq_left hYs0_nn, min_eq_left hYs0_M]
    exact (intervalIntegrable_piecewise_sirJumpSol (ν := ν) hp hy hbound_y hμ hc_safe ht_nn).congr
      hcongr_k
  have hmem_a : (a : ℝ) ∈ Set.uIcc 0 t :=
    Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg a, ht.1⟩)
  have hsplit_d :
      (∫ s in (0 : ℝ)..t, ∫ u, logJumpKernel ε (SProc μ s) u ∂ν) -
        ∫ s in (0 : ℝ)..(a : ℝ), ∫ u, logJumpKernel ε (SProc μ s) u ∂ν =
        ∫ s in (a : ℝ)..t, ∫ u, logJumpKernel ε (SProc μ s) u ∂ν := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_0t.mono_set (Set.uIcc_subset_uIcc_left hmem_a))
      (hint_0t.mono_set (Set.uIcc_subset_uIcc_right hmem_a))
    linarith
  have hcomp_eq : compPoissonInt SProc (logJumpKernel ε) ν μ t -
      compPoissonInt SProc (logJumpKernel ε) ν μ a =
      ((∫ q in Ioc 0 tnn ×ˢ Set.univ,
          logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2 ∂μ) -
        ∫ q in Ioc 0 ann ×ˢ Set.univ,
          logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2 ∂μ) -
      ((∫ s in (0 : ℝ)..t, ∫ u, logJumpKernel ε (SProc μ s) u ∂ν) -
        ∫ s in (0 : ℝ)..(a : ℝ), ∫ u, logJumpKernel ε (SProc μ s) u ∂ν) := by
    rw [compPoissonInt_def, compPoissonInt_def]
    dsimp only [tnn, ann]
    rw [show ((a : ℝ)).toNNReal = (a : ℝ≥0) by
      rw [← NNReal.coe_natCast, Real.toNNReal_coe]]
    ring
  have hab_nn : ann ≤ bnn := by
    dsimp only [ann, bnn]
    exact Nat.cast_le.mpr hab
  have hcount_diff : jumpCount μ bnn - jumpCount μ ann =
      ⌊((μ.map Prod.fst) (Ioc ann bnn)).toNNReal⌋₊ := by
    have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
    have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr hab_nn)
    rw [← jumpCount_eq_self' hμ, ← jumpCount_eq_self' hμ] at hle_m
    have hle_c : jumpCount μ ann ≤ jumpCount μ bnn := by exact_mod_cast hle_m
    have hsplit_m : (μ.map Prod.fst) (Iic ann) + (μ.map Prod.fst) (Ioc ann bnn) =
        (μ.map Prod.fst) (Iic bnn) := by
      rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hab_nn]
    rw [← jumpCount_eq_self' hμ ann, ← jumpCount_eq_self' hμ bnn] at hsplit_m
    obtain ⟨k, hk⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Ioc
      ((measure_mono Ioc_subset_Iic_self).trans_lt (measure_Iic_lt_top (μ := μ.map Prod.fst)))
    rw [hk] at hsplit_m ⊢
    simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hnat : jumpCount μ ann + k = jumpCount μ bnn := by exact_mod_cast hsplit_m
    omega
  rw [hcomp_eq, hsplit_j, hsplit_d]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have hterm_bd (m_i : ℕ)
        (hm_i : m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann)) :
        |Option.elim (jumpMark μ m_i) (0 : ℝ) (fun u ↦ logJumpKernel ε
          (Function.leftLim (SProc μ) ((jumpTimeNN μ m_i).toNNReal : ℝ)) u)| ≤ C := by
      have hm_lt : jumpTimeNN μ m_i < ∞ :=
        ((hμ.jumpTimeNN_le_iff m_i tnn).mpr
          (Finset.mem_range.mp (Finset.mem_sdiff.mp hm_i).1)).trans_lt (by simp)
      cases hmk : jumpMark μ m_i with
      | none => simp [hC_nn]
      | some u =>
        simp only [Option.elim_some]
        have ht_pos : (0 : ℝ) < ((jumpTimeNN μ m_i).toNNReal : ℝ) := by
          have h0 : (0 : ℝ≥0∞) < ((jumpTimeNN μ m_i).toNNReal : ℝ≥0∞) := by
            rw [ENNReal.coe_toNNReal hm_lt.ne]; exact hμ.jumpTimeNN_pos m_i
          exact_mod_cast h0
        obtain ⟨l, hl⟩ := hμ.tendsto_sirJumpSol_nhdsLT hp ν hy hbound_y ht_pos
        have hl0 : Tendsto (SProc μ) (𝓝[<] ((jumpTimeNN μ m_i).toNNReal : ℝ)) (𝓝 (l 0)) :=
          (continuous_apply 0).continuousAt.tendsto.comp hl
        have htot_tend : Tendsto (fun s ↦ totalPop (sirJumpSol p ν ε μ y s))
            (𝓝[<] ((jumpTimeNN μ m_i).toNNReal : ℝ)) (𝓝 (totalPop l)) :=
          (((continuous_apply 0).continuousAt.tendsto.comp hl).add
            ((continuous_apply 1).continuousAt.tendsto.comp hl)).add
            ((continuous_apply 2).continuousAt.tendsto.comp hl)
        have hl_mem : l ∈ nonnegOrthant3 ∧ totalPop l ≤ max (totalPop y) (p.θ / p.η) :=
          ⟨fun i ↦ isClosed_Ici.mem_of_tendsto
            ((continuous_apply i).continuousAt.tendsto.comp hl)
            (eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds ht_pos).mono fun s hs _ ↦
              (hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy hbound_y hs.le).1 i)),
            isClosed_Iic.mem_of_tendsto htot_tend
              (eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds ht_pos).mono fun s hs _ ↦
                (hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy hbound_y hs.le).2))⟩
        have hl0_nn : 0 ≤ l 0 := hl_mem.1 0
        have hl0_M : l 0 ≤ M₀ :=
          ((coord_le_totalPop_of_mem_nonnegOrthant3 hl_mem.1 0).trans hl_mem.2).trans hMy_le
        rw [leftLim_eq_of_tendsto hl0, logJumpKernel_def, max_eq_left hl0_nn]
        have hpos := one_add_eps_mul_pos' hB_nn hBM hε_bd hl0_nn hl0_M u
        have hεu := abs_le.mp (hε_bd u)
        have hmul_lo : -(B * M₀) ≤ ε u * l 0 := by nlinarith
        have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * l 0) :=
          Real.log_le_log (by linarith) (by linarith)
        have hlog_hi : Real.log (1 + ε u * l 0) ≤ Real.log (1 + B * M₀) :=
          Real.log_le_log hpos.1 hpos.2
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
          linarith [neg_abs_le (Real.log (1 - B * M₀))]
        · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
          linarith [le_abs_self (Real.log (1 + B * M₀))]
    have hmono_c1 : jumpCount μ tnn ≤ jumpCount μ bnn := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr htnn_le)
      rw [← jumpCount_eq_self' hμ, ← jumpCount_eq_self' hμ] at hle_m
      exact_mod_cast hle_m
    have hmono_c2 : jumpCount μ ann ≤ jumpCount μ bnn := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr (hann_le.trans htnn_le))
      rw [← jumpCount_eq_self' hμ, ← jumpCount_eq_self' hμ] at hle_m
      exact_mod_cast hle_m
    have hcard : (Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann)).card ≤
        jumpCount μ bnn - jumpCount μ ann := by
      have hsub_f : Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann) ⊆
          Finset.range (jumpCount μ bnn) \ Finset.range (jumpCount μ ann) :=
        Finset.sdiff_subset_sdiff (Finset.range_mono hmono_c1) Subset.rfl
      refine (Finset.card_le_card hsub_f).trans_eq ?_
      rw [Finset.card_sdiff_of_subset (Finset.range_mono hmono_c2), Finset.card_range,
        Finset.card_range]
    calc
      |∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann),
          Option.elim (jumpMark μ m_i) (0 : ℝ) (fun u ↦
            logJumpKernel ε (Function.leftLim (SProc μ) ((jumpTimeNN μ m_i).toNNReal : ℝ)) u)|
        ≤ ∑ _ ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann), C :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
      _ = C * (Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann)).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ C * (jumpCount μ bnn - jumpCount μ ann : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hC_nn
      _ = C * (⌊((μ.map Prod.fst) (Ioc ann bnn)).toNNReal⌋₊ : ℝ) := by rw [hcount_diff]
  · have hpt_int (u : Z) (s : ℝ) (hs0 : 0 ≤ SProc μ s) (hsM : SProc μ s ≤ M₀) :
        |Real.log (1 + ε u * SProc μ s)| ≤ C := by
      have hpos := one_add_eps_mul_pos' hB_nn hBM hε_bd hs0 hsM u
      have hεu := abs_le.mp (hε_bd u)
      have hmul_lo : -(B * M₀) ≤ ε u * SProc μ s := by nlinarith
      have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * SProc μ s) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_hi : Real.log (1 + ε u * SProc μ s) ≤ Real.log (1 + B * M₀) :=
        Real.log_le_log hpos.1 hpos.2
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (Real.log (1 - B * M₀))]
      · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
        linarith [le_abs_self (Real.log (1 + B * M₀))]
    calc
      |∫ s in (a : ℝ)..t, ∫ u, logJumpKernel ε (SProc μ s) u ∂ν|
        ≤ ∫ s in (a : ℝ)..t, C * ν.real Set.univ := by
          refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
            (intervalIntegral.integral_mono_on ht.1
              (hint_0t.mono_set (Set.uIcc_subset_uIcc_right hmem_a)).norm
              intervalIntegrable_const fun s hs ↦ ?_)
          have hYs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy hbound_y
            ((Nat.cast_nonneg a).trans hs.1)
          have hYs0_nn : 0 ≤ SProc μ s := hYs.1 0
          have hYs0_M : SProc μ s ≤ M₀ :=
            ((coord_le_totalPop_of_mem_nonnegOrthant3 hYs.1 0).trans hYs.2).trans hMy_le
          calc
            |∫ u, logJumpKernel ε (SProc μ s) u ∂ν|
              ≤ ∫ u, |logJumpKernel ε (SProc μ s) u| ∂ν := abs_integral_le_integral_abs
            _ ≤ ∫ _, C ∂ν := integral_mono
                (Integrable.of_bound ((measurable_const.add
                  (hε.mul_const (max (SProc μ s) 0))).log).aestronglyMeasurable
                  C (ae_of_all _ fun u ↦ by
                    change |Real.log (1 + ε u * max (SProc μ s) 0)| ≤ C
                    rw [max_eq_left hYs0_nn]
                    exact hpt_int u s hYs0_nn hYs0_M)).abs
                (integrable_const _) fun u ↦ by
                  change |Real.log (1 + ε u * max (SProc μ s) 0)| ≤ C
                  rw [max_eq_left hYs0_nn]
                  exact hpt_int u s hYs0_nn hYs0_M
            _ = C * ν.real Set.univ := by
              rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ = C * ν.real Set.univ * (t - (a : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ C * ν.real Set.univ * ((b : ℝ) - (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (mul_nonneg hC_nn hν_nn)

private lemma sq_ge_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ x ^ 2 := by nlinarith

private lemma stay_bound_sum_term_le {C lam K_tot a_sl B_stay : ℝ}
    (hlam : 0 ≤ lam) (hK : K_tot = C ^ 2 * lam + 36 * C ^ 2 * (lam ^ 2 + lam) + 1) (k : ℕ) :
    (((k : ℝ) ^ 2) * C ^ 2 * lam) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 +
      (2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam)) /
        (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hk_le : (k : ℝ) ^ 2 ≤ max ((k : ℝ) ^ 2) 1 := le_max_left _ _
  have hm_pos : 0 < max ((k : ℝ) ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2k1_sq : (2 * (k : ℝ) + 1) ^ 2 ≤ 9 * max ((k : ℝ) ^ 2) 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hm_eq : max ((k : ℝ) ^ 2) 1 = (k : ℝ) ^ 2 := max_eq_left (by nlinarith)
      rw [hm_eq]
      nlinarith
  have h2k1_lin : 2 * (k : ℝ) + 1 ≤ 3 * max ((k : ℝ) ^ 2) 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hm_eq : max ((k : ℝ) ^ 2) 1 = (k : ℝ) ^ 2 := max_eq_left (by nlinarith)
      rw [hm_eq]
      nlinarith
  have h1 : ((k : ℝ) ^ 2) * C ^ 2 * lam ≤ (C ^ 2 * lam) * max ((k : ℝ) ^ 2) 1 := by
    have heq : ((k : ℝ) ^ 2) * C ^ 2 * lam = (C ^ 2 * lam) * (k : ℝ) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hk_le (mul_nonneg (sq_nonneg C) hlam)
  have h2 : 2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam) ≤
      (36 * C ^ 2 * (lam ^ 2 + lam)) * max ((k : ℝ) ^ 2) 1 := by
    have ha : 2 * ((2 * (k : ℝ) + 1) * lam) ^ 2 = 2 * lam ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by ring
    rw [ha]
    have hb : 2 * lam ^ 2 * (2 * (k : ℝ) + 1) ^ 2 + (2 * (k : ℝ) + 1) * lam ≤
        (18 * lam ^ 2 + 3 * lam) * max ((k : ℝ) ^ 2) 1 := by
      nlinarith [sq_nonneg lam, hm_pos]
    have hc : (18 * lam ^ 2 + 3 * lam) * max ((k : ℝ) ^ 2) 1 ≤
        (18 * (lam ^ 2 + lam)) * max ((k : ℝ) ^ 2) 1 := by
      nlinarith [hm_pos]
    have hd : 2 * C ^ 2 * ((18 * (lam ^ 2 + lam)) * max ((k : ℝ) ^ 2) 1) =
        (36 * C ^ 2 * (lam ^ 2 + lam)) * max ((k : ℝ) ^ 2) 1 := by ring
    nlinarith [sq_nonneg C, sq_nonneg lam, hm_pos]
  rw [hK]
  nlinarith [hm_pos]

private lemma stay_bound_head_term_le {K_tot a_sl B_stay η_fail : ℝ} {N_cut k : ℕ}
    (hK_pos : 0 < K_tot) (ha_nn : 0 ≤ a_sl) (hB_nn : 0 ≤ B_stay) (hη : 0 < η_fail)
    (hN1_nat : 1 ≤ N_cut) (hk : k < N_cut)
    (hB_def : B_stay = 2 * Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1) + 2) :
    (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (η_fail / 4) / (N_cut : ℝ) := by
  have hN_pos : (0 : ℝ) < N_cut := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1_nat)
  have hk_lt_N : (k : ℝ) ≤ (N_cut : ℝ) := by exact_mod_cast hk.le
  have hmax_le : max ((k : ℝ) ^ 2) 1 ≤ (N_cut : ℝ) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ N_cut := by exact_mod_cast hN1_nat
    exact max_le (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_lt_N 2) (by nlinarith)
  have hden_ge : (B_stay / 2) ^ 2 ≤ (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2
  have hB_sq : (N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1 ≤ (B_stay / 2) ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1) :=
      Real.sqrt_nonneg _
    have h1 : Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1) ≤ B_stay / 2 := by
      rw [hB_def]; linarith
    calc
      (N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1
        = Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ (B_stay / 2) ^ 2 := pow_le_pow_left₀ hsqrt_nn h1 2
  have hnum_le : K_tot * max ((k : ℝ) ^ 2) 1 ≤ K_tot * (N_cut : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hmax_le hK_pos.le
  have hB_sub : (N_cut : ℝ) ^ 3 * K_tot ≤ ((B_stay / 2) ^ 2 - 1) * (η_fail / 4) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have hB_pos : 0 < B_stay := by rw [hB_def]; positivity
  have hden_pos : 0 < (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 :=
    sq_pos_of_pos (by linarith [mul_nonneg ha_nn (sq_nonneg (k : ℝ)), half_pos hB_pos])
  rw [div_le_div_iff₀ hden_pos hN_pos]
  calc
    K_tot * max ((k : ℝ) ^ 2) 1 * (N_cut : ℝ)
      ≤ K_tot * (N_cut : ℝ) ^ 2 * (N_cut : ℝ) :=
        mul_le_mul_of_nonneg_right hnum_le hN_pos.le
    _ = (N_cut : ℝ) ^ 3 * K_tot := by ring
    _ ≤ ((B_stay / 2) ^ 2 - 1) * (η_fail / 4) := hB_sub
    _ ≤ (B_stay / 2) ^ 2 * (η_fail / 4) := by nlinarith
    _ ≤ (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 * (η_fail / 4) :=
        mul_le_mul_of_nonneg_right hden_ge (by positivity)
    _ = (η_fail / 4) * (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 := by ring

private lemma stay_bound_tail_term_le {K_tot a_sl B_stay : ℝ} {N_cut k : ℕ}
    (hK_pos : 0 < K_tot) (ha_pos : 0 < a_sl) (hB_nn : 0 ≤ B_stay) (hN1_nat : 1 ≤ N_cut) :
    (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
        (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2) := by
  have hkN1 : (1 : ℝ) ≤ ((k + N_cut : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_left 1 k).trans (Nat.add_le_add_left hN1_nat k)
  have hkN_pos : (0 : ℝ) < ((k + N_cut : ℕ) : ℝ) := by linarith
  have hmax_eq : max (((k + N_cut : ℕ) : ℝ) ^ 2) 1 = ((k + N_cut : ℕ) : ℝ) ^ 2 :=
    max_eq_left (sq_ge_one_of_one_le hkN1)
  rw [hmax_eq]
  have hden_ge : (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2)) ^ 2 ≤
      (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
  have hden_pos : 0 < (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2)) ^ 2 :=
    sq_pos_of_pos (mul_pos ha_pos (sq_pos_of_pos hkN_pos))
  calc
    (K_tot * ((k + N_cut : ℕ) : ℝ) ^ 2) /
        (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2
      ≤ (K_tot * ((k + N_cut : ℕ) : ℝ) ^ 2) /
          (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2)) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hK_pos.le (sq_nonneg _)) hden_pos hden_ge
    _ = (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2) := by
        field_simp [ha_pos.ne', hkN_pos.ne']

/-- **Uniform infinite-horizon compensated jump stay bound**: for any positive linear growth rate
`slope > 0` and any error tolerance `η_fail > 0`, there exists a deterministic intercept
`B_stay > 0` (independent of the initial state `y`) such that for every `y ∈ nonnegOrthant3` with
`totalPop y ≤ M₀`, the compensated logarithmic Poisson integral stays within `slope * t + B_stay`
for all `t ≥ 0` except on an event of `P`-measure at most `ENNReal.ofReal η_fail`. -/
theorem exists_compPoissonInt_stay_bound {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {M₀ : ℝ} (hM₀ : p.θ / p.η ≤ M₀) (hbound : HasJumpPositivityBound ε M₀)
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)}
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {slope η_fail : ℝ} (hslope : 0 < slope) (hη : 0 < η_fail) :
    ∃ B_stay : ℝ, 0 < B_stay ∧
      ∀ y ∈ nonnegOrthant3, totalPop y ≤ M₀ →
        P {ω | IsSimpleJumpMeasure (Prm ω) ∧
          ¬ ∀ t ≥ (0 : ℝ),
            |compPoissonInt (fun μ' s ↦ sirJumpSol p ν ε μ' y s 0) (logJumpKernel ε) ν (Prm ω) t| ≤
              slope * t + B_stay} ≤ ENNReal.ofReal η_fail := by
  have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  have hM₀_nn : 0 ≤ M₀ := (div_nonneg hp.1 hp.2.2.1.le).trans hM₀
  let C := max |Real.log (1 - B * M₀)| |Real.log (1 + B * M₀)|
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  let lam := ν.real Set.univ
  have hlam_nn : 0 ≤ lam := ENNReal.toReal_nonneg
  let r_nn : ℝ≥0 := (ν Set.univ).toNNReal
  have hr_coe : (r_nn : ℝ) = lam := by
    dsimp only [r_nn, lam]
    rw [Measure.real_def]
    exact ENNReal.coe_toNNReal_eq_toReal _
  let K_tot : ℝ := C ^ 2 * lam + 36 * C ^ 2 * (lam ^ 2 + lam) + 1
  have hK_pos : 0 < K_tot := by positivity
  let a_sl : ℝ := slope / 2
  have ha_pos : 0 < a_sl := half_pos hslope
  have hsum_inv_sq : Summable (fun k : ℕ ↦ (K_tot / a_sl ^ 2) * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (K_tot / a_sl ^ 2) * (1 / ((k + N : ℕ) : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, (∑' k : ℕ, (K_tot / a_sl ^ 2) * (1 / ((k + N : ℕ) : ℝ) ^ 2)) =
        (∑' n : ℕ, (K_tot / a_sl ^ 2) * (1 / (n : ℝ) ^ 2)) -
          ∑ n ∈ Finset.range N, (K_tot / a_sl ^ 2) * (1 / (n : ℝ) ^ 2) := by
      intro N
      rw [← hsum_inv_sq.sum_add_tsum_nat_add N]
      ring
    simp_rw [h1]
    have hlim_sum := hsum_inv_sq.hasSum.tendsto_sum_nat
    have hsub_lim :=
      (tendsto_const_nhds (x := ∑' n : ℕ, (K_tot / a_sl ^ 2) * (1 / (n : ℝ) ^ 2))).sub hlim_sum
    simpa only [sub_self] using hsub_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htail_lim.eventually (Iio_mem_nhds (half_pos hη)))
  let N_cut := max N₀ 1
  have hN_tail : (∑' k : ℕ, (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2)) < η_fail / 2 :=
    hN₀ N_cut (le_max_left _ _)
  let B_stay : ℝ := 2 * Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (η_fail / 4) + 1) + 2
  have hB_stay_pos : 0 < B_stay := by positivity
  refine ⟨B_stay, hB_stay_pos, fun y hy hyM ↦ ?_⟩
  let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' y s 0
  have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM hM₀
  have hbound_y : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)) :=
    ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hMy_le hB_nn).trans_lt hBM, hε_bd⟩
  let N_cnt (k : ℕ) (ω : Ω) : ℕ :=
    ⌊(((Prm ω).map Prod.fst) (Ioc ((k ^ 2 : ℕ) : ℝ≥0) (((k + 1) ^ 2 : ℕ) : ℝ≥0))).toNNReal⌋₊
  let Bad1 (k : ℕ) : Set Ω := {ω | (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
    (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ)) ^ 2}
  let Bad2 (k : ℕ) : Set Ω := {ω | (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
    (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2}
  have hsub_union :
      {ω | IsSimpleJumpMeasure (Prm ω) ∧
        ¬ ∀ t ≥ (0 : ℝ),
          |compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t| ≤ slope * t + B_stay} ⊆
      (⋃ k : ℕ, Bad1 k) ∪ (⋃ k : ℕ, Bad2 k) := by
    rintro ω ⟨hω, hnot⟩
    push Not at hnot
    obtain ⟨t, ht0, hgt⟩ := hnot
    let k := ⌊Real.sqrt t⌋₊
    have hk_sq_le : ((k ^ 2 : ℕ) : ℝ) ≤ t := by
      have h1 : (k : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
      push_cast
      calc
        (k : ℝ) ^ 2 ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
        _ = t := Real.sq_sqrt ht0
    have ht_lt_succ : t < (((k + 1) ^ 2 : ℕ) : ℝ) := by
      have h1 : Real.sqrt t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      calc
        t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht0).symm
        _ < ((k : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg t) two_ne_zero
        _ = (((k + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    have hdiff := abs_compPoissonInt_sub_nat_le (ν := ν) hp hM₀ hε hB_nn hBM hε_bd hy hyM hω
      (Nat.pow_le_pow_left (Nat.le_succ k) 2) ⟨hk_sq_le, ht_lt_succ.le⟩
    dsimp only at hdiff
    have hgap : (((k + 1) ^ 2 : ℕ) : ℝ) - ((k ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
      push_cast; ring
    rw [hgap] at hdiff
    have habs_t : |compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t| ≤
        |compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ)| +
          (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) := by
      have htri := abs_add_le (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ))
        (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t -
          compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ))
      rw [add_sub_cancel] at htri
      dsimp only [N_cnt, C, lam]
      linarith
    have hthr_le : (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) + (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ≤
        slope * t + B_stay := by
      have hk_sq_le' : (k : ℝ) ^ 2 ≤ t := by exact_mod_cast hk_sq_le
      dsimp only [a_sl]
      nlinarith
    have hor : a_sl * ((k : ℝ) ^ 2) + B_stay / 2 ≤
          |compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ)| ∨
        a_sl * ((k : ℝ) ^ 2) + B_stay / 2 ≤
          C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1) := by
      by_contra! hboth
      linarith
    have hthr_nn : 0 ≤ a_sl * ((k : ℝ) ^ 2) + B_stay / 2 := by positivity
    rcases hor with h1 | h2
    · refine Or.inl (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      dsimp only [Bad1, Set.mem_ofPred_eq]
      calc
        (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
          ≤ |compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ)| ^ 2 :=
            pow_le_pow_left₀ hthr_nn h1 2
        _ = (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ)) ^ 2 := sq_abs _
    · refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
      dsimp only [Bad2, Set.mem_ofPred_eq]
      exact pow_le_pow_left₀ hthr_nn h2 2
  have hBad1_le (k : ℕ) :
      P (Bad1 k) ≤ ENNReal.ofReal ((((k : ℝ) ^ 2) * C ^ 2 * lam) /
        (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
    have hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ SProc μ s) :=
      fun s _ ↦ (continuous_apply 0).measurable.comp (measurable_sirJumpSol hp ν hε y s)
    have hY_causal : ∀ μ, IsSimpleJumpMeasure μ → ∀ T : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T,
        SProc (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s = SProc μ s :=
      fun μ hμ T s hs ↦ congrFun (sirJumpSol_restrict_Ioc p ν ε y hμ T hs) 0
    have hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |SProc μ s| ≤ M₀ := by
      intro μ hμ s hs
      have h := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy hbound_y hs
      change |sirJumpSol p ν ε μ y s 0| ≤ M₀
      rw [abs_of_nonneg (h.1 0)]
      exact ((coord_le_totalPop_of_mem_nonnegOrthant3 h.1 0).trans h.2).trans hMy_le
    have hY_left : ∀ μ, IsSimpleJumpMeasure μ → ∀ s > (0 : ℝ),
        ∃ l, Tendsto (SProc μ) (𝓝[<] s) (𝓝 l) := by
      intro μ hμ s hs
      obtain ⟨l, hl⟩ := hμ.tendsto_sirJumpSol_nhdsLT hp ν hy hbound_y hs
      exact ⟨l 0, (continuous_apply 0).continuousAt.tendsto.comp hl⟩
    have hY_ae_cont : ∀ μ, IsSimpleJumpMeasure μ →
        ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (SProc μ) s :=
      fun μ hμ ↦ (hμ.ae_continuousAt_sirJumpSol hp ν hy hbound_y).mono
        fun _ hs ↦ (continuous_apply 0).continuousAt.comp hs
    have hΦ_meas : ∀ z, Measurable (logJumpKernel ε z) :=
      fun z ↦ (measurable_const.add (hε.mul_const (max z 0))).log
    have hΦ_bd : ∀ z, |z| ≤ M₀ → ∀ u, |logJumpKernel ε z u| ≤ C := by
      intro z hz u
      have hz0 : 0 ≤ max z 0 := le_max_right z 0
      have hzM : max z 0 ≤ M₀ := max_le (abs_le.mp hz).2 hM₀_nn
      have hpos := one_add_eps_mul_pos' hB_nn hBM hε_bd hz0 hzM u
      have hεu := abs_le.mp (hε_bd u)
      have hmul_lo : -(B * M₀) ≤ ε u * max z 0 := by nlinarith
      have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * max z 0) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_hi : Real.log (1 + ε u * max z 0) ≤ Real.log (1 + B * M₀) :=
        Real.log_le_log hpos.1 hpos.2
      change |Real.log (1 + ε u * max z 0)| ≤ C
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (Real.log (1 - B * M₀))]
      · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
        linarith [le_abs_self (Real.log (1 + B * M₀))]
    have hΦ_cont : ∀ u, ContinuousOn (fun z ↦ logJumpKernel ε z u) (Icc (-M₀) M₀) :=
      fun u ↦ ((continuousOn_const.add
        (continuousOn_const.mul (continuous_id.max continuous_const).continuousOn)).log
        fun z hz ↦ (one_add_eps_mul_pos' hB_nn hBM hε_bd (le_max_right z 0)
          (max_le (abs_le.mp (abs_le.mpr hz)).2 hM₀_nn) u).1.ne')
    have hL2 := lintegral_compPoissonInt_sq_le hPrm hM₀_nn
      hY_meas hY_causal hY_bound hY_left hY_ae_cont hΦ_meas hΦ_bd hΦ_cont (k ^ 2)
    have hm_f : AEMeasurable
        (fun ω ↦ ENNReal.ofReal
          (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ) ^ 2)) P := by
      have hae_m := aemeasurable_compPoissonInt hPrm hM₀_nn
        hY_meas hY_causal hY_bound hY_left hY_ae_cont hΦ_meas hΦ_bd hΦ_cont (k ^ 2)
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hae_m.pow_const 2)
    let c_val := (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
    have hc_pos : 0 < c_val := by positivity
    have hset_eq : Bad1 k = {ω | ENNReal.ofReal c_val ≤
        ENNReal.ofReal
          (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ) ^ 2)} := by
      ext ω
      simp only [Bad1, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), c_val]
    rw [hset_eq]
    refine (meas_ge_le_lintegral_div hm_f (ENNReal.ofReal_pos.mpr hc_pos).ne'
      ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos hc_pos]
    have hL2' : ∫⁻ ω, ENNReal.ofReal
        (compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ) ^ 2) ∂P ≤
        ENNReal.ofReal ((((k : ℝ) ^ 2) * C ^ 2 * lam)) := by
      simpa only [Nat.cast_pow] using hL2
    exact ENNReal.div_le_div_right hL2' (ENNReal.ofReal c_val)
  have hBad2_le (k : ℕ) :
      P (Bad2 k) ≤ ENNReal.ofReal
        ((2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam)) /
          (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
    have hτ : IsPoissonRandomMeasure P (fun ω ↦ (Prm ω).map Prod.fst)
        ((r_nn : ℝ≥0∞) • nnvolume) := isPoissonRandomMeasure_timeProj hPrm
    let rk : ℝ≥0 := ((2 * k + 1 : ℕ) : ℝ≥0) * r_nn
    have hrk_coe : (rk : ℝ) = (2 * (k : ℝ) + 1) * lam := by
      dsimp only [rk]
      push_cast
      rw [hr_coe]
    have hlaw_k : HasLaw (N_cnt k) (poissonMeasure (rk : ℝ≥0)) P := by
      have h1 := hτ.hasLaw_nat_count_Ioc_smul_nnvolume
        ((k ^ 2 : ℕ) : ℝ≥0) (((k + 1) ^ 2 : ℕ) : ℝ≥0)
      have hnat : (k + 1) ^ 2 = (2 * k + 1) + k ^ 2 := by ring
      have hsub : (((k + 1) ^ 2 : ℕ) : ℝ≥0) - ((k ^ 2 : ℕ) : ℝ≥0) = ((2 * k + 1 : ℕ) : ℝ≥0) := by
        rw [hnat, Nat.cast_add, add_tsub_cancel_right]
      rw [hsub, mul_comm r_nn] at h1
      exact h1
    have hlaw_real : HasLaw (fun ω ↦ (N_cnt k ω : ℝ))
        ((poissonMeasure rk).map (Nat.cast : ℕ → ℝ)) P :=
      (hasLaw_map (P := poissonMeasure rk) Measurable.of_discrete.aemeasurable).comp hlaw_k
    have hmem_sq : Integrable (fun ω ↦ (N_cnt k ω : ℝ) ^ 2) P :=
      (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
        hlaw_real.aemeasurable).mp (hlaw_real.map_eq.symm ▸
          (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_id_map_cast_poissonMeasure rk 2))
    have hint_sq_N : ∫ ω, (N_cnt k ω : ℝ) ^ 2 ∂P =
        ((2 * (k : ℝ) + 1) * lam) ^ 2 + (2 * (k : ℝ) + 1) * lam := by
      have hmap_int : ∫ x, x ^ 2 ∂((poissonMeasure rk).map (Nat.cast : ℕ → ℝ)) =
          ∫ ω, (N_cnt k ω : ℝ) ^ 2 ∂P := by
        rw [← hlaw_real.map_eq]
        exact integral_map hlaw_real.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
      rw [← hmap_int, integral_sq_map_cast_poissonMeasure rk, hrk_coe]
    have hpt_le (ω : Ω) : (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 ≤
        2 * C ^ 2 * ((N_cnt k ω : ℝ) ^ 2 + ((2 * (k : ℝ) + 1) * lam) ^ 2) := by
      have h1 : (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 =
          C ^ 2 * ((N_cnt k ω : ℝ) + (2 * (k : ℝ) + 1) * lam) ^ 2 := by ring
      rw [h1]
      nlinarith [sq_nonneg ((N_cnt k ω : ℝ) - (2 * (k : ℝ) + 1) * lam), sq_nonneg C]
    have hint_maj : Integrable
        (fun ω ↦ 2 * C ^ 2 * ((N_cnt k ω : ℝ) ^ 2 + ((2 * (k : ℝ) + 1) * lam) ^ 2)) P :=
      (hmem_sq.add (integrable_const _)).const_mul _
    have hint_lhs :
        Integrable (fun ω ↦ (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2) P :=
      hint_maj.mono'
        (((hlaw_real.aemeasurable.const_mul C).add_const
          (C * lam * (2 * (k : ℝ) + 1))).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpt_le ω)
    have hint_le : ∫ ω, (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 ∂P ≤
        2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam) := by
      calc
        ∫ ω, (C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 ∂P
          ≤ ∫ ω, 2 * C ^ 2 * ((N_cnt k ω : ℝ) ^ 2 + ((2 * (k : ℝ) + 1) * lam) ^ 2) ∂P :=
            integral_mono hint_lhs hint_maj hpt_le
        _ = 2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam) := by
            rw [integral_const_mul, integral_add hmem_sq (integrable_const _),
              hint_sq_N, integral_const, probReal_univ, one_smul]
            ring
    have hL2_N : ∫⁻ ω, ENNReal.ofReal
        ((C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2) ∂P ≤
        ENNReal.ofReal
          (2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hint_le
    let c_val := (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
    have hc_pos : 0 < c_val := by positivity
    have hset_eq : Bad2 k = {ω | ENNReal.ofReal c_val ≤
        ENNReal.ofReal ((C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2)} := by
      ext ω
      simp only [Bad2, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), c_val]
    have hm_f2 : AEMeasurable (fun ω ↦ ENNReal.ofReal
        ((C * (N_cnt k ω : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2)) P :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hint_lhs.aemeasurable
    rw [hset_eq]
    refine (meas_ge_le_lintegral_div hm_f2 (ENNReal.ofReal_pos.mpr hc_pos).ne'
      ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos hc_pos]
    exact ENNReal.div_le_div_right hL2_N (ENNReal.ofReal c_val)
  have hsum_term (k : ℕ) :
      P (Bad1 k) + P (Bad2 k) ≤
        ENNReal.ofReal ((K_tot * max ((k : ℝ) ^ 2) 1) /
          (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
    refine (add_le_add (hBad1_le k) (hBad2_le k)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (stay_bound_sum_term_le hlam_nn rfl k)
  have hhead_le : (∑ k ∈ Finset.range N_cut,
      (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) < η_fail / 2 := by
    calc
      ∑ k ∈ Finset.range N_cut,
          (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
        ≤ ∑ _ ∈ Finset.range N_cut, (η_fail / 4) / (N_cut : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ stay_bound_head_term_le hK_pos ha_pos.le
              hB_stay_pos.le hη (le_max_right N₀ 1) (Finset.mem_range.mp hk) rfl
      _ = (N_cut : ℝ) * ((η_fail / 4) / (N_cut : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = η_fail / 4 := by
          have hN_ne : (N_cut : ℝ) ≠ 0 := by
            exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)).ne'
          field_simp [hN_ne]
      _ < η_fail / 2 := by linarith
  have htail_term (k : ℕ) :
      (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
          (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
        (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2) :=
    stay_bound_tail_term_le hK_pos ha_pos hB_stay_pos.le (le_max_right N₀ 1)
  have htail_le :
      (∑' k : ℕ, (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
        (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2) < η_fail / 2 := by
    have hsum_shifted :
        Summable (fun k : ℕ ↦ (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff N_cut).mpr hsum_inv_sq
    have hsum_lhs : Summable (fun k : ℕ ↦
        (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
          (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) htail_term hsum_shifted
    exact (hsum_lhs.tsum_le_tsum htail_term hsum_shifted).trans_lt hN_tail
  have htot_sum : Summable (fun k : ℕ ↦
      (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
    rw [← summable_nat_add_iff N_cut]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) htail_term
      ((summable_nat_add_iff N_cut).mpr hsum_inv_sq)
  calc
    P {ω | IsSimpleJumpMeasure (Prm ω) ∧
        ¬ ∀ t ≥ (0 : ℝ), |compPoissonInt SProc (logJumpKernel ε) ν (Prm ω) t| ≤ slope * t + B_stay}
      ≤ P ((⋃ k : ℕ, Bad1 k) ∪ (⋃ k : ℕ, Bad2 k)) := measure_mono hsub_union
    _ ≤ P (⋃ k : ℕ, Bad1 k) + P (⋃ k : ℕ, Bad2 k) := measure_union_le _ _
    _ ≤ (∑' k : ℕ, P (Bad1 k)) + ∑' k : ℕ, P (Bad2 k) :=
        add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
    _ = ∑' k : ℕ, (P (Bad1 k) + P (Bad2 k)) := tsum_add.symm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal
          ((K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) :=
        tsum_le_tsum hsum_term
    _ = ENNReal.ofReal (∑' k : ℕ,
          (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htot_sum).symm
    _ ≤ ENNReal.ofReal η_fail := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← htot_sum.sum_add_tsum_nat_add N_cut]
        linarith

end UniformStayBound

end Papers.arxiv_2112_14876
