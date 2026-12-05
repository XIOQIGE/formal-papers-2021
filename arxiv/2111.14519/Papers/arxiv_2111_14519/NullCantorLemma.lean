module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marta Kossaczká and Luděk Zajíček, "On the set of points
at which an increasing continuous singular function has a nonzero finite
derivative", arXiv:2111.14519 (2021-11-29), https://arxiv.org/abs/2111.14519.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Papers.arxiv_2111_14519.SingularDefs

import PaperLib.MeasureTheory.Measure.AtomlessTransport
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Baire.Perfect

/-!
# Singular Cantor Functions Vanishing Derivative-Wise on Prescribed Null $F_\sigma$ Sets

Constructs a Lebesgue-null dense $G_\delta$ subset of `ℝ` and proves that every nondegenerate
closed interval `[a₁, a₂]` and Lebesgue-null $F_\sigma$ subset `H ⊆ [a₁, a₂]` admit a
monotone continuous singular function `φ : ℝ → ℝ` equal to `a₁` on `(-∞, a₁]`, equal to `a₂` on
`[a₂, ∞)`, and having zero derivative within `[a₁, a₂]` at every point of `H`.

## Main declarations

* `exists_isGδ_mem_residual_volume_eq_zero`: existence of a Lebesgue-null dense $G_\delta$
  (residual) subset of `ℝ`.
* `exists_monotone_singularOn_Icc_of_isBoldfaceSigma0`: global monotone continuous singular
  extension on `[a₁, a₂]` fixing `(-∞, a₁]` at `a₁`, fixing `[a₂, ∞)` at `a₂`, and having
  derivative `0` within `[a₁, a₂]` on a prescribed Lebesgue-null $F_\sigma$ subset `H ⊆ [a₁, a₂]`.
* `exists_singularOn_Icc_endpoints_eq`: closed-interval formulation yielding a nondecreasing
  singular function on `[a₁, a₂]` fixing both endpoints with zero derivative on `H`.

## Source correspondence

Formalization of `main.tex` (`arXiv:2111.14519`, 2021-11-29):

* Section 2 (`\label{lemacant}`, lines 158–175): `exists_isGδ_mem_residual_volume_eq_zero`,
  `exists_monotone_singularOn_Icc_of_isBoldfaceSigma0`, and
  `exists_singularOn_Icc_endpoints_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_14519

open Filter MeasureTheory PaperLib ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal

/-- There exists a Lebesgue-null $G_\delta$ set belonging to `residual ℝ`. -/
theorem exists_isGδ_mem_residual_volume_eq_zero :
    ∃ N : Set ℝ, IsGδ N ∧ N ∈ residual ℝ ∧ MeasureTheory.volume N = 0 := by
  obtain ⟨q, hq⟩ := exists_dense_seq ℝ
  let U : ℕ → Set ℝ := fun n ↦ ⋃ k : ℕ, Metric.ball (q k) ((2 : ℝ)⁻¹ ^ (n + k + 2))
  let N : Set ℝ := ⋂ n : ℕ, U n
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hU_dense : ∀ n : ℕ, Dense (U n) := fun n ↦ by
    refine hq.mono ?_
    rintro _ ⟨k, rfl⟩
    refine mem_iUnion.mpr ⟨k, Metric.mem_ball_self (by positivity)⟩
  have hN_Gδ : IsGδ N := IsGδ.iInter_of_isOpen hU_open
  have hN_res : N ∈ residual ℝ :=
    countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hU_open n) (hU_dense n)
  have hN_vol_le : ∀ n : ℕ, MeasureTheory.volume N ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    have hsub : N ⊆ U n := iInter_subset U n
    have hU_le : MeasureTheory.volume (U n) ≤
        ∑' k : ℕ, MeasureTheory.volume (Metric.ball (q k) ((2 : ℝ)⁻¹ ^ (n + k + 2))) :=
      measure_iUnion_le _
    have hball : ∀ k : ℕ,
        MeasureTheory.volume (Metric.ball (q k) ((2 : ℝ)⁻¹ ^ (n + k + 2))) =
          (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
      rw [Real.volume_ball]
      have hpow : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + k + 2) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ k := by
        rw [pow_add, pow_add, pow_add, pow_one]
        ring
      rw [hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have hsum : (∑' k : ℕ, MeasureTheory.volume (Metric.ball (q k) ((2 : ℝ)⁻¹ ^ (n + k + 2)))) =
        (2⁻¹ : ℝ≥0∞) ^ n := by
      simp_rw [hball, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    exact (measure_mono hsub).trans (hU_le.trans_eq hsum)
  have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hN_null : MeasureTheory.volume N = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hN_vol_le) bot_le
  exact ⟨N, hN_Gδ, hN_res, hN_null⟩

private lemma compl_mem_residual_of_isBoldfaceSigma0_volume_eq_zero {H : Set ℝ}
    (hH_fs : Descriptive.IsBoldfaceSigma0 2 H) (hH_null : MeasureTheory.volume H = 0) :
    Hᶜ ∈ residual ℝ := by
  obtain ⟨F, hF_closed, rfl⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hH_fs
  rw [Set.compl_iUnion]
  refine countable_iInter_mem.mpr fun k ↦ ?_
  have hFk_null : MeasureTheory.volume (F k) = 0 :=
    measure_mono_null (subset_iUnion F k) hH_null
  have hFk_int : interior (F k) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    intro hne
    have hpos : 0 < MeasureTheory.volume (F k) :=
      Measure.measure_pos_of_nonempty_interior MeasureTheory.volume hne
    exact hpos.ne' hFk_null
  exact residual_of_dense_open (hF_closed k).isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp hFk_int)

/-- Given `a₁ < a₂` and a Lebesgue-null $F_\sigma$ subset `H ⊆ Set.Icc a₁ a₂`, there exists a
monotone continuous function `φ : ℝ → ℝ` that is singular on `Set.Icc a₁ a₂`, equals `a₁` on
`Set.Iic a₁`, equals `a₂` on `Set.Ici a₂`, maps `Set.Icc a₁ a₂` into `Set.Icc a₁ a₂`, and has
derivative `0` within `Set.Icc a₁ a₂` at every point of `H`. -/
theorem exists_monotone_singularOn_Icc_of_isBoldfaceSigma0 {a₁ a₂ : ℝ} (ha : a₁ < a₂)
    {H : Set ℝ} (hH_sub : H ⊆ Set.Icc a₁ a₂) (hH_fs : Descriptive.IsBoldfaceSigma0 2 H)
    (hH_null : MeasureTheory.volume H = 0) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ Continuous φ ∧ IsSingularOn φ (Set.Icc a₁ a₂) ∧
      (∀ x ≤ a₁, φ x = a₁) ∧ (∀ x ≥ a₂, φ x = a₂) ∧
      (∀ x ∈ Set.Icc a₁ a₂, φ x ∈ Set.Icc a₁ a₂) ∧
      (∀ x ∈ H, HasDerivWithinAt φ 0 (Set.Icc a₁ a₂) x) := by
  obtain ⟨N, hN_Gδ, hN_res, hN_null⟩ := exists_isGδ_mem_residual_volume_eq_zero
  have hHc_res : Hᶜ ∈ residual ℝ :=
    compl_mem_residual_of_isBoldfaceSigma0_volume_eq_zero hH_fs hH_null
  have hNH_res : N ∩ Hᶜ ∈ residual ℝ := Filter.inter_mem hN_res hHc_res
  let S : Set ℝ := Set.Ioo a₁ a₂ ∩ (N ∩ Hᶜ)
  have hS_nct : ¬ S.Countable := by
    intro hS_cnt
    have hS_meagre : IsMeagre S := hS_cnt.isMeagre
    have hres : (N ∩ Hᶜ) ∩ Sᶜ ∈ residual ℝ := Filter.inter_mem hNH_res hS_meagre
    have hdense : Dense ((N ∩ Hᶜ) ∩ Sᶜ) := dense_of_mem_residual hres
    have hne : (Set.Ioo a₁ a₂).Nonempty := ⟨(a₁ + a₂) / 2, by linarith, by linarith⟩
    obtain ⟨x, hx_Ioo, hx_NH, hx_nS⟩ := hdense.inter_open_nonempty (Set.Ioo a₁ a₂) isOpen_Ioo hne
    exact hx_nS ⟨hx_Ioo, hx_NH⟩
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter (hN_Gδ.measurableSet.inter hH_fs.measurableSet.compl)
  obtain ⟨e, he_sub, he_cont, he_inj⟩ :=
    hS_meas.analyticSet.exists_nat_bool_injection_of_not_countable hS_nct
  let C : Set ℝ := Set.range e
  have hC_compact : IsCompact C := isCompact_range he_cont
  have hC_closed : IsClosed C := hC_compact.isClosed
  have hC_ne : C.Nonempty := ⟨e (fun _ ↦ false), Set.mem_range_self _⟩
  have hC_Ioo : C ⊆ Set.Ioo a₁ a₂ := fun _ hx ↦ (he_sub hx).1
  have hC_null : MeasureTheory.volume C = 0 :=
    measure_mono_null (fun _ hx ↦ (he_sub hx).2.1) hN_null
  have hC_disj : Disjoint C H :=
    Set.subset_compl_iff_disjoint_right.mp fun _ hx ↦ (he_sub hx).2.2
  have ha_lt_inf : a₁ < sInf C := hC_Ioo (hC_closed.csInf_mem hC_ne hC_compact.bddBelow) |>.1
  have hsup_lt_b : sSup C < a₂ := hC_Ioo (hC_closed.csSup_mem hC_ne hC_compact.bddAbove) |>.2
  let ν : Measure ℝ := MeasureTheory.fairCoinMeasure.map e
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff he_cont.measurable.aemeasurable).mpr inferInstance
  have hν_null : NullSingletonClass ν :=
    Measure.nullSingletonClass_map_of_injective he_cont.measurable he_inj
  have hcdf_cont : Continuous (ProbabilityTheory.cdf ν) :=
    Measure.continuous_cdf_of_noAtoms ν
  let φ : ℝ → ℝ := fun x ↦ a₁ + (a₂ - a₁) * ProbabilityTheory.cdf ν x
  have hφ_mono : Monotone φ :=
    ((monotone_cdf ν).const_mul (sub_nonneg.mpr ha.le)).const_add a₁
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_const.mul hcdf_cont)
  have hφ_lt_inf : ∀ x < sInf C, φ x = a₁ := fun x hx ↦ by
    have hpre : e ⁻¹' Set.Iic x = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le (csInf_le hC_compact.bddBelow (Set.mem_range_self ω))
    have hcdf : ProbabilityTheory.cdf ν x = 0 := by
      rw [Measure.cdf_map MeasureTheory.fairCoinMeasure e he_cont.measurable.aemeasurable x,
        hpre, measureReal_empty]
    simp [φ, hcdf]
  have hφ_ge_sup : ∀ x ≥ sSup C, φ x = a₂ := fun x hx ↦ by
    have hpre : e ⁻¹' Set.Iic x = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (le_csSup hC_compact.bddAbove (Set.mem_range_self ω)).trans hx
    have hcdf : ProbabilityTheory.cdf ν x = 1 := by
      rw [Measure.cdf_map MeasureTheory.fairCoinMeasure e he_cont.measurable.aemeasurable x,
        hpre, probReal_univ]
    simp [φ, hcdf]
  have hφ_le : ∀ x ≤ a₁, φ x = a₁ := fun x hx ↦ hφ_lt_inf x (hx.trans_lt ha_lt_inf)
  have hφ_ge : ∀ x ≥ a₂, φ x = a₂ := fun x hx ↦ hφ_ge_sup x (hsup_lt_b.le.trans hx)
  have hφ_Icc : ∀ x ∈ Set.Icc a₁ a₂, φ x ∈ Set.Icc a₁ a₂ := fun x _ ↦ by
    have h0 : 0 ≤ ProbabilityTheory.cdf ν x := ProbabilityTheory.cdf_nonneg ν x
    have h1 : ProbabilityTheory.cdf ν x ≤ 1 := ProbabilityTheory.cdf_le_one ν x
    have hdiff : 0 ≤ a₂ - a₁ := sub_nonneg.mpr ha.le
    refine ⟨?_, ?_⟩
    · dsimp only [φ]
      nlinarith
    · dsimp only [φ]
      nlinarith
  have hφ_deriv_left : HasDerivWithinAt φ 0 (Set.Ici a₁) a₁ := by
    have hevt : φ =ᶠ[𝓝[Set.Ici a₁] a₁] fun _ ↦ a₁ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha_lt_inf)] with y hy
      exact hφ_lt_inf y hy
    exact (hasDerivWithinAt_const a₁ (Set.Ici a₁) a₁).congr_of_eventuallyEq hevt
      (hφ_le a₁ le_rfl)
  have hφ_deriv_right : HasDerivWithinAt φ 0 (Set.Iic a₂) a₂ := by
    have hevt : φ =ᶠ[𝓝[Set.Iic a₂] a₂] fun _ ↦ a₂ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsup_lt_b)] with y hy
      exact hφ_ge_sup y hy.le
    exact (hasDerivWithinAt_const a₂ (Set.Iic a₂) a₂).congr_of_eventuallyEq hevt
      (hφ_ge a₂ le_rfl)
  have hφ_deriv_Ioo : ∀ x ∈ Set.Ioo a₁ a₂, x ∉ C → HasDerivAt φ 0 x := fun x _ hxnC ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl x hxnC
    have hIoc_null : ∀ {u v : ℝ}, u ∈ Metric.ball x r → v ∈ Metric.ball x r → u ≤ v →
        ν (Set.Ioc u v) = 0 := fun {u v} hu hv _ ↦ by
      have hsub : Set.Ioc u v ⊆ Cᶜ := fun t ht ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu hv ⊢
        exact ⟨by linarith [hu.1, ht.1], by linarith [hv.2, ht.2]⟩
      have hpre : e ⁻¹' Set.Ioc u v = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact hsub hmem (Set.mem_range_self ω)
      rw [Measure.map_apply he_cont.measurable measurableSet_Ioc, hpre, measure_empty]
    have hconst : ∀ y ∈ Metric.ball x r, φ y = φ x := fun y hy ↦ by
      have hcdf_eq : ProbabilityTheory.cdf ν y = ProbabilityTheory.cdf ν x := by
        rcases le_total y x with hyx | hxy
        · have h0 := hIoc_null hy (Metric.mem_ball_self hr) hyx
          have hreal : ν.real (Set.Ioc y x) = 0 := by simp [Measure.real, h0]
          rw [Measure.measureReal_Ioc_eq_cdf_sub ν hyx] at hreal
          linarith
        · have h0 := hIoc_null (Metric.mem_ball_self hr) hy hxy
          have hreal : ν.real (Set.Ioc x y) = 0 := by simp [Measure.real, h0]
          rw [Measure.measureReal_Ioc_eq_cdf_sub ν hxy] at hreal
          linarith
      simp [φ, hcdf_eq]
    have hevt : φ =ᶠ[𝓝 x] fun _ ↦ φ x :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hconst
    exact (hasDerivAt_const x (φ x)).congr_of_eventuallyEq hevt
  have hφ_sing : IsSingularOn φ (Set.Icc a₁ a₂) := by
    refine (isSingularOn_Icc_iff_ae_hasDerivAt ha).mpr ⟨hφ_cont.continuousOn, ?_, ?_⟩
    · refine ⟨a₁, ⟨le_rfl, ha.le⟩, a₂, ⟨ha.le, le_rfl⟩, ?_⟩
      rw [hφ_le a₁ le_rfl, hφ_ge a₂ le_rfl]
      exact ha.ne
    · have hae_nC : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo a₁ a₂)), x ∉ C :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hC_null)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_nC] with x hxIoo hxnC
      exact hφ_deriv_Ioo x hxIoo hxnC
  have hφ_deriv_H : ∀ x ∈ H, HasDerivWithinAt φ 0 (Set.Icc a₁ a₂) x := fun x hxH ↦ by
    have hxIcc : x ∈ Set.Icc a₁ a₂ := hH_sub hxH
    have hxnC : x ∉ C := Set.disjoint_right.mp hC_disj hxH
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hx1
    · exact (hasDerivWithinAt_Icc_left_iff ha).mpr hφ_deriv_left
    · rcases eq_or_lt_of_le hxIcc.2 with rfl | hx2
      · exact (hasDerivWithinAt_Icc_right_iff ha).mpr hφ_deriv_right
      · exact (hasDerivWithinAt_Icc_iff_hasDerivAt ⟨hx1, hx2⟩).mpr
          (hφ_deriv_Ioo x ⟨hx1, hx2⟩ hxnC)
  exact ⟨φ, hφ_mono, hφ_cont, hφ_sing, hφ_le, hφ_ge, hφ_Icc, hφ_deriv_H⟩

/-- For any nondegenerate closed interval `Set.Icc a₁ a₂` and any Lebesgue-null $F_\sigma$ subset
`H ⊆ Set.Icc a₁ a₂`, there exists a function `φ : ℝ → ℝ` that is monotone and singular on
`Set.Icc a₁ a₂`, satisfies `φ a₁ = a₁` and `φ a₂ = a₂`, and has derivative `0` within
`Set.Icc a₁ a₂` at every point of `H`. -/
theorem exists_singularOn_Icc_endpoints_eq {a₁ a₂ : ℝ} (ha : a₁ < a₂)
    {H : Set ℝ} (hH_sub : H ⊆ Set.Icc a₁ a₂) (hH_fs : Descriptive.IsBoldfaceSigma0 2 H)
    (hH_null : MeasureTheory.volume H = 0) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ (Set.Icc a₁ a₂) ∧ IsSingularOn φ (Set.Icc a₁ a₂) ∧
      φ a₁ = a₁ ∧ φ a₂ = a₂ ∧ ∀ x ∈ H, HasDerivWithinAt φ 0 (Set.Icc a₁ a₂) x := by
  obtain ⟨φ, hmono, -, hsing, hle, hge, -, hderiv⟩ :=
    exists_monotone_singularOn_Icc_of_isBoldfaceSigma0 ha hH_sub hH_fs hH_null
  exact ⟨φ, hmono.monotoneOn _, hsing, hle a₁ le_rfl, hge a₂ le_rfl, hderiv⟩

end Papers.arxiv_2111_14519
