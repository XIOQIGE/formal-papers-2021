module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.Defs

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real Scalar Volterra Resolvents and Half-Line Convolution Calculus

General theory of the real integral scalar Volterra resolvent `scalarResolvent η ℓ` and causal
half-line convolution `halfLineConv` on $L^1_{\mathrm{loc}}([0, \infty))$ for `arXiv:2101.07323v1`,
proved under standard Lean axioms:

- Local integrability, existence, and almost-everywhere uniqueness of solutions to
  $r_\eta + \eta (r_\eta * \ell) = \ell$ on $[0, \infty)$.
- Hilbert spectral resolvent identity $r_{s_1} - r_{s_2} = -(s_1 - s_2)(r_{s_1} * r_{s_2})$ and
  its integrated primitive form $(1 * r_{s_1}) - (1 * r_{s_2}) = -(s_1 - s_2)(1 * (r_{s_1} *
  r_{s_2}))$.
- Almost-everywhere congruence, linearity, associativity, $L^1_{\mathrm{loc}}$ bounds, and
  continuity of causal half-line convolutions with a continuous factor.

## Main declarations

- `Papers.arxiv_2101_07323.locallyIntegrableOn_scalarResolvent`,
  `Papers.arxiv_2101_07323.ae_scalarResolvent_add_conv_eq`,
  `Papers.arxiv_2101_07323.ae_scalarResolvent_add_conv_comm_eq`,
  `Papers.arxiv_2101_07323.isScalarResolvent_scalarResolvent`,
  `Papers.arxiv_2101_07323.IsScalarResolvent.ae_eq_scalarResolvent`
- `Papers.arxiv_2101_07323.ae_scalarResolvent_sub_scalarResolvent`,
  `Papers.arxiv_2101_07323.halfLineConv_one_scalarResolvent_sub`
- `Papers.arxiv_2101_07323.halfLineConv_congr_ae_Ici`,
  `Papers.arxiv_2101_07323.locallyIntegrableOn_halfLineConv`,
  `Papers.arxiv_2101_07323.continuousOn_halfLineConv_of_continuousOn_left`,
  `Papers.arxiv_2101_07323.ae_halfLineConv_assoc_loc`,
  `Papers.arxiv_2101_07323.halfLineConv_one_assoc`,
  `Papers.arxiv_2101_07323.setIntegral_Icc_abs_halfLineConv_le_loc`,
  `Papers.arxiv_2101_07323.ae_halfLineConv_add_right_loc`,
  `Papers.arxiv_2101_07323.ae_halfLineConv_add_left_loc`,
  `Papers.arxiv_2101_07323.ae_halfLineConv_sub_right_loc`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 2 (``, ``, L179–191): scalar Volterra resolvent
  existence, uniqueness, Hilbert identity, and causal convolution properties.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

private lemma locallyIntegrableOn_Ici_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    LocallyIntegrableOn f (Ici (0 : ℝ)) volume ↔
      ∀ T ≥ (0 : ℝ), IntegrableOn f (Icc 0 T) volume := by
  refine ⟨fun hf T hT ↦ hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc,
    fun hf x hx ↦ ?_⟩
  refine ⟨Icc 0 (x + 1), ?_, hf (x + 1) (by linarith [mem_Ici.mp hx])⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (x + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma exists_measurable_ae_eq_Ici {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ici (0 : ℝ)) volume) :
    ∃ g : ℝ → E, Measurable g ∧ (∀ t < 0, g t = 0) ∧
      g =ᵐ[volume.restrict (Ici 0)] f := by
  have haesm : AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) :=
    hf.aestronglyMeasurable
  let g : ℝ → E := (Ici (0 : ℝ)).indicator (haesm.mk f)
  refine ⟨g, haesm.stronglyMeasurable_mk.measurable.indicator measurableSet_Ici,
    fun t ht ↦ indicator_of_notMem (not_le.mpr ht) _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici, haesm.ae_eq_mk] with t ht hmk
  simp [g, indicator_of_mem ht, hmk]

private lemma locallyIntegrableOn_const_mul {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) (c : ℝ) :
    LocallyIntegrableOn (fun x ↦ c * f x) (Ici 0) volume :=
  locallyIntegrableOn_Ici_iff.mpr fun T hT ↦ (locallyIntegrableOn_Ici_iff.mp hf T hT).const_mul c

private lemma eqOn_Ici_of_continuousOn_of_ae_eq {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Ici 0)) (hf₂ : ContinuousOn f₂ (Ici 0))
    (hae : f₁ =ᵐ[volume.restrict (Ici 0)] f₂) :
    EqOn f₁ f₂ (Ici 0) := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < |f₁ t₀ - f₂ t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcont : ContinuousWithinAt (fun t ↦ |f₁ t - f₂ t|) (Ici 0) t₀ :=
    continuous_abs.continuousAt.comp_continuousWithinAt ((hf₁ t₀ ht₀).sub (hf₂ t₀ ht₀))
  have hnhds : Ioi (|f₁ t₀ - f₂ t₀| / 2) ∈ 𝓝 ((fun t ↦ |f₁ t - f₂ t|) t₀) :=
    Ioi_mem_nhds (half_lt_self hpos)
  rcases Metric.mem_nhdsWithin_iff.mp (hcont hnhds) with ⟨δ, hδ, hball⟩
  have hsub : Ioc t₀ (t₀ + δ / 2) ⊆ {t : ℝ | t ∈ Ici 0 ∧ f₁ t ≠ f₂ t} := by
    intro t ht
    have ht_mem : t ∈ Metric.ball t₀ δ ∩ Ici 0 := by
      refine ⟨?_, le_trans ht₀ ht.1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    have hgt : |f₁ t₀ - f₂ t₀| / 2 < |f₁ t - f₂ t| := hball ht_mem
    exact ⟨ht_mem.2, sub_ne_zero.mp (abs_pos.mp (lt_trans (half_pos hpos) hgt))⟩
  have hnull : volume {t : ℝ | t ∈ Ici 0 ∧ f₁ t ≠ f₂ t} = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ici] at hae
    exact measure_mono_null (fun t ht ↦ show t ∈ {a | f₁ a ≠ f₂ a} ∩ Ici 0 from ⟨ht.2, ht.1⟩) hae
  have hvol : volume (Ioc t₀ (t₀ + δ / 2)) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-! ### 1. Causal Half-Line Convolution Calculus -/

/-- Almost-everywhere congruence on $[0, \infty)$ for `halfLineConv`. -/
theorem halfLineConv_congr_ae_Ici {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ici 0)] f₂) (hg : g₁ =ᵐ[volume.restrict (Ici 0)] g₂) (t : ℝ) :
    halfLineConv f₁ g₁ t = halfLineConv f₂ g₂ t := by
  have h1 : halfLineConv f₁ g₁ t = halfLineConv f₂ g₁ t := by
    rw [halfLineConv_apply, halfLineConv_apply]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hf).mono fun s hs ↦ by
        dsimp only; rw [hs]
  rw [h1, halfLineConv_comm f₂ g₁ t, halfLineConv_comm f₂ g₂ t]
  rw [halfLineConv_apply, halfLineConv_apply]
  exact integral_congr_ae <|
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hg).mono fun s hs ↦ by
      dsimp only; rw [hs]

private lemma integrableOn_halfLineConv_Icc_loc {u v : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ici 0) volume) (hv : LocallyIntegrableOn v (Ici 0) volume)
    {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (halfLineConv u v) (Icc 0 T) volume := by
  rcases exists_measurable_ae_eq_Ici hu with ⟨u_m, hu_m, _, hu_ae⟩
  rcases exists_measurable_ae_eq_Ici hv with ⟨v_m, hv_m, _, hv_ae⟩
  have hui : IntegrableOn ((Icc 0 T).indicator u_m) (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hu T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_ae.symm))).integrableOn
  have hvi : IntegrableOn ((Icc 0 T).indicator v_m) (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hv T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_ae.symm))).integrableOn
  refine ((integrableOn_halfLineConv_Ici_of_signed (hu_m.indicator measurableSet_Icc)
    (hv_m.indicator measurableSet_Icc) hui hvi).mono_set Icc_subset_Ici_self).congr_fun
    (fun t ht ↦ ?_) measurableSet_Icc
  rw [halfLineConv_indicator_Icc ht.2, halfLineConv_congr_ae_Ici hu_ae hv_ae]

/-- Local integrability of `halfLineConv u v` on $[0, \infty)$ for
$u, v \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem locallyIntegrableOn_halfLineConv {u v : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ici 0) volume) (hv : LocallyIntegrableOn v (Ici 0) volume) :
    LocallyIntegrableOn (halfLineConv u v) (Ici 0) volume :=
  locallyIntegrableOn_Ici_iff.mpr fun _ hT ↦ integrableOn_halfLineConv_Icc_loc hu hv hT

private lemma ae_integrableOn_Icc_mul_sub_of_measurable_loc {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : ∀ T ≥ (0 : ℝ), IntegrableOn u (Icc 0 T))
    (hvi : ∀ T ≥ (0 : ℝ), IntegrableOn v (Icc 0 T)) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)), IntegrableOn (fun s ↦ u s * v (t - s)) (Icc 0 t) := by
  have hcov : (⋃ N : ℕ, Icc (0 : ℝ) N) = Ici 0 :=
    Subset.antisymm (iUnion_subset fun _ ↦ Icc_subset_Ici_self) fun x hx ↦
      mem_iUnion.mpr ⟨⌈x⌉₊, hx, Nat.le_ceil x⟩
  rw [← hcov, ae_restrict_iUnion_iff]; intro N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
      (ae_integrableOn_Icc_mul_sub_of_signed (hu.indicator measurableSet_Icc)
        (hv.indicator measurableSet_Icc)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hui N hN)).integrableOn)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hvi N hN)).integrableOn))]
    with t ht hint
  refine hint.congr_fun (fun u₀ hu₀ ↦ ?_) measurableSet_Icc
  have huN : u₀ ∈ Icc 0 (N : ℝ) := ⟨hu₀.1, hu₀.2.trans ht.2⟩
  have htuN : t - u₀ ∈ Icc 0 (N : ℝ) := ⟨sub_nonneg.mpr hu₀.2, (sub_le_self t hu₀.1).trans ht.2⟩
  simp [indicator_of_mem huN, indicator_of_mem htuN]

/-- Continuity of `halfLineConv f g` on $[0, \infty)$ when $f$ is continuous on $[0, \infty)$ and
$g \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem continuousOn_halfLineConv_of_continuousOn_left {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : LocallyIntegrableOn g (Ici 0) volume) :
    ContinuousOn (halfLineConv f g) (Ici 0) := by
  have hT_cont : ∀ T ≥ (0 : ℝ), ContinuousOn (halfLineConv g f) (Icc 0 T) := by
    intro T hT
    have hgi : IntegrableOn g (Icc 0 T) := locallyIntegrableOn_Ici_iff.mp hg T hT
    rcases isCompact_Icc.exists_bound_of_continuousOn (hf.mono Icc_subset_Ici_self) with ⟨M, hM⟩
    have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, hT⟩)
    intro t ht
    rw [ContinuousWithinAt]
    have heq : ∀ t' ∈ Icc 0 T,
        halfLineConv g f t' =
          ∫ s in Icc 0 T, (Icc 0 t').indicator (fun s ↦ g s * f (t' - s)) s := fun t' ht' ↦ by
      rw [halfLineConv_apply, setIntegral_indicator measurableSet_Icc,
        inter_eq_self_of_subset_right (Icc_subset_Icc_right ht'.2)]
    rw [heq t ht]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun t' s ↦ (Icc 0 t').indicator (fun s ↦ g s * f (t' - s)) s)
      (fun s ↦ |g s| * M) ?_ ?_ (hgi.norm.mul_const M) ?_).congr' ?_
    · refine eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_
      have hfm : AEStronglyMeasurable (fun s ↦ f (t' - s)) (volume.restrict (Icc 0 t')) :=
        ((hf.mono Icc_subset_Ici_self).comp (continuousOn_const.sub continuousOn_id)
          (s := Icc 0 t')
          fun s hs ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self t' hs.1).trans ht'.2⟩).aestronglyMeasurable
          measurableSet_Icc
      have hgm : AEStronglyMeasurable g (volume.restrict (Icc 0 t')) :=
        (hgi.mono_set (Icc_subset_Icc_right ht'.2)).aestronglyMeasurable
      exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr <| by
        rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht'.2)]
        exact hgm.mul hfm
    · refine eventually_nhdsWithin_of_forall fun t' ht' ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      by_cases hs : s ∈ Icc 0 t'
      · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsub_mem : t' - s ∈ Icc 0 T :=
          ⟨sub_nonneg.mpr hs.2, (sub_le_self t' hs.1).trans ht'.2⟩
        simpa [Real.norm_eq_abs] using hM (t' - s) hsub_mem
      · rw [indicator_of_notMem hs, norm_zero]
        exact mul_nonneg (abs_nonneg _) hM0
    · have hne : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), s ≠ t := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono_null (fun x hx ↦ not_ne_iff.mp hx.1) (Real.volume_singleton (a := t))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hst
      rcases lt_or_gt_of_ne hst with hlt | hgt
      · have hev : ∀ᶠ t' in 𝓝[Icc 0 T] t, s ∈ Icc 0 t' := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t' ht'
          exact ⟨hs.1, le_of_lt ht'⟩
        have hcont_sub : Tendsto (fun t' ↦ t' - s) (𝓝[Icc 0 T] t) (𝓝[Ici 0] (t - s)) :=
          tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const s,
            hev.mono fun t' ht' ↦ sub_nonneg.mpr ht'.2⟩
        have hst_mem : s ∈ Icc 0 t := ⟨hs.1, hlt.le⟩
        rw [indicator_of_mem hst_mem]
        exact (((hf (t - s) (sub_nonneg.mpr hlt.le)).tendsto.comp hcont_sub).const_mul (g s)).congr'
          (hev.mono fun t' ht' ↦ (indicator_of_mem ht' _).symm)
      · have hev : ∀ᶠ t' in 𝓝[Icc 0 T] t, s ∉ Icc 0 t' := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t' ht' hmem
          exact not_lt_of_ge hmem.2 ht'
        have hnot : s ∉ Icc 0 t := fun hmem ↦ not_lt_of_ge hmem.2 hgt
        rw [indicator_of_notMem hnot]
        exact tendsto_const_nhds.congr' (hev.mono fun t' ht' ↦ (indicator_of_notMem ht' _).symm)
    · filter_upwards [self_mem_nhdsWithin] with t' ht'
      exact (heq t' ht').symm
  intro t (ht : 0 ≤ t)
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact ((hT_cont (t + 1) (by linarith) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem).congr
    (fun y _ ↦ halfLineConv_comm f g y) (halfLineConv_comm f g t)

/-- Almost-everywhere associativity $(u * v) * w = u * (v * w)$ on $[0, \infty)$ for
$u, v, w \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem ae_halfLineConv_assoc_loc {u v w : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ici 0) volume)
    (hv : LocallyIntegrableOn v (Ici 0) volume)
    (hw : LocallyIntegrableOn w (Ici 0) volume) :
    halfLineConv (halfLineConv u v) w =ᵐ[volume.restrict (Ici 0)]
      halfLineConv u (halfLineConv v w) := by
  rcases exists_measurable_ae_eq_Ici hu with ⟨u_m, hu_m, _, hu_ae⟩
  rcases exists_measurable_ae_eq_Ici hv with ⟨v_m, hv_m, _, hv_ae⟩
  rcases exists_measurable_ae_eq_Ici hw with ⟨w_m, hw_m, _, hw_ae⟩
  have hui : ∀ T ≥ (0 : ℝ), IntegrableOn u_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hu T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_ae.symm)
  have hvi : ∀ T ≥ (0 : ℝ), IntegrableOn v_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hv T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_ae.symm)
  have hwi : ∀ T ≥ (0 : ℝ), IntegrableOn w_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hw T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hw_ae.symm)
  filter_upwards [ae_halfLineConv_assoc hu_m hv_m hw_m hui hvi hwi] with t ht
  have h1 : halfLineConv (halfLineConv u_m v_m) w_m t = halfLineConv (halfLineConv u v) w t :=
    halfLineConv_congr_ae_Ici
      (Eventually.of_forall (halfLineConv_congr_ae_Ici hu_ae hv_ae)) hw_ae t
  have h2 : halfLineConv u_m (halfLineConv v_m w_m) t = halfLineConv u (halfLineConv v w) t :=
    halfLineConv_congr_ae_Ici hu_ae
      (Eventually.of_forall (halfLineConv_congr_ae_Ici hv_ae hw_ae)) t
  rwa [h1, h2] at ht

/-- Pointwise associativity $(1 * (v * w))(t) = ((1 * v) * w)(t)$ for locally integrable kernels
$v, w$ on $[0, \infty)$. -/
theorem halfLineConv_one_assoc {v w : ℝ → ℝ}
    (hv : LocallyIntegrableOn v (Ici 0) volume)
    (hw : LocallyIntegrableOn w (Ici 0) volume) (t : ℝ) :
    halfLineConv 1 (halfLineConv v w) t = halfLineConv (halfLineConv 1 v) w t := by
  by_cases ht : t < 0
  · rw [halfLineConv_eq_zero_of_nonpos ht.le, halfLineConv_eq_zero_of_nonpos ht.le]
  · exact eqOn_Ici_of_continuousOn_of_ae_eq
      (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
        (locallyIntegrableOn_halfLineConv hv hw))
      (continuousOn_halfLineConv_of_continuousOn_left
        (continuousOn_halfLineConv_of_continuousOn_left continuousOn_const hv) hw)
      (ae_halfLineConv_assoc_loc (locallyIntegrableOn_Ici_iff.mpr fun _ _ ↦
        integrableOn_const (hs := measure_Icc_lt_top.ne)) hv hw).symm
      (not_lt.mp ht)

/-- Young-type $L^1(0, T)$ convolution bound $\int_0^T |u * v| \le (\int_0^T |u|)(\int_0^T |v|)$
for $u, v \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem setIntegral_Icc_abs_halfLineConv_le_loc {u v : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ici 0) volume)
    (hv : LocallyIntegrableOn v (Ici 0) volume) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Icc 0 T, |halfLineConv u v t| ≤
      (∫ s in Icc 0 T, |u s|) * ∫ s in Icc 0 T, |v s| := by
  rcases exists_measurable_ae_eq_Ici hu with ⟨u_m, hu_m, _, hu_ae⟩
  rcases exists_measurable_ae_eq_Ici hv with ⟨v_m, hv_m, _, hv_ae⟩
  let uT := (Icc 0 T).indicator u_m
  let vT := (Icc 0 T).indicator v_m
  have huTi : IntegrableOn uT (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hu T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_ae.symm))).integrableOn
  have hvTi : IntegrableOn vT (Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      ((locallyIntegrableOn_Ici_iff.mp hv T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_ae.symm))).integrableOn
  have h1 : ∫ t in Icc 0 T, |halfLineConv u v t| ≤ ∫ t in Ici 0, |halfLineConv uT vT t| := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun t ↦ |halfLineConv uT vT t|) fun t ht ↦ by
      dsimp only [uT, vT]
      rw [halfLineConv_indicator_Icc ht.2, halfLineConv_congr_ae_Ici hu_ae hv_ae]]
    exact setIntegral_mono_set
      ((integrableOn_halfLineConv_Ici_of_signed (hu_m.indicator measurableSet_Icc)
        (hv_m.indicator measurableSet_Icc) huTi hvTi).norm)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ ht ↦ Icc_subset_Ici_self ht)
  have h2 := setIntegral_Ici_abs_halfLineConv_le (hu_m.indicator measurableSet_Icc)
    (hv_m.indicator measurableSet_Icc) huTi hvTi
  have hu_eq : ∫ s in Ici 0, |uT s| = ∫ s in Icc 0 T, |u s| := by
    have heq : (fun s ↦ |uT s|) = (Icc 0 T).indicator fun s ↦ |u_m s| :=
      funext fun s ↦ by by_cases hs : s ∈ Icc 0 T <;> simp [uT, hs]
    rw [heq, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right Icc_subset_Ici_self]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_ae).mono fun s hs ↦ by
        dsimp only; rw [hs]
  have hv_eq : ∫ s in Ici 0, |vT s| = ∫ s in Icc 0 T, |v s| := by
    have heq : (fun s ↦ |vT s|) = (Icc 0 T).indicator fun s ↦ |v_m s| :=
      funext fun s ↦ by by_cases hs : s ∈ Icc 0 T <;> simp [vT, hs]
    rw [heq, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right Icc_subset_Ici_self]
    exact integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv_ae).mono fun s hs ↦ by
        dsimp only; rw [hs]
  exact h1.trans (by rwa [hu_eq, hv_eq] at h2)

/-- Almost-everywhere right additivity of `halfLineConv` on $[0, \infty)$ for
$L^1_{\mathrm{loc}}$ kernels. -/
theorem ae_halfLineConv_add_right_loc {u v₁ v₂ : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ici 0) volume)
    (hv₁ : LocallyIntegrableOn v₁ (Ici 0) volume)
    (hv₂ : LocallyIntegrableOn v₂ (Ici 0) volume) :
    halfLineConv u (v₁ + v₂) =ᵐ[volume.restrict (Ici 0)]
      halfLineConv u v₁ + halfLineConv u v₂ := by
  rcases exists_measurable_ae_eq_Ici hu with ⟨u_m, hu_m, _, hu_ae⟩
  rcases exists_measurable_ae_eq_Ici hv₁ with ⟨v₁_m, hv₁_m, _, hv₁_ae⟩
  rcases exists_measurable_ae_eq_Ici hv₂ with ⟨v₂_m, hv₂_m, _, hv₂_ae⟩
  have hui : ∀ T ≥ (0 : ℝ), IntegrableOn u_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hu T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_ae.symm)
  have hv₁i : ∀ T ≥ (0 : ℝ), IntegrableOn v₁_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hv₁ T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv₁_ae.symm)
  have hv₂i : ∀ T ≥ (0 : ℝ), IntegrableOn v₂_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hv₂ T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hv₂_ae.symm)
  filter_upwards [ae_integrableOn_Icc_mul_sub_of_measurable_loc hu_m hv₁_m hui hv₁i,
    ae_integrableOn_Icc_mul_sub_of_measurable_loc hu_m hv₂_m hui hv₂i] with t hi₁ hi₂
  simp only [Pi.add_apply]
  rw [← halfLineConv_congr_ae_Ici hu_ae (hv₁_ae.add hv₂_ae) t,
    halfLineConv_add_right hi₁ hi₂,
    halfLineConv_congr_ae_Ici hu_ae hv₁_ae t, halfLineConv_congr_ae_Ici hu_ae hv₂_ae t]

/-- Almost-everywhere left additivity of `halfLineConv` on $[0, \infty)$ for
$L^1_{\mathrm{loc}}$ kernels. -/
theorem ae_halfLineConv_add_left_loc {u₁ u₂ v : ℝ → ℝ}
    (hu₁ : LocallyIntegrableOn u₁ (Ici 0) volume)
    (hu₂ : LocallyIntegrableOn u₂ (Ici 0) volume)
    (hv : LocallyIntegrableOn v (Ici 0) volume) :
    halfLineConv (u₁ + u₂) v =ᵐ[volume.restrict (Ici 0)]
      halfLineConv u₁ v + halfLineConv u₂ v := by
  filter_upwards [ae_halfLineConv_add_right_loc hv hu₁ hu₂] with t ht
  simp only [Pi.add_apply] at ht ⊢
  rw [halfLineConv_comm _ v t, ht, halfLineConv_comm v u₁ t, halfLineConv_comm v u₂ t]

/-- Almost-everywhere right linearity under subtraction for `halfLineConv` on $[0, \infty)$. -/
theorem ae_halfLineConv_sub_right_loc {u v₁ v₂ : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ici 0) volume)
    (hv₁ : LocallyIntegrableOn v₁ (Ici 0) volume)
    (hv₂ : LocallyIntegrableOn v₂ (Ici 0) volume) :
    halfLineConv u (v₁ - v₂) =ᵐ[volume.restrict (Ici 0)]
      halfLineConv u v₁ - halfLineConv u v₂ := by
  have heq : v₁ - v₂ = v₁ + fun s ↦ (-1 : ℝ) * v₂ s := funext fun x ↦ by simp [sub_eq_add_neg]
  rw [heq]
  filter_upwards [ae_halfLineConv_add_right_loc hu hv₁ (locallyIntegrableOn_const_mul hv₂ (-1))]
    with t ht
  simp only [Pi.add_apply, Pi.sub_apply] at ht ⊢
  rw [ht, halfLineConv_mul_const]; ring

/-! ### 2. Real Scalar Volterra Resolvent Theory -/

private lemma halfLineConvIter_congr_ae_succ {f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict (Ici 0)] f₂) :
    ∀ (n : ℕ) (t : ℝ), halfLineConvIter f₁ (n + 1) t = halfLineConvIter f₂ (n + 1) t
  | 0, t => by
      simp only [halfLineConvIter_succ]
      have h0 : halfLineConvIter f₁ 0 =ᵐ[volume.restrict (Ici 0)] halfLineConvIter f₂ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ici, hf] with s hs hfs
        simp [halfLineConvIter_zero, indicator_of_mem hs, hfs]
      exact halfLineConv_congr_ae_Ici h0 hf t
  | n + 1, t => by
      simp only [halfLineConvIter_succ]
      exact halfLineConv_congr_ae_Ici
        (Eventually.of_forall (halfLineConvIter_congr_ae_succ hf n)) hf t

private lemma halfLineConvIter_const_mul (c : ℝ) (f : ℝ → ℝ) :
    ∀ (n : ℕ) (t : ℝ),
      halfLineConvIter (fun s ↦ c * f s) n t = c ^ (n + 1) * halfLineConvIter f n t
  | 0, t => by
      by_cases ht : 0 ≤ t
      · have hm : t ∈ Ici (0 : ℝ) := ht
        simp [halfLineConvIter_zero, indicator_of_mem hm]
      · have hm : t ∉ Ici (0 : ℝ) := ht
        simp [halfLineConvIter_zero, indicator_of_notMem hm]
  | n + 1, t => by
      rw [halfLineConvIter_succ, halfLineConvIter_succ,
        halfLineConv_congr (fun s _ ↦ halfLineConvIter_const_mul c f n s) (fun _ _ ↦ rfl),
        halfLineConv_const_mul, halfLineConv_mul_const]
      ring

private lemma halfLineDeconv_const_mul (η : ℝ) (ℓ : ℝ → ℝ) (t : ℝ) :
    halfLineDeconv (fun s ↦ η * ℓ s) t = η * scalarResolvent η ℓ t := by
  rw [halfLineDeconv_apply, scalarResolvent_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [halfLineConvIter_const_mul]
  have hpow : (-1 : ℝ) ^ n * η ^ (n + 1) = η * (-η) ^ n := by
    rw [pow_succ', ← mul_assoc, mul_comm ((-1 : ℝ) ^ n) η, mul_assoc, ← mul_pow]; ring
  linear_combination hpow * halfLineConvIter ℓ n t

private lemma scalarResolvent_congr_ae_Ici (η : ℝ) {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h : ℓ₁ =ᵐ[volume.restrict (Ici 0)] ℓ₂) :
    scalarResolvent η ℓ₁ =ᵐ[volume.restrict (Ici 0)] scalarResolvent η ℓ₂ := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, h] with t ht hℓt
  rw [scalarResolvent_apply, scalarResolvent_apply]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp [halfLineConvIter_zero, indicator_of_mem ht, hℓt]
  | succ m => rw [halfLineConvIter_congr_ae_succ h m t]

/-- For every $\eta \in \mathbb{R}$ and $\ell \in L^1_{\mathrm{loc}}([0, \infty))$, the canonical
Neumann-series scalar resolvent `scalarResolvent η ℓ` lies in $L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem locallyIntegrableOn_scalarResolvent (η : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) :
    LocallyIntegrableOn (scalarResolvent η ℓ) (Ici 0) volume := by
  rcases exists_measurable_ae_eq_Ici hℓ with ⟨ℓ_m, hℓ_m, _, hae⟩
  let g : ℝ → ℝ := fun s ↦ η * ℓ_m s
  have hg_m : Measurable g := measurable_const.mul hℓ_m
  have hloc_m : ∀ T ≥ (0 : ℝ), IntegrableOn g (Icc 0 T) := fun T hT ↦
    ((locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hae.symm)).const_mul η
  rw [locallyIntegrableOn_Ici_iff]
  intro T hT
  by_cases hη : η = 0
  · subst hη
    exact (locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun
      (fun t ht ↦ (scalarResolvent_zero_eta ℓ ht.1).symm) measurableSet_Icc
  · have hdeconv : IntegrableOn (fun t ↦ η⁻¹ * halfLineDeconv g t) (Icc 0 T) :=
      (integrableOn_halfLineDeconv_Icc hg_m hloc_m hT).const_mul η⁻¹
    have heq_m : ∀ t, η⁻¹ * halfLineDeconv g t = scalarResolvent η ℓ_m t := fun t ↦ by
      dsimp only [g]
      rw [halfLineDeconv_const_mul, inv_mul_cancel_left₀ hη]
    exact (hdeconv.congr_fun (fun t _ ↦ heq_m t) measurableSet_Icc).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self
        (scalarResolvent_congr_ae_Ici η hae))

/-- Almost-everywhere Volterra resolvent equation $r_\eta + \eta (r_\eta * \ell) = \ell$ on
$[0, \infty)$ for any $\eta \in \mathbb{R}$ and $\ell \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem ae_scalarResolvent_add_conv_eq (η : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      scalarResolvent η ℓ t + η * halfLineConv (scalarResolvent η ℓ) ℓ t = ℓ t := by
  by_cases hη : η = 0
  · subst hη
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [scalarResolvent_zero_eta ℓ ht, zero_mul, add_zero]
  · rcases exists_measurable_ae_eq_Ici hℓ with ⟨ℓ_m, hℓ_m, _, hae⟩
    let g : ℝ → ℝ := fun s ↦ η * ℓ_m s
    have hg_m : Measurable g := measurable_const.mul hℓ_m
    have hloc_m : ∀ T ≥ (0 : ℝ), IntegrableOn g (Icc 0 T) := fun T hT ↦
      ((locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun_ae
        (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hae.symm)).const_mul η
    have hrae := scalarResolvent_congr_ae_Ici η hae
    filter_upwards [hae, hrae, ae_halfLineDeconv_add_conv_eq hg_m hloc_m] with t hℓt hrt hdec
    have hconv : halfLineConv (halfLineDeconv g) g t =
        η * (η * halfLineConv (scalarResolvent η ℓ) ℓ t) := by
      dsimp only [g]
      rw [halfLineConv_congr (fun s _ ↦ halfLineDeconv_const_mul η ℓ_m s) (fun _ _ ↦ rfl),
        halfLineConv_const_mul, halfLineConv_mul_const,
        halfLineConv_congr_ae_Ici hrae hae]
    have hdec' : η * scalarResolvent η ℓ t +
        η * (η * halfLineConv (scalarResolvent η ℓ) ℓ t) = η * ℓ t := by
      have h1 : halfLineDeconv g t = η * scalarResolvent η ℓ t := by
        dsimp only [g]; rw [halfLineDeconv_const_mul, hrt]
      have h2 : g t = η * ℓ t := by dsimp only [g]; rw [hℓt]
      rwa [h1, hconv, h2] at hdec
    exact mul_left_cancel₀ hη (by linear_combination hdec')

/-- Commuted almost-everywhere Volterra resolvent equation $r_\eta + \eta (\ell * r_\eta) = \ell$
on $[0, \infty)$. -/
theorem ae_scalarResolvent_add_conv_comm_eq (η : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      scalarResolvent η ℓ t + η * halfLineConv ℓ (scalarResolvent η ℓ) t = ℓ t := by
  filter_upwards [ae_scalarResolvent_add_conv_eq η hℓ] with t ht
  rwa [halfLineConv_comm]

/-- For every $\eta \in \mathbb{R}$ and $\ell \in L^1_{\mathrm{loc}}([0, \infty))$,
`scalarResolvent η ℓ` satisfies `IsScalarResolvent η ℓ (scalarResolvent η ℓ)`. -/
theorem isScalarResolvent_scalarResolvent (η : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) :
    IsScalarResolvent η ℓ (scalarResolvent η ℓ) :=
  isScalarResolvent_iff.mpr ⟨locallyIntegrableOn_scalarResolvent η hℓ,
    ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self (ae_scalarResolvent_add_conv_eq η hℓ)⟩

/-- Almost-everywhere uniqueness of the scalar Volterra resolvent on $[0, \infty)$: any solution of
`IsScalarResolvent η ℓ r` coincides almost everywhere on $[0, \infty)$ with `scalarResolvent η ℓ`.
-/
theorem IsScalarResolvent.ae_eq_scalarResolvent {η : ℝ} {ℓ r : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) (hr : IsScalarResolvent η ℓ r) :
    r =ᵐ[volume.restrict (Ici 0)] scalarResolvent η ℓ := by
  rcases isScalarResolvent_iff.mp hr with ⟨hr_loc, hr_eq⟩
  have hae_Ici : ∀ᵐ t ∂(volume.restrict (Ici 0)), r t + η * halfLineConv r ℓ t = ℓ t := by
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  rcases exists_measurable_ae_eq_Ici hℓ with ⟨ℓ_m, hℓ_m, _, hℓ_ae⟩
  rcases exists_measurable_ae_eq_Ici hr_loc with ⟨r_m, hr_m, _, hr_ae⟩
  rcases exists_measurable_ae_eq_Ici (locallyIntegrableOn_scalarResolvent η hℓ) with
    ⟨s_m, hs_m, _, hs_ae⟩
  let f : ℝ → ℝ := fun t ↦ η * ℓ_m t
  have hf_m : Measurable f := measurable_const.mul hℓ_m
  have hfi : ∀ T ≥ (0 : ℝ), IntegrableOn f (Icc 0 T) := fun T hT ↦
    ((locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm)).const_mul η
  have hri : ∀ T ≥ (0 : ℝ), IntegrableOn r_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hr_loc T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr_ae.symm)
  have hsi : ∀ T ≥ (0 : ℝ), IntegrableOn s_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_scalarResolvent η hℓ) T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hs_ae.symm)
  have heq_r : ∀ᵐ t ∂(volume.restrict (Ici 0)), r_m t + halfLineConv f r_m t = ℓ_m t := by
    filter_upwards [hr_ae, hℓ_ae, hae_Ici] with t hrt hℓt heq
    rw [hrt, hℓt]
    dsimp only [f]
    rw [halfLineConv_const_mul, halfLineConv_comm ℓ_m r_m t, halfLineConv_congr_ae_Ici hr_ae hℓ_ae]
    exact heq
  have heq_s : ∀ᵐ t ∂(volume.restrict (Ici 0)), s_m t + halfLineConv f s_m t = ℓ_m t := by
    filter_upwards [hs_ae, hℓ_ae, ae_scalarResolvent_add_conv_eq η hℓ] with t hst hℓt heq
    rw [hst, hℓt]
    dsimp only [f]
    rw [halfLineConv_const_mul, halfLineConv_comm ℓ_m s_m t, halfLineConv_congr_ae_Ici hs_ae hℓ_ae]
    exact heq
  filter_upwards [hr_ae, hs_ae,
    ae_eq_sub_halfLineConv_halfLineDeconv hf_m hfi hr_m hri heq_r,
    ae_eq_sub_halfLineConv_halfLineDeconv hf_m hfi hs_m hsi heq_s] with t hrt hst h1 h2
  rw [← hrt, ← hst, h1, h2]

/-- Hilbert resolvent identity in the spectral parameter for `scalarResolvent`:
$r_{s_1} - r_{s_2} = -(s_1 - s_2)\,(r_{s_1} * r_{s_2})$ almost everywhere on $[0, \infty)$. -/
theorem ae_scalarResolvent_sub_scalarResolvent (s₁ s₂ : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      scalarResolvent s₁ ℓ t - scalarResolvent s₂ ℓ t =
        -(s₁ - s₂) * halfLineConv (scalarResolvent s₁ ℓ) (scalarResolvent s₂ ℓ) t := by
  rcases exists_measurable_ae_eq_Ici hℓ with ⟨ℓ_m, hℓ_m, _, hℓ_ae⟩
  have hℓi : ∀ T ≥ (0 : ℝ), IntegrableOn ℓ_m (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hℓ T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hℓ_ae.symm)
  have hr₁_loc := locallyIntegrableOn_scalarResolvent s₁ hℓ
  have hr₂_loc := locallyIntegrableOn_scalarResolvent s₂ hℓ
  rcases exists_measurable_ae_eq_Ici hr₁_loc with ⟨r₁, hr₁_m, _, hr₁_ae⟩
  rcases exists_measurable_ae_eq_Ici hr₂_loc with ⟨r₂, hr₂_m, _, hr₂_ae⟩
  have hr₁i : ∀ T ≥ (0 : ℝ), IntegrableOn r₁ (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hr₁_loc T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr₁_ae.symm)
  have hr₂i : ∀ T ≥ (0 : ℝ), IntegrableOn r₂ (Icc 0 T) := fun T hT ↦
    (locallyIntegrableOn_Ici_iff.mp hr₂_loc T hT).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr₂_ae.symm)
  have hci : ∀ T ≥ (0 : ℝ), IntegrableOn (halfLineConv r₁ r₂) (Icc 0 T) := fun T hT ↦
    (integrableOn_halfLineConv_Icc_loc hr₁_loc hr₂_loc hT).congr_fun
      (fun u _ ↦ (halfLineConv_congr_ae_Ici hr₁_ae hr₂_ae u).symm) measurableSet_Icc
  let cand : ℝ → ℝ := fun t ↦ scalarResolvent s₂ ℓ t -
    (s₁ - s₂) * halfLineConv (scalarResolvent s₁ ℓ) (scalarResolvent s₂ ℓ) t
  have hcand_loc : LocallyIntegrableOn cand (Ici 0) volume :=
    hr₂_loc.sub (locallyIntegrableOn_Ici_iff.mpr fun T hT ↦
      (integrableOn_halfLineConv_Icc_loc hr₁_loc hr₂_loc hT).const_mul (s₁ - s₂))
  have hcand_res : IsScalarResolvent s₁ ℓ cand := by
    refine isScalarResolvent_iff.mpr ⟨hcand_loc, ae_restrict_of_ae_restrict_of_subset
      Ioi_subset_Ici_self ?_⟩
    have heq₁ := ae_scalarResolvent_add_conv_eq s₁ hℓ
    filter_upwards [ae_scalarResolvent_add_conv_eq s₂ hℓ,
      ae_halfLineConv_assoc hr₂_m hr₁_m hℓ_m hr₂i hr₁i hℓi,
      ae_integrableOn_Icc_mul_sub_of_measurable_loc hr₂_m hℓ_m hr₂i hℓi,
      ae_integrableOn_Icc_mul_sub_of_measurable_loc (measurable_halfLineConv hr₁_m hr₂_m) hℓ_m
        hci hℓi,
      ae_integrableOn_Icc_mul_sub_of_measurable_loc hℓ_m hr₂_m hℓi hr₂i,
      ae_integrableOn_Icc_mul_sub_of_measurable_loc hr₁_m hr₂_m hr₁i hr₂i]
      with t ht₂ hassoc hi_r₂ℓ hi_cℓ hi_ℓr₂ hi_r₁r₂
    have hr₂ℓ_eq : halfLineConv r₂ ℓ_m t = halfLineConv (scalarResolvent s₂ ℓ) ℓ t :=
      halfLineConv_congr_ae_Ici hr₂_ae hℓ_ae t
    have hr₁r₂_eq : halfLineConv r₁ r₂ t =
        halfLineConv (scalarResolvent s₁ ℓ) (scalarResolvent s₂ ℓ) t :=
      halfLineConv_congr_ae_Ici hr₁_ae hr₂_ae t
    have hcand_m : halfLineConv cand ℓ t =
        halfLineConv (scalarResolvent s₂ ℓ) ℓ t -
          (s₁ - s₂) * halfLineConv (halfLineConv r₁ r₂) ℓ_m t := by
      have hcm : cand =ᵐ[volume.restrict (Ici 0)]
          (r₂ - (s₁ - s₂) • halfLineConv r₁ r₂) := by
        filter_upwards [hr₂_ae] with u hu
        simp only [cand, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hu, halfLineConv_congr_ae_Ici hr₁_ae hr₂_ae u]
      have hi_smul : IntegrableOn (fun s ↦ ((s₁ - s₂) • halfLineConv r₁ r₂) s * ℓ_m (t - s))
          (Icc 0 t) :=
        IntegrableOn.congr_fun (hi_cℓ.const_mul (s₁ - s₂))
          (fun s _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring) measurableSet_Icc
      rw [halfLineConv_congr_ae_Ici hcm hℓ_ae.symm t,
        halfLineConv_sub_left hi_r₂ℓ hi_smul, halfLineConv_const_mul_left, hr₂ℓ_eq]
    have hs₁_term : s₁ * halfLineConv (halfLineConv r₁ r₂) ℓ_m t =
        halfLineConv (scalarResolvent s₂ ℓ) ℓ t -
          halfLineConv (scalarResolvent s₁ ℓ) (scalarResolvent s₂ ℓ) t := by
      rw [halfLineConv_congr (fun u _ ↦ halfLineConv_comm r₁ r₂ u) (fun _ _ ↦ rfl),
        hassoc, ← halfLineConv_mul_const, halfLineConv_comm r₂ _ t]
      have hsub_ae : (fun u ↦ s₁ * halfLineConv r₁ ℓ_m u) =ᵐ[volume.restrict (Ici 0)]
          (ℓ_m - r₁) := by
        filter_upwards [hr₁_ae, hℓ_ae, heq₁] with u hru hℓu hu₁
        simp only [Pi.sub_apply]
        rw [hru, hℓu, halfLineConv_congr_ae_Ici hr₁_ae hℓ_ae u]; linarith
      rw [halfLineConv_congr_ae_Ici hsub_ae (Eventually.of_forall fun _ ↦ rfl) t,
        halfLineConv_sub_left hi_ℓr₂ hi_r₁r₂, halfLineConv_comm ℓ_m r₂ t, hr₂ℓ_eq, hr₁r₂_eq]
    dsimp only [cand]
    rw [hcand_m]
    linear_combination ht₂ - (s₁ - s₂) * hs₁_term
  filter_upwards [hcand_res.ae_eq_scalarResolvent hℓ] with t ht
  dsimp only [cand] at ht
  linarith

/-- Everywhere primitive Hilbert resolvent identity on $\mathbb{R}$:
$(1 * r_{s_1})(t) - (1 * r_{s_2})(t) = -(s_1 - s_2)\,(1 * (r_{s_1} * r_{s_2}))(t)$. -/
theorem halfLineConv_one_scalarResolvent_sub (s₁ s₂ : ℝ) {ℓ : ℝ → ℝ}
    (hℓ : LocallyIntegrableOn ℓ (Ici 0) volume) (t : ℝ) :
    halfLineConv 1 (scalarResolvent s₁ ℓ) t - halfLineConv 1 (scalarResolvent s₂ ℓ) t =
      -(s₁ - s₂) *
        halfLineConv 1 (halfLineConv (scalarResolvent s₁ ℓ) (scalarResolvent s₂ ℓ)) t := by
  by_cases ht : t ≤ 0
  · rw [halfLineConv_eq_zero_of_nonpos ht, halfLineConv_eq_zero_of_nonpos ht,
      halfLineConv_eq_zero_of_nonpos ht]
    ring
  · have ht' : 0 < t := not_le.mp ht
    have hr₁ : IntegrableOn (fun y ↦ scalarResolvent s₁ ℓ y * (1 : ℝ → ℝ) (t - y)) (Icc 0 t) := by
      simpa only [Pi.one_apply, mul_one] using
        locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_scalarResolvent s₁ hℓ) t ht'.le
    have hr₂ : IntegrableOn (fun y ↦ scalarResolvent s₂ ℓ y * (1 : ℝ → ℝ) (t - y)) (Icc 0 t) := by
      simpa only [Pi.one_apply, mul_one] using
        locallyIntegrableOn_Ici_iff.mp (locallyIntegrableOn_scalarResolvent s₂ hℓ) t ht'.le
    have hae : scalarResolvent s₁ ℓ - scalarResolvent s₂ ℓ =ᵐ[volume.restrict (Ici 0)]
        fun u ↦ -(s₁ - s₂) * halfLineConv (scalarResolvent s₁ ℓ) (scalarResolvent s₂ ℓ) u :=
      ae_scalarResolvent_sub_scalarResolvent s₁ s₂ hℓ
    rw [halfLineConv_comm 1 (scalarResolvent s₁ ℓ) t,
      halfLineConv_comm 1 (scalarResolvent s₂ ℓ) t,
      ← halfLineConv_sub_left hr₁ hr₂,
      halfLineConv_comm _ 1 t,
      halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hae t,
      halfLineConv_mul_const]

end Papers.arxiv_2101_07323
