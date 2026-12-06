module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2112_00349.MetricApproximation
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Metric Approximation Property for $L^\infty(I)$

This module proves that $L^\infty(I)$ (`Lp ℝ ⊤ α.measure`) possesses the metric approximation
property on $I = [0, \alpha)$ ($\alpha = 1$ or $\alpha = \infty$) under standard Lean axioms, by
quantizing each finite compact-net family on a common finite measurable partition and taking
conditional-expectation finite-rank projections.

## Main declarations

* `hasMetricApproximationProperty_lp_top`: `Lp ℝ ⊤ α.measure` has the metric approximation
  property.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2112_00349

section LInfinityHelpers

private theorem lpTop_ae_abs_le_norm (α : IntervalEndpoint) (f : Lp ℝ ⊤ α.measure) :
    ∀ᵐ t ∂α.measure, |(f : α.Elem → ℝ) t| ≤ ‖f‖ := by
  have h1 := eNorm_ae_le_eLpNormEssSup (f : α.Elem → ℝ) α.measure
  have hlt : eLpNorm (f : α.Elem → ℝ) ⊤ α.measure ≠ ⊤ := Lp.eLpNorm_ne_top f
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hlt
  filter_upwards [h1] with t ht
  have ht' : ENNReal.ofReal |(f : α.Elem → ℝ) t| ≤ eLpNormEssSup (f : α.Elem → ℝ) α.measure := by
    simpa [Real.eNorm_eq_ofReal_abs] using ht
  have htr := ENNReal.toReal_mono hlt ht'
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← eLpNorm_exponent_top (Lp.aestronglyMeasurable f),
    ← Lp.norm_def] at htr

private theorem lpTop_norm_le_of_ae_abs_le {α : IntervalEndpoint} {C : ℝ} (hC : 0 ≤ C)
    {f : Lp ℝ ⊤ α.measure} (h : ∀ᵐ t ∂α.measure, |(f : α.Elem → ℝ) t| ≤ C) :
    ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  have hle : eLpNormEssSup (f : α.Elem → ℝ) α.measure ≤ ENNReal.ofReal C := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with t ht
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC)

private noncomputable def lpTopIndicator (α : IntervalEndpoint) (A : Set α.Elem)
    (hAm : MeasurableSet A) : Lp ℝ ⊤ α.measure :=
  (memLp_top_of_bound (aestronglyMeasurable_const.indicator hAm) 1
    (Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ A
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht])).toLp (A.indicator fun _ : α.Elem ↦ (1 : ℝ))

private theorem lpTopIndicator_coeFn (α : IntervalEndpoint) (A : Set α.Elem)
    (hAm : MeasurableSet A) :
    (lpTopIndicator α A hAm : α.Elem → ℝ) =ᵐ[α.measure] A.indicator fun _ : α.Elem ↦ (1 : ℝ) := by
  dsimp [lpTopIndicator]
  exact MemLp.coeFn_toLp _

end LInfinityHelpers

section LInfinityMAP

/-- $L^\infty(I)$ (`Lp ℝ ⊤ α.measure`) has the metric approximation property on
$I = [0, \alpha)$. -/
theorem hasMetricApproximationProperty_lp_top (α : IntervalEndpoint) :
    TauCeti.HasMetricApproximationProperty ℝ (Lp ℝ ⊤ α.measure) := by
  rw [TauCeti.hasMetricApproximationProperty_iff, TauCeti.hasBoundedApproximationPropertyWith_iff]
  intro K hK ε hε
  rcases eq_empty_or_nonempty K with rfl | _
  · exact ⟨0, by simp, by simp, fun _ h ↦ False.elim h⟩
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨tK, hcov⟩ := hK.elim_finite_subcover
    (fun y : K ↦ Metric.ball (y : Lp ℝ ⊤ α.measure) δ)
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩
  let N : ℕ := tK.card
  let fn : Fin N → Lp ℝ ⊤ α.measure := fun i ↦ ((tK.equivFin.symm i : K) : Lp ℝ ⊤ α.measure)
  have hnet : ∀ x ∈ K, ∃ i : Fin N, ‖x - fn i‖ < δ := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    refine ⟨tK.equivFin ⟨y, hy⟩, ?_⟩
    simpa [fn, dist_eq_norm] using hxy
  let M : ℝ := (∑ i : Fin N, ‖fn i‖) + 1
  have hsum_nn : 0 ≤ ∑ i : Fin N, ‖fn i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hM : 0 < M := by dsimp [M]; linarith
  let step : ℝ := δ / 2
  have hstep : 0 < step := by positivity
  let K₀ : ℤ := Int.ceil (M / step)
  have hK₀_nonneg : 0 ≤ K₀ := Int.ceil_nonneg (by positivity)
  let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-K₀) K₀
  let rep : Fin N → α.Elem → ℝ := fun i ↦
    (Lp.aestronglyMeasurable (fn i)).mk (fn i : α.Elem → ℝ)
  have hrep_m (i : Fin N) : Measurable (rep i) :=
    (Lp.aestronglyMeasurable (fn i)).stronglyMeasurable_mk.measurable
  have hrep_ae (i : Fin N) : (fn i : α.Elem → ℝ) =ᵐ[α.measure] rep i :=
    (Lp.aestronglyMeasurable (fn i)).ae_eq_mk
  let good : Set α.Elem := {t | ∀ i : Fin N, |rep i t| ≤ M}
  have hgood_m : MeasurableSet good := by
    rw [show good = ⋂ i : Fin N, {t | |rep i t| ≤ M} by ext t; simp [good]]
    exact MeasurableSet.iInter fun i ↦ (continuous_abs.measurable.comp (hrep_m i)) measurableSet_Iic
  have hgood_ae : ∀ᵐ t ∂α.measure, t ∈ good := by
    change ∀ᵐ t ∂α.measure, ∀ i : Fin N, |rep i t| ≤ M
    rw [eventually_all]; intro i
    filter_upwards [lpTop_ae_abs_le_norm α (fn i), hrep_ae i] with t ht hrt
    rw [← hrt]
    exact ht.trans (le_trans (Finset.single_le_sum (fun j _ ↦ norm_nonneg (fn j))
      (Finset.mem_univ i)) (by linarith))
  let q : α.Elem → Fin N → ℤ := fun t i ↦
    if t ∈ good then ⌊rep i t / step⌋ else 0
  have hq_m : Measurable q := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact Measurable.ite hgood_m
      (Int.measurable_floor.comp ((hrep_m i).div_const step)) measurable_const
  have hq_mem (t : α.Elem) : q t ∈ box := by
    rw [Fintype.mem_piFinset]; intro i
    by_cases ht : t ∈ good
    · simp only [q, ht, ↓reduceIte, Finset.mem_Icc]
      have hbd : |rep i t| ≤ M := ht i
      have hdiv : -(M / step) ≤ rep i t / step ∧ rep i t / step ≤ M / step := by
        rw [abs_le] at hbd
        exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right hbd.1 hstep.le,
          div_le_div_of_nonneg_right hbd.2 hstep.le⟩
      have hK_le : M / step ≤ (K₀ : ℝ) := Int.le_ceil _
      refine ⟨?_, ?_⟩
      · exact Int.le_floor.mpr (by push_cast; linarith)
      · have h1 : (⌊rep i t / step⌋ : ℝ) ≤ rep i t / step := Int.floor_le _
        have h2 : (⌊rep i t / step⌋ : ℝ) ≤ (K₀ : ℝ) := h1.trans (hdiv.2.trans hK_le)
        exact_mod_cast h2
    · simp [q, ht, Finset.mem_Icc, hK₀_nonneg]
  let A : (Fin N → ℤ) → Set α.Elem := fun v ↦ q ⁻¹' {v}
  have hAm (v : Fin N → ℤ) : MeasurableSet (A v) := hq_m (MeasurableSet.singleton v)
  have hAdisj : Pairwise (Disjoint on A) := fun u v huv ↦
    Set.disjoint_left.mpr fun t htu htv ↦ huv (Eq.trans htu.symm htv)
  let Spos : Finset (Fin N → ℤ) := box.filter fun v ↦ 0 < α.measure (A v)
  have hex_B (v : Fin N → ℤ) (hv : v ∈ Spos) :
      ∃ B : Set α.Elem, MeasurableSet B ∧ B ⊆ A v ∧ 0 < α.measure B ∧ α.measure B < ⊤ := by
    have hv_pos : 0 < α.measure (A v) := (Finset.mem_filter.mp hv).2
    let Sn (n : ℕ) : Set α.Elem := Subtype.val ⁻¹' Set.Iio ((n : ℝ) + 1)
    have hSn_m (n : ℕ) : MeasurableSet (Sn n) := measurable_subtype_coe measurableSet_Iio
    have hSn_fin (n : ℕ) : α.measure (Sn n) < ⊤ := α.measure_preimage_Iio_lt_top ((n : ℝ) + 1)
    have hcovA : A v ⊆ ⋃ n : ℕ, A v ∩ Sn n := fun t ht ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) - 1)
      exact mem_iUnion.mpr ⟨n, ht, by change (t : ℝ) < (n : ℝ) + 1; linarith⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < α.measure (A v ∩ Sn n) := by
      by_contra! h0
      have hzero : α.measure (A v) = 0 :=
        measure_mono_null hcovA (measure_iUnion_null_iff.mpr fun n ↦ le_antisymm (h0 n) zero_le)
      exact hv_pos.ne' hzero
    exact ⟨A v ∩ Sn n, (hAm v).inter (hSn_m n), inter_subset_left, hn,
      (measure_mono inter_subset_right).trans_lt (hSn_fin n)⟩
  choose B hBm hBsub hBpos hBfin using hex_B
  let φ (v : Fin N → ℤ) (hv : v ∈ Spos) : StrongDual ℝ (Lp ℝ ⊤ α.measure) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          (α.measure.real (B v hv))⁻¹ * ∫ t in B v hv, (f : α.Elem → ℝ) t ∂α.measure
        map_add' := fun f g ↦ by
          have hintf : IntegrableOn (f : α.Elem → ℝ) (B v hv) α.measure :=
            IntegrableOn.of_bound (hBfin v hv) (Lp.aestronglyMeasurable f).restrict ‖f‖
              (ae_restrict_of_ae ((lpTop_ae_abs_le_norm α f).mono fun t ht ↦ ht))
          have hintg : IntegrableOn (g : α.Elem → ℝ) (B v hv) α.measure :=
            IntegrableOn.of_bound (hBfin v hv) (Lp.aestronglyMeasurable g).restrict ‖g‖
              (ae_restrict_of_ae ((lpTop_ae_abs_le_norm α g).mono fun t ht ↦ ht))
          have hae : (fun t ↦ ((f + g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t) =ᵐ[
              α.measure.restrict (B v hv)]
              fun t ↦ (f : α.Elem → ℝ) t + (g : α.Elem → ℝ) t :=
            (ae_restrict_of_ae (Lp.coeFn_add f g)).mono fun _ ht ↦ ht
          rw [integral_congr_ae hae, integral_add hintf hintg, mul_add]
        map_smul' := fun c f ↦ by
          have hae : (fun t ↦ ((c • f : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t) =ᵐ[
              α.measure.restrict (B v hv)]
              fun t ↦ c * (f : α.Elem → ℝ) t :=
            (ae_restrict_of_ae (Lp.coeFn_smul c f)).mono fun _ ht ↦ ht
          rw [RingHom.id_apply, integral_congr_ae hae, integral_const_mul, smul_eq_mul]; ring }
      1 fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr MeasureTheory.measureReal_nonneg)]
        have hpos_real : 0 < α.measure.real (B v hv) :=
          ENNReal.toReal_pos (hBpos v hv).ne' (hBfin v hv).ne
        have hint : ∫ t in B v hv, ‖(f : α.Elem → ℝ) t‖ ∂α.measure ≤
            ∫ _ in B v hv, ‖f‖ ∂α.measure := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_const (hBfin v hv).ne) ?_
          exact ae_restrict_of_ae ((lpTop_ae_abs_le_norm α f).mono fun t ht ↦ ht)
        calc (α.measure.real (B v hv))⁻¹ * |∫ t in B v hv, (f : α.Elem → ℝ) t ∂α.measure|
            ≤ (α.measure.real (B v hv))⁻¹ * ∫ t in B v hv, ‖(f : α.Elem → ℝ) t‖ ∂α.measure :=
              mul_le_mul_of_nonneg_left
                (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _)
                (inv_nonneg.mpr MeasureTheory.measureReal_nonneg)
          _ ≤ (α.measure.real (B v hv))⁻¹ * ∫ _ in B v hv, ‖f‖ ∂α.measure :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr MeasureTheory.measureReal_nonneg)
          _ = ‖f‖ := by
              rw [setIntegral_const, smul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hpos_real.ne', one_mul]
  let T : Lp ℝ ⊤ α.measure →L[ℝ] Lp ℝ ⊤ α.measure :=
    ∑ v ∈ Spos.attach, (φ v.1 v.2).smulRight (lpTopIndicator α (A v.1) (hAm v.1))
  have hT_fin : T.toLinearMap.HasFiniteRange := by
    let V : Submodule ℝ (Lp ℝ ⊤ α.measure) := Submodule.span ℝ
      (Set.range fun v : Spos ↦ lpTopIndicator α (A v.1) (hAm v.1))
    have : Module.Finite ℝ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
    have hle : LinearMap.range T.toLinearMap ≤ LinearMap.range V.subtype := by
      rw [Submodule.range_subtype]; rintro _ ⟨f, rfl⟩
      dsimp [T]; simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem V fun v _ ↦
        Submodule.smul_mem V _ (Submodule.subset_span ⟨v, rfl⟩)
    change (LinearMap.range T.toLinearMap).FG
    have hmap := (IsNoetherian.noetherian
      ((LinearMap.range T.toLinearMap).comap V.subtype)).map V.subtype
    rwa [Submodule.map_comap_eq_self hle] at hmap
  have hT_ae (f : Lp ℝ ⊤ α.measure) :
      (T f : α.Elem → ℝ) =ᵐ[α.measure]
        fun t ↦ ∑ v ∈ Spos.attach, (φ v.1 v.2 f) *
          (A v.1).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t := by
    have hsum : (T f : α.Elem → ℝ) =ᵐ[α.measure]
        fun t ↦ ∑ v ∈ Spos.attach, ((φ v.1 v.2 f • lpTopIndicator α (A v.1) (hAm v.1) :
          Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
      dsimp [T]; simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      clear hT_fin
      induction Spos.attach using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure)] with t ht
        rw [ht, Pi.zero_apply, Finset.sum_empty]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (E := ℝ) (p := ⊤) (μ := α.measure) _ _, ih] with t hadd hih
        rw [hadd, Pi.add_apply, Finset.sum_insert ha, hih]
    have hterm : ∀ v : Spos,
        ((φ v.1 v.2 f • lpTopIndicator α (A v.1) (hAm v.1) : Lp ℝ ⊤ α.measure) :
          α.Elem → ℝ) =ᵐ[α.measure]
          fun t ↦ φ v.1 v.2 f * (A v.1).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t := by
      intro v
      filter_upwards [Lp.coeFn_smul (φ v.1 v.2 f) (lpTopIndicator α (A v.1) (hAm v.1)),
        lpTopIndicator_coeFn α (A v.1) (hAm v.1)] with t hsm hind
      simp [hsm, hind, smul_eq_mul]
    filter_upwards [hsum, ae_all_iff.mpr hterm] with t ht1 ht2
    rw [ht1]; exact Finset.sum_congr rfl fun v _ ↦ ht2 v
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    refine lpTop_norm_le_of_ae_abs_le (norm_nonneg f) ?_
    filter_upwards [hT_ae f] with t ht
    rw [ht]
    by_cases hex : ∃ v ∈ Spos.attach, t ∈ A v.1
    · obtain ⟨v₀, hv₀, htv₀⟩ := hex
      rw [Finset.sum_eq_single v₀
        (fun w _ hwne ↦ by
          have hnot : t ∉ A w.1 := fun htw ↦
            hwne (Subtype.ext (by_contra fun hne ↦ Set.disjoint_left.mp (hAdisj hne) htw htv₀))
          simp [Set.indicator_of_notMem hnot])
        (fun hmem ↦ (hmem hv₀).elim), Set.indicator_of_mem htv₀, mul_one]
      exact ((φ v₀.1 v₀.2).le_opNorm f).trans <|
        mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _)
    · push Not at hex
      rw [Finset.sum_eq_zero fun v hv ↦ by simp [Set.indicator_of_notMem (hex v hv)], abs_zero]
      exact norm_nonneg f
  have hT_approx (i : Fin N) : ‖T (fn i) - fn i‖ ≤ step := by
    refine lpTop_norm_le_of_ae_abs_le hstep.le ?_
    have hzero_union : α.measure (⋃ v ∈ box \ Spos, A v) = 0 := by
      refine measure_biUnion_null_iff (box \ Spos).countable_toSet |>.mpr fun v hv ↦ ?_
      rw [Finset.mem_coe, Finset.mem_sdiff] at hv
      have hle0 : α.measure (A v) ≤ 0 := not_lt.mp fun hpos ↦
        hv.2 (Finset.mem_filter.mpr ⟨hv.1, hpos⟩)
      exact le_antisymm hle0 zero_le
    have hae_Spos : ∀ᵐ t ∂α.measure, ∃ v : Spos, t ∈ A v.1 := by
      have hae_not : ∀ᵐ t ∂α.measure, t ∉ ⋃ v ∈ box \ Spos, A v :=
        ae_iff.mpr (by convert hzero_union using 2; ext t; simp [and_assoc])
      filter_upwards [hae_not] with t ht
      have hmem_box : q t ∈ box := hq_mem t
      have hmem_Spos : q t ∈ Spos := by
        by_contra hnot
        exact ht (mem_iUnion₂.mpr
          ⟨q t, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmem_box, hnot⟩), rfl⟩)
      exact ⟨⟨q t, hmem_Spos⟩, rfl⟩
    filter_upwards [Lp.coeFn_sub (T (fn i)) (fn i), hT_ae (fn i), hgood_ae, hrep_ae i,
      hae_Spos] with t hsub hTf htgood hrep ⟨v₀, htv₀⟩
    rw [hsub, Pi.sub_apply, hTf]
    rw [Finset.sum_eq_single v₀
      (fun w _ hwne ↦ by
        have hnot : t ∉ A w.1 := fun htw ↦
          hwne (Subtype.ext (by_contra fun hne ↦ Set.disjoint_left.mp (hAdisj hne) htw htv₀))
        simp [Set.indicator_of_notMem hnot])
      (fun hmem ↦ (hmem (Finset.mem_attach _ _)).elim), Set.indicator_of_mem htv₀, mul_one]
    have hpos_real : 0 < α.measure.real (B v₀.1 v₀.2) :=
      ENNReal.toReal_pos (hBpos v₀.1 v₀.2).ne' (hBfin v₀.1 v₀.2).ne
    have hconst_int : ∫ _ in B v₀.1 v₀.2, (fn i : α.Elem → ℝ) t ∂α.measure =
        α.measure.real (B v₀.1 v₀.2) * (fn i : α.Elem → ℝ) t := by
      rw [setIntegral_const, smul_eq_mul]
    have hint_fn : IntegrableOn (fn i : α.Elem → ℝ) (B v₀.1 v₀.2) α.measure :=
      IntegrableOn.of_bound (hBfin v₀.1 v₀.2) (Lp.aestronglyMeasurable (fn i)).restrict
        ‖fn i‖ (ae_restrict_of_ae ((lpTop_ae_abs_le_norm α (fn i)).mono fun s hs ↦ hs))
    have hdiff : φ v₀.1 v₀.2 (fn i) - (fn i : α.Elem → ℝ) t =
        (α.measure.real (B v₀.1 v₀.2))⁻¹ *
          ∫ s in B v₀.1 v₀.2, ((fn i : α.Elem → ℝ) s - (fn i : α.Elem → ℝ) t) ∂α.measure := by
      dsimp [φ]
      rw [integral_sub hint_fn (integrableOn_const (hBfin v₀.1 v₀.2).ne), hconst_int, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hpos_real.ne', one_mul]
    have hinv_nn : 0 ≤ (α.measure.real (B v₀.1 v₀.2))⁻¹ :=
      inv_nonneg.mpr MeasureTheory.measureReal_nonneg
    rw [hdiff, abs_mul, abs_of_nonneg hinv_nn]
    have hbd_sub : ∀ᵐ s ∂α.measure.restrict (B v₀.1 v₀.2),
        ‖(fn i : α.Elem → ℝ) s - (fn i : α.Elem → ℝ) t‖ ≤ step := by
      filter_upwards [ae_restrict_mem (hBm v₀.1 v₀.2), ae_restrict_of_ae hgood_ae,
        ae_restrict_of_ae (hrep_ae i)] with s hsB hsgood hsrep
      have hsA : s ∈ A v₀.1 := hBsub v₀.1 v₀.2 hsB
      have hqt : q t i = v₀.1 i := congrFun htv₀ i
      have hqs : q s i = v₀.1 i := congrFun hsA i
      simp only [q, htgood, hsgood, ↓reduceIte] at hqt hqs
      have h1 : (v₀.1 i : ℝ) * step ≤ rep i t ∧ rep i t < ((v₀.1 i : ℝ) + 1) * step := by
        rw [← hqt]
        have hfl := Int.floor_le (rep i t / step)
        have hfl' := Int.lt_floor_add_one (rep i t / step)
        exact ⟨(le_div_iff₀ hstep).mp hfl, (div_lt_iff₀ hstep).mp (by linarith)⟩
      have h2 : (v₀.1 i : ℝ) * step ≤ rep i s ∧ rep i s < ((v₀.1 i : ℝ) + 1) * step := by
        rw [← hqs]
        have hfl := Int.floor_le (rep i s / step)
        have hfl' := Int.lt_floor_add_one (rep i s / step)
        exact ⟨(le_div_iff₀ hstep).mp hfl, (div_lt_iff₀ hstep).mp (by linarith)⟩
      rw [Real.norm_eq_abs, hrep, hsrep, abs_le]
      constructor <;> linarith
    have hint_le : ∫ s in B v₀.1 v₀.2, ‖(fn i : α.Elem → ℝ) s - (fn i : α.Elem → ℝ) t‖ ∂α.measure ≤
        ∫ _ in B v₀.1 v₀.2, step ∂α.measure :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrableOn_const (hBfin v₀.1 v₀.2).ne) hbd_sub
    calc (α.measure.real (B v₀.1 v₀.2))⁻¹ *
          |∫ s in B v₀.1 v₀.2, ((fn i : α.Elem → ℝ) s - (fn i : α.Elem → ℝ) t) ∂α.measure|
        ≤ (α.measure.real (B v₀.1 v₀.2))⁻¹ *
            ∫ s in B v₀.1 v₀.2, ‖(fn i : α.Elem → ℝ) s - (fn i : α.Elem → ℝ) t‖ ∂α.measure :=
          mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _)
            (inv_nonneg.mpr MeasureTheory.measureReal_nonneg)
      _ ≤ (α.measure.real (B v₀.1 v₀.2))⁻¹ * ∫ _ in B v₀.1 v₀.2, step ∂α.measure :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr MeasureTheory.measureReal_nonneg)
      _ = step := by
          rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos_real.ne', one_mul]
  refine ⟨T, hT_fin, by exact_mod_cast hT_norm, fun f hf ↦ ?_⟩
  obtain ⟨i, hi⟩ := hnet f hf
  calc ‖T f - f‖
      = ‖T (f - fn i) + (T (fn i) - fn i) + (fn i - f)‖ := by
        congr 1; rw [map_sub]; abel
    _ ≤ ‖T (f - fn i)‖ + ‖T (fn i) - fn i‖ + ‖fn i - f‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖T‖ * ‖f - fn i‖ + step + ‖f - fn i‖ := by
        rw [norm_sub_rev (fn i) f]
        exact add_le_add (add_le_add (T.le_opNorm _) (hT_approx i)) le_rfl
    _ ≤ 1 * ‖f - fn i‖ + step + ‖f - fn i‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)) le_rfl) le_rfl
    _ < 1 * δ + step + δ := by linarith
    _ = 5 * ε / 6 := by dsimp [δ, step]; ring
    _ < ε := by linarith

end LInfinityMAP

end Papers.arxiv_2112_00349
