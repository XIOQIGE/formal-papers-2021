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

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2112_00349.MetricApproximation
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Metric Approximation Property for $(L^\infty(I))^*$

This module proves that the continuous dual $(L^\infty(I))^*$ (`StrongDual ℝ (Lp ℝ ⊤ α.measure)`)
possesses the metric approximation property on $I = [0, \alpha)$ ($\alpha = 1$ or $\alpha = \infty$)
under standard Lean axioms.

The proof constructs the total-variation positive functional `absDual Λ`, establishes a layer-cake
operator-norm bound for dual restrictions to measurable sets (`norm_restrictDual_sub_le`), builds an
approximate Radon–Nikodym partition of unity (`greedySlice_exists`, `buildGreedyPartition`) for a
finite compact-net family of functionals relative to their sum majorant $\nu = \sum_k |\Lambda_k|$,
and defines the contractive finite-rank conditional-expectation projection on the common refinement.

## Main declarations

* `hasMetricApproximationProperty_strongDual_lp_top`: `StrongDual ℝ (Lp ℝ ⊤ α.measure)` has
  the metric approximation property.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2112_00349

section LInfinityDualHelpers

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
  dsimp [lpTopIndicator]; exact MemLp.coeFn_toLp _

private theorem norm_lpTopIndicator_le (α : IntervalEndpoint) (A : Set α.Elem)
    (hAm : MeasurableSet A) : ‖lpTopIndicator α A hAm‖ ≤ 1 := by
  refine lpTop_norm_le_of_ae_abs_le zero_le_one ?_
  filter_upwards [lpTopIndicator_coeFn α A hAm] with t ht
  rw [ht]; by_cases htA : t ∈ A <;> simp [htA]

private noncomputable def lpTopOne (α : IntervalEndpoint) : Lp ℝ ⊤ α.measure :=
  lpTopIndicator α Set.univ MeasurableSet.univ

private theorem lpTopOne_coeFn (α : IntervalEndpoint) :
    (lpTopOne α : α.Elem → ℝ) =ᵐ[α.measure] fun _ : α.Elem ↦ (1 : ℝ) := by
  dsimp [lpTopOne]
  filter_upwards [lpTopIndicator_coeFn α Set.univ MeasurableSet.univ] with t ht
  simpa using ht

private theorem coeFn_finset_sum_lpTop {α : IntervalEndpoint} {ι : Type*} (S : Finset ι)
    (g : ι → Lp ℝ ⊤ α.measure) (h : ι → α.Elem → ℝ)
    (hgh : ∀ i ∈ S, (g i : α.Elem → ℝ) =ᵐ[α.measure] h i) :
    ((∑ i ∈ S, g i : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) =ᵐ[α.measure]
      fun t ↦ ∑ i ∈ S, h i t := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure)] with t ht
    rw [ht, Pi.zero_apply, Finset.sum_empty]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (E := ℝ) (p := ⊤) (μ := α.measure) _ _,
      hgh a (Finset.mem_insert_self a S),
      ih fun i hi ↦ hgh i (Finset.mem_insert_of_mem hi)] with t hadd ha_fn hS
    rw [hadd, Pi.add_apply, ha_fn, hS, Finset.sum_insert ha]

private noncomputable def lpTopMulIndicator (α : IntervalEndpoint) (A : Set α.Elem)
    (hAm : MeasurableSet A) : Lp ℝ ⊤ α.measure →L[ℝ] Lp ℝ ⊤ α.measure :=
  let hmem (f : Lp ℝ ⊤ α.measure) : MemLp (A.indicator (f : α.Elem → ℝ)) ⊤ α.measure :=
    memLp_top_of_bound ((Lp.aestronglyMeasurable f).indicator hAm) ‖f‖
      ((lpTop_ae_abs_le_norm α f).mono fun t ht ↦ by
        by_cases htA : t ∈ A
        · simpa [Set.indicator_of_mem htA, Real.norm_eq_abs] using ht
        · simp [Set.indicator_of_notMem htA])
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (A.indicator (f : α.Elem → ℝ))
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp,
          (hmem g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _)] with t h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        by_cases htA : t ∈ A
        · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA, Set.indicator_of_mem htA,
            h4, Pi.add_apply]
        · rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem htA,
            Set.indicator_of_notMem htA, add_zero]
      map_smul' := fun c f ↦ by
        apply Lp.ext; rw [RingHom.id_apply]
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((hmem f).toLp _)] with t h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2, smul_eq_mul]
        by_cases htA : t ∈ A
        · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA, h3, Pi.smul_apply, smul_eq_mul]
        · rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem htA, mul_zero] }
    1 fun f ↦ by
      rw [one_mul]
      refine lpTop_norm_le_of_ae_abs_le (norm_nonneg f) ?_
      filter_upwards [(hmem f).coeFn_toLp, lpTop_ae_abs_le_norm α f] with t ht hft
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ht]; by_cases htA : t ∈ A
      · simpa [Set.indicator_of_mem htA] using hft
      · simp [Set.indicator_of_notMem htA]

private theorem lpTopMulIndicator_coeFn (α : IntervalEndpoint) (A : Set α.Elem)
    (hAm : MeasurableSet A) (f : Lp ℝ ⊤ α.measure) :
    (lpTopMulIndicator α A hAm f : α.Elem → ℝ) =ᵐ[α.measure]
      A.indicator (f : α.Elem → ℝ) := by
  dsimp [lpTopMulIndicator]; exact MemLp.coeFn_toLp _

private theorem lpTopMulIndicator_lpTopIndicator (α : IntervalEndpoint) {A B : Set α.Elem}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    lpTopMulIndicator α A hAm (lpTopIndicator α B hBm) =
      lpTopIndicator α (A ∩ B) (hAm.inter hBm) := by
  apply Lp.ext
  filter_upwards [lpTopMulIndicator_coeFn α A hAm (lpTopIndicator α B hBm),
    lpTopIndicator_coeFn α B hBm, lpTopIndicator_coeFn α (A ∩ B) (hAm.inter hBm)] with t h1 h2 h3
  rw [h1, h3]; by_cases htA : t ∈ A <;> by_cases htB : t ∈ B <;> simp [htA, htB, h2]

private theorem lpTopIndicator_union_disjoint (α : IntervalEndpoint) {A B : Set α.Elem}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hdisj : Disjoint A B) :
    lpTopIndicator α (A ∪ B) (hAm.union hBm) =
      lpTopIndicator α A hAm + lpTopIndicator α B hBm := by
  apply Lp.ext
  filter_upwards [lpTopIndicator_coeFn α (A ∪ B) (hAm.union hBm),
    lpTopIndicator_coeFn α A hAm, lpTopIndicator_coeFn α B hBm,
    Lp.coeFn_add (lpTopIndicator α A hAm) (lpTopIndicator α B hBm)] with t hAB hA hB hadd
  rw [hAB, hadd, Pi.add_apply, hA, hB]
  by_cases htA : t ∈ A <;> by_cases htB : t ∈ B
  · exact (Set.disjoint_left.mp hdisj htA htB).elim
  · simp [htA, htB]
  · simp [htA, htB]
  · simp [htA, htB]

private theorem lpTopIndicator_sdiff (α : IntervalEndpoint) {A B : Set α.Elem}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hsub : B ⊆ A) :
    lpTopIndicator α (A \ B) (hAm.diff hBm) =
      lpTopIndicator α A hAm - lpTopIndicator α B hBm := by
  have hunion : (A \ B) ∪ B = A := Set.sdiff_union_of_subset hsub
  have h1 := lpTopIndicator_union_disjoint α (hAm.diff hBm) hBm disjoint_sdiff_self_left
  have h2 : lpTopIndicator α ((A \ B) ∪ B) ((hAm.diff hBm).union hBm) =
      lpTopIndicator α A hAm := by
    apply Lp.ext
    filter_upwards [lpTopIndicator_coeFn α ((A \ B) ∪ B) ((hAm.diff hBm).union hBm),
      lpTopIndicator_coeFn α A hAm] with t hL hR
    rw [hL, hR, hunion]
  rw [h2] at h1
  exact eq_sub_of_add_eq h1.symm

private theorem lpTopIndicator_empty (α : IntervalEndpoint) :
    lpTopIndicator α ∅ MeasurableSet.empty = 0 := by
  apply Lp.ext
  filter_upwards [lpTopIndicator_coeFn α ∅ MeasurableSet.empty,
    Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure)] with t h1 h0
  rw [h1, h0]; simp

private noncomputable def lpTopPosPart {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    Lp ℝ ⊤ α.measure :=
  (memLp_top_of_bound ((Lp.aestronglyMeasurable f).posPart) ‖f‖
    ((lpTop_ae_abs_le_norm α f).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
      exact (max_le (le_abs_self _) (abs_nonneg _)).trans ht)).toLp _

private noncomputable def lpTopNegPart {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    Lp ℝ ⊤ α.measure :=
  (memLp_top_of_bound ((Lp.aestronglyMeasurable f).negPart) ‖f‖
    ((lpTop_ae_abs_le_norm α f).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _)]
      exact (max_le (neg_le_abs _) (abs_nonneg _)).trans ht)).toLp _

private noncomputable def lpTopAbs {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    Lp ℝ ⊤ α.measure :=
  (memLp_top_of_bound (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) ‖f‖
    ((lpTop_ae_abs_le_norm α f).mono fun t ht ↦ by
      simpa [Real.norm_eq_abs] using ht)).toLp (fun t ↦ |(f : α.Elem → ℝ) t|)

private theorem lpTopPosPart_coeFn {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    (lpTopPosPart f : α.Elem → ℝ) =ᵐ[α.measure] fun t ↦ max ((f : α.Elem → ℝ) t) 0 := by
  dsimp [lpTopPosPart]; exact MemLp.coeFn_toLp _

private theorem lpTopNegPart_coeFn {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    (lpTopNegPart f : α.Elem → ℝ) =ᵐ[α.measure] fun t ↦ max (-(f : α.Elem → ℝ) t) 0 := by
  dsimp [lpTopNegPart]; exact MemLp.coeFn_toLp _

private theorem lpTopAbs_coeFn {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    (lpTopAbs f : α.Elem → ℝ) =ᵐ[α.measure] fun t ↦ |(f : α.Elem → ℝ) t| := by
  dsimp [lpTopAbs]; exact MemLp.coeFn_toLp _

private theorem lpTopPosPart_nonneg {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    ∀ᵐ t ∂α.measure, 0 ≤ (lpTopPosPart f : α.Elem → ℝ) t :=
  (lpTopPosPart_coeFn f).mono fun _ ht ↦ ht ▸ le_max_right _ _

private theorem lpTopNegPart_nonneg {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    ∀ᵐ t ∂α.measure, 0 ≤ (lpTopNegPart f : α.Elem → ℝ) t :=
  (lpTopNegPart_coeFn f).mono fun _ ht ↦ ht ▸ le_max_right _ _

private theorem lpTopAbs_nonneg {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    ∀ᵐ t ∂α.measure, 0 ≤ (lpTopAbs f : α.Elem → ℝ) t :=
  (lpTopAbs_coeFn f).mono fun _ ht ↦ ht ▸ abs_nonneg _

private theorem lpTopPosPart_sub_negPart {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    f = lpTopPosPart f - lpTopNegPart f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (lpTopPosPart f) (lpTopNegPart f),
    lpTopPosPart_coeFn f, lpTopNegPart_coeFn f] with t hsub hp hn
  rw [hsub, Pi.sub_apply, hp, hn]
  rcases le_total 0 ((f : α.Elem → ℝ) t) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private theorem lpTopPosPart_add_negPart {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    lpTopPosPart f + lpTopNegPart f = lpTopAbs f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (lpTopPosPart f) (lpTopNegPart f),
    lpTopPosPart_coeFn f, lpTopNegPart_coeFn f, lpTopAbs_coeFn f] with t hadd hp hn ha
  rw [hadd, Pi.add_apply, hp, hn, ha]
  rcases le_total 0 ((f : α.Elem → ℝ) t) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

private theorem norm_lpTopAbs {α : IntervalEndpoint} (f : Lp ℝ ⊤ α.measure) :
    ‖lpTopAbs f‖ = ‖f‖ := by
  apply le_antisymm
  · refine lpTop_norm_le_of_ae_abs_le (norm_nonneg f) ?_
    filter_upwards [lpTopAbs_coeFn f, lpTop_ae_abs_le_norm α f] with t ha hf
    rw [ha, abs_abs]; exact hf
  · refine lpTop_norm_le_of_ae_abs_le (norm_nonneg (lpTopAbs f)) ?_
    filter_upwards [lpTopAbs_coeFn f, lpTop_ae_abs_le_norm α (lpTopAbs f)] with t ha hfa
    rwa [ha, abs_abs] at hfa

end LInfinityDualHelpers

section LInfinityDualMAP

private noncomputable def absDualPos {α : IntervalEndpoint}
    (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (f : Lp ℝ ⊤ α.measure) : ℝ :=
  sSup {r : ℝ | ∃ g : Lp ℝ ⊤ α.measure,
    (∀ᵐ t ∂α.measure, |(g : α.Elem → ℝ) t| ≤ (f : α.Elem → ℝ) t) ∧ Λ g = r}

private theorem absDualPos_bddAbove {α : IntervalEndpoint} (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    (f : Lp ℝ ⊤ α.measure) :
    BddAbove {r : ℝ | ∃ g : Lp ℝ ⊤ α.measure,
      (∀ᵐ t ∂α.measure, |(g : α.Elem → ℝ) t| ≤ (f : α.Elem → ℝ) t) ∧ Λ g = r} := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hgf, rfl⟩
  have hg_le : ‖g‖ ≤ ‖f‖ := by
    refine lpTop_norm_le_of_ae_abs_le (norm_nonneg f) ?_
    filter_upwards [hgf, lpTop_ae_abs_le_norm α f] with t ht1 ht2
    exact ht1.trans ((le_abs_self _).trans ht2)
  exact (le_abs_self _).trans ((Λ.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hg_le (norm_nonneg Λ)))

private theorem lpTop_zero_abs_le {α : IntervalEndpoint} {f : Lp ℝ ⊤ α.measure}
    (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) :
    ∀ᵐ t ∂α.measure, |((0 : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t| ≤ (f : α.Elem → ℝ) t := by
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure), hf] with t h0 ht
  rw [h0, Pi.zero_apply, abs_zero]; exact ht

private theorem absDualPos_nonempty {α : IntervalEndpoint} (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    {f : Lp ℝ ⊤ α.measure} (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) :
    {r : ℝ | ∃ g : Lp ℝ ⊤ α.measure,
      (∀ᵐ t ∂α.measure, |(g : α.Elem → ℝ) t| ≤ (f : α.Elem → ℝ) t) ∧ Λ g = r}.Nonempty :=
  ⟨0, 0, lpTop_zero_abs_le hf, by simp⟩

private theorem absDualPos_nonneg {α : IntervalEndpoint} (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    {f : Lp ℝ ⊤ α.measure} (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) :
    0 ≤ absDualPos Λ f :=
  le_csSup (absDualPos_bddAbove Λ f) ⟨0, lpTop_zero_abs_le hf, by simp⟩

private theorem absDualPos_le_opNorm {α : IntervalEndpoint} (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    {f : Lp ℝ ⊤ α.measure} (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) :
    absDualPos Λ f ≤ ‖Λ‖ * ‖f‖ :=
  csSup_le (absDualPos_nonempty Λ hf) fun _ ⟨g, hgf, hrg⟩ ↦ by
    subst hrg
    have hg_le : ‖g‖ ≤ ‖f‖ := by
      refine lpTop_norm_le_of_ae_abs_le (norm_nonneg f) ?_
      filter_upwards [hgf, lpTop_ae_abs_le_norm α f] with t ht1 ht2
      exact ht1.trans ((le_abs_self _).trans ht2)
    exact (le_abs_self _).trans ((Λ.le_opNorm g).trans
      (mul_le_mul_of_nonneg_left hg_le (norm_nonneg Λ)))

private theorem absDualPos_add {α : IntervalEndpoint} (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    {f₁ f₂ : Lp ℝ ⊤ α.measure} (hf₁ : ∀ᵐ t ∂α.measure, 0 ≤ (f₁ : α.Elem → ℝ) t)
    (hf₂ : ∀ᵐ t ∂α.measure, 0 ≤ (f₂ : α.Elem → ℝ) t) :
    absDualPos Λ (f₁ + f₂) = absDualPos Λ f₁ + absDualPos Λ f₂ := by
  have hf12 : ∀ᵐ t ∂α.measure, 0 ≤ ((f₁ + f₂ : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
    filter_upwards [Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t hadd h1 h2
    rw [hadd, Pi.add_apply]; exact add_nonneg h1 h2
  apply le_antisymm
  · refine csSup_le (absDualPos_nonempty Λ hf12) ?_
    rintro r ⟨g, hgf, rfl⟩
    let w₁ : α.Elem → ℝ := fun t ↦
      (g : α.Elem → ℝ) t * ((f₁ : α.Elem → ℝ) t / ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t))
    let w₂ : α.Elem → ℝ := fun t ↦
      (g : α.Elem → ℝ) t * ((f₂ : α.Elem → ℝ) t / ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t))
    have hw₁_meas : AEStronglyMeasurable w₁ α.measure :=
      ((Lp.aestronglyMeasurable g).aemeasurable.mul
        ((Lp.aestronglyMeasurable f₁).aemeasurable.div
          ((Lp.aestronglyMeasurable f₁).aemeasurable.add
            (Lp.aestronglyMeasurable f₂).aemeasurable))).aestronglyMeasurable
    have hw₂_meas : AEStronglyMeasurable w₂ α.measure :=
      ((Lp.aestronglyMeasurable g).aemeasurable.mul
        ((Lp.aestronglyMeasurable f₂).aemeasurable.div
          ((Lp.aestronglyMeasurable f₁).aemeasurable.add
            (Lp.aestronglyMeasurable f₂).aemeasurable))).aestronglyMeasurable
    have hw₁_bd : ∀ᵐ t ∂α.measure, |w₁ t| ≤ (f₁ : α.Elem → ℝ) t := by
      filter_upwards [hgf, Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t hgt hadd h1 h2
      rw [hadd, Pi.add_apply] at hgt
      dsimp [w₁]
      by_cases hsum : (f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t = 0
      · have hf10 : (f₁ : α.Elem → ℝ) t = 0 := by linarith
        simp [hf10]
      · have hpos : 0 < (f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t :=
          lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hsum)
        rw [abs_mul, abs_div, abs_of_nonneg h1, abs_of_pos hpos,
          mul_div_assoc', div_le_iff₀ hpos]
        calc |(g : α.Elem → ℝ) t| * (f₁ : α.Elem → ℝ) t
            ≤ ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t) * (f₁ : α.Elem → ℝ) t :=
              mul_le_mul_of_nonneg_right hgt h1
          _ = (f₁ : α.Elem → ℝ) t * ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t) := mul_comm _ _
    have hw₂_bd : ∀ᵐ t ∂α.measure, |w₂ t| ≤ (f₂ : α.Elem → ℝ) t := by
      filter_upwards [hgf, Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t hgt hadd h1 h2
      rw [hadd, Pi.add_apply] at hgt
      dsimp [w₂]
      by_cases hsum : (f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t = 0
      · have hf20 : (f₂ : α.Elem → ℝ) t = 0 := by linarith
        simp [hf20]
      · have hpos : 0 < (f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t :=
          lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hsum)
        rw [abs_mul, abs_div, abs_of_nonneg h2, abs_of_pos hpos,
          mul_div_assoc', div_le_iff₀ hpos]
        calc |(g : α.Elem → ℝ) t| * (f₂ : α.Elem → ℝ) t
            ≤ ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t) * (f₂ : α.Elem → ℝ) t :=
              mul_le_mul_of_nonneg_right hgt h2
          _ = (f₂ : α.Elem → ℝ) t * ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t) := mul_comm _ _
    have hmem₁ : MemLp w₁ ⊤ α.measure := memLp_top_of_bound hw₁_meas ‖f₁‖ (by
      filter_upwards [hw₁_bd, lpTop_ae_abs_le_norm α f₁] with t h1 h2
      rw [Real.norm_eq_abs]; exact h1.trans ((le_abs_self _).trans h2))
    have hmem₂ : MemLp w₂ ⊤ α.measure := memLp_top_of_bound hw₂_meas ‖f₂‖ (by
      filter_upwards [hw₂_bd, lpTop_ae_abs_le_norm α f₂] with t h1 h2
      rw [Real.norm_eq_abs]; exact h1.trans ((le_abs_self _).trans h2))
    let g₁ := hmem₁.toLp w₁
    let g₂ := hmem₂.toLp w₂
    have hg_eq : g = g₁ + g₂ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add g₁ g₂, hmem₁.coeFn_toLp, hmem₂.coeFn_toLp, hgf,
        Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t hga hg1 hg2 hgt hadd h1 h2
      rw [hga, Pi.add_apply, hg1, hg2]; dsimp [w₁, w₂]
      rw [hadd, Pi.add_apply] at hgt
      by_cases hsum : (f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t = 0
      · have hg0 : (g : α.Elem → ℝ) t = 0 :=
          abs_eq_zero.mp (le_antisymm (hsum ▸ hgt) (abs_nonneg _))
        simp [hg0, hsum]
      · have hmul : (g : α.Elem → ℝ) t * ((f₁ : α.Elem → ℝ) t / ((f₁ : α.Elem → ℝ) t +
            (f₂ : α.Elem → ℝ) t)) + (g : α.Elem → ℝ) t * ((f₂ : α.Elem → ℝ) t /
            ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t)) =
            (g : α.Elem → ℝ) t * (((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t) /
            ((f₁ : α.Elem → ℝ) t + (f₂ : α.Elem → ℝ) t)) := by ring
        rw [hmul, div_self hsum, mul_one]
    have hg₁_bd : ∀ᵐ t ∂α.measure, |(g₁ : α.Elem → ℝ) t| ≤ (f₁ : α.Elem → ℝ) t := by
      filter_upwards [hmem₁.coeFn_toLp, hw₁_bd] with t ht hbd; rwa [ht]
    have hg₂_bd : ∀ᵐ t ∂α.measure, |(g₂ : α.Elem → ℝ) t| ≤ (f₂ : α.Elem → ℝ) t := by
      filter_upwards [hmem₂.coeFn_toLp, hw₂_bd] with t ht hbd; rwa [ht]
    rw [hg_eq, map_add]
    exact add_le_add (le_csSup (absDualPos_bddAbove Λ f₁) ⟨g₁, hg₁_bd, rfl⟩)
      (le_csSup (absDualPos_bddAbove Λ f₂) ⟨g₂, hg₂_bd, rfl⟩)
  · rw [← le_sub_iff_add_le]
    refine csSup_le (absDualPos_nonempty Λ hf₁) ?_
    rintro _ ⟨g₁, hg₁, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (absDualPos_nonempty Λ hf₂) ?_
    rintro _ ⟨g₂, hg₂, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← map_add]
    refine le_csSup (absDualPos_bddAbove Λ (f₁ + f₂)) ⟨g₁ + g₂, ?_, rfl⟩
    filter_upwards [Lp.coeFn_add g₁ g₂, Lp.coeFn_add f₁ f₂, hg₁, hg₂] with t hga hfa h1 h2
    rw [hga, hfa, Pi.add_apply, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem absDualPos_smul {α : IntervalEndpoint} (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    {c : ℝ} (hc : 0 ≤ c) {f : Lp ℝ ⊤ α.measure}
    (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) :
    absDualPos Λ (c • f) = c * absDualPos Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul, zero_mul]
    have hnn0 : ∀ᵐ t ∂α.measure, 0 ≤ ((0 : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t :=
      (Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure)).mono fun _ h ↦ by
        rw [h, Pi.zero_apply]
    exact le_antisymm (by simpa using absDualPos_le_opNorm Λ hnn0) (absDualPos_nonneg Λ hnn0)
  have hcf : ∀ᵐ t ∂α.measure, 0 ≤ ((c • f : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
    filter_upwards [Lp.coeFn_smul c f, hf] with t hsm ht
    rw [hsm, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc ht
  apply le_antisymm
  · refine csSup_le (absDualPos_nonempty Λ hcf) ?_
    rintro r ⟨g, hgf, rfl⟩
    have hbd : ∀ᵐ t ∂α.measure, |((c⁻¹ • g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t| ≤
        (f : α.Elem → ℝ) t := by
      filter_upwards [Lp.coeFn_smul c⁻¹ g, Lp.coeFn_smul c f, hgf] with t hg cf hgt
      rw [hg, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
      rw [cf, Pi.smul_apply, smul_eq_mul] at hgt
      exact (inv_mul_le_iff₀ hcpos).mpr hgt
    have hle := le_csSup (absDualPos_bddAbove Λ f) ⟨c⁻¹ • g, hbd, rfl⟩
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hcpos] at hle
    exact hle
  · rw [← le_inv_mul_iff₀ hcpos]
    refine csSup_le (absDualPos_nonempty Λ hf) ?_
    rintro r ⟨g, hgf, rfl⟩
    have hbd : ∀ᵐ t ∂α.measure, |((c • g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t| ≤
        ((c • f : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
      filter_upwards [Lp.coeFn_smul c g, Lp.coeFn_smul c f, hgf] with t hg cf hgt
      rw [hg, cf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_left hgt hc
    have hle := le_csSup (absDualPos_bddAbove Λ (c • f)) ⟨c • g, hbd, rfl⟩
    rw [map_smul, smul_eq_mul] at hle
    exact (le_inv_mul_iff₀ hcpos).mpr hle

private noncomputable def absDual {α : IntervalEndpoint}
    (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) : StrongDual ℝ (Lp ℝ ⊤ α.measure) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ absDualPos Λ (lpTopPosPart f) - absDualPos Λ (lpTopNegPart f)
      map_add' := fun f g ↦ by
        let h := f + g
        have hsum1 : lpTopPosPart h + (lpTopNegPart f + lpTopNegPart g) =
            lpTopNegPart h + (lpTopPosPart f + lpTopPosPart g) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_add (lpTopPosPart h) (lpTopNegPart f + lpTopNegPart g),
            Lp.coeFn_add (lpTopNegPart f) (lpTopNegPart g),
            Lp.coeFn_add (lpTopNegPart h) (lpTopPosPart f + lpTopPosPart g),
            Lp.coeFn_add (lpTopPosPart f) (lpTopPosPart g),
            lpTopPosPart_coeFn f, lpTopNegPart_coeFn f,
            lpTopPosPart_coeFn g, lpTopNegPart_coeFn g,
            lpTopPosPart_coeFn h, lpTopNegPart_coeFn h,
            Lp.coeFn_add f g] with t hL1 hL2 hR1 hR2 hfp hfn hgp hgn hhp hhn hfg
          rw [hL1, Pi.add_apply, hL2, Pi.add_apply, hR1, Pi.add_apply, hR2, Pi.add_apply,
            hfp, hfn, hgp, hgn, hhp, hhn, hfg, Pi.add_apply]
          simp only [max_def]; split_ifs <;> linarith
        have hL := congrArg (absDualPos Λ) hsum1
        have hnn_f1 := lpTopPosPart_nonneg f
        have hnn_f2 := lpTopNegPart_nonneg f
        have hnn_g1 := lpTopPosPart_nonneg g
        have hnn_g2 := lpTopNegPart_nonneg g
        have hnn_h1 := lpTopPosPart_nonneg h
        have hnn_h2 := lpTopNegPart_nonneg h
        have hnn_fn_gn : ∀ᵐ t ∂α.measure,
            0 ≤ ((lpTopNegPart f + lpTopNegPart g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
          filter_upwards [Lp.coeFn_add (lpTopNegPart f) (lpTopNegPart g), hnn_f2, hnn_g2]
            with t ha h1 h2
          rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
        have hnn_fp_gp : ∀ᵐ t ∂α.measure,
            0 ≤ ((lpTopPosPart f + lpTopPosPart g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
          filter_upwards [Lp.coeFn_add (lpTopPosPart f) (lpTopPosPart g), hnn_f1, hnn_g1]
            with t ha h1 h2
          rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
        rw [absDualPos_add Λ hnn_h1 hnn_fn_gn, absDualPos_add Λ hnn_f2 hnn_g2,
          absDualPos_add Λ hnn_h2 hnn_fp_gp, absDualPos_add Λ hnn_f1 hnn_g1] at hL
        dsimp only [h] at hL ⊢
        linarith
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · have hp : lpTopPosPart (c • f) = c • lpTopPosPart f := by
            apply Lp.ext
            filter_upwards [lpTopPosPart_coeFn (c • f), Lp.coeFn_smul c (lpTopPosPart f),
              Lp.coeFn_smul c f, lpTopPosPart_coeFn f] with t h1 h2 h3 h4
            rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
              mul_max_of_nonneg _ _ hc, mul_zero]
          have hn : lpTopNegPart (c • f) = c • lpTopNegPart f := by
            apply Lp.ext
            filter_upwards [lpTopNegPart_coeFn (c • f), Lp.coeFn_smul c (lpTopNegPart f),
              Lp.coeFn_smul c f, lpTopNegPart_coeFn f] with t h1 h2 h3 h4
            rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
              ← mul_neg, mul_max_of_nonneg _ _ hc, mul_zero]
          rw [hp, hn, absDualPos_smul Λ hc (lpTopPosPart_nonneg f),
            absDualPos_smul Λ hc (lpTopNegPart_nonneg f)]
          ring
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          have hp : lpTopPosPart (c • f) = (-c) • lpTopNegPart f := by
            apply Lp.ext
            filter_upwards [lpTopPosPart_coeFn (c • f), Lp.coeFn_smul (-c) (lpTopNegPart f),
              Lp.coeFn_smul c f, lpTopNegPart_coeFn f] with t h1 h2 h3 h4
            rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
              mul_max_of_nonneg _ _ hnc, mul_zero, neg_mul_neg]
          have hn : lpTopNegPart (c • f) = (-c) • lpTopPosPart f := by
            apply Lp.ext
            filter_upwards [lpTopNegPart_coeFn (c • f), Lp.coeFn_smul (-c) (lpTopPosPart f),
              Lp.coeFn_smul c f, lpTopPosPart_coeFn f] with t h1 h2 h3 h4
            rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4,
              mul_max_of_nonneg _ _ hnc, mul_zero, neg_mul_eq_neg_mul]
          rw [hp, hn, absDualPos_smul Λ hnc (lpTopNegPart_nonneg f),
            absDualPos_smul Λ hnc (lpTopPosPart_nonneg f)]
          ring }
    ‖Λ‖ fun f ↦ by
      have hp_nn : 0 ≤ absDualPos Λ (lpTopPosPart f) :=
        absDualPos_nonneg Λ (lpTopPosPart_nonneg f)
      have hn_nn : 0 ≤ absDualPos Λ (lpTopNegPart f) :=
        absDualPos_nonneg Λ (lpTopNegPart_nonneg f)
      have hsum : absDualPos Λ (lpTopPosPart f) + absDualPos Λ (lpTopNegPart f) =
          absDualPos Λ (lpTopAbs f) := by
        rw [← absDualPos_add Λ (lpTopPosPart_nonneg f) (lpTopNegPart_nonneg f),
          lpTopPosPart_add_negPart]
      have hbd : absDualPos Λ (lpTopAbs f) ≤ ‖Λ‖ * ‖f‖ := by
        rw [← norm_lpTopAbs f]
        exact absDualPos_le_opNorm Λ (lpTopAbs_nonneg f)
      calc |absDualPos Λ (lpTopPosPart f) - absDualPos Λ (lpTopNegPart f)|
          ≤ absDualPos Λ (lpTopPosPart f) + absDualPos Λ (lpTopNegPart f) := by
            rw [abs_le]; constructor <;> linarith
        _ = absDualPos Λ (lpTopAbs f) := hsum
        _ ≤ ‖Λ‖ * ‖f‖ := hbd

private theorem absDual_apply_nonneg {α : IntervalEndpoint}
    (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) {f : Lp ℝ ⊤ α.measure}
    (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) :
    absDual Λ f = absDualPos Λ f ∧ 0 ≤ absDual Λ f := by
  have hp : lpTopPosPart f = f := by
    apply Lp.ext
    filter_upwards [lpTopPosPart_coeFn f, hf] with t h1 h2; rw [h1, max_eq_left h2]
  have hn : lpTopNegPart f = 0 := by
    apply Lp.ext
    filter_upwards [lpTopNegPart_coeFn f, hf,
      Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure)] with t h1 h2 h0
    rw [h1, h0, Pi.zero_apply, max_eq_right (neg_nonpos.mpr h2)]
  have h0 : absDualPos Λ 0 = 0 := by
    have hnn0 : ∀ᵐ t ∂α.measure, 0 ≤ ((0 : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t :=
      (Lp.coeFn_zero (E := ℝ) (p := ⊤) (μ := α.measure)).mono fun _ h ↦ by
        rw [h, Pi.zero_apply]
    exact le_antisymm (by simpa using absDualPos_le_opNorm Λ hnn0) (absDualPos_nonneg Λ hnn0)
  have heq : absDual Λ f = absDualPos Λ f := by
    change absDualPos Λ (lpTopPosPart f) - absDualPos Λ (lpTopNegPart f) = _
    rw [hp, hn, h0, sub_zero]
  exact ⟨heq, heq ▸ absDualPos_nonneg Λ hf⟩

private theorem abs_apply_le_absDual {α : IntervalEndpoint}
    (Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (g : Lp ℝ ⊤ α.measure) :
    |Λ g| ≤ absDual Λ (lpTopAbs g) := by
  rw [(absDual_apply_nonneg Λ (lpTopAbs_nonneg g)).1]
  have h1 : ∀ᵐ t ∂α.measure, |(g : α.Elem → ℝ) t| ≤ (lpTopAbs g : α.Elem → ℝ) t :=
    (lpTopAbs_coeFn g).mono fun _ h ↦ h.symm.le
  have h2 : ∀ᵐ t ∂α.measure, |((-g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t| ≤
      (lpTopAbs g : α.Elem → ℝ) t := by
    filter_upwards [Lp.coeFn_neg g, lpTopAbs_coeFn g] with t hng ha
    rw [hng, Pi.neg_apply, abs_neg, ha]
  rw [abs_le]; constructor
  · have hle : -Λ g ≤ absDualPos Λ (lpTopAbs g) := by
      rw [← map_neg]
      exact le_csSup (absDualPos_bddAbove Λ (lpTopAbs g)) ⟨-g, h2, rfl⟩
    linarith
  · exact le_csSup (absDualPos_bddAbove Λ (lpTopAbs g)) ⟨g, h1, rfl⟩

private noncomputable def restrictDual {α : IntervalEndpoint}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (A : Set α.Elem) (hAm : MeasurableSet A) :
    StrongDual ℝ (Lp ℝ ⊤ α.measure) :=
  ν.comp (lpTopMulIndicator α A hAm)

private theorem restrictDual_apply {α : IntervalEndpoint}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure)) {A : Set α.Elem} (hAm : MeasurableSet A)
    (f : Lp ℝ ⊤ α.measure) :
    restrictDual ν A hAm f = ν (lpTopMulIndicator α A hAm f) := rfl

private theorem restrictDual_indicator {α : IntervalEndpoint}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure)) {A B : Set α.Elem}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    restrictDual ν A hAm (lpTopIndicator α B hBm) =
      ν (lpTopIndicator α (A ∩ B) (hAm.inter hBm)) := by
  rw [restrictDual_apply, lpTopMulIndicator_lpTopIndicator]

private theorem norm_restrictDual_sub_le {α : IntervalEndpoint}
    (ν σ : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    (hν : ∀ f : Lp ℝ ⊤ α.measure, (∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) → 0 ≤ ν f)
    {A : Set α.Elem} (hAm : MeasurableSet A) {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hbd : ∀ (B : Set α.Elem) (hBm : MeasurableSet B), B ⊆ A →
      |σ (lpTopIndicator α B hBm)| ≤ θ * ν (lpTopIndicator α B hBm) + η) :
    ‖restrictDual σ A hAm‖ ≤ 2 * θ * ν (lpTopIndicator α A hAm) + 2 * η := by
  have hlayer : ∀ (h : Lp ℝ ⊤ α.measure),
      (∀ᵐ t ∂α.measure, 0 ≤ (h : α.Elem → ℝ) t ∧
        (h : α.Elem → ℝ) t ≤ (A.indicator (fun _ : α.Elem ↦ (1 : ℝ))) t) →
      |σ h| ≤ θ * ν (lpTopIndicator α A hAm) + η := by
    intro h hh
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨L, hL⟩ := exists_nat_one_div_lt (show 0 < δ / (‖σ‖ + 1) by positivity)
    let L1 : ℕ := L + 1
    have hL1_pos : (0 : ℝ) < L1 := by positivity
    let rep : α.Elem → ℝ := (Lp.aestronglyMeasurable h).mk (h : α.Elem → ℝ)
    have hrep_m : Measurable rep := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
    have hrep_ae : (h : α.Elem → ℝ) =ᵐ[α.measure] rep := (Lp.aestronglyMeasurable h).ae_eq_mk
    let D (r : ℕ) : Set α.Elem := A ∩ {t | (r : ℝ) / L1 ≤ rep t}
    have hDm (r : ℕ) : MeasurableSet (D r) :=
      hAm.inter (hrep_m measurableSet_Ici)
    have hDsub (r : ℕ) : D r ⊆ A := inter_subset_left
    let s : Lp ℝ ⊤ α.measure :=
      ((L1 : ℝ)⁻¹) • ∑ r ∈ Finset.Icc 1 L1, lpTopIndicator α (D r) (hDm r)
    have hs_ae : (s : α.Elem → ℝ) =ᵐ[α.measure]
        fun t ↦ (L1 : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 L1,
          (D r).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t := by
      have hsum : ((∑ r ∈ Finset.Icc 1 L1, lpTopIndicator α (D r) (hDm r) :
          Lp ℝ ⊤ α.measure) : α.Elem → ℝ) =ᵐ[α.measure]
          fun t ↦ ∑ r ∈ Finset.Icc 1 L1, (D r).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t :=
        coeFn_finset_sum_lpTop _ _ _ fun r _ ↦ lpTopIndicator_coeFn α (D r) (hDm r)
      filter_upwards [Lp.coeFn_smul (L1 : ℝ)⁻¹
        (∑ r ∈ Finset.Icc 1 L1, lpTopIndicator α (D r) (hDm r)), hsum] with t hsm hs
      rw [hsm, Pi.smul_apply, smul_eq_mul, hs]
    have hhs_norm : ‖h - s‖ ≤ 1 / (L1 : ℝ) := by
      refine lpTop_norm_le_of_ae_abs_le (by positivity) ?_
      filter_upwards [Lp.coeFn_sub h s, hh, hrep_ae, hs_ae] with t hsub hht hrep hst
      rw [hsub, Pi.sub_apply, hst]
      by_cases htA : t ∈ A
      · rw [Set.indicator_of_mem htA] at hht
        have h01 : 0 ≤ rep t ∧ rep t ≤ 1 := by rwa [← hrep]
        let k : ℕ := Nat.floor (L1 * rep t)
        have hk_nonneg : 0 ≤ (L1 : ℝ) * rep t := mul_nonneg hL1_pos.le h01.1
        have hsum_k : ∑ r ∈ Finset.Icc 1 L1, (D r).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t =
            (k : ℝ) := by
          have hmem_iff (r : ℕ) : t ∈ D r ↔ r ≤ k := by
            simp only [D, mem_inter_iff, mem_ofPred_eq, htA, true_and]
            rw [div_le_iff₀ hL1_pos, mul_comm]
            exact ⟨fun hr ↦ Nat.le_floor hr, fun hr ↦
              (by exact_mod_cast hr : (r : ℝ) ≤ k).trans (Nat.floor_le hk_nonneg)⟩
          calc ∑ r ∈ Finset.Icc 1 L1, (D r).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t
              = ∑ r ∈ Finset.Icc 1 L1, if r ≤ k then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                by_cases hr : t ∈ D r
                · simp [hr, (hmem_iff r).mp hr]
                · simp [hr, mt (hmem_iff r).mpr hr]
            _ = ((Finset.Icc 1 k).card : ℝ) := by
                rw [← Finset.sum_filter]
                have hk_le : k ≤ L1 := Nat.floor_le_of_le (by nlinarith)
                have hflt : (Finset.Icc 1 L1).filter (· ≤ k) = Finset.Icc 1 k := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ = (k : ℝ) := by rw [Nat.card_Icc]; simp
        rw [hsum_k, hrep, abs_le]
        have hk1 : (k : ℝ) ≤ (L1 : ℝ) * rep t := Nat.floor_le hk_nonneg
        have hk2 : (L1 : ℝ) * rep t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlow : (L1 : ℝ)⁻¹ * k ≤ rep t := by
          rw [← div_eq_inv_mul, div_le_iff₀ hL1_pos]; linarith
        have hupp : rep t ≤ (L1 : ℝ)⁻¹ * k + 1 / (L1 : ℝ) := by
          have h1 : rep t < ((k : ℝ) + 1) / (L1 : ℝ) :=
            (lt_div_iff₀ hL1_pos).mpr (by linarith)
          have h2 : ((k : ℝ) + 1) / (L1 : ℝ) = (L1 : ℝ)⁻¹ * k + 1 / (L1 : ℝ) := by
            field_simp
          linarith
        constructor <;> linarith [show (0 : ℝ) ≤ 1 / (L1 : ℝ) by positivity]
      · rw [Set.indicator_of_notMem htA] at hht
        have hh0 : (h : α.Elem → ℝ) t = 0 := le_antisymm hht.2 hht.1
        have hsum0 : ∑ r ∈ Finset.Icc 1 L1, (D r).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t = 0 :=
          Finset.sum_eq_zero fun r _ ↦
            Set.indicator_of_notMem (fun hmem ↦ htA (hDsub r hmem)) _
        rw [hh0, hsum0, mul_zero, sub_zero, abs_zero]; positivity
    have hσs : |σ s| ≤ θ * ν (lpTopIndicator α A hAm) + η := by
      dsimp [s]
      rw [map_smul, smul_eq_mul, map_sum, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hL1_pos.le)]
      have hterm (r : ℕ) (_ : r ∈ Finset.Icc 1 L1) :
          |σ (lpTopIndicator α (D r) (hDm r))| ≤ θ * ν (lpTopIndicator α A hAm) + η := by
        refine (hbd (D r) (hDm r) (hDsub r)).trans ?_
        have hν_le : ν (lpTopIndicator α (D r) (hDm r)) ≤ ν (lpTopIndicator α A hAm) := by
          have hdiff_nn : ∀ᵐ t ∂α.measure,
              0 ≤ ((lpTopIndicator α A hAm - lpTopIndicator α (D r) (hDm r) :
                Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
            filter_upwards [Lp.coeFn_sub (lpTopIndicator α A hAm) (lpTopIndicator α (D r) (hDm r)),
              lpTopIndicator_coeFn α A hAm, lpTopIndicator_coeFn α (D r) (hDm r)]
              with t hsub hA hD
            rw [hsub, Pi.sub_apply, hA, hD]
            by_cases htD : t ∈ D r
            · simp [htD, hDsub r htD]
            · by_cases htA : t ∈ A <;> simp [htD, htA]
          have h0 := hν _ hdiff_nn
          rw [map_sub] at h0
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hν_le hθ) le_rfl
      calc (L1 : ℝ)⁻¹ * |∑ r ∈ Finset.Icc 1 L1, σ (lpTopIndicator α (D r) (hDm r))|
          ≤ (L1 : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 L1, |σ (lpTopIndicator α (D r) (hDm r))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL1_pos.le)
        _ ≤ (L1 : ℝ)⁻¹ * ∑ _ ∈ Finset.Icc 1 L1, (θ * ν (lpTopIndicator α A hAm) + η) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hL1_pos.le)
        _ = θ * ν (lpTopIndicator α A hAm) + η := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
              show (L1 + 1 - 1 : ℕ) = L1 by omega, ← mul_assoc,
              inv_mul_cancel₀ hL1_pos.ne', one_mul]
    have hσ_sub : |σ h - σ s| ≤ δ := by
      rw [← map_sub]
      calc |σ (h - s)| ≤ ‖σ‖ * ‖h - s‖ := σ.le_opNorm _
        _ ≤ ‖σ‖ * (1 / (L1 : ℝ)) := mul_le_mul_of_nonneg_left hhs_norm (norm_nonneg σ)
        _ ≤ (‖σ‖ + 1) * (δ / (‖σ‖ + 1)) := by
            refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
            exact (by simpa [L1] using hL.le)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have htri : |σ h| ≤ |σ s| + |σ h - σ s| := by
      calc |σ h| = |σ s + (σ h - σ s)| := by ring_nf
        _ ≤ |σ s| + |σ h - σ s| := abs_add_le _ _
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have hνA : 0 ≤ ν (lpTopIndicator α A hAm) :=
      hν _ ((lpTopIndicator_coeFn α A hAm).mono fun t ht ↦ by
        rw [ht]; by_cases htA : t ∈ A <;> simp [htA])
    positivity) fun f ↦ ?_
  let g := lpTopMulIndicator α A hAm f
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hfpos
  · have hfn0 : f = 0 := norm_eq_zero.mp hf0.symm
    simp [restrictDual_apply, hfn0]
  have hgp : ∀ᵐ t ∂α.measure, 0 ≤ ((‖f‖⁻¹ • lpTopPosPart g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t ∧
      ((‖f‖⁻¹ • lpTopPosPart g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t ≤
        (A.indicator (fun _ : α.Elem ↦ (1 : ℝ))) t := by
    filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ (lpTopPosPart g), lpTopPosPart_coeFn g,
      lpTopMulIndicator_coeFn α A hAm f, lpTop_ae_abs_le_norm α f] with t hsm hp hmg hft
    rw [hsm, Pi.smul_apply, smul_eq_mul, hp, hmg]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hfpos.le) (le_max_right _ _)
      · rw [inv_mul_le_iff₀ hfpos, mul_one]
        exact max_le ((le_abs_self _).trans hft) hfpos.le
    · simp [htA]
  have hgn : ∀ᵐ t ∂α.measure, 0 ≤ ((‖f‖⁻¹ • lpTopNegPart g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t ∧
      ((‖f‖⁻¹ • lpTopNegPart g : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t ≤
        (A.indicator (fun _ : α.Elem ↦ (1 : ℝ))) t := by
    filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ (lpTopNegPart g), lpTopNegPart_coeFn g,
      lpTopMulIndicator_coeFn α A hAm f, lpTop_ae_abs_le_norm α f] with t hsm hn hmg hft
    rw [hsm, Pi.smul_apply, smul_eq_mul, hn, hmg]
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, Set.indicator_of_mem htA]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hfpos.le) (le_max_right _ _)
      · rw [inv_mul_le_iff₀ hfpos, mul_one]
        exact max_le ((neg_le_abs _).trans hft) hfpos.le
    · simp [htA]
  have hp_bd := hlayer (‖f‖⁻¹ • lpTopPosPart g) hgp
  have hn_bd := hlayer (‖f‖⁻¹ • lpTopNegPart g) hgn
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hfpos),
    inv_mul_le_iff₀ hfpos, mul_comm ‖f‖ _] at hp_bd hn_bd
  have hg_eq : σ g = σ (lpTopPosPart g) - σ (lpTopNegPart g) := by
    conv_lhs => rw [lpTopPosPart_sub_negPart g, map_sub]
  rw [restrictDual_apply, Real.norm_eq_abs]
  change |σ g| ≤ (2 * θ * ν (lpTopIndicator α A hAm) + 2 * η) * ‖f‖
  rw [hg_eq]
  calc |σ (lpTopPosPart g) - σ (lpTopNegPart g)|
      ≤ |σ (lpTopPosPart g)| + |σ (lpTopNegPart g)| := by
        rw [abs_le]; constructor <;> linarith [abs_le.mp (le_refl |σ (lpTopPosPart g)|),
          abs_le.mp (le_refl |σ (lpTopNegPart g)|)]
    _ ≤ (θ * ν (lpTopIndicator α A hAm) + η) * ‖f‖ +
          (θ * ν (lpTopIndicator α A hAm) + η) * ‖f‖ := add_le_add hp_bd hn_bd
    _ = (2 * θ * ν (lpTopIndicator α A hAm) + 2 * η) * ‖f‖ := by ring

private theorem greedySlice_exists {α : IntervalEndpoint}
    (ν Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (c η : ℝ) (hη : 0 < η)
    (R : Set α.Elem) (_hRm : MeasurableSet R) :
    ∃ E : Set α.Elem, MeasurableSet E ∧ E ⊆ R ∧
      (∀ (D : Set α.Elem) (hDm : MeasurableSet D), D ⊆ E →
        Λ (lpTopIndicator α D hDm) ≤ c * ν (lpTopIndicator α D hDm) + η) ∧
      (∀ (D : Set α.Elem) (hDm : MeasurableSet D), D ⊆ R \ E →
        c * ν (lpTopIndicator α D hDm) - η ≤ Λ (lpTopIndicator α D hDm)) := by
  let val (B : Set α.Elem) (hBm : MeasurableSet B) : ℝ :=
    c * ν (lpTopIndicator α B hBm) - Λ (lpTopIndicator α B hBm)
  let Sset : Set ℝ := {r : ℝ | ∃ (B : Set α.Elem) (hBm : MeasurableSet B), B ⊆ R ∧ val B hBm = r}
  have hSne : Sset.Nonempty := ⟨0, ∅, MeasurableSet.empty, empty_subset R, by
    simp [val, lpTopIndicator_empty]⟩
  have hSbdd : BddAbove Sset := by
    refine ⟨|c| * ‖ν‖ + ‖Λ‖, ?_⟩
    rintro r ⟨B, hBm, -, rfl⟩
    dsimp [val]
    have h1 : |c * ν (lpTopIndicator α B hBm)| ≤ |c| * ‖ν‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((ν.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg ν)
          (norm_lpTopIndicator_le α B hBm))) (abs_nonneg c)
    have h2 : |Λ (lpTopIndicator α B hBm)| ≤ ‖Λ‖ :=
      (Λ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg Λ)
        (norm_lpTopIndicator_le α B hBm))
    linarith [abs_le.mp h1, abs_le.mp h2]
  have hlt : sSup Sset - η < sSup Sset := by linarith
  obtain ⟨r₀, ⟨E, hEm, hER, hr₀⟩, hgt⟩ := exists_lt_of_lt_csSup hSne hlt
  refine ⟨E, hEm, hER, fun D hDm hDE ↦ ?_, fun D hDm hDRE ↦ ?_⟩
  · have hED_sub : E \ D ⊆ R := Set.sdiff_subset.trans hER
    have hle : val (E \ D) (hEm.diff hDm) ≤ sSup Sset :=
      le_csSup hSbdd ⟨E \ D, hEm.diff hDm, hED_sub, rfl⟩
    have hind : lpTopIndicator α (E \ D) (hEm.diff hDm) =
        lpTopIndicator α E hEm - lpTopIndicator α D hDm :=
      lpTopIndicator_sdiff α hEm hDm hDE
    have hval : val (E \ D) (hEm.diff hDm) = val E hEm - val D hDm := by
      dsimp [val]; rw [hind, map_sub, map_sub]; ring
    linarith
  · have hdisj : Disjoint E D := Set.disjoint_left.mpr fun t htE htD ↦ (hDRE htD).2 htE
    have hED_sub : E ∪ D ⊆ R := Set.union_subset hER (hDRE.trans Set.sdiff_subset)
    have hle : val (E ∪ D) (hEm.union hDm) ≤ sSup Sset :=
      le_csSup hSbdd ⟨E ∪ D, hEm.union hDm, hED_sub, rfl⟩
    have hind : lpTopIndicator α (E ∪ D) (hEm.union hDm) =
        lpTopIndicator α E hEm + lpTopIndicator α D hDm :=
      lpTopIndicator_union_disjoint α hEm hDm hdisj
    have hval : val (E ∪ D) (hEm.union hDm) = val E hEm + val D hDm := by
      dsimp [val]; rw [hind, map_add, map_add]; ring
    linarith

private theorem buildGreedyPartition_exists {α : IntervalEndpoint}
    (ν Λ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (hdom : ∀ (B : Set α.Elem) (hBm : MeasurableSet B),
      |Λ (lpTopIndicator α B hBm)| ≤ ν (lpTopIndicator α B hBm))
    (M : ℕ) (hM : 1 ≤ M) (η : ℝ) (hη : 0 < η) :
    ∀ n : ℕ, ∃ (atoms : Fin n → Set α.Elem) (rem : Set α.Elem),
      (∀ i : Fin n, MeasurableSet (atoms i)) ∧ MeasurableSet rem ∧
      Pairwise (Disjoint on atoms) ∧ (∀ i : Fin n, Disjoint (atoms i) rem) ∧
      ((⋃ i : Fin n, atoms i) ∪ rem = Set.univ) ∧
      (∀ (i : Fin n) (D : Set α.Elem) (hDm : MeasurableSet D), D ⊆ atoms i →
        |Λ (lpTopIndicator α D hDm) - (-1 + (2 * (i.1 : ℝ) + 1) / M) *
          ν (lpTopIndicator α D hDm)| ≤ (1 / (M : ℝ)) * ν (lpTopIndicator α D hDm) + η) ∧
      (∀ (D : Set α.Elem) (hDm : MeasurableSet D), D ⊆ rem →
        (-1 + 2 * (n : ℝ) / M) * ν (lpTopIndicator α D hDm) - η ≤ Λ (lpTopIndicator α D hDm))
  | 0 => ⟨Fin.elim0, Set.univ, fun i ↦ i.elim0, MeasurableSet.univ, fun i ↦ i.elim0,
      fun i ↦ i.elim0, by simp, fun i ↦ i.elim0, fun D hDm _ ↦ by
        have h := abs_le.mp (hdom D hDm)
        have hzero : (-1 + 2 * ((0 : ℕ) : ℝ) / M) * ν (lpTopIndicator α D hDm) =
            -ν (lpTopIndicator α D hDm) := by simp
        rw [hzero]; linarith⟩
  | n + 1 => by
      obtain ⟨atoms, rem, ha_m, hr_m, ha_disj, har_disj, huniv, ha_bd, hr_bd⟩ :=
        buildGreedyPartition_exists ν Λ hdom M hM η hη n
      let c : ℝ := -1 + 2 * ((n + 1 : ℕ) : ℝ) / M
      obtain ⟨E, hEm, hER, hE_le, hRE_ge⟩ := greedySlice_exists ν Λ c η hη rem hr_m
      let atoms' : Fin (n + 1) → Set α.Elem := Fin.snoc atoms E
      let rem' : Set α.Elem := rem \ E
      refine ⟨atoms', rem', ?_, hr_m.diff hEm, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ ?_ i
        · simpa [atoms'] using hEm
        · intro j; simpa [atoms'] using ha_m j
      · intro i j hij
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact (hij rfl).elim
          | cast j' =>
            change Disjoint (atoms' (Fin.last n)) (atoms' j'.castSucc)
            dsimp only [atoms']; rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact ((har_disj j').mono_right hER).symm
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            change Disjoint (atoms' i'.castSucc) (atoms' (Fin.last n))
            dsimp only [atoms']; rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact (har_disj i').mono_right hER
          | cast j' =>
            have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
            change Disjoint (atoms' i'.castSucc) (atoms' j'.castSucc)
            dsimp only [atoms']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ha_disj hne
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [atoms', rem', disjoint_sdiff_self_right]
        · intro j; simpa [atoms', rem'] using (har_disj j).mono_right Set.sdiff_subset
      · ext t
        simp only [mem_union, mem_iUnion, mem_univ, iff_true, Fin.exists_fin_succ',
          atoms', Fin.snoc_castSucc, Fin.snoc_last]
        have ht : t ∈ (⋃ i : Fin n, atoms i) ∪ rem := huniv ▸ mem_univ t
        rcases ht with htA | htR
        · left; obtain ⟨i, hi⟩ := mem_iUnion.mp htA; exact Or.inl ⟨i, hi⟩
        · by_cases htE : t ∈ E
          · left; exact Or.inr htE
          · right; exact ⟨htR, htE⟩
      · intro i D hDm hDi
        refine Fin.lastCases (fun hD ↦ ?_) (fun j hD ↦ ?_) i hDi
        · simp only [atoms', Fin.snoc_last, Fin.val_last] at hD ⊢
          have h1 := hE_le D hDm hD
          have h2 := hr_bd D hDm (hD.trans hER)
          have hMpos : (0 : ℝ) < M := by positivity
          rw [abs_le]
          constructor
          · have hsub : (-1 + (2 * (n : ℝ) + 1) / M) - 1 / (M : ℝ) =
                -1 + 2 * (n : ℝ) / M := by field_simp; ring
            linarith [show (-1 + (2 * (n : ℝ) + 1) / M - 1 / (M : ℝ)) *
                ν (lpTopIndicator α D hDm) = (-1 + 2 * (n : ℝ) / M) *
                ν (lpTopIndicator α D hDm) by rw [hsub]]
          · have hadd : (-1 + (2 * (n : ℝ) + 1) / M) + 1 / (M : ℝ) = c := by
              dsimp [c]; push_cast; field_simp; ring
            linarith [show (-1 + (2 * (n : ℝ) + 1) / M + 1 / (M : ℝ)) *
                ν (lpTopIndicator α D hDm) = c * ν (lpTopIndicator α D hDm) by rw [hadd]]
        · simp only [atoms', Fin.snoc_castSucc, Fin.val_castSucc] at hD ⊢
          exact ha_bd j D hDm hD
      · intro D hDm hD
        simpa [c] using hRE_ge D hDm hD

private theorem lpTopIndicator_eq_zero_of_empty (α : IntervalEndpoint) {E : Set α.Elem}
    (hE : E = ∅) (hEm : MeasurableSet E) :
    lpTopIndicator α E hEm = 0 := by
  subst hE; exact lpTopIndicator_empty α

private noncomputable def dualPartProj {α : IntervalEndpoint} {ι : Type*}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (A : ι → Set α.Elem)
    (hAm : ∀ idx, MeasurableSet (A idx)) (Spos : Finset ι)
    (hSpos : ∀ idx ∈ Spos, 0 < ν (lpTopIndicator α (A idx) (hAm idx))) :
    StrongDual ℝ (Lp ℝ ⊤ α.measure) →L[ℝ] StrongDual ℝ (Lp ℝ ⊤ α.measure) :=
  ∑ idx ∈ Spos.attach,
    (LinearMap.mkContinuous
      { toFun := fun Φ ↦ (ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ *
          Φ (lpTopIndicator α (A idx.1) (hAm idx.1))
        map_add' := fun _ _ ↦ by simp [mul_add]
        map_smul' := fun _ _ ↦ by simp; ring }
      (ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ fun Φ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hpos : 0 < ν (lpTopIndicator α (A idx.1) (hAm idx.1)) := hSpos idx.1 idx.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        exact mul_le_mul_of_nonneg_left
          ((Φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg Φ)
            (norm_lpTopIndicator_le α (A idx.1) (hAm idx.1)))) (inv_pos.mpr hpos).le).smulRight
      (restrictDual ν (A idx.1) (hAm idx.1))

private theorem hasFiniteRange_dualPartProj {α : IntervalEndpoint} {ι : Type*}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (A : ι → Set α.Elem)
    (hAm : ∀ idx, MeasurableSet (A idx)) (Spos : Finset ι)
    (hSpos : ∀ idx ∈ Spos, 0 < ν (lpTopIndicator α (A idx) (hAm idx))) :
    (dualPartProj ν A hAm Spos hSpos).toLinearMap.HasFiniteRange := by
  let V : Submodule ℝ (StrongDual ℝ (Lp ℝ ⊤ α.measure)) :=
    Submodule.span ℝ (Set.range fun idx : Spos ↦ restrictDual ν (A idx.1) (hAm idx.1))
  have : Module.Finite ℝ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hle : LinearMap.range (dualPartProj ν A hAm Spos hSpos).toLinearMap ≤
      LinearMap.range V.subtype := by
    rw [Submodule.range_subtype]; rintro _ ⟨Φ, rfl⟩
    dsimp [dualPartProj]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem V fun idx _ ↦
      Submodule.smul_mem V _ (Submodule.subset_span ⟨idx, rfl⟩)
  change (LinearMap.range (dualPartProj ν A hAm Spos hSpos).toLinearMap).FG
  have hmap := (IsNoetherian.noetherian
    ((LinearMap.range (dualPartProj ν A hAm Spos hSpos).toLinearMap).comap
      V.subtype)).map V.subtype
  rwa [Submodule.map_comap_eq_self hle] at hmap

private theorem norm_dualPartProj_le {α : IntervalEndpoint} {ι : Type*}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    (hν : ∀ f : Lp ℝ ⊤ α.measure, (∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) → 0 ≤ ν f)
    (A : ι → Set α.Elem) (hAm : ∀ idx, MeasurableSet (A idx))
    (hAdisj : Pairwise (Disjoint on A)) (Spos : Finset ι)
    (hSpos : ∀ idx ∈ Spos, 0 < ν (lpTopIndicator α (A idx) (hAm idx))) :
    ‖dualPartProj ν A hAm Spos hSpos‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun f ↦ ?_
  dsimp [dualPartProj]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, restrictDual_apply]
  have hterm (idx : Spos) :
      |((ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ * Φ (lpTopIndicator α (A idx.1)
          (hAm idx.1))) * ν (lpTopMulIndicator α (A idx.1) (hAm idx.1) f)| ≤
        |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| * ‖f‖ := by
    have hpos : 0 < ν (lpTopIndicator α (A idx.1) (hAm idx.1)) := hSpos idx.1 idx.2
    let u₁ : Lp ℝ ⊤ α.measure := ‖f‖ • lpTopIndicator α (A idx.1) (hAm idx.1)
    let u₂ : Lp ℝ ⊤ α.measure := lpTopMulIndicator α (A idx.1) (hAm idx.1) f
    have hmul_le : |ν u₂| ≤ ‖f‖ * ν (lpTopIndicator α (A idx.1) (hAm idx.1)) := by
      have hpos_part : ∀ᵐ t ∂α.measure, 0 ≤ ((u₁ - u₂ : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
        filter_upwards [Lp.coeFn_sub u₁ u₂,
          Lp.coeFn_smul ‖f‖ (lpTopIndicator α (A idx.1) (hAm idx.1)),
          lpTopIndicator_coeFn α (A idx.1) (hAm idx.1),
          lpTopMulIndicator_coeFn α (A idx.1) (hAm idx.1) f, lpTop_ae_abs_le_norm α f]
          with t hsub hsm hA hmg hft
        rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hA, hmg]
        by_cases ht : t ∈ A idx.1
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_one]
          linarith [abs_le.mp hft]
        · simp [ht]
      have hneg_part : ∀ᵐ t ∂α.measure, 0 ≤ ((u₁ + u₂ : Lp ℝ ⊤ α.measure) : α.Elem → ℝ) t := by
        filter_upwards [Lp.coeFn_add u₁ u₂,
          Lp.coeFn_smul ‖f‖ (lpTopIndicator α (A idx.1) (hAm idx.1)),
          lpTopIndicator_coeFn α (A idx.1) (hAm idx.1),
          lpTopMulIndicator_coeFn α (A idx.1) (hAm idx.1) f, lpTop_ae_abs_le_norm α f]
          with t hadd hsm hA hmg hft
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hA, hmg]
        by_cases ht : t ∈ A idx.1
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, mul_one]
          linarith [abs_le.mp hft]
        · simp [ht]
      have h1 := hν (u₁ - u₂) hpos_part
      have h2 := hν (u₁ + u₂) hneg_part
      rw [map_sub, map_smul, smul_eq_mul] at h1
      rw [map_add, map_smul, smul_eq_mul] at h2
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_assoc]
    calc (ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ *
          (|Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| * |ν u₂|)
        ≤ (ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ *
            (|Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| *
              (‖f‖ * ν (lpTopIndicator α (A idx.1) (hAm idx.1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_le (abs_nonneg _))
            (inv_pos.mpr hpos).le
      _ = |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| * ‖f‖ *
            ((ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ *
              ν (lpTopIndicator α (A idx.1) (hAm idx.1))) := by ring
      _ = |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| * ‖f‖ := by
          rw [inv_mul_cancel₀ hpos.ne', mul_one]
  let sgn (idx : ι) : ℝ := if 0 ≤ Φ (lpTopIndicator α (A idx) (hAm idx)) then 1 else -1
  let g : Lp ℝ ⊤ α.measure :=
    ∑ idx ∈ Spos.attach, sgn idx.1 • lpTopIndicator α (A idx.1) (hAm idx.1)
  have hg_norm : ‖g‖ ≤ 1 := by
    refine lpTop_norm_le_of_ae_abs_le zero_le_one ?_
    have hsum_g : (g : α.Elem → ℝ) =ᵐ[α.measure]
        fun t ↦ ∑ idx ∈ Spos.attach, sgn idx.1 *
          (A idx.1).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t := by
      refine coeFn_finset_sum_lpTop Spos.attach _ _ fun idx _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (sgn idx.1) (lpTopIndicator α (A idx.1) (hAm idx.1)),
        lpTopIndicator_coeFn α (A idx.1) (hAm idx.1)] with t hsm hi
      rw [hsm, Pi.smul_apply, smul_eq_mul, hi]
    filter_upwards [hsum_g] with t ht
    rw [ht]
    by_cases hex : ∃ idx ∈ Spos.attach, t ∈ A idx.1
    · obtain ⟨idx₀, hidx₀, ht0⟩ := hex
      rw [Finset.sum_eq_single idx₀
        (fun j _ hjne ↦ by
          have hnot : t ∉ A j.1 := fun htj ↦
            hjne (Subtype.ext (by_contra fun hne ↦ Set.disjoint_left.mp (hAdisj hne) htj ht0))
          simp [Set.indicator_of_notMem hnot])
        (fun hmem ↦ (hmem hidx₀).elim), Set.indicator_of_mem ht0, mul_one]
      dsimp [sgn]; split_ifs <;> norm_num
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (hex j hj)], abs_zero]
      exact zero_le_one
  have hsum_abs : ∑ idx ∈ Spos.attach, |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| ≤ ‖Φ‖ := by
    have heq : ∑ idx ∈ Spos.attach, |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| = Φ g := by
      dsimp [g]; rw [map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    rw [heq]
    exact (le_abs_self (Φ g)).trans
      ((Φ.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg Φ) hg_norm))
  calc |∑ idx ∈ Spos.attach, ((ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ *
          Φ (lpTopIndicator α (A idx.1) (hAm idx.1))) *
            ν (lpTopMulIndicator α (A idx.1) (hAm idx.1) f)|
      ≤ ∑ idx ∈ Spos.attach, |((ν (lpTopIndicator α (A idx.1) (hAm idx.1)))⁻¹ *
          Φ (lpTopIndicator α (A idx.1) (hAm idx.1))) *
            ν (lpTopMulIndicator α (A idx.1) (hAm idx.1) f)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx ∈ Spos.attach, |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))| * ‖f‖ :=
        Finset.sum_le_sum fun idx _ ↦ hterm idx
    _ = (∑ idx ∈ Spos.attach, |Φ (lpTopIndicator α (A idx.1) (hAm idx.1))|) * ‖f‖ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ‖Φ‖ * ‖f‖ := mul_le_mul_of_nonneg_right hsum_abs (norm_nonneg f)

private theorem dualPartProj_fixed {α : IntervalEndpoint} {ι : Type*}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure)) (A : ι → Set α.Elem)
    (hAm : ∀ idx, MeasurableSet (A idx)) (hAdisj : Pairwise (Disjoint on A)) (Spos : Finset ι)
    (hSpos : ∀ idx ∈ Spos, 0 < ν (lpTopIndicator α (A idx) (hAm idx))) (c : ι → ℝ) :
    dualPartProj ν A hAm Spos hSpos
        (∑ idx ∈ Spos.attach, c idx.1 • restrictDual ν (A idx.1) (hAm idx.1)) =
      ∑ idx ∈ Spos.attach, c idx.1 • restrictDual ν (A idx.1) (hAm idx.1) := by
  dsimp [dualPartProj]
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx₀ _ ↦ ?_
  rw [map_smul, sum_apply]
  rw [Finset.sum_eq_single idx₀
    (fun idx _ hne ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, restrictDual_indicator]
      have hne' : idx₀.1 ≠ idx.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [lpTopIndicator_eq_zero_of_empty α (hAdisj hne').inter_eq, map_zero, mul_zero, zero_smul])
    (fun hmem ↦ (hmem (Finset.mem_attach _ _)).elim)]
  simp only [ContinuousLinearMap.smulRight_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, restrictDual_indicator, Set.inter_self]
  have hpos : 0 < ν (lpTopIndicator α (A idx₀.1) (hAm idx₀.1)) := hSpos idx₀.1 idx₀.2
  rw [inv_mul_cancel₀ hpos.ne', one_smul]

private theorem sum_restrictDual_partition {α : IntervalEndpoint} {ι : Type*} [Fintype ι]
    (A : ι → Set α.Elem) (hAm : ∀ idx, MeasurableSet (A idx))
    (hAdisj : Pairwise (Disjoint on A)) (hAuniv : ⋃ idx, A idx = Set.univ)
    (σ : StrongDual ℝ (Lp ℝ ⊤ α.measure)) :
    ∑ idx : ι, restrictDual σ (A idx) (hAm idx) = σ := by
  classical
  ext f; simp only [sum_apply, restrictDual_apply, ← map_sum]
  congr 1; apply Lp.ext
  have hsum_fn : ((∑ idx : ι, lpTopMulIndicator α (A idx) (hAm idx) f :
      Lp ℝ ⊤ α.measure) : α.Elem → ℝ) =ᵐ[α.measure]
      fun t ↦ ∑ idx : ι, (A idx).indicator (f : α.Elem → ℝ) t :=
    coeFn_finset_sum_lpTop _ _ _ fun idx _ ↦ lpTopMulIndicator_coeFn α (A idx) (hAm idx) f
  filter_upwards [hsum_fn] with t ht
  rw [ht]
  obtain ⟨idx₀, hidx₀⟩ := mem_iUnion.mp (hAuniv.symm ▸ mem_univ t)
  rw [Finset.sum_eq_single idx₀
    (fun j _ hjne ↦ Set.indicator_of_notMem (fun htj ↦
      Set.disjoint_left.mp (hAdisj hjne) htj hidx₀) _)
    (fun hmem ↦ (hmem (Finset.mem_univ idx₀)).elim), Set.indicator_of_mem hidx₀]

private theorem sum_lpTopIndicator_partition {α : IntervalEndpoint} {ι : Type*} [Fintype ι]
    (A : ι → Set α.Elem) (hAm : ∀ idx, MeasurableSet (A idx))
    (hAdisj : Pairwise (Disjoint on A)) (hAuniv : ⋃ idx, A idx = Set.univ) :
    ∑ idx : ι, lpTopIndicator α (A idx) (hAm idx) = lpTopOne α := by
  classical
  apply Lp.ext
  have hsum_fn : ((∑ idx : ι, lpTopIndicator α (A idx) (hAm idx) :
      Lp ℝ ⊤ α.measure) : α.Elem → ℝ) =ᵐ[α.measure]
      fun t ↦ ∑ idx : ι, (A idx).indicator (fun _ : α.Elem ↦ (1 : ℝ)) t :=
    coeFn_finset_sum_lpTop _ _ _ fun idx _ ↦ lpTopIndicator_coeFn α (A idx) (hAm idx)
  filter_upwards [hsum_fn, lpTopOne_coeFn α] with t ht h1
  rw [ht, h1]
  obtain ⟨idx₀, hidx₀⟩ := mem_iUnion.mp (hAuniv.symm ▸ mem_univ t)
  rw [Finset.sum_eq_single idx₀
    (fun j _ hjne ↦ Set.indicator_of_notMem (fun htj ↦
      Set.disjoint_left.mp (hAdisj hjne) htj hidx₀) _)
    (fun hmem ↦ (hmem (Finset.mem_univ idx₀)).elim), Set.indicator_of_mem hidx₀]

private theorem dualPartProj_approx_bound {α : IntervalEndpoint} {N M : ℕ}
    (ν : StrongDual ℝ (Lp ℝ ⊤ α.measure))
    (hν_nonneg : ∀ f : Lp ℝ ⊤ α.measure, (∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) → 0 ≤ ν f)
    (Λ : Fin N → StrongDual ℝ (Lp ℝ ⊤ α.measure))
    (hdom : ∀ k (B : Set α.Elem) (hBm : MeasurableSet B),
      |Λ k (lpTopIndicator α B hBm)| ≤ ν (lpTopIndicator α B hBm))
    (P_atom : Fin N → Fin (M + 1) → Set α.Elem)
    (hP_m : ∀ k j, MeasurableSet (P_atom k j))
    (hP_disj : ∀ k, Pairwise (Disjoint on P_atom k))
    (hP_univ : ∀ k, ⋃ j, P_atom k j = Set.univ)
    (P_coeff : Fin N → Fin (M + 1) → ℝ)
    {θ η δ : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    (hP_bd : ∀ k j (D : Set α.Elem) (hDm : MeasurableSet D), D ⊆ P_atom k j →
      |Λ k (lpTopIndicator α D hDm) - P_coeff k j * ν (lpTopIndicator α D hDm)| ≤
        θ * ν (lpTopIndicator α D hDm) + η)
    (hsum_bd : 2 * θ * ν (lpTopOne α) + 2 * η * ((M + 1 : ℕ) ^ N : ℝ) ≤ δ / 2) :
    ∃ (A : (Fin N → Fin (M + 1)) → Set α.Elem) (hAm : ∀ idx, MeasurableSet (A idx))
      (Spos : Finset (Fin N → Fin (M + 1)))
      (hSpos : ∀ idx ∈ Spos, 0 < ν (lpTopIndicator α (A idx) (hAm idx))),
      (dualPartProj ν A hAm Spos hSpos).toLinearMap.HasFiniteRange ∧
      ‖dualPartProj ν A hAm Spos hSpos‖ ≤ 1 ∧
      ∀ k : Fin N, ‖dualPartProj ν A hAm Spos hSpos (Λ k) - Λ k‖ ≤ δ := by
  classical
  let ι := Fin N → Fin (M + 1)
  let A (idx : ι) : Set α.Elem := ⋂ k : Fin N, P_atom k (idx k)
  have hAm (idx : ι) : MeasurableSet (A idx) := MeasurableSet.iInter fun k ↦ hP_m k (idx k)
  have hAdisj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    exact Set.disjoint_left.mpr fun t hti htj ↦
      Set.disjoint_left.mp (hP_disj k hk) (mem_iInter.mp hti k) (mem_iInter.mp htj k)
  have hAuniv : ⋃ idx : ι, A idx = Set.univ := by
    ext t; simp only [mem_iUnion, mem_univ, iff_true, A, mem_iInter]
    choose idx hidx using fun k ↦ mem_iUnion.mp ((hP_univ k).symm ▸ mem_univ t)
    exact ⟨idx, hidx⟩
  let Spos : Finset ι := Finset.univ.filter fun idx ↦ 0 < ν (lpTopIndicator α (A idx) (hAm idx))
  have hSpos : ∀ idx ∈ Spos, 0 < ν (lpTopIndicator α (A idx) (hAm idx)) :=
    fun _ hidx ↦ (Finset.mem_filter.mp hidx).2
  let P := dualPartProj ν A hAm Spos hSpos
  have hP_fin : P.toLinearMap.HasFiniteRange := hasFiniteRange_dualPartProj ν A hAm Spos hSpos
  have hP_norm : ‖P‖ ≤ 1 := norm_dualPartProj_le ν hν_nonneg A hAm hAdisj Spos hSpos
  refine ⟨A, hAm, Spos, hSpos, hP_fin, hP_norm, fun k ↦ ?_⟩
  let Ψ : StrongDual ℝ (Lp ℝ ⊤ α.measure) :=
    ∑ idx ∈ Spos.attach, (P_coeff k (idx.1 k)) • restrictDual ν (A idx.1) (hAm idx.1)
  have hP_Ψ : P (Λ k) - Λ k = P (Λ k - Ψ) + (Ψ - Λ k) := by
    have hfix : P Ψ = Ψ :=
      dualPartProj_fixed ν A hAm hAdisj Spos hSpos fun idx ↦ P_coeff k (idx k)
    rw [map_sub, hfix]; abel
  have hΨ_err : ‖Ψ - Λ k‖ ≤ δ / 2 := by
    have hΨ_sum : Ψ =
        ∑ idx : ι, (if idx ∈ Spos then P_coeff k (idx k) else 0) •
          restrictDual ν (A idx) (hAm idx) := by
      dsimp [Ψ]
      rw [Finset.sum_attach Spos (fun idx ↦ P_coeff k (idx k) • restrictDual ν (A idx) (hAm idx))]
      trans ∑ idx : ι, (if idx ∈ Spos then
          P_coeff k (idx k) • restrictDual ν (A idx) (hAm idx) else 0)
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        split_ifs <;> simp
    have hdiff : Ψ - Λ k = ∑ idx : ι,
        ((if idx ∈ Spos then P_coeff k (idx k) else 0) •
          restrictDual ν (A idx) (hAm idx) - restrictDual (Λ k) (A idx) (hAm idx)) := by
      rw [hΨ_sum]
      conv_lhs => rw [← sum_restrictDual_partition A hAm hAdisj hAuniv (Λ k)]
      rw [← Finset.sum_sub_distrib]
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le (idx : ι) :
        ‖(if idx ∈ Spos then P_coeff k (idx k) else 0) • restrictDual ν (A idx) (hAm idx) -
          restrictDual (Λ k) (A idx) (hAm idx)‖ ≤
          2 * θ * ν (lpTopIndicator α (A idx) (hAm idx)) + 2 * η := by
      by_cases hidx : idx ∈ Spos
      · simp only [hidx, ↓reduceIte]
        have hsub_eq : P_coeff k (idx k) • restrictDual ν (A idx) (hAm idx) -
            restrictDual (Λ k) (A idx) (hAm idx) =
            restrictDual (P_coeff k (idx k) • ν - Λ k) (A idx) (hAm idx) := by
          ext f; simp [restrictDual_apply]
        rw [hsub_eq]
        refine norm_restrictDual_sub_le ν (P_coeff k (idx k) • ν - Λ k) hν_nonneg
          (hAm idx) hθ.le hη.le fun B hBm hB ↦ ?_
        rw [sub_apply, smul_apply, smul_eq_mul, abs_sub_comm]
        exact hP_bd k (idx k) B hBm (hB.trans (Set.iInter_subset _ k))
      · simp only [hidx, ↓reduceIte, zero_smul, zero_sub, norm_neg]
        have hν0 : ν (lpTopIndicator α (A idx) (hAm idx)) = 0 := by
          have hle0 := not_lt.mp fun hpos ↦ hidx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
          have hnn := hν_nonneg _ ((lpTopIndicator_coeFn α (A idx) (hAm idx)).mono fun t ht ↦ by
            rw [ht]; by_cases hmem : t ∈ A idx <;> simp [hmem])
          exact le_antisymm hle0 hnn
        have hbd0 : ‖restrictDual (Λ k) (A idx) (hAm idx)‖ ≤ 0 := by
          have h1 := norm_restrictDual_sub_le ν (Λ k) hν_nonneg (hAm idx)
            zero_le_one le_rfl fun B hBm _ ↦ by
              rw [add_zero, one_mul]; exact hdom k B hBm
          simpa [hν0] using h1
        exact hbd0.trans (by simp [hν0, hη.le])
    have hcard : (Fintype.card ι : ℝ) = ((M + 1 : ℕ) ^ N : ℝ) := by
      simp [ι]
    calc ∑ idx : ι, ‖(if idx ∈ Spos then P_coeff k (idx k) else 0) •
            restrictDual ν (A idx) (hAm idx) - restrictDual (Λ k) (A idx) (hAm idx)‖
        ≤ ∑ idx : ι, (2 * θ * ν (lpTopIndicator α (A idx) (hAm idx)) + 2 * η) :=
          Finset.sum_le_sum fun idx _ ↦ hterm_le idx
      _ = 2 * θ * (∑ idx : ι, ν (lpTopIndicator α (A idx) (hAm idx))) +
            2 * η * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]; ring
      _ = 2 * θ * ν (lpTopOne α) + 2 * η * ((M + 1 : ℕ) ^ N : ℝ) := by
          rw [← map_sum, sum_lpTopIndicator_partition A hAm hAdisj hAuniv, hcard]
      _ ≤ δ / 2 := hsum_bd
  calc ‖P (Λ k) - Λ k‖ = ‖P (Λ k - Ψ) + (Ψ - Λ k)‖ := by rw [hP_Ψ]
    _ ≤ ‖P (Λ k - Ψ)‖ + ‖Ψ - Λ k‖ := norm_add_le _ _
    _ ≤ ‖P‖ * ‖Λ k - Ψ‖ + ‖Ψ - Λ k‖ := add_le_add (P.le_opNorm _) le_rfl
    _ ≤ 1 * ‖Ψ - Λ k‖ + ‖Ψ - Λ k‖ := by
        rw [norm_sub_rev (Λ k) Ψ]
        exact add_le_add (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)) le_rfl
    _ ≤ 1 * (δ / 2) + δ / 2 := by linarith
    _ = δ := by ring

/-- `StrongDual ℝ (Lp ℝ ⊤ α.measure)` has the metric approximation property on $I = [0, \alpha)$. -/
theorem hasMetricApproximationProperty_strongDual_lp_top (α : IntervalEndpoint) :
    TauCeti.HasMetricApproximationProperty ℝ (StrongDual ℝ (Lp ℝ ⊤ α.measure)) := by
  rw [TauCeti.hasMetricApproximationProperty_iff, TauCeti.hasBoundedApproximationPropertyWith_iff]
  intro K hK ε hε
  rcases eq_empty_or_nonempty K with rfl | _
  · exact ⟨0, by simp, by simp, fun _ h ↦ False.elim h⟩
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨tK, hcov⟩ := hK.elim_finite_subcover
    (fun y : K ↦ Metric.ball (y : StrongDual ℝ (Lp ℝ ⊤ α.measure)) δ)
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩
  let N : ℕ := tK.card
  let Λ : Fin N → StrongDual ℝ (Lp ℝ ⊤ α.measure) :=
    fun k ↦ ((tK.equivFin.symm k : K) : StrongDual ℝ (Lp ℝ ⊤ α.measure))
  have hnet : ∀ x ∈ K, ∃ k : Fin N, ‖x - Λ k‖ < δ := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    refine ⟨tK.equivFin ⟨y, hy⟩, ?_⟩
    simpa [Λ, dist_eq_norm] using hxy
  let ν : StrongDual ℝ (Lp ℝ ⊤ α.measure) := ∑ k : Fin N, absDual (Λ k)
  have hν_nonneg (f : Lp ℝ ⊤ α.measure)
      (hf : ∀ᵐ t ∂α.measure, 0 ≤ (f : α.Elem → ℝ) t) : 0 ≤ ν f := by
    dsimp [ν]; simp only [sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ (absDual_apply_nonneg (Λ k) hf).2
  have hdom (k : Fin N) (B : Set α.Elem) (hBm : MeasurableSet B) :
      |Λ k (lpTopIndicator α B hBm)| ≤ ν (lpTopIndicator α B hBm) := by
    have hB_abs : lpTopAbs (lpTopIndicator α B hBm) = lpTopIndicator α B hBm := by
      apply Lp.ext
      filter_upwards [lpTopAbs_coeFn (lpTopIndicator α B hBm),
        lpTopIndicator_coeFn α B hBm] with t h1 h2
      rw [h1, h2]; by_cases ht : t ∈ B <;> simp [ht]
    have hk1 : |Λ k (lpTopIndicator α B hBm)| ≤ absDual (Λ k) (lpTopIndicator α B hBm) := by
      simpa [hB_abs] using abs_apply_le_absDual (Λ k) (lpTopIndicator α B hBm)
    dsimp [ν]; simp only [sum_apply]
    exact hk1.trans (Finset.single_le_sum (fun j _ ↦
      (absDual_apply_nonneg (Λ j) ((lpTopIndicator_coeFn α B hBm).mono fun t ht ↦ by
        rw [ht]; by_cases hmem : t ∈ B <;> simp [hmem])).2) (Finset.mem_univ k))
  let ν1 : ℝ := ν (lpTopOne α)
  have hν1_nn : 0 ≤ ν1 := hν_nonneg (lpTopOne α) ((lpTopOne_coeFn α).mono fun _ h ↦ by simp [h])
  let θ : ℝ := ε / (24 * (ν1 + 1))
  have hθ : 0 < θ := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hθ
  let M : ℕ := M₀ + 1
  have hM_ge : 1 ≤ M := by omega
  have hM_inv : 1 / (M : ℝ) ≤ θ := by
    simpa [M] using hM₀.le
  let η : ℝ := ε / (24 * ((M + 1 : ℕ) ^ N : ℝ))
  have hη : 0 < η := by positivity
  choose patoms prem hpat_m hrem_m hpat_disj hpat_rem hpat_univ hpat_bd hrem_bd using
    fun k : Fin N ↦ buildGreedyPartition_exists ν (Λ k) (hdom k) M hM_ge η hη M
  let P_atom (k : Fin N) (j : Fin (M + 1)) : Set α.Elem :=
    Fin.lastCases (prem k) (patoms k) j
  have hP_m (k : Fin N) (j : Fin (M + 1)) : MeasurableSet (P_atom k j) := by
    induction j using Fin.lastCases with
    | last => simpa [P_atom] using hrem_m k
    | cast i => simpa [P_atom] using hpat_m k i
  have hP_disj (k : Fin N) : Pairwise (Disjoint on P_atom k) := fun i j hij ↦ by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j' =>
        change Disjoint (P_atom k (Fin.last M)) (P_atom k j'.castSucc)
        dsimp only [P_atom]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (hpat_rem k j').symm
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        change Disjoint (P_atom k i'.castSucc) (P_atom k (Fin.last M))
        dsimp only [P_atom]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact hpat_rem k i'
      | cast j' =>
        have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
        change Disjoint (P_atom k i'.castSucc) (P_atom k j'.castSucc)
        dsimp only [P_atom]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hpat_disj k hne
  have hP_univ (k : Fin N) : ⋃ j : Fin (M + 1), P_atom k j = Set.univ := by
    ext t; simp only [mem_iUnion, mem_univ, iff_true, Fin.exists_fin_succ',
      P_atom, Fin.lastCases_last, Fin.lastCases_castSucc]
    have ht : t ∈ (⋃ i : Fin M, patoms k i) ∪ prem k := (hpat_univ k) ▸ mem_univ t
    rcases ht with htA | htR
    · obtain ⟨i, hi⟩ := mem_iUnion.mp htA; exact Or.inl ⟨i, hi⟩
    · exact Or.inr htR
  let P_coeff (k : Fin N) (j : Fin (M + 1)) : ℝ :=
    Fin.lastCases 1 (fun i : Fin M ↦ -1 + (2 * (i.1 : ℝ) + 1) / M) j
  have hP_bd (k : Fin N) (j : Fin (M + 1)) (D : Set α.Elem) (hDm : MeasurableSet D)
      (hD : D ⊆ P_atom k j) :
      |Λ k (lpTopIndicator α D hDm) - P_coeff k j * ν (lpTopIndicator α D hDm)| ≤
        θ * ν (lpTopIndicator α D hDm) + η := by
    refine Fin.lastCases (fun hD' ↦ ?_) (fun i hD' ↦ ?_) j hD
    · simp only [P_atom, P_coeff, Fin.lastCases_last] at hD' ⊢
      have h1 := hrem_bd k D hDm hD'
      have h2 := abs_le.mp (hdom k D hDm)
      have hM_div : (-1 + 2 * (M : ℝ) / M) = 1 := by
        have hMpos : (M : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [hM_div] at h1
      have hν_nn : 0 ≤ ν (lpTopIndicator α D hDm) :=
        hν_nonneg _ ((lpTopIndicator_coeFn α D hDm).mono fun t ht ↦ by
          rw [ht]; by_cases hmem : t ∈ D <;> simp [hmem])
      rw [abs_le]; constructor <;> linarith [mul_nonneg hθ.le hν_nn]
    · simp only [P_atom, P_coeff, Fin.lastCases_castSucc] at hD' ⊢
      have h1 := hpat_bd k i D hDm hD'
      have hν_nn : 0 ≤ ν (lpTopIndicator α D hDm) :=
        hν_nonneg _ ((lpTopIndicator_coeFn α D hDm).mono fun t ht ↦ by
          rw [ht]; by_cases hmem : t ∈ D <;> simp [hmem])
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hM_inv hν_nn) le_rfl)
  have hsum_bd : 2 * θ * ν (lpTopOne α) + 2 * η * ((M + 1 : ℕ) ^ N : ℝ) ≤ δ / 2 := by
    have hpow_ne : ((M + 1 : ℕ) ^ N : ℝ) ≠ 0 := by positivity
    have hν_ne : ν1 + 1 ≠ 0 := by linarith
    calc 2 * θ * ν (lpTopOne α) + 2 * η * ((M + 1 : ℕ) ^ N : ℝ)
        ≤ 2 * (ε / (24 * (ν1 + 1)) * (ν1 + 1)) +
            2 * (ε / (24 * ((M + 1 : ℕ) ^ N : ℝ))) * ((M + 1 : ℕ) ^ N : ℝ) := by
          refine add_le_add ?_ le_rfl
          have h1 : ν (lpTopOne α) ≤ ν1 + 1 := by change ν1 ≤ ν1 + 1; linarith
          have h2 : θ * ν (lpTopOne α) ≤ ε / (24 * (ν1 + 1)) * (ν1 + 1) :=
            mul_le_mul_of_nonneg_left h1 hθ.le
          linarith
      _ = δ / 2 := by
          dsimp [δ, η]
          field_simp; ring
  obtain ⟨A, hAm, Spos, hSpos, hP_fin, hP_norm, hP_approx⟩ :=
    dualPartProj_approx_bound ν hν_nonneg Λ hdom P_atom hP_m hP_disj hP_univ P_coeff hθ hη
      hP_bd hsum_bd
  let P := dualPartProj ν A hAm Spos hSpos
  refine ⟨P, hP_fin, by exact_mod_cast hP_norm, fun Λ₀ hΛ₀ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hnet Λ₀ hΛ₀
  calc ‖P Λ₀ - Λ₀‖
      = ‖P (Λ₀ - Λ k) + (P (Λ k) - Λ k) + (Λ k - Λ₀)‖ := by congr 1; rw [map_sub]; abel
    _ ≤ ‖P (Λ₀ - Λ k)‖ + ‖P (Λ k) - Λ k‖ + ‖Λ k - Λ₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖P‖ * ‖Λ₀ - Λ k‖ + δ + ‖Λ₀ - Λ k‖ := by
        rw [norm_sub_rev (Λ k) Λ₀]
        exact add_le_add (add_le_add (P.le_opNorm _) (hP_approx k)) le_rfl
    _ ≤ 1 * ‖Λ₀ - Λ k‖ + δ + ‖Λ₀ - Λ k‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)) le_rfl) le_rfl
    _ < 1 * δ + δ + δ := by linarith
    _ = ε := by dsimp [δ]; ring

end LInfinityDualMAP

end Papers.arxiv_2112_00349
