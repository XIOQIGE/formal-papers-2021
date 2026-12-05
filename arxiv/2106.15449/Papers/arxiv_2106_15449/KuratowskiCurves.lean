module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.WeakStarCurves
public import Mathlib.Topology.MetricSpace.Kuratowski
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Kuratowski Embeddings and Non-Separability of Weak-$*$ Derivatives Along $\kappa(X)$

Formalizes the isometric Kuratowski embeddings of metric spaces into `ℓ^∞(X, ℝ)` and of separable
metric spaces into `ℓ^∞(ℕ, ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`, together with the
theorem that any non-constant absolutely continuous curve valued in the Kuratowski image of a
metric space has a weak-$*$ derivative that is not essentially separably valued, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15449.kuratowskiBoundedEmbedding`,
  `Papers.arxiv_2106_15449.isometry_kuratowskiBoundedEmbedding`.
- `Papers.arxiv_2106_15449.ellOneNat`, `Papers.arxiv_2106_15449.ellInftyDualEquiv`,
  `Papers.arxiv_2106_15449.kuratowskiDualEmbedding`,
  `Papers.arxiv_2106_15449.isometry_kuratowskiDualEmbedding`.
- `Papers.arxiv_2106_15449.seqKuratowskiEmbedding`,
  `Papers.arxiv_2106_15449.seqKuratowskiDualEmbedding`,
  `Papers.arxiv_2106_15449.isometry_seqKuratowskiEmbedding`,
  `Papers.arxiv_2106_15449.isometry_seqKuratowskiDualEmbedding`.
- `Papers.arxiv_2106_15449.not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding`,
  `Papers.arxiv_2106_15449.not_isEssentiallySeparablyValuedOn_of_seqKuratowskiDualEmbedding`,
  `Papers.arxiv_2106_15449.not_isEssentiallySeparablyValuedOn_ellInfty_of_kuratowski`.

## Source correspondence

Corresponds to Section 4.1 (Example 4.1 and Example 4.3 at lines 498–508 and
519–522) and Section 4.2 (Lemma 4.4 at lines 532–604) of `main.tex` (`arXiv:2106.15449v1`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Interval lp NNReal

namespace Papers.arxiv_2106_15449

/-! ### 1. Kuratowski embeddings into `ℓ^∞(X, ℝ)` and `StrongDual ℝ ℓ¹(ℕ)` -/

section KuratowskiEmbeddings

/-- The bounded-function Kuratowski embedding `z ↦ (w ↦ d(z, w) - d(w, z₀))` of a metric space `X`
into `ℓ^∞(X, ℝ)` with basepoint `z₀ : X`. -/
def kuratowskiBoundedEmbedding {X : Type*} [MetricSpace X] (z₀ z : X) : ℓ^∞(X, ℝ) :=
  ⟨fun w ↦ dist z w - dist w z₀, by
    refine memℓp_infty ⟨dist z z₀, ?_⟩
    rintro _ ⟨w, rfl⟩
    simpa only [Real.norm_eq_abs, dist_comm w z₀] using abs_dist_sub_le z z₀ w⟩

theorem kuratowskiBoundedEmbedding_def {X : Type*} [MetricSpace X] (z₀ z : X) :
    (kuratowskiBoundedEmbedding z₀ z : X → ℝ) = fun w ↦ dist z w - dist w z₀ := by rfl

@[simp, grind =]
theorem kuratowskiBoundedEmbedding_apply {X : Type*} [MetricSpace X] (z₀ z w : X) :
    kuratowskiBoundedEmbedding z₀ z w = dist z w - dist w z₀ := by rfl

/-- For every basepoint `z₀ : X`, `kuratowskiBoundedEmbedding z₀ : X → ℓ^∞(X, ℝ)` is an isometric
embedding. -/
theorem isometry_kuratowskiBoundedEmbedding {X : Type*} [MetricSpace X] (z₀ : X) :
    Isometry (kuratowskiBoundedEmbedding z₀) := by
  refine Isometry.of_dist_eq fun z z' ↦ le_antisymm ?_ ?_
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le dist_nonneg fun w ↦ ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, kuratowskiBoundedEmbedding_apply,
      sub_sub_sub_cancel_right, Real.norm_eq_abs]
    exact abs_dist_sub_le z z' w
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (kuratowskiBoundedEmbedding z₀ z - kuratowskiBoundedEmbedding z₀ z') z'
    simpa only [lp.coeFn_sub, Pi.sub_apply, kuratowskiBoundedEmbedding_apply, dist_self, zero_sub,
      sub_neg_eq_add, sub_add_cancel, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      ← dist_eq_norm] using h

/-- The real sequence space `ℓ¹(ℕ) = lp (fun _ : ℕ ↦ ℝ) 1`. -/
abbrev ellOneNat : Type := lp (fun _ : ℕ ↦ ℝ) 1

/-- Scoped separability instance for `lp (fun _ : ℕ ↦ ℝ) 1`. -/
scoped instance instSeparableSpaceLpOneNat : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
  lp.separableSpace (by simp)

/-- The sequence space `lp (fun _ : ℕ ↦ ℝ) 1` is separable. -/
theorem separableSpace_lp_one_nat : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
  instSeparableSpaceLpOneNat

/-- Canonical linear isometry equivalence `ℓ^∞(ℕ, ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
def ellInftyDualEquiv : ℓ^∞(ℕ, ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  lp.dualEquiv ℝ ℕ ∞ 1 (by simp)

theorem ellInftyDualEquiv_def :
    ellInftyDualEquiv = lp.dualEquiv ℝ ℕ ∞ 1 (by simp) := by rfl

@[simp, grind =]
theorem ellInftyDualEquiv_apply_single (a : ℓ^∞(ℕ, ℝ)) (i : ℕ) :
    ellInftyDualEquiv a (lp.single 1 i 1) = a i := by
  rw [ellInftyDualEquiv_def, lp.dualEquiv_apply_single, mul_one]

@[simp, grind =]
theorem ellInftyDualEquiv_symm_apply (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) (i : ℕ) :
    ellInftyDualEquiv.symm f i = f (lp.single 1 i 1) := by
  rw [ellInftyDualEquiv_def, lp.dualEquiv_symm_apply]

/-- Kuratowski map associated to a sequence `z : ℕ → X`, viewed in the dual space
`StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` via `ellInftyDualEquiv`. -/
def kuratowskiDualEmbedding {X : Type*} [MetricSpace X] (z : ℕ → X) (x : X) :
    StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  ellInftyDualEquiv (KuratowskiEmbedding.embeddingOfSubset z x)

theorem kuratowskiDualEmbedding_def {X : Type*} [MetricSpace X] (z : ℕ → X) :
    kuratowskiDualEmbedding z =
      fun x ↦ ellInftyDualEquiv (KuratowskiEmbedding.embeddingOfSubset z x) := by rfl

theorem kuratowskiDualEmbedding_apply {X : Type*} [MetricSpace X] (z : ℕ → X) (x : X) :
    kuratowskiDualEmbedding z x =
      ellInftyDualEquiv (KuratowskiEmbedding.embeddingOfSubset z x) := by rfl

@[simp, grind =]
theorem kuratowskiDualEmbedding_apply_single {X : Type*} [MetricSpace X] (z : ℕ → X) (x : X)
    (i : ℕ) :
    kuratowskiDualEmbedding z x (lp.single 1 i 1) = dist x (z i) - dist (z 0) (z i) := by
  rw [kuratowskiDualEmbedding_apply, ellInftyDualEquiv_apply_single,
    KuratowskiEmbedding.embeddingOfSubset_coe]

/-- When `z : ℕ → X` has dense range, `kuratowskiDualEmbedding z` is an isometric embedding into
`StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem isometry_kuratowskiDualEmbedding {X : Type*} [MetricSpace X] {z : ℕ → X}
    (hz : DenseRange z) : Isometry (kuratowskiDualEmbedding z) :=
  ellInftyDualEquiv.isometry.comp (KuratowskiEmbedding.embeddingOfSubset_isometry z hz)

/-- Canonical Kuratowski embedding of a separable metric space `X` into `ℓ^∞(ℕ, ℝ)` built from
`TopologicalSpace.denseSeq X` when `X` is nonempty, preserving explicit distance coordinates. -/
def seqKuratowskiEmbedding (X : Type*) [MetricSpace X] [SeparableSpace X] : X → ℓ^∞(ℕ, ℝ) := by
  classical
  exact if h : Nonempty X then
    have := h
    KuratowskiEmbedding.embeddingOfSubset (TopologicalSpace.denseSeq X)
  else fun x ↦ False.elim (h ⟨x⟩)

theorem seqKuratowskiEmbedding_def (X : Type*) [MetricSpace X] [SeparableSpace X] :
    seqKuratowskiEmbedding X =
      by
        classical
        exact if h : Nonempty X then
          have := h
          KuratowskiEmbedding.embeddingOfSubset (TopologicalSpace.denseSeq X)
        else fun x ↦ False.elim (h ⟨x⟩) := by rfl

theorem seqKuratowskiEmbedding_eq_embeddingOfSubset {X : Type*} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] :
    seqKuratowskiEmbedding X =
      KuratowskiEmbedding.embeddingOfSubset (TopologicalSpace.denseSeq X) := by
  rw [seqKuratowskiEmbedding_def]; split_ifs; rfl

@[simp, grind =]
theorem seqKuratowskiEmbedding_apply_of_nonempty {X : Type*} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (x : X) (i : ℕ) :
    seqKuratowskiEmbedding X x i =
      dist x (TopologicalSpace.denseSeq X i) -
        dist (TopologicalSpace.denseSeq X 0) (TopologicalSpace.denseSeq X i) := by
  rw [seqKuratowskiEmbedding_eq_embeddingOfSubset, KuratowskiEmbedding.embeddingOfSubset_coe]

/-- Canonical Kuratowski embedding of a separable metric space `X` into
`StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
def seqKuratowskiDualEmbedding (X : Type*) [MetricSpace X] [SeparableSpace X] :
    X → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  fun x ↦ ellInftyDualEquiv (seqKuratowskiEmbedding X x)

theorem seqKuratowskiDualEmbedding_def (X : Type*) [MetricSpace X] [SeparableSpace X] :
    seqKuratowskiDualEmbedding X = fun x ↦ ellInftyDualEquiv (seqKuratowskiEmbedding X x) := by rfl

@[simp, grind =]
theorem seqKuratowskiDualEmbedding_apply (X : Type*) [MetricSpace X] [SeparableSpace X] (x : X) :
    seqKuratowskiDualEmbedding X x = ellInftyDualEquiv (seqKuratowskiEmbedding X x) := by rfl

theorem seqKuratowskiDualEmbedding_eq_kuratowskiDualEmbedding {X : Type*} [MetricSpace X]
    [SeparableSpace X] [Nonempty X] :
    seqKuratowskiDualEmbedding X = kuratowskiDualEmbedding (TopologicalSpace.denseSeq X) := by
  ext x y
  rw [seqKuratowskiDualEmbedding_apply, seqKuratowskiEmbedding_eq_embeddingOfSubset,
    kuratowskiDualEmbedding_apply]

/-- `seqKuratowskiEmbedding X` is an isometric embedding for every separable metric space `X`. -/
theorem isometry_seqKuratowskiEmbedding (X : Type*) [MetricSpace X] [SeparableSpace X] :
    Isometry (seqKuratowskiEmbedding X) := by
  by_cases h : Nonempty X
  · rw [seqKuratowskiEmbedding_eq_embeddingOfSubset]
    exact KuratowskiEmbedding.embeddingOfSubset_isometry _ (TopologicalSpace.denseRange_denseSeq X)
  · intro x
    exact False.elim (h ⟨x⟩)

/-- `seqKuratowskiDualEmbedding X` is an isometric embedding for every separable metric space
`X`. -/
theorem isometry_seqKuratowskiDualEmbedding (X : Type*) [MetricSpace X] [SeparableSpace X] :
    Isometry (seqKuratowskiDualEmbedding X) :=
  ellInftyDualEquiv.isometry.comp (isometry_seqKuratowskiEmbedding X)

end KuratowskiEmbeddings

/-! ### 2. Non-separability of weak-$*$ derivatives along $\kappa(X)$ -/

section NonSeparableWeakStarDeriv

private lemma volume_image_eq_zero_of_absolutelyContinuousOnInterval {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {N : Set ℝ} (hNs : N ⊆ uIcc a b)
    (hN0 : volume N = 0) :
    volume (f '' N) = 0 := by
  classical
  let g : ℝ → ℝ := (uIcc a b).indicator (fun t ↦ |deriv f t|)
  have hg_int_on : IntegrableOn (fun t ↦ |deriv f t|) (uIcc a b) volume := by
    rw [uIcc, ← intervalIntegrable_iff_integrableOn_Icc_of_le (min_le_max (a := a) (b := b))]
    exact (hf.mono (by simp [uIcc])).intervalIntegrable_deriv.abs
  have hg : Integrable g volume := hg_int_on.integrable_indicator measurableSet_uIcc
  have hgnn : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) x
  have hG_sub : ∀ x y : ℝ, (∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t) =
      ∫ t in x..y, g t := fun x y ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (a := 0) (b := x)) (hg.intervalIntegrable (a := x) (b := y)),
      add_sub_cancel_left]
  let G : StieltjesFunction ℝ :=
    { toFun := fun x ↦ ∫ t in (0 : ℝ)..x, g t
      mono' := fun x y hxy ↦ by
        have hpos : 0 ≤ ∫ t in x..y, g t := intervalIntegral.integral_nonneg hxy fun t _ ↦ hgnn t
        dsimp; linarith [hG_sub x y]
      right_continuous' := fun x ↦ (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg.intervalIntegrable) 0).continuousWithinAt }
  have hfg : ∀ ⦃x y : ℝ⦄, x ∈ uIcc a b → y ∈ uIcc a b → x ≤ y →
      dist (f x) (f y) ≤ G y - G x := by
    intro x y hx hy hxy
    have hxy_sub : uIcc x y ⊆ uIcc a b := uIcc_subset_uIcc hx hy
    dsimp [G]
    rw [Real.dist_eq, abs_sub_comm, ← (hf.mono hxy_sub).integral_deriv_eq_sub, hG_sub]
    calc |∫ t in x..y, deriv f t|
        ≤ ∫ t in x..y, |deriv f t| := intervalIntegral.abs_integral_le_integral_abs hxy
      _ = ∫ t in x..y, g t := intervalIntegral.integral_congr fun t ht ↦
            (indicator_of_mem (hxy_sub ht) (fun t ↦ |deriv f t|)).symm
  have hlen : ∀ t : Set ℝ, volume (f '' (t ∩ uIcc a b)) ≤ G.length t := fun t ↦ by
    rw [G.length_eq]
    refine le_iInf fun c ↦ le_iInf fun d ↦ le_iInf fun hcd ↦ ?_
    have hbot : botSet (R := ℝ) = ∅ := by ext x; simp [botSet, not_isBot]
    rw [hbot, sdiff_empty] at hcd
    refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le ?_)
    rintro _ ⟨x, ⟨hxt, hxs⟩, rfl⟩ _ ⟨y, ⟨hyt, hys⟩, rfl⟩
    have hx : x ∈ Set.Ioc c d := hcd hxt
    have hy : y ∈ Set.Ioc c d := hcd hyt
    rcases le_total x y with hxy | hyx
    · exact (hfg hxs hys hxy).trans (sub_le_sub (G.mono hy.2) (G.mono hx.1.le))
    · exact (dist_comm _ _).trans_le
        ((hfg hys hxs hyx).trans (sub_le_sub (G.mono hx.2) (G.mono hy.1.le)))
  have houter : volume (f '' N) ≤ G.outer N := by
    rw [StieltjesFunction.outer, OuterMeasure.ofFunction_apply]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have hsub : f '' N ⊆ ⋃ i, f '' (t i ∩ uIcc a b) := by
      rintro _ ⟨x, hxN, rfl⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (ht hxN)
      exact mem_iUnion.mpr ⟨i, x, ⟨hxi, hNs hxN⟩, rfl⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    gcongr with i
    exact hlen (t i)
  let μG : Measure ℝ := G.outer.toMeasure
    ((BorelSpace.measurable_eq (α := ℝ)).symm ▸ G.borel_le_measurable)
  have : IsLocallyFiniteMeasure μG := ⟨fun x ↦ ⟨Set.Ioc (x - 1) (x + 1),
    Ioc_mem_nhds (by linarith) (by linarith), by
      rw [toMeasure_apply _ _ measurableSet_Ioc, G.outer_Ioc]
      exact ENNReal.ofReal_lt_top⟩⟩
  have hmeas : volume (f '' N) ≤ μG N := by
    rw [← μG.toOuterMeasure_apply, toMeasure_toOuterMeasure, G.outer_trim]
    exact houter
  have hG_eq : μG = volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    refine Measure.ext_of_Ioc _ _ fun c d hcd ↦ ?_
    rw [toMeasure_apply _ _ measurableSet_Ioc, G.outer_Ioc,
      withDensity_apply _ measurableSet_Ioc]
    dsimp [G]
    rw [hG_sub, intervalIntegral.integral_of_le hcd.le,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg.integrableOn
        (Eventually.of_forall hgnn)]
  rw [hG_eq, withDensity_absolutelyContinuous volume _ hN0, nonpos_iff_eq_zero] at hmeas
  exact hmeas

private lemma measure_ge_eighth_of_integral_ge_quarter {p q : ℝ} (hpq : p < q) {f d : ℝ → ℝ}
    (hd_meas : Measurable d) (hd_int : IntegrableOn d (Set.Ioo p q) volume)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo p q), d t = f t ∧ f t ≤ 1)
    (hint : (q - p) / 4 ≤ ∫ t in Set.Ioo p q, d t) :
    ENNReal.ofReal ((q - p) / 8) ≤ volume {t ∈ Set.Ioo p q | (1 / 8 : ℝ) ≤ f t} := by
  classical
  let J : Set ℝ := Set.Ioo p q
  let A : Set ℝ := {t ∈ J | (1 / 8 : ℝ) ≤ d t}
  have hAJ : A ⊆ J := fun _ ht ↦ ht.1
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioo.inter (measurableSet_Ici.preimage hd_meas)
  have hJ_fin : volume J ≠ ∞ := by simp [J]
  have hA_fin : volume A ≠ ∞ := ne_top_of_le_ne_top hJ_fin (measure_mono hAJ)
  have hbound : ∀ᵐ t ∂volume.restrict J,
      d t ≤ A.indicator (fun _ ↦ (1 : ℝ)) t + (1 / 8 : ℝ) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ⟨hdf, hf1⟩ htJ
    by_cases htA : t ∈ A
    · rw [indicator_of_mem htA]; linarith
    · have hlt : d t < 1 / 8 := not_le.1 fun hge ↦ htA ⟨htJ, hge⟩
      rw [indicator_of_notMem htA]; linarith
  have hind_int : IntegrableOn (A.indicator fun _ ↦ (1 : ℝ)) J volume :=
    (integrableOn_const hJ_fin).indicator hA_meas
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 8 : ℝ)) J volume :=
    integrableOn_const hJ_fin
  have hint_le : ∫ t in J, d t ≤ (volume A).toReal + (q - p) / 8 := by
    calc ∫ t in J, d t
        ≤ ∫ t in J, (A.indicator (fun _ ↦ (1 : ℝ)) t + (1 / 8 : ℝ)) :=
          integral_mono_ae hd_int (hind_int.add hconst_int) hbound
      _ = (∫ t in J, A.indicator (fun _ ↦ (1 : ℝ)) t) + ∫ _ in J, (1 / 8 : ℝ) :=
          integral_add hind_int hconst_int
      _ = (volume A).toReal + (q - p) / 8 := by
          rw [integral_indicator hA_meas, Measure.restrict_restrict hA_meas,
            inter_eq_left.2 hAJ, setIntegral_const, smul_eq_mul, mul_one,
            setIntegral_const, smul_eq_mul, Measure.real, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.2 hpq).le]
          ring
  have hvolA_ge : (q - p) / 8 ≤ (volume A).toReal := by linarith
  have hA_eq : ENNReal.ofReal ((q - p) / 8) ≤ volume A := by
    rw [← ENNReal.ofReal_toReal hA_fin]
    exact ENNReal.ofReal_le_ofReal hvolA_ge
  have hdiff_null : volume (A \ {t ∈ J | (1 / 8 : ℝ) ≤ f t}) = 0 := by
    have hae' : ∀ᵐ t ∂volume, t ∈ J → d t = f t ∧ f t ≤ 1 :=
      (ae_restrict_iff' measurableSet_Ioo).1 hae
    refine measure_mono_null (fun t ⟨⟨htJ, hdt⟩, hnot⟩ ↦ ?_) (ae_iff.1 hae')
    intro hall
    exact hnot ⟨htJ, (hall htJ).1 ▸ hdt⟩
  have hsub : A ⊆ {t ∈ J | (1 / 8 : ℝ) ≤ f t} ∪ (A \ {t ∈ J | (1 / 8 : ℝ) ≤ f t}) := by
    intro t htA
    by_cases ht : t ∈ {t ∈ J | (1 / 8 : ℝ) ≤ f t}
    · exact Or.inl ht
    · exact Or.inr ⟨htA, ht⟩
  calc ENNReal.ofReal ((q - p) / 8)
      ≤ volume A := hA_eq
    _ ≤ volume ({t ∈ J | (1 / 8 : ℝ) ≤ f t} ∪ (A \ {t ∈ J | (1 / 8 : ℝ) ≤ f t})) :=
        measure_mono hsub
    _ ≤ volume {t ∈ J | (1 / 8 : ℝ) ≤ f t} + volume (A \ {t ∈ J | (1 / 8 : ℝ) ≤ f t}) :=
        measure_union_le _ _
    _ = volume {t ∈ J | (1 / 8 : ℝ) ≤ f t} := by rw [hdiff_null, add_zero]

private lemma not_isEssentiallySeparablyValuedOn_weakStarDeriv_of_unitSpeed
    {X : Type*} [MetricSpace X] {x : ℕ → X} (hx : DenseRange x) {l : ℝ} (hl : 0 < l)
    {g : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hg_ac : AbsolutelyContinuousOnInterval g 0 l)
    (hg_range : ∀ u ∈ Set.Icc 0 l, g u ∈ Set.range (kuratowskiDualEmbedding x))
    (hg_var : ∀ u ∈ Set.Icc 0 l, variationOnFromTo g (Set.Icc 0 l) 0 u = u) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc 0 l) volume (weakStarDeriv g) := by
  intro hsep
  have hl0 : (0 : ℝ) ≤ l := hl.le
  have hE_nm : NullMeasurableSet (Set.Icc 0 l) volume := measurableSet_Icc.nullMeasurableSet
  have hasm : AEStronglyMeasurable (weakStarDeriv g) (volume.restrict (Set.Icc 0 l)) :=
    (aestronglyMeasurable_iff_isWeakStarMeasurableOn hE_nm hsep).2
      (isWeakStarMeasurableOn_weakStarDeriv hl0 hg_ac)
  have happ : ∀ᵐ u ∂volume.restrict (Set.Icc 0 l),
      IsApproxContinuousOnAt (Set.Icc 0 l) (weakStarDeriv g) u :=
    (aestronglyMeasurable_iff_ae_isApproxContinuousOnAt hE_nm hsep).1 hasm
  have hws : ∀ᵐ u ∂volume.restrict (Set.Icc 0 l), HasWeakStarDerivAt g (weakStarDeriv g u) u :=
    ae_hasWeakStarDerivAt_weakStarDeriv hl0 hg_ac
  have hmd := ae_norm_weakStarDeriv_eq_metricDerivative_and_deriv_length hl0 hg_ac hws
  have hsub_oo : volume.restrict (Set.Ioo 0 l) ≤ volume.restrict (Set.Icc 0 l) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have hae_oo : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 l),
      HasWeakStarDerivAt g (weakStarDeriv g u) u ∧
        Tendsto (fun h : ℝ ↦ ‖g (u + h) - g u‖ / |h|) (𝓝[≠] 0) (𝓝 1) ∧
        ‖weakStarDeriv g u‖ = 1 ∧
        IsApproxContinuousOnAt (Set.Icc 0 l) (weakStarDeriv g) u := by
    filter_upwards [hws.filter_mono (ae_mono hsub_oo), hmd.filter_mono (ae_mono hsub_oo),
      happ.filter_mono (ae_mono hsub_oo), ae_restrict_mem measurableSet_Ioo] with u hu_ws
      ⟨hu_tend, hu_norm⟩ hu_app hu_mem
    have hderiv_one : deriv (variationOnFromTo g (Set.Icc 0 l) 0) u = 1 := by
      have heq : variationOnFromTo g (Set.Icc 0 l) 0 =ᶠ[𝓝 u] id := by
        filter_upwards [Icc_mem_nhds hu_mem.1 hu_mem.2] with v hv
        exact hg_var v hv
      exact ((hasDerivAt_id u).congr_of_eventuallyEq heq).deriv
    have hnorm1 : ‖weakStarDeriv g u‖ = 1 := hu_norm.trans hderiv_one
    exact ⟨hu_ws, hnorm1 ▸ hu_tend, hnorm1, hu_app⟩
  have hvol_pos : volume (Set.Ioo 0 l) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.2 hl).ne'
  have hne : NeBot (ae (volume.restrict (Set.Ioo 0 l))) :=
    ae_neBot.2 fun hbot ↦ hvol_pos (by simpa using congrArg (fun μ : Measure ℝ ↦ μ univ) hbot)
  obtain ⟨t₀, ⟨_, ht₀_tend, _, ht₀_app⟩, ht₀_mem⟩ :=
    (hae_oo.and (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1
      (ht₀_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  let h₀ : ℝ := min δ (min t₀ (l - t₀))
  have hh₀_pos : 0 < h₀ := lt_min hδ_pos (lt_min ht₀_mem.1 (sub_pos.2 ht₀_mem.2))
  have hratio : ∀ h ∈ Set.Ioo 0 h₀, ENNReal.ofReal (1 / 16 : ℝ) ≤
      volume {y ∈ Metric.ball t₀ h ∩ Set.Icc 0 l | (1 / 8 : ℝ) ≤
        ‖weakStarDeriv g y - weakStarDeriv g t₀‖} / volume (Metric.ball t₀ h) := by
    rintro h ⟨hh0, hhh₀⟩
    have hh_δ : h < δ := hhh₀.trans_le (min_le_left _ _)
    have hh_t₀ : h < t₀ := hhh₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh_lt₀ : h < l - t₀ := hhh₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsub_pm : Set.Icc (t₀ - h) (t₀ + h) ⊆ Set.Ioo 0 l :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hstep_pos : (1 / 2 : ℝ) * h < ‖g (t₀ + h) - g t₀‖ := by
      have hq := hδ (by simpa [Real.dist_eq, abs_of_pos hh0] using hh_δ) hh0.ne'
      exact (lt_div_iff₀ (by simpa [abs_of_pos hh0] using hh0)).1
        (by simpa [abs_of_pos hh0] using hq)
    have hstep_neg : (1 / 2 : ℝ) * h < ‖g (t₀ - h) - g t₀‖ := by
      have hq := hδ (y := -h) (by simpa [Real.dist_eq, abs_of_pos hh0] using hh_δ)
        (neg_ne_zero.2 hh0.ne')
      exact (lt_div_iff₀ (by simpa [abs_of_pos hh0] using hh0)).1
        (by simpa [sub_eq_add_neg, abs_of_pos hh0] using hq)
    obtain ⟨z, hz⟩ := hg_range t₀ (Ioo_subset_Icc_self ht₀_mem)
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.1 (hx z) (h / 8) (by positivity)
    have hκ_dist : ‖kuratowskiDualEmbedding x (x i) - g t₀‖ ≤ h / 8 := by
      rw [← dist_eq_norm, ← hz, (isometry_kuratowskiDualEmbedding hx).dist_eq, dist_comm]
      exact hi.le
    let e_i : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 i 1
    have he_norm : ‖e_i‖ = 1 := by simp [e_i]
    have heval : ∀ u ∈ Set.Icc 0 l,
        g u e_i = ‖g u - kuratowskiDualEmbedding x (x i)‖ - dist (x 0) (x i) := by
      intro u hu
      obtain ⟨w, hw⟩ := hg_range u hu
      rw [← hw, kuratowskiDualEmbedding_apply_single,
        ← (isometry_kuratowskiDualEmbedding hx).dist_eq w (x i), dist_eq_norm]
    have hdiff_pos : h / 4 ≤ g (t₀ + h) e_i - g t₀ e_i := by
      rw [heval (t₀ + h) (Ioo_subset_Icc_self (hsub_pm ⟨by linarith, le_rfl⟩)),
        heval t₀ (Ioo_subset_Icc_self ht₀_mem)]
      have htri : ‖g (t₀ + h) - g t₀‖ ≤
          ‖g (t₀ + h) - kuratowskiDualEmbedding x (x i)‖ +
            ‖kuratowskiDualEmbedding x (x i) - g t₀‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (g (t₀ + h) - kuratowskiDualEmbedding x (x i))
            (kuratowskiDualEmbedding x (x i) - g t₀)
      have hrev : ‖g t₀ - kuratowskiDualEmbedding x (x i)‖ =
          ‖kuratowskiDualEmbedding x (x i) - g t₀‖ := norm_sub_rev _ _
      linarith
    have hdiff_neg : h / 4 ≤ g (t₀ - h) e_i - g t₀ e_i := by
      rw [heval (t₀ - h) (Ioo_subset_Icc_self (hsub_pm ⟨le_rfl, by linarith⟩)),
        heval t₀ (Ioo_subset_Icc_self ht₀_mem)]
      have htri : ‖g (t₀ - h) - g t₀‖ ≤
          ‖g (t₀ - h) - kuratowskiDualEmbedding x (x i)‖ +
            ‖kuratowskiDualEmbedding x (x i) - g t₀‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (g (t₀ - h) - kuratowskiDualEmbedding x (x i))
            (kuratowskiDualEmbedding x (x i) - g t₀)
      have hrev : ‖g t₀ - kuratowskiDualEmbedding x (x i)‖ =
          ‖kuratowskiDualEmbedding x (x i) - g t₀‖ := norm_sub_rev _ _
      linarith
    let gi : ℝ → ℝ := fun s ↦ g s e_i
    have hgi_ac : AbsolutelyContinuousOnInterval gi 0 l :=
      (ContinuousLinearMap.apply ℝ ℝ e_i).lipschitzWith.comp_absolutelyContinuousOnInterval hg_ac
    have hbad_ge : ENNReal.ofReal (h / 8) ≤ volume {y ∈ Metric.ball t₀ h ∩ Set.Icc 0 l |
        (1 / 8 : ℝ) ≤ ‖weakStarDeriv g y - weakStarDeriv g t₀‖} := by
      rcases le_total (weakStarDeriv g t₀ e_i) 0 with ht₀_le | ht₀_ge
      · have hgi_pos : AbsolutelyContinuousOnInterval gi t₀ (t₀ + h) :=
          hgi_ac.mono (by
            rw [uIcc_of_le (by linarith), uIcc_of_le hl0]
            exact fun s hs ↦ Ioo_subset_Icc_self (hsub_pm ⟨by linarith [hs.1], hs.2⟩))
        have hint_pos : IntegrableOn (deriv gi) (Set.Ioo t₀ (t₀ + h)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1
            hgi_pos.intervalIntegrable_deriv
        have hftc_pos : ∫ t in Set.Ioo t₀ (t₀ + h), deriv gi t = gi (t₀ + h) - gi t₀ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
            hgi_pos.integral_deriv_eq_sub]
        have hsub_r : volume.restrict (Set.Ioo t₀ (t₀ + h)) ≤ volume.restrict (Set.Ioo 0 l) :=
          Measure.restrict_mono
            (by rintro s ⟨hs1, hs2⟩; exact hsub_pm ⟨by linarith, hs2.le⟩) le_rfl
        have hae_pos : ∀ᵐ t ∂volume.restrict (Set.Ioo t₀ (t₀ + h)),
            deriv gi t = weakStarDeriv g t e_i ∧ weakStarDeriv g t e_i ≤ 1 := by
          filter_upwards [hae_oo.filter_mono (ae_mono hsub_r)] with t ⟨ht_ws, _, ht_n1, _⟩
          refine ⟨(hasWeakStarDerivAt_iff.1 ht_ws e_i).deriv, ?_⟩
          calc weakStarDeriv g t e_i ≤ |weakStarDeriv g t e_i| := le_abs_self _
            _ ≤ ‖weakStarDeriv g t‖ * ‖e_i‖ := by
                simpa [Real.norm_eq_abs] using (weakStarDeriv g t).le_opNorm e_i
            _ = 1 := by rw [ht_n1, he_norm, mul_one]
        have hmeas_pos : ENNReal.ofReal (h / 8) ≤
            volume {t ∈ Set.Ioo t₀ (t₀ + h) | (1 / 8 : ℝ) ≤ weakStarDeriv g t e_i} := by
          have hint_ge : (t₀ + h - t₀) / 4 ≤ ∫ t in Set.Ioo t₀ (t₀ + h), deriv gi t := by
            change h / 4 ≤ gi (t₀ + h) - gi t₀ at hdiff_pos; linarith
          simpa [add_sub_cancel_left] using measure_ge_eighth_of_integral_ge_quarter
            (by linarith : t₀ < t₀ + h) (measurable_deriv gi) hint_pos hae_pos hint_ge
        refine hmeas_pos.trans (measure_mono ?_)
        rintro t ⟨⟨ht1, ht2⟩, ht_ge⟩
        refine ⟨⟨?_, Ioo_subset_Icc_self (hsub_pm ⟨by linarith, ht2.le⟩)⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht1)]; linarith
        · calc (1 / 8 : ℝ) ≤ (weakStarDeriv g t - weakStarDeriv g t₀) e_i := by
                simp only [sub_apply]; linarith
            _ ≤ |(weakStarDeriv g t - weakStarDeriv g t₀) e_i| := le_abs_self _
            _ ≤ ‖weakStarDeriv g t - weakStarDeriv g t₀‖ * ‖e_i‖ := by
                simpa [Real.norm_eq_abs] using
                  (weakStarDeriv g t - weakStarDeriv g t₀).le_opNorm e_i
            _ = ‖weakStarDeriv g t - weakStarDeriv g t₀‖ := by rw [he_norm, mul_one]
      · have hgi_neg : AbsolutelyContinuousOnInterval gi (t₀ - h) t₀ :=
          hgi_ac.mono (by
            rw [uIcc_of_le (by linarith), uIcc_of_le hl0]
            exact fun s hs ↦ Ioo_subset_Icc_self (hsub_pm ⟨hs.1, by linarith [hs.2]⟩))
        have hint_neg : IntegrableOn (fun t ↦ -deriv gi t) (Set.Ioo (t₀ - h) t₀) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1
            hgi_neg.intervalIntegrable_deriv).neg
        have hftc_neg : ∫ t in Set.Ioo (t₀ - h) t₀, -deriv gi t = gi (t₀ - h) - gi t₀ := by
          rw [integral_neg, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith), hgi_neg.integral_deriv_eq_sub, neg_sub]
        have hsub_r : volume.restrict (Set.Ioo (t₀ - h) t₀) ≤ volume.restrict (Set.Ioo 0 l) :=
          Measure.restrict_mono
            (by rintro s ⟨hs1, hs2⟩; exact hsub_pm ⟨hs1.le, by linarith⟩) le_rfl
        have hae_neg : ∀ᵐ t ∂volume.restrict (Set.Ioo (t₀ - h) t₀),
            -deriv gi t = -weakStarDeriv g t e_i ∧ -weakStarDeriv g t e_i ≤ 1 := by
          filter_upwards [hae_oo.filter_mono (ae_mono hsub_r)] with t ⟨ht_ws, _, ht_n1, _⟩
          refine ⟨neg_inj.2 (hasWeakStarDerivAt_iff.1 ht_ws e_i).deriv, ?_⟩
          calc -weakStarDeriv g t e_i ≤ |weakStarDeriv g t e_i| := neg_le_abs _
            _ ≤ ‖weakStarDeriv g t‖ * ‖e_i‖ := by
                simpa [Real.norm_eq_abs] using (weakStarDeriv g t).le_opNorm e_i
            _ = 1 := by rw [ht_n1, he_norm, mul_one]
        have hmeas_neg : ENNReal.ofReal (h / 8) ≤
            volume {t ∈ Set.Ioo (t₀ - h) t₀ | (1 / 8 : ℝ) ≤ -weakStarDeriv g t e_i} := by
          have hd_neg : Measurable (fun t ↦ -deriv gi t) := (measurable_deriv gi).neg
          have hint_ge : (t₀ - (t₀ - h)) / 4 ≤ ∫ t in Set.Ioo (t₀ - h) t₀, -deriv gi t := by
            change h / 4 ≤ gi (t₀ - h) - gi t₀ at hdiff_neg; linarith
          simpa [sub_sub_cancel] using measure_ge_eighth_of_integral_ge_quarter
            (by linarith : t₀ - h < t₀) hd_neg hint_neg hae_neg hint_ge
        refine hmeas_neg.trans (measure_mono ?_)
        rintro t ⟨⟨ht1, ht2⟩, ht_ge⟩
        refine ⟨⟨?_, Ioo_subset_Icc_self (hsub_pm ⟨ht1.le, by linarith⟩)⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht2)]; linarith
        · calc (1 / 8 : ℝ) ≤ -((weakStarDeriv g t - weakStarDeriv g t₀) e_i) := by
                simp only [sub_apply]; linarith
            _ ≤ |(weakStarDeriv g t - weakStarDeriv g t₀) e_i| := neg_le_abs _
            _ ≤ ‖weakStarDeriv g t - weakStarDeriv g t₀‖ * ‖e_i‖ := by
                simpa [Real.norm_eq_abs] using
                  (weakStarDeriv g t - weakStarDeriv g t₀).le_opNorm e_i
            _ = ‖weakStarDeriv g t - weakStarDeriv g t₀‖ := by rw [he_norm, mul_one]
    have h16 : ENNReal.ofReal (1 / 16 : ℝ) =
        ENNReal.ofReal (h / 8) / ENNReal.ofReal (2 * h) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1; field_simp; ring
    rw [h16, Real.volume_ball]
    exact ENNReal.div_le_div_right hbad_ge _
  have hlim0 := isApproxContinuousOnAt_iff.1 ht₀_app (1 / 8) (by norm_num)
  have hev_ge : ∀ᶠ h : ℝ in 𝓝[>] 0, ENNReal.ofReal (1 / 16 : ℝ) ≤
      volume {y ∈ Metric.ball t₀ h ∩ Set.Icc 0 l | (1 / 8 : ℝ) ≤
        ‖weakStarDeriv g y - weakStarDeriv g t₀‖} / volume (Metric.ball t₀ h) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hh₀_pos] with h hh_lt hh_pos
    exact hratio h ⟨hh_pos, hh_lt⟩
  exact not_lt_of_ge (ge_of_tendsto hlim0 hev_ge) (ENNReal.ofReal_pos.2 (by norm_num))

/-- **Non-separability of weak-$*$ derivatives along $\kappa(X)$.** Let `X` be a metric space,
`x : ℕ → X` a sequence with dense range, and `γ : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` a
non-constant absolutely continuous curve on `[a, b]` (`a ≤ b`) valued in
`Set.range (kuratowskiDualEmbedding x)`. Then any a.e. weak-$*$ derivative `γ'` of `γ` on `[a, b]`
is not essentially separably valued on `[a, b]`. -/
theorem not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding
    {X : Type*} [MetricSpace X] {x : ℕ → X} (hx : DenseRange x) {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hrange : ∀ t ∈ Set.Icc a b, γ t ∈ Set.range (kuratowskiDualEmbedding x))
    (hnonconst : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, γ s ≠ γ t)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc a b) volume γ' := by
  intro hsep
  obtain ⟨N₀, hN₀_sub, hN₀_null, hsep_img⟩ := isEssentiallySeparablyValuedOn_iff.1 hsep
  have hγ_bv : BoundedVariationOn γ (Set.Icc a b) := uIcc_of_le hab ▸ hγ.boundedVariationOn
  have hγ_cont : ContinuousOn γ (Set.Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  let l : ℝ := (eVariationOn γ (Set.Icc a b)).toReal
  have hl : 0 < l := by
    obtain ⟨s, hs, t, ht, hst⟩ := hnonconst
    have hed : 0 < edist (γ s) (γ t) := edist_pos.2 hst
    exact ENNReal.toReal_pos (hed.trans_le (eVariationOn.edist_le γ hs ht)).ne' hγ_bv
  let s_γ : ℝ → ℝ := variationOnFromTo γ (Set.Icc a b) a
  obtain ⟨g₀, hg₀_lip, hg₀_fac, hg₀_var⟩ := hγ_bv.exists_arclength_factorization hγ_cont hab
  have hg₀_ac : AbsolutelyContinuousOnInterval g₀ 0 l :=
    (uIcc_of_le hl.le ▸ hg₀_lip).absolutelyContinuousOnInterval
  have hs_surj : s_γ '' Set.Icc a b = Set.Icc 0 l :=
    hγ_bv.image_variationOnFromTo_Icc hγ_cont hab
  have hg₀_range : ∀ u ∈ Set.Icc 0 l, g₀ u ∈ Set.range (kuratowskiDualEmbedding x) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := hs_surj ▸ hu
    have hgt : g₀ (s_γ t) = γ t := hg₀_fac ht
    rw [hgt]
    exact hrange t ht
  have hg₀_speed : ∀ u ∈ Set.Icc 0 l, variationOnFromTo g₀ (Set.Icc 0 l) 0 u = u := by
    intro u hu
    rw [variationOnFromTo.eq_of_le g₀ (Set.Icc 0 l) hu.1,
      inter_eq_right.2 (Icc_subset_Icc_right hu.2),
      hg₀_var 0 ⟨le_rfl, hl.le⟩ u hu hu.1, sub_zero, ENNReal.toReal_ofReal hu.1]
  have hs_eq_uIcc : s_γ = variationOnFromTo γ (uIcc a b) a := by simp [s_γ, uIcc_of_le hab]
  have hs_ac : AbsolutelyContinuousOnInterval s_γ a b :=
    hs_eq_uIcc ▸ hγ.absolutelyContinuousOnInterval_variationOnFromTo
  have hs_mono : MonotoneOn s_γ (Set.Icc a b) :=
    variationOnFromTo.monotoneOn hγ_bv.locallyBoundedVariationOn (left_mem_Icc.2 hab)
  let B₀ : Set ℝ := {u ∈ Set.Icc 0 l | ¬ HasWeakStarDerivAt g₀ (weakStarDeriv g₀ u) u}
  have hB₀_null : volume B₀ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1
      (ae_hasWeakStarDerivAt_weakStarDeriv hl.le hg₀_ac)] with u hu ⟨hu0, hnu⟩ using hnu (hu hu0)
  let Z₀ : Set ℝ := {a, b} ∪ N₀ ∪ {t ∈ Set.Icc a b | ¬ HasWeakStarDerivAt γ (γ' t) t} ∪
    {t ∈ Set.Icc a b | ¬ DifferentiableAt ℝ s_γ t}
  have hZ₀_null : volume Z₀ = 0 := by
    have h1 : volume ({a, b} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton a) (measure_singleton b)
    have h2 : volume {t ∈ Set.Icc a b | ¬ HasWeakStarDerivAt γ (γ' t) t} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hγ'] with t ht ⟨ht0, hnt⟩ using
        hnt (ht ht0)
    have h3 : volume {t ∈ Set.Icc a b | ¬ DifferentiableAt ℝ s_γ t} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hs_ac.ae_differentiableAt] with t ht ⟨ht0, hnt⟩ using
        hnt (ht (uIcc_of_le hab ▸ ht0))
    exact measure_union_null (measure_union_null (measure_union_null h1 hN₀_null) h2) h3
  let Z_s : Set ℝ := toMeasurable volume Z₀ ∩ Set.Icc a b
  have hZs_meas : MeasurableSet Z_s := (measurableSet_toMeasurable _ _).inter measurableSet_Icc
  have hZs_sub : Z_s ⊆ Set.Icc a b := inter_subset_right
  have hZs_null : volume Z_s = 0 :=
    measure_mono_null inter_subset_left (by rw [measure_toMeasurable, hZ₀_null])
  let D : Set ℝ := Set.Icc a b \ Z_s
  have hD_meas : MeasurableSet D := measurableSet_Icc.diff hZs_meas
  let S₀ : Set ℝ := {t ∈ D | deriv s_γ t = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    hD_meas.inter (measurableSet_singleton 0 |>.preimage (measurable_deriv s_γ))
  have hS₀_diff : ∀ t ∈ S₀, HasDerivWithinAt s_γ (deriv s_γ t) S₀ t := by
    intro t ⟨⟨htab, htZ⟩, _⟩
    have htd : DifferentiableAt ℝ s_γ t := by
      by_contra hnd
      exact htZ ⟨subset_toMeasurable volume Z₀ (Or.inr ⟨htab, hnd⟩), htab⟩
    exact htd.hasDerivAt.hasDerivWithinAt
  have hS₀_img_null : volume (s_γ '' S₀) = 0 := by
    rw [← MeasureTheory.lintegral_deriv_eq_volume_image_of_monotoneOn hS₀_meas hS₀_diff
      (hs_mono.mono fun t ht ↦ ht.1.1)]
    refine (setLIntegral_congr_fun hS₀_meas fun t ht ↦ ?_).trans lintegral_zero
    simp [ht.2]
  have hZs_img_null : volume (s_γ '' Z_s) = 0 :=
    volume_image_eq_zero_of_absolutelyContinuousOnInterval hs_ac
      (uIcc_of_le hab ▸ hZs_sub) hZs_null
  let M : Set ℝ := (s_γ '' Z_s ∪ s_γ '' S₀ ∪ B₀) ∩ Set.Icc 0 l
  have hM_sub : M ⊆ Set.Icc 0 l := inter_subset_right
  have hM_null : volume M = 0 :=
    measure_mono_null inter_subset_left
      (measure_union_null (measure_union_null hZs_img_null hS₀_img_null) hB₀_null)
  have hsub_smul : weakStarDeriv g₀ '' (Set.Icc 0 l \ M) ⊆
      (fun p : ℝ × StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ p.1 • p.2) ''
        (Set.univ ×ˢ (γ' '' (Set.Icc a b \ N₀))) := by
    rintro _ ⟨u, ⟨hu0l, huM⟩, rfl⟩
    obtain ⟨t, htab, rfl⟩ := hs_surj ▸ hu0l
    have htZs : t ∉ Z_s := fun ht ↦ huM ⟨Or.inl (Or.inl ⟨t, ht, rfl⟩), hu0l⟩
    have htD : t ∈ D := ⟨htab, htZs⟩
    have htS₀ : t ∉ S₀ := fun ht ↦ huM ⟨Or.inl (Or.inr ⟨t, ht, rfl⟩), hu0l⟩
    have hsu_B₀ : s_γ t ∉ B₀ := fun hb ↦ huM ⟨Or.inr hb, hu0l⟩
    have ht_ne_a : t ≠ a := fun hta ↦
      htZs ⟨subset_toMeasurable volume Z₀ (Or.inl (Or.inl (Or.inl (by simp [hta])))), htab⟩
    have ht_ne_b : t ≠ b := fun htb ↦
      htZs ⟨subset_toMeasurable volume Z₀ (Or.inl (Or.inl (Or.inl (by simp [htb])))), htab⟩
    have ht_oo : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne htab.1 ht_ne_a.symm, lt_of_le_of_ne htab.2 ht_ne_b⟩
    have ht_N₀ : t ∉ N₀ := fun hn ↦
      htZs ⟨subset_toMeasurable volume Z₀ (Or.inl (Or.inl (Or.inr hn))), htab⟩
    have ht_ws : HasWeakStarDerivAt γ (γ' t) t := by
      by_contra hnw
      exact htZs ⟨subset_toMeasurable volume Z₀ (Or.inl (Or.inr ⟨htab, hnw⟩)), htab⟩
    have ht_diff : DifferentiableAt ℝ s_γ t := by
      by_contra hnd
      exact htZs ⟨subset_toMeasurable volume Z₀ (Or.inr ⟨htab, hnd⟩), htab⟩
    have hsu_ws : HasWeakStarDerivAt g₀ (weakStarDeriv g₀ (s_γ t)) (s_γ t) := by
      by_contra hnw
      exact hsu_B₀ ⟨hu0l, hnw⟩
    have hds_ne : deriv s_γ t ≠ 0 := fun h0 ↦ htS₀ ⟨htD, h0⟩
    have hchain : weakStarDeriv g₀ (s_γ t) = (deriv s_γ t)⁻¹ • γ' t := by
      ext y
      have heq : (fun r ↦ γ r y) =ᶠ[𝓝 t] ((fun w ↦ g₀ w y) ∘ s_γ) := by
        filter_upwards [Icc_mem_nhds ht_oo.1 ht_oo.2] with r hr
        exact congrArg (fun φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ φ y) (hg₀_fac hr).symm
      have hcomp : HasDerivAt (fun r ↦ γ r y)
          (weakStarDeriv g₀ (s_γ t) y * deriv s_γ t) t :=
        ((hasWeakStarDerivAt_iff.1 hsu_ws y).comp t ht_diff.hasDerivAt).congr_of_eventuallyEq heq
      have hy_eq : γ' t y = weakStarDeriv g₀ (s_γ t) y * deriv s_γ t :=
        (hasWeakStarDerivAt_iff.1 ht_ws y).unique hcomp
      simp only [smul_apply, smul_eq_mul, hy_eq]
      field_simp [hds_ne]
    exact ⟨((deriv s_γ t)⁻¹, γ' t), ⟨mem_univ _, ⟨t, ⟨htab, ht_N₀⟩, rfl⟩⟩, hchain.symm⟩
  have hsep_g₀ : IsSeparable (weakStarDeriv g₀ '' (Set.Icc 0 l \ M)) :=
    (((IsSeparable.of_separableSpace (Set.univ : Set ℝ)).prod hsep_img).image
      continuous_smul).mono hsub_smul
  exact not_isEssentiallySeparablyValuedOn_weakStarDeriv_of_unitSpeed hx hl hg₀_ac hg₀_range
    hg₀_speed (isEssentiallySeparablyValuedOn_iff.2 ⟨M, hM_sub, hM_null, hsep_g₀⟩)

/-- Canonical `weakStarDeriv` specialization of
`not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding`. -/
theorem not_isEssentiallySeparablyValuedOn_weakStarDeriv_of_kuratowskiDualEmbedding
    {X : Type*} [MetricSpace X] {x : ℕ → X} (hx : DenseRange x) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hrange : ∀ t ∈ Set.Icc a b, γ t ∈ Set.range (kuratowskiDualEmbedding x))
    (hnonconst : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, γ s ≠ γ t) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc a b) volume (weakStarDeriv γ) :=
  not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding hx hab hγ hrange hnonconst
    (ae_hasWeakStarDerivAt_weakStarDeriv hab hγ)

/-- Non-separability of any a.e. weak-$*$ derivative along a non-constant absolutely continuous
curve valued in `Set.range (seqKuratowskiDualEmbedding X)` for a separable metric space `X`. -/
theorem not_isEssentiallySeparablyValuedOn_of_seqKuratowskiDualEmbedding
    {X : Type*} [MetricSpace X] [SeparableSpace X] {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hrange : ∀ t ∈ Set.Icc a b, γ t ∈ Set.range (seqKuratowskiDualEmbedding X))
    (hnonconst : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, γ s ≠ γ t)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc a b) volume γ' := by
  obtain ⟨x₀, _⟩ := hrange a (left_mem_Icc.2 hab)
  have : Nonempty X := ⟨x₀⟩
  rw [seqKuratowskiDualEmbedding_eq_kuratowskiDualEmbedding] at hrange
  exact not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding
    (TopologicalSpace.denseRange_denseSeq X) hab hγ hrange hnonconst hγ'

/-- Canonical `weakStarDeriv` specialization of
`not_isEssentiallySeparablyValuedOn_of_seqKuratowskiDualEmbedding`. -/
theorem not_isEssentiallySeparablyValuedOn_weakStarDeriv_of_seqKuratowskiDualEmbedding
    {X : Type*} [MetricSpace X] [SeparableSpace X] {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hrange : ∀ t ∈ Set.Icc a b, γ t ∈ Set.range (seqKuratowskiDualEmbedding X))
    (hnonconst : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, γ s ≠ γ t) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc a b) volume (weakStarDeriv γ) :=
  not_isEssentiallySeparablyValuedOn_of_seqKuratowskiDualEmbedding hab hγ hrange hnonconst
    (ae_hasWeakStarDerivAt_weakStarDeriv hab hγ)

/-- `ℓ^∞(ℕ, ℝ)`-valued formulation of non-separability of weak-$*$ derivatives via
`ellInftyDualEquiv.symm`. -/
theorem not_isEssentiallySeparablyValuedOn_ellInfty_of_kuratowskiDualEmbedding
    {X : Type*} [MetricSpace X] {x : ℕ → X} (hx : DenseRange x) {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hrange : ∀ t ∈ Set.Icc a b, γ t ∈ Set.range (kuratowskiDualEmbedding x))
    (hnonconst : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, γ s ≠ γ t)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc a b) volume
        (fun t ↦ ellInftyDualEquiv.symm (γ' t)) := by
  intro hsep
  obtain ⟨N, hN_sub, hN_null, hsep_img⟩ := isEssentiallySeparablyValuedOn_iff.1 hsep
  have hsep_dual : IsSeparable (γ' '' (Set.Icc a b \ N)) := by
    refine (hsep_img.image ellInftyDualEquiv.continuous).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ellInftyDualEquiv.symm (γ' t), ⟨t, ht, rfl⟩, ellInftyDualEquiv.apply_symm_apply _⟩
  exact not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding hx hab hγ hrange hnonconst
    hγ' (isEssentiallySeparablyValuedOn_iff.2 ⟨N, hN_sub, hN_null, hsep_dual⟩)

/-- Direct `ℓ^∞(ℕ, ℝ)` formulation of non-separability of weak-$*$ derivatives along a non-constant
absolutely continuous curve valued in `Set.range (KuratowskiEmbedding.embeddingOfSubset x)`. -/
theorem not_isEssentiallySeparablyValuedOn_ellInfty_of_kuratowski
    {X : Type*} [MetricSpace X] {x : ℕ → X} (hx : DenseRange x) {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℓ^∞(ℕ, ℝ)} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hrange : ∀ t ∈ Set.Icc a b, γ t ∈ Set.range (KuratowskiEmbedding.embeddingOfSubset x))
    (hnonconst : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, γ s ≠ γ t)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      HasWeakStarDerivAt (fun s ↦ ellInftyDualEquiv (γ s)) (ellInftyDualEquiv (γ' t)) t) :
    ¬ IsEssentiallySeparablyValuedOn (Set.Icc a b) volume γ' := by
  have hγ_dual : AbsolutelyContinuousOnInterval (fun s ↦ ellInftyDualEquiv (γ s)) a b :=
    ellInftyDualEquiv.lipschitzWith.comp_absolutelyContinuousOnInterval hγ
  have hrange_dual : ∀ t ∈ Set.Icc a b,
      ellInftyDualEquiv (γ t) ∈ Set.range (kuratowskiDualEmbedding x) := by
    intro t ht
    obtain ⟨w, hw⟩ := hrange t ht
    exact ⟨w, by rw [kuratowskiDualEmbedding_apply, hw]⟩
  have hnonconst_dual : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b,
      ellInftyDualEquiv (γ s) ≠ ellInftyDualEquiv (γ t) := by
    obtain ⟨s, hs, t, ht, hst⟩ := hnonconst
    exact ⟨s, hs, t, ht, fun heq ↦ hst (ellInftyDualEquiv.injective heq)⟩
  have hnot := not_isEssentiallySeparablyValuedOn_ellInfty_of_kuratowskiDualEmbedding
    hx hab hγ_dual hrange_dual hnonconst_dual hγ'
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hnot

end NonSeparableWeakStarDeriv

end Papers.arxiv_2106_15449
