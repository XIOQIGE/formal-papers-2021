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

public import Papers.arxiv_2106_15449.KuratowskiCurves
public import Papers.arxiv_2106_15449.WeakStarSobolev

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Metric-Space-Valued Reshetnyak and Weak-$*$ Sobolev Spaces

Defines the Reshetnyak–Sobolev space $R^{1,p}(\Omega; X)$ and the weak-$*$ Sobolev space
$W^{1,p}_*(\Omega; X)$ for metric-space-valued maps on bounded Euclidean domains, proves
independence of the chosen isometric Banach or Kuratowski embedding, establishes the
dual-to-separable Banach characterization of $R^{1,p}(\Omega; X)$ and the equality
$W^{1,p}_*(\Omega; X) = R^{1,p}(\Omega; X)$ for separable metric spaces, and extends the
comparison to general metric spaces via closed separable subsets under standard Lean axioms.

## Main declarations

- `MemMetricReshetnyakSobolev`, `metricReshetnyakSobolevSet`
- `memReshetnyakSobolev_comp_of_isometry`, `memReshetnyakSobolev_comp_iff_of_isometry`,
  `memMetricReshetnyakSobolev_iff_of_isometry`,
  `metricReshetnyakSobolevSet_eq_preimage_of_isometry`,
  `MemMetricReshetnyakSobolev.congr_ae`
- `memMetricReshetnyakSobolev_iff_memWeakStarSobolev_comp`,
  `metricReshetnyakSobolevSet_eq_weakStarSobolev_preimage`
- `MemMetricWeakStarSobolev`, `metricWeakStarSobolevSet`,
  `memMetricWeakStarSobolev_iff_memMetricReshetnyakSobolev`,
  `metricWeakStarSobolevSet_eq_metricReshetnyakSobolevSet`,
  `memMetricWeakStarSobolev_iff_kuratowskiDualEmbedding`
- `MemMetricWeakStarSobolevViaClosedSeparable`, `metricWeakStarSobolevViaClosedSeparableSet`,
  `MemMetricWeakStarSobolevViaClosedSeparable.memMetricReshetnyakSobolev`,
  `MemMetricReshetnyakSobolev.exists_ae_eq_memMetricWeakStarSobolevViaClosedSeparable`

## Source correspondence

Corresponds to Section 1.2 (Introduction display `W^{1,p}_*(Ω; X) = R^{1,p}(Ω; X)`, lines
103–106) and Section 4.1 (Theorem 4.2 and the closed-separable-subset extension at lines
528–529) of `main.tex` (`arXiv:2106.15449v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace Interval lp NNReal Papers.arxiv_2106_15449

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Ortho {n : ℕ} (j : Fin n) := (ℝ ∙ coordUnit j)ᗮ
private abbrev Ωset {n : ℕ} (Ω : Opens (Euc n)) : Set (Euc n) := Ω
private abbrev resVol {n : ℕ} (Ω : Opens (Euc n)) := volume.restrict (Ωset Ω)

/-! ### 1. Metric Reshetnyak–Sobolev space $R^{1,p}(\Omega; X)$ and embedding-independence -/

section MetricReshetnyakSobolev

/-- **Metric Reshetnyak–Sobolev space $R^{1,p}(\Omega; X)$ membership**, defined via the canonical
isometric Kuratowski embedding `kuratowskiBoundedEmbedding (f 0) : X → ℓ^∞(X, ℝ)`. -/
def MemMetricReshetnyakSobolev {n : ℕ} {X : Type*} [MetricSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) : Prop :=
  MemReshetnyakSobolev Ω p (kuratowskiBoundedEmbedding (f 0) ∘ f)

theorem memMetricReshetnyakSobolev_def {n : ℕ} {X : Type*} [MetricSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) :
    MemMetricReshetnyakSobolev Ω p f =
      MemReshetnyakSobolev Ω p (kuratowskiBoundedEmbedding (f 0) ∘ f) := by
  unfold MemMetricReshetnyakSobolev; rfl

/-- The metric Reshetnyak–Sobolev space $R^{1,p}(\Omega; X)$ as a subset of
`EuclideanSpace ℝ (Fin n) → X`. -/
def metricReshetnyakSobolevSet {n : ℕ} (X : Type*) [MetricSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → X) :=
  {f | MemMetricReshetnyakSobolev Ω p f}

@[simp, grind =]
theorem mem_metricReshetnyakSobolevSet {n : ℕ} {X : Type*} [MetricSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    f ∈ metricReshetnyakSobolevSet X Ω p ↔ MemMetricReshetnyakSobolev Ω p f := by
  unfold metricReshetnyakSobolevSet; rfl

private lemma ae_coordLine_of_ae_restrict {n : ℕ} {Ω : Opens (Euc n)} (j : Fin n)
    {P : Euc n → Prop} (hP : ∀ᵐ x ∂resVol Ω, P x) :
    ∀ᵐ y : Ortho j ∂volume,
      ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω}, P (coordLine j y t) := by
  have hnull : {x ∈ Ωset Ω | ¬ P x} =ᵐ[volume] (∅ : Set (Euc n)) := ae_eq_empty.2
    (by simpa only [ae_iff, Classical.not_imp] using
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hP)
  filter_upwards [TauCeti.ae_lineSection_eq (coordUnit j) (norm_coordUnit j) hnull] with y hy
  rw [ae_restrict_iff' (isOpen_preimage_coordLine Ω j y).measurableSet]
  filter_upwards [hy] with t ht htU
  by_contra hneg
  have hbad : t ∈ {r : ℝ | (y : Euc n) + r • coordUnit j ∈ {x ∈ Ωset Ω | ¬ P x}} := by
    simpa only [mem_ofPred_eq, coordLine_def] using And.intro htU hneg
  exact (ht.mp hbad : t ∈ (∅ : Set ℝ))

private abbrev RatSeg (U : Set ℝ) :=
  {q : ℚ × ℚ // q.1 < q.2 ∧ Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ U}

private lemma eq_iUnion_ratSeg_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    U = ⋃ q : RatSeg U, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
  ext t
  simp only [mem_iUnion]
  refine ⟨fun ht ↦ ?_, fun ⟨q, ht⟩ ↦ q.2.2 (Ioo_subset_Icc_self ht)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU t ht
  obtain ⟨q₁, _, hq₁b⟩ := exists_rat_btwn (sub_lt_self t (half_pos hδ))
  obtain ⟨q₂, hq₂a, _⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hδ))
  refine ⟨⟨(q₁, q₂), Rat.cast_lt.1 (hq₁b.trans hq₂a), fun s hs ↦ hball ?_⟩, hq₁b, hq₂a⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma isSeparable_of_isometry_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ι : X → Y} (hι : Isometry ι) {T : Set X} (hsep : IsSeparable (ι '' T)) :
    IsSeparable T := by
  classical
  have : SeparableSpace (ι '' T) := hsep.separableSpace
  let ψ : ↥(ι '' T) → X := fun y ↦ y.2.choose
  have hψ_iso : Isometry ψ := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [← hι.dist_eq, y₁.2.choose_spec.2, y₂.2.choose_spec.2, Subtype.dist_eq]
  have hT_eq : T = ψ '' univ := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · let y : ↥(ι '' T) := ⟨ι x, x, hx, rfl⟩
      exact ⟨y, hι.injective y.2.choose_spec.2⟩
    · rintro ⟨y, rfl⟩
      exact y.2.choose_spec.1
  rw [hT_eq]
  exact (IsSeparable.of_separableSpace univ).image hψ_iso.continuous

private lemma memBochnerLp_comp_of_isometry {n : ℕ} {X : Type*} [MetricSpace X]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedAddCommGroup V₂]
    {Ω : Opens (Euc n)} (hΩ_bdd : Bornology.IsBounded (Ωset Ω)) {p : ℝ≥0∞}
    {ι₁ : X → V₁} {ι₂ : X → V₂} (hι₁ : Isometry ι₁) (hι₂ : Isometry ι₂)
    {f : Euc n → X} (hf₁ : MemBochnerLp Ω p (ι₁ ∘ f)) :
    MemBochnerLp Ω p (ι₂ ∘ f) := by
  obtain ⟨hf₁_meas, hf₁_sep, hf₁_norm⟩ := memBochnerLp_def Ω p (ι₁ ∘ f) ▸ hf₁
  have hnm₁ : @NullMeasurable (Euc n) V₁ _ (borel V₁) (ι₁ ∘ f) (resVol Ω) :=
    isBorelLebesgueMeasurableOn_def (Ωset Ω) volume (ι₁ ∘ f) ▸ hf₁_meas
  have hnm_f : @NullMeasurable (Euc n) X _ (borel X) f (resVol Ω) := by
    intro s hs
    rw [← hι₁.isUniformInducing.isInducing.comap_borel] at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact hnm₁ ht
  have hnm₂ : IsBorelLebesgueMeasurableOn (Ωset Ω) volume (ι₂ ∘ f) := by
    rw [isBorelLebesgueMeasurableOn_def]
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace V₂ := borel V₂
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace V₂ := ⟨rfl⟩
    exact hι₂.continuous.measurable.comp_nullMeasurable hnm_f
  obtain ⟨N, hNΩ, hN0, hS₁⟩ := isEssentiallySeparablyValuedOn_iff.1 hf₁_sep
  have hsep_f : IsSeparable (f '' (Ωset Ω \ N)) := by
    rw [image_comp] at hS₁
    exact isSeparable_of_isometry_image hι₁ hS₁
  have hsep₂ : IsEssentiallySeparablyValuedOn (Ωset Ω) volume (ι₂ ∘ f) :=
    isEssentiallySeparablyValuedOn_iff.2 ⟨N, hNΩ, hN0, by
      rw [image_comp]
      exact hsep_f.image hι₂.continuous⟩
  have : IsFiniteMeasure (resVol Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  let _ : MeasurableSpace V₂ := borel V₂
  have : BorelSpace V₂ := ⟨rfl⟩
  have haesm₂ : AEStronglyMeasurable (ι₂ ∘ f) (resVol Ω) :=
    (hsep₂.aestronglyMeasurable_iff_nullMeasurable Ω.isOpen.measurableSet.nullMeasurableSet).2
      (isBorelLebesgueMeasurableOn_iff_nullMeasurable.1 hnm₂)
  let x₀ : X := f 0
  have hdom : MemLp (fun x ↦ ‖ι₁ (f x)‖ + (‖ι₁ x₀‖ + ‖ι₂ x₀‖)) p (resVol Ω) :=
    hf₁_norm.add (memLp_const (‖ι₁ x₀‖ + ‖ι₂ x₀‖))
  have hnorm₂ : MemLp (fun x ↦ ‖(ι₂ ∘ f) x‖) p (resVol Ω) := by
    refine hdom.mono haesm₂.norm (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    calc ‖ι₂ (f x)‖
        = ‖(ι₂ (f x) - ι₂ x₀) + ι₂ x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖ι₂ (f x) - ι₂ x₀‖ + ‖ι₂ x₀‖ := norm_add_le _ _
      _ = dist (ι₂ (f x)) (ι₂ x₀) + ‖ι₂ x₀‖ := by rw [dist_eq_norm]
      _ = dist (ι₁ (f x)) (ι₁ x₀) + ‖ι₂ x₀‖ := by rw [hι₂.dist_eq, hι₁.dist_eq]
      _ = ‖ι₁ (f x) - ι₁ x₀‖ + ‖ι₂ x₀‖ := by rw [dist_eq_norm]
      _ ≤ (‖ι₁ (f x)‖ + ‖ι₁ x₀‖) + ‖ι₂ x₀‖ := by
            linarith [norm_sub_le (ι₁ (f x)) (ι₁ x₀)]
      _ = ‖ι₁ (f x)‖ + (‖ι₁ x₀‖ + ‖ι₂ x₀‖) := add_assoc _ _ _
  exact (memBochnerLp_def Ω p (ι₂ ∘ f)).symm ▸ ⟨hnm₂, hsep₂, hnorm₂⟩

private lemma exists_hasWeakLineDerivOn_and_le_of_isometry {n : ℕ} {X : Type*} [MetricSpace X]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [Nontrivial (StrongDual ℝ V₁)]
    {Ω : Opens (Euc n)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ι₁ : X → V₁} {ι₂ : X → V₂} (hι₁ : Isometry ι₁) (hι₂ : Isometry ι₂)
    {f : Euc n → X} (hblp₂ : MemBochnerLp Ω p (ι₂ ∘ f))
    (hF₁ : MemReshetnyakWeakStarSobolev Ω p
      (fun x ↦ NormedSpace.inclusionInDoubleDualLi ℝ (ι₁ (f x))))
    {g : Euc n → ℝ}
    (hgF₁ : IsWeakStarUpperGradient Ω p
      (fun x ↦ NormedSpace.inclusionInDoubleDualLi ℝ (ι₁ (f x))) g)
    (v₂Star : StrongDual ℝ V₂) (j : Fin n) :
    ∃ dj : Euc n → ℝ, MemLp dj p (resVol Ω) ∧
      TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ v₂Star ((ι₂ ∘ f) x)) dj (coordUnit j) ∧
      ∀ᵐ x ∂resVol Ω, 0 ≤ ‖v₂Star‖ * g x ∧ |dj x| ≤ ‖v₂Star‖ * g x := by
  classical
  let W := StrongDual ℝ (StrongDual ℝ V₁)
  let e : X → W := fun z ↦ NormedSpace.inclusionInDoubleDualLi ℝ (ι₁ z)
  have he : Isometry e := (NormedSpace.inclusionInDoubleDualLi ℝ).isometry.comp hι₁
  let ψ₀ : W → ℝ := fun w ↦ if hw : w ∈ range e then v₂Star (ι₂ hw.choose) else 0
  have hψ₀_apply (z : X) : ψ₀ (e z) = v₂Star (ι₂ z) := by
    have hz : e z ∈ range e := ⟨z, rfl⟩
    simp only [ψ₀, hz, ↓reduceDIte]
    exact congrArg (fun x ↦ v₂Star (ι₂ x)) (he.injective hz.choose_spec)
  have hψ₀_lip : LipschitzOnWith ‖v₂Star‖₊ ψ₀ (range e) := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rcases hw₁ with ⟨z₁, rfl⟩
    rcases hw₂ with ⟨z₂, rfl⟩
    rw [hψ₀_apply, hψ₀_apply, Real.dist_eq, ← map_sub, coe_nnNorm]
    calc |v₂Star (ι₂ z₁ - ι₂ z₂)|
        ≤ ‖v₂Star‖ * ‖ι₂ z₁ - ι₂ z₂‖ := by simpa only [Real.norm_eq_abs] using v₂Star.le_opNorm _
      _ = ‖v₂Star‖ * dist (e z₁) (e z₂) := by rw [← dist_eq_norm, hι₂.dist_eq, he.dist_eq]
  obtain ⟨Ψ, hΨ_lip, hΨ_eq⟩ := hψ₀_lip.extend_real
  have hΨ_comp (z : X) : Ψ (e z) = v₂Star (ι₂ z) :=
    (hΨ_eq ⟨z, rfl⟩).symm.trans (hψ₀_apply z)
  have hΨ_dist (w₁ w₂ : W) : |Ψ w₁ - Ψ w₂| ≤ ‖v₂Star‖ * ‖w₁ - w₂‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, coe_nnNorm] using hΨ_lip.dist_le_mul w₁ w₂
  obtain ⟨hg_lp, _⟩ := isWeakStarUpperGradient_iff.1 hgF₁
  obtain ⟨FTil, hFTil_ae, hFTil_acl, _, hFTil_md⟩ :=
    exists_aclAlong_rep_of_memReshetnyakWeakStarSobolev hp hF₁ j
  let u₀ : Euc n → ℝ := fun x ↦ v₂Star ((ι₂ ∘ f) x)
  have hu₀_lp : MemLp u₀ p (resVol Ω) := v₂Star.comp_memLp' (memBochnerLp_iff_memLp.1 hblp₂)
  have hΨFTil_ae_Ω : (fun x ↦ Ψ (FTil x)) =ᵐ[resVol Ω] u₀ :=
    hFTil_ae.mono fun x hxf ↦ by simp only [u₀, Function.comp_apply, hxf, hΨ_comp (f x), e]
  let uTil : Euc n → ℝ := (Ωset Ω).indicator (fun x ↦ Ψ (FTil x))
  have huTil_ae_Ω : uTil =ᵐ[resVol Ω] u₀ := by
    filter_upwards [hΨFTil_ae_Ω, ae_restrict_mem Ω.isOpen.measurableSet] with x hxf hxΩ
    simp only [uTil, indicator_of_mem hxΩ, hxf]
  have huTil_aesm : AEStronglyMeasurable uTil volume :=
    (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
      (hu₀_lp.aestronglyMeasurable.congr hΨFTil_ae_Ω.symm)
  have huTil_acl : IsACLAlong Ω j uTil := by
    have hcomp := hFTil_acl.lipschitzWith_comp hΨ_lip
    rw [isACLAlong_iff] at hcomp ⊢
    filter_upwards [hcomp] with y hy a b hab hsb
    exact (hy a b hab hsb).congr fun t ht ↦ by simp [uTil, hsb t (uIcc_of_le hab ▸ ht)]
  let step (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let dq (k : ℕ) (x : Euc n) : ℝ := ((k : ℝ) + 1) * (uTil (x + step k • coordUnit j) - uTil x)
  have hdq_sm (k : ℕ) : AEStronglyMeasurable (dq k) volume :=
    ((huTil_aesm.comp_measurePreserving
      (measurePreserving_add_right volume (step k • coordUnit j))).sub
        huTil_aesm).const_smul ((k : ℝ) + 1)
  let dqM (k : ℕ) := (hdq_sm k).mk (dq k)
  have hdqM_sm (k : ℕ) : StronglyMeasurable (dqM k) := (hdq_sm k).stronglyMeasurable_mk
  have hdq_ae : ∀ᵐ x ∂volume, ∀ k, dq k x = dqM k x := ae_all_iff.2 fun k ↦ (hdq_sm k).ae_eq_mk
  let dj (x : Euc n) : ℝ := limUnder atTop (dqM · x)
  let ConvDQ := {x : Euc n | ∃ c : ℝ, Tendsto (dqM · x) atTop (𝓝 c)}
  have hseq : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, univ_mem' fun _ ↦ ne_of_gt (by positivity)⟩
  have hline_dq : ∀ᵐ y : Ortho j ∂volume,
      ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω},
        Tendsto (dqM · (coordLine j y t)) atTop (𝓝 (deriv (uTil ∘ coordLine j y) t)) := by
    filter_upwards [(isACLAlong_iff Ω j uTil).1 huTil_acl,
      ae_coordLine_of_ae_restrict j (ae_restrict_of_ae hdq_ae)] with y hy_ac hy_eq
    have hraw : ∀ᵐ t ∂volume.restrict {t : ℝ | coordLine j y t ∈ Ωset Ω},
        Tendsto (dq · (coordLine j y t)) atTop (𝓝 (deriv (uTil ∘ coordLine j y) t)) := by
      rw [eq_iUnion_ratSeg_of_isOpen (isOpen_preimage_coordLine Ω j y), ae_restrict_iUnion_iff]
      intro q
      have hab : (q.1.1 : ℝ) ≤ (q.1.2 : ℝ) := (Rat.cast_lt.2 q.2.1).le
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(hy_ac _ _ hab q.2.2).ae_differentiableAt] with t htd htI
      refine ((htd (uIcc_of_le hab ▸ ⟨htI.1.le, htI.2.le⟩)).hasDerivAt.tendsto_slope_zero.comp
        hseq).congr fun k ↦ ?_
      simp only [Function.comp_apply, step, smul_eq_mul, one_div, inv_inv, dq, coordLine_add]
    filter_upwards [hraw, hy_eq] with t ht hteq
    exact ht.congr hteq
  have hTend_ae_Ω : ∀ᵐ x ∂resVol Ω, Tendsto (dq · x) atTop (𝓝 (dj x)) := by
    have hBad_null : volume (Ωset Ω \ ConvDQ) = 0 := by
      rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (coordUnit j)
        (norm_coordUnit j) (Ω.isOpen.measurableSet.diff
          (StronglyMeasurable.measurableSet_exists_tendsto hdqM_sm)).nullMeasurableSet]
      filter_upwards [hline_dq] with y hy
      refine compl_mem_ae_iff.1 (((ae_restrict_iff'
        (isOpen_preimage_coordLine Ω j y).measurableSet).1 hy).mono fun t ht hmem ↦ ?_)
      simp only [Set.mem_sdiff, ← coordLine_def] at hmem
      exact hmem.2 ⟨_, ht hmem.1⟩
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [compl_mem_ae_iff.2 hBad_null, hdq_ae] with x hx hx_eq hxΩ
    obtain ⟨c, hc⟩ : x ∈ ConvDQ := by_contra fun hnc ↦ hx ⟨hxΩ, hnc⟩
    exact (by simpa only [dj, hc.limUnder_eq] using hc :
      Tendsto (dqM · x) atTop (𝓝 (dj x))).congr fun k ↦ (hx_eq k).symm
  have hdj_bound : ∀ᵐ x ∂resVol Ω, |dj x| ≤ ‖v₂Star‖ * g x := by
    filter_upwards [hTend_ae_Ω, hFTil_md g hgF₁, ae_restrict_mem Ω.isOpen.measurableSet]
      with x hx_dq ⟨L, hL_tend, hL_le⟩ hxΩ
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hev : ∀ᶠ k : ℕ in atTop, |dq k x| ≤ ‖v₂Star‖ *
        (‖FTil (x + step k • coordUnit j) - FTil x‖ / |step k|) := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk_pos : 0 < step k := by dsimp [step]; positivity
      have hx_sh : x + step k • coordUnit j ∈ Ωset Ω := hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_coordUnit,
          mul_one, Real.norm_eq_abs, abs_of_pos hk_pos]
        exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN
      calc |dq k x|
          = ((k : ℝ) + 1) * |Ψ (FTil (x + step k • coordUnit j)) - Ψ (FTil x)| := by
            dsimp only [dq, uTil]
            rw [indicator_of_mem hx_sh, indicator_of_mem hxΩ, abs_mul,
              abs_of_pos (by positivity)]
        _ ≤ ((k : ℝ) + 1) * (‖v₂Star‖ * ‖FTil (x + step k • coordUnit j) - FTil x‖) :=
            mul_le_mul_of_nonneg_left (hΨ_dist _ _) (by positivity)
        _ = ‖v₂Star‖ * (‖FTil (x + step k • coordUnit j) - FTil x‖ / |step k|) := by
            rw [abs_of_pos hk_pos]; dsimp [step]; rw [one_div, div_inv_eq_mul]; ring
    exact (le_of_tendsto_of_tendsto hx_dq.abs (tendsto_const_nhds.mul (hL_tend.comp hseq))
      hev).trans (mul_le_mul_of_nonneg_left hL_le (norm_nonneg v₂Star))
  have hdj_lp : MemLp dj p (resVol Ω) :=
    (hg_lp.const_mul ‖v₂Star‖).mono (StronglyMeasurable.limUnder hdqM_sm).aestronglyMeasurable
      (hdj_bound.mono fun _ hx ↦ (Real.norm_eq_abs _).trans_le (hx.trans (le_abs_self _)))
  have hweak_uTil : TauCeti.HasWeakLineDerivOn volume Ω uTil dj (coordUnit j) :=
    hasWeakLineDerivOn_of_isACLAlong
      (locallyIntegrableOn_of_memLp hp (hu₀_lp.ae_eq huTil_ae_Ω.symm))
      (locallyIntegrableOn_of_memLp hp hdj_lp) huTil_acl
      (hline_dq.mono fun _ hy ↦ hy.mono fun _ ht ↦ ht.limUnder_eq.symm)
  refine ⟨dj, hdj_lp, hweak_uTil.congr_ae huTil_ae_Ω, ?_⟩
  filter_upwards [hgF₁.ae_nonneg, hdj_bound] with x hnn hbd
  exact ⟨mul_nonneg (norm_nonneg v₂Star) hnn, hbd⟩

/-- **Embedding-independence of $R^{1,p}(\Omega; X)$ on bounded domains**: if `Ω` is bounded,
`1 ≤ p`, and `ι₁ : X → V₁` and `ι₂ : X → V₂` are isometric embeddings into normed spaces, then
`ι₁ ∘ f ∈ R^{1,p}(Ω; V₁)` implies `ι₂ ∘ f ∈ R^{1,p}(Ω; V₂)`. -/
theorem memReshetnyakSobolev_comp_of_isometry {n : ℕ} {X : Type*} [MetricSpace X]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ι₁ : X → V₁} {ι₂ : X → V₂}
    (hι₁ : Isometry ι₁) (hι₂ : Isometry ι₂) {f : EuclideanSpace ℝ (Fin n) → X}
    (hf₁ : MemReshetnyakSobolev Ω p (ι₁ ∘ f)) :
    MemReshetnyakSobolev Ω p (ι₂ ∘ f) := by
  obtain ⟨hf₁_blp, hf₁_sob, g, hg₁⟩ := memReshetnyakSobolev_def Ω p (ι₁ ∘ f) ▸ hf₁
  have hblp₂ : MemBochnerLp Ω p (ι₂ ∘ f) :=
    memBochnerLp_comp_of_isometry hΩ_bdd hι₁ hι₂ hf₁_blp
  rcases subsingleton_or_nontrivial (StrongDual ℝ V₁) with hsub | hnt
  · have : Subsingleton (StrongDual ℝ (StrongDual ℝ V₁)) :=
      ⟨fun α β ↦ by ext w; rw [Subsingleton.elim w 0, map_zero, map_zero]⟩
    have : Subsingleton V₁ :=
      ⟨fun u v ↦ (NormedSpace.inclusionInDoubleDualLi ℝ).injective (Subsingleton.elim _ _)⟩
    have : Subsingleton X :=
      ⟨fun x y ↦ hι₁.injective (Subsingleton.elim _ _)⟩
    have hconst (v₂Star : StrongDual ℝ V₂) (j : Fin n) :
        TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ v₂Star ((ι₂ ∘ f) x)) 0 (coordUnit j) := by
      have heq : (fun x ↦ v₂Star ((ι₂ ∘ f) x)) = fun _ ↦ v₂Star (ι₂ (f 0)) :=
        funext fun x ↦ congrArg (fun z ↦ v₂Star (ι₂ z)) (Subsingleton.elim (f x) (f 0))
      rw [heq]
      refine hasWeakLineDerivOn_of_isACLAlong
        (locallyIntegrableOn_const _) (locallyIntegrableOn_const 0) ?_
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ deriv_const t _)
      rw [isACLAlong_iff]
      exact Eventually.of_forall fun _ _ _ _ _ ↦
        (contDiffOn_const (𝕜 := ℝ) (n := 1)).absolutelyContinuousOnInterval
    rw [memReshetnyakSobolev_def]
    refine ⟨hblp₂, fun v₂Star ↦ ?_, 0, ?_⟩
    · rw [memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp]
      exact ⟨v₂Star.comp_memLp' (memBochnerLp_iff_memLp.1 hblp₂),
        fun j ↦ ⟨0, MemLp.zero, hconst v₂Star j⟩⟩
    · rw [isWeakUpperGradient_iff]
      refine ⟨MemLp.zero, fun v₂Star ↦ ?_⟩
      filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn (hconst v₂Star)] with x hx
      rw [hx]
      simp
  · let J₁ := (NormedSpace.inclusionInDoubleDualLi ℝ :
      V₁ →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ V₁))
    let F₁ : Euc n → StrongDual ℝ (StrongDual ℝ V₁) := fun x ↦ J₁ (ι₁ (f x))
    have hF₁_lp : MemBochnerLp Ω p F₁ :=
      memBochnerLp_iff_memLp.2
        (J₁.toContinuousLinearMap.comp_memLp' (memBochnerLp_iff_memLp.1 hf₁_blp))
    obtain ⟨hg_lp, hg_grad⟩ := isWeakUpperGradient_iff.1 hg₁
    have hgF₁ : IsWeakStarUpperGradient Ω p F₁ g := isWeakStarUpperGradient_iff.2 ⟨hg_lp, hg_grad⟩
    have hF₁ : MemReshetnyakWeakStarSobolev Ω p F₁ :=
      (memReshetnyakWeakStarSobolev_def Ω p F₁).symm ▸ ⟨hF₁_lp, hf₁_sob, g, hgF₁⟩
    rw [memReshetnyakSobolev_def]
    refine ⟨hblp₂, fun v₂Star ↦ ?_, fun x ↦ Real.sqrt n * g x, ?_⟩
    · rw [memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp]
      refine ⟨v₂Star.comp_memLp' (memBochnerLp_iff_memLp.1 hblp₂), fun j ↦ ?_⟩
      obtain ⟨dj, hdj_lp, hdj_weak, _⟩ :=
        exists_hasWeakLineDerivOn_and_le_of_isometry hp hι₁ hι₂ hblp₂ hF₁ hgF₁ v₂Star j
      exact ⟨dj, hdj_lp, hdj_weak⟩
    · rw [isWeakUpperGradient_iff]
      refine ⟨hg_lp.const_mul (Real.sqrt n), fun v₂Star ↦ ?_⟩
      choose dj _ hdj_weak hdj_bound using fun j : Fin n ↦
        exists_hasWeakLineDerivOn_and_le_of_isometry hp hι₁ hι₂ hblp₂ hF₁ hgF₁ v₂Star j
      rcases eq_or_ne n 0 with rfl | hn0
      · filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn hdj_weak] with x hx
        rw [hx]
        simp
      · let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn hdj_weak,
          ae_all_iff.2 hdj_bound] with x hx_grad hx_dj
        rw [hx_grad]
        have hsum : ∑ j : Fin n, (dj j x) ^ 2 ≤ (‖v₂Star‖ * (Real.sqrt n * g x)) ^ 2 := by
          calc ∑ j : Fin n, (dj j x) ^ 2
              = ∑ j : Fin n, |dj j x| ^ 2 := by simp [sq_abs]
            _ ≤ ∑ _ : Fin n, (‖v₂Star‖ * g x) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hx_dj j).2 2
            _ = Real.sqrt n ^ 2 * (‖v₂Star‖ * g x) ^ 2 := by
                simp [Real.sq_sqrt (Nat.cast_nonneg n)]
            _ = (‖v₂Star‖ * (Real.sqrt n * g x)) ^ 2 := by ring
        have hnn : 0 ≤ ‖v₂Star‖ * (Real.sqrt n * g x) := by
          have : 0 ≤ ‖v₂Star‖ * g x := (hx_dj j₀).1
          nlinarith [Real.sqrt_nonneg n]
        exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hnn)

/-- Equivalence of `MemReshetnyakSobolev` under any two isometric Banach embeddings on a bounded
domain `Ω` for `1 ≤ p`. -/
theorem memReshetnyakSobolev_comp_iff_of_isometry {n : ℕ} {X : Type*} [MetricSpace X]
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ι₁ : X → V₁} {ι₂ : X → V₂}
    (hι₁ : Isometry ι₁) (hι₂ : Isometry ι₂) {f : EuclideanSpace ℝ (Fin n) → X} :
    MemReshetnyakSobolev Ω p (ι₁ ∘ f) ↔ MemReshetnyakSobolev Ω p (ι₂ ∘ f) :=
  ⟨memReshetnyakSobolev_comp_of_isometry hΩ_bdd hp hι₁ hι₂,
    memReshetnyakSobolev_comp_of_isometry hΩ_bdd hp hι₂ hι₁⟩

/-- On a bounded domain `Ω` with `1 ≤ p`, `MemMetricReshetnyakSobolev Ω p f` is equivalent to
`MemReshetnyakSobolev Ω p (ι ∘ f)` for **any** isometric embedding `ι : X → V` into a normed
space `V`. -/
theorem memMetricReshetnyakSobolev_iff_of_isometry {n : ℕ} {X : Type*} [MetricSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : X → V} (hι : Isometry ι)
    {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricReshetnyakSobolev Ω p f ↔ MemReshetnyakSobolev Ω p (ι ∘ f) := by
  rw [memMetricReshetnyakSobolev_def]
  exact memReshetnyakSobolev_comp_iff_of_isometry hΩ_bdd hp
    (isometry_kuratowskiBoundedEmbedding (f 0)) hι

/-- Set-level embedding-independence of $R^{1,p}(\Omega; X)$ on bounded domains:
`R^{1,p}(Ω; X) = {f : Ω → X | ι ∘ f ∈ R^{1,p}(Ω; V)}` for any isometric embedding `ι : X → V`. -/
theorem metricReshetnyakSobolevSet_eq_preimage_of_isometry {n : ℕ} {X : Type*} [MetricSpace X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : X → V} (hι : Isometry ι) :
    metricReshetnyakSobolevSet X Ω p =
      {f : EuclideanSpace ℝ (Fin n) → X | MemReshetnyakSobolev Ω p (ι ∘ f)} := by
  ext f
  exact mem_metricReshetnyakSobolevSet.trans
    (memMetricReshetnyakSobolev_iff_of_isometry hΩ_bdd hp hι)

private lemma memReshetnyakSobolev_congr_ae {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (Euc n)} {p : ℝ≥0∞} (hp : 1 ≤ p) {F₁ F₂ : Euc n → V}
    (hF₁ : MemReshetnyakSobolev Ω p F₁) (hae : F₁ =ᵐ[resVol Ω] F₂) :
    MemReshetnyakSobolev Ω p F₂ := by
  obtain ⟨hF₁_lp, hF₁_sob, g, hg⟩ := memReshetnyakSobolev_def Ω p F₁ ▸ hF₁
  obtain ⟨hg_lp, hg_grad⟩ := isWeakUpperGradient_iff.1 hg
  have hF₂_lp : MemBochnerLp Ω p F₂ :=
    memBochnerLp_iff_memLp.2 ((memBochnerLp_iff_memLp.1 hF₁_lp).ae_eq hae)
  rw [memReshetnyakSobolev_def]
  refine ⟨hF₂_lp, fun vStar ↦ ?_, g, isWeakUpperGradient_iff.2 ⟨hg_lp, fun vStar ↦ ?_⟩⟩
  · obtain ⟨hu_lp, hpart⟩ := (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).1 (hF₁_sob vStar)
    rw [memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp]
    refine ⟨hu_lp.ae_eq (hae.fun_comp vStar), fun j ↦ ?_⟩
    obtain ⟨uj, huj_lp, huj_w⟩ := hpart j
    exact ⟨uj, huj_lp, huj_w.congr_ae (hae.fun_comp vStar)⟩
  · obtain ⟨_, hpart⟩ := (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).1 (hF₁_sob vStar)
    choose uj _ huj_w using hpart
    have huj_w₂ : ∀ j : Fin n,
        TauCeti.HasWeakLineDerivOn volume Ω (fun y ↦ vStar (F₂ y)) (uj j) (coordUnit j) :=
      fun j ↦ (huj_w j).congr_ae (hae.fun_comp vStar)
    filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn huj_w,
      norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn huj_w₂, hg_grad vStar] with x hx₁ hx₂ hbd
    simpa only [hx₂, ← hx₁] using hbd

/-- On a bounded domain `Ω` with `1 ≤ p`, membership in $R^{1,p}(\Omega; X)$ is invariant under
almost everywhere equality on `Ω`. -/
theorem MemMetricReshetnyakSobolev.congr_ae {n : ℕ} {X : Type*} [MetricSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → X}
    (hf₁ : MemMetricReshetnyakSobolev Ω p f₁)
    (hae : f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f₂) :
    MemMetricReshetnyakSobolev Ω p f₂ := by
  have hcomp₁ : MemReshetnyakSobolev Ω p (kuratowskiBoundedEmbedding (f₁ 0) ∘ f₁) :=
    memMetricReshetnyakSobolev_def Ω p f₁ ▸ hf₁
  have hcomp₂ : MemReshetnyakSobolev Ω p (kuratowskiBoundedEmbedding (f₁ 0) ∘ f₂) :=
    memReshetnyakSobolev_congr_ae hp hcomp₁ (hae.fun_comp (kuratowskiBoundedEmbedding (f₁ 0)))
  exact (memMetricReshetnyakSobolev_iff_of_isometry hΩ_bdd hp
    (isometry_kuratowskiBoundedEmbedding (f₁ 0))).2 hcomp₂

end MetricReshetnyakSobolev

/-! ### 2. Dual-to-separable Banach characterization of $R^{1,p}(\Omega; X)$ -/

section DualSpaceCharacterization

/-- **Dual-space characterization of $R^{1,p}(\Omega; X)$**: if `Ω` is bounded, `1 ≤ p`, `Y` is a
separable Banach space, and `ι : X → Y*` is an isometric embedding, then `f ∈ R^{1,p}(Ω; X)` if
and only if `ι ∘ f ∈ W^{1,p}_*(Ω; Y*)`. -/
theorem memMetricReshetnyakSobolev_iff_memWeakStarSobolev_comp {n : ℕ} {X Y : Type*}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : X → StrongDual ℝ Y} (hι : Isometry ι)
    {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricReshetnyakSobolev Ω p f ↔ MemWeakStarSobolev Ω p (ι ∘ f) :=
  (memMetricReshetnyakSobolev_iff_of_isometry hΩ_bdd hp hι).trans
    (memWeakStarSobolev_iff_memReshetnyakSobolev hp).symm

/-- **Dual-space equality $R^{1,p}(\Omega; X) = \{f : \Omega \to X \mid \iota \circ f \in
W^{1,p}_*(\Omega; Y^*)\}$** for a bounded open set `Ω`, `1 ≤ p`, separable Banach space `Y`, and
isometric embedding `ι : X → Y*`. -/
theorem metricReshetnyakSobolevSet_eq_weakStarSobolev_preimage {n : ℕ} {X Y : Type*}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : X → StrongDual ℝ Y} (hι : Isometry ι) :
    metricReshetnyakSobolevSet X Ω p =
      {f : EuclideanSpace ℝ (Fin n) → X | MemWeakStarSobolev Ω p (ι ∘ f)} := by
  ext f
  exact mem_metricReshetnyakSobolevSet.trans
    (memMetricReshetnyakSobolev_iff_memWeakStarSobolev_comp hΩ_bdd hp hι)

end DualSpaceCharacterization

/-! ### 3. Metric weak-$*$ Sobolev space $W^{1,p}_*(\Omega; X)$ and non-separable extension -/

section MetricWeakStarSobolev

/-- **Metric weak-$*$ Sobolev space $W^{1,p}_*(\Omega; X)$ membership** for a separable metric
space `X`, defined by requiring `seqKuratowskiDualEmbedding X ∘ f ∈ W^{1,p}_*(Ω; (ℓ¹)*)`. -/
def MemMetricWeakStarSobolev {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) : Prop :=
  MemWeakStarSobolev Ω p (seqKuratowskiDualEmbedding X ∘ f)

theorem memMetricWeakStarSobolev_def {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) :
    MemMetricWeakStarSobolev Ω p f =
      MemWeakStarSobolev Ω p (seqKuratowskiDualEmbedding X ∘ f) := by
  unfold MemMetricWeakStarSobolev; rfl

/-- The metric weak-$*$ Sobolev space $W^{1,p}_*(\Omega; X)$ for a separable metric space `X` as
a subset of `EuclideanSpace ℝ (Fin n) → X`. -/
def metricWeakStarSobolevSet {n : ℕ} (X : Type*) [MetricSpace X] [SeparableSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → X) :=
  {f | MemMetricWeakStarSobolev Ω p f}

@[simp, grind =]
theorem mem_metricWeakStarSobolevSet {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    f ∈ metricWeakStarSobolevSet X Ω p ↔ MemMetricWeakStarSobolev Ω p f := by
  unfold metricWeakStarSobolevSet; rfl

/-- For a bounded domain `Ω`, `1 ≤ p`, and separable metric space `X`, `f ∈ W^{1,p}_*(Ω; X)` if
and only if `f ∈ R^{1,p}(Ω; X)`. -/
theorem memMetricWeakStarSobolev_iff_memMetricReshetnyakSobolev {n : ℕ} {X : Type*}
    [MetricSpace X] [SeparableSpace X] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricWeakStarSobolev Ω p f ↔ MemMetricReshetnyakSobolev Ω p f := by
  rw [memMetricWeakStarSobolev_def]
  exact (memMetricReshetnyakSobolev_iff_memWeakStarSobolev_comp hΩ_bdd hp
    (isometry_seqKuratowskiDualEmbedding X)).symm

/-- **Equality $W^{1,p}_*(\Omega; X) = R^{1,p}(\Omega; X)$** for a bounded domain `Ω`, `1 ≤ p`,
and separable metric space `X`. -/
theorem metricWeakStarSobolevSet_eq_metricReshetnyakSobolevSet {n : ℕ} (X : Type*)
    [MetricSpace X] [SeparableSpace X] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    metricWeakStarSobolevSet X Ω p = metricReshetnyakSobolevSet X Ω p := by
  ext f
  exact mem_metricWeakStarSobolevSet.trans
    ((memMetricWeakStarSobolev_iff_memMetricReshetnyakSobolev hΩ_bdd hp).trans
      mem_metricReshetnyakSobolevSet.symm)

/-- Independence of the chosen dense sequence in the definition of $W^{1,p}_*(\Omega; X)$ on a
bounded domain `Ω` for `1 ≤ p`: for any dense sequence `z : ℕ → X`, `f ∈ W^{1,p}_*(Ω; X)` iff
`kuratowskiDualEmbedding z ∘ f ∈ W^{1,p}_*(Ω; (ℓ¹)*)`. -/
theorem memMetricWeakStarSobolev_iff_kuratowskiDualEmbedding {n : ℕ} {X : Type*}
    [MetricSpace X] [SeparableSpace X] {z : ℕ → X} (hz : DenseRange z)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricWeakStarSobolev Ω p f ↔
      MemWeakStarSobolev Ω p (kuratowskiDualEmbedding z ∘ f) :=
  (memMetricWeakStarSobolev_iff_memMetricReshetnyakSobolev hΩ_bdd hp).trans
    (memMetricReshetnyakSobolev_iff_memWeakStarSobolev_comp hΩ_bdd hp
      (isometry_kuratowskiDualEmbedding hz))

/-- **Union-over-closed-separable-subsets weak-$*$ Sobolev membership** for general (possibly
non-separable) metric spaces `X`: `f` factors through `W^{1,p}_*(Ω; S)` for some closed separable
subset `S ⊆ X`. -/
def MemMetricWeakStarSobolevViaClosedSeparable {n : ℕ} {X : Type*} [MetricSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) : Prop :=
  ∃ (S : Set X) (hS_sep : IsSeparable S), IsClosed S ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → S,
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (g x : X) = f x) ∧
      @MemMetricWeakStarSobolev n S _ hS_sep.separableSpace Ω p g

theorem memMetricWeakStarSobolevViaClosedSeparable_def {n : ℕ} {X : Type*} [MetricSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) :
    MemMetricWeakStarSobolevViaClosedSeparable Ω p f =
      (∃ (S : Set X) (hS_sep : IsSeparable S), IsClosed S ∧
        ∃ g : EuclideanSpace ℝ (Fin n) → S,
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), (g x : X) = f x) ∧
          @MemMetricWeakStarSobolev n S _ hS_sep.separableSpace Ω p g) := by
  unfold MemMetricWeakStarSobolevViaClosedSeparable; rfl

/-- The union of $W^{1,p}_*(\Omega; S)$ over all closed separable subsets $S \subseteq X$ as a
subset of `EuclideanSpace ℝ (Fin n) → X`. -/
def metricWeakStarSobolevViaClosedSeparableSet {n : ℕ} (X : Type*) [MetricSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → X) :=
  {f | MemMetricWeakStarSobolevViaClosedSeparable Ω p f}

@[simp, grind =]
theorem mem_metricWeakStarSobolevViaClosedSeparableSet {n : ℕ} {X : Type*} [MetricSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    f ∈ metricWeakStarSobolevViaClosedSeparableSet X Ω p ↔
      MemMetricWeakStarSobolevViaClosedSeparable Ω p f := by
  unfold metricWeakStarSobolevViaClosedSeparableSet; rfl

/-- On a bounded domain `Ω` with `1 ≤ p`, every map factoring through $W^{1,p}_*(\Omega; S)$ for
some closed separable subset $S \subseteq X$ belongs to $R^{1,p}(\Omega; X)$. -/
theorem MemMetricWeakStarSobolevViaClosedSeparable.memMetricReshetnyakSobolev {n : ℕ}
    {X : Type*} [MetricSpace X] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → X}
    (hf : MemMetricWeakStarSobolevViaClosedSeparable Ω p f) :
    MemMetricReshetnyakSobolev Ω p f := by
  obtain ⟨S, hS_sep, _, g, hg_eq, hg_ws⟩ :=
    memMetricWeakStarSobolevViaClosedSeparable_def Ω p f ▸ hf
  let _ : SeparableSpace S := hS_sep.separableSpace
  have hg_R : MemMetricReshetnyakSobolev Ω p g :=
    (memMetricWeakStarSobolev_iff_memMetricReshetnyakSobolev hΩ_bdd hp).1 hg_ws
  have hιS : Isometry (kuratowskiBoundedEmbedding (f 0) ∘ (Subtype.val : S → X)) :=
    (isometry_kuratowskiBoundedEmbedding (f 0)).comp isometry_subtype_coe
  have hcomp : MemReshetnyakSobolev Ω p
      ((kuratowskiBoundedEmbedding (f 0) ∘ (Subtype.val : S → X)) ∘ g) :=
    (memMetricReshetnyakSobolev_iff_of_isometry hΩ_bdd hp hιS).1 hg_R
  have hval_R : MemMetricReshetnyakSobolev Ω p (fun x ↦ (g x : X)) :=
    (memMetricReshetnyakSobolev_iff_of_isometry hΩ_bdd hp
      (isometry_kuratowskiBoundedEmbedding (f 0))).2 hcomp
  have hae : (fun x ↦ (g x : X)) =ᵐ[resVol Ω] f :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hxΩ ↦ hg_eq x hxΩ
  exact hval_R.congr_ae hΩ_bdd hp hae

/-- Inclusion $W^{1,p}_*(\Omega; X) \subseteq R^{1,p}(\Omega; X)$ for general metric spaces `X`
on a bounded domain `Ω` with `1 ≤ p`. -/
theorem metricWeakStarSobolevViaClosedSeparableSet_subset_metricReshetnyakSobolevSet {n : ℕ}
    (X : Type*) [MetricSpace X] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    metricWeakStarSobolevViaClosedSeparableSet X Ω p ⊆ metricReshetnyakSobolevSet X Ω p :=
  fun _ hf ↦ mem_metricReshetnyakSobolevSet.2
    ((mem_metricWeakStarSobolevViaClosedSeparableSet.1 hf).memMetricReshetnyakSobolev hΩ_bdd hp)

/-- On a bounded domain `Ω` with `1 ≤ p`, every map `f ∈ R^{1,p}(Ω; X)` into a general metric
space `X` admits an almost-everywhere equal representative factoring through
$W^{1,p}_*(\Omega; S)$ for some closed separable subset $S \subseteq X$. -/
theorem MemMetricReshetnyakSobolev.exists_ae_eq_memMetricWeakStarSobolevViaClosedSeparable
    {n : ℕ} {X : Type*} [MetricSpace X] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → X}
    (hf : MemMetricReshetnyakSobolev Ω p f) :
    ∃ fRep : EuclideanSpace ℝ (Fin n) → X,
      fRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      MemMetricWeakStarSobolevViaClosedSeparable Ω p fRep := by
  classical
  let κ := kuratowskiBoundedEmbedding (f 0)
  have hκ : Isometry κ := isometry_kuratowskiBoundedEmbedding (f 0)
  have hf_blp : MemBochnerLp Ω p (κ ∘ f) :=
    (memReshetnyakSobolev_def Ω p (κ ∘ f) ▸ (memMetricReshetnyakSobolev_def Ω p f ▸ hf)).1
  obtain ⟨N, _, hN0, hSκ_sep⟩ :=
    isEssentiallySeparablyValuedOn_iff.1 (memBochnerLp_def Ω p (κ ∘ f) ▸ hf_blp).2.1
  have hsep_f : IsSeparable (f '' (Ωset Ω \ N)) := by
    rw [image_comp] at hSκ_sep
    exact isSeparable_of_isometry_image hκ hSκ_sep
  let S : Set X := closure ({f 0} ∪ f '' (Ωset Ω \ N))
  have hS_sep : IsSeparable S :=
    isSeparable_closure.2 ((finite_singleton (f 0)).isSeparable.union hsep_f)
  have hf0_S : f 0 ∈ S := subset_closure (Or.inl rfl)
  let _ : SeparableSpace S := hS_sep.separableSpace
  let g : Euc n → S := fun x ↦ if hx : f x ∈ S then ⟨f x, hx⟩ else ⟨f 0, hf0_S⟩
  let fRep : Euc n → X := fun x ↦ (g x : X)
  have hfRep_ae : fRep =ᵐ[resVol Ω] f := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.2 hN0)] with x hxΩ hxN
    have hfx_S : f x ∈ S := subset_closure (Or.inr ⟨x, ⟨hxΩ, hxN⟩, rfl⟩)
    simp only [fRep, g, hfx_S, ↓reduceDIte]
  have hfRep_R : MemMetricReshetnyakSobolev Ω p fRep :=
    hf.congr_ae hΩ_bdd hp hfRep_ae.symm
  have hιS : Isometry (kuratowskiBoundedEmbedding (fRep 0) ∘ (Subtype.val : S → X)) :=
    (isometry_kuratowskiBoundedEmbedding (fRep 0)).comp isometry_subtype_coe
  have hg_R : MemMetricReshetnyakSobolev Ω p g :=
    (memMetricReshetnyakSobolev_iff_of_isometry hΩ_bdd hp hιS).2
      (memMetricReshetnyakSobolev_def Ω p fRep ▸ hfRep_R)
  have hg_ws : @MemMetricWeakStarSobolev n S _ hS_sep.separableSpace Ω p g :=
    (memMetricWeakStarSobolev_iff_memMetricReshetnyakSobolev hΩ_bdd hp).2 hg_R
  exact ⟨fRep, hfRep_ae, memMetricWeakStarSobolevViaClosedSeparable_def Ω p fRep ▸
    ⟨S, hS_sep, isClosed_closure, g, fun _ _ ↦ rfl, hg_ws⟩⟩

end MetricWeakStarSobolev

end Papers.arxiv_2106_15449
