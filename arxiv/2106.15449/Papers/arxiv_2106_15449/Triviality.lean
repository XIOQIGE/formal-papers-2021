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

public import Papers.arxiv_2106_15449.WeakStarSobolev
public import Papers.arxiv_2106_15449.KuratowskiCurves
public import Papers.arxiv_2106_15449.ACL.ConnectedConst

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Triviality of Metric Bochner–Sobolev Spaces Defined via Kuratowski Embeddings

Defines the metric-space-valued Bochner–Sobolev space $W^{1,p}(\Omega; X)$ via composition with
the Kuratowski isometric embedding $\kappa : X \to \ell^\infty(\mathbb{N})$ and proves under
standard Lean axioms that for every bounded connected open set $\Omega \subseteq \mathbb{R}^n$,
complete separable metric space $X$, and exponent $1 \le p \le \infty$, a map $f : \Omega \to X$
belongs to $W^{1,p}(\Omega; X)$ if and only if $f$ is almost everywhere constant on $\Omega$.
Also establishes the concrete incompatibility of this metric definition with the classical
Banach-valued Bochner–Sobolev space $W^{1,p}(\Omega; \mathbb{R})$ on the unit interval ball, while
contrasting with non-triviality of the weak-$*$ Sobolev space $W^{1,p}_*(\Omega; \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2106_15449.MemMetricBochnerSobolevSeq`,
  `Papers.arxiv_2106_15449.MemMetricBochnerSobolev`,
  `Papers.arxiv_2106_15449.metricBochnerSobolevSet`,
  `Papers.arxiv_2106_15449.memMetricBochnerSobolev_eq_seq`.
- `Papers.arxiv_2106_15449.memMetricBochnerSobolevSeq_iff_ae_eq_const`,
  `Papers.arxiv_2106_15449.memMetricBochnerSobolev_iff_ae_eq_const`,
  `Papers.arxiv_2106_15449.metricBochnerSobolevSet_eq_ae_const`.
- `Papers.arxiv_2106_15449.exists_memBochnerSobolev_real_not_memMetricBochnerSobolev`,
  `Papers.arxiv_2106_15449.exists_bochnerSobolevSet_ne_metricBochnerSobolevSet`,
  `Papers.arxiv_2106_15449.exists_bochnerSobolevSet_ne_metricBochnerSobolevSet_real`.

## Source correspondence

Corresponds to Section 1.2 (Theorem 1.2, lines 77–80) and Section 4.2 (definition of
$W^{1,p}(\Omega; X)$ at line 607, proof of Theorem 1.2 at lines 605–624, and the closing
incompatibility remark for $X = \mathbb{R}$ at lines 625–627) of `main.tex`
(`arXiv:2106.15449v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval lp NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Ortho {n : ℕ} (j : Fin n) := (ℝ ∙ coordUnit j)ᗮ
private abbrev Ωset {n : ℕ} (Ω : Opens (Euc n)) : Set (Euc n) := Ω
private abbrev resVol {n : ℕ} (Ω : Opens (Euc n)) := volume.restrict (Ωset Ω)

/-! ### 1. Metric Bochner–Sobolev space $W^{1,p}(\Omega; X)$ -/

section MetricBochnerSobolevDefs

/-- Membership in the metric Bochner–Sobolev space $W^{1,p}(\Omega; X)$ with respect to the
Kuratowski embedding associated to an explicit sequence `z : ℕ → X`. -/
def MemMetricBochnerSobolevSeq {n : ℕ} {X : Type*} [MetricSpace X] (z : ℕ → X)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) : Prop :=
  MemBochnerSobolev Ω p (KuratowskiEmbedding.embeddingOfSubset z ∘ f)

/-- Definitional equation for `MemMetricBochnerSobolevSeq`. -/
theorem memMetricBochnerSobolevSeq_def {n : ℕ} {X : Type*} [MetricSpace X] (z : ℕ → X)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) :
    MemMetricBochnerSobolevSeq z Ω p f =
      MemBochnerSobolev Ω p (KuratowskiEmbedding.embeddingOfSubset z ∘ f) := by
  unfold MemMetricBochnerSobolevSeq; rfl

/-- Characterization of `MemMetricBochnerSobolevSeq` via `MemBochnerSobolev`. -/
theorem memMetricBochnerSobolevSeq_iff {n : ℕ} {X : Type*} [MetricSpace X] {z : ℕ → X}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricBochnerSobolevSeq z Ω p f ↔
      MemBochnerSobolev Ω p (KuratowskiEmbedding.embeddingOfSubset z ∘ f) := by
  unfold MemMetricBochnerSobolevSeq; rfl

/-- Membership in the metric Bochner–Sobolev space $W^{1,p}(\Omega; X)$ of a separable metric
space `X`, defined via the canonical Kuratowski embedding `seqKuratowskiEmbedding X : X → ℓ^∞`. -/
def MemMetricBochnerSobolev {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) : Prop :=
  MemBochnerSobolev Ω p (seqKuratowskiEmbedding X ∘ f)

/-- Definitional equation for `MemMetricBochnerSobolev`. -/
theorem memMetricBochnerSobolev_def {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → X) :
    MemMetricBochnerSobolev Ω p f =
      MemBochnerSobolev Ω p (seqKuratowskiEmbedding X ∘ f) := by
  unfold MemMetricBochnerSobolev; rfl

/-- Characterization of `MemMetricBochnerSobolev` via `MemBochnerSobolev`. -/
theorem memMetricBochnerSobolev_iff {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricBochnerSobolev Ω p f ↔
      MemBochnerSobolev Ω p (seqKuratowskiEmbedding X ∘ f) := by
  unfold MemMetricBochnerSobolev; rfl

/-- The metric Bochner–Sobolev space $W^{1,p}(\Omega; X)$ as a subset of
`EuclideanSpace ℝ (Fin n) → X`. -/
def metricBochnerSobolevSet {n : ℕ} (X : Type*) [MetricSpace X] [SeparableSpace X]
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Fin n) → X) :=
  {f | MemMetricBochnerSobolev Ω p f}

/-- Membership in `metricBochnerSobolevSet` unfolds to `MemMetricBochnerSobolev`. -/
@[simp, grind =]
theorem mem_metricBochnerSobolevSet {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    f ∈ metricBochnerSobolevSet X Ω p ↔ MemMetricBochnerSobolev Ω p f := by
  unfold metricBochnerSobolevSet; rfl

/-- For any nonempty separable metric space `X`, `MemMetricBochnerSobolev Ω p f` coincides with
`MemMetricBochnerSobolevSeq (TopologicalSpace.denseSeq X) Ω p f`. -/
theorem memMetricBochnerSobolev_eq_seq {n : ℕ} {X : Type*} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricBochnerSobolev Ω p f ↔
      MemMetricBochnerSobolevSeq (TopologicalSpace.denseSeq X) Ω p f := by
  rw [memMetricBochnerSobolev_def, memMetricBochnerSobolevSeq_def,
    seqKuratowskiEmbedding_eq_embeddingOfSubset]

end MetricBochnerSobolevDefs

/-! ### 2. Triviality of $W^{1,p}(\Omega; X)$ -/

section TrivialityProof

private lemma memBochnerSobolev_of_ae_eq_const {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {Ω : Opens (Euc n)}
    (hΩ_bdd : Bornology.IsBounded (Ωset Ω)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Euc n → V} {v₀ : V} (hg : ∀ᵐ x ∂resVol Ω, g x = v₀) :
    MemBochnerSobolev Ω p g := by
  have hfin : IsFiniteMeasure (resVol Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hae : (fun _ : Euc n ↦ v₀) =ᵐ[resVol Ω] g := hg.mono fun _ hx ↦ hx.symm
  rw [memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp]
  refine ⟨(memLp_const v₀).ae_eq hae, fun j ↦ ⟨0, MemLp.zero, ?_⟩⟩
  exact (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) v₀
    (v := coordUnit j)).congr_ae hae

private lemma memBochnerSobolev_clm_comp {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {Ω : Opens (Euc n)} {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Euc n → V}
    (hg : MemBochnerSobolev Ω p g) (T : V →L[ℝ] W) :
    MemBochnerSobolev Ω p (T ∘ g) := by
  obtain ⟨hg_lp, hpart⟩ := (memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).1 hg
  rw [memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp]
  refine ⟨T.comp_memLp' hg_lp, fun j ↦ ?_⟩
  obtain ⟨gj, hgj_lp, hgj_w⟩ := hpart j
  exact ⟨T ∘ gj, T.comp_memLp' hgj_lp, hgj_w.clm_comp T⟩

private lemma hasWeakStarPartialDeriv_of_hasBochnerWeakPartialDeriv {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Ω : Opens (Euc n)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {h hj : Euc n → StrongDual ℝ V} (hh : MemBochnerLp Ω p h) (hhj : MemBochnerLp Ω p hj)
    {j : Fin n} (hw : HasBochnerWeakPartialDeriv Ω h j hj) :
    HasWeakStarPartialDeriv Ω h j hj := by
  rw [hasWeakStarPartialDeriv_iff]
  rw [hasBochnerWeakPartialDeriv_iff] at hw
  intro φ
  have hh_loc := locallyIntegrableOn_of_memLp hp (memBochnerLp_iff_memLp.1 hh)
  have hhj_loc := locallyIntegrableOn_of_memLp hp (memBochnerLp_iff_memLp.1 hhj)
  have hL_int : IntegrableOn
      (fun x ↦ lineDeriv ℝ (φ : Euc n → ℝ) x (coordUnit j) • h x) (Ωset Ω) volume :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hh_loc φ (coordUnit j)).integrableOn
  have hR_int : IntegrableOn (fun x ↦ (φ : Euc n → ℝ) x • hj x) (Ωset Ω) volume :=
    (φ.integrable_smul hhj_loc).integrableOn
  rw [gelfandIntegralOn_eq_bochnerIntegral hL_int, gelfandIntegralOn_eq_bochnerIntegral hR_int]
  exact hw φ

private lemma mem_closed_of_continuousAt_and_null_bad {E : Type*} [TopologicalSpace E]
    {S : Set E} (hS : IsClosed S) {U N : Set ℝ} (hU : IsOpen U) (hN : volume N = 0)
    {γ : ℝ → E} {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hcont : ContinuousAt γ t₀)
    (hgood : ∀ s ∈ U, s ∉ N → γ s ∈ S) :
    γ t₀ ∈ S := by
  rw [← hS.closure_eq, mem_closure_iff_nhds]
  intro V hV
  have hpre : U ∩ γ ⁻¹' V ∈ 𝓝 t₀ :=
    Filter.inter_mem (hU.mem_nhds ht₀) (hcont.preimage_mem_nhds hV)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hpos : 0 < volume (Metric.ball t₀ δ) :=
    Metric.isOpen_ball.measure_pos volume ⟨t₀, Metric.mem_ball_self hδ⟩
  have hdiff_ne : (Metric.ball t₀ δ \ N).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null hN]
    exact hpos.ne'
  obtain ⟨s, hs_ball, hs_notN⟩ := hdiff_ne
  obtain ⟨hsU, hsV⟩ := hball hs_ball
  exact ⟨γ s, hsV, hgood s hsU hs_notN⟩

/-- **Triviality of $W^{1,p}(\Omega; X)$ for an explicit dense sequence.**
On any bounded preconnected open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` with `1 ≤ p`, a map `f` into
a complete metric space `X` with dense sequence `z : ℕ → X` lies in
`MemMetricBochnerSobolevSeq z Ω p f` if and only if `f` is almost everywhere constant on `Ω`. -/
theorem memMetricBochnerSobolevSeq_iff_ae_eq_const {n : ℕ} {X : Type*}
    [MetricSpace X] [CompleteSpace X] {z : ℕ → X} (hz : DenseRange z)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricBochnerSobolevSeq z Ω p f ↔
      ∃ c : X, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), f x = c := by
  classical
  refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [memMetricBochnerSobolevSeq_def] at hf
    let T : ℓ^∞(ℕ, ℝ) →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      ellInftyDualEquiv.toLinearIsometry.toContinuousLinearMap
    let h : Euc n → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := kuratowskiDualEmbedding z ∘ f
    have hh_eq : h = T ∘ (KuratowskiEmbedding.embeddingOfSubset z ∘ f) :=
      funext fun x ↦ kuratowskiDualEmbedding_apply z (f x)
    have hh_boch : MemBochnerSobolev Ω p h := hh_eq ▸ memBochnerSobolev_clm_comp hp hf T
    have hh_Rstar : MemReshetnyakWeakStarSobolev Ω p h :=
      (hh_boch.memWeakStarSobolev hp).memReshetnyakWeakStarSobolev hp
    obtain ⟨_, hh_lp, hh_part⟩ := memBochnerSobolev_def Ω p h ▸ hh_boch
    have hiso : Isometry (kuratowskiDualEmbedding z) := isometry_kuratowskiDualEmbedding hz
    have hclosed_range : IsClosed (Set.range (kuratowskiDualEmbedding z)) :=
      hiso.isUniformInducing.isComplete_range.isClosed
    have : Nonempty X := ⟨z 0⟩
    refine exists_ae_eq_const_of_ae_const_coordLine hΩ_conn fun j ↦ ?_
    obtain ⟨hj, hhj_lp, hhj_w⟩ := hh_part j
    have hhj_ws : MemWeakStarLp Ω p hj := hhj_lp.memWeakStarLp
    have hhj_ws_w : HasWeakStarPartialDeriv Ω h j hj :=
      hasWeakStarPartialDeriv_of_hasBochnerWeakPartialDeriv hp hh_lp hhj_lp hhj_w
    obtain ⟨hTil, _, hhTil_ae, hhTil_acl, _, _, hhTil_line⟩ :=
      exists_aclAlong_rep_and_weakStarPartialDeriv_of_memReshetnyakWeakStarSobolev hp hh_Rstar j
    have hhTil_deriv := hhTil_line hj hhj_ws hhj_ws_w
    obtain ⟨N₀, _, hN₀_null, hsep_hj⟩ :=
      isEssentiallySeparablyValuedOn_iff.1 (memBochnerLp_def Ω p hj ▸ hhj_lp).2.1
    have hdiff_null : volume {x ∈ Ωset Ω | hTil x ≠ h x} = 0 := by
      simpa only [ae_iff, Classical.not_imp] using
        (ae_restrict_iff' Ω.isOpen.measurableSet).1 hhTil_ae
    obtain ⟨N, hN_sup, hN_meas, hN_null⟩ :=
      exists_measurable_superset_of_null (measure_union_null hN₀_null hdiff_null)
    have hN_slice : ∀ᵐ y : Ortho j ∂volume, volume {t : ℝ | coordLine j y t ∈ N} = 0 := by
      simpa only [coordLine_def] using
        (TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero (coordUnit j)
          (norm_coordUnit j) hN_meas.nullMeasurableSet).1 hN_null
    let fRep : Euc n → X := fun x ↦
      if hx : hTil x ∈ Set.range (kuratowskiDualEmbedding z) then hx.choose else f x
    have hfRep_ae : fRep =ᵐ[resVol Ω] f := by
      filter_upwards [hhTil_ae] with x hx
      have hmem : hTil x ∈ Set.range (kuratowskiDualEmbedding z) := ⟨f x, hx.symm⟩
      dsimp only [fRep]
      split_ifs
      exact hiso.injective (hmem.choose_spec.trans hx)
    refine ⟨fRep, hfRep_ae, ?_⟩
    filter_upwards [(isACLAlong_iff Ω j hTil).1 hhTil_acl, hhTil_deriv, hN_slice] with
      y hy_ac hy_deriv hy_null a b hab hsub s hs t ht
    have hrange_pt : ∀ r : ℝ, coordLine j y r ∈ Ωset Ω →
        hTil (coordLine j y r) ∈ Set.range (kuratowskiDualEmbedding z) := by
      intro r hr
      have hopen : IsOpen {u : ℝ | coordLine j y u ∈ Ωset Ω} := isOpen_preimage_coordLine Ω j y
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen r hr
      have hsub_seg : ∀ u ∈ Icc (r - δ / 2) (r + δ / 2), coordLine j y u ∈ Ωset Ω := by
        intro u hu
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hle_seg : r - δ / 2 ≤ r + δ / 2 := by linarith
      have hcont_r : ContinuousAt (fun u ↦ hTil (coordLine j y u)) r :=
        (uIcc_of_le hle_seg ▸ (hy_ac _ _ hle_seg hsub_seg).continuousOn).continuousAt
          (Icc_mem_nhds (by linarith) (by linarith))
      refine mem_closed_of_continuousAt_and_null_bad hclosed_range hopen hy_null hr hcont_r
        fun u huΩ huN ↦ ?_
      have heq_u : hTil (coordLine j y u) = h (coordLine j y u) := by
        by_contra hne
        exact huN (hN_sup (Or.inr ⟨huΩ, hne⟩))
      rw [heq_u]
      exact ⟨f (coordLine j y u), rfl⟩
    have hrange_seg : ∀ r ∈ Icc a b,
        hTil (coordLine j y r) ∈ Set.range (kuratowskiDualEmbedding z) :=
      fun r hr ↦ hrange_pt r (hsub r hr)
    have hhTil_eq : hTil (coordLine j y s) = hTil (coordLine j y t) := by
      by_contra hne
      refine not_isEssentiallySeparablyValuedOn_of_kuratowskiDualEmbedding hz hab
        (hy_ac a b hab hsub) hrange_seg ⟨s, hs, t, ht, hne⟩ (hy_deriv a b hab hsub) ?_
      let M : Set ℝ := Icc a b ∩ {r : ℝ | coordLine j y r ∈ N}
      refine isEssentiallySeparablyValuedOn_iff.2 ⟨M, inter_subset_left,
        measure_mono_null inter_subset_right hy_null, hsep_hj.mono ?_⟩
      rintro _ ⟨r, ⟨hr_ab, hr_notM⟩, rfl⟩
      refine ⟨coordLine j y r, ⟨hsub r hr_ab, fun hrN₀ ↦ hr_notM ⟨hr_ab, ?_⟩⟩, rfl⟩
      exact hN_sup (Or.inl hrN₀)
    have hs_mem := hrange_seg s hs
    have ht_mem := hrange_seg t ht
    have hs_eval : kuratowskiDualEmbedding z (fRep (coordLine j y s)) =
        hTil (coordLine j y s) := by
      dsimp only [fRep]
      split_ifs
      exact hs_mem.choose_spec
    have ht_eval : kuratowskiDualEmbedding z (fRep (coordLine j y t)) =
        hTil (coordLine j y t) := by
      dsimp only [fRep]
      split_ifs
      exact ht_mem.choose_spec
    exact hiso.injective ((hs_eval.trans hhTil_eq).trans ht_eval.symm)
  · rw [memMetricBochnerSobolevSeq_def]
    refine memBochnerSobolev_of_ae_eq_const hΩ_bdd hp
      (v₀ := KuratowskiEmbedding.embeddingOfSubset z c) ?_
    filter_upwards [hc] with x hx
    simp [hx]

/-- **Triviality of the metric Bochner–Sobolev space $W^{1,p}(\Omega; X)$.**
For any bounded preconnected open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, complete separable metric
space `X`, and exponent `1 ≤ p`, a map `f : EuclideanSpace ℝ (Fin n) → X` belongs to
`MemMetricBochnerSobolev Ω p f` if and only if `f` is almost everywhere constant on `Ω`. -/
theorem memMetricBochnerSobolev_iff_ae_eq_const {n : ℕ} {X : Type*}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → X} :
    MemMetricBochnerSobolev Ω p f ↔
      ∃ c : X, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), f x = c := by
  have : Nonempty X := ⟨f 0⟩
  rw [memMetricBochnerSobolev_eq_seq]
  exact memMetricBochnerSobolevSeq_iff_ae_eq_const (TopologicalSpace.denseRange_denseSeq X)
    hΩ_conn hΩ_bdd hp

/-- Set-level characterization of $W^{1,p}(\Omega; X)$ as the set of maps almost everywhere
constant on `Ω`. -/
theorem metricBochnerSobolevSet_eq_ae_const {n : ℕ} (X : Type*)
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    metricBochnerSobolevSet X Ω p =
      {f : EuclideanSpace ℝ (Fin n) → X |
        ∃ c : X, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), f x = c} := by
  ext f
  simp only [mem_metricBochnerSobolevSet, mem_ofPred_eq,
    memMetricBochnerSobolev_iff_ae_eq_const hΩ_conn hΩ_bdd hp]

end TrivialityProof

/-! ### 3. Incompatibility for $X = \mathbb{R}$ and non-vacuity witness -/

section RealIncompatibility

private def unitBall1 : Opens (Euc 1) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

private def coord0 (x : Euc 1) : ℝ := x 0

private lemma memBochnerSobolev_and_weakGrad_le_of_lipschitz_coord0
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) :
    MemBochnerSobolev unitBall1 p (ψ ∘ coord0) ∧
      ∀ᵐ x ∂resVol unitBall1, ‖scalarWeakGrad unitBall1 (ψ ∘ coord0) x‖ ≤ K := by
  have hfin : IsFiniteMeasure (resVol unitBall1) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hcoord_cont : Continuous coord0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hu_cont : Continuous (ψ ∘ coord0) := hψ.continuous.comp hcoord_cont
  have hu_lp : MemLp (ψ ∘ coord0) p (resVol unitBall1) := by
    refine MemLp.of_bound hu_cont.aestronglyMeasurable (‖ψ 0‖ + (K : ℝ) * 1) ?_
    filter_upwards [ae_restrict_mem unitBall1.isOpen.measurableSet] with x hx
    have hx_norm : ‖coord0 x‖ ≤ 1 := by
      have h1 : ‖x‖ < 1 := by simpa [unitBall1, mem_ball_zero_iff] using hx
      exact (PiLp.norm_apply_le x 0).trans h1.le
    calc ‖ψ (coord0 x)‖
        ≤ ‖ψ 0‖ + dist (ψ (coord0 x)) (ψ 0) := by
          simpa [dist_eq_norm] using norm_le_insert' (ψ (coord0 x)) (ψ 0)
      _ ≤ ‖ψ 0‖ + (K : ℝ) * dist (coord0 x) 0 := add_le_add_right (hψ.dist_le_mul (coord0 x) 0) _
      _ ≤ ‖ψ 0‖ + (K : ℝ) * 1 := by
          rw [dist_zero_right]
          gcongr
  let u' : Euc 1 → ℝ := fun x ↦ deriv ψ (coord0 x)
  have hu'_meas : Measurable u' := (measurable_deriv ψ).comp hcoord_cont.measurable
  have hu'_bound : ∀ x : Euc 1, ‖u' x‖ ≤ K := fun _ ↦ norm_deriv_le_of_lipschitz hψ
  have hu'_lp : MemLp u' p (resVol unitBall1) :=
    MemLp.of_bound hu'_meas.aestronglyMeasurable K (Filter.Eventually.of_forall hu'_bound)
  have hacl : IsACLAlong unitBall1 0 (ψ ∘ coord0) := by
    rw [isACLAlong_iff]
    refine Filter.Eventually.of_forall fun y a b _ _ ↦ ?_
    have heq : (fun t ↦ (ψ ∘ coord0) (coordLine 0 y t)) = ψ := by
      ext t
      simp [coord0]
    rw [heq]
    exact hψ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hw0 : TauCeti.HasWeakLineDerivOn volume unitBall1 (ψ ∘ coord0) u' (coordUnit 0) := by
    refine hasWeakLineDerivOn_of_isACLAlong (locallyIntegrableOn_of_memLp hp hu_lp)
      (locallyIntegrableOn_of_memLp hp hu'_lp) hacl ?_
    refine Filter.Eventually.of_forall fun y ↦ Filter.Eventually.of_forall fun t ↦ ?_
    have heq : (fun s ↦ (ψ ∘ coord0) (coordLine 0 y s)) = ψ := by
      ext s
      simp [coord0]
    rw [heq]
    simp [u', coord0]
  have hw_all : ∀ j : Fin 1,
      TauCeti.HasWeakLineDerivOn volume unitBall1 (ψ ∘ coord0) u' (coordUnit j) :=
    fun j ↦ Subsingleton.elim j 0 ▸ hw0
  refine ⟨(memBochnerSobolev_iff_memLp_hasWeakLineDerivOn hp).2
    ⟨hu_lp, fun j ↦ ⟨u', hu'_lp, hw_all j⟩⟩, ?_⟩
  filter_upwards [norm_scalarWeakGrad_ae_eq_of_hasWeakLineDerivOn hw_all] with x hx
  rw [hx, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs]
  exact hu'_bound x

private lemma not_ae_eq_const_coord0 :
    ¬ ∃ c : ℝ, ∀ᵐ x ∂resVol unitBall1, coord0 x = c := by
  rintro ⟨c, hc⟩
  have hcoord_cont : Continuous coord0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  let Uneg : Set (Euc 1) := {x ∈ (unitBall1 : Set (Euc 1)) | coord0 x < 0}
  let Upos : Set (Euc 1) := {x ∈ (unitBall1 : Set (Euc 1)) | 0 < coord0 x}
  have hUneg_open : IsOpen Uneg :=
    unitBall1.isOpen.inter (isOpen_lt hcoord_cont continuous_const)
  have hUpos_open : IsOpen Upos :=
    unitBall1.isOpen.inter (isOpen_lt continuous_const hcoord_cont)
  let xneg : Euc 1 := EuclideanSpace.single 0 (-1 / 2 : ℝ)
  let xpos : Euc 1 := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hxneg : xneg ∈ Uneg := by
    refine ⟨?_, ?_⟩
    · simp only [unitBall1, Opens.coe_mk, mem_ball_zero_iff, xneg, PiLp.norm_single,
        Real.norm_eq_abs]
      norm_num
    · simp only [coord0, xneg, PiLp.single_apply, ↓reduceIte]
      norm_num
  have hxpos : xpos ∈ Upos := by
    refine ⟨?_, ?_⟩
    · simp only [unitBall1, Opens.coe_mk, mem_ball_zero_iff, xpos, PiLp.norm_single,
        Real.norm_eq_abs]
      norm_num
    · simp only [coord0, xpos, PiLp.single_apply, ↓reduceIte]
      norm_num
  have hUneg_sub : Uneg ⊆ Ωset unitBall1 := fun _ hx ↦ hx.1
  have hUpos_sub : Upos ⊆ Ωset unitBall1 := fun _ hx ↦ hx.1
  have hneg_meas : (resVol unitBall1) Uneg ≠ 0 := by
    rw [Measure.restrict_apply hUneg_open.measurableSet, inter_eq_left.2 hUneg_sub]
    exact (hUneg_open.measure_pos volume ⟨xneg, hxneg⟩).ne'
  have hpos_meas : (resVol unitBall1) Upos ≠ 0 := by
    rw [Measure.restrict_apply hUpos_open.measurableSet, inter_eq_left.2 hUpos_sub]
    exact (hUpos_open.measure_pos volume ⟨xpos, hxpos⟩).ne'
  obtain ⟨y₁, hy₁U, hy₁c⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hneg_meas (ae_restrict_of_ae hc)
  obtain ⟨y₂, hy₂U, hy₂c⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos_meas (ae_restrict_of_ae hc)
  linarith [hy₁U.2, hy₂U.2]

/-- **Incompatibility of metric and Banach $W^{1,p}$ for $X = \mathbb{R}$, and non-vacuity of
$W^{1,p}_*$.**
For every `1 ≤ p`, there exist a bounded connected open domain
`Ω ⊆ EuclideanSpace ℝ (Fin 1)` and a scalar function `u : EuclideanSpace ℝ (Fin 1) → ℝ` such that
`u` belongs to the classical Bochner–Sobolev space $W^{1,p}(\Omega; \mathbb{R})$ and its
Kuratowski composition `seqKuratowskiDualEmbedding ℝ ∘ u` belongs to the weak-$*$ Sobolev space
$W^{1,p}_*(\Omega; (\ell^1)^*)$, yet `u` does **not** belong to the metric Bochner–Sobolev space
`MemMetricBochnerSobolev Ω p u`. -/
theorem exists_memBochnerSobolev_real_not_memMetricBochnerSobolev {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (u : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      MemBochnerSobolev Ω p u ∧
      MemWeakStarSobolev Ω p (seqKuratowskiDualEmbedding ℝ ∘ u) ∧
      ¬ MemMetricBochnerSobolev Ω p u := by
  have hconn : IsConnected (unitBall1 : Set (Euc 1)) :=
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : Euc 1) 1).isPreconnected⟩
  have hbdd : Bornology.IsBounded (unitBall1 : Set (Euc 1)) := Metric.isBounded_ball
  have hu_boch : MemBochnerSobolev unitBall1 p coord0 :=
    (memBochnerSobolev_and_weakGrad_le_of_lipschitz_coord0 hp LipschitzWith.id).1
  have hu_not_met : ¬ MemMetricBochnerSobolev unitBall1 p coord0 := by
    rw [memMetricBochnerSobolev_iff_ae_eq_const hconn.isPreconnected hbdd hp]
    exact not_ae_eq_const_coord0
  let F : Euc 1 → StrongDual ℝ ellOneNat := seqKuratowskiDualEmbedding ℝ ∘ coord0
  have hfin : IsFiniteMeasure (resVol unitBall1) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hcoord_lip : LipschitzWith 1 coord0 :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]; exact PiLp.dist_apply_le x y 0
  have hF_lip : LipschitzWith 1 F := by
    simpa [one_mul] using (isometry_seqKuratowskiDualEmbedding ℝ).lipschitzWith.comp hcoord_lip
  have hF_lp : MemBochnerLp unitBall1 p F := by
    rw [memBochnerLp_iff_memLp]
    refine MemLp.of_bound hF_lip.continuous.aestronglyMeasurable (‖F 0‖ + 1) ?_
    filter_upwards [ae_restrict_mem unitBall1.isOpen.measurableSet] with x hx
    have hx_dist : dist x 0 ≤ 1 := by
      have h1 : dist x 0 < 1 := by simpa [unitBall1] using hx
      exact h1.le
    calc ‖F x‖
        ≤ ‖F 0‖ + dist (F x) (F 0) := by
          simpa [dist_eq_norm] using norm_le_insert' (F x) (F 0)
      _ ≤ ‖F 0‖ + (1 : ℝ≥0) * dist x 0 := add_le_add_right (hF_lip.dist_le_mul x 0) _
      _ ≤ ‖F 0‖ + 1 := by simpa using hx_dist
  have hv_pair : ∀ v : ellOneNat,
      MemBochnerSobolev unitBall1 p (fun x ↦ F x v) ∧
        ∀ᵐ x ∂resVol unitBall1, ‖scalarWeakGrad unitBall1 (fun y ↦ F y v) x‖ ≤ ‖v‖ * 1 := by
    intro v
    let ψ : ℝ → ℝ := fun t ↦ seqKuratowskiDualEmbedding ℝ t v
    have hψ_lip : LipschitzWith ‖v‖₊ ψ := LipschitzWith.of_dist_le_mul fun s t ↦ by
      calc dist (ψ s) (ψ t)
          = ‖(seqKuratowskiDualEmbedding ℝ s - seqKuratowskiDualEmbedding ℝ t) v‖ := by
            simp [ψ, dist_eq_norm]
        _ ≤ ‖seqKuratowskiDualEmbedding ℝ s - seqKuratowskiDualEmbedding ℝ t‖ * ‖v‖ :=
            (seqKuratowskiDualEmbedding ℝ s - seqKuratowskiDualEmbedding ℝ t).le_opNorm v
        _ = (‖v‖₊ : ℝ) * dist s t := by
            rw [coe_nnNorm, mul_comm, ← dist_eq_norm,
              (isometry_seqKuratowskiDualEmbedding ℝ).dist_eq]
    simpa [F, ψ, Function.comp_def, mul_one] using
      memBochnerSobolev_and_weakGrad_le_of_lipschitz_coord0 hp hψ_lip
  have hF_Rstar : MemReshetnyakWeakStarSobolev unitBall1 p F := by
    rw [memReshetnyakWeakStarSobolev_def]
    exact ⟨hF_lp, fun v ↦ (hv_pair v).1, ⟨fun _ ↦ 1, isWeakStarUpperGradient_iff.2
      ⟨memLp_const 1, fun v ↦ (hv_pair v).2⟩⟩⟩
  exact ⟨unitBall1, coord0, hconn, hbdd, hu_boch, hF_Rstar.memWeakStarSobolev hp, hu_not_met⟩

/-- For every nontrivial separable Banach space `V` and `1 ≤ p`, there exists a bounded connected
open domain `Ω ⊆ EuclideanSpace ℝ (Fin 1)` on which the Banach-valued Bochner–Sobolev space
`bochnerSobolevSet V Ω p` strictly differs from the Kuratowski-defined metric Bochner–Sobolev
space `metricBochnerSobolevSet V Ω p`. -/
theorem exists_bochnerSobolevSet_ne_metricBochnerSobolevSet (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V] [Nontrivial V]
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 1)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      bochnerSobolevSet V Ω p ≠ metricBochnerSobolevSet V Ω p := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hconn : IsConnected (unitBall1 : Set (Euc 1)) :=
    ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, (convex_ball (0 : Euc 1) 1).isPreconnected⟩
  have hbdd : Bornology.IsBounded (unitBall1 : Set (Euc 1)) := Metric.isBounded_ball
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have hu_boch : MemBochnerSobolev unitBall1 p (L ∘ coord0) :=
    memBochnerSobolev_clm_comp hp
      (memBochnerSobolev_and_weakGrad_le_of_lipschitz_coord0 hp LipschitzWith.id).1 L
  refine ⟨unitBall1, hconn, hbdd, fun heq ↦ ?_⟩
  have hu_met : MemMetricBochnerSobolev unitBall1 p (L ∘ coord0) := by
    rw [← mem_metricBochnerSobolevSet, ← heq, mem_bochnerSobolevSet]
    exact hu_boch
  obtain ⟨w, hw⟩ :=
    (memMetricBochnerSobolev_iff_ae_eq_const hconn.isPreconnected hbdd hp).1 hu_met
  have hball_ne : (resVol unitBall1) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    exact (unitBall1.isOpen.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
  obtain ⟨x₀, _, hx₀w⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hball_ne (ae_restrict_of_ae hw)
  refine not_ae_eq_const_coord0 ⟨coord0 x₀, ?_⟩
  filter_upwards [hw] with x hxw
  have hsub : (coord0 x - coord0 x₀) • v₀ = 0 := by
    rw [sub_smul]
    simpa [L] using sub_eq_zero.2 (hxw.trans hx₀w.symm)
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hv₀)

/-- On a bounded connected open subset of `ℝ^1`, the classical Bochner–Sobolev space
`bochnerSobolevSet ℝ Ω p` strictly differs from the Kuratowski-defined metric Bochner–Sobolev
space `metricBochnerSobolevSet ℝ Ω p` for every `1 ≤ p`. -/
theorem exists_bochnerSobolevSet_ne_metricBochnerSobolevSet_real {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 1)),
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      bochnerSobolevSet ℝ Ω p ≠ metricBochnerSobolevSet ℝ Ω p :=
  exists_bochnerSobolevSet_ne_metricBochnerSobolevSet ℝ hp

end RealIncompatibility

end Papers.arxiv_2106_15449
